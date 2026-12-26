/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalLinearSystems
public import ConvexAnalysis.LinearProgramming
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# M-matrices and H-matrices

Real and interval M-matrices, inverse positive interval matrices with the explicit hull of their
solution sets, Ostrowski's comparison matrix, and H-matrices with Ostrowski's bound for their
inverses and the Krawczyk inverse, following [Neumaier, Sections 3.6 and 3.7][Neumaier1990]. The
interval matrices, solution sets and hulls are those of `ConvexAnalysis.IntervalLinearSystems`.

## Main definitions

* `ConvexAnalysis.IsZMatrix A`: `Aᵢₖ ≤ 0` for `i ≠ k`; `ConvexAnalysis.IsMMatrix A`: a Z-matrix
  with `A u > 0` for some `u > 0` ([Neumaier, Section 3.6][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.IsMMatrix M`: an interval M-matrix, defined by its endpoints
  (`inf M` an M-matrix, `sup M` a Z-matrix); equivalent to Neumaier's definition
  (`ConvexAnalysis.IntervalArith.isMMatrix_iff`) and to every `A ∈ M` being an M-matrix.
* `ConvexAnalysis.IntervalArith.IsInversePositive M`: `M` is regular and `A⁻¹ ≥ 0` for all
  `A ∈ M`.
* `ConvexAnalysis.IntervalArith.signMatrix M x`: the matrix `A(x) ∈ M` of
  [Neumaier, Theorem 3.6.7][Neumaier1990], with the columns of `sup M` where `xₖ ≥ 0` and those of
  `inf M` elsewhere.
* `ConvexAnalysis.IntervalArith.comparison M`: Ostrowski's comparison matrix `⟨M⟩`.
* `ConvexAnalysis.IntervalArith.IsHMatrix M`: `⟨M⟩ u > 0` for some `u > 0`;
  `ConvexAnalysis.IntervalArith.IsStrictlyDiagDominant M`: `⟨M⟩ e > 0`.
* `ConvexAnalysis.IntervalArith.scaledNorm u x`, `ConvexAnalysis.IntervalArith.matrixScaledNorm`:
  the scaled maximum norms `‖x‖ᵤ = maxᵢ |xᵢ| / uᵢ` and `‖M‖ᵤ = ‖|M| u‖ᵤ`.
* `ConvexAnalysis.IntervalArith.krawczykInverse M b`: the Krawczyk inverse
  `b + ⟨M⟩⁻¹ |M - I| |b| [-1, 1]`.

## Main statements

* `ConvexAnalysis.IsZMatrix.nonneg_of_mulVec_nonneg`: the **minimum principle** for Z-matrices,
  from which `ConvexAnalysis.IsMMatrix.isUnit`, `ConvexAnalysis.IsMMatrix.inv_nonneg` and
  `ConvexAnalysis.IsMMatrix.diag_pos` follow ([Neumaier, Proposition 3.6.3][Neumaier1990]).
* `ConvexAnalysis.IsMMatrix.sub_iff`: perturbations `A - B` of M-matrices
  ([Neumaier, Proposition 3.6.3 (iii)][Neumaier1990], in `u`-form).
* `ConvexAnalysis.IsZMatrix.isMMatrix_iff_inv_nonneg`,
  `ConvexAnalysis.IsZMatrix.isMMatrix_iff_forall_eq_zero`: **characterizations of M-matrices**
  among Z-matrices ([Neumaier, Corollary 3.6.4][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.isMMatrix_iff_forall_mem`,
  `ConvexAnalysis.IntervalArith.isMMatrix_iff_fst_snd`,
  `ConvexAnalysis.IntervalArith.IsMMatrix.mono`,
  `ConvexAnalysis.IntervalArith.IsMMatrix.inv_mem_matrixIcc`: **interval M-matrices**
  ([Neumaier, Theorem 3.6.5][Neumaier1990]): `(sup M)⁻¹ ≤ A⁻¹ ≤ (inf M)⁻¹` for `A ∈ M`.
* `ConvexAnalysis.IntervalArith.isInversePositive_iff`: **Kuttler's theorem**
  ([Neumaier, Proposition 3.6.6][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.IsInversePositive.exists_isLeast`,
  `ConvexAnalysis.IntervalArith.IsInversePositive.exists_isGreatest`,
  `ConvexAnalysis.IntervalArith.IsInversePositive.fst_hull`,
  `ConvexAnalysis.IntervalArith.IsInversePositive.snd_hull`: **the hull for inverse positive
  matrices** ([Neumaier, Theorem 3.6.7][Neumaier1990]): the solution set has a least and a greatest
  element, the solutions of `A(x) x = inf b` and `A(-x) x = sup b`; the special cases `b ≥ 0`,
  `0 ∈ b`, `b ≤ 0` (`ConvexAnalysis.IntervalArith.IsInversePositive.isLeast_isGreatest_of_nonneg`
  and its siblings).
* `ConvexAnalysis.IntervalArith.exists_mem_comparison_eq`,
  `ConvexAnalysis.IntervalArith.comparison_mid_sub_rad_le`,
  `ConvexAnalysis.IntervalArith.comparison_eq_iff`,
  `ConvexAnalysis.IntervalArith.one_sub_mag_le_comparison`,
  `ConvexAnalysis.IntervalArith.comparison_mulVec_abs_le`,
  `ConvexAnalysis.IntervalArith.comparison_anti`: properties of the comparison matrix
  ([Neumaier, Proposition 3.7.1][Neumaier1990], (1), (2), (5), (6), (7)).
* `ConvexAnalysis.IntervalArith.isHMatrix_of_matrixScaledNorm_lt_one`: matrices close to `I` are
  H-matrices ([Neumaier, Proposition 3.7.2][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.isHMatrix_iff_isUnit_comparison`,
  `ConvexAnalysis.IntervalArith.isHMatrix_iff_forall_eq_zero`: **characterizations of
  H-matrices** ([Neumaier, Proposition 3.7.3][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.IsRegular.isHMatrix_of_isLowerTriangular`,
  `ConvexAnalysis.IntervalArith.IsRegular.isHMatrix_of_isUpperTriangular`: regular triangular
  matrices are H-matrices ([Neumaier, Corollary 3.7.4][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.IsHMatrix.mono`, `ConvexAnalysis.IntervalArith.isHMatrix_iff_mid`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.isRegular`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.abs_inv_le`:
  **Ostrowski's theorem** ([Neumaier, Theorem 3.7.5][Neumaier1990]): H-matrices are regular and
  `|A⁻¹| ≤ ⟨M⟩⁻¹` for all `A ∈ M`, with equality for M-matrices
  (`ConvexAnalysis.IntervalArith.IsMMatrix.abs_inv_eq`).
* `ConvexAnalysis.IntervalArith.IsHMatrix.abs_le_of_mem_solutionSet`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.mag_hull_le`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.abs_le_scaledNorm_smul_of_mem_solutionSet`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.abs_inv_le_div`: bounds for the hull and the inverse
  ([Neumaier, Theorem 3.7.7][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.IsHMatrix.solutionSet_subset_box_krawczykInverse`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.hull_le_krawczykInverse`: the Krawczyk inverse encloses
  the solution set and its hull ([Neumaier, Theorem 3.7.8][Neumaier1990]).

## Implementation notes

* **No Perron–Frobenius theory.** Mathlib has neither Perron–Frobenius theory nor a convenient
  spectral radius of real matrices. Neumaier uses the spectral radius in 3.6.3 (iii), 3.6.4
  (iii) ⇒ (i), 3.7.3 (iii) ⇒ (i) and 3.7.5 (ii). Here, a condition `ρ(P) < 1` for a nonnegative
  `P` is replaced by its scaled form `P u < u` for some `u > 0`, which is equivalent by
  [Neumaier, Corollary 3.2.3][Neumaier1990]. Corollary 3.6.4 (iii) ⇒ (i) is proved instead with a
  theorem of the alternative (`ConvexAnalysis.exists_nonneg_vecMul_pos`, from Farkas' lemma
  `ConvexAnalysis.exists_nonneg_mulVec_le_iff`) and the perturbation lemma
  `ConvexAnalysis.IsZMatrix.isMMatrix_of_nonneg`; 3.7.3 (iii) ⇒ (i) then follows.
* The comparison matrix and H-matrices are defined once, for interval matrices; a real matrix `A`
  enters as `A.map .pure` (`ConvexAnalysis.IntervalArith.comparison_map_pure`). Real M-matrices
  are a separate notion, `ConvexAnalysis.IsMMatrix`, linked by
  `ConvexAnalysis.IntervalArith.isMMatrix_map_pure_iff`.
* Neumaier's matrix `|I - M|` is written `(M - 1).map mag` (the two agree), and the scaled norm
  of a matrix is `‖|M| u‖ᵤ`, the operator norm of `‖·‖ᵤ` for thin `M`. The Krawczyk inverse of
  Theorem 3.7.8 has the interval vector `b` itself as its first summand, as in Neumaier.
* For Gaussian elimination, principal submatrices and transposes of M- and H-matrices are again
  M- and H-matrices (`ConvexAnalysis.IsMMatrix.submatrix`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.submatrix`, `ConvexAnalysis.IsMMatrix.transpose`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.transpose`).
* The sublinearity of the Krawczyk inverse and Theorem 3.6.8 (the hull inverse of an inverse
  positive matrix is regular) are not formalized; nor are Proposition 3.7.1 (3), (4) (with the
  distance `q` and a general `B`) and Example 3.7.6.
* **Remarks on the text.** (1) In [Neumaier, Example 3.6.2][Neumaier1990] the worked numbers are
  off: the tridiagonal matrix `A = tridiag(-1, 2, -1)` and `uᵢ = (i + 1)(n + 1 - i)` give
  `A u = (n + 3, 2, …, 2, 2)` for `n ≥ 2`, not `(n + 3, 2, …, 2, n + 3)` as stated;
  `uᵢ = i (n + 1 - i) + n + 1` gives the stated vector. The conclusion (`A` is an M-matrix) stands
  (`ConvexAnalysis.tridiagonal_mulVec_three` for `n = 3`).
  (2) [Neumaier, Proposition 3.1.11][Neumaier1990], (31) there, read literally, claims equality in
  `⟨M⟩ ≥ ⟨M̌⟩ - rad M` iff `0 ∉ Mᵢᵢ` for all `i`; the "only if" fails for `M = ([0, 2])`
  (`ConvexAnalysis.IntervalArith.comparison_eq_mid_sub_rad_zero_two`). The proof refers to the
  scalar rule [Neumaier, Proposition 1.6.2][Neumaier1990], (10) there, which has "iff
  `0 ∉ int(a)`" with the open interior `(inf a, sup a)`; with this `int` the statement is correct
  (`ConvexAnalysis.IntervalArith.comparison_eq_iff`: `rad Mᵢᵢ ≤ |M̌ᵢᵢ|`), and Proposition
  3.7.1 (2) restates it with "if" only.
  (3) [Neumaier, Section 3.7][Neumaier1990], after (9), calls the matrix of Example 3.4.1
  "diagonally dominant, and hence an M-matrix"; its off-diagonal entries are `[-1, 1]`, so this is
  evidently a misprint for "H-matrix", as the next paragraph has it
  (`ConvexAnalysis.IntervalArith.not_isMMatrix_butterfly`,
  `ConvexAnalysis.IntervalArith.isStrictlyDiagDominant_butterfly`).
* Mathlib search (December 2026): Mathlib has no M-matrices, H-matrices, comparison matrices,
  inverse positive matrices or interval matrices, and no open pull request on them (search terms
  "M-matrix", "H-matrix", "comparison matrix", "inverse positive", "diagonally dominant",
  "spectral radius matrix", "Levy-Desplanques"). The Perron–Frobenius theorem is the subject of
  the open pull requests #39914, #39919, #39920, #39921, #39922, #39923 and #39925. Mathlib has the
  Levy–Desplanques theorem `Matrix.det_ne_zero_of_sum_row_lt_diag`, which
  `ConvexAnalysis.IntervalArith.IsHMatrix.isUnit_of_map_pure` extends from strictly diagonally
  dominant matrices to real H-matrices. optlib has nothing on the topic. ReasBook has the
  invertibility of strictly and of irreducibly diagonally dominant matrices ([Sun–Yuan, Theorem
  1.2.13][SunYuan2006]); a text search of its version branches (2026-12-26) found no M- or
  H-matrices.

## References

* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Sections 3.6 and 3.7.
* [J. R. Kuttler, *A fourth-order finite-difference approximation for the fixed membrane
  eigenproblem*][Kuttler1971], Math. Comp. 25, 1971.

## Tags

M-matrix, H-matrix, Z-matrix, comparison matrix, inverse positive matrix, interval matrix,
Ostrowski's theorem, Kuttler's theorem, Krawczyk inverse, diagonal dominance
-/

@[expose] public section

open Set Matrix Filter Topology

namespace ConvexAnalysis

/-! ### Nonnegative matrices -/

section Nonneg

variable {m n : Type*} [Fintype n]

/-- A nonnegative matrix is monotone on vectors. -/
theorem mulVec_le_mulVec_of_nonneg {P : Matrix m n ℝ} (hP : ∀ i k, 0 ≤ P i k) {x y : n → ℝ}
    (h : x ≤ y) : P *ᵥ x ≤ P *ᵥ y :=
  fun i ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h k) (hP i k)

/-- Entrywise larger matrices give larger products with nonnegative vectors. -/
theorem mulVec_le_mulVec_of_le {P Q : Matrix m n ℝ} (h : ∀ i k, P i k ≤ Q i k) {x : n → ℝ}
    (hx : 0 ≤ x) : P *ᵥ x ≤ Q *ᵥ x :=
  fun i ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h i k) (hx k)

/-- A nonnegative matrix maps nonnegative vectors to nonnegative vectors. -/
theorem mulVec_nonneg {P : Matrix m n ℝ} (hP : ∀ i k, 0 ≤ P i k) {x : n → ℝ} (hx : 0 ≤ x) :
    0 ≤ P *ᵥ x := by
  simpa using mulVec_le_mulVec_of_nonneg hP hx

/-- The product of nonnegative matrices is nonnegative. -/
theorem mul_nonneg_of_nonneg {p : Type*} {P : Matrix m n ℝ} {Q : Matrix n p ℝ}
    (hP : ∀ i k, 0 ≤ P i k) (hQ : ∀ i k, 0 ≤ Q i k) (i : m) (k : p) : 0 ≤ (P * Q) i k :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP i j) (hQ j k)

/-- `|P x| ≤ |P| |x|`. -/
theorem abs_mulVec_le (P : Matrix m n ℝ) (x : n → ℝ) : |P *ᵥ x| ≤ P.map abs *ᵥ |x| := fun i ↦ by
  simp only [Pi.abs_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, ← abs_mul]
  exact Finset.abs_sum_le_sum_abs _ _

variable [DecidableEq n]

/-- An invertible nonnegative matrix maps positive vectors to positive vectors: no row of it is
zero ([Neumaier, Proposition 3.6.3][Neumaier1990], proof of (ii)). -/
theorem pos_mulVec_of_isUnit_of_nonneg {P : Matrix n n ℝ} (hu : IsUnit P) (hP : ∀ i k, 0 ≤ P i k)
    {x : n → ℝ} (hx : ∀ i, 0 < x i) (i : n) : 0 < (P *ᵥ x) i := by
  obtain ⟨k, hk⟩ : ∃ k, P i k ≠ 0 := by
    by_contra! h
    have h1 := congrFun (congrFun
      (Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det _).1 hu)) i) i
    simp [Matrix.mul_apply, h] at h1
  calc 0 < P i k * x k := mul_pos (lt_of_le_of_ne (hP i k) (Ne.symm hk)) (hx k)
    _ ≤ (P *ᵥ x) i := Finset.single_le_sum (f := fun k ↦ P i k * x k)
        (fun j _ ↦ mul_nonneg (hP i j) (hx j).le) (Finset.mem_univ k)

/-- **Comparison of inverses**: if `A ≤ B` entrywise and both have nonnegative inverses, then
`B⁻¹ ≤ A⁻¹` entrywise, since `B⁻¹ - A⁻¹ = B⁻¹ (A - B) A⁻¹`. -/
theorem inv_le_inv_of_le {A B : Matrix n n ℝ} (hA : IsUnit A) (hB : IsUnit B)
    (hA0 : ∀ i k, 0 ≤ A⁻¹ i k) (hB0 : ∀ i k, 0 ≤ B⁻¹ i k) (hAB : ∀ i k, A i k ≤ B i k)
    (i k : n) : B⁻¹ i k ≤ A⁻¹ i k := by
  have hdA := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have hdB := (Matrix.isUnit_iff_isUnit_det _).1 hB
  have h : B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hdB, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdA, Matrix.one_mul, Matrix.mul_one]
  rw [← sub_nonpos, ← Matrix.sub_apply, h, Matrix.mul_apply]
  refine Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonpos_of_nonneg ?_ (hA0 l k)
  rw [Matrix.mul_apply]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hB0 i j)
    (sub_nonpos.2 (hAB j l))

end Nonneg

/-! ### Real M-matrices -/

section Real

variable {m n : Type*} {A B P : Matrix n n ℝ} {u x : n → ℝ}

/-- A **Z-matrix**: a square real matrix whose off-diagonal entries are nonpositive, the sign
condition of M-matrices. -/
def IsZMatrix (A : Matrix n n ℝ) : Prop := ∀ i k, i ≠ k → A i k ≤ 0

/-- The transpose of a Z-matrix is a Z-matrix. -/
theorem IsZMatrix.transpose (hA : IsZMatrix A) : IsZMatrix Aᵀ :=
  fun i k hik ↦ hA k i (Ne.symm hik)

variable [Fintype n]

/-- An **M-matrix** ([Neumaier, Section 3.6][Neumaier1990]): a Z-matrix `A` with `A u > 0` for some
`u > 0` (both componentwise strict). -/
def IsMMatrix (A : Matrix n n ℝ) : Prop :=
  IsZMatrix A ∧ ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (A *ᵥ u) i

/-- **The minimum principle for Z-matrices**: if `A` is a Z-matrix with `A u > 0` for some `u > 0`,
then `A x ≥ 0` implies `x ≥ 0`. At an index `i` where `xᵢ / uᵢ = t` is least, `t < 0` would give
`(A x)ᵢ ≤ t (A u)ᵢ < 0`. -/
theorem IsZMatrix.nonneg_of_mulVec_nonneg (hA : IsZMatrix A) (hu : ∀ i, 0 < u i)
    (hAu : ∀ i, 0 < (A *ᵥ u) i) (hx : 0 ≤ A *ᵥ x) : 0 ≤ x := by
  by_contra h
  obtain ⟨j, hj⟩ : ∃ j, x j < 0 := by
    by_contra! h'
    exact h h'
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_min_image Finset.univ (fun k ↦ x k / u k) ⟨j, Finset.mem_univ j⟩
  set t := x i / u i
  have ht : t < 0 := (hi j (Finset.mem_univ j)).trans_lt (div_neg_of_neg_of_pos hj (hu j))
  have hle : ∀ k, t * u k ≤ x k := fun k ↦ (le_div_iff₀ (hu k)).1 (hi k (Finset.mem_univ k))
  have hxi : x i = t * u i := by simp [t, div_mul_cancel₀ _ (hu i).ne']
  have : (A *ᵥ x) i ≤ (A *ᵥ (t • u)) i := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases eq_or_ne i k with rfl | hik
    · simp [hxi]
    · simpa using mul_le_mul_of_nonpos_left (hle k) (hA i k hik)
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
  have hxi' : 0 ≤ (A *ᵥ x) i := hx i
  linarith [mul_neg_of_neg_of_pos ht (hAu i)]

/-- An M-matrix is a Z-matrix. -/
theorem IsMMatrix.isZMatrix (h : IsMMatrix A) : IsZMatrix A := h.1

/-- **Inverse nonnegativity of M-matrices**, vector form: `A x ≥ 0` implies `x ≥ 0`. -/
theorem IsMMatrix.nonneg_of_mulVec_nonneg (h : IsMMatrix A) (hx : 0 ≤ A *ᵥ x) : 0 ≤ x := by
  obtain ⟨hZ, u, hu, hAu⟩ := h
  exact hZ.nonneg_of_mulVec_nonneg hu hAu hx

/-- A Z-matrix with `A x > 0` for some `x ≥ 0` (not necessarily positive) is an M-matrix: `x + ε`
works for small `ε > 0`. -/
theorem IsZMatrix.isMMatrix_of_nonneg (hA : IsZMatrix A) (hx : 0 ≤ x)
    (hAx : ∀ i, 0 < (A *ᵥ x) i) : IsMMatrix A := by
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, 0 < (A *ᵥ (x + ε • fun _ ↦ (1 : ℝ))) i := by
    refine eventually_all.2 fun i ↦ ?_
    have hc : Continuous fun ε : ℝ ↦ (A *ᵥ x) i + ε * (A *ᵥ fun _ ↦ (1 : ℝ)) i :=
      continuous_const.add (continuous_id.mul continuous_const)
    have := hc.continuousAt (x := 0) |>.eventually (lt_mem_nhds (by simpa using hAx i))
    filter_upwards [this] with ε hε
    simpa [mulVec_add, mulVec_smul] using hε
  obtain ⟨ε, hε, hεpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨hA, x + ε • fun _ ↦ 1, fun i ↦ by simpa using add_pos_of_nonneg_of_pos (hx i) hεpos, hε⟩

variable [DecidableEq n]

omit [DecidableEq n] in
/-- An M-matrix has a trivial kernel. -/
theorem IsMMatrix.eq_zero_of_mulVec_eq_zero (h : IsMMatrix A) (hx : A *ᵥ x = 0) : x = 0 := by
  refine le_antisymm ?_ (h.nonneg_of_mulVec_nonneg hx.ge)
  have := h.nonneg_of_mulVec_nonneg (x := -x) (by rw [mulVec_neg, hx, neg_zero])
  simpa using this

/-- **M-matrices are regular** ([Neumaier, Proposition 3.6.3 (i)][Neumaier1990]). -/
theorem IsMMatrix.isUnit (h : IsMMatrix A) : IsUnit A :=
  mulVec_injective_iff_isUnit.1 fun x y hxy ↦ sub_eq_zero.1 <|
    h.eq_zero_of_mulVec_eq_zero (by rw [mulVec_sub, hxy, sub_self])

/-- **The diagonal of an M-matrix is positive**
([Neumaier, Proposition 3.6.3 (i)][Neumaier1990]). -/
theorem IsMMatrix.diag_pos (h : IsMMatrix A) (i : n) : 0 < A i i := by
  obtain ⟨hZ, u, hu, hAu⟩ := h
  have hle : (A *ᵥ u) i ≤ A i i * u i := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have : ∑ k ∈ Finset.univ.erase i, A i k * u k ≤ 0 := Finset.sum_nonpos fun k hk ↦
      mul_nonpos_of_nonpos_of_nonneg (hZ i k (Finset.ne_of_mem_erase hk).symm) (hu k).le
    linarith
  exact pos_of_mul_pos_left ((hAu i).trans_le hle) (hu i).le

/-- **The inverse of an M-matrix is nonnegative**
([Neumaier, Proposition 3.6.3 (i)][Neumaier1990]). -/
theorem IsMMatrix.inv_nonneg (h : IsMMatrix A) (i k : n) : 0 ≤ A⁻¹ i k := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit
  have hx : 0 ≤ A *ᵥ (A⁻¹ *ᵥ Pi.single k 1) := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]
    intro j
    by_cases hj : j = k <;> simp [hj]
  simpa [mulVec_single_one] using h.nonneg_of_mulVec_nonneg hx i

/-- **The inverse of an M-matrix maps positive vectors to positive vectors**
([Neumaier, Proposition 3.6.3 (ii)][Neumaier1990]): `x > 0` implies `A⁻¹ x > 0`. -/
theorem IsMMatrix.inv_mulVec_pos (h : IsMMatrix A) (hx : ∀ i, 0 < x i) (i : n) :
    0 < (A⁻¹ *ᵥ x) i :=
  pos_mulVec_of_isUnit_of_nonneg (isUnit_nonsing_inv_iff.2 h.isUnit) h.inv_nonneg hx i

/-- For an M-matrix `A`, `A x ≤ y` implies `x ≤ A⁻¹ y`. -/
theorem IsMMatrix.le_inv_mulVec (h : IsMMatrix A) {y : n → ℝ} (hx : A *ᵥ x ≤ y) :
    x ≤ A⁻¹ *ᵥ y := by
  have := mulVec_le_mulVec_of_nonneg h.inv_nonneg hx
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit),
    one_mulVec] at this

/-- **Perturbation of an M-matrix** ([Neumaier, Proposition 3.6.3 (iii)][Neumaier1990]): for an
M-matrix `A` and a nonnegative `B`, the matrix `A - B` is an M-matrix iff `A⁻¹ B u < u` for some
`u > 0`. Neumaier states the right side as `ρ(A⁻¹ B) < 1`; for the nonnegative matrix `A⁻¹ B` the
two are equivalent by Perron–Frobenius ([Neumaier, Corollary 3.2.3][Neumaier1990], (5) there), which
is not in Mathlib, so the scaled form is the statement here. -/
theorem IsMMatrix.sub_iff (h : IsMMatrix A) (hB : ∀ i k, 0 ≤ B i k) :
    IsMMatrix (A - B) ↔ ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, ((A⁻¹ * B) *ᵥ u) i < u i := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit
  constructor
  · rintro ⟨-, u, hu, hABu⟩
    refine ⟨u, hu, fun i ↦ ?_⟩
    have := h.inv_mulVec_pos hABu i
    rwa [sub_mulVec, mulVec_sub, mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec,
      mulVec_mulVec, Pi.sub_apply, sub_pos] at this
  · rintro ⟨u, hu, hPu⟩
    have hP : ∀ i k, 0 ≤ (A⁻¹ * B) i k := mul_nonneg_of_nonneg h.inv_nonneg hB
    have hIP : IsMMatrix (1 - A⁻¹ * B) := by
      refine ⟨fun i k hik ↦ ?_, u, hu, fun i ↦ ?_⟩
      · simpa [Matrix.one_apply_ne hik] using hP i k
      · simpa [sub_mulVec] using hPu i
    have hv : ∀ i, 0 < (A⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i := h.inv_mulVec_pos fun _ ↦ one_pos
    refine ⟨fun i k hik ↦ ?_, (1 - A⁻¹ * B)⁻¹ *ᵥ (A⁻¹ *ᵥ fun _ ↦ 1),
      hIP.inv_mulVec_pos hv, fun i ↦ ?_⟩
    · simpa using (h.isZMatrix i k hik).trans' (sub_le_self _ (hB i k))
    · have hAB : A - B = A * (1 - A⁻¹ * B) := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd,
          Matrix.one_mul]
      rw [hAB, ← mulVec_mulVec, mulVec_mulVec (M := 1 - A⁻¹ * B),
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hIP.isUnit), one_mulVec,
        mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]
      exact one_pos

/-- For a nonnegative `P`, `I - P` is an M-matrix iff `P u < u` for some `u > 0`; this is the
scaled form of `ρ(P) < 1` ([Neumaier, Corollary 3.2.3][Neumaier1990], (5) there, and
Lemma 3.6.1). -/
theorem isMMatrix_one_sub_iff (hP : ∀ i k, 0 ≤ P i k) :
    IsMMatrix (1 - P) ↔ ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, (P *ᵥ u) i < u i := by
  constructor
  · rintro ⟨-, u, hu, hPu⟩
    exact ⟨u, hu, fun i ↦ by simpa [sub_mulVec] using hPu i⟩
  · rintro ⟨u, hu, hPu⟩
    refine ⟨fun i k hik ↦ ?_, u, hu, fun i ↦ ?_⟩
    · simpa [Matrix.one_apply_ne hik] using hP i k
    · simpa [sub_mulVec] using hPu i

omit [DecidableEq n] in
/-- **A theorem of the alternative**: if `A u ≤ 0` with `u ≥ 0` only for `u = 0`, then `yᵀ A > 0`
for some `y ≥ 0`. This is Farkas' lemma `ConvexAnalysis.exists_nonneg_mulVec_le_iff` for `-Aᵀ`
and the right-hand side `-e`. -/
theorem exists_nonneg_vecMul_pos [Fintype m] {A : Matrix m n ℝ}
    (h : ∀ u : n → ℝ, 0 ≤ u → A *ᵥ u ≤ 0 → u = 0) :
    ∃ y : m → ℝ, 0 ≤ y ∧ ∀ k, 0 < (y ᵥ* A) k := by
  obtain ⟨y, hy, hAy⟩ := (exists_nonneg_mulVec_le_iff (-Aᵀ) fun _ ↦ (-1 : ℝ)).2 fun u hu hAu ↦ by
    have hu0 : u = 0 := h u hu fun i ↦ by
      have := hAu i
      simp only [vecMul_neg, vecMul_transpose, Pi.zero_apply, Pi.neg_apply] at this
      simpa using this
    simp [hu0]
  refine ⟨y, hy, fun k ↦ ?_⟩
  have := hAy k
  simp only [neg_mulVec, mulVec_transpose, Pi.neg_apply] at this
  linarith

/-- **Characterization of M-matrices** among Z-matrices ([Neumaier, Corollary 3.6.4][Neumaier1990],
(i) ⇔ (ii)): a Z-matrix is an M-matrix iff it is invertible with a nonnegative inverse. -/
theorem IsZMatrix.isMMatrix_iff_inv_nonneg (hA : IsZMatrix A) :
    IsMMatrix A ↔ IsUnit A ∧ ∀ i k, 0 ≤ A⁻¹ i k := by
  refine ⟨fun h ↦ ⟨h.isUnit, h.inv_nonneg⟩, fun ⟨hu, h0⟩ ↦ ⟨hA, A⁻¹ *ᵥ fun _ ↦ 1,
    pos_mulVec_of_isUnit_of_nonneg (isUnit_nonsing_inv_iff.2 hu) h0 fun _ ↦ one_pos, fun i ↦ ?_⟩⟩
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), one_mulVec]
  exact one_pos

/-- The transpose of an M-matrix is an M-matrix. -/
theorem IsMMatrix.transpose (h : IsMMatrix A) : IsMMatrix Aᵀ := by
  refine h.isZMatrix.transpose.isMMatrix_iff_inv_nonneg.2
    ⟨(Matrix.isUnit_transpose _).2 h.isUnit, fun i k ↦ ?_⟩
  rw [← Matrix.transpose_nonsing_inv, transpose_apply]
  exact h.inv_nonneg k i

omit [DecidableEq n] in
/-- **Principal submatrices of M-matrices are M-matrices**: for an injective `e : p → n`,
`A.submatrix e e` is an M-matrix (with `u ∘ e`: the dropped off-diagonal terms are `≤ 0`). -/
theorem IsMMatrix.submatrix {p : Type*} [Fintype p] {e : p → n} (he : Function.Injective e)
    (h : IsMMatrix A) : IsMMatrix (A.submatrix e e) := by
  classical
  obtain ⟨hZ, u, hu, hAu⟩ := h
  refine ⟨fun i k hik ↦ hZ _ _ (he.ne hik), u ∘ e, fun i ↦ hu _, fun i ↦ ?_⟩
  have hsub : (A.submatrix e e *ᵥ (u ∘ e)) i = ∑ k ∈ Finset.univ.image e, A (e i) k * u k := by
    rw [Finset.sum_image fun x _ y _ hxy ↦ he hxy]
    rfl
  have hrest : ∑ k ∈ Finset.univ \ Finset.univ.image e, A (e i) k * u k ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonpos_of_nonneg (hZ _ _ fun hik ↦
      (Finset.mem_sdiff.1 hk).2 (hik ▸ Finset.mem_image_of_mem e (Finset.mem_univ i))) (hu k).le
  have hsplit := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image e))
    (f := fun k ↦ A (e i) k * u k)
  have hpos : 0 < ∑ k, A (e i) k * u k := hAu (e i)
  rw [hsub]
  linarith

/-- **Characterization of M-matrices** among Z-matrices ([Neumaier, Corollary 3.6.4][Neumaier1990],
(i) ⇔ (iii)): a Z-matrix is an M-matrix iff `u ≥ 0`, `A u ≤ 0` imply `u = 0`. Neumaier proves
(iii) ⇒ (i) with Perron–Frobenius; here a theorem of the alternative
(`ConvexAnalysis.exists_nonneg_vecMul_pos`) gives `y ≥ 0` with `Aᵀ y > 0`, so `Aᵀ` and hence `A`
is an M-matrix. -/
theorem IsZMatrix.isMMatrix_iff_forall_eq_zero (hA : IsZMatrix A) :
    IsMMatrix A ↔ ∀ u : n → ℝ, 0 ≤ u → A *ᵥ u ≤ 0 → u = 0 := by
  constructor
  · intro h u hu hAu
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit
    refine le_antisymm ?_ hu
    have := mulVec_le_mulVec_of_nonneg h.inv_nonneg hAu
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec, mulVec_zero] at this
  · intro h
    obtain ⟨y, hy, hyA⟩ := exists_nonneg_vecMul_pos h
    have hAT : IsMMatrix Aᵀ :=
      hA.transpose.isMMatrix_of_nonneg hy fun k ↦ by rw [mulVec_transpose]; exact hyA k
    simpa using hAT.transpose

end Real

/-! ### Interval M-matrices and inverse positive interval matrices -/

namespace IntervalArith

section IntervalM

variable {n : Type*} [Fintype n] {M N : Matrix n n (NonemptyInterval ℝ)}
  {A : Matrix n n ℝ} {b : n → NonemptyInterval ℝ} {x : n → ℝ}

/-- An **interval M-matrix** ([Neumaier, Section 3.6][Neumaier1990]): the lower endpoint matrix
`inf M` is an M-matrix and the upper endpoint matrix `sup M` is a Z-matrix. This is Neumaier's
definition (`Mᵢₖ ≤ 0` for `i ≠ k` and `M u > 0` for some `u > 0`,
`ConvexAnalysis.IntervalArith.isMMatrix_iff`), and it holds iff every `A ∈ M` is an M-matrix
(`ConvexAnalysis.IntervalArith.isMMatrix_iff_forall_mem`). -/
def IsMMatrix (M : Matrix n n (NonemptyInterval ℝ)) : Prop :=
  ConvexAnalysis.IsMMatrix (M.map (·.fst)) ∧ IsZMatrix (M.map (·.snd))

/-- Neumaier's definition of interval M-matrices: `Mᵢₖ ≤ 0` (that is, `sup Mᵢₖ ≤ 0`) for `i ≠ k`,
and `M u > 0` (that is, `inf (M u) > 0`) for some `u > 0`. -/
theorem isMMatrix_iff : IsMMatrix M ↔ (∀ i k, i ≠ k → (M i k).snd ≤ 0) ∧
    ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (mulVec M (fun k ↦ .pure (u k)) i).fst := by
  constructor
  · rintro ⟨⟨-, u, hu, hMu⟩, hZ⟩
    refine ⟨hZ, u, hu, fun i ↦ ?_⟩
    rw [fst_mulVec_pure_of_nonneg M (fun k ↦ (hu k).le)]
    exact hMu i
  · rintro ⟨hZ, u, hu, hMu⟩
    refine ⟨⟨fun i k hik ↦ ((M i k).fst_le_snd).trans (hZ i k hik), u, hu, fun i ↦ ?_⟩, hZ⟩
    rw [← fst_mulVec_pure_of_nonneg M (fun k ↦ (hu k).le)]
    exact hMu i

/-- An interval matrix is an M-matrix iff all its matrices are
([Neumaier, Theorem 3.6.5 (i)][Neumaier1990] and its converse). -/
theorem isMMatrix_iff_forall_mem :
    IsMMatrix M ↔ ∀ A ∈ matrixBox M, ConvexAnalysis.IsMMatrix A := by
  constructor
  · rintro ⟨⟨-, u, hu, hMu⟩, hZ⟩ A hA
    refine ⟨fun i k hik ↦ (hA i k).2.trans (hZ i k hik), u, hu, fun i ↦ ?_⟩
    exact (hMu i).trans_le (mulVec_le_mulVec_of_le (fun i k ↦ (hA i k).1) (fun k ↦ (hu k).le) i)
  · intro h
    exact ⟨h _ (map_fst_mem_matrixBox M), (h _ (map_snd_mem_matrixBox M)).isZMatrix⟩

/-- **The endpoint criterion** ([Neumaier, Theorem 3.6.5 (ii)][Neumaier1990]): `M` is an
M-matrix iff `inf M` and `sup M` are. -/
theorem isMMatrix_iff_fst_snd :
    IsMMatrix M ↔ ConvexAnalysis.IsMMatrix (M.map (·.fst)) ∧
      ConvexAnalysis.IsMMatrix (M.map (·.snd)) := by
  constructor
  · intro h
    rw [isMMatrix_iff_forall_mem] at h
    exact ⟨h _ (map_fst_mem_matrixBox M), h _ (map_snd_mem_matrixBox M)⟩
  · exact fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.isZMatrix⟩

/-- **Interval matrices contained in an M-matrix are M-matrices**
([Neumaier, Theorem 3.6.5 (i)][Neumaier1990]). -/
theorem IsMMatrix.mono (h : IsMMatrix M) (hNM : ∀ i k, N i k ≤ M i k) : IsMMatrix N := by
  rw [isMMatrix_iff_forall_mem] at h ⊢
  exact fun A hA ↦ h A (matrixBox_mono hNM hA)

/-- The matrices of an interval M-matrix are M-matrices
([Neumaier, Theorem 3.6.5 (i)][Neumaier1990]). -/
theorem IsMMatrix.isMMatrix_of_mem (h : IsMMatrix M) (hA : A ∈ matrixBox M) :
    ConvexAnalysis.IsMMatrix A :=
  isMMatrix_iff_forall_mem.1 h A hA

variable [DecidableEq n]

/-- **Interval M-matrices are regular** ([Neumaier, Theorem 3.6.5 (iii)][Neumaier1990]). -/
theorem IsMMatrix.isRegular (h : IsMMatrix M) : IntervalArith.IsRegular M :=
  isRegular_iff_forall_isUnit.2 fun _ hA ↦ (h.isMMatrix_of_mem hA).isUnit

/-- An interval matrix is **inverse positive** ([Neumaier, Section 3.6][Neumaier1990]) if it is
regular and all inverses of its matrices are nonnegative. -/
def IsInversePositive (M : Matrix n n (NonemptyInterval ℝ)) : Prop :=
  IntervalArith.IsRegular M ∧ ∀ A ∈ matrixBox M, ∀ i k, 0 ≤ A⁻¹ i k

/-- **Kuttler's theorem** ([Neumaier, Proposition 3.6.6][Neumaier1990], attributed there to
[Kuttler][Kuttler1971]): an interval matrix is inverse positive iff its endpoint matrices `inf M`
and `sup M` are invertible with nonnegative inverses. -/
theorem isInversePositive_iff :
    IsInversePositive M ↔ (IsUnit (M.map (·.fst)) ∧ ∀ i k, 0 ≤ (M.map (·.fst))⁻¹ i k) ∧
      (IsUnit (M.map (·.snd)) ∧ ∀ i k, 0 ≤ (M.map (·.snd))⁻¹ i k) := by
  constructor
  · rintro ⟨hreg, h0⟩
    exact ⟨⟨hreg.isUnit (map_fst_mem_matrixBox M), h0 _ (map_fst_mem_matrixBox M)⟩,
      ⟨hreg.isUnit (map_snd_mem_matrixBox M), h0 _ (map_snd_mem_matrixBox M)⟩⟩
  · rintro ⟨⟨hl, hl0⟩, ⟨hu, hu0⟩⟩
    set L := M.map (·.fst)
    set U := M.map (·.snd)
    have hdU := (Matrix.isUnit_iff_isUnit_det _).1 hu
    have hdL := (Matrix.isUnit_iff_isUnit_det _).1 hl
    -- `B = U⁻¹ A` is an M-matrix for every `A ∈ M`, with `u = L⁻¹ 1`
    have key : ∀ A ∈ matrixBox M, ConvexAnalysis.IsMMatrix (U⁻¹ * A) := by
      intro A hA
      refine ⟨fun i k hik ↦ ?_, L⁻¹ *ᵥ fun _ ↦ 1,
        pos_mulVec_of_isUnit_of_nonneg (isUnit_nonsing_inv_iff.2 hl) hl0 fun _ ↦ one_pos,
        fun i ↦ ?_⟩
      · have h1 : (U⁻¹ * A) i k ≤ (U⁻¹ * U) i k := by
          simp only [Matrix.mul_apply]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hA j k).2 (hu0 i j)
        rwa [Matrix.nonsing_inv_mul _ hdU, Matrix.one_apply_ne hik] at h1
      · have h1 : (U⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) ≤ (U⁻¹ * A) *ᵥ (L⁻¹ *ᵥ fun _ ↦ 1) := by
          rw [← mulVec_mulVec]
          refine mulVec_le_mulVec_of_nonneg hu0 ?_
          have h2 := mulVec_le_mulVec_of_le (P := L) (fun i k ↦ (hA i k).1)
            (x := L⁻¹ *ᵥ fun _ ↦ 1)
            (mulVec_nonneg hl0 fun _ ↦ zero_le_one)
          rwa [mulVec_mulVec (M := L), Matrix.mul_nonsing_inv _ hdL, one_mulVec] at h2
        exact (pos_mulVec_of_isUnit_of_nonneg (isUnit_nonsing_inv_iff.2 hu) hu0
          (fun _ ↦ one_pos) i).trans_le (h1 i)
    have hunit : ∀ A ∈ matrixBox M, IsUnit A := by
      intro A hA
      have := (key A hA).isUnit
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at this
      exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)
    refine ⟨isRegular_iff_forall_isUnit.2 hunit, fun A hA i k ↦ ?_⟩
    have hA' : A⁻¹ = (U⁻¹ * A)⁻¹ * U⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hdU, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdU, Matrix.mul_one]
    rw [hA']
    exact mul_nonneg_of_nonneg (key A hA).inv_nonneg hu0 i k

/-- **The inverses of an inverse positive interval matrix** lie between the inverses of the
endpoint matrices: `(sup M)⁻¹ ≤ A⁻¹ ≤ (inf M)⁻¹` for `A ∈ M`, so the interval matrix of the
inverses is `[(sup M)⁻¹, (inf M)⁻¹]`, its bounds being attained at `A = sup M` and `A = inf M`
([Neumaier, Proposition 3.6.6][Neumaier1990]). -/
theorem IsInversePositive.inv_mem_matrixIcc (h : IsInversePositive M) (hA : A ∈ matrixBox M) :
    A⁻¹ ∈ matrixIcc (M.map (·.snd))⁻¹ (M.map (·.fst))⁻¹ := mem_matrixIcc.2 fun i k ↦
  ⟨inv_le_inv_of_le (h.1.isUnit hA) (h.1.isUnit (map_snd_mem_matrixBox M)) (h.2 A hA)
      (h.2 _ (map_snd_mem_matrixBox M)) (fun i k ↦ (hA i k).2) i k,
    inv_le_inv_of_le (h.1.isUnit (map_fst_mem_matrixBox M)) (h.1.isUnit hA)
      (h.2 _ (map_fst_mem_matrixBox M)) (h.2 A hA) (fun i k ↦ (hA i k).1) i k⟩

/-- **Interval M-matrices are inverse positive** ([Neumaier, Theorem 3.6.5 (iii)][Neumaier1990]). -/
theorem IsMMatrix.isInversePositive (h : IsMMatrix M) : IsInversePositive M :=
  ⟨h.isRegular, fun _ hA ↦ (h.isMMatrix_of_mem hA).inv_nonneg⟩

/-- **The inverse of an interval M-matrix** ([Neumaier, Theorem 3.6.5 (iii)][Neumaier1990], (2)
there): `(sup M)⁻¹ ≤ A⁻¹ ≤ (inf M)⁻¹` for `A ∈ M`; the bounds are nonnegative by
`ConvexAnalysis.IsMMatrix.inv_nonneg` (`sup M`, `inf M` are M-matrices). -/
theorem IsMMatrix.inv_mem_matrixIcc (h : IsMMatrix M) (hA : A ∈ matrixBox M) :
    A⁻¹ ∈ matrixIcc (M.map (·.snd))⁻¹ (M.map (·.fst))⁻¹ :=
  h.isInversePositive.inv_mem_matrixIcc hA

/-! ### The hull of the solution set for inverse positive matrices -/

/-- An antitone sequence of finite sets stops decreasing at some step. -/
theorem exists_succ_eq_of_antitone {α : Type*} {S : ℕ → Finset α} (h : ∀ l, S (l + 1) ⊆ S l) :
    ∃ l, S (l + 1) = S l := by
  by_contra! hne
  have hcard : ∀ l, (S l).card + l ≤ (S 0).card := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h l, hne l⟩)
      omega
  have := hcard ((S 0).card + 1)
  omega

omit [DecidableEq n] in
/-- The solutions for `-b` are the negatives of the solutions for `b`. -/
theorem mem_solutionSet_neg_iff : x ∈ solutionSet M (-b) ↔ -x ∈ solutionSet M b := by
  simp only [mem_solutionSet]
  refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_box, mulVec_neg, Pi.neg_apply, NonemptyInterval.mem_def,
    NonemptyInterval.fst_neg, NonemptyInterval.snd_neg]
  exact forall_congr' fun i ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Neumaier's matrix `A(x) ∈ M` ([Neumaier, Theorem 3.6.7][Neumaier1990], proof): its column `k`
is that of `sup M` if `xₖ ≥ 0` and that of `inf M` otherwise, so that `A x ≤ A(x) x` for all
`A ∈ M`. -/
noncomputable def signMatrix (M : Matrix n n (NonemptyInterval ℝ)) (x : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i k ↦ if 0 ≤ x k then (M i k).snd else (M i k).fst

omit [Fintype n] [DecidableEq n] in
/-- `A(x)` belongs to `M`. -/
theorem signMatrix_mem_matrixBox (M : Matrix n n (NonemptyInterval ℝ)) (x : n → ℝ) :
    signMatrix M x ∈ matrixBox M := fun i k ↦ by
  simp only [signMatrix, Matrix.of_apply]
  split_ifs
  exacts [snd_mem _, fst_mem _]

omit [DecidableEq n] in
/-- `A x ≤ A(x) x` for all `A ∈ M` ([Neumaier, Theorem 3.6.7][Neumaier1990], (6) there). -/
theorem mulVec_le_signMatrix_mulVec (hA : A ∈ matrixBox M) (x : n → ℝ) :
    A *ᵥ x ≤ signMatrix M x *ᵥ x := fun i ↦ Finset.sum_le_sum fun k _ ↦ by
  simp only [signMatrix, Matrix.of_apply]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (hA i k).2 h
  · exact mul_le_mul_of_nonpos_right (hA i k).1 (not_le.1 h).le

omit [Fintype n] [DecidableEq n] in
/-- `A(x)` depends only on the signs of `x`. -/
theorem signMatrix_congr {y : n → ℝ} (h : ∀ k, 0 ≤ x k ↔ 0 ≤ y k) :
    signMatrix M x = signMatrix M y := by
  ext i k
  simp [signMatrix, h k]

omit [DecidableEq n] in
/-- For `x ≥ 0`, `A(x) x = (sup M) x`. -/
theorem signMatrix_mulVec_of_nonneg (hx : 0 ≤ x) : signMatrix M x *ᵥ x = M.map (·.snd) *ᵥ x := by
  ext i
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [signMatrix, Matrix.of_apply, Matrix.map_apply]
  split_ifs with h
  · rfl
  · exact absurd (hx k) h

omit [DecidableEq n] in
/-- For `x ≤ 0`, `A(x) x = (inf M) x`. -/
theorem signMatrix_mulVec_of_nonpos (hx : x ≤ 0) : signMatrix M x *ᵥ x = M.map (·.fst) *ᵥ x := by
  ext i
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [signMatrix, Matrix.of_apply, Matrix.map_apply]
  split_ifs with h
  · have : x k = 0 := le_antisymm (hx k) h
    rw [this, mul_zero, mul_zero]
  · rfl

omit [DecidableEq n] in
/-- For `x ≥ 0`, `A(-x) x = (inf M) x`. -/
theorem signMatrix_neg_mulVec_of_nonneg (hx : 0 ≤ x) :
    signMatrix M (-x) *ᵥ x = M.map (·.fst) *ᵥ x := by
  have := signMatrix_mulVec_of_nonpos (M := M) (neg_nonpos.2 hx)
  rwa [mulVec_neg, mulVec_neg, neg_inj] at this

omit [DecidableEq n] in
/-- For `x ≤ 0`, `A(-x) x = (sup M) x`. -/
theorem signMatrix_neg_mulVec_of_nonpos (hx : x ≤ 0) :
    signMatrix M (-x) *ᵥ x = M.map (·.snd) *ᵥ x := by
  have := signMatrix_mulVec_of_nonneg (M := M) (neg_nonneg.2 hx)
  rwa [mulVec_neg, mulVec_neg, neg_inj] at this

/-- The least solution ([Neumaier, Theorem 3.6.7][Neumaier1990], (7) there): for an inverse
positive `M`, a solution of `A(x) x = inf b` is the least element of `Σ(M, b)`. -/
theorem IsInversePositive.isLeast_of_signMatrix_mulVec_eq (h : IsInversePositive M)
    (hx : signMatrix M x *ᵥ x = (·.fst) ∘ b) : IsLeast (solutionSet M b) x := by
  refine ⟨⟨signMatrix M x, signMatrix_mem_matrixBox M x, ?_⟩, ?_⟩
  · rw [hx]
    exact mem_box.2 fun i ↦ fst_mem _
  · rintro y ⟨A, hA, hy⟩
    have h1 : A *ᵥ x ≤ A *ᵥ y := fun i ↦ (mulVec_le_signMatrix_mulVec hA x i).trans
      (by rw [hx]; exact (mem_box.1 hy i).1)
    have h2 := mulVec_le_mulVec_of_nonneg (h.2 A hA) h1
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (h.1.isUnit hA)
    rwa [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec, one_mulVec] at h2

/-- The greatest solution ([Neumaier, Theorem 3.6.7][Neumaier1990]): for an inverse positive `M`,
a solution of `A(-x) x = sup b` is the greatest element of `Σ(M, b)`. -/
theorem IsInversePositive.isGreatest_of_signMatrix_mulVec_eq (h : IsInversePositive M)
    (hx : signMatrix M (-x) *ᵥ x = (·.snd) ∘ b) : IsGreatest (solutionSet M b) x := by
  have hl : IsLeast (solutionSet M (-b)) (-x) := by
    refine h.isLeast_of_signMatrix_mulVec_eq ?_
    rw [mulVec_neg, hx]
    ext i
    simp
  refine ⟨?_, fun y hy ↦ ?_⟩
  · simpa using mem_solutionSet_neg_iff.1 hl.1
  · have := hl.2 ((mem_solutionSet_neg_iff (x := -y)).2 (by simpa using hy))
    exact neg_le_neg_iff.1 this

/-- **Existence of the least solution** ([Neumaier, Theorem 3.6.7][Neumaier1990], proof): for an
inverse positive `M`, the iteration `x ↦ A(x)⁻¹ inf b` decreases on `Σ(M, b)`, its sign pattern
can change at most `n` times, and when it stops changing the iterate solves `A(x) x = inf b`. -/
theorem IsInversePositive.exists_signMatrix_mulVec_eq (h : IsInversePositive M)
    (b : n → NonemptyInterval ℝ) : ∃ x, signMatrix M x *ᵥ x = (·.fst) ∘ b := by
  set c : n → ℝ := (·.fst) ∘ b
  have hE : ∀ x, IsUnit (signMatrix M x).det := fun x ↦
    (Matrix.isUnit_iff_isUnit_det _).1 (h.1.isUnit (signMatrix_mem_matrixBox M x))
  set T : (n → ℝ) → n → ℝ := fun x ↦ (signMatrix M x)⁻¹ *ᵥ c
  have hTE : ∀ x, signMatrix M x *ᵥ T x = c := fun x ↦ by
    simp only [T, mulVec_mulVec, Matrix.mul_nonsing_inv _ (hE x), one_mulVec]
  have hT : ∀ x, T x ∈ solutionSet M b := fun x ↦
    ⟨signMatrix M x, signMatrix_mem_matrixBox M x, by rw [hTE]; exact mem_box.2 fun i ↦ fst_mem _⟩
  have hTle : ∀ x ∈ solutionSet M b, T x ≤ x := by
    rintro x ⟨A, hA, hx⟩
    have h1 : c ≤ signMatrix M x *ᵥ x := fun i ↦
      (mem_box.1 hx i).1.trans (mulVec_le_signMatrix_mulVec hA x i)
    have h2 := mulVec_le_mulVec_of_nonneg (h.2 _ (signMatrix_mem_matrixBox M x)) h1
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ (hE x), one_mulVec] at h2
  set s : ℕ → n → ℝ := fun l ↦ T^[l + 1] 0
  have hs : ∀ l, s (l + 1) = T (s l) := fun l ↦ Function.iterate_succ_apply' T (l + 1) 0
  have hsmem : ∀ l, s l ∈ solutionSet M b := fun l ↦ by
    simp only [s, Function.iterate_succ_apply']
    exact hT _
  set S : ℕ → Finset n := fun l ↦ Finset.univ.filter fun k ↦ 0 ≤ s l k
  have hS : ∀ l, S (l + 1) ⊆ S l := fun l k hk ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans (by rw [hs]; exact hTle _ (hsmem l) k)
  obtain ⟨l, hl⟩ := exists_succ_eq_of_antitone hS
  refine ⟨s (l + 1), ?_⟩
  have hsign : signMatrix M (s (l + 1)) = signMatrix M (s l) := signMatrix_congr fun k ↦ by
    have := congrArg (k ∈ ·) hl
    simpa [S] using this
  rw [hsign, hs]
  exact hTE _

/-- **The hull of the solution set of an inverse positive interval matrix**
([Neumaier, Theorem 3.6.7][Neumaier1990], (4) and (7) there): `Σ(M, b)` has a least element `x`,
the solution of `A(x) x = inf b`, which is the vector of lower endpoints of `Mᴴ b`. -/
theorem IsInversePositive.exists_isLeast (h : IsInversePositive M) (b : n → NonemptyInterval ℝ) :
    ∃ x, signMatrix M x *ᵥ x = (·.fst) ∘ b ∧ IsLeast (solutionSet M b) x :=
  let ⟨x, hx⟩ := h.exists_signMatrix_mulVec_eq b
  ⟨x, hx, h.isLeast_of_signMatrix_mulVec_eq hx⟩

/-- **The hull of the solution set of an inverse positive interval matrix**
([Neumaier, Theorem 3.6.7][Neumaier1990], (4) there): `Σ(M, b)` has a greatest element `x`,
the solution of `A(-x) x = sup b`, which is the vector of upper endpoints of `Mᴴ b`. -/
theorem IsInversePositive.exists_isGreatest (h : IsInversePositive M)
    (b : n → NonemptyInterval ℝ) :
    ∃ x, signMatrix M (-x) *ᵥ x = (·.snd) ∘ b ∧ IsGreatest (solutionSet M b) x := by
  obtain ⟨y, hy⟩ := h.exists_signMatrix_mulVec_eq (-b)
  have hx : signMatrix M (-(-y)) *ᵥ (-y) = (·.snd) ∘ b := by
    rw [neg_neg, mulVec_neg, hy]
    ext i
    simp
  exact ⟨-y, hx, h.isGreatest_of_signMatrix_mulVec_eq hx⟩

/-- The lower endpoints of the hull for an inverse positive `M`
([Neumaier, Theorem 3.6.7][Neumaier1990], (4) there). -/
theorem IsInversePositive.fst_hull (h : IsInversePositive M)
    (hx : signMatrix M x *ᵥ x = (·.fst) ∘ b) (i : n) : (hull M b h.1 i).fst = x i :=
  fst_boxHull_of_isLeast (h.isLeast_of_signMatrix_mulVec_eq hx) i

/-- The upper endpoints of the hull for an inverse positive `M`
([Neumaier, Theorem 3.6.7][Neumaier1990], (4) there). -/
theorem IsInversePositive.snd_hull (h : IsInversePositive M)
    (hx : signMatrix M (-x) *ᵥ x = (·.snd) ∘ b) (i : n) : (hull M b h.1 i).snd = x i :=
  snd_boxHull_of_isGreatest (h.isGreatest_of_signMatrix_mulVec_eq hx) i

/-- The hull for a nonnegative right-hand side ([Neumaier, Theorem 3.6.7][Neumaier1990], (5)
there): if `b ≥ 0`, then `Mᴴ b = [(sup M)⁻¹ inf b, (inf M)⁻¹ sup b]`. -/
theorem IsInversePositive.isLeast_isGreatest_of_nonneg (h : IsInversePositive M)
    (hb : ∀ i, 0 ≤ (b i).fst) :
    IsLeast (solutionSet M b) ((M.map (·.snd))⁻¹ *ᵥ (·.fst) ∘ b) ∧
      IsGreatest (solutionSet M b) ((M.map (·.fst))⁻¹ *ᵥ (·.snd) ∘ b) := by
  have hU := h.2 _ (map_snd_mem_matrixBox M)
  have hL := h.2 _ (map_fst_mem_matrixBox M)
  have hdU := (Matrix.isUnit_iff_isUnit_det _).1 (h.1.isUnit (map_snd_mem_matrixBox M))
  have hdL := (Matrix.isUnit_iff_isUnit_det _).1 (h.1.isUnit (map_fst_mem_matrixBox M))
  have hx : 0 ≤ (M.map (·.snd))⁻¹ *ᵥ (·.fst) ∘ b := mulVec_nonneg hU hb
  have hy : 0 ≤ (M.map (·.fst))⁻¹ *ᵥ (·.snd) ∘ b :=
    mulVec_nonneg hL fun i ↦ (hb i).trans (b i).fst_le_snd
  refine ⟨h.isLeast_of_signMatrix_mulVec_eq ?_, h.isGreatest_of_signMatrix_mulVec_eq ?_⟩
  · rw [signMatrix_mulVec_of_nonneg hx, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdU, one_mulVec]
  · rw [signMatrix_neg_mulVec_of_nonneg hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdL,
      one_mulVec]

/-- The hull for a right-hand side containing `0` ([Neumaier, Theorem 3.6.7][Neumaier1990], (5)
there): if `0 ∈ b`, then `Mᴴ b = [(inf M)⁻¹ inf b, (inf M)⁻¹ sup b]`. -/
theorem IsInversePositive.isLeast_isGreatest_of_zero_mem (h : IsInversePositive M)
    (hb : ∀ i, (0 : ℝ) ∈ b i) :
    IsLeast (solutionSet M b) ((M.map (·.fst))⁻¹ *ᵥ (·.fst) ∘ b) ∧
      IsGreatest (solutionSet M b) ((M.map (·.fst))⁻¹ *ᵥ (·.snd) ∘ b) := by
  have hL := h.2 _ (map_fst_mem_matrixBox M)
  have hdL := (Matrix.isUnit_iff_isUnit_det _).1 (h.1.isUnit (map_fst_mem_matrixBox M))
  have hx : (M.map (·.fst))⁻¹ *ᵥ (·.fst) ∘ b ≤ 0 := by
    have hb' : ((·.fst) ∘ b : n → ℝ) ≤ 0 := fun i ↦ (hb i).1
    simpa using mulVec_le_mulVec_of_nonneg hL hb'
  have hy : 0 ≤ (M.map (·.fst))⁻¹ *ᵥ (·.snd) ∘ b := mulVec_nonneg hL fun i ↦ (hb i).2
  refine ⟨h.isLeast_of_signMatrix_mulVec_eq ?_, h.isGreatest_of_signMatrix_mulVec_eq ?_⟩
  · rw [signMatrix_mulVec_of_nonpos hx, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdL, one_mulVec]
  · rw [signMatrix_neg_mulVec_of_nonneg hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdL,
      one_mulVec]

/-- The hull for a nonpositive right-hand side ([Neumaier, Theorem 3.6.7][Neumaier1990], (5)
there): if `b ≤ 0`, then `Mᴴ b = [(inf M)⁻¹ inf b, (sup M)⁻¹ sup b]`. -/
theorem IsInversePositive.isLeast_isGreatest_of_nonpos (h : IsInversePositive M)
    (hb : ∀ i, (b i).snd ≤ 0) :
    IsLeast (solutionSet M b) ((M.map (·.fst))⁻¹ *ᵥ (·.fst) ∘ b) ∧
      IsGreatest (solutionSet M b) ((M.map (·.snd))⁻¹ *ᵥ (·.snd) ∘ b) := by
  have hU := h.2 _ (map_snd_mem_matrixBox M)
  have hL := h.2 _ (map_fst_mem_matrixBox M)
  have hdU := (Matrix.isUnit_iff_isUnit_det _).1 (h.1.isUnit (map_snd_mem_matrixBox M))
  have hdL := (Matrix.isUnit_iff_isUnit_det _).1 (h.1.isUnit (map_fst_mem_matrixBox M))
  have hx : (M.map (·.fst))⁻¹ *ᵥ (·.fst) ∘ b ≤ 0 := by
    have hb' : ((·.fst) ∘ b : n → ℝ) ≤ 0 := fun i ↦ (b i).fst_le_snd.trans (hb i)
    simpa using mulVec_le_mulVec_of_nonneg hL hb'
  have hy : (M.map (·.snd))⁻¹ *ᵥ (·.snd) ∘ b ≤ 0 := by
    have hb' : ((·.snd) ∘ b : n → ℝ) ≤ 0 := hb
    simpa using mulVec_le_mulVec_of_nonneg hU hb'
  refine ⟨h.isLeast_of_signMatrix_mulVec_eq ?_, h.isGreatest_of_signMatrix_mulVec_eq ?_⟩
  · rw [signMatrix_mulVec_of_nonpos hx, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdL, one_mulVec]
  · rw [signMatrix_neg_mulVec_of_nonpos hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdU,
      one_mulVec]

end IntervalM

/-! ### The comparison matrix -/

section Comparison

variable {n : Type*} [Fintype n] [DecidableEq n] {M N : Matrix n n (NonemptyInterval ℝ)}
  {A : Matrix n n ℝ} {b : n → NonemptyInterval ℝ} {u v x : n → ℝ}

/-- Ostrowski's **comparison matrix** `⟨M⟩` of an interval matrix
([Neumaier, Section 3.7][Neumaier1990]): `mig Mᵢᵢ` on the diagonal and `-mag Mᵢₖ` off it. For a
real matrix `A`, `⟨A⟩` is `comparison (A.map .pure)` (`|Aᵢᵢ|` and `-|Aᵢₖ|`). -/
noncomputable def comparison (M : Matrix n n (NonemptyInterval ℝ)) : Matrix n n ℝ :=
  Matrix.of fun i k ↦ if i = k then mig (M i k) else -mag (M i k)

omit [Fintype n] in
/-- The diagonal of `⟨M⟩` is `mig Mᵢᵢ`. -/
@[simp]
theorem comparison_apply_self (M : Matrix n n (NonemptyInterval ℝ)) (i : n) :
    comparison M i i = mig (M i i) := by
  simp [comparison]

omit [Fintype n] in
/-- Off the diagonal, `⟨M⟩ᵢₖ = -mag Mᵢₖ`. -/
theorem comparison_apply_of_ne (M : Matrix n n (NonemptyInterval ℝ)) {i k : n} (h : i ≠ k) :
    comparison M i k = -mag (M i k) := by
  simp [comparison, h]

omit [Fintype n] in
/-- The comparison matrix is a Z-matrix. -/
theorem isZMatrix_comparison (M : Matrix n n (NonemptyInterval ℝ)) : IsZMatrix (comparison M) :=
  fun i k h ↦ by
    rw [comparison_apply_of_ne M h]
    exact neg_nonpos.2 (mag_nonneg _)

omit [Fintype n] in
/-- The comparison matrix of a real matrix: `|Aᵢᵢ|` on the diagonal and `-|Aᵢₖ|` off it. -/
theorem comparison_map_pure (A : Matrix n n ℝ) (i k : n) :
    comparison (A.map .pure) i k = if i = k then |A i k| else -|A i k| := by
  simp [comparison]

/-- The rows of `⟨M⟩ x`. -/
theorem comparison_mulVec_apply (M : Matrix n n (NonemptyInterval ℝ)) (x : n → ℝ) (i : n) :
    (comparison M *ᵥ x) i = mig (M i i) * x i - ∑ k ∈ Finset.univ.erase i, mag (M i k) * x k := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_eq_add_neg,
    ← Finset.sum_neg_distrib, comparison_apply_self]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [comparison_apply_of_ne M (Ne.symm (Finset.ne_of_mem_erase hk)), neg_mul]

omit [Fintype n] in
/-- **The comparison matrix is attained** ([Neumaier, Proposition 3.7.1][Neumaier1990], (1)
there): `⟨M⟩ = ⟨A⟩` for some `A ∈ M`. -/
theorem exists_mem_comparison_eq (M : Matrix n n (NonemptyInterval ℝ)) :
    ∃ A ∈ matrixBox M, comparison (A.map .pure) = comparison M := by
  have h : ∀ i k, ∃ a ∈ M i k, |a| = if i = k then mig (M i k) else mag (M i k) := fun i k ↦ by
    split_ifs
    exacts [exists_mem_abs_eq_mig _, exists_mem_abs_eq_mag _]
  choose A hA hA' using h
  refine ⟨Matrix.of A, fun i k ↦ hA i k, ?_⟩
  ext i k
  rw [comparison_map_pure]
  simp only [Matrix.of_apply, hA', comparison]
  split_ifs <;> rfl

omit [Fintype n] in
/-- **Comparison matrix and midpoint** ([Neumaier, Proposition 3.7.1][Neumaier1990], (2) there):
`⟨M⟩ ≥ ⟨M̌⟩ - rad M`. -/
theorem comparison_mid_sub_rad_le (M : Matrix n n (NonemptyInterval ℝ)) (i k : n) :
    comparison ((M.map mid).map .pure) i k - rad (M i k) ≤ comparison M i k := by
  rw [comparison_map_pure]
  simp only [comparison, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · rw [mig_eq_max_abs_mid_sub_rad]
    exact le_max_right _ _
  · rw [mag_eq_abs_mid_add_rad]
    linarith

omit [Fintype n] in
/-- **Equality in `⟨M⟩ ≥ ⟨M̌⟩ - rad M`** ([Neumaier, Proposition 3.7.1][Neumaier1990], (2) there):
it holds iff `rad Mᵢᵢ ≤ |M̌ᵢᵢ|` for all `i`, that is, iff no `Mᵢᵢ` contains `0` in its open
interior `(inf Mᵢᵢ, sup Mᵢᵢ)`, as in the scalar rule [Neumaier, Proposition 1.6.2][Neumaier1990],
(10) there. Neumaier's Proposition 3.7.1 states "if `0 ∉ Mᵢᵢ`", which is correct. His
Proposition 3.1.11, (31) there, states "iff `0 ∉ Mᵢᵢ`"; read literally, the "only if" fails for
the `1 × 1` matrix `M = ([0, 2])`, where `⟨M⟩ = 0 = |1| - 1`
(`ConvexAnalysis.IntervalArith.comparison_eq_mid_sub_rad_zero_two`); presumably `int` was
dropped. -/
theorem comparison_eq_iff (M : Matrix n n (NonemptyInterval ℝ)) :
    comparison M = comparison ((M.map mid).map .pure) - M.map rad ↔
      ∀ i, rad (M i i) ≤ |mid (M i i)| := by
  constructor
  · intro h i
    have := congrFun (congrFun h i) i
    simp only [comparison_apply_self, Matrix.sub_apply, Matrix.map_apply, mig_pure] at this
    rw [mig_eq_max_abs_mid_sub_rad] at this
    linarith [le_max_left 0 (|mid (M i i)| - rad (M i i))]
  · intro h
    ext i k
    simp only [comparison, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, mig_pure,
      mag_pure]
    split_ifs with hik
    · subst hik
      rw [mig_eq_max_abs_mid_sub_rad, max_eq_right (by linarith [h i])]
    · rw [mag_eq_abs_mid_add_rad]
      ring

omit [Fintype n] [DecidableEq n] in
/-- **A counterexample to [Neumaier, Proposition 3.1.11][Neumaier1990] read literally** (the
equality condition of (31) there): for `M = ([0, 2])`, `⟨M⟩ = ⟨M̌⟩ - rad M` although `0 ∈ M₀₀`. -/
theorem comparison_eq_mid_sub_rad_zero_two :
    let M : Matrix (Fin 1) (Fin 1) (NonemptyInterval ℝ) := fun _ _ ↦ ⟨(0, 2), by norm_num⟩
    comparison M = comparison ((M.map mid).map .pure) - M.map rad ∧ (0 : ℝ) ∈ M 0 0 := by
  intro M
  refine ⟨(comparison_eq_iff M).2 fun i ↦ ?_, by norm_num [M, NonemptyInterval.mem_def]⟩
  norm_num [M, mid, rad]

omit [Fintype n] in
/-- The identity as an interval matrix is the thin identity. -/
theorem map_pure_one : (1 : Matrix n n ℝ).map NonemptyInterval.pure = 1 :=
  Matrix.map_one _ rfl NonemptyInterval.pure_one

omit [Fintype n] in
/-- The real identity matrix lies in the interval identity matrix. -/
theorem one_mem_matrixBox_one :
    (1 : Matrix n n ℝ) ∈ matrixBox (1 : Matrix n n (NonemptyInterval ℝ)) :=
  map_pure_one (n := n) ▸ mem_matrixBox_map_pure 1

omit [Fintype n] in
/-- `|A - I| ≤ |M - I|` for `A ∈ M`. -/
theorem abs_sub_one_le_mag (hA : A ∈ matrixBox M) (i k : n) :
    |(A - 1) i k| ≤ mag ((M - 1) i k) := by
  refine abs_le_mag ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, ← map_pure_one, Matrix.map_apply]
  exact NonemptyInterval.sub_mem_sub _ _ (hA i k) (NonemptyInterval.mem_pure_self _)

omit [Fintype n] in
/-- **Comparison matrix and distance to the identity** ([Neumaier, Proposition 3.7.1][Neumaier1990],
(5) there, with `A = I` and `B = M`: `|I - M| ≥ I - ⟨M⟩`): `⟨M⟩ ≥ I - |M - I|`. -/
theorem one_sub_mag_le_comparison (M : Matrix n n (NonemptyInterval ℝ)) (i k : n) :
    (1 : Matrix n n ℝ) i k - mag ((M - 1) i k) ≤ comparison M i k := by
  rcases eq_or_ne i k with rfl | hik
  · obtain ⟨y, hy, hym⟩ := exists_mem_abs_eq_mig (M i i)
    have h1 : y - 1 ∈ (M - 1) i i := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq, ← NonemptyInterval.pure_one]
      exact NonemptyInterval.sub_mem_sub _ _ hy (NonemptyInterval.mem_pure_self 1)
    have h2 := abs_le_mag h1
    have h3 := abs_sub_abs_le_abs_sub 1 y
    rw [Matrix.one_apply_eq, comparison_apply_self, ← hym]
    rw [abs_one, abs_sub_comm] at h3
    linarith
  · rw [Matrix.one_apply_ne hik, comparison_apply_of_ne M hik, Matrix.sub_apply,
      Matrix.one_apply_ne hik, sub_zero, zero_sub]

/-- **The comparison inequality** ([Neumaier, Proposition 3.7.1][Neumaier1990], (6) there, for a
vector): `|A x| ≥ ⟨M⟩ |x|` for all `A ∈ M`. This is stronger than (6) for the thin `x`, which
bounds only the magnitude of the interval vector `M x`; here the bound holds for each member. -/
theorem comparison_mulVec_abs_le (hA : A ∈ matrixBox M) (x : n → ℝ) :
    comparison M *ᵥ |x| ≤ |A *ᵥ x| := fun i ↦ by
  have e : (A *ᵥ x) i = A i i * x i + ∑ k ∈ Finset.univ.erase i, A i k * x k :=
    (Finset.add_sum_erase _ (fun k ↦ A i k * x k) (Finset.mem_univ i)).symm
  rw [comparison_mulVec_apply]
  simp only [Pi.abs_apply]
  rw [e]
  have h1 : mig (M i i) * |x i| ≤ |A i i * x i| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (mig_le_abs (hA i i)) (abs_nonneg _)
  have h2 : |∑ k ∈ Finset.univ.erase i, A i k * x k| ≤
      ∑ k ∈ Finset.univ.erase i, mag (M i k) * |x k| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le_mag (hA i k)) (abs_nonneg _))
  have h3 := abs_sub_abs_le_abs_sub (A i i * x i) (-∑ k ∈ Finset.univ.erase i, A i k * x k)
  rw [abs_neg, sub_neg_eq_add] at h3
  linarith

omit [Fintype n] in
/-- **The comparison matrix is antitone** ([Neumaier, Proposition 3.7.1][Neumaier1990], (7) there):
`N ⊆ M` implies `⟨N⟩ ≥ ⟨M⟩`. -/
theorem comparison_anti (hNM : ∀ i k, N i k ≤ M i k) (i k : n) :
    comparison M i k ≤ comparison N i k := by
  simp only [comparison, Matrix.of_apply]
  split_ifs
  · exact mig_anti (hNM i k)
  · exact neg_le_neg (mag_mono (hNM i k))

omit [Fintype n] in
/-- The comparison matrix of the transpose is the transpose of the comparison matrix. -/
theorem comparison_transpose (M : Matrix n n (NonemptyInterval ℝ)) :
    comparison Mᵀ = (comparison M)ᵀ := by
  ext i k
  simp [comparison, eq_comm]

omit [Fintype n] in
/-- The comparison matrix of a principal submatrix. -/
theorem comparison_submatrix {p : Type*} [DecidableEq p] {e : p → n}
    (he : Function.Injective e) (M : Matrix n n (NonemptyInterval ℝ)) :
    comparison (M.submatrix e e) = (comparison M).submatrix e e := by
  ext i k
  simp [comparison, he.eq_iff]

/-! ### H-matrices -/

/-- An interval matrix is an **H-matrix** ([Neumaier, Section 3.7][Neumaier1990], (8) there) if
`⟨M⟩ u > 0` for some `u > 0`, that is, if its comparison matrix is an M-matrix
(`ConvexAnalysis.IntervalArith.isHMatrix_iff_isMMatrix_comparison`). A real matrix `A` is an
H-matrix if `A.map .pure` is one. -/
def IsHMatrix (M : Matrix n n (NonemptyInterval ℝ)) : Prop :=
  ∃ u : n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (comparison M *ᵥ u) i

/-- `M` is an H-matrix iff `⟨M⟩` is an M-matrix. -/
theorem isHMatrix_iff_isMMatrix_comparison :
    IsHMatrix M ↔ ConvexAnalysis.IsMMatrix (comparison M) :=
  ⟨fun h ↦ ⟨isZMatrix_comparison M, h⟩, fun h ↦ h.2⟩

/-- The comparison matrix of an H-matrix is an M-matrix. -/
theorem IsHMatrix.isMMatrix_comparison (h : IsHMatrix M) :
    ConvexAnalysis.IsMMatrix (comparison M) :=
  isHMatrix_iff_isMMatrix_comparison.1 h

/-- The comparison matrix of an interval M-matrix is its lower endpoint matrix
([Neumaier, Section 3.7][Neumaier1990]). -/
theorem IsMMatrix.comparison_eq (h : IsMMatrix M) : comparison M = M.map (·.fst) := by
  ext i k
  rcases eq_or_ne i k with rfl | hik
  · have hpos := h.1.diag_pos i
    have := (M i i).fst_le_snd
    simp only [Matrix.map_apply] at hpos
    rw [comparison_apply_self, Matrix.map_apply, mig,
      max_eq_left (show -(M i i).snd ≤ (M i i).fst by linarith), max_eq_right hpos.le]
  · have hs := h.2 i k hik
    have := (M i k).fst_le_snd
    simp only [Matrix.map_apply] at hs
    rw [comparison_apply_of_ne M hik, Matrix.map_apply, mag, abs_of_nonpos (by linarith),
      abs_of_nonpos hs, max_eq_left (by linarith), neg_neg]

/-- Every interval M-matrix is an H-matrix ([Neumaier, Section 3.7][Neumaier1990]). -/
theorem IsMMatrix.isHMatrix (h : IsMMatrix M) : IsHMatrix M := by
  rw [isHMatrix_iff_isMMatrix_comparison, h.comparison_eq]
  exact h.1

omit [DecidableEq n] in
/-- A thin interval matrix is an M-matrix iff its real matrix is one. -/
theorem isMMatrix_map_pure_iff : IsMMatrix (A.map .pure) ↔ ConvexAnalysis.IsMMatrix A := by
  rw [IsMMatrix, map_fst_map_pure, map_snd_map_pure]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩

/-! ### Scaled maximum norms -/

/-- The **scaled maximum norm** `‖x‖ᵤ = maxᵢ |xᵢ| / uᵢ` for `u > 0`
([Neumaier, Section 3.2][Neumaier1990], (1) there). -/
noncomputable def scaledNorm (u x : n → ℝ) : ℝ :=
  ⨆ i, |x i| / u i

/-- The scaled maximum norm `‖M‖ᵤ = ‖|M| u‖ᵤ` of an interval matrix, the operator norm of the
scaled maximum norm for thin matrices ([Neumaier, Section 3.2][Neumaier1990], (2) there). -/
noncomputable def matrixScaledNorm (u : n → ℝ) (M : Matrix n n (NonemptyInterval ℝ)) : ℝ :=
  scaledNorm u (M.map mag *ᵥ u)

omit [Fintype n] [DecidableEq n] in
/-- The scaled maximum norm is nonnegative. -/
theorem scaledNorm_nonneg (hu : ∀ i, 0 < u i) (x : n → ℝ) : 0 ≤ scaledNorm u x :=
  Real.iSup_nonneg fun i ↦ div_nonneg (abs_nonneg _) (hu i).le

omit [DecidableEq n] in
/-- `|xᵢ| ≤ ‖x‖ᵤ uᵢ`. -/
theorem abs_le_scaledNorm_mul (hu : ∀ i, 0 < u i) (x : n → ℝ) (i : n) :
    |x i| ≤ scaledNorm u x * u i := by
  rw [← div_le_iff₀ (hu i)]
  exact le_ciSup (f := fun j ↦ |x j| / u j) (Set.finite_range _).bddAbove i

omit [DecidableEq n] in
/-- `‖x‖ᵤ ≤ c` iff `|x| ≤ c u`. -/
theorem scaledNorm_le_iff (hu : ∀ i, 0 < u i) {c : ℝ} (hc : 0 ≤ c) :
    scaledNorm u x ≤ c ↔ ∀ i, |x i| ≤ c * u i := by
  constructor
  · exact fun h i ↦ (abs_le_scaledNorm_mul hu x i).trans (mul_le_mul_of_nonneg_right h (hu i).le)
  · intro h
    rcases isEmpty_or_nonempty n with hn | hn
    · simp [scaledNorm, hc]
    · exact ciSup_le fun i ↦ (div_le_iff₀ (hu i)).2 (h i)

omit [DecidableEq n] in
/-- `|M| u ≤ ‖M‖ᵤ u`. -/
theorem mag_mulVec_le_matrixScaledNorm (hu : ∀ i, 0 < u i) (M : Matrix n n (NonemptyInterval ℝ))
    (i : n) : (M.map mag *ᵥ u) i ≤ matrixScaledNorm u M * u i :=
  (le_abs_self _).trans (abs_le_scaledNorm_mul hu _ i)

/-- **Matrices close to the identity are H-matrices** ([Neumaier, Proposition 3.7.2][Neumaier1990],
(10) there): if `β = ‖M - I‖ᵤ < 1` for some `u > 0`, then `M` is an H-matrix and
`⟨M⟩ u ≥ (1 - β) u`. (Neumaier writes `‖I - M‖ᵤ`; `|I - M| = |M - I|`.) -/
theorem isHMatrix_of_matrixScaledNorm_lt_one (hu : ∀ i, 0 < u i)
    (h : matrixScaledNorm u (M - 1) < 1) :
    IsHMatrix M ∧ ∀ i, (1 - matrixScaledNorm u (M - 1)) * u i ≤ (comparison M *ᵥ u) i := by
  have hle : ∀ i, (1 - matrixScaledNorm u (M - 1)) * u i ≤ (comparison M *ᵥ u) i := fun i ↦ by
    have h1 := mulVec_le_mulVec_of_le (P := 1 - (M - 1).map mag) (Q := comparison M)
      (fun i k ↦ by rw [Matrix.sub_apply]; exact one_sub_mag_le_comparison M i k)
      (fun k ↦ (hu k).le) i
    rw [Matrix.sub_mulVec, one_mulVec, Pi.sub_apply] at h1
    linarith [mag_mulVec_le_matrixScaledNorm hu (M - 1) i]
  exact ⟨⟨u, hu, fun i ↦ (mul_pos (sub_pos.2 h) (hu i)).trans_le (hle i)⟩, hle⟩

/-- A **strictly diagonally dominant** interval matrix ([Neumaier, Section 3.7][Neumaier1990], (9)
there): `∑_{k ≠ i} mag Mᵢₖ < mig Mᵢᵢ` for all `i`. -/
def IsStrictlyDiagDominant (M : Matrix n n (NonemptyInterval ℝ)) : Prop :=
  ∀ i, ∑ k ∈ Finset.univ.erase i, mag (M i k) < mig (M i i)

/-- Strict diagonal dominance is `⟨M⟩ e > 0` with `e = (1, …, 1)`. -/
theorem isStrictlyDiagDominant_iff :
    IsStrictlyDiagDominant M ↔ ∀ i, 0 < (comparison M *ᵥ fun _ ↦ 1) i := by
  simp only [comparison_mulVec_apply, mul_one, sub_pos]
  rfl

/-- Strictly diagonally dominant matrices are H-matrices ([Neumaier, Section 3.7][Neumaier1990]). -/
theorem IsStrictlyDiagDominant.isHMatrix (h : IsStrictlyDiagDominant M) : IsHMatrix M :=
  ⟨fun _ ↦ 1, fun _ ↦ one_pos, isStrictlyDiagDominant_iff.1 h⟩

/-- ([Neumaier, Proposition 3.7.2][Neumaier1990], (11) there): if `‖M - I‖_∞ < 1`, then `M` is
strictly diagonally dominant. -/
theorem isStrictlyDiagDominant_of_matrixScaledNorm_lt_one
    (h : matrixScaledNorm (fun _ ↦ 1) (M - 1) < 1) : IsStrictlyDiagDominant M :=
  isStrictlyDiagDominant_iff.2 fun i ↦ by
    have := (isHMatrix_of_matrixScaledNorm_lt_one (fun _ ↦ one_pos) h).2 i
    rw [mul_one] at this
    linarith

/-- **Characterizations of H-matrices** ([Neumaier, Proposition 3.7.3][Neumaier1990],
(i) ⇔ (ii)): `M` is an H-matrix iff `⟨M⟩` is regular and `⟨M⟩⁻¹ e > 0`. -/
theorem isHMatrix_iff_isUnit_comparison :
    IsHMatrix M ↔ IsUnit (comparison M) ∧ ∀ i, 0 < ((comparison M)⁻¹ *ᵥ fun _ ↦ 1) i := by
  constructor
  · intro h
    exact ⟨h.isMMatrix_comparison.isUnit, h.isMMatrix_comparison.inv_mulVec_pos fun _ ↦ one_pos⟩
  · rintro ⟨hu, hpos⟩
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu
    refine ⟨_, hpos, fun i ↦ ?_⟩
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]
    exact one_pos

/-- **Characterizations of H-matrices** ([Neumaier, Proposition 3.7.3][Neumaier1990],
(i) ⇔ (iii)): `M` is an H-matrix iff `u ≥ 0` and `⟨M⟩ u ≤ 0` imply `u = 0`. Neumaier's proof of
(iii) ⇒ (i) uses Perron–Frobenius; here it follows from
`ConvexAnalysis.IsZMatrix.isMMatrix_iff_forall_eq_zero`. -/
theorem isHMatrix_iff_forall_eq_zero :
    IsHMatrix M ↔ ∀ u : n → ℝ, 0 ≤ u → comparison M *ᵥ u ≤ 0 → u = 0 :=
  isHMatrix_iff_isMMatrix_comparison.trans (isZMatrix_comparison M).isMMatrix_iff_forall_eq_zero

/-- An interval matrix whose off-diagonal nonzero pattern is well founded (the transitive closure
of `k → i` for `Mᵢₖ ≠ 0`, `i ≠ k`, has no infinite descending chains) and whose diagonal entries
do not contain `0` is an H-matrix. -/
theorem isHMatrix_of_wellFounded {r : n → n → Prop} (hr : WellFounded r)
    (hM : ∀ i k, i ≠ k → r k i ∨ M i k = 0) (hd : ∀ i, (0 : ℝ) ∉ M i i) : IsHMatrix M := by
  rw [isHMatrix_iff_forall_eq_zero]
  intro u hu hMu
  suffices ∀ i, u i = 0 from funext this
  intro i
  refine hr.induction (C := fun i ↦ u i = 0) i fun i ih ↦ ?_
  have hsum : ∑ k ∈ Finset.univ.erase i, mag (M i k) * u k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rcases hM i k (Ne.symm (Finset.ne_of_mem_erase hk)) with h | h
      · rw [ih k h, mul_zero]
      · rw [h, show (0 : NonemptyInterval ℝ) = .pure 0 from rfl, mag_pure, abs_zero, zero_mul]
  have h1 := hMu i
  rw [comparison_mulVec_apply, hsum, sub_zero] at h1
  have h2 : mig (M i i) * u i ≤ mig (M i i) * 0 := by simpa using h1
  exact le_antisymm (le_of_mul_le_mul_left h2 (mig_pos (hd i))) (hu i)

omit [Fintype n] in
/-- If `0 ∈ Mᵢᵢ`, some `A ∈ M` has `Aᵢᵢ = 0` and vanishes wherever `M` does. -/
theorem exists_mem_matrixBox_apply_eq_zero {i : n} (h : (0 : ℝ) ∈ M i i) :
    ∃ A ∈ matrixBox M, A i i = 0 ∧ ∀ j k, M j k = 0 → A j k = 0 := by
  refine ⟨Matrix.of fun j k ↦ if j = i ∧ k = i then 0 else mid (M j k), fun j k ↦ ?_, by simp,
    fun j k hjk ↦ ?_⟩
  · simp only [Matrix.of_apply]
    split_ifs with hji
    · obtain ⟨rfl, rfl⟩ := hji
      exact h
    · exact mid_mem _
  · simp [hjk, mid_zero]

/-- **Regular triangular matrices are H-matrices** ([Neumaier, Corollary 3.7.4][Neumaier1990]),
lower triangular case. -/
theorem IsRegular.isHMatrix_of_isLowerTriangular [LinearOrder n] (h : IntervalArith.IsRegular M)
    (hM : M.IsLowerTriangular) : IsHMatrix M := by
  have hd : ∀ i, (0 : ℝ) ∉ M i i := fun i hi ↦ by
    obtain ⟨A, hA, hAi, hA0⟩ := exists_mem_matrixBox_apply_eq_zero hi
    have hl : A.IsLowerTriangular := fun j k hjk ↦ hA0 j k (hM hjk)
    have := (Matrix.isUnit_iff_isUnit_det _).1 (h.isUnit hA)
    rw [Matrix.det_of_isLowerTriangular A hl,
      Finset.prod_eq_zero (f := fun j ↦ A j j) (Finset.mem_univ i) hAi] at this
    exact not_isUnit_zero this
  refine isHMatrix_of_wellFounded (r := (· < ·)) wellFounded_lt (fun i k hik ↦ ?_) hd
  rcases lt_or_gt_of_ne hik with hlt | hlt
  · exact Or.inr (hM (OrderDual.toDual_lt_toDual.2 hlt))
  · exact Or.inl hlt

/-- **Regular triangular matrices are H-matrices** ([Neumaier, Corollary 3.7.4][Neumaier1990]),
upper triangular case. -/
theorem IsRegular.isHMatrix_of_isUpperTriangular [LinearOrder n] (h : IntervalArith.IsRegular M)
    (hM : M.IsUpperTriangular) : IsHMatrix M := by
  have hd : ∀ i, (0 : ℝ) ∉ M i i := fun i hi ↦ by
    obtain ⟨A, hA, hAi, hA0⟩ := exists_mem_matrixBox_apply_eq_zero hi
    have hl : A.IsUpperTriangular := fun j k hjk ↦ hA0 j k (hM hjk)
    have := (Matrix.isUnit_iff_isUnit_det _).1 (h.isUnit hA)
    rw [Matrix.det_of_isUpperTriangular hl,
      Finset.prod_eq_zero (f := fun j ↦ A j j) (Finset.mem_univ i) hAi] at this
    exact not_isUnit_zero this
  refine isHMatrix_of_wellFounded (r := (· > ·)) wellFounded_gt (fun i k hik ↦ ?_) hd
  rcases lt_or_gt_of_ne hik with hlt | hlt
  · exact Or.inl hlt
  · exact Or.inr (hM hlt)

/-- **Subsets of H-matrices** ([Neumaier, Theorem 3.7.5 (i)][Neumaier1990]): an interval matrix
contained in an H-matrix is an H-matrix. -/
theorem IsHMatrix.mono (h : IsHMatrix M) (hNM : ∀ i k, N i k ≤ M i k) : IsHMatrix N := by
  obtain ⟨u, hu, hMu⟩ := h
  exact ⟨u, hu, fun i ↦ (hMu i).trans_le
    (mulVec_le_mulVec_of_le (comparison_anti hNM) (fun k ↦ (hu k).le) i)⟩

/-- **Members of H-matrices** ([Neumaier, Theorem 3.7.5 (i)][Neumaier1990]): every `A ∈ M` is an
H-matrix. -/
theorem IsHMatrix.isHMatrix_of_mem (h : IsHMatrix M) (hA : A ∈ matrixBox M) :
    IsHMatrix (A.map .pure) :=
  h.mono fun i k ↦ NonemptyInterval.le_def.2 ⟨(hA i k).1, (hA i k).2⟩

/-- The diagonal entries of an H-matrix do not contain `0` ([Neumaier, Section 3.7][Neumaier1990],
after (8)): `mig Mᵢᵢ > 0`. -/
theorem IsHMatrix.mig_pos (h : IsHMatrix M) (i : n) : 0 < mig (M i i) := by
  simpa using h.isMMatrix_comparison.diag_pos i

/-- The diagonal entries of an H-matrix do not contain `0`. -/
theorem IsHMatrix.zero_notMem (h : IsHMatrix M) (i : n) : (0 : ℝ) ∉ M i i := fun h0 ↦
  (h.mig_pos i).ne' (le_antisymm ((mig_le_abs h0).trans_eq abs_zero) (mig_nonneg _))

/-- The comparison matrix of an H-matrix ([Neumaier, Theorem 3.7.5 (ii)][Neumaier1990], (14)
there): `⟨M⟩ = ⟨M̌⟩ - rad M`. -/
theorem IsHMatrix.comparison_eq (h : IsHMatrix M) :
    comparison M = comparison ((M.map mid).map .pure) - M.map rad :=
  (comparison_eq_iff M).2 fun i ↦ by
    have := h.mig_pos i
    rw [mig_eq_max_abs_mid_sub_rad] at this
    have := (lt_max_iff.1 this).resolve_left (lt_irrefl 0)
    linarith

/-- **H-matrices and their midpoints** ([Neumaier, Theorem 3.7.5 (ii)][Neumaier1990], (13) there,
in `u`-form): `M` is an H-matrix iff `M̌` is one and `⟨M̌⟩⁻¹ rad M u < u` for some `u > 0`.
Neumaier writes the second condition as `ρ(⟨M̌⟩⁻¹ rad M) < 1`; for the nonnegative matrix
`⟨M̌⟩⁻¹ rad M` the two are equivalent by Perron–Frobenius theory, which Mathlib does not have. -/
theorem isHMatrix_iff_mid :
    IsHMatrix M ↔ IsHMatrix ((M.map mid).map .pure) ∧ ∃ u : n → ℝ, (∀ i, 0 < u i) ∧
      ∀ i, (((comparison ((M.map mid).map .pure))⁻¹ * M.map rad) *ᵥ u) i < u i := by
  constructor
  · intro h
    have hmid : IsHMatrix ((M.map mid).map .pure) := h.isHMatrix_of_mem (map_mid_mem_matrixBox M)
    refine ⟨hmid, (hmid.isMMatrix_comparison.sub_iff (B := M.map rad) fun i k ↦ rad_nonneg _).1 ?_⟩
    rw [← h.comparison_eq]
    exact h.isMMatrix_comparison
  · rintro ⟨hmid, hu⟩
    obtain ⟨-, u, hu, hpos⟩ :=
      (hmid.isMMatrix_comparison.sub_iff (B := M.map rad) fun i k ↦ rad_nonneg _).2 hu
    exact ⟨u, hu, fun i ↦ (hpos i).trans_le (mulVec_le_mulVec_of_le (fun i k ↦ by
      rw [Matrix.sub_apply, Matrix.map_apply]
      exact comparison_mid_sub_rad_le M i k) (fun k ↦ (hu k).le) i)⟩

/-- **Ostrowski's inequality**, vector form ([Neumaier, Theorem 3.7.5 (iii)][Neumaier1990], proof):
for an H-matrix `M` and `A ∈ M`, `|x| ≤ ⟨M⟩⁻¹ |A x|`. -/
theorem IsHMatrix.abs_le_inv_mulVec (h : IsHMatrix M) (hA : A ∈ matrixBox M) (x : n → ℝ) :
    |x| ≤ (comparison M)⁻¹ *ᵥ |A *ᵥ x| := by
  have h' := h.isMMatrix_comparison
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h'.isUnit
  have := mulVec_le_mulVec_of_nonneg h'.inv_nonneg (comparison_mulVec_abs_le hA x)
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec] at this

/-- **H-matrices are regular** ([Neumaier, Theorem 3.7.5 (iii)][Neumaier1990]). -/
theorem IsHMatrix.isRegular (h : IsHMatrix M) : IntervalArith.IsRegular M := fun A hA x hx ↦ by
  have := h.abs_le_inv_mulVec hA x
  rw [hx, abs_zero, mulVec_zero] at this
  exact funext fun i ↦ abs_nonpos_iff.1 (this i)

/-- **Ostrowski's inequality** ([Neumaier, Theorem 3.7.5 (iii)][Neumaier1990], (15) there): for an
H-matrix `M` and `A ∈ M`, `|A⁻¹| ≤ ⟨M⟩⁻¹`. -/
theorem IsHMatrix.abs_inv_le (h : IsHMatrix M) (hA : A ∈ matrixBox M) (i k : n) :
    |A⁻¹ i k| ≤ (comparison M)⁻¹ i k := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 (h.isRegular.isUnit hA)
  have := h.abs_le_inv_mulVec hA (A⁻¹ *ᵥ Pi.single k 1) i
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec] at this
  have hs : |(Pi.single k (1 : ℝ) : n → ℝ)| = Pi.single k 1 := by
    ext j
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  rw [hs] at this
  simpa [mulVec_single_one] using this

/-- **Equality in Ostrowski's inequality for M-matrices** ([Neumaier, Theorem 3.7.5
(iii)][Neumaier1990]): for an interval M-matrix, `|A⁻¹| = ⟨M⟩⁻¹` for `A = inf M ∈ M`. -/
theorem IsMMatrix.abs_inv_eq (h : IsMMatrix M) (i k : n) :
    |(M.map (·.fst))⁻¹ i k| = (comparison M)⁻¹ i k := by
  rw [h.comparison_eq, abs_of_nonneg (h.1.inv_nonneg i k)]

/-- **Levy–Desplanques for H-matrices**: a real H-matrix is invertible. With
`ConvexAnalysis.IntervalArith.IsStrictlyDiagDominant.isHMatrix` this contains Mathlib's
`Matrix.det_ne_zero_of_sum_row_lt_diag` for real matrices. -/
theorem IsHMatrix.isUnit_of_map_pure (h : IsHMatrix (A.map .pure)) : IsUnit A :=
  h.isRegular.isUnit (mem_matrixBox_map_pure A)

/-- **A bound for the solution set of an H-matrix** ([Neumaier, Theorem 3.7.7][Neumaier1990], (17)
there, first inequality): every `x ∈ Σ(M, b)` satisfies `|x| ≤ ⟨M⟩⁻¹ |b|`. -/
theorem IsHMatrix.abs_le_of_mem_solutionSet (h : IsHMatrix M) (hx : x ∈ solutionSet M b) :
    |x| ≤ (comparison M)⁻¹ *ᵥ (mag ∘ b) := by
  obtain ⟨A, hA, hAx⟩ := hx
  exact (h.abs_le_inv_mulVec hA x).trans
    (mulVec_le_mulVec_of_nonneg h.isMMatrix_comparison.inv_nonneg fun i ↦
      abs_le_mag (mem_box.1 hAx i))

/-- **A bound for the hull of an H-matrix** ([Neumaier, Theorem 3.7.7][Neumaier1990], (17) there,
first inequality): `|Mᴴ b| ≤ ⟨M⟩⁻¹ |b|`. -/
theorem IsHMatrix.mag_hull_le (h : IsHMatrix M) (i : n) :
    mag (hull M b h.isRegular i) ≤ ((comparison M)⁻¹ *ᵥ (mag ∘ b)) i :=
  mag_boxHull_le fun _ hx ↦ h.abs_le_of_mem_solutionSet hx i

/-- ([Neumaier, Theorem 3.7.7][Neumaier1990], (17) there, second inequality): if `M` is an
H-matrix and `⟨M⟩ u ≥ v > 0`, then `⟨M⟩⁻¹ |y| ≤ ‖y‖ᵥ u`. Neumaier's hypothesis `u > 0` in (16)
is not needed. -/
theorem IsHMatrix.inv_mulVec_abs_le (h : IsHMatrix M) (hv : ∀ i, 0 < v i)
    (huv : v ≤ comparison M *ᵥ u) (y : n → ℝ) :
    (comparison M)⁻¹ *ᵥ |y| ≤ scaledNorm v y • u := by
  have h' := h.isMMatrix_comparison
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h'.isUnit
  have h1 : |y| ≤ comparison M *ᵥ (scaledNorm v y • u) := fun i ↦ by
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (abs_le_scaledNorm_mul hv y i).trans
      (mul_le_mul_of_nonneg_left (huv i) (scaledNorm_nonneg hv y))
  have := mulVec_le_mulVec_of_nonneg h'.inv_nonneg h1
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec] at this

/-- **A crude bound for the solution set of an H-matrix** ([Neumaier, Theorem 3.7.7][Neumaier1990],
(17) there): if `⟨M⟩ u ≥ v > 0`, every `x ∈ Σ(M, b)` satisfies `|x| ≤ ‖b‖ᵥ u` (without
Neumaier's hypothesis `u > 0`). -/
theorem IsHMatrix.abs_le_scaledNorm_smul_of_mem_solutionSet (h : IsHMatrix M)
    (hv : ∀ i, 0 < v i) (huv : v ≤ comparison M *ᵥ u) (hx : x ∈ solutionSet M b) :
    |x| ≤ scaledNorm v (mag ∘ b) • u := by
  refine (h.abs_le_of_mem_solutionSet hx).trans ?_
  have := h.inv_mulVec_abs_le hv huv (mag ∘ b)
  rwa [show |(mag ∘ b : n → ℝ)| = mag ∘ b from abs_of_nonneg fun i ↦ mag_nonneg _] at this

/-- **A bound for the inverse of an H-matrix** ([Neumaier, Theorem 3.7.7][Neumaier1990], (18)
there): if `⟨M⟩ u ≥ v > 0`, then `|A⁻¹ᵢₖ| ≤ uᵢ / vₖ` for all `A ∈ M` (without Neumaier's
hypothesis `u > 0`). -/
theorem IsHMatrix.abs_inv_le_div (h : IsHMatrix M) (hv : ∀ i, 0 < v i)
    (huv : v ≤ comparison M *ᵥ u) (hA : A ∈ matrixBox M) (i k : n) :
    |A⁻¹ i k| ≤ u i / v k := by
  have h' := h.isMMatrix_comparison
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h'.isUnit
  have h1 : (comparison M)⁻¹ *ᵥ v ≤ u := by
    have := mulVec_le_mulVec_of_nonneg h'.inv_nonneg huv
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec] at this
  have h2 : (comparison M)⁻¹ i k * v k ≤ ∑ j, (comparison M)⁻¹ i j * v j :=
    Finset.single_le_sum (f := fun j ↦ (comparison M)⁻¹ i j * v j)
      (fun j _ ↦ mul_nonneg (h'.inv_nonneg i j) (hv j).le) (Finset.mem_univ k)
  rw [le_div_iff₀ (hv k)]
  exact (mul_le_mul_of_nonneg_right (h.abs_inv_le hA i k) (hv k).le).trans (h2.trans (h1 i))

/-! ### The Krawczyk inverse -/

/-- The symmetric interval `[-|r|, |r|]`, that is, `r [-1, 1]` for `r ≥ 0`. -/
def symmInterval (r : ℝ) : NonemptyInterval ℝ :=
  ⟨(-|r|, |r|), neg_le_self (abs_nonneg r)⟩

omit [Fintype n] [DecidableEq n] in
/-- `y ∈ [-|r|, |r|]` iff `|y| ≤ |r|`. -/
theorem mem_symmInterval {y r : ℝ} : y ∈ symmInterval r ↔ |y| ≤ |r| := by
  rw [NonemptyInterval.mem_def, abs_le]
  rfl

/-- A point `z` lies in `X (-|r|, |r|)` iff `|z| ≤ |X| |r|`. -/
theorem mem_mul_symmInterval_iff {X : NonemptyInterval ℝ} {r z : ℝ} :
    z ∈ mul X (symmInterval r) ↔ |z| ≤ mag X * |r| := by
  constructor
  · intro h
    rw [← SetLike.mem_coe, coe_mul] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [abs_mul]
    exact mul_le_mul (abs_le_mag hp) (mem_symmInterval.1 hq) (abs_nonneg _) (mag_nonneg _)
  · intro h
    obtain ⟨p, hp, hpm⟩ := exists_mem_abs_eq_mag X
    rcases eq_or_ne p 0 with hp0 | hp0
    · rw [← hpm, hp0, abs_zero, zero_mul, abs_nonpos_iff] at h
      rw [h, ← zero_mul (0 : ℝ)]
      exact mul_mem_mul (hp0 ▸ hp) (mem_symmInterval.2 (by simp))
    · have hq : z / p ∈ symmInterval r := mem_symmInterval.2 (by
        rw [abs_div, div_le_iff₀ (abs_pos.2 hp0), hpm, mul_comm]; exact h)
      have := mul_mem_mul hp hq
      rwa [mul_div_cancel₀ _ hp0] at this

/-- `X (-|r|, |r|) = (-|X| |r|, |X| |r|)`. -/
theorem mul_symmInterval (X : NonemptyInterval ℝ) (r : ℝ) :
    mul X (symmInterval r) = symmInterval (mag X * |r|) :=
  SetLike.ext fun z ↦ by
    rw [mem_mul_symmInterval_iff, mem_symmInterval,
      abs_of_nonneg (mul_nonneg (mag_nonneg X) (abs_nonneg r))]

/-- A sum of symmetric intervals is symmetric. -/
theorem sum_symmInterval {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ∑ k ∈ s, symmInterval (r k) = symmInterval (∑ k ∈ s, |r k|) := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_)
  · rw [fst_sum]
    simp only [symmInterval, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg (r k)),
      Finset.sum_neg_distrib]
  · rw [snd_sum]
    simp only [symmInterval, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg (r k))]

/-- `X - (-|r|, |r|)` for `X` symmetric. -/
theorem symmInterval_sub_symmInterval (r s : ℝ) :
    symmInterval r - symmInterval s = symmInterval (|r| + |s|) := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
    simp only [symmInterval, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
      abs_of_nonneg (add_nonneg (abs_nonneg r) (abs_nonneg s))] <;> ring

/-- `mag (-|r|, |r|) = |r|`. -/
theorem mag_symmInterval (r : ℝ) : mag (symmInterval r) = |r| := by
  simp [mag, symmInterval]

/-- `(-|s|, |s|) / a = (-|s| / ⟨a⟩, |s| / ⟨a⟩)` for `0 ∉ a`. -/
theorem div_symmInterval {a : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ a) (s : ℝ) :
    div (symmInterval s) a = symmInterval (|s| / mig a) := by
  have hm := mig_pos h0
  refine SetLike.ext fun z ↦ ?_
  rw [mem_symmInterval, abs_of_nonneg (div_nonneg (abs_nonneg s) hm.le)]
  constructor
  · intro hz
    obtain ⟨σ, hσ, α, hα, rfl⟩ := exists_eq_div_of_mem h0 hz
    rw [abs_div]
    exact div_le_div₀ (abs_nonneg s) (mem_symmInterval.1 hσ) hm (mig_le_abs hα)
  · intro hz
    obtain ⟨α, hα, hαm⟩ := exists_mem_abs_eq_mig a
    have hα0 : α ≠ 0 := fun h ↦ h0 (h ▸ hα)
    have hσ : z * α ∈ symmInterval s := mem_symmInterval.2 (by
      rw [abs_mul, hαm]; exact (le_div_iff₀ hm).1 hz)
    have := div_mem_div h0 hσ hα
    rwa [mul_div_cancel_right₀ _ hα0] at this

/-- The midpoint of a symmetric interval is `0`. -/
theorem mid_symmInterval (r : ℝ) : mid (symmInterval r) = 0 := by
  simp [mid, symmInterval]

/-- An interval with midpoint `0` is `|X| [-1, 1]`. -/
theorem eq_symmInterval_of_mid_eq_zero {X : NonemptyInterval ℝ} (h : mid X = 0) :
    X = symmInterval (mag X) := by
  have h1 : X.fst = -X.snd := by unfold mid at h; linarith
  have h2 : 0 ≤ X.snd := by have := X.fst_le_snd; linarith
  have hm : mag X = X.snd := by simp [mag, h1, abs_of_nonneg h2]
  refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
    simp [symmInterval, hm, abs_of_nonneg h2, h1]

/-- `(-|r|, |r|) Z = (-|r| |Z|, |r| |Z|)`. -/
theorem symmInterval_mul (r : ℝ) (Z : NonemptyInterval ℝ) :
    mul (symmInterval r) Z = symmInterval (|r| * mag Z) := by
  rw [IntervalArith.mul_comm, mul_symmInterval, mul_comm]

/-- `|Y - r [-1, 1]| = |Y| + |r|`. -/
theorem mag_sub_symmInterval (Y : NonemptyInterval ℝ) (s : ℝ) :
    mag (Y - symmInterval s) = mag Y + |s| := by
  refine le_antisymm ((mag_sub_le _ _).trans_eq (by rw [mag_symmInterval])) ?_
  obtain ⟨y, hy, hym⟩ := exists_mem_abs_eq_mag Y
  rcases le_total 0 y with h | h
  · have hσ : -|s| ∈ symmInterval s := mem_symmInterval.2 (by rw [abs_neg, abs_abs])
    have := abs_le_mag (NonemptyInterval.sub_mem_sub _ _ hy hσ)
    rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg h (abs_nonneg s))] at this
    rw [← hym, abs_of_nonneg h]
    exact this
  · have hσ : |s| ∈ symmInterval s := mem_symmInterval.2 (by rw [abs_abs])
    have := abs_le_mag (NonemptyInterval.sub_mem_sub _ _ hy hσ)
    rw [abs_of_nonpos (by linarith [abs_nonneg s] : y - |s| ≤ 0)] at this
    rw [← hym, abs_of_nonpos h]
    linarith

/-- Symmetric intervals are ordered by their radii. -/
theorem symmInterval_le_symmInterval {s t : ℝ} (h : |s| ≤ |t|) : symmInterval s ≤ symmInterval t :=
  NonemptyInterval.le_def.2 ⟨neg_le_neg h, h⟩

/-- `(Y - P [-1, 1]) - Q [-1, 1] = Y - (|P| + |Q|) [-1, 1]`. -/
theorem sub_symmInterval_sub_symmInterval (Y : NonemptyInterval ℝ) (P Q : ℝ) :
    Y - symmInterval P - symmInterval Q = Y - symmInterval (|P| + |Q|) := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
    simp only [symmInterval, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
      abs_of_nonneg (add_nonneg (abs_nonneg P) (abs_nonneg Q))] <;> ring

/-- `Y - q [-1, 1] = Y + q [-1, 1]`. -/
theorem sub_symmInterval_eq_add (Y : NonemptyInterval ℝ) (q : ℝ) :
    Y - symmInterval q = Y + symmInterval q := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
    simp only [symmInterval, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
      NonemptyInterval.fst_add, NonemptyInterval.snd_add] <;> ring

/-- A sum of products with symmetric first factors is symmetric. -/
theorem sum_mul_eq_symmInterval {ι : Type*} {s : Finset ι} {F G : ι → NonemptyInterval ℝ}
    (hF : ∀ k ∈ s, F k = symmInterval (mag (F k))) :
    ∑ k ∈ s, mul (F k) (G k) = symmInterval (∑ k ∈ s, mag (F k) * mag (G k)) := by
  have : ∀ k ∈ s, mul (F k) (G k) = symmInterval (mag (F k) * mag (G k)) := fun k hk ↦ by
    conv_lhs => rw [hF k hk]
    rw [symmInterval_mul, abs_mag]
  rw [Finset.sum_congr rfl this, sum_symmInterval]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (mul_nonneg (mag_nonneg _) (mag_nonneg _))

/-- The **Krawczyk inverse** ([Neumaier, Theorem 3.7.8][Neumaier1990], (20) there):
`Mᴷ b = b + ⟨M⟩⁻¹ |M - I| |b| [-1, 1]`, with the interval vector `b` itself as the first
summand. -/
noncomputable def krawczykInverse (M : Matrix n n (NonemptyInterval ℝ))
    (b : n → NonemptyInterval ℝ) : n → NonemptyInterval ℝ :=
  fun i ↦ b i + symmInterval (((comparison M)⁻¹ *ᵥ ((M - 1).map mag *ᵥ (mag ∘ b))) i)

/-- **The Krawczyk inverse encloses the solution set** ([Neumaier, Theorem 3.7.8][Neumaier1990],
(21) there): for an H-matrix `M`, `Σ(M, b) ⊆ Mᴷ b`; hence also `Mᴴ b ⊆ Mᴷ b`
(`ConvexAnalysis.IntervalArith.IsHMatrix.hull_le_krawczykInverse`). -/
theorem IsHMatrix.solutionSet_subset_box_krawczykInverse (h : IsHMatrix M)
    (b : n → NonemptyInterval ℝ) : solutionSet M b ⊆ box (krawczykInverse M b) := by
  rintro x ⟨A, hA, hAx⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 (h.isRegular.isUnit hA)
  have hinv : ∀ y, A⁻¹ *ᵥ (A *ᵥ y) = y := fun y ↦ by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, one_mulVec]
  have hinv' : ∀ y, A *ᵥ (A⁻¹ *ᵥ y) = y := fun y ↦ by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]
  have hcx : A⁻¹ *ᵥ ((A - 1) *ᵥ (A *ᵥ x)) = A *ᵥ x - x := by
    rw [Matrix.sub_mulVec, one_mulVec, mulVec_sub, hinv, hinv]
  have h1 := h.abs_le_inv_mulVec hA (A⁻¹ *ᵥ ((A - 1) *ᵥ (A *ᵥ x)))
  rw [hinv', hcx] at h1
  have h2 : |(A - 1) *ᵥ (A *ᵥ x)| ≤ (M - 1).map mag *ᵥ (mag ∘ b) :=
    (abs_mulVec_le _ _).trans ((mulVec_le_mulVec_of_le (fun i k ↦ abs_sub_one_le_mag hA i k)
      (abs_nonneg _)).trans (mulVec_le_mulVec_of_nonneg (fun i k ↦ mag_nonneg _)
        fun i ↦ abs_le_mag (mem_box.1 hAx i)))
  have h3 := h1.trans (mulVec_le_mulVec_of_nonneg h.isMMatrix_comparison.inv_nonneg h2)
  refine mem_box.2 fun i ↦ ?_
  have hi : |x i - (A *ᵥ x) i| ≤ |((comparison M)⁻¹ *ᵥ ((M - 1).map mag *ᵥ (mag ∘ b))) i| := by
    rw [abs_sub_comm]
    exact (h3 i).trans (le_abs_self _)
  have := add_mem_add (mem_box.1 hAx i) (mem_symmInterval.2 hi)
  rwa [add_sub_cancel] at this

/-- **The Krawczyk inverse encloses the hull** ([Neumaier, Theorem 3.7.8][Neumaier1990], (21)
there): `Mᴴ b ⊆ Mᴷ b` for an H-matrix `M`. -/
theorem IsHMatrix.hull_le_krawczykInverse (h : IsHMatrix M) (b : n → NonemptyInterval ℝ) :
    hull M b h.isRegular ≤ krawczykInverse M b :=
  (hull_le_iff h.isRegular).2 (h.solutionSet_subset_box_krawczykInverse b)

/-- The transpose of an H-matrix is an H-matrix. -/
theorem IsHMatrix.transpose (h : IsHMatrix M) : IsHMatrix Mᵀ := by
  rw [isHMatrix_iff_isMMatrix_comparison, comparison_transpose]
  exact h.isMMatrix_comparison.transpose

/-- **Principal submatrices of H-matrices are H-matrices**: for an injective `e : p → n`,
`M.submatrix e e` is an H-matrix. -/
theorem IsHMatrix.submatrix {p : Type*} [Fintype p] [DecidableEq p] {e : p → n}
    (he : Function.Injective e) (h : IsHMatrix M) : IsHMatrix (M.submatrix e e) := by
  rw [isHMatrix_iff_isMMatrix_comparison, comparison_submatrix he]
  exact h.isMMatrix_comparison.submatrix he

end Comparison

/-! ### The matrix of the butterfly example -/

/-- The matrix `([2, 4], [-1, 1]; [-1, 1], [2, 4])` of [Neumaier, Example 3.4.1][Neumaier1990]
is strictly diagonally dominant, hence an H-matrix. -/
theorem isStrictlyDiagDominant_butterfly :
    IsStrictlyDiagDominant !![(⟨(2, 4), by norm_num⟩ : NonemptyInterval ℝ), ⟨(-1, 1), by norm_num⟩;
      ⟨(-1, 1), by norm_num⟩, ⟨(2, 4), by norm_num⟩] := by
  rw [isStrictlyDiagDominant_iff]
  intro i
  fin_cases i <;> norm_num [comparison, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mig, mag]

/-- The matrix of [Neumaier, Example 3.4.1][Neumaier1990] is not an M-matrix: its off-diagonal
entries `[-1, 1]` are not `≤ 0`. Neumaier's text after (9) in Section 3.7 calls it "diagonally
dominant, and hence an M-matrix", evidently a misprint for "H-matrix" (the next paragraph says
"strictly diagonally dominant, and hence an H-matrix"); it is a strictly diagonally dominant
H-matrix (`ConvexAnalysis.IntervalArith.isStrictlyDiagDominant_butterfly`). -/
theorem not_isMMatrix_butterfly :
    ¬ IsMMatrix !![(⟨(2, 4), by norm_num⟩ : NonemptyInterval ℝ), ⟨(-1, 1), by norm_num⟩;
      ⟨(-1, 1), by norm_num⟩, ⟨(2, 4), by norm_num⟩] := fun h ↦ by
  have := h.2 0 1 (by decide)
  norm_num at this

end IntervalArith

/-- [Neumaier, Example 3.6.2][Neumaier1990], corrected, for `n = 3`: for `A = tridiag(-1, 2, -1)`
the vector `uᵢ = (i + 1)(n + 1 - i) = (6, 6, 4)` gives `A u = (6, 2, 2)`, not
`(n + 3, 2, n + 3) = (6, 2, 6)` as stated there; `uᵢ = i (n + 1 - i) + n + 1 = (7, 8, 7)` gives
`(6, 2, 6)`. For `n ≥ 2` the first vector gives `A u = (n + 3, 2, …, 2)` (for `n = 1`, `A u =
(4)`). -/
theorem tridiagonal_mulVec_three :
    (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![6, 6, 4] = ![6, 2, 2] ∧
      (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![7, 8, 7] =
        ![6, 2, 6] := by
  constructor <;>
  · ext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end ConvexAnalysis
