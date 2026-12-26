/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.SpectralFunction
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Functions of the singular values of matrices

For a function `f` of vectors that does not change when the coordinates are permuted or replaced by
their absolute values, `X ↦ f (σ X)` is a function of the real `m × n` matrices, where `σ X` is the
vector of the singular values. This file proves von Neumann's trace inequality with its case of
equality, and with it the conjugates, convexity, subgradients and proximal operators of these
functions. Examples are in `SingularValueFunctionExamples.lean`.

## Main definitions

* `ConvexAnalysis.singularValueVector X`: the `min |m| |n|` singular values in decreasing order.
* `ConvexAnalysis.IsAbsPermSymmetric f`: `f` is invariant under permutations and absolute values.
* `ConvexAnalysis.signedPermIsometry`: the signed permutations of the coordinates.

## Main statements

* `ConvexAnalysis.exists_eq_mul_diagonal_singularValueVector`: the **singular value decomposition**
  `X = U diag(σ X) Vᵀ` in its thin form.
* `ConvexAnalysis.trace_transpose_mul_le_sum_singularValues`,
  `ConvexAnalysis.trace_transpose_mul_eq_sum_singularValues_iff`: **von Neumann's trace inequality**
  `tr (Xᵀ Y) ≤ ∑ i, σ i (X) σ i (Y)` and its case of equality.
* `ConvexAnalysis.norm_singularValueVector_sub_le`: the singular values are a nonexpansive function
  of the matrix.
* `ConvexAnalysis.exists_perm_singularValueVector_eq`,
  `ConvexAnalysis.IsAbsPermSymmetric.comp_singularValueVector_eq`: every factorization
  `X = U diag(v) Vᵀ` with orthonormal columns gives the singular values, and `f (σ X) = f v`.
* `ConvexAnalysis.IsAbsPermSymmetric.fenchelConjugate_comp_singularValueVector`: the **conjugate**
  of `f ∘ σ` is `f* ∘ σ`.
* `ConvexAnalysis.IsAbsPermSymmetric.convexFun_comp_singularValueVector_iff`,
  `ConvexAnalysis.IsAbsPermSymmetric.lowerSemicontinuous_comp_singularValueVector_iff`: `f ∘ σ` is
  convex, or lower semicontinuous, iff `f` is.
* `ConvexAnalysis.IsAbsPermSymmetric.hasSubgradientAt_comp_singularValueVector_iff`: subgradients.
* `ConvexAnalysis.IsAbsPermSymmetric.prox_comp_singularValueVector`: the **proximal operator** is
  `U diag(prox_f v) Vᵀ`; `ConvexAnalysis.prox_convexIndicator_setOf_singularValueVector_mem`: the
  projection onto a set of matrices described by their singular values.
* `ConvexAnalysis.IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff_exists`,
  `ConvexAnalysis.IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff`: the proximal points,
  also for nonconvex `f`.
* `ConvexAnalysis.exists_seminorm_singularValueVector`: unitarily invariant seminorms.

## Implementation notes

**The decomposition.** Beck writes `X = U S Vᵀ` with orthogonal `U`, `V` and a rectangular diagonal
matrix `S`. Here `U : Matrix m ι ℝ` and `V : Matrix n ι ℝ` have orthonormal columns, `Uᵀ U = 1` and
`Vᵀ V = 1`, for `ι = Fin (min |m| |n|)`, so that `diag(v)` is Mathlib's square `Matrix.diagonal` and
no case distinction between `m ≤ n` and `n ≤ m` is needed.
`ConvexAnalysis.mul_mul_transpose_eq_submatrix` translates the full form into this one, and
`ConvexAnalysis.exists_mul_diagonal_mul_transpose_eq_extend` one with fewer columns; for another
index type of the columns there is `ConvexAnalysis.submatrix_mul_diagonal_mul_transpose`. Matrices
without rows or columns and the zero matrix are included. In the theorems `v` may be in any order
and may have negative entries.

**Singular values** are those of Mathlib's `LinearMap.singularValues` for `Matrix.toEuclideanLin X`,
a finitely supported sequence. Mathlib has no singular value decomposition; the one here comes from
its eigenvectors of `Xᵀ X`.

**Proofs.** For `P = Uᵀ U'` and `Q = Vᵀ V'` the numbers `(P i j ^ 2 + Q i j ^ 2) / 2` bound
`P i j * Q i j` and have row and column sums at most `1`. Such a matrix is a block of a doubly
stochastic matrix of twice the size, so von Neumann's inequality follows from Birkhoff's theorem and
the rearrangement inequality, as Fan's does. The rest is an application of
`NormalDecomposition.lean`.

**Relation to other libraries.** Mathlib has no trace inequality of this kind; the open pull
requests
#32126 (singular values) and #44525 (Schatten classes) have none either (searched on 2026-12-26).
ReasBook (branch `v4.30.0`) proves the results of [Beck, Section 7.3][Beck] for matrices over
`Fin m`, `Fin n`. Nothing adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Section 7.3.
* [A. S. Lewis, *The convex analysis of unitarily invariant matrix functions*][Lewis1995], J. Convex
  Anal. 2 (1995).
* [L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*][Mirsky1960], Quart. J.
  Math. 11 (1960).
* [L. Mirsky, *A trace inequality of John von Neumann*][Mirsky1975], Monatsh. Math. 79 (1975).

## Tags

singular value, singular value decomposition, von Neumann's trace inequality, unitarily invariant
norm, symmetric gauge function, convex conjugate, proximal operator
-/

@[expose] public section

open Set Matrix WithLp
open scoped InnerProductSpace InnerProduct Matrix.Norms.Frobenius

namespace ConvexAnalysis

variable {m n ι κ : Type*} [Fintype m] [Fintype n] [Fintype ι] [Fintype κ]

/-! ### Matrices with orthonormal columns -/

section Columns

omit [Fintype n] [Fintype ι] in
/-- `Uᵀ U = 1` says that the columns of `U` are orthonormal. -/
theorem transpose_mul_self_eq_one_iff_orthonormal [DecidableEq ι] {U : Matrix m ι ℝ} :
    Uᵀ * U = 1 ↔ Orthonormal ℝ fun i ↦ (toLp 2 fun p ↦ U p i : EuclideanSpace ℝ m) := by
  rw [orthonormal_iff_ite, ← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  simp [PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm]

omit [Fintype ι] in
/-- **Bessel's inequality** for the product of two matrices with orthonormal columns: the squares
in each row of `Uᵀ U'` have a sum of at most `1`. -/
theorem sum_sq_transpose_mul_le_one [DecidableEq ι] [DecidableEq κ] {U : Matrix m ι ℝ}
    {U' : Matrix m κ ℝ} (hU : Uᵀ * U = 1) (hU' : U'ᵀ * U' = 1) (i : ι) :
    ∑ j, (Uᵀ * U') i j ^ 2 ≤ 1 := by
  have h1 := transpose_mul_self_eq_one_iff_orthonormal.1 hU
  have h2 := (transpose_mul_self_eq_one_iff_orthonormal.1 hU').sum_inner_products_le
    (s := Finset.univ) (toLp 2 fun p ↦ U p i)
  rw [h1.1 i, one_pow] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) h2
  rw [Real.norm_eq_abs, sq_abs]
  simp [PiLp.inner_apply, Matrix.mul_apply]

omit [Fintype κ] in
/-- The squares in each column of `Uᵀ U'` have a sum of at most `1`. -/
theorem sum_sq_transpose_mul_le_one' [DecidableEq ι] [DecidableEq κ] {U : Matrix m ι ℝ}
    {U' : Matrix m κ ℝ} (hU : Uᵀ * U = 1) (hU' : U'ᵀ * U' = 1) (j : κ) :
    ∑ i, (Uᵀ * U') i j ^ 2 ≤ 1 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) (sum_sq_transpose_mul_le_one hU' hU j)
  rw [← transpose_apply (Uᵀ * U'), transpose_mul, transpose_transpose]

/-- **A full singular value decomposition is a thin one**: if `S` is zero except for the entries
`v i` at the positions `(e i, e' i)`, then `U S Vᵀ = U₁ diag(v) V₁ᵀ`, where `U₁`, `V₁` consist of
the columns `e i` of `U` and `e' i` of `V`. -/
theorem mul_mul_transpose_eq_submatrix [DecidableEq m] [DecidableEq n] [DecidableEq ι]
    (U : Matrix m m ℝ) (V : Matrix n n ℝ) {S : Matrix m n ℝ} {v : ι → ℝ} {e : ι → m} {e' : ι → n}
    (hS : ∀ p q, S p q = ∑ i, if e i = p ∧ e' i = q then v i else 0) :
    U * S * Vᵀ = U.submatrix id e * diagonal v * (V.submatrix id e')ᵀ := by
  have h1 : S = (1 : Matrix m m ℝ).submatrix id e * diagonal v *
      ((1 : Matrix n n ℝ).submatrix id e')ᵀ := by
    ext p q
    rw [hS]
    simp only [Matrix.mul_apply (N := transpose _), mul_diagonal, submatrix_apply, id,
      transpose_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : e i = p
    · subst h
      by_cases h' : e' i = q
      · subst h'
        simp
      · simp [h', Ne.symm h']
    · simp [h, Ne.symm h]
  have h2 : U * (1 : Matrix m m ℝ).submatrix id e = U.submatrix id e := by
    ext p i
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h3 : V * (1 : Matrix n n ℝ).submatrix id e' = V.submatrix id e' := by
    ext p i
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h1, ← h2, ← h3, transpose_mul]
  simp only [Matrix.mul_assoc]

end Columns

/-! ### Doubly substochastic matrices -/

/-- A matrix with nonnegative entries and row and column sums at most `1` does not increase
`∑ i, a i b i` for two nonnegative vectors in the same order. -/
theorem sum_mul_le_sum_mul_of_sum_le_one [DecidableEq ι] {W : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ W i j)
    (hr : ∀ i, ∑ j, W i j ≤ 1) (hc : ∀ j, ∑ i, W i j ≤ 1) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hab : Monovary a b) :
    ∑ i, ∑ j, a i * b j * W i j ≤ ∑ i, a i * b i := by
  -- a doubly stochastic matrix of twice the size
  set Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks W (diagonal fun i ↦ 1 - ∑ j, W i j)
    (diagonal fun j ↦ 1 - ∑ i, W i j) Wᵀ
  have hZ : Z ∈ doublyStochastic ℝ (ι ⊕ ι) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | i) (j | j)
      · exact h0 i j
      · simp only [Z, fromBlocks_apply₁₂, diagonal_apply]
        split_ifs
        exacts [sub_nonneg.2 (hr i), le_rfl]
      · simp only [Z, fromBlocks_apply₂₁, diagonal_apply]
        split_ifs
        exacts [sub_nonneg.2 (hc i), le_rfl]
      · exact h0 j i
    · rintro (i | i) <;> simp [Z, Fintype.sum_sum_type, diagonal_apply]
    · rintro (i | i) <;> simp [Z, Fintype.sum_sum_type, diagonal_apply]
  have hab' : Monovary (Sum.elim a 0 : ι ⊕ ι → ℝ) (Sum.elim b 0) := by
    rintro (i | i) (j | j) h
    · exact hab h
    · exact absurd h (not_lt.2 (hb i))
    · exact ha j
    · exact le_rfl
  have := sum_mul_le_sum_mul_of_mem_doublyStochastic hZ hab'
  simpa [Z, Fintype.sum_sum_type] using this

/-! ### Absolutely permutation symmetric functions -/

/-- `f` is **absolutely permutation symmetric** if it does not change when the coordinates are
permuted or replaced by their absolute values [Beck, Example 7.8][Beck]; `f` need not be proper. -/
structure IsAbsPermSymmetric (f : EuclideanSpace ℝ ι → EReal) : Prop where
  /-- `f` is permutation symmetric. -/
  isPermSymmetric : IsPermSymmetric f
  /-- `f` depends on the absolute values of the coordinates only. -/
  apply_abs : ∀ x : EuclideanSpace ℝ ι, f (toLp 2 fun i ↦ |x i|) = f x

/-- The change of the signs of the coordinates `i` with `s i = true`, as a linear isometry. -/
noncomputable def signIsometry (s : ι → Bool) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
    if s i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The value of `signIsometry`. -/
@[simp]
theorem signIsometry_apply (s : ι → Bool) (x : EuclideanSpace ℝ ι) :
    signIsometry s x = toLp 2 fun i ↦ (if s i then -1 else 1) * x i := by
  ext i
  by_cases h : s i <;> simp [signIsometry, h]

/-- The signed permutations of the coordinates: a permutation followed by changes of signs. -/
noncomputable def signedPermIsometry (p : (ι → Bool) × Equiv.Perm ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  (permIsometry p.2).trans (signIsometry p.1)

/-- The value of `signedPermIsometry`. -/
@[simp]
theorem signedPermIsometry_apply (p : (ι → Bool) × Equiv.Perm ι) (x : EuclideanSpace ℝ ι) :
    signedPermIsometry p x = toLp 2 fun i ↦ (if p.1 i then -1 else 1) * x (p.2 i) := by
  simp [signedPermIsometry]

private theorem abs_sign_mul (b : Bool) (t : ℝ) : |(if b then -1 else 1) * t| = |t| := by
  cases b <;> simp

/-- An absolutely permutation symmetric function is invariant under the signed permutations. -/
theorem IsAbsPermSymmetric.apply_eq {f : EuclideanSpace ℝ ι → EReal} (hf : IsAbsPermSymmetric f) :
    ∀ g ∈ range (signedPermIsometry (ι := ι)), ∀ x, f (g x) = f x := by
  rintro _ ⟨p, rfl⟩ x
  rw [← hf.apply_abs, ← hf.apply_abs x, signedPermIsometry_apply]
  simp only [abs_sign_mul]
  exact hf.isPermSymmetric p.2 (toLp 2 fun i ↦ |x i|)

/-- `x ↦ ∑ i, φ (x i)` is absolutely permutation symmetric for even `φ`. -/
theorem isAbsPermSymmetric_sum {φ : ℝ → EReal} (hφ : ∀ t, φ (-t) = φ t) :
    IsAbsPermSymmetric fun x : EuclideanSpace ℝ ι ↦ ∑ i, φ (x i) :=
  ⟨isPermSymmetric_sum φ, fun x ↦ Finset.sum_congr rfl fun i _ ↦ by
    rcases abs_choice (x i) with h | h <;> simp only [h, hφ]⟩

omit [Fintype ι] in
/-- A function of an absolutely permutation symmetric function has this symmetry, for example a
multiple. -/
theorem IsAbsPermSymmetric.comp_left {f : EuclideanSpace ℝ ι → EReal} (hf : IsAbsPermSymmetric f)
    (φ : EReal → EReal) : IsAbsPermSymmetric fun x ↦ φ (f x) :=
  ⟨hf.isPermSymmetric.comp_left φ, fun x ↦ congrArg φ (hf.apply_abs x)⟩

omit [Fintype ι] in
/-- The indicator function of a set that is invariant under permutations and that contains `x` iff
it contains `|x|` is absolutely permutation symmetric. -/
theorem isAbsPermSymmetric_convexIndicator {C : Set (EuclideanSpace ℝ ι)}
    (hC : ∀ (σ : Equiv.Perm ι), ∀ x ∈ C, toLp 2 (fun i ↦ x (σ i)) ∈ C)
    (habs : ∀ x : EuclideanSpace ℝ ι, toLp 2 (fun i ↦ |x i|) ∈ C ↔ x ∈ C) :
    IsAbsPermSymmetric (convexIndicator C) :=
  ⟨isPermSymmetric_convexIndicator hC, fun x ↦ by
    by_cases h : x ∈ C
    · rw [convexIndicator_of_mem h, convexIndicator_of_mem ((habs x).2 h)]
    · rw [convexIndicator_of_notMem h, convexIndicator_of_notMem (mt (habs x).1 h)]⟩

/-- The conjugate of an absolutely permutation symmetric function has the same symmetry, a case of
[Beck, Theorem 7.9][Beck]. -/
theorem IsAbsPermSymmetric.fenchelConjugate {f : EuclideanSpace ℝ ι → EReal}
    (hf : IsAbsPermSymmetric f) : IsAbsPermSymmetric (fenchelConjugate f) := by
  refine ⟨hf.isPermSymmetric.fenchelConjugate, fun x ↦ ?_⟩
  have e : (toLp 2 fun i ↦ |x i| : EuclideanSpace ℝ ι) =
      signedPermIsometry (fun i ↦ decide (x i < 0), 1) x := by
    ext i
    by_cases h : x i < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (not_lt.1 h)]
  rw [e]
  exact fenchelConjugate_apply_linearIsometryEquiv (hf.apply_eq _ ⟨_, rfl⟩) x

/-! ### The singular value decomposition -/

variable [DecidableEq n]

/-- The **vector of the singular values** `σ X` of a real `m × n` matrix, in decreasing order:
the first `min |m| |n|` of Mathlib's `LinearMap.singularValues`; the later ones are `0`. -/
noncomputable def singularValueVector (X : Matrix m n ℝ) :
    EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) :=
  toLp 2 fun i ↦ (toEuclideanLin X).singularValues i

/-- The coordinates of `singularValueVector` are Mathlib's singular values. -/
theorem singularValueVector_apply (X : Matrix m n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    singularValueVector X i = (toEuclideanLin X).singularValues i := rfl

/-- Singular values are nonnegative. -/
theorem singularValueVector_nonneg (X : Matrix m n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) : 0 ≤ singularValueVector X i :=
  LinearMap.singularValues_nonneg _ _

/-- The singular values are in decreasing order. -/
theorem antitone_singularValueVector (X : Matrix m n ℝ) :
    Antitone fun i ↦ singularValueVector X i := fun _ _ hij ↦
  LinearMap.singularValues_antitone _ hij

/-- Mathlib's sequence of the singular values of an `m × n` matrix is zero from the index
`min |m| |n|` on, so `singularValueVector` omits only zeros. -/
theorem singularValues_eq_zero_of_min_card_le (X : Matrix m n ℝ) {j : ℕ}
    (hj : min (Fintype.card m) (Fintype.card n) ≤ j) : (toEuclideanLin X).singularValues j = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
  refine le_trans (le_min ?_ ?_) hj
  · simpa using (toEuclideanLin X).range.finrank_le
  · simpa using (toEuclideanLin X).finrank_range_le

omit [DecidableEq n] in
private theorem exists_orthonormal_extension {k : ℕ} (hk : k ≤ Fintype.card m)
    {w : Fin k → EuclideanSpace ℝ m} {s : Set (Fin k)} (hw : Orthonormal ℝ (s.domRestrict w)) :
    ∃ U : Matrix m (Fin k) ℝ, Uᵀ * U = 1 ∧ ∀ i ∈ s, (toLp 2 fun p ↦ U p i) = w i := by
  classical
  -- extend to an orthonormal basis indexed by `Fin (card m)`
  let w' : Fin (Fintype.card m) → EuclideanSpace ℝ m := fun i ↦ if h : i.1 < k then w ⟨i, h⟩ else 0
  have hw' : ∀ i : Fin k, w' (Fin.castLE hk i) = w i := fun i ↦ by simp [w']
  have ho : Orthonormal ℝ ((Fin.castLE hk '' s).domRestrict w') := by
    rw [orthonormal_iff_ite] at hw ⊢
    rintro ⟨_, i, hi, rfl⟩ ⟨_, j, hj, rfl⟩
    have := hw ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq] at this ⊢
    rw [hw', hw', this]
    rcases eq_or_ne i j with rfl | h
    · simp
    · rw [ite_eq_right h, ite_eq_right fun h' ↦
        h (Fin.castLE_injective hk (congrArg Subtype.val h'))]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨of fun p i ↦ b (Fin.castLE hk i) p, ?_, fun i hi ↦ ?_⟩
  · rw [transpose_mul_self_eq_one_iff_orthonormal]
    exact b.orthonormal.comp _ (Fin.castLE_injective hk)
  · rw [← hw' i, ← hb _ (mem_image_of_mem _ hi)]
    rfl

/-- **The singular value decomposition** of a real matrix in its thin form: `X = U diag(σ X) Vᵀ`,
where `U` and `V` have `min |m| |n|` orthonormal columns. -/
theorem exists_eq_mul_diagonal_singularValueVector (X : Matrix m n ℝ) :
    ∃ (U : Matrix m (Fin (min (Fintype.card m) (Fintype.card n))) ℝ)
      (V : Matrix n (Fin (min (Fintype.card m) (Fintype.card n))) ℝ),
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ X = U * diagonal (singularValueVector X) * Vᵀ := by
  classical
  set T := toEuclideanLin X with hT
  set k := min (Fintype.card m) (Fintype.card n)
  have hkn : k ≤ Fintype.card n := min_le_right _ _
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have hb : ∀ i j, ⟪T (b i), T (b j)⟫_ℝ = if i = j then T.singularValues j ^ 2 else 0 := by
    intro i j
    have h := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn j
    rw [← T.sq_singularValues_fin hn] at h
    rw [← LinearMap.adjoint_inner_right]
    change ⟪b i, (LinearMap.adjoint T ∘ₗ T) (b j)⟫_ℝ = _
    rw [h, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
    split_ifs <;> simp
  have hzero : ∀ j : Fin (Fintype.card n), T.singularValues j = 0 → T (b j) = 0 := fun j hj ↦ by
    have := hb j j
    rw [ite_eq_left rfl, hj, zero_pow two_ne_zero] at this
    exact inner_self_eq_zero.1 this
  -- the left singular vectors, where the singular value is not zero
  obtain ⟨U, hU, hUw⟩ := exists_orthonormal_extension (m := m) (k := k) (min_le_left _ _)
    (w := fun i ↦ (T.singularValues i)⁻¹ • T (b (Fin.castLE hkn i)))
    (s := {i | T.singularValues i ≠ 0}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hj' : T.singularValues j ≠ 0 := hj
      simp only [Set.domRestrict_apply, real_inner_smul_left, real_inner_smul_right, hb,
        Subtype.mk.injEq, Fin.castLE_inj, Fin.val_castLE]
      split_ifs with h
      · subst h
        field_simp
      · simp)
  refine ⟨U, of fun q i ↦ b (Fin.castLE hkn i) q, hU, ?_, ?_⟩
  · rw [transpose_mul_self_eq_one_iff_orthonormal]
    exact b.orthonormal.comp _ (Fin.castLE_injective hkn)
  · have hTb : ∀ i : Fin k, ∀ p, T (b (Fin.castLE hkn i)) p = T.singularValues i * U p i := by
      intro i p
      by_cases h : T.singularValues i = 0
      · rw [hzero _ h, h, zero_mul]
        rfl
      · have := congrArg (fun z : EuclideanSpace ℝ m ↦ z p) (hUw i h)
        simp only [PiLp.smul_apply, smul_eq_mul] at this
        rw [this, mul_inv_cancel_left₀ h]
    ext p q
    have h1 : X p q = T (EuclideanSpace.single q 1) p := by
      simp [hT, toLpLin_apply]
    have h2 : EuclideanSpace.single q (1 : ℝ) = ∑ j, b j q • b j := by
      conv_lhs => rw [← b.sum_repr (EuclideanSpace.single q (1 : ℝ))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [b.repr_apply_apply]
      simp [EuclideanSpace.inner_single_right]
    have h3 : X p q = ∑ j, b j q * T (b j) p := by
      rw [h1, h2, map_sum]
      simp
    have h4 : ∑ j, b j q * T (b j) p =
        ∑ i : Fin k, b (Fin.castLE hkn i) q * T (b (Fin.castLE hkn i)) p := by
      rw [← Finset.sum_image (f := fun j ↦ b j q * T (b j) p) (s := Finset.univ)
        (g := Fin.castLE hkn) (Fin.castLE_injective hkn).injOn]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have : k ≤ j := by
        by_contra! h
        exact hj (Finset.mem_image.2 ⟨⟨j, h⟩, Finset.mem_univ _, rfl⟩)
      rw [hzero j (singularValues_eq_zero_of_min_card_le X this)]
      simp
    rw [h3, h4]
    simp only [Matrix.mul_apply (N := transpose _), mul_diagonal, transpose_apply, of_apply, hTb]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [singularValueVector_apply]
      ring

/-- **The singular values are a normal decomposition** of the `m × n` matrices, with the maps
`x ↦ U diag(x) Vᵀ` for `U`, `V` with orthonormal columns, the signed permutations, and the
nonnegative decreasing vectors. -/
theorem isNormalDecomposition_singularValueVector :
    IsNormalDecomposition (singularValueVector (m := m) (n := n))
      {D | ∃ U V, ∃ (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1), D = diagonalIsometry U V hU hV}
      (range signedPermIsometry) {x | (∀ i, 0 ≤ x i) ∧ Antitone fun i ↦ x i} where
  mem X := ⟨singularValueVector_nonneg X, antitone_singularValueVector X⟩
  exists_apply_eq X := by
    obtain ⟨U, V, hU, hV, h⟩ := exists_eq_mul_diagonal_singularValueVector X
    exact ⟨_, ⟨U, V, hU, hV, rfl⟩, h.symm⟩
  inner_le := by
    rintro _ ⟨U, V, hU, hV, rfl⟩ _ ⟨U', V', hU', hV', rfl⟩ a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    rw [diagonalIsometry_apply, diagonalIsometry_apply, inner_mul_diagonal_mul_transpose]
    calc _ ≤ ∑ i, ∑ j, a i * b j * (((Uᵀ * U') i j ^ 2 + (Vᵀ * V') i j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha i) (hb j))
          linarith [two_mul_le_add_sq ((Uᵀ * U') i j) ((Vᵀ * V') i j)]
      _ ≤ ∑ i, a i * b i := by
          refine sum_mul_le_sum_mul_of_sum_le_one
            (W := of fun i j ↦ ((Uᵀ * U') i j ^ 2 + (Vᵀ * V') i j ^ 2) / 2)
            (fun i j ↦ by rw [of_apply]; positivity) (fun i ↦ ?_) (fun j ↦ ?_) ha hb
            (ha'.monovary hb')
          · simp only [of_apply]
            rw [← Finset.sum_div, Finset.sum_add_distrib]
            linarith [sum_sq_transpose_mul_le_one hU hU' i, sum_sq_transpose_mul_le_one hV hV' i]
          · simp only [of_apply]
            rw [← Finset.sum_div, Finset.sum_add_distrib]
            linarith [sum_sq_transpose_mul_le_one' hU hU' j, sum_sq_transpose_mul_le_one' hV hV' j]
      _ = ⟪a, b⟫_ℝ := by simp [PiLp.inner_apply, mul_comm]
  exists_symm := by
    rintro _ ⟨U, V, hU, hV, rfl⟩ x
    set σ := Tuple.sort fun i ↦ -|x i|
    set s : Fin (min (Fintype.card m) (Fintype.card n)) → Bool := fun i ↦ decide (x (σ i) < 0)
    set ε : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ := fun i ↦ if s i then -1 else 1
    have hε : ∀ i, ε i * ε i = 1 := fun i ↦ by by_cases h : s i <;> simp [ε, h]
    have hg : ∀ i, signedPermIsometry (s, σ) x i = |x (σ i)| := fun i ↦ by
      by_cases h : x (σ i) < 0
      · simp [s, h, abs_of_neg h]
      · simp [s, h, abs_of_nonneg (not_lt.1 h)]
    refine ⟨_, ⟨(s, σ), rfl⟩, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, _,
      ⟨U.submatrix id σ * diagonal ε, V.submatrix id σ, ?_,
        transpose_mul_self_submatrix hV σ.injective, rfl⟩,
      ?_⟩
    · rw [hg]
      exact abs_nonneg _
    · have := Tuple.monotone_sort (fun i ↦ -|x i|) hij
      simp only [hg]
      simpa using this
    · rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (_ᵀ),
        transpose_mul_self_submatrix hU σ.injective, Matrix.one_mul, diagonal_mul_diagonal]
      simp only [hε, diagonal_one]
    · rw [diagonalIsometry_apply, diagonalIsometry_apply,
        ← submatrix_mul_diagonal_mul_transpose U V x σ,
        Matrix.mul_assoc (U.submatrix id σ) (diagonal ε), diagonal_mul_diagonal]
      congr 3
      funext i
      rw [signedPermIsometry_apply]
      change x (σ i) = ε i * (ε i * x (σ i))
      rw [← mul_assoc, hε, one_mul]

/-! ### Von Neumann's inequality -/

section Trace

variable {X Y : Matrix m n ℝ}

/-- **Von Neumann's trace inequality**, part of [Beck, Theorem 7.25][Beck]:
`tr (Xᵀ Y) ≤ ∑ i, σ i (X) σ i (Y)` for real `m × n` matrices [Mirsky1975]. -/
theorem trace_transpose_mul_le_sum_singularValues (X Y : Matrix m n ℝ) :
    trace (Xᵀ * Y) ≤ ∑ i, singularValueVector X i * singularValueVector Y i := by
  have h := isNormalDecomposition_singularValueVector.inner_le_inner X Y
  simpa [inner_eq_trace, PiLp.inner_apply, mul_comm] using h

/-- **Equality in von Neumann's inequality**, part of [Beck, Theorem 7.25][Beck]: it holds iff `X`
and `Y` have a singular value decomposition with the same `U` and `V`. -/
theorem trace_transpose_mul_eq_sum_singularValues_iff :
    trace (Xᵀ * Y) = ∑ i, singularValueVector X i * singularValueVector Y i ↔
      ∃ (U : Matrix m (Fin (min (Fintype.card m) (Fintype.card n))) ℝ)
        (V : Matrix n (Fin (min (Fintype.card m) (Fintype.card n))) ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
          X = U * diagonal (singularValueVector X) * Vᵀ ∧
          Y = U * diagonal (singularValueVector Y) * Vᵀ := by
  have h := (isNormalDecomposition_singularValueVector (m := m) (n := n)).inner_eq_iff
    (X := X) (Y := Y)
  have e : ⟪singularValueVector X, singularValueVector Y⟫_ℝ =
      ∑ i, singularValueVector X i * singularValueVector Y i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [inner_eq_trace, e] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨_, ⟨U, V, hU, hV, rfl⟩, h1, h2⟩
    exact ⟨U, V, hU, hV, h1.symm, h2.symm⟩
  · rintro ⟨U, V, hU, hV, h1, h2⟩
    exact ⟨_, ⟨U, V, hU, hV, rfl⟩, h1.symm, h2.symm⟩

/-- The vector of the singular values has the Frobenius norm of the matrix. -/
theorem norm_singularValueVector (X : Matrix m n ℝ) : ‖singularValueVector X‖ = ‖X‖ :=
  isNormalDecomposition_singularValueVector.norm_apply X

/-- **The singular values are a nonexpansive function of the matrix**: `‖σ X - σ Y‖ ≤ ‖X - Y‖` with
the Frobenius norm, a case of the theorem of Mirsky [Mirsky1960]. -/
theorem norm_singularValueVector_sub_le (X Y : Matrix m n ℝ) :
    ‖singularValueVector X - singularValueVector Y‖ ≤ ‖X - Y‖ :=
  isNormalDecomposition_singularValueVector.norm_sub_le X Y

/-- The vector of the singular values is a continuous function of the matrix. -/
@[fun_prop]
theorem continuous_singularValueVector : Continuous (singularValueVector (m := m) (n := n)) :=
  (isNormalDecomposition_singularValueVector (m := m) (n := n)).lipschitzWith.continuous

/-- `X` and `-X` have the same singular values. -/
@[simp]
theorem singularValueVector_neg (X : Matrix m n ℝ) :
    singularValueVector (-X) = singularValueVector X := by
  obtain ⟨U, V, hU, hV, h⟩ := exists_eq_mul_diagonal_singularValueVector X
  have hU' : (-U)ᵀ * -U = 1 := by simp [hU]
  have := isNormalDecomposition_singularValueVector.apply_of_mem ⟨-U, V, hU', hV, rfl⟩
    ⟨singularValueVector_nonneg X, antitone_singularValueVector X⟩
  rwa [diagonalIsometry_apply, Matrix.neg_mul, Matrix.neg_mul, ← h] at this

/-- Von Neumann's trace inequality with the absolute value of the trace. -/
theorem abs_trace_transpose_mul_le_sum_singularValues (X Y : Matrix m n ℝ) :
    |trace (Xᵀ * Y)| ≤ ∑ i, singularValueVector X i * singularValueVector Y i := by
  refine abs_le'.2 ⟨trace_transpose_mul_le_sum_singularValues X Y, ?_⟩
  simpa using trace_transpose_mul_le_sum_singularValues (-X) Y

end Trace

/-! ### Factorizations -/

section Factorization

omit [Fintype n] [Fintype κ] [DecidableEq n] in
private theorem orthonormal_extend [DecidableEq κ] {k : ℕ} (e : κ ↪ Fin k)
    {w : κ → EuclideanSpace ℝ m} (hw : Orthonormal ℝ w) :
    Orthonormal ℝ ((range e).domRestrict (Function.extend e w 0)) := by
  rw [orthonormal_iff_ite] at hw ⊢
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  simp only [Set.domRestrict_apply, e.injective.extend_apply, hw]
  rcases eq_or_ne a b with rfl | h
  · simp
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (e.injective (congrArg Subtype.val h'))]

omit [DecidableEq n] in
/-- **Every factorization extends to one with `min |m| |n|` columns**: if `U` and `V` have
orthonormal columns indexed by `κ`, then `κ` embeds into `Fin (min |m| |n|)`, and
`U diag(v) Vᵀ = U₁ diag(v₁) V₁ᵀ`, where `v₁` is `v` filled up with zeros. For example `κ` can have
as many elements as the rank of the matrix. -/
theorem exists_mul_diagonal_mul_transpose_eq_extend [DecidableEq κ] {U : Matrix m κ ℝ}
    {V : Matrix n κ ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∃ (e : κ ↪ Fin (min (Fintype.card m) (Fintype.card n)))
      (U₁ : Matrix m (Fin (min (Fintype.card m) (Fintype.card n))) ℝ)
      (V₁ : Matrix n (Fin (min (Fintype.card m) (Fintype.card n))) ℝ), U₁ᵀ * U₁ = 1 ∧ V₁ᵀ * V₁ = 1 ∧
        ∀ v : κ → ℝ, U * diagonal v * Vᵀ = U₁ * diagonal (Function.extend e v 0) * V₁ᵀ := by
  classical
  have hU' := transpose_mul_self_eq_one_iff_orthonormal.1 hU
  have hV' := transpose_mul_self_eq_one_iff_orthonormal.1 hV
  have hcard : Fintype.card κ ≤ Fintype.card (Fin (min (Fintype.card m) (Fintype.card n))) := by
    rw [Fintype.card_fin]
    refine le_min ?_ ?_
    · simpa using hU'.linearIndependent.fintype_card_le_finrank
    · simpa using hV'.linearIndependent.fintype_card_le_finrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨U₁, hU₁, hU₂⟩ := exists_orthonormal_extension (min_le_left _ _)
    (orthonormal_extend e hU')
  obtain ⟨V₁, hV₁, hV₂⟩ := exists_orthonormal_extension (min_le_right _ _)
    (orthonormal_extend e hV')
  refine ⟨e, U₁, V₁, hU₁, hV₁, fun v ↦ ?_⟩
  ext p q
  simp only [Matrix.mul_apply (N := transpose _), mul_diagonal, transpose_apply]
  refine Fintype.sum_of_injective e e.injective _ _ (fun i hi ↦ ?_) fun a ↦ ?_
  · rw [Function.extend_apply' _ _ _ hi]
    simp
  · have h1 := congrArg (fun z : EuclideanSpace ℝ m ↦ z p) (hU₂ _ (mem_range_self a))
    have h2 := congrArg (fun z : EuclideanSpace ℝ n ↦ z q) (hV₂ _ (mem_range_self a))
    simp only [e.injective.extend_apply] at h1 h2 ⊢
    rw [h1, h2]

variable {X : Matrix m n ℝ} {U : Matrix m (Fin (min (Fintype.card m) (Fintype.card n))) ℝ}
  {V : Matrix n (Fin (min (Fintype.card m) (Fintype.card n))) ℝ}
  {v : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ}
  {f : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) → EReal}

/-- **The singular values do not depend on the factorization**: if `X = U diag(v) Vᵀ`, where `U` and
`V` have orthonormal columns, then `σ X` is a permutation of `|v|`; `v` may have negative entries.
-/
theorem exists_perm_singularValueVector_eq (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal v * Vᵀ) :
    ∃ σ : Equiv.Perm (Fin (min (Fintype.card m) (Fintype.card n))),
      ∀ i, singularValueVector X i = |v (σ i)| := by
  obtain ⟨_, ⟨⟨s, σ⟩, rfl⟩, h⟩ := isNormalDecomposition_singularValueVector.exists_apply_eq_symm
    ⟨U, V, hU, hV, rfl⟩ (toLp 2 v)
  refine ⟨σ, fun i ↦ ?_⟩
  rw [diagonalIsometry_apply, ← hX] at h
  rw [← abs_of_nonneg (singularValueVector_nonneg X i), h, signedPermIsometry_apply]
  exact abs_sign_mul (s i) (v (σ i))

/-- **The value of a function of the singular values** from any factorization `X = U diag(v) Vᵀ`
with orthonormal columns: `f (σ X) = f v`. -/
theorem IsAbsPermSymmetric.comp_singularValueVector_eq (hf : IsAbsPermSymmetric f)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hX : X = U * diagonal v * Vᵀ) :
    f (singularValueVector X) = f (toLp 2 v) := by
  rw [hX]
  exact isNormalDecomposition_singularValueVector.comp_apply hf.apply_eq ⟨U, V, hU, hV, rfl⟩
    (toLp 2 v)

/-- `exists_perm_singularValueVector_eq` for columns indexed by any type `κ` with `min |m| |n|`
elements, for example `Fin 2` for a `3 × 2` matrix. -/
theorem exists_equiv_singularValueVector_eq [DecidableEq κ]
    (e : Fin (min (Fintype.card m) (Fintype.card n)) ≃ κ) {U : Matrix m κ ℝ} {V : Matrix n κ ℝ}
    {v : κ → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hX : X = U * diagonal v * Vᵀ) :
    ∃ σ : Fin (min (Fintype.card m) (Fintype.card n)) ≃ κ,
      ∀ i, singularValueVector X i = |v (σ i)| := by
  obtain ⟨σ, h⟩ := exists_perm_singularValueVector_eq (transpose_mul_self_submatrix hU e.injective)
    (transpose_mul_self_submatrix hV e.injective)
    (hX.trans (submatrix_mul_diagonal_mul_transpose U V v e).symm)
  exact ⟨σ.trans e, h⟩

/-- `IsAbsPermSymmetric.comp_singularValueVector_eq` for columns indexed by any type `κ` with
`min |m| |n|` elements; the choice of `e` does not matter. -/
theorem IsAbsPermSymmetric.comp_singularValueVector_eq_of_equiv [DecidableEq κ]
    (hf : IsAbsPermSymmetric f) (e : Fin (min (Fintype.card m) (Fintype.card n)) ≃ κ)
    {U : Matrix m κ ℝ} {V : Matrix n κ ℝ} {v : κ → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal v * Vᵀ) : f (singularValueVector X) = f (toLp 2 fun i ↦ v (e i)) :=
  hf.comp_singularValueVector_eq (transpose_mul_self_submatrix hU e.injective)
    (transpose_mul_self_submatrix hV e.injective)
    (hX.trans (submatrix_mul_diagonal_mul_transpose U V v e).symm)

/-- **The conjugate of a function of the singular values** [Beck, Theorem 7.26][Beck]:
`(f ∘ σ)* = f* ∘ σ` for every absolutely permutation symmetric `f` [Lewis1995]. -/
theorem IsAbsPermSymmetric.fenchelConjugate_comp_singularValueVector (hf : IsAbsPermSymmetric f) :
    ConvexAnalysis.fenchelConjugate (fun X : Matrix m n ℝ ↦ f (singularValueVector X)) =
      fun Y ↦ ConvexAnalysis.fenchelConjugate f (singularValueVector Y) :=
  isNormalDecomposition_singularValueVector.fenchelConjugate_comp hf.apply_eq

/-- **`f ∘ σ` is convex iff `f` is**, for every absolutely permutation symmetric `f`: more general
than [Beck, Theorem 7.28][Beck], where `f` is proper and convexity is combined with closedness. -/
theorem IsAbsPermSymmetric.convexFun_comp_singularValueVector_iff (hf : IsAbsPermSymmetric f) :
    ConvexFun (fun X : Matrix m n ℝ ↦ f (singularValueVector X)) ↔ ConvexFun f :=
  isNormalDecomposition_singularValueVector.convexFun_comp_iff (finite_range _) hf.apply_eq

/-- **`f ∘ σ` is lower semicontinuous iff `f` is**, part of [Beck, Theorem 7.28][Beck]; `f` need not
be proper or convex. -/
theorem IsAbsPermSymmetric.lowerSemicontinuous_comp_singularValueVector_iff
    (hf : IsAbsPermSymmetric f) :
    LowerSemicontinuous (fun X : Matrix m n ℝ ↦ f (singularValueVector X)) ↔
      LowerSemicontinuous f :=
  isNormalDecomposition_singularValueVector.lowerSemicontinuous_comp_iff hf.apply_eq

/-- `f ∘ σ` is proper iff `f` is. -/
theorem IsAbsPermSymmetric.isProper_comp_singularValueVector_iff (hf : IsAbsPermSymmetric f) :
    IsProper (fun X : Matrix m n ℝ ↦ f (singularValueVector X)) ↔ IsProper f :=
  isNormalDecomposition_singularValueVector.isProper_comp_iff hf.apply_eq

/-- **The subgradients of a function of the singular values** [Lewis1995]: `Y ∈ ∂(f ∘ σ) X` iff
`X = U diag(v) Vᵀ` and `Y = U diag(u) Vᵀ` for some `U`, `V` with orthonormal columns and
`u ∈ ∂f v`. -/
theorem IsAbsPermSymmetric.hasSubgradientAt_comp_singularValueVector_iff
    (hf : IsAbsPermSymmetric f) {Y : Matrix m n ℝ} :
    HasSubgradientAt (fun X : Matrix m n ℝ ↦ f (singularValueVector X)) Y X ↔
      ∃ (U : Matrix m (Fin (min (Fintype.card m) (Fintype.card n))) ℝ)
        (V : Matrix n (Fin (min (Fintype.card m) (Fintype.card n))) ℝ)
        (u v : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))),
          Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ X = U * diagonal v * Vᵀ ∧ Y = U * diagonal u * Vᵀ ∧
            HasSubgradientAt f u v := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ :=
      (isNormalDecomposition_singularValueVector.hasSubgradientAt_comp_iff hf.apply_eq).1 h
    obtain ⟨_, ⟨U, V, hU, hV, rfl⟩, hX, hY⟩ :=
      (isNormalDecomposition_singularValueVector (m := m) (n := n)).inner_eq_iff.1 h2
    exact ⟨U, V, _, _, hU, hV, hX.symm, hY.symm, h1⟩
  · rintro ⟨U, V, u, v, hU, hV, rfl, rfl, h⟩
    exact (isNormalDecomposition_singularValueVector.hasSubgradientAt_comp_apply_iff hf.apply_eq
      ⟨U, V, hU, hV, rfl⟩).2 h

/-- **All proximal points of a function of the singular values**, also of a nonconvex one: for
proper `f`, `P` is a proximal point of `f ∘ σ` at `X` iff `X = U diag(v) Vᵀ` and `P = U diag(p) Vᵀ`
for some `U`, `V` with orthonormal columns and a proximal point `p` of `f` at `v`. If `X` has
repeated or zero singular values, `U` and `V` depend on `P`. -/
theorem IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff_exists
    (hf : IsAbsPermSymmetric f) (hp : IsProper f) {P : Matrix m n ℝ} :
    IsProxAt (fun Z : Matrix m n ℝ ↦ f (singularValueVector Z)) P X ↔
      ∃ (U : Matrix m (Fin (min (Fintype.card m) (Fintype.card n))) ℝ)
        (V : Matrix n (Fin (min (Fintype.card m) (Fintype.card n))) ℝ)
        (p v : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))),
          Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ X = U * diagonal v * Vᵀ ∧ P = U * diagonal p * Vᵀ ∧
            IsProxAt f p v := by
  rw [isNormalDecomposition_singularValueVector.isProxAt_comp_iff_exists hf.apply_eq hp]
  constructor
  · rintro ⟨_, ⟨U, V, hU, hV, rfl⟩, p, v, hX, hP, h⟩
    exact ⟨U, V, p, v, hU, hV, hX, hP, h⟩
  · rintro ⟨U, V, p, v, hU, hV, hX, hP, h⟩
    exact ⟨_, ⟨U, V, hU, hV, rfl⟩, p, v, hX, hP, h⟩

/-- **Proximal points of a function of the singular values for a given factorization**
`X = U diag(v) Vᵀ` with orthonormal columns, also of a nonconvex one: `U diag(p) Vᵀ` is a proximal
point of `f ∘ σ` at `X` iff `p` is one of `f` at `v`. For all proximal points see
`ConvexAnalysis.IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff_exists`. -/
theorem IsAbsPermSymmetric.isProxAt_comp_singularValueVector_iff (hf : IsAbsPermSymmetric f)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hX : X = U * diagonal v * Vᵀ) {P : Matrix m n ℝ}
    {p : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ} (hP : P = U * diagonal p * Vᵀ) :
    IsProxAt (fun Z : Matrix m n ℝ ↦ f (singularValueVector Z)) P X ↔
      IsProxAt f (toLp 2 p) (toLp 2 v) := by
  rw [hX, hP]
  exact isNormalDecomposition_singularValueVector.isProxAt_comp_apply_iff hf.apply_eq
    ⟨U, V, hU, hV, rfl⟩ (x := toLp 2 v) (p := toLp 2 p)

/-- **The proximal operator of a function of the singular values** [Beck, Theorem 7.29][Beck]:
`prox_{f ∘ σ} X = U diag(prox_f v) Vᵀ` for a proper convex absolutely permutation symmetric `f` and
every factorization `X = U diag(v) Vᵀ` with orthonormal columns; the entries of `v` may be in any
order and have any sign. In [Beck] they are the singular values and `f` is closed. For factors that
are not indexed by `Fin (min |m| |n|)` see
`ConvexAnalysis.IsAbsPermSymmetric.prox_comp_singularValueVector_of_equiv`. -/
theorem IsAbsPermSymmetric.prox_comp_singularValueVector (hf : IsAbsPermSymmetric f)
    (hc : ConvexFun f) (hp : IsProper f) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (hX : X = U * diagonal v * Vᵀ) :
    prox (fun Z : Matrix m n ℝ ↦ f (singularValueVector Z)) X =
      U * diagonal (ofLp (prox f (toLp 2 v))) * Vᵀ := by
  rw [hX]
  exact isNormalDecomposition_singularValueVector.prox_comp_apply hf.apply_eq hc hp
    ⟨U, V, hU, hV, rfl⟩ (toLp 2 v)

/-- `IsAbsPermSymmetric.prox_comp_singularValueVector` for columns indexed by any type `κ` with
`min |m| |n|` elements; the choice of `e` does not matter. -/
theorem IsAbsPermSymmetric.prox_comp_singularValueVector_of_equiv [DecidableEq κ]
    (hf : IsAbsPermSymmetric f) (hc : ConvexFun f) (hp : IsProper f)
    (e : Fin (min (Fintype.card m) (Fintype.card n)) ≃ κ) {U : Matrix m κ ℝ} {V : Matrix n κ ℝ}
    {v : κ → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hX : X = U * diagonal v * Vᵀ) :
    prox (fun Z : Matrix m n ℝ ↦ f (singularValueVector Z)) X =
      U * diagonal (fun j ↦ prox f (toLp 2 fun i ↦ v (e i)) (e.symm j)) * Vᵀ := by
  rw [hf.prox_comp_singularValueVector hc hp (transpose_mul_self_submatrix hU e.injective)
    (transpose_mul_self_submatrix hV e.injective)
    (hX.trans (submatrix_mul_diagonal_mul_transpose U V v e).symm),
    ← submatrix_mul_diagonal_mul_transpose U V _ e]
  simp only [Equiv.symm_apply_apply]

/-- **Projections onto sets of matrices described by their singular values**: for a nonempty convex
`C` that is invariant under permutations and that contains `x` iff it contains `|x|`, the projection
of `X = U diag(v) Vᵀ` onto `{Z | σ Z ∈ C}` is `U diag(P_C v) Vᵀ`. -/
theorem prox_convexIndicator_setOf_singularValueVector_mem
    {C : Set (EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))))}
    (hC : ∀ (σ : Equiv.Perm (Fin (min (Fintype.card m) (Fintype.card n)))), ∀ x ∈ C,
      toLp 2 (fun i ↦ x (σ i)) ∈ C)
    (habs : ∀ x : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))),
      toLp 2 (fun i ↦ |x i|) ∈ C ↔ x ∈ C)
    (hconv : Convex ℝ C) (hne : C.Nonempty) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal v * Vᵀ) :
    prox (convexIndicator {Z : Matrix m n ℝ | singularValueVector Z ∈ C}) X =
      U * diagonal (ofLp (prox (convexIndicator C) (toLp 2 v))) * Vᵀ :=
  (isAbsPermSymmetric_convexIndicator hC habs).prox_comp_singularValueVector
    (convexFun_convexIndicator_iff.2 hconv) (isProper_convexIndicator_iff.2 hne) hU hV hX

/-- **Unitarily invariant norms** (von Neumann; see [Mirsky1960]): if a seminorm `Φ` on vectors is
invariant under permutations and absolute values, then `X ↦ Φ (σ X)` is a seminorm on the
matrices. -/
theorem exists_seminorm_singularValueVector
    (Φ : Seminorm ℝ (EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))))
    (hΦ : IsAbsPermSymmetric fun x ↦ ((Φ x : ℝ) : EReal)) :
    ∃ Ψ : Seminorm ℝ (Matrix m n ℝ), ∀ X, Ψ X = Φ (singularValueVector X) :=
  isNormalDecomposition_singularValueVector.exists_seminorm (finite_range _) Φ fun g hg x ↦
    EReal.coe_injective (hΦ.apply_eq g hg x)

end Factorization

end ConvexAnalysis
