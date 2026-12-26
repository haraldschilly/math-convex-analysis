/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.NormalDecomposition
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Spectral functions of symmetric matrices

A spectral function of a real symmetric matrix depends on its eigenvalues only: `F X = f (λ X)`,
with the vector `λ X` of the eigenvalues and a function `f` on `EuclideanSpace ℝ n` that does not
change when the coordinates are permuted. This file proves the results of [Beck, Section 7.2][Beck]:
Fan's inequality, the conjugate `F* = f* ∘ λ`, convexity and closedness, the subgradients, and the
formula `prox_F X = U diag(prox_f v) Uᵀ` for every diagonalization `X = U diag(v) Uᵀ`.

## Main definitions

* `ConvexAnalysis.frobeniusInnerProductSpace`: the inner product `⟪X, Y⟫ = tr (Xᵀ Y)` on
  `Matrix m n ℝ`, an instance after `open scoped Matrix.Norms.Frobenius`.
* `ConvexAnalysis.symmetricMatrices n`: the symmetric matrices as a subspace of `Matrix n n ℝ`.
* `ConvexAnalysis.eigenvalueVector X`: Mathlib's eigenvalues of `X` as a vector of
  `EuclideanSpace ℝ n`.
* `ConvexAnalysis.IsPermSymmetric f`: `f` is invariant under permutations of the coordinates.

## Main statements

Here `U` is an orthogonal matrix, `f : EuclideanSpace ℝ n → EReal` is permutation symmetric, and
`X = U diag(v) Uᵀ` may be any diagonalization, with the eigenvalues `v` in any order.

* `ConvexAnalysis.trace_mul_le_sum_eigenvalues`: **Fan's inequality**
  `tr (X Y) ≤ ∑ i, λ i (X) λ i (Y)`; `ConvexAnalysis.trace_mul_eq_sum_eigenvalues_iff`: equality
  holds iff one orthogonal matrix diagonalizes both with their eigenvalues in the same order.
* `ConvexAnalysis.norm_eigenvalueVector_sub_le`: `‖λ X - λ Y‖ ≤ ‖X - Y‖`.
* `ConvexAnalysis.diag_mem_convexHull_eigenvalueVector`: **Schur's theorem**, the diagonal of `X` is
  a convex combination of the permutations of `λ X`.
* `ConvexAnalysis.IsPermSymmetric.fenchelConjugate_comp_eigenvalueVector`: **the conjugate**.
* `ConvexAnalysis.IsPermSymmetric.convexFun_comp_eigenvalueVector_iff`,
  `ConvexAnalysis.IsPermSymmetric.lowerSemicontinuous_comp_eigenvalueVector_iff`: **convexity** and
  lower semicontinuity.
* `ConvexAnalysis.IsPermSymmetric.hasSubgradientAt_comp_eigenvalueVector_iff`: **the subgradients**.
* `ConvexAnalysis.IsPermSymmetric.prox_comp_eigenvalueVector`: **the proximal operator**;
  `ConvexAnalysis.IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff_exists`,
  `ConvexAnalysis.IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff`: all proximal points and those
  for a given diagonalization, also for nonconvex `f`.
* `ConvexAnalysis.prox_convexIndicator_setOf_eigenvalueVector_mem`: the projection onto a set of
  matrices described by their eigenvalues.

Examples are in `SpectralFunctionExamples.lean`.

## Implementation notes

**The space.** Users have a `Matrix`, so the ambient space is `Matrix m n ℝ` itself, with Mathlib's
Frobenius norm. Mathlib offers several norms on matrices and makes none of them a global instance;
the Frobenius norm is active in the scope `Matrix.Norms.Frobenius`, and this file adds the inner
product to that scope. The norm is Mathlib's by definition, so there is no second one.

**Topology.** With Mathlib's `Matrix.frobeniusNormedAddCommGroup` alone, `‖A‖` does not elaborate
for a continuous linear map `A` on matrices: `→L[ℝ]` finds the topology of matrices, which equals
the one of the Frobenius norm by unfolding definitions, but instance search does not unfold them.
Therefore the scope also gets `ConvexAnalysis.frobeniusNormedAddCommGroupReal`, the same norm on top
of Mathlib's uniform structure of matrices, with high priority. So operator norms, adjoints and
Mathlib's continuity lemmas for matrices work together. This holds for real matrices only.

**Other norms.** In the scope `Matrix.Norms.Frobenius` the norm of a real matrix is always the
Frobenius norm, also if another scope `Matrix.Norms.*` is open. Do not open a second one: its
lemmas do not apply to `‖X‖`.

**Symmetric matrices.** They are Mathlib's `selfAdjoint.submodule`; an element is a pair `⟨X, hX⟩`
with `hX : X.IsHermitian`, and formulas are stated for the underlying matrix. Fan's inequality is
stated for plain matrices.

**Eigenvalues.** Mathlib sorts the eigenvalues as `eigenvalues₀ : Fin (card n) → ℝ`, decreasing, and
reindexes them to `n` by one fixed bijection, the same for all matrices. So `λ X` and `λ Y` are
ordered in the same way, which is all that Fan's inequality needs. No statement about a
diagonalization depends on this order or on Mathlib's choice of eigenvectors.

**Proofs.** Fan's inequality is proved with Birkhoff's theorem and the rearrangement inequality from
Mathlib; the rest is an application of `NormalDecomposition.lean`. [Beck, Theorem 7.18][Beck] is
stated for the ordered eigenvalues and closed convex `f`; for nonconvex `f` see
[DrusvyatskiyPaquette2018, Theorem 4.1][DrusvyatskiyPaquette2018].

**Hypotheses.** Beck's functions are proper. The conjugate formula, convexity and lower
semicontinuity do not need it; convexity does not need lower semicontinuity [Davis1957].

**Relation to other libraries.** Mathlib has no trace inequality of this kind, and no open pull
request has one (searched on 2026-12-26); #33406 proposes basics of majorization. ReasBook (branch
`v4.30.0`) proves the results of Beck's Chapter 7 for `Fin n` and `Fin m`, `Fin n`. Nothing adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Section 7.2.
* [C. Davis, *All convex invariant functions of hermitian matrices*][Davis1957], Arch. Math. 8
  (1957).
* [D. Drusvyatskiy, C. Paquette, *Variational analysis of spectral functions
  simplified*][DrusvyatskiyPaquette2018], J. Convex Anal. 25 (2018), arXiv:1506.05170.
* [K. Fan, *On a theorem of Weyl concerning eigenvalues of linear transformations I*][Fan1949],
  Proc. Natl. Acad. Sci. USA 35 (1949).
* [A. J. Hoffman, H. W. Wielandt, *The variation of the spectrum of a normal
  matrix*][HoffmanWielandt1953], Duke Math. J. 20 (1953).
* [A. S. Lewis, *Convex analysis on the Hermitian matrices*][Lewis1996a], SIAM J. Optim. 6 (1996).
* [C. M. Theobald, *An inequality for the trace of the product of two symmetric
  matrices*][Theobald1975], Math. Proc. Cambridge Philos. Soc. 77 (1975).

## Tags

spectral function, eigenvalue, symmetric matrix, Fan's inequality, Schur's theorem, convex
conjugate, proximal operator, Frobenius inner product
-/

@[expose] public section

open Set Matrix WithLp
open scoped InnerProductSpace InnerProduct Matrix.Norms.Frobenius

namespace ConvexAnalysis

variable {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]

/-! ### The Frobenius inner product -/

/-- **The normed group of real matrices** with Mathlib's Frobenius norm and, by construction,
Mathlib's uniform structure and topology of matrices. Instance search does not see that the topology
of Mathlib's `Matrix.frobeniusNormedAddCommGroup` is the one of matrices, so that `‖A‖` would not
elaborate for a continuous linear map `A` on matrices.
An instance with high priority in the scope `Matrix.Norms.Frobenius`. -/
@[instance_reducible]
noncomputable def frobeniusNormedAddCommGroupReal : NormedAddCommGroup (Matrix m n ℝ) :=
  let N : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  { N with
    toMetricSpace :=
      { N.toMetricSpace with
        toPseudoMetricSpace := N.toMetricSpace.toPseudoMetricSpace.replaceUniformity
          (U := Matrix.instUniformSpace m n ℝ) rfl } }

/-- The seminormed group of `ConvexAnalysis.frobeniusNormedAddCommGroupReal`, an instance of its own
since Mathlib has one for the Frobenius norm. -/
@[instance_reducible]
noncomputable def frobeniusSeminormedAddCommGroupReal : SeminormedAddCommGroup (Matrix m n ℝ) :=
  frobeniusNormedAddCommGroupReal.toSeminormedAddCommGroup

/-- The norm of `ConvexAnalysis.frobeniusNormedAddCommGroupReal`. As an instance of its own it is
also found for square matrices, where Mathlib has normed rings. -/
@[instance_reducible]
noncomputable def frobeniusNormReal : Norm (Matrix m n ℝ) :=
  frobeniusNormedAddCommGroupReal.toNorm

scoped[Matrix.Norms.Frobenius]
  attribute [instance high] ConvexAnalysis.frobeniusNormedAddCommGroupReal
    ConvexAnalysis.frobeniusSeminormedAddCommGroupReal ConvexAnalysis.frobeniusNormReal

/-- The real matrices as a normed space, for `ConvexAnalysis.frobeniusNormedAddCommGroupReal`. An
instance in the scope `Matrix.Norms.Frobenius`. -/
@[instance_reducible]
noncomputable def frobeniusNormedSpaceReal : NormedSpace ℝ (Matrix m n ℝ) :=
  { norm_smul_le := (Matrix.frobeniusNormedSpace : NormedSpace ℝ (Matrix m n ℝ)).norm_smul_le }

scoped[Matrix.Norms.Frobenius] attribute [instance high] ConvexAnalysis.frobeniusNormedSpaceReal

/-- The **Frobenius inner product** `⟪X, Y⟫ = tr (Xᵀ Y)` on real matrices. Its norm is Mathlib's
Frobenius norm. It is an instance in the scope `Matrix.Norms.Frobenius` only, since there are
several natural norms on matrices. -/
@[instance_reducible]
noncomputable def frobeniusInnerProductSpace : InnerProductSpace ℝ (Matrix m n ℝ) :=
  { (frobeniusNormedSpaceReal : NormedSpace ℝ (Matrix m n ℝ)) with
    inner X Y := trace (Xᵀ * Y)
    norm_sq_eq_re_inner X := by
      have h : (0 : ℝ) ≤ ∑ i, ∑ j, ‖X i j‖ ^ (2 : ℝ) := by positivity
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt h, Finset.sum_comm]
      simp [Matrix.trace, Matrix.mul_apply, pow_two]
    conj_inner_symm X Y := by
      rw [← trace_transpose, transpose_mul, transpose_transpose]
      rfl
    add_left X Y Z := by rw [transpose_add, Matrix.add_mul, trace_add]
    smul_left X Y r := by simp }

scoped[Matrix.Norms.Frobenius] attribute [instance] ConvexAnalysis.frobeniusInnerProductSpace

/-- The Frobenius inner product is `tr (Xᵀ Y)`. -/
theorem inner_eq_trace (X Y : Matrix m n ℝ) : ⟪X, Y⟫_ℝ = trace (Xᵀ * Y) := rfl

/-- The symmetric matrices, as a subspace of `Matrix n n ℝ`: Mathlib's `selfAdjoint.submodule`. An
element is a pair `⟨X, hX⟩` with `hX : X.IsHermitian`. -/
abbrev symmetricMatrices (n : Type*) : Submodule ℝ (Matrix n n ℝ) :=
  selfAdjoint.submodule ℝ (Matrix n n ℝ)

/-- With the Frobenius norm the space of real matrices is proper. An instance in the scope
`Matrix.Norms.Frobenius`. -/
theorem properSpace_matrix : ProperSpace (Matrix m n ℝ) :=
  FiniteDimensional.proper_real _

scoped[Matrix.Norms.Frobenius] attribute [instance] ConvexAnalysis.properSpace_matrix

/-- With the Frobenius norm the space of symmetric matrices is proper. An instance in the scope
`Matrix.Norms.Frobenius`. -/
theorem properSpace_symmetricMatrices : ProperSpace (symmetricMatrices n) :=
  FiniteDimensional.proper_real _

scoped[Matrix.Norms.Frobenius] attribute [instance] ConvexAnalysis.properSpace_symmetricMatrices

/-- The space of symmetric matrices is complete. An instance in the scope `Matrix.Norms.Frobenius`,
since instance search does not always find it from the proper space. -/
theorem completeSpace_symmetricMatrices : CompleteSpace (symmetricMatrices n) :=
  @complete_of_proper (symmetricMatrices n) _ properSpace_symmetricMatrices

scoped[Matrix.Norms.Frobenius] attribute [instance] ConvexAnalysis.completeSpace_symmetricMatrices

/-- The inner product of two symmetric matrices is `tr (X Y)`. -/
theorem inner_symmetricMatrices (X Y : symmetricMatrices n) :
    ⟪X, Y⟫_ℝ = trace ((X : Matrix n n ℝ) * (Y : Matrix n n ℝ)) := by
  have h : (X : Matrix n n ℝ)ᵀ = X := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact X.2
  rw [Submodule.coe_inner, inner_eq_trace, h]

/-! ### Factorizations with a diagonal matrix -/

/-- A doubly stochastic matrix does not increase `∑ i, a i b i` for two vectors in the same order:
by Birkhoff's theorem it is a convex combination of permutations, for which this is the
rearrangement inequality. -/
theorem sum_mul_le_sum_mul_of_mem_doublyStochastic [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) {a b : ι → ℝ} (hab : Monovary a b) :
    ∑ i, ∑ j, a i * b j * W i j ≤ ∑ i, a i * b i := by
  obtain ⟨w, hw, hw1, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hW
  have e : ∑ i, ∑ j, a i * b j * (∑ σ, w σ • σ.permMatrix ℝ) i j =
      ∑ σ : Equiv.Perm ι, w σ * ∑ i, a i * b (σ i) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum, smul_eq_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := Equiv.Perm ι))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, mul_comm]
  rw [e]
  calc ∑ σ, w σ * ∑ i, a i * b (σ i) ≤ ∑ σ, w σ * ∑ i, a i * b i :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left hab.sum_mul_comp_perm_le_sum_mul (hw σ)
    _ = ∑ i, a i * b i := by rw [← Finset.sum_mul, hw1, one_mul]

section Diagonal

variable [DecidableEq ι]

/-- The inner product of `U diag(a) Vᵀ` and `U' diag(b) V'ᵀ` is
`∑ i, ∑ j, a i b j (Uᵀ U') i j (Vᵀ V') i j`. -/
theorem inner_mul_diagonal_mul_transpose (U U' : Matrix m ι ℝ) (V V' : Matrix n ι ℝ)
    (a b : ι → ℝ) : ⟪U * diagonal a * Vᵀ, U' * diagonal b * V'ᵀ⟫_ℝ =
      ∑ i, ∑ j, a i * b j * ((Uᵀ * U') i j * (Vᵀ * V') i j) := by
  have e : (U * diagonal a * Vᵀ)ᵀ * (U' * diagonal b * V'ᵀ) =
      V * (diagonal a * (Uᵀ * U') * diagonal b * V'ᵀ) := by
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [inner_eq_trace, e, trace_mul_comm, Matrix.mul_assoc]
  have e2 : V'ᵀ * V = (Vᵀ * V')ᵀ := by rw [transpose_mul, transpose_transpose]
  rw [e2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := diagonal a * _ * _),
    mul_diagonal, diagonal_mul, transpose_apply (Vᵀ * V')]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For matrices `U`, `V` with orthonormal columns, `x ↦ U diag(x) Vᵀ` is a linear isometry from
`EuclideanSpace ℝ ι` into the matrices. -/
noncomputable def diagonalIsometry (U : Matrix m ι ℝ) (V : Matrix n ι ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) : EuclideanSpace ℝ ι →ₗᵢ[ℝ] Matrix m n ℝ where
  toFun x := U * diagonal x * Vᵀ
  map_add' x y := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    rfl
  map_smul' c x := by
    rw [RingHom.id_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  norm_map' x := by
    change ‖U * diagonal x * Vᵀ‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      inner_mul_diagonal_mul_transpose, hU, hV, EuclideanSpace.real_norm_sq_eq]
    simp [Matrix.one_apply, pow_two]

/-- The value of `diagonalIsometry`. -/
@[simp]
theorem diagonalIsometry_apply (U : Matrix m ι ℝ) (V : Matrix n ι ℝ) (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (x : EuclideanSpace ℝ ι) :
    diagonalIsometry U V hU hV x = U * diagonal x * Vᵀ := rfl

omit [Fintype m] [Fintype n] in
/-- A permutation of the columns of `U`, `V` and of the entries of `x`, or another index type for
them, does not change `U diag(x) Vᵀ`. -/
theorem submatrix_mul_diagonal_mul_transpose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix m ι ℝ) (V : Matrix n ι ℝ) (x : ι → ℝ) (σ : κ ≃ ι) :
    U.submatrix id σ * diagonal (fun i ↦ x (σ i)) * (V.submatrix id σ)ᵀ = U * diagonal x * Vᵀ := by
  ext i j
  simp only [Matrix.mul_apply (N := transpose _), mul_diagonal, submatrix_apply, id,
    transpose_apply]
  exact Equiv.sum_comp σ fun k ↦ U i k * x k * V j k

omit [Fintype ι] in
/-- Orthonormal columns stay orthonormal when columns are selected without repetition, for example
permuted. -/
theorem transpose_mul_self_submatrix {κ : Type*} [DecidableEq κ] {U : Matrix m ι ℝ}
    (hU : Uᵀ * U = 1) {e : κ → ι} (he : Function.Injective e) :
    (U.submatrix id e)ᵀ * U.submatrix id e = 1 := by
  rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hU,
    submatrix_one _ he]

end Diagonal

/-! ### Permutation symmetric functions -/

/-- `f` is **permutation symmetric** if it does not change when the coordinates are permuted
[Beck, Example 7.7][Beck]; `f` need not be proper. -/
def IsPermSymmetric (f : EuclideanSpace ℝ ι → EReal) : Prop :=
  ∀ (σ : Equiv.Perm ι) (x : EuclideanSpace ℝ ι), f (toLp 2 fun i ↦ x (σ i)) = f x

/-- The permutation of the coordinates `x ↦ (x (σ i))_i` as a linear isometry. -/
noncomputable def permIsometry (σ : Equiv.Perm ι) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm

/-- The value of `permIsometry`. -/
@[simp]
theorem permIsometry_apply (σ : Equiv.Perm ι) (x : EuclideanSpace ℝ ι) :
    permIsometry σ x = toLp 2 fun i ↦ x (σ i) := by
  ext i
  simp [permIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- A permutation symmetric function is invariant under the isometries `permIsometry σ`. -/
theorem IsPermSymmetric.apply_eq {f : EuclideanSpace ℝ ι → EReal} (hf : IsPermSymmetric f) :
    ∀ g ∈ range (permIsometry (ι := ι)), ∀ x, f (g x) = f x := by
  rintro _ ⟨σ, rfl⟩ x
  rw [permIsometry_apply, hf]

/-- `x ↦ ∑ i, φ (x i)` is permutation symmetric. -/
theorem isPermSymmetric_sum (φ : ℝ → EReal) :
    IsPermSymmetric fun x : EuclideanSpace ℝ ι ↦ ∑ i, φ (x i) := fun σ x ↦
  Equiv.sum_comp σ fun i ↦ φ (x i)

omit [Fintype ι] in
/-- A function of a permutation symmetric function is permutation symmetric; for example a
multiple. -/
theorem IsPermSymmetric.comp_left {f : EuclideanSpace ℝ ι → EReal} (hf : IsPermSymmetric f)
    (φ : EReal → EReal) : IsPermSymmetric fun x ↦ φ (f x) := fun σ x ↦
  congrArg φ (hf σ x)

omit [Fintype ι] in
/-- The indicator function of a permutation invariant set is permutation symmetric. -/
theorem isPermSymmetric_convexIndicator {C : Set (EuclideanSpace ℝ ι)}
    (hC : ∀ (σ : Equiv.Perm ι), ∀ x ∈ C, toLp 2 (fun i ↦ x (σ i)) ∈ C) :
    IsPermSymmetric (convexIndicator C) := fun σ x ↦ by
  have h : toLp 2 (fun i ↦ x (σ i)) ∈ C ↔ x ∈ C := by
    refine ⟨fun h ↦ ?_, hC σ x⟩
    simpa using hC σ⁻¹ _ h
  by_cases hx : x ∈ C
  · rw [convexIndicator_of_mem hx, convexIndicator_of_mem (h.2 hx)]
  · rw [convexIndicator_of_notMem hx, convexIndicator_of_notMem (mt h.1 hx)]

/-- The conjugate of a permutation symmetric function is permutation symmetric, a case of
[Beck, Theorem 7.9][Beck]. -/
theorem IsPermSymmetric.fenchelConjugate {f : EuclideanSpace ℝ ι → EReal}
    (hf : IsPermSymmetric f) : IsPermSymmetric (fenchelConjugate f) := fun σ x ↦ by
  rw [← permIsometry_apply]
  exact fenchelConjugate_apply_linearIsometryEquiv (hf.apply_eq _ ⟨σ, rfl⟩) x

/-! ### Eigenvalues -/

variable [DecidableEq n]

/-- The **vector of the eigenvalues** `λ X` of a symmetric matrix, in `EuclideanSpace ℝ n`:
Mathlib's `Matrix.IsHermitian.eigenvalues`, decreasing along a fixed enumeration of `n`. -/
noncomputable def eigenvalueVector (X : symmetricMatrices n) : EuclideanSpace ℝ n :=
  toLp 2 (Matrix.IsHermitian.eigenvalues (A := (X : Matrix n n ℝ)) X.2)

/-- The coordinates of `eigenvalueVector` are Mathlib's eigenvalues. -/
@[simp]
theorem eigenvalueVector_apply {X : Matrix n n ℝ} (hX : X.IsHermitian) (i : n) :
    eigenvalueVector ⟨X, hX⟩ i = hX.eigenvalues i := rfl

/-- For an orthogonal matrix `U`, `x ↦ U diag(x) Uᵀ` is a linear isometry from `EuclideanSpace ℝ n`
into the symmetric matrices. -/
noncomputable def symmDiagonalIsometry (U : Matrix n n ℝ) (hU : U ∈ orthogonalGroup n ℝ) :
    EuclideanSpace ℝ n →ₗᵢ[ℝ] symmetricMatrices n where
  toLinearMap := (diagonalIsometry U U ((mem_orthogonalGroup_iff' _ _).1 hU)
    ((mem_orthogonalGroup_iff' _ _).1 hU)).toLinearMap.codRestrict _ fun x ↦ by
      change star (U * diagonal x * Uᵀ) = _
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.mul_assoc]
  norm_map' x := (diagonalIsometry U U ((mem_orthogonalGroup_iff' _ _).1 hU)
    ((mem_orthogonalGroup_iff' _ _).1 hU)).norm_map x

/-- The value of `symmDiagonalIsometry`. -/
@[simp]
theorem coe_symmDiagonalIsometry (U : Matrix n n ℝ) (hU : U ∈ orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n) :
    (symmDiagonalIsometry U hU x : Matrix n n ℝ) = U * diagonal x * Uᵀ := rfl

/-- **The eigenvalues are a normal decomposition** of the symmetric matrices, with the maps
`x ↦ U diag(x) Uᵀ` for orthogonal `U`, the permutations of the coordinates, and the vectors that
decrease along Mathlib's enumeration of `n`. -/
theorem isNormalDecomposition_eigenvalueVector :
    IsNormalDecomposition (eigenvalueVector (n := n))
      {D | ∃ U, ∃ hU : U ∈ orthogonalGroup n ℝ, D = symmDiagonalIsometry U hU} (range permIsometry)
      {x | Antitone fun i ↦ x (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i)} where
  mem X := by
    have := Matrix.IsHermitian.eigenvalues₀_antitone (A := (X : Matrix n n ℝ)) X.2
    simpa [eigenvalueVector, Matrix.IsHermitian.eigenvalues] using this
  exists_apply_eq X := by
    have hX : (X : Matrix n n ℝ).IsHermitian := X.2
    refine ⟨_, ⟨hX.eigenvectorUnitary, hX.eigenvectorUnitary.2, rfl⟩, Subtype.ext ?_⟩
    rw [coe_symmDiagonalIsometry]
    refine Eq.trans ?_ hX.spectral_theorem.symm
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  inner_le := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩ a ha b hb
    change ⟪U * diagonal a * Uᵀ, U' * diagonal b * U'ᵀ⟫_ℝ ≤ _
    rw [inner_mul_diagonal_mul_transpose]
    set Q := Uᵀ * U' with hQ
    have hQQ : Q * Qᵀ = 1 := by
      rw [hQ, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U',
        (mem_orthogonalGroup_iff _ _).1 hU', Matrix.one_mul, (mem_orthogonalGroup_iff' _ _).1 hU]
    have hQQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQQ
    -- the squared entries of an orthogonal matrix form a doubly stochastic matrix
    have hW : (of fun i j ↦ Q i j * Q i j) ∈ doublyStochastic ℝ n := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ mul_self_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
      · simpa [Matrix.mul_apply] using congr_fun₂ hQQ i i
      · simpa [Matrix.mul_apply] using congr_fun₂ hQQ' j j
    have hab : Monovary a b := by
      have := (Antitone.monovary ha hb).comp_right
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
      simpa [Function.comp_def] using this
    refine (sum_mul_le_sum_mul_of_mem_doublyStochastic hW hab).trans_eq ?_
    simp [PiLp.inner_apply, mul_comm]
  exists_symm := by
    rintro _ ⟨U, hU, rfl⟩ x
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    set τ := Tuple.sort fun i ↦ -x (e i)
    set σ : Equiv.Perm n := (e.symm.trans τ).trans e with hσ
    refine ⟨_, ⟨σ, rfl⟩, ?_, _, ⟨U.submatrix id σ, (mem_orthogonalGroup_iff' _ _).2
      (transpose_mul_self_submatrix ((mem_orthogonalGroup_iff' _ _).1 hU) σ.injective), rfl⟩,
      Subtype.ext ?_⟩
    · intro i j hij
      have := Tuple.monotone_sort (fun i ↦ -x (e i)) hij
      simpa [hσ] using this
    · rw [coe_symmDiagonalIsometry, coe_symmDiagonalIsometry, permIsometry_apply]
      exact (submatrix_mul_diagonal_mul_transpose U U x σ).symm

/-- **The spectral theorem** with the eigenvalue vector: `X = U diag(λ X) Uᵀ` for some orthogonal
`U`. -/
theorem exists_eq_mul_diagonal_eigenvalueVector (X : symmetricMatrices n) :
    ∃ U ∈ orthogonalGroup n ℝ, (X : Matrix n n ℝ) = U * diagonal (eigenvalueVector X) * Uᵀ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, h⟩ := isNormalDecomposition_eigenvalueVector.exists_apply_eq X
  exact ⟨U, hU, (congrArg Subtype.val h).symm⟩

/-! ### Fan's inequality -/

/-- **Fan's inequality**, part of [Beck, Theorem 7.14][Beck]: for symmetric matrices
`tr (X Y) ≤ ∑ i, λ i (X) λ i (Y)` with the eigenvalues of both in the same order [Fan1949],
[Theobald1975]. -/
theorem trace_mul_le_sum_eigenvalues {X Y : Matrix n n ℝ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) : trace (X * Y) ≤ ∑ i, hX.eigenvalues i * hY.eigenvalues i := by
  have h := isNormalDecomposition_eigenvalueVector.inner_le_inner ⟨X, hX⟩ ⟨Y, hY⟩
  rw [inner_symmetricMatrices] at h
  simpa [PiLp.inner_apply, mul_comm] using h

/-- **Equality in Fan's inequality**, part of [Beck, Theorem 7.14][Beck]: it holds iff one
orthogonal matrix diagonalizes both matrices with their eigenvalues in the same order
[Theobald1975]. That the matrices are diagonalized by one orthogonal matrix is not enough: see
`diag(1, 0)`, `diag(0, 1)` (`ConvexAnalysis.trace_mul_lt_sum_eigenvalues_diagonal`). -/
theorem trace_mul_eq_sum_eigenvalues_iff {X Y : Matrix n n ℝ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) : trace (X * Y) = ∑ i, hX.eigenvalues i * hY.eigenvalues i ↔
      ∃ U ∈ orthogonalGroup n ℝ, X = U * diagonal hX.eigenvalues * Uᵀ ∧
        Y = U * diagonal hY.eigenvalues * Uᵀ := by
  have h := (isNormalDecomposition_eigenvalueVector (n := n)).inner_eq_iff
    (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩)
  rw [inner_symmetricMatrices] at h
  have e : ⟪eigenvalueVector ⟨X, hX⟩, eigenvalueVector ⟨Y, hY⟩⟫_ℝ =
      ∑ i, hX.eigenvalues i * hY.eigenvalues i := by simp [PiLp.inner_apply, mul_comm]
  rw [e] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨_, ⟨U, hU, rfl⟩, h1, h2⟩
    exact ⟨U, hU, (congrArg Subtype.val h1).symm, (congrArg Subtype.val h2).symm⟩
  · rintro ⟨U, hU, h1, h2⟩
    exact ⟨_, ⟨U, hU, rfl⟩, Subtype.ext h1.symm, Subtype.ext h2.symm⟩

/-- The eigenvalue vector has the Frobenius norm of the matrix. -/
theorem norm_eigenvalueVector (X : symmetricMatrices n) : ‖eigenvalueVector X‖ = ‖X‖ :=
  isNormalDecomposition_eigenvalueVector.norm_apply X

/-- **The eigenvalues are a nonexpansive function of the matrix**: `‖λ X - λ Y‖ ≤ ‖X - Y‖` with the
Frobenius norm, for symmetric matrices the theorem of Hoffman and Wielandt
[HoffmanWielandt1953]. -/
theorem norm_eigenvalueVector_sub_le (X Y : symmetricMatrices n) :
    ‖eigenvalueVector X - eigenvalueVector Y‖ ≤ ‖X - Y‖ :=
  isNormalDecomposition_eigenvalueVector.norm_sub_le X Y

/-- The eigenvalue vector is a continuous function of the matrix. -/
@[fun_prop]
theorem continuous_eigenvalueVector : Continuous (eigenvalueVector (n := n)) :=
  (isNormalDecomposition_eigenvalueVector (n := n)).lipschitzWith.continuous

/-- If a seminorm on vectors is invariant under permutations, then its value at the eigenvalues is a
seminorm on the symmetric matrices. -/
theorem exists_seminorm_eigenvalueVector (Φ : Seminorm ℝ (EuclideanSpace ℝ n))
    (hΦ : IsPermSymmetric fun x ↦ ((Φ x : ℝ) : EReal)) :
    ∃ Ψ : Seminorm ℝ (symmetricMatrices n), ∀ X, Ψ X = Φ (eigenvalueVector X) :=
  isNormalDecomposition_eigenvalueVector.exists_seminorm (finite_range _) Φ fun g hg x ↦
    EReal.coe_injective (hΦ.apply_eq g hg x)

/-- **Schur's theorem**: the diagonal of a symmetric matrix is a convex combination of the
permutations of its eigenvalue vector. -/
theorem diag_mem_convexHull_eigenvalueVector (X : symmetricMatrices n) :
    toLp 2 (diag (X : Matrix n n ℝ)) ∈
      convexHull ℝ (range fun σ : Equiv.Perm n ↦ toLp 2 fun i ↦ eigenvalueVector X (σ i)) := by
  have h := isNormalDecomposition_eigenvalueVector.adjoint_apply_mem_convexHull (finite_range _)
    ⟨1, one_mem _, rfl⟩ X
  have e : ((symmDiagonalIsometry (1 : Matrix n n ℝ) (one_mem _)).toContinuousLinearMap†) X =
      toLp 2 (diag (X : Matrix n n ℝ)) := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪X, symmDiagonalIsometry 1 (one_mem _) z⟫_ℝ = _
    rw [inner_symmetricMatrices, coe_symmDiagonalIsometry]
    simp [Matrix.trace, PiLp.inner_apply, mul_comm]
  rw [e] at h
  refine convexHull_mono ?_ h
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  refine ⟨σ⁻¹, ?_⟩
  beta_reduce
  rw [← permIsometry_apply, LinearIsometryEquiv.eq_symm_apply]
  simp

/-! ### Diagonalizations -/

section Diagonalization

variable {X : symmetricMatrices n} {U : Matrix n n ℝ} {v : n → ℝ}
  {f : EuclideanSpace ℝ n → EReal}

private theorem eq_symmDiagonalIsometry (hU : U ∈ orthogonalGroup n ℝ)
    (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) :
    X = symmDiagonalIsometry U hU (toLp 2 v) := Subtype.ext hX

/-- **The eigenvalues do not depend on the diagonalization**: if `X = U diag(v) Uᵀ` with orthogonal
`U`, then `λ X` is a permutation of `v`. -/
theorem exists_perm_eigenvalueVector_eq (hU : U ∈ orthogonalGroup n ℝ)
    (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) :
    ∃ σ : Equiv.Perm n, ∀ i, eigenvalueVector X i = v (σ i) := by
  obtain ⟨_, ⟨σ, rfl⟩, h⟩ :=
    isNormalDecomposition_eigenvalueVector.exists_apply_eq_symm ⟨U, hU, rfl⟩ (toLp 2 v)
  exact ⟨σ, fun i ↦ by rw [eq_symmDiagonalIsometry hU hX, h]; simp⟩

/-- The eigenvalues of `-X` are the numbers `-λ i X`, in another order. -/
theorem exists_perm_eigenvalueVector_neg (X : symmetricMatrices n) :
    ∃ σ : Equiv.Perm n, ∀ i, eigenvalueVector (-X) i = -eigenvalueVector X (σ i) := by
  obtain ⟨U, hU, e⟩ := exists_eq_mul_diagonal_eigenvalueVector X
  exact exists_perm_eigenvalueVector_eq (v := fun i ↦ -eigenvalueVector X i) hU
    (by rw [Submodule.coe_neg, e]; simp [← diagonal_neg])

/-- **The value of a spectral function** from any diagonalization `X = U diag(v) Uᵀ`:
`f (λ X) = f v`. -/
theorem IsPermSymmetric.comp_eigenvalueVector_eq (hf : IsPermSymmetric f)
    (hU : U ∈ orthogonalGroup n ℝ) (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) :
    f (eigenvalueVector X) = f (toLp 2 v) := by
  rw [eq_symmDiagonalIsometry hU hX]
  exact isNormalDecomposition_eigenvalueVector.comp_apply hf.apply_eq ⟨U, hU, rfl⟩ _

/-- **The conjugate of a spectral function** [Beck, Theorem 7.15][Beck]: `(f ∘ λ)* = f* ∘ λ` for
every permutation symmetric `f` [Lewis1996a], where the conjugate on the left is taken in the space
of symmetric matrices. -/
theorem IsPermSymmetric.fenchelConjugate_comp_eigenvalueVector (hf : IsPermSymmetric f) :
    ConvexAnalysis.fenchelConjugate (fun X : symmetricMatrices n ↦ f (eigenvalueVector X)) =
      fun Y ↦ ConvexAnalysis.fenchelConjugate f (eigenvalueVector Y) :=
  isNormalDecomposition_eigenvalueVector.fenchelConjugate_comp hf.apply_eq

/-- **A spectral function `f ∘ λ` is convex iff `f` is**, for every permutation symmetric `f`: more
general than [Beck, Theorem 7.17][Beck], where `f` is proper and convexity is combined with
closedness. The result is due to [Davis][Davis1957]. -/
theorem IsPermSymmetric.convexFun_comp_eigenvalueVector_iff (hf : IsPermSymmetric f) :
    ConvexFun (fun X : symmetricMatrices n ↦ f (eigenvalueVector X)) ↔ ConvexFun f :=
  isNormalDecomposition_eigenvalueVector.convexFun_comp_iff (finite_range _) hf.apply_eq

/-- **A spectral function `f ∘ λ` is lower semicontinuous iff `f` is**, part of
[Beck, Theorem 7.17][Beck]; `f` need not be proper or convex. -/
theorem IsPermSymmetric.lowerSemicontinuous_comp_eigenvalueVector_iff (hf : IsPermSymmetric f) :
    LowerSemicontinuous (fun X : symmetricMatrices n ↦ f (eigenvalueVector X)) ↔
      LowerSemicontinuous f :=
  isNormalDecomposition_eigenvalueVector.lowerSemicontinuous_comp_iff hf.apply_eq

/-- A spectral function `f ∘ λ` is proper iff `f` is. -/
theorem IsPermSymmetric.isProper_comp_eigenvalueVector_iff (hf : IsPermSymmetric f) :
    IsProper (fun X : symmetricMatrices n ↦ f (eigenvalueVector X)) ↔ IsProper f :=
  isNormalDecomposition_eigenvalueVector.isProper_comp_iff hf.apply_eq

/-- **The subgradients of a spectral function** [Lewis1996a]: `Y ∈ ∂(f ∘ λ) X` iff one orthogonal
matrix `U` gives `X = U diag(v) Uᵀ` and `Y = U diag(u) Uᵀ` with `u ∈ ∂f v`. -/
theorem IsPermSymmetric.hasSubgradientAt_comp_eigenvalueVector_iff (hf : IsPermSymmetric f)
    {Y : symmetricMatrices n} :
    HasSubgradientAt (fun X : symmetricMatrices n ↦ f (eigenvalueVector X)) Y X ↔
      ∃ U ∈ orthogonalGroup n ℝ, ∃ u v : EuclideanSpace ℝ n,
        (X : Matrix n n ℝ) = U * diagonal v * Uᵀ ∧ (Y : Matrix n n ℝ) = U * diagonal u * Uᵀ ∧
          HasSubgradientAt f u v := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ :=
      (isNormalDecomposition_eigenvalueVector.hasSubgradientAt_comp_iff hf.apply_eq).1 h
    obtain ⟨_, ⟨U, hU, rfl⟩, hX, hY⟩ :=
      (isNormalDecomposition_eigenvalueVector (n := n)).inner_eq_iff.1 h2
    exact ⟨U, hU, _, _, (congrArg Subtype.val hX).symm, (congrArg Subtype.val hY).symm, h1⟩
  · rintro ⟨U, hU, u, v, hX, hY, h⟩
    rw [eq_symmDiagonalIsometry hU hX, eq_symmDiagonalIsometry hU hY]
    exact (isNormalDecomposition_eigenvalueVector.hasSubgradientAt_comp_apply_iff hf.apply_eq
      ⟨U, hU, rfl⟩).2 h

/-- **All proximal points of a spectral function**, also of a nonconvex one
[DrusvyatskiyPaquette2018, Theorem 4.1][DrusvyatskiyPaquette2018]: for proper `f`, `P` is a proximal
point of `f ∘ λ` at `X` iff some orthogonal matrix `U` gives `X = U diag(v) Uᵀ` and
`P = U diag(p) Uᵀ` with a proximal point `p` of `f` at `v`. If `X` has repeated eigenvalues,
`U` depends on `P`. -/
theorem IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff_exists (hf : IsPermSymmetric f)
    (hp : IsProper f) {P : symmetricMatrices n} :
    IsProxAt (fun Z : symmetricMatrices n ↦ f (eigenvalueVector Z)) P X ↔
      ∃ U ∈ orthogonalGroup n ℝ, ∃ p v : EuclideanSpace ℝ n,
        (X : Matrix n n ℝ) = U * diagonal v * Uᵀ ∧ (P : Matrix n n ℝ) = U * diagonal p * Uᵀ ∧
          IsProxAt f p v := by
  rw [isNormalDecomposition_eigenvalueVector.isProxAt_comp_iff_exists hf.apply_eq hp]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, p, v, hX, hP, h⟩
    exact ⟨U, hU, p, v, congrArg Subtype.val hX, congrArg Subtype.val hP, h⟩
  · rintro ⟨U, hU, p, v, hX, hP, h⟩
    exact ⟨_, ⟨U, hU, rfl⟩, p, v, Subtype.ext hX, Subtype.ext hP, h⟩

/-- **Proximal points of a spectral function for a given diagonalization** `X = U diag(v) Uᵀ`, also
of a nonconvex one: the matrix `U diag(p) Uᵀ` is a proximal point of `f ∘ λ` at `X` iff `p` is one
of `f` at `v`. For all proximal points see
`ConvexAnalysis.IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff_exists`. -/
theorem IsPermSymmetric.isProxAt_comp_eigenvalueVector_iff (hf : IsPermSymmetric f)
    (hU : U ∈ orthogonalGroup n ℝ) (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ)
    {P : symmetricMatrices n} {p : n → ℝ} (hP : (P : Matrix n n ℝ) = U * diagonal p * Uᵀ) :
    IsProxAt (fun Z : symmetricMatrices n ↦ f (eigenvalueVector Z)) P X ↔
      IsProxAt f (toLp 2 p) (toLp 2 v) := by
  rw [eq_symmDiagonalIsometry hU hX, eq_symmDiagonalIsometry hU hP]
  exact isNormalDecomposition_eigenvalueVector.isProxAt_comp_apply_iff hf.apply_eq ⟨U, hU, rfl⟩

/-- **The proximal operator of a spectral function** [Beck, Theorem 7.18][Beck]:
`prox_{f ∘ λ} X = U diag(prox_f v) Uᵀ` for a proper convex permutation symmetric `f` and every
diagonalization `X = U diag(v) Uᵀ` with orthogonal `U`; the eigenvalues `v` may be in any order. In
[Beck] they are decreasing and `f` is closed. -/
theorem IsPermSymmetric.prox_comp_eigenvalueVector (hf : IsPermSymmetric f) (hc : ConvexFun f)
    (hp : IsProper f) (hU : U ∈ orthogonalGroup n ℝ)
    (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) :
    ((prox (fun Z : symmetricMatrices n ↦ f (eigenvalueVector Z)) X : symmetricMatrices n) :
      Matrix n n ℝ) = U * diagonal (ofLp (prox f (toLp 2 v))) * Uᵀ := by
  rw [eq_symmDiagonalIsometry hU hX, isNormalDecomposition_eigenvalueVector.prox_comp_apply
    hf.apply_eq hc hp ⟨U, hU, rfl⟩, coe_symmDiagonalIsometry]

/-- **The projection onto a set of matrices described by their eigenvalues**: for a nonempty
convex permutation invariant `C`, the projection of `X = U diag(v) Uᵀ` onto `{Z | λ Z ∈ C}` is
`U diag(P_C v) Uᵀ` ([Beck, Section 7.2.2][Beck], formula (7.6)). -/
theorem prox_convexIndicator_setOf_eigenvalueVector_mem {C : Set (EuclideanSpace ℝ n)}
    (hC : ∀ (σ : Equiv.Perm n), ∀ x ∈ C, toLp 2 (fun i ↦ x (σ i)) ∈ C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) (hU : U ∈ orthogonalGroup n ℝ)
    (hX : (X : Matrix n n ℝ) = U * diagonal v * Uᵀ) :
    ((prox (convexIndicator {Z : symmetricMatrices n | eigenvalueVector Z ∈ C}) X :
      symmetricMatrices n) : Matrix n n ℝ) =
        U * diagonal (ofLp (prox (convexIndicator C) (toLp 2 v))) * Uᵀ :=
  (isPermSymmetric_convexIndicator hC).prox_comp_eigenvalueVector
    (convexFun_convexIndicator_iff.2 hconv)
    (isProper_convexIndicator_iff.2 hne) hU hX

end Diagonalization

end ConvexAnalysis
