/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalPreconditioning

/-!
# Interval Gauss elimination

This file formalizes interval Gauss elimination without pivoting
([Neumaier, Section 4.5][Neumaier1990]) on top of `ConvexAnalysis.IntervalLinearSystems`,
`ConvexAnalysis.MMatrices` and `ConvexAnalysis.IntervalPreconditioning`. Elimination of the first
variable replaces `A = (α, aᵀ; a', A')` by its Schur complement `Σ(A) = A' - a' α⁻¹ aᵀ`, computed
in interval arithmetic; the **Gauss inverse** `Aᴳ b` is the result of elimination and back
substitution. It encloses the solution set `Σ(A, b)` whenever no pivot contains `0`. Every
H-matrix has such a triangular decomposition, with `|Aᴳ b| ≤ ⟨A⟩⁻¹ |b|` (Alefeld), and for an
M-matrix `Aᴴ b ⊆ Aᴳ b ⊆ A⁻¹ b`, with equality in the sign cases `b ≥ 0`, `0 ∈ b`, `b ≤ 0`
(Barth–Nuding, Beeck).

## Main definitions

* `ConvexAnalysis.schur`, `ConvexAnalysis.IntervalArith.schur`: the **Schur complement** of the
  `(0, 0)` entry of a real and of an interval matrix on `Fin (n + 1)`
  ([Neumaier, Section 4.5][Neumaier1990], (11) there).
* `ConvexAnalysis.IntervalArith.HasTriangularDecomp A`: interval Gauss elimination without
  pivoting runs through (no pivot contains `0`).
* `ConvexAnalysis.IntervalArith.gaussInv A b`: the **Gauss inverse** `Aᴳ b`, defined recursively
  by [Neumaier, Proposition 4.5.2][Neumaier1990], (13) and (14) there, with the reduced
  right-hand side `ConvexAnalysis.IntervalArith.schurRhs`.
* `ConvexAnalysis.IntervalArith.IsInversePositive.invMatrix`: the interval inverse
  `[(sup A)⁻¹, (inf A)⁻¹]` of an inverse positive interval matrix.

## Main statements

* `ConvexAnalysis.IntervalArith.HasTriangularDecomp.mono`: **inclusion isotonicity**
  ([Neumaier, Theorem 4.5.1 (i)][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.HasTriangularDecomp.solutionSet_subset`,
  `ConvexAnalysis.IntervalArith.HasTriangularDecomp.isRegular`,
  `ConvexAnalysis.IntervalArith.HasTriangularDecomp.hull_le`: `Σ(A, b) ⊆ Aᴳ b`, `A` is regular
  and `Aᴴ b ⊆ Aᴳ b` ([Neumaier, Theorem 4.5.1 (ii)][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.HasTriangularDecomp.gaussInv_map_pure`: for thin `A` and `b`,
  `Aᴳ b = A⁻¹ b` ([Neumaier, Theorem 4.5.1 (iv)][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.hasTriangularDecomp_fin_two_iff`: a `2 × 2` interval matrix has a
  triangular decomposition iff it is regular and `0 ∉ A₀₀`
  ([Neumaier, Proposition 4.5.4][Neumaier1990], Alefeld and Reichmann).
* `ConvexAnalysis.IntervalArith.schur_comparison_le`, `ConvexAnalysis.IsMMatrix.schur`,
  `ConvexAnalysis.IntervalArith.IsMMatrix.schur_map_fst`,
  `ConvexAnalysis.IntervalArith.IsMMatrix.schur_map_snd`,
  `ConvexAnalysis.IntervalArith.IsMMatrix.schur`, `ConvexAnalysis.IntervalArith.IsHMatrix.schur`:
  `⟨Σ(A)⟩ ≥ Σ(⟨A⟩)`; Schur complements of M-matrices are M-matrices, with
  `Σ(A) = [Σ(inf A), Σ(sup A)]`; Schur complements of H-matrices are H-matrices
  ([Neumaier, Lemma 4.5.6 (i), (iii), (iv)][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.comparison_schur_eq_iff`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.comparison_schur_eq`,
  `ConvexAnalysis.IntervalArith.comparison_schur_ne_fin_two`: [Neumaier, Lemma 4.5.6 (ii)]
  [Neumaier1990] corrected. If `0 ∉ A₀₀` and `⟨A⟩ = inf A`, then `⟨Σ(A)⟩ = Σ(inf A)` iff the
  diagonal of `Σ(inf A)` is nonnegative, as it is for H-matrices; as stated by Neumaier, without
  this condition, (ii) is false (a thin `2 × 2` counterexample).
* `ConvexAnalysis.IntervalArith.IsHMatrix.hasTriangularDecomp`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.mag_gaussInv_le`: **Alefeld's theorem**
  ([Neumaier, Theorem 4.5.7][Neumaier1990]): an H-matrix has a triangular decomposition, and
  `|Aᴳ b| ≤ ⟨A⟩⁻¹ |b|`.
* `ConvexAnalysis.IntervalArith.IsMMatrix.hull_le_gaussInv_le`,
  `ConvexAnalysis.IntervalArith.IsMMatrix.hull_eq_gaussInv_of_nonneg`,
  `ConvexAnalysis.IntervalArith.IsMMatrix.hull_eq_gaussInv_of_zero_mem`,
  `ConvexAnalysis.IntervalArith.IsMMatrix.hull_eq_gaussInv_of_nonpos`: the **Barth–Nuding
  theorem** ([Neumaier, Theorem 4.5.8][Neumaier1990]): for an M-matrix,
  `Aᴴ b ⊆ Aᴳ b ⊆ A⁻¹ b`, with equality if `b ≥ 0`, `0 ∈ b` or `b ≤ 0`.

## Implementation notes

* Interval division `ConvexAnalysis.IntervalArith.div` and the other interval operations used
  here are in `ConvexAnalysis.IntervalArithmetic`.
* Elimination is a recursion on `Fin (n + 1)` through the Schur complement of the `(0, 0)` entry;
  Neumaier's Proposition 4.5.2 serves as the definition. The Gauss inverse is a total function
  (a quotient by an interval containing `0` is `0`), and
  `ConvexAnalysis.IntervalArith.HasTriangularDecomp` says when it is meaningful.
* The triangular factors `L`, `R` are not formed. Left out with them: the inclusions (9), the
  factorization `Aᴳ = Rᶠ Lᶠ` and `|Aᴳ| = ⟨R⟩⁻¹ ⟨L⟩⁻¹` of Theorem 4.5.1 (iii) (sublinear mappings
  are not formalized), `L' ⊆ L`, `R' ⊆ R` in Theorem 4.5.1 (i), Corollary 4.5.3, and (16)
  `⟨A⟩ ≤ ⟨L⟩ ⟨R⟩` of Theorem 4.5.7. Its (17) `|Aᴳ| ≤ ⟨A⟩⁻¹` is stated for vectors,
  `|Aᴳ b| ≤ ⟨A⟩⁻¹ |b|`, which is what the magnitude of a sublinear map bounds. Theorem 4.5.1 (iv)
  is stated for thin right-hand sides.
* The proof of the Barth–Nuding theorem differs from Neumaier's, which factors `A = L R` and uses
  Theorem 4.4.8 for triangular systems: an induction through the Schur complement shows
  `(sup A)⁻¹ p - (inf A)⁻¹ m ≤ inf (Aᴳ b)` for all `p, m ≥ 0` with `p - m ≤ inf b`
  (`ConvexAnalysis.IntervalArith.IsMMatrix.le_fst_gaussInv`), and the upper bound follows from
  `Aᴳ (-b) = -Aᴳ b` (`ConvexAnalysis.IntervalArith.gaussInv_neg`). Neumaier states the equality
  cases for `0 < b` and `0 > b`; they rest on [Neumaier, Theorem 3.6.7][Neumaier1990], (5)
  there, which has `b ≥ 0` and `b ≤ 0`, and so do the statements here.
* Lemma 4.5.6 (ii) reads "if `⟨A⟩ = inf A` then `⟨Σ(A)⟩ = Σ(inf A)`" for every `A`, and the proof
  says that the argument for (i) "holds with equality". Off the diagonal it does; on the diagonal
  `⟨Σ(A)⟩ᵢᵢ = mig Σ(A)ᵢᵢ ≥ 0`, so equality fails when `Σ(inf A)ᵢᵢ < 0`, for instance for the thin
  matrix `(1, -1; -1, 1/2)` with `Σ(A) = -1/2`
  (`ConvexAnalysis.IntervalArith.comparison_schur_ne_fin_two`). Neumaier uses (ii) only for
  H-matrices (in the proof of (iv), for the thin M-matrix `⟨A⟩`, and in the equality clause of
  Theorem 4.5.7), where it holds (`ConvexAnalysis.IntervalArith.IsHMatrix.comparison_schur_eq`).
* Left out: the equality clause of Theorem 4.5.7 (if `⟨A⟩ = inf A`, then (16) and (17) hold
  with equality; (16) involves the factors `L`, `R`, and (17) the magnitude of the sublinear map
  `Aᴳ`), Examples 4.5.5 and 4.5.9, the preconditioned elimination and the results that need
  Section 4.4 (Lemma 4.5.10 and Theorems 4.5.11 to 4.5.13), the perturbation results Lemma 4.5.14
  and Theorem 4.5.15 (they need the factors `L`, `R`, the distance `q` and the magnitude of `Aᴳ`),
  and Sections 4.3 and 4.4. Sections 4.3, 4.4, Lemma 4.5.10, Theorem 4.5.11 (20) and Theorem 4.5.12
  (corrected, with a counterexample to the statement as printed) are in
  `ConvexAnalysis.IntervalGaussSeidel`.
* Mathlib search (December 2026): Mathlib has no interval Gauss elimination and no interval
  matrices. It has block determinant formulas with Schur complements
  (`Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`) and the reduction of a matrix to diagonal
  form by transvections (`Mathlib/LinearAlgebra/Matrix/Transvection.lean`); open pull request
  #43691 adds Gaussian elimination to triangular form with row exchanges, as an existence
  statement. None of these computes the elimination recursively, as the interval case needs.
  optlib has nothing on the topic, and a text search of the version branches of ReasBook
  (2026-12-26) found none.

## References

* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Section 4.5.

## Tags

interval matrix, Gauss elimination, Schur complement, triangular decomposition, H-matrix,
M-matrix, Gauss inverse
-/

@[expose] public section

open Set Matrix
namespace ConvexAnalysis

/-- The **Schur complement** `A' - a' α⁻¹ aᵀ` of the `(0, 0)` entry `α` of a real matrix
`A = (α, aᵀ; a', A')`: the matrix after the first step of Gauss elimination without pivoting
([Neumaier, Section 4.5][Neumaier1990], (11) there). -/
noncomputable def schur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ A i.succ k.succ - A i.succ 0 / A 0 0 * A 0 k.succ

variable {n : ℕ}

/-- The Schur complement acts on the tail of a vector: if `A₀₀ ≠ 0`, then
`(Σ(A) w')ᵢ = (A w)ᵢ₊₁ - Aᵢ₊₁,₀ / A₀₀ (A w)₀` for `w = (w₀, w')`. -/
theorem schur_mulVec_tail (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : A 0 0 ≠ 0)
    (w : Fin (n + 1) → ℝ) (i : Fin n) :
    (schur A *ᵥ fun k ↦ w k.succ) i = (A *ᵥ w) i.succ - A i.succ 0 / A 0 0 * (A *ᵥ w) 0 := by
  simp only [schur, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
  field_simp
  ring

/-- **The Schur complement of an M-matrix is an M-matrix** ([Neumaier, Lemma 4.5.6 (iii)]
[Neumaier1990], the thin case): if `A u > 0` for `u > 0`, then `Σ(A) u' > 0` for the tail `u'`
of `u`. -/
theorem IsMMatrix.schur {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (h : IsMMatrix A) :
    IsMMatrix (ConvexAnalysis.schur A) := by
  have h0 := h.diag_pos 0
  obtain ⟨hZ, u, hu, hAu⟩ := h
  have hc : ∀ i : Fin n, A i.succ 0 / A 0 0 ≤ 0 := fun i ↦
    div_nonpos_of_nonpos_of_nonneg (hZ _ _ (Fin.succ_ne_zero i)) h0.le
  refine ⟨fun i k hik ↦ ?_, fun k ↦ u k.succ, fun k ↦ hu _, fun i ↦ ?_⟩
  · simp only [ConvexAnalysis.schur, Matrix.of_apply]
    have h1 := hZ _ _ (Fin.succ_inj.not.2 hik)
    have h2 := hZ 0 k.succ (Fin.succ_ne_zero k).symm
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (hc i) h2]
  · rw [schur_mulVec_tail A h0.ne']
    nlinarith [hAu i.succ, hAu 0, hc i]

/-- **Block elimination**: the tail of `A⁻¹ v` solves the reduced system
`Σ(A) x' = v' - a' α⁻¹ v₀`. -/
theorem schur_inv_mulVec {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : IsUnit A)
    (h0 : A 0 0 ≠ 0) (hS : IsUnit (schur A)) (v : Fin (n + 1) → ℝ) :
    (schur A)⁻¹ *ᵥ (fun i ↦ v i.succ - A i.succ 0 / A 0 0 * v 0) =
      fun i ↦ (A⁻¹ *ᵥ v) i.succ := by
  have hw : A *ᵥ (A⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA),
      one_mulVec]
  have e : schur A *ᵥ (fun i ↦ (A⁻¹ *ᵥ v) i.succ) =
      fun i ↦ v i.succ - A i.succ 0 / A 0 0 * v 0 := by
    funext i
    rw [schur_mulVec_tail A h0, hw]
  rw [← e, mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hS),
    one_mulVec]

namespace IntervalArith

/-! ### The Schur complement and the Gauss inverse -/

section Gauss

variable {n : ℕ}

/-- The **Schur complement** `Σ(A) = A' - a' α⁻¹ aᵀ` of the `(0, 0)` entry `α` of an interval
matrix `A = (α, aᵀ; a', A')` ([Neumaier, Section 4.5][Neumaier1990], (10), (11) there): the
matrix after the first step of interval Gauss elimination, with entries
`A'ᵢₖ - (a'ᵢ / α) aₖ`. -/
noncomputable def schur (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)) :
    Matrix (Fin n) (Fin n) (NonemptyInterval ℝ) :=
  Matrix.of fun i k ↦ A i.succ k.succ - mul (div (A i.succ 0) (A 0 0)) (A 0 k.succ)

/-- An interval matrix **has a triangular decomposition** ([Neumaier, Section 4.5][Neumaier1990])
if interval Gauss elimination without pivoting runs through: no pivot contains `0`. Recursively
(Neumaier's Proposition 4.5.2): `0 ∉ A₀₀` and `Σ(A)` has a triangular decomposition. -/
def HasTriangularDecomp : {n : ℕ} → Matrix (Fin n) (Fin n) (NonemptyInterval ℝ) → Prop
  | 0, _ => True
  | _ + 1, A => (0 : ℝ) ∉ A 0 0 ∧ HasTriangularDecomp (schur A)

/-- The right-hand side `b' - a' α⁻¹ β` of the reduced system. -/
noncomputable def schurRhs (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ))
    (b : Fin (n + 1) → NonemptyInterval ℝ) : Fin n → NonemptyInterval ℝ :=
  fun i ↦ b i.succ - mul (div (A i.succ 0) (A 0 0)) (b 0)

/-- The **Gauss inverse** `Aᴳ b` ([Neumaier, Section 4.5][Neumaier1990]): the result of interval
Gauss elimination (forward and backward substitution) applied to `A x = b`. Recursively
(Neumaier's Proposition 4.5.2, (13), (14)): `Aᴳ (β, b') = (ξ, x')` with
`x' = Σ(A)ᴳ (b' - a' α⁻¹ β)` and `ξ = (β - aᵀ x') / α`. -/
noncomputable def gaussInv : {n : ℕ} → Matrix (Fin n) (Fin n) (NonemptyInterval ℝ) →
    (Fin n → NonemptyInterval ℝ) → Fin n → NonemptyInterval ℝ
  | 0, _, _ => fun i ↦ i.elim0
  | _ + 1, A, b =>
    let x' := gaussInv (schur A) (schurRhs A b)
    Fin.cons (div (b 0 - ∑ k, mul (A 0 k.succ) (x' k)) (A 0 0)) x'

/-- The recursive characterization of a triangular decomposition. -/
theorem hasTriangularDecomp_succ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)} :
    HasTriangularDecomp A ↔ (0 : ℝ) ∉ A 0 0 ∧ HasTriangularDecomp (schur A) := Iff.rfl

/-- The tail of the Gauss inverse is the Gauss inverse of the reduced system. -/
theorem gaussInv_succ_tail (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ))
    (b : Fin (n + 1) → NonemptyInterval ℝ) (i : Fin n) :
    gaussInv A b i.succ = gaussInv (schur A) (schurRhs A b) i := by
  simp [gaussInv]

/-- The first component of the Gauss inverse is computed by back substitution. -/
theorem gaussInv_succ_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ))
    (b : Fin (n + 1) → NonemptyInterval ℝ) :
    gaussInv A b 0 =
      div (b 0 - ∑ k, mul (A 0 k.succ) (gaussInv (schur A) (schurRhs A b) k)) (A 0 0) := by
  simp [gaussInv]

/-- **Interval Gauss elimination encloses the solution set** ([Neumaier, Theorem 4.5.1 (ii)]
[Neumaier1990]): if `A` has a triangular decomposition, `Σ(A, b) ⊆ Aᴳ b`. -/
theorem HasTriangularDecomp.solutionSet_subset :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)} (_ : HasTriangularDecomp A)
      (b : Fin n → NonemptyInterval ℝ), solutionSet A b ⊆ box (gaussInv A b)
  | 0, _, _, _ => fun _ _ ↦ mem_box.2 fun i ↦ i.elim0
  | n + 1, A, hA, b => by
    rintro x ⟨B, hB, hBx⟩
    have h0 := hA.1
    have hα : B 0 0 ≠ 0 := fun h ↦ h0 (h ▸ hB 0 0)
    -- the reduced system for the tail of `x`
    have hx' : (fun i : Fin n ↦ x i.succ) ∈ solutionSet (schur A) (schurRhs A b) := by
      refine ⟨ConvexAnalysis.schur B, fun i k ↦ ?_, mem_box.2 fun i ↦ ?_⟩
      · exact NonemptyInterval.sub_mem_sub _ _ (hB _ _)
          (mul_mem_mul (div_mem_div h0 (hB _ _) (hB _ _)) (hB _ _))
      · rw [schur_mulVec_tail B hα x i]
        exact NonemptyInterval.sub_mem_sub _ _ (mem_box.1 hBx _)
          (mul_mem_mul (div_mem_div h0 (hB _ _) (hB _ _)) (mem_box.1 hBx 0))
    have ih := HasTriangularDecomp.solutionSet_subset hA.2 _ hx'
    refine mem_box.2 fun i ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [gaussInv_succ_zero]
      have e : x 0 = ((B *ᵥ x) 0 - ∑ k : Fin n, B 0 k.succ * x k.succ) / B 0 0 := by
        rw [eq_div_iff hα]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
      rw [e]
      exact div_mem_div h0 (NonemptyInterval.sub_mem_sub _ _ (mem_box.1 hBx 0)
        (sum_mem_sum fun k _ ↦ mul_mem_mul (hB _ _) (mem_box.1 ih k))) (hB 0 0)
    · rw [gaussInv_succ_tail]
      exact mem_box.1 ih i

/-- **Interval Gauss elimination proves regularity** ([Neumaier, Theorem 4.5.1 (ii)]
[Neumaier1990]): an interval matrix with a triangular decomposition is regular. -/
theorem HasTriangularDecomp.isRegular {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)}
    (hA : HasTriangularDecomp A) : IntervalArith.IsRegular A := by
  intro B hB y hy
  funext i
  by_contra hyi
  set m := mag (gaussInv A 0 i)
  have hm : |((m + 1) / |y i|) • y| i ≤ m := by
    refine abs_le_mag (mem_box.1 (hA.solutionSet_subset 0 ⟨B, hB, ?_⟩) i)
    rw [mulVec_smul, hy, smul_zero]
    exact mem_box.2 fun _ ↦ NonemptyInterval.mem_pure_self 0
  have hyi' : 0 < |y i| := abs_pos.2 hyi
  rw [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_div, abs_of_pos
    (by linarith [mag_nonneg (gaussInv A 0 i)] : 0 < m + 1), abs_abs, div_mul_cancel₀ _
    hyi'.ne'] at hm
  linarith

/-- **The Gauss inverse encloses the hull** ([Neumaier, Theorem 4.5.1 (ii)][Neumaier1990]):
`Aᴴ b ⊆ Aᴳ b`. -/
theorem HasTriangularDecomp.hull_le {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)}
    (hA : HasTriangularDecomp A) (b : Fin n → NonemptyInterval ℝ) :
    hull A b hA.isRegular ≤ gaussInv A b :=
  (hull_le_iff _).2 (hA.solutionSet_subset b)

/-- The Schur complement is inclusion isotone. -/
theorem schur_mono {A A' : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (h0 : (0 : ℝ) ∉ A 0 0) (h : ∀ i k, A' i k ≤ A i k) (i k : Fin n) :
    schur A' i k ≤ schur A i k :=
  sub_mono (h _ _) (mul_mono (div_mono h0 (h _ _) (h _ _)) (h _ _))

/-- The reduced right-hand side is inclusion isotone. -/
theorem schurRhs_mono {A A' : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    {b b' : Fin (n + 1) → NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ A 0 0)
    (h : ∀ i k, A' i k ≤ A i k) (hb : b' ≤ b) : schurRhs A' b' ≤ schurRhs A b := fun _ ↦
  sub_mono (hb _) (mul_mono (div_mono h0 (h _ _) (h _ _)) (hb _))

/-- **Inclusion isotonicity of interval Gauss elimination** ([Neumaier, Theorem 4.5.1 (i)]
[Neumaier1990]): if `A` has a triangular decomposition and `A' ⊆ A`, then `A'` has one, and
`A' ⊆ A`, `b' ⊆ b` imply `A'ᴳ b' ⊆ Aᴳ b`. -/
theorem HasTriangularDecomp.mono :
    ∀ {n : ℕ} {A A' : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)} (_ : HasTriangularDecomp A)
      (_ : ∀ i k, A' i k ≤ A i k), HasTriangularDecomp A' ∧
        ∀ {b b' : Fin n → NonemptyInterval ℝ}, b' ≤ b → gaussInv A' b' ≤ gaussInv A b
  | 0, _, _, _, _ => ⟨trivial, fun _ i ↦ i.elim0⟩
  | n + 1, A, A', hA, h => by
    have h0 := hA.1
    have h0' : (0 : ℝ) ∉ A' 0 0 := fun h' ↦ h0 (IntervalArith.mem_of_le_of_mem (h 0 0) h')
    obtain ⟨ih1, ih2⟩ := HasTriangularDecomp.mono hA.2 (schur_mono h0 h)
    refine ⟨⟨h0', ih1⟩, fun {b b'} hb ↦ ?_⟩
    have hx := ih2 (schurRhs_mono h0 h hb)
    refine Fin.cases ?_ (fun i ↦ ?_)
    · rw [gaussInv_succ_zero, gaussInv_succ_zero]
      exact div_mono h0 (sub_mono (hb 0) (sum_mono fun k _ ↦ mul_mono (h _ _) (hx k))) (h 0 0)
    · rw [gaussInv_succ_tail, gaussInv_succ_tail]
      exact hx i

/-- The Schur complement of a thin matrix is the thin Schur complement. -/
theorem schur_map_pure (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    schur (A.map .pure) = (ConvexAnalysis.schur A).map .pure := by
  ext1 i k
  simp only [schur, ConvexAnalysis.schur, Matrix.of_apply, Matrix.map_apply, div_pure_pure,
    mul_pure_pure]
  ext <;> simp

/-- Interval Gauss elimination maps thin data to thin vectors. -/
theorem exists_gaussInv_map_pure :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ), ∃ y : Fin n → ℝ,
      gaussInv (A.map .pure) (fun k ↦ .pure (b k)) = fun i ↦ .pure (y i)
  | 0, _, _ => ⟨0, funext fun i ↦ i.elim0⟩
  | n + 1, A, b => by
    have hr : schurRhs (A.map .pure) (fun k ↦ .pure (b k)) =
        fun i ↦ .pure (b i.succ - A i.succ 0 / A 0 0 * b 0) := by
      funext i
      simp only [schurRhs, Matrix.map_apply, div_pure_pure, mul_pure_pure]
      ext <;> simp
    obtain ⟨y', hy'⟩ := exists_gaussInv_map_pure (ConvexAnalysis.schur A)
      fun i ↦ b i.succ - A i.succ 0 / A 0 0 * b 0
    refine ⟨Fin.cons ((b 0 - ∑ k, A 0 k.succ * y' k) / A 0 0) y', funext fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [gaussInv_succ_zero, schur_map_pure, hr, hy']
      simp only [Matrix.map_apply, mul_pure_pure, Fin.cons_zero]
      rw [show ∑ k, NonemptyInterval.pure (A 0 k.succ * y' k) =
          NonemptyInterval.pure (∑ k, A 0 k.succ * y' k) by
        ext
        · rw [fst_sum]; rfl
        · rw [snd_sum]; rfl]
      rw [show NonemptyInterval.pure (b 0) - NonemptyInterval.pure (∑ k, A 0 k.succ * y' k) =
          NonemptyInterval.pure (b 0 - ∑ k, A 0 k.succ * y' k) by ext <;> simp, div_pure_pure]
    · rw [gaussInv_succ_tail, schur_map_pure, hr, hy']
      simp

/-- **Interval Gauss elimination on thin matrices is Gauss elimination**
([Neumaier, Theorem 4.5.1 (iv)][Neumaier1990]): if the thin matrix `A` has a triangular
decomposition, `A` is invertible and `Aᴳ b = A⁻¹ b` for real `b`. -/
theorem HasTriangularDecomp.gaussInv_map_pure {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasTriangularDecomp (A.map .pure)) (b : Fin n → ℝ) :
    IsUnit A ∧ gaussInv (A.map .pure) (fun k ↦ .pure (b k)) = fun i ↦ .pure ((A⁻¹ *ᵥ b) i) := by
  have hu : IsUnit A := hA.isRegular.isUnit (mem_matrixBox_map_pure A)
  refine ⟨hu, ?_⟩
  obtain ⟨y, hy⟩ := exists_gaussInv_map_pure A b
  have hmem : A⁻¹ *ᵥ b ∈ solutionSet (A.map .pure) (fun k ↦ .pure (b k)) := by
    refine ⟨A, mem_matrixBox_map_pure A, mem_box.2 fun i ↦ ?_⟩
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
      one_mulVec]
    exact NonemptyInterval.mem_pure_self _
  have h := hA.solutionSet_subset _ hmem
  rw [hy] at h ⊢
  funext i
  rw [NonemptyInterval.mem_pure.1 (mem_box.1 h i)]

/-- **Alefeld and Reichmann's criterion** ([Neumaier, Proposition 4.5.4][Neumaier1990]): a
`2 × 2` interval matrix has a triangular decomposition iff it is regular and `0 ∉ A₀₀`. -/
theorem hasTriangularDecomp_fin_two_iff {A : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ)} :
    HasTriangularDecomp A ↔ IntervalArith.IsRegular A ∧ (0 : ℝ) ∉ A 0 0 := by
  refine ⟨fun h ↦ ⟨h.isRegular, h.1⟩, fun ⟨hA, h0⟩ ↦ ⟨h0, fun h1 ↦ ?_, trivial⟩⟩
  change (0 : ℝ) ∈ A 1 1 - mul (div (A 1 0) (A 0 0)) (A 0 1) at h1
  obtain ⟨x, hx, hxm⟩ := zero_mem_sub_iff.1 h1
  rw [← SetLike.mem_coe, coe_mul] at hxm
  obtain ⟨p, hp, q, hq, rfl⟩ := hxm
  obtain ⟨r, hr, s, hs, rfl⟩ := exists_eq_div_of_mem h0 hp
  have hs0 : s ≠ 0 := fun h ↦ h0 (h ▸ hs)
  have hB : !![s, q; r, r / s * q] ∈ matrixBox A := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> assumption
  have := hA _ hB ![q, -s] (by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring)
  have := congrFun this 1
  simp at this
  exact hs0 this

/-- **The comparison matrix of the Schur complement** ([Neumaier, Lemma 4.5.6 (i)][Neumaier1990]):
if `0 ∉ A₀₀`, then `⟨Σ(A)⟩ ≥ Σ(⟨A⟩)`. -/
theorem schur_comparison_le {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (h0 : (0 : ℝ) ∉ A 0 0) (i k : Fin n) :
    ConvexAnalysis.schur (comparison A) i k ≤ comparison (schur A) i k := by
  have hT : mag (mul (div (A i.succ 0) (A 0 0)) (A 0 k.succ)) ≤
      mag (A i.succ 0) / mig (A 0 0) * mag (A 0 k.succ) :=
    (mag_mul_le _ _).trans (mul_le_mul_of_nonneg_right (mag_div_le h0) (mag_nonneg _))
  have e : ConvexAnalysis.schur (comparison A) i k = comparison A i.succ k.succ -
      mag (A i.succ 0) / mig (A 0 0) * mag (A 0 k.succ) := by
    simp only [ConvexAnalysis.schur, Matrix.of_apply, comparison_apply_self,
      comparison_apply_of_ne _ (Fin.succ_ne_zero i), comparison_apply_of_ne _
        (Fin.succ_ne_zero k).symm]
    ring
  rw [e]
  rcases eq_or_ne i k with rfl | hik
  · rw [comparison_apply_self, comparison_apply_self]
    exact (sub_le_sub_left hT _).trans (mig_sub_mag_le _ _)
  · rw [comparison_apply_of_ne _ hik, comparison_apply_of_ne _ (Fin.succ_inj.not.2 hik)]
    have := mag_sub_le (A i.succ k.succ) (mul (div (A i.succ 0) (A 0 0)) (A 0 k.succ))
    change -mag (A i.succ k.succ) - _ ≤ -mag (A i.succ k.succ - _)
    linarith

/-- **The Schur complement of an H-matrix is an H-matrix** ([Neumaier, Lemma 4.5.6 (iv)]
[Neumaier1990]). -/
theorem IsHMatrix.schur {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (h : IsHMatrix A) : IsHMatrix (schur A) := by
  obtain ⟨-, u, hu, hSu⟩ := h.isMMatrix_comparison.schur
  refine ⟨u, hu, fun i ↦ (hSu i).trans_le ?_⟩
  exact mulVec_le_mulVec_of_le (schur_comparison_le (h.zero_notMem 0)) (fun k ↦ (hu k).le) i

/-- If `⟨M⟩ = inf M`, the off-diagonal entries of `M` have `inf Mᵢₖ = -|Mᵢₖ|`. -/
theorem fst_eq_neg_mag_of_comparison_eq {m : Type*} [DecidableEq m]
    {M : Matrix m m (NonemptyInterval ℝ)} (hM : comparison M = M.map (·.fst)) {i k : m}
    (hik : i ≠ k) : (M i k).fst = -mag (M i k) := by
  have := congrFun (congrFun hM i) k
  rwa [comparison_apply_of_ne _ hik, Matrix.map_apply, eq_comm] at this

/-- If `⟨M⟩ = inf M`, a diagonal entry with `0 ∉ Mᵢᵢ` has `inf Mᵢᵢ > 0`. -/
theorem fst_pos_of_comparison_eq {m : Type*} [DecidableEq m]
    {M : Matrix m m (NonemptyInterval ℝ)} (hM : comparison M = M.map (·.fst)) {i : m}
    (h0 : (0 : ℝ) ∉ M i i) : 0 < (M i i).fst := by
  have := congrFun (congrFun hM i) i
  rw [comparison_apply_self, Matrix.map_apply] at this
  exact this ▸ mig_pos h0

/-- The products in the Schur complement when `⟨A⟩ = inf A`: if `inf X = -|X|`, `inf Z = -|Z|`
and `inf α > 0`, then `sup ((X / α) Z) = |(X / α) Z| = inf X / inf α · inf Z`. -/
theorem snd_mul_div_eq_of_fst_eq_neg_mag {X α Z : NonemptyInterval ℝ} (hX : X.fst = -mag X)
    (hZ : Z.fst = -mag Z) (hα : 0 < α.fst) :
    (mul (div X α) Z).snd = X.fst / α.fst * Z.fst ∧
      mag (mul (div X α) Z) = X.fst / α.fst * Z.fst := by
  have h0 : (0 : ℝ) ∉ α := fun h ↦ (h.1.trans_lt hα).false
  have hmig : mig α = α.fst := by
    have := α.fst_le_snd
    rw [mig, max_eq_left (show -α.snd ≤ α.fst by linarith), max_eq_right hα.le]
  have hmem : X.fst / α.fst * Z.fst ∈ mul (div X α) Z :=
    mul_mem_mul (div_mem_div h0 (fst_mem X) (fst_mem α)) (fst_mem Z)
  have hup : mag (mul (div X α) Z) ≤ X.fst / α.fst * Z.fst := by
    refine (mag_mul_le _ _).trans ?_
    calc mag (div X α) * mag Z ≤ mag X / mig α * mag Z :=
          mul_le_mul_of_nonneg_right (mag_div_le h0) (mag_nonneg _)
      _ = X.fst / α.fst * Z.fst := by rw [hmig, hX, hZ]; ring
  have hsm : (mul (div X α) Z).snd ≤ mag (mul (div X α) Z) :=
    (le_abs_self _).trans (le_max_right _ _)
  exact ⟨le_antisymm (hsm.trans hup) hmem.2, le_antisymm hup (hmem.2.trans hsm)⟩

/-- **The lower endpoints of the Schur complement when `⟨A⟩ = inf A`**: if `0 ∉ A₀₀` and
`⟨A⟩ = inf A`, then `inf Σ(A) = Σ(inf A)` (the setting of [Neumaier, Lemma 4.5.6 (ii)]
[Neumaier1990]). -/
theorem schur_map_fst_of_comparison_eq
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)} (h0 : (0 : ℝ) ∉ A 0 0)
    (hA : comparison A = A.map (·.fst)) :
    (schur A).map (·.fst) = ConvexAnalysis.schur (A.map (·.fst)) := by
  ext i k
  simp only [Matrix.map_apply, schur, ConvexAnalysis.schur, Matrix.of_apply,
    NonemptyInterval.fst_sub, (snd_mul_div_eq_of_fst_eq_neg_mag
      (fst_eq_neg_mag_of_comparison_eq hA (Fin.succ_ne_zero i))
      (fst_eq_neg_mag_of_comparison_eq hA (Fin.succ_ne_zero k).symm)
      (fst_pos_of_comparison_eq hA h0)).1]

/-- **The comparison matrix of the Schur complement when `⟨A⟩ = inf A`**, the corrected form of
[Neumaier, Lemma 4.5.6 (ii)][Neumaier1990]: if `0 ∉ A₀₀` and `⟨A⟩ = inf A`, then
`⟨Σ(A)⟩ = Σ(inf A)` iff the diagonal of `Σ(inf A)` is nonnegative. Off the diagonal the
equality always holds. Neumaier states (ii) without a condition on the diagonal (and without
`0 ∉ A₀₀`); then it fails, for the thin matrix `(1, -1; -1, 1/2)`
(`ConvexAnalysis.IntervalArith.comparison_schur_ne_fin_two`). For H-matrices the condition holds
(`ConvexAnalysis.IntervalArith.IsHMatrix.comparison_schur_eq`). -/
theorem comparison_schur_eq_iff
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)} (h0 : (0 : ℝ) ∉ A 0 0)
    (hA : comparison A = A.map (·.fst)) :
    comparison (schur A) = ConvexAnalysis.schur (A.map (·.fst)) ↔
      ∀ i, 0 ≤ ConvexAnalysis.schur (A.map (·.fst)) i i := by
  have hfst : ∀ i k, (schur A i k).fst = ConvexAnalysis.schur (A.map (·.fst)) i k :=
    fun i k ↦ by rw [← schur_map_fst_of_comparison_eq h0 hA]; rfl
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, comparison_apply_self]
    exact mig_nonneg _
  ext i k
  rw [← hfst]
  rcases eq_or_ne i k with rfl | hik
  · have h1 := (schur A i i).fst_le_snd
    have h2 := (hfst i i).symm ▸ h i
    rw [comparison_apply_self, mig, max_eq_left (show -(schur A i i).snd ≤ (schur A i i).fst by
      linarith), max_eq_right h2]
  · rw [comparison_apply_of_ne _ hik]
    have hX := fst_eq_neg_mag_of_comparison_eq hA (Fin.succ_inj.not.2 hik)
    obtain ⟨hY1, hY2⟩ := snd_mul_div_eq_of_fst_eq_neg_mag
      (fst_eq_neg_mag_of_comparison_eq hA (Fin.succ_ne_zero i))
      (fst_eq_neg_mag_of_comparison_eq hA (Fin.succ_ne_zero k).symm)
      (fst_pos_of_comparison_eq hA h0)
    simp only [schur, Matrix.of_apply]
    have h1 := mag_sub_le (A i.succ k.succ) (mul (div (A i.succ 0) (A 0 0)) (A 0 k.succ))
    have h2 : |(A i.succ k.succ - mul (div (A i.succ 0) (A 0 0)) (A 0 k.succ)).fst| ≤
        mag (A i.succ k.succ - mul (div (A i.succ 0) (A 0 0)) (A 0 k.succ)) :=
      le_max_left _ _
    rw [NonemptyInterval.fst_sub] at h2 ⊢
    linarith [neg_le_abs ((A i.succ k.succ).fst -
      (mul (div (A i.succ 0) (A 0 0)) (A 0 k.succ)).snd)]

/-- **[Neumaier, Lemma 4.5.6 (ii)][Neumaier1990] for H-matrices**: if `A` is an H-matrix with
`⟨A⟩ = inf A`, then `⟨Σ(A)⟩ = Σ(inf A) = inf Σ(A)`. Neumaier uses (ii) only in this case: in the
proof of (iv) for the thin M-matrix `⟨A⟩`, and for the equality clause of Theorem 4.5.7. -/
theorem IsHMatrix.comparison_schur_eq
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)} (h : IsHMatrix A)
    (hA : comparison A = A.map (·.fst)) :
    comparison (IntervalArith.schur A) = ConvexAnalysis.schur (A.map (·.fst)) ∧
      comparison (IntervalArith.schur A) = (IntervalArith.schur A).map (·.fst) := by
  have hM := h.isMMatrix_comparison.schur
  rw [hA] at hM
  have e := (comparison_schur_eq_iff (h.zero_notMem 0) hA).2 fun i ↦ (hM.diag_pos i).le
  exact ⟨e, e.trans (schur_map_fst_of_comparison_eq (h.zero_notMem 0) hA).symm⟩

/-- **[Neumaier, Lemma 4.5.6 (ii)][Neumaier1990] is false as stated**: the thin matrix
`A = (1, -1; -1, 1/2)` has `⟨A⟩ = A = inf A` and `0 ∉ A₀₀`, but its Schur complement is
`Σ(A) = -1/2`, so `⟨Σ(A)⟩ = 1/2 ≠ -1/2 = Σ(inf A)`. -/
theorem comparison_schur_ne_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1 / 2]
    comparison (A.map .pure) = (A.map NonemptyInterval.pure).map (·.fst) ∧
      (0 : ℝ) ∉ A.map NonemptyInterval.pure 0 0 ∧
      comparison (schur (A.map .pure)) ≠
        ConvexAnalysis.schur ((A.map NonemptyInterval.pure).map (·.fst)) := by
  intro A
  have hA : comparison (A.map .pure) = (A.map NonemptyInterval.pure).map (·.fst) := by
    rw [map_fst_map_pure]
    ext i k
    rw [comparison_map_pure]
    fin_cases i <;> fin_cases k <;> norm_num [A]
  have h0 : (0 : ℝ) ∉ A.map NonemptyInterval.pure 0 0 := by
    simp [A, NonemptyInterval.mem_def]
  refine ⟨hA, h0, fun h ↦ ?_⟩
  have := (comparison_schur_eq_iff h0 hA).1 h 0
  rw [map_fst_map_pure] at this
  norm_num [A, ConvexAnalysis.schur] at this

/-- **H-matrices have a triangular decomposition** ([Neumaier, Theorem 4.5.7][Neumaier1990],
Alefeld): interval Gauss elimination without pivoting runs through for H-matrices. -/
theorem IsHMatrix.hasTriangularDecomp :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)}, IsHMatrix A →
      HasTriangularDecomp A
  | 0, _, _ => trivial
  | _ + 1, _, h => ⟨h.zero_notMem 0, IsHMatrix.hasTriangularDecomp h.schur⟩

/-- **Alefeld's bound for the Gauss inverse** ([Neumaier, Theorem 4.5.7][Neumaier1990], (17)
there, in the form `|Aᴳ b| ≤ ⟨A⟩⁻¹ |b|`): for an H-matrix `A`, `|Aᴳ b| ≤ ⟨A⟩⁻¹ |b|`. Neumaier
states `|Aᴳ| ≤ ⟨A⟩⁻¹` for the magnitude of the sublinear map `Aᴳ`. -/
theorem IsHMatrix.mag_gaussInv_le {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)}
    (h : IsHMatrix A) (b : Fin n → NonemptyInterval ℝ) :
    mag ∘ gaussInv A b ≤ (comparison A)⁻¹ *ᵥ (mag ∘ b) := by
  induction n with
  | zero => exact fun i ↦ i.elim0
  | succ n ih =>
    have hK := h.isMMatrix_comparison
    have hdK := (Matrix.isUnit_iff_isUnit_det _).1 hK.isUnit
    have h0 := h.zero_notMem 0
    have hm := h.mig_pos 0
    set w := (comparison A)⁻¹ *ᵥ (mag ∘ b)
    have hw : 0 ≤ w := mulVec_nonneg hK.inv_nonneg fun _ ↦ mag_nonneg _
    have hKw : (comparison A) *ᵥ w = mag ∘ b := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdK, one_mulVec]
    have hK00 : (comparison A) 0 0 = mig (A 0 0) := comparison_apply_self _ _
    -- the reduced system
    have hS := h.schur
    have hSK := hS.isMMatrix_comparison
    have hdS := (Matrix.isUnit_iff_isUnit_det _).1 hSK.isUnit
    set d : Fin n → ℝ := fun i ↦ mag (b i.succ) + mag (A i.succ 0) / mig (A 0 0) * mag (b 0)
    have hcd : mag ∘ schurRhs A b ≤ d := fun i ↦ by
      have h1 := mag_sub_le (b i.succ) (mul (div (A i.succ 0) (A 0 0)) (b 0))
      have h2 := (mag_mul_le (div (A i.succ 0) (A 0 0)) (b 0)).trans
        (mul_le_mul_of_nonneg_right (mag_div_le (X := A i.succ 0) h0) (mag_nonneg (b 0)))
      simp only [Function.comp_apply, schurRhs, d]
      linarith
    have hSw : ConvexAnalysis.schur (comparison A) *ᵥ (fun k ↦ w k.succ) = d := by
      funext i
      rw [schur_mulVec_tail (comparison A) (hK00 ▸ hm.ne') w i, hKw, hK00,
        comparison_apply_of_ne _ (Fin.succ_ne_zero i)]
      simp only [Function.comp_apply, d]
      ring
    have htail : mag ∘ gaussInv (IntervalArith.schur A) (schurRhs A b) ≤ fun k ↦ w k.succ := by
      refine (ih hS _).trans ?_
      have h1 : d ≤ comparison (IntervalArith.schur A) *ᵥ fun k ↦ w k.succ := by
        rw [← hSw]
        exact mulVec_le_mulVec_of_le (schur_comparison_le h0) fun k ↦ hw _
      have h2 := mulVec_le_mulVec_of_nonneg hSK.inv_nonneg (hcd.trans h1)
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdS, one_mulVec] at h2
    intro i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [Function.comp_apply]
      rw [gaussInv_succ_zero]
      refine (mag_div_le h0).trans ?_
      have hrow := congrFun hKw 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Function.comp_apply, hK00,
        fun k : Fin n ↦ comparison_apply_of_ne A (Fin.succ_ne_zero k).symm] at hrow
      have hnum : mag (b 0 - ∑ k : Fin n,
            mul (A 0 k.succ) (gaussInv (IntervalArith.schur A) (schurRhs A b) k)) ≤
          mag (b 0) + ∑ k : Fin n, mag (A 0 k.succ) * w k.succ := by
        have hs : mag (∑ k : Fin n,
            mul (A 0 k.succ) (gaussInv (IntervalArith.schur A) (schurRhs A b) k)) ≤
            ∑ k : Fin n, mag (A 0 k.succ) * w k.succ := by
          refine (mag_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          exact (mag_mul_le _ _).trans (mul_le_mul_of_nonneg_left (htail k) (mag_nonneg _))
        have := mag_sub_le (b 0) (∑ k : Fin n,
            mul (A 0 k.succ) (gaussInv (IntervalArith.schur A) (schurRhs A b) k))
        linarith
      rw [div_le_iff₀ hm]
      refine hnum.trans (le_of_eq ?_)
      simp only [neg_mul, Finset.sum_neg_distrib] at hrow
      change _ = w 0 * _
      linarith
    · simp only [Function.comp_apply]
      rw [gaussInv_succ_tail]
      exact htail i

end Gauss

section MSchur

variable {n : ℕ}

/-- **Interval Gauss elimination is odd**: `Aᴳ (-b) = -Aᴳ b`. -/
theorem gaussInv_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ))
    (b : Fin n → NonemptyInterval ℝ) : gaussInv A (-b) = -gaussInv A b := by
  induction n with
  | zero => exact funext fun i ↦ i.elim0
  | succ n ih =>
    have hr : schurRhs A (-b) = -schurRhs A b := by
      funext i
      simp only [schurRhs, Pi.neg_apply, mul_neg_right, sub_eq_add_neg, neg_add, neg_neg]
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [Pi.neg_apply, gaussInv_succ_zero, gaussInv_succ_zero, hr, ih, ← div_neg_left]
      congr 1
      simp only [Pi.neg_apply, mul_neg_right, Finset.sum_neg_distrib, sub_eq_add_neg, neg_add,
        neg_neg]
    · rw [Pi.neg_apply, gaussInv_succ_tail, gaussInv_succ_tail, hr, ih, Pi.neg_apply]

/-- The signs behind the Schur complement of an interval M-matrix: a positive pivot, nonpositive
entries in its row and column, and nonpositive multipliers. -/
theorem IsMMatrix.schur_signs {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (h : IsMMatrix A) (i k : Fin n) :
    0 < (A 0 0).fst ∧ (A i.succ 0).snd ≤ 0 ∧ (A 0 k.succ).snd ≤ 0 ∧
      (div (A i.succ 0) (A 0 0)).snd ≤ 0 := by
  have hα : 0 < (A 0 0).fst := by simpa using h.1.diag_pos 0
  have ha' : (A i.succ 0).snd ≤ 0 := h.2 _ _ (Fin.succ_ne_zero i)
  refine ⟨hα, ha', h.2 _ _ (Fin.succ_ne_zero k).symm, ?_⟩
  rw [snd_div_of_nonpos_of_pos ha' hα]
  exact div_nonpos_of_nonpos_of_nonneg ha' (hα.le.trans (A 0 0).fst_le_snd)

/-- **The Schur complement of an interval M-matrix** ([Neumaier, Lemma 4.5.6 (iii)]
[Neumaier1990]): its lower endpoint matrix is the Schur complement of `inf A`. -/
theorem IsMMatrix.schur_map_fst {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (h : IsMMatrix A) :
    (schur A).map (·.fst) = ConvexAnalysis.schur (A.map (·.fst)) := by
  ext i k
  obtain ⟨hα, ha', ha, hd⟩ := h.schur_signs i k
  simp only [Matrix.map_apply, schur, ConvexAnalysis.schur, Matrix.of_apply,
    NonemptyInterval.fst_sub, snd_mul_of_nonpos_of_nonpos hd ha,
    fst_div_of_nonpos_of_pos ha' hα]

/-- **The Schur complement of an interval M-matrix** ([Neumaier, Lemma 4.5.6 (iii)]
[Neumaier1990]): its upper endpoint matrix is the Schur complement of `sup A`. -/
theorem IsMMatrix.schur_map_snd {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (h : IsMMatrix A) :
    (schur A).map (·.snd) = ConvexAnalysis.schur (A.map (·.snd)) := by
  ext i k
  obtain ⟨hα, ha', ha, hd⟩ := h.schur_signs i k
  simp only [Matrix.map_apply, schur, ConvexAnalysis.schur, Matrix.of_apply,
    NonemptyInterval.snd_sub, fst_mul_of_nonpos_of_nonpos hd ha,
    snd_div_of_nonpos_of_pos ha' hα]

/-- **The Schur complement of an interval M-matrix is an M-matrix** ([Neumaier, Lemma 4.5.6
(iii)][Neumaier1990]). -/
theorem IsMMatrix.schur {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (h : IsMMatrix A) : IsMMatrix (schur A) := by
  refine ⟨?_, ?_⟩
  · rw [h.schur_map_fst]
    exact h.1.schur
  · rw [h.schur_map_snd]
    exact (isMMatrix_iff_fst_snd.1 h).2.schur.isZMatrix

/-- The lower bound behind the Barth–Nuding theorem: for an interval M-matrix `A` and
`p, m ≥ 0` with `p - m ≤ inf b`, `(sup A)⁻¹ p - (inf A)⁻¹ m ≤ inf (Aᴳ b)`. -/
theorem IsMMatrix.le_fst_gaussInv {n : ℕ} {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)}
    (h : IsMMatrix A) (b : Fin n → NonemptyInterval ℝ) {p m : Fin n → ℝ} (hp : 0 ≤ p)
    (hm : 0 ≤ m) (hpm : p - m ≤ (·.fst) ∘ b) :
    (A.map (·.snd))⁻¹ *ᵥ p - (A.map (·.fst))⁻¹ *ᵥ m ≤ (·.fst) ∘ gaussInv A b := by
  induction n with
  | zero => exact fun i ↦ i.elim0
  | succ n ih =>
    have hL := h.1
    have hU := (isMMatrix_iff_fst_snd.1 h).2
    have hα : 0 < (A 0 0).fst := by simpa using hL.diag_pos 0
    have hα' : 0 < (A 0 0).snd := hα.trans_le (A 0 0).fst_le_snd
    have hoff : ∀ i k, i ≠ k → (A i k).snd ≤ 0 := h.2
    have hp' : ∀ i, 0 ≤ p i := hp
    have hm' : ∀ i, 0 ≤ m i := hm
    -- the reduced right-hand side
    set P : Fin n → ℝ := fun i ↦ p i.succ - (A.map (·.snd)) i.succ 0 / (A.map (·.snd)) 0 0 * p 0
    set Q : Fin n → ℝ := fun i ↦ m i.succ - (A.map (·.fst)) i.succ 0 / (A.map (·.fst)) 0 0 * m 0
    have hδ : ∀ i : Fin n, (A i.succ 0).snd / (A 0 0).snd ≤ 0 := fun i ↦
      div_nonpos_of_nonpos_of_nonneg (hoff _ _ (Fin.succ_ne_zero i)) hα'.le
    have hδ' : ∀ i : Fin n, (A i.succ 0).fst / (A 0 0).fst ≤ 0 := fun i ↦
      div_nonpos_of_nonpos_of_nonneg (((A i.succ 0).fst_le_snd).trans
        (hoff _ _ (Fin.succ_ne_zero i))) hα.le
    have hP : 0 ≤ P := fun i ↦ by
      simp only [P, Matrix.map_apply, Pi.zero_apply]
      nlinarith [hp' i.succ, mul_nonpos_iff.2 (Or.inr ⟨hδ i, hp' 0⟩)]
    have hQ : 0 ≤ Q := fun i ↦ by
      simp only [Q, Matrix.map_apply, Pi.zero_apply]
      nlinarith [hm' i.succ, mul_nonpos_iff.2 (Or.inr ⟨hδ' i, hm' 0⟩)]
    have hc : P - Q ≤ (·.fst) ∘ schurRhs A b := fun i ↦ by
      have ha' := hoff _ _ (Fin.succ_ne_zero i)
      obtain ⟨d, hd, y, hy, hdy⟩ : ∃ d ∈ div (A i.succ 0) (A 0 0), ∃ y ∈ b 0,
          d * y = (mul (div (A i.succ 0) (A 0 0)) (b 0)).snd := by
        have := snd_mem (mul (div (A i.succ 0) (A 0 0)) (b 0))
        rw [← SetLike.mem_coe, coe_mul] at this
        exact this
      have hd1 := hd.1
      have hd2 := hd.2
      rw [fst_div_of_nonpos_of_pos ha' hα] at hd1
      rw [snd_div_of_nonpos_of_pos ha' hα] at hd2
      have hy0 : p 0 - m 0 ≤ y := (hpm 0).trans hy.1
      have hbi := hpm i.succ
      simp only [Pi.sub_apply, Function.comp_apply] at hbi hy0 ⊢
      simp only [P, Q, schurRhs, NonemptyInterval.fst_sub, Matrix.map_apply, ← hdy]
      have hd0 : d ≤ 0 := hd2.trans (hδ i)
      nlinarith [hp' 0, hm' 0, mul_le_mul_of_nonneg_right hd2 (hp' 0),
        mul_le_mul_of_nonneg_right hd1 (hm' 0), mul_le_mul_of_nonpos_left hy0 hd0]
    have ih' := ih h.schur (schurRhs A b) hP hQ hc
    rw [h.schur_map_snd, h.schur_map_fst,
      schur_inv_mulVec hU.isUnit (by simpa using hα'.ne') hU.schur.isUnit,
      schur_inv_mulVec hL.isUnit (by simpa using hα.ne') hL.schur.isUnit] at ih'
    -- the full vectors
    set wp := (A.map (·.snd))⁻¹ *ᵥ p
    set wm := (A.map (·.fst))⁻¹ *ᵥ m
    have hwp : 0 ≤ wp := mulVec_nonneg hU.inv_nonneg hp
    have hwm : 0 ≤ wm := mulVec_nonneg hL.inv_nonneg hm
    have hwp' : ∀ k, 0 ≤ wp k := hwp
    have hwm' : ∀ k, 0 ≤ wm k := hwm
    intro i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · -- the first component, by back substitution
      have rp := congrFun (show (A.map (·.snd)) *ᵥ wp = p by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).1 hU.isUnit), one_mulVec]) 0
      have rm := congrFun (show (A.map (·.fst)) *ᵥ wm = m by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).1 hL.isUnit), one_mulVec]) 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.map_apply] at rp rm
      set x' := gaussInv (IntervalArith.schur A) (schurRhs A b)
      have hs : ∀ k : Fin n, (mul (A 0 k.succ) (x' k)).snd ≤
          (A 0 k.succ).snd * wp k.succ - (A 0 k.succ).fst * wm k.succ := fun k ↦ by
        obtain ⟨r, hr, x, hx, hrx⟩ : ∃ r ∈ A 0 k.succ, ∃ x ∈ x' k,
            r * x = (mul (A 0 k.succ) (x' k)).snd := by
          have := snd_mem (mul (A 0 k.succ) (x' k))
          rw [← SetLike.mem_coe, coe_mul] at this
          exact this
        have hx0 : wp k.succ - wm k.succ ≤ x := (ih' k).trans hx.1
        have hr0 : r ≤ 0 := hr.2.trans (hoff _ _ (Fin.succ_ne_zero k).symm)
        rw [← hrx]
        have e1 := mul_le_mul_of_nonpos_left hx0 hr0
        have e2 := mul_le_mul_of_nonneg_right hr.2 (hwp' k.succ)
        have e3 := mul_le_mul_of_nonneg_right hr.1 (hwm' k.succ)
        nlinarith
      have hN : (A 0 0).snd * wp 0 - (A 0 0).fst * wm 0 ≤
          (b 0 - ∑ k, mul (A 0 k.succ) (x' k)).fst := by
        rw [NonemptyInterval.fst_sub, snd_sum]
        have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hs k
        rw [Finset.sum_sub_distrib] at h1
        have h2 := hpm 0
        simp only [Pi.sub_apply, Function.comp_apply] at h2
        linarith
      simp only [Pi.sub_apply, Function.comp_apply]
      rw [gaussInv_succ_zero]
      obtain ⟨r, hr, s, hs', hrs⟩ := exists_eq_div_of_mem
        (X := b 0 - ∑ k, mul (A 0 k.succ) (x' k)) (fun h0 ↦ (h0.1.trans_lt hα).false)
        (fst_mem _)
      rw [hrs]
      have hs0 : 0 < s := hα.trans_le hs'.1
      rw [le_div_iff₀ hs0]
      have e1 := mul_le_mul_of_nonneg_right hs'.2 (hwp' 0)
      have e2 := mul_le_mul_of_nonneg_right hs'.1 (hwm' 0)
      have e3 := hr.1
      nlinarith
    · simp only [Pi.sub_apply, Function.comp_apply]
      rw [gaussInv_succ_tail]
      exact ih' i

end MSchur

section InvMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (NonemptyInterval ℝ)}

/-- The **interval inverse** `M⁻¹ = [(sup M)⁻¹, (inf M)⁻¹]` of an inverse positive interval
matrix ([Neumaier, Section 3.6 and Theorem 4.5.8][Neumaier1990]): the entrywise interval hull of
the inverses of its matrices (`ConvexAnalysis.IntervalArith.IsInversePositive.inv_mem_matrixIcc`).
-/
noncomputable def IsInversePositive.invMatrix (h : IsInversePositive M) :
    Matrix ι ι (NonemptyInterval ℝ) :=
  Matrix.of fun i k ↦ ⟨((M.map (·.snd))⁻¹ i k, (M.map (·.fst))⁻¹ i k),
    (mem_matrixIcc.1 (h.inv_mem_matrixIcc (map_fst_mem_matrixBox M)) i k).1⟩

/-- The interval inverse contains the inverses of all matrices of `M`. -/
theorem IsInversePositive.inv_mem_matrixBox_invMatrix (h : IsInversePositive M)
    {A : Matrix ι ι ℝ} (hA : A ∈ matrixBox M) : A⁻¹ ∈ matrixBox h.invMatrix := fun i k ↦
  mem_matrixIcc.1 (h.inv_mem_matrixIcc hA) i k

/-- The lower endpoints of `M⁻¹ b`: `(sup M)⁻¹ (inf b)⁺ - (inf M)⁻¹ (inf b)⁻`. -/
theorem IsInversePositive.fst_mulVec_invMatrix (h : IsInversePositive M)
    (b : ι → NonemptyInterval ℝ) :
    (·.fst) ∘ mulVec h.invMatrix b = (M.map (·.snd))⁻¹ *ᵥ (fun k ↦ max (b k).fst 0) -
      (M.map (·.fst))⁻¹ *ᵥ (fun k ↦ max (-(b k).fst) 0) := by
  funext i
  simp only [Function.comp_apply, mulVec, fst_sum, Pi.sub_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact fst_mul_of_nonneg (h.2 _ (map_snd_mem_matrixBox M) i k) (b k)

/-- The upper endpoints of `M⁻¹ b`: `(inf M)⁻¹ (sup b)⁺ - (sup M)⁻¹ (sup b)⁻`. -/
theorem IsInversePositive.snd_mulVec_invMatrix (h : IsInversePositive M)
    (b : ι → NonemptyInterval ℝ) :
    (·.snd) ∘ mulVec h.invMatrix b = (M.map (·.fst))⁻¹ *ᵥ (fun k ↦ max (b k).snd 0) -
      (M.map (·.snd))⁻¹ *ᵥ (fun k ↦ max (-(b k).snd) 0) := by
  funext i
  simp only [Function.comp_apply, mulVec, snd_sum, Pi.sub_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact snd_mul_of_nonneg (h.2 _ (map_snd_mem_matrixBox M) i k) (b k)

end InvMatrix

section BarthNuding

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)}

/-- **The Barth–Nuding theorem** ([Neumaier, Theorem 4.5.8][Neumaier1990], (19) there, due to
Barth and Nuding and to Beeck): for an interval M-matrix `A`, `Aᴴ b ⊆ Aᴳ b ⊆ A⁻¹ b`, where
`A⁻¹ = [(sup A)⁻¹, (inf A)⁻¹]` is the interval inverse. (Interval Gauss elimination runs through
for `A`: `ConvexAnalysis.IntervalArith.IsHMatrix.hasTriangularDecomp` with
`ConvexAnalysis.IntervalArith.IsMMatrix.isHMatrix`.) -/
theorem IsMMatrix.hull_le_gaussInv_le (h : IsMMatrix A) (b : Fin n → NonemptyInterval ℝ) :
    hull A b h.isRegular ≤ gaussInv A b ∧
      gaussInv A b ≤ mulVec h.isInversePositive.invMatrix b := by
  refine ⟨h.isHMatrix.hasTriangularDecomp.hull_le b, fun i ↦ NonemptyInterval.le_def.2 ⟨?_, ?_⟩⟩
  · have := h.le_fst_gaussInv b (p := fun k ↦ max (b k).fst 0) (m := fun k ↦ max (-(b k).fst) 0)
      (fun k ↦ le_max_right _ _) (fun k ↦ le_max_right _ _)
      (fun k ↦ (max_zero_sub_max_neg_zero_eq_self (b k).fst).le) i
    rw [← h.isInversePositive.fst_mulVec_invMatrix] at this
    exact this
  · have := h.le_fst_gaussInv (-b) (p := fun k ↦ max (-(b k).snd) 0)
      (m := fun k ↦ max (-(-(b k).snd)) 0) (fun k ↦ le_max_right _ _)
      (fun k ↦ le_max_right _ _) (fun k ↦ by
        simp only [Pi.sub_apply, Function.comp_apply, Pi.neg_apply, NonemptyInterval.fst_neg]
        exact (max_zero_sub_max_neg_zero_eq_self _).le) i
    have e := congrFun (h.isInversePositive.snd_mulVec_invMatrix b) i
    simp only [Pi.sub_apply, Function.comp_apply, gaussInv_neg, Pi.neg_apply,
      NonemptyInterval.fst_neg, neg_neg] at this e
    rw [e]
    linarith

/-- The equality cases of the Barth–Nuding theorem reduce to the extreme points of the
solution set. -/
theorem IsMMatrix.hull_eq_gaussInv_of_isLeast_isGreatest (h : IsMMatrix A)
    {b : Fin n → NonemptyInterval ℝ}
    (hl : IsLeast (solutionSet A b) ((·.fst) ∘ mulVec h.isInversePositive.invMatrix b))
    (hg : IsGreatest (solutionSet A b) ((·.snd) ∘ mulVec h.isInversePositive.invMatrix b)) :
    hull A b h.isRegular = gaussInv A b ∧
      gaussInv A b = mulVec h.isInversePositive.invMatrix b := by
  obtain ⟨h1, h2⟩ := h.hull_le_gaussInv_le b
  have h3 : mulVec h.isInversePositive.invMatrix b ≤ hull A b h.isRegular := fun i ↦
    NonemptyInterval.le_def.2
      ⟨(mem_box.1 (solutionSet_subset_box_hull h.isRegular hl.1) i).1,
        (mem_box.1 (solutionSet_subset_box_hull h.isRegular hg.1) i).2⟩
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm h2 (h3.trans h1)⟩

/-- **Equality in the Barth–Nuding theorem for `b ≥ 0`** ([Neumaier, Theorem 4.5.8]
[Neumaier1990]): `Aᴴ b = Aᴳ b = A⁻¹ b`. -/
theorem IsMMatrix.hull_eq_gaussInv_of_nonneg (h : IsMMatrix A) {b : Fin n → NonemptyInterval ℝ}
    (hb : ∀ i, 0 ≤ (b i).fst) :
    hull A b h.isRegular = gaussInv A b ∧
      gaussInv A b = mulVec h.isInversePositive.invMatrix b := by
  obtain ⟨hl, hg⟩ := h.isInversePositive.isLeast_isGreatest_of_nonneg hb
  refine h.hull_eq_gaussInv_of_isLeast_isGreatest ?_ ?_
  · rw [h.isInversePositive.fst_mulVec_invMatrix]
    convert hl using 1
    rw [show (fun k ↦ max (-(b k).fst) 0) = 0 from funext fun k ↦ max_eq_right
      (by linarith [hb k]), mulVec_zero, sub_zero]
    exact congrArg _ (funext fun k ↦ max_eq_left (hb k))
  · rw [h.isInversePositive.snd_mulVec_invMatrix]
    convert hg using 1
    have hb' : ∀ k, 0 ≤ (b k).snd := fun k ↦ (hb k).trans (b k).fst_le_snd
    rw [show (fun k ↦ max (-(b k).snd) 0) = 0 from funext fun k ↦ max_eq_right
      (by linarith [hb' k]), mulVec_zero, sub_zero]
    exact congrArg _ (funext fun k ↦ max_eq_left (hb' k))

/-- **Equality in the Barth–Nuding theorem for `0 ∈ b`** ([Neumaier, Theorem 4.5.8]
[Neumaier1990]): `Aᴴ b = Aᴳ b = A⁻¹ b`. -/
theorem IsMMatrix.hull_eq_gaussInv_of_zero_mem (h : IsMMatrix A)
    {b : Fin n → NonemptyInterval ℝ} (hb : ∀ i, (0 : ℝ) ∈ b i) :
    hull A b h.isRegular = gaussInv A b ∧
      gaussInv A b = mulVec h.isInversePositive.invMatrix b := by
  obtain ⟨hl, hg⟩ := h.isInversePositive.isLeast_isGreatest_of_zero_mem hb
  refine h.hull_eq_gaussInv_of_isLeast_isGreatest ?_ ?_
  · rw [h.isInversePositive.fst_mulVec_invMatrix]
    convert hl using 1
    rw [show (fun k ↦ max (b k).fst 0) = 0 from funext fun k ↦ max_eq_right (hb k).1,
      mulVec_zero, zero_sub, ← mulVec_neg]
    exact congrArg _ (funext fun k ↦ by
      simp only [Pi.neg_apply, max_eq_left (neg_nonneg.2 (hb k).1), neg_neg, Function.comp_apply])
  · rw [h.isInversePositive.snd_mulVec_invMatrix]
    convert hg using 1
    rw [show (fun k ↦ max (-(b k).snd) 0) = 0 from funext fun k ↦ max_eq_right
      (by linarith [(hb k).2]), mulVec_zero, sub_zero]
    exact congrArg _ (funext fun k ↦ max_eq_left (hb k).2)

/-- **Equality in the Barth–Nuding theorem for `b ≤ 0`** ([Neumaier, Theorem 4.5.8]
[Neumaier1990]): `Aᴴ b = Aᴳ b = A⁻¹ b`. -/
theorem IsMMatrix.hull_eq_gaussInv_of_nonpos (h : IsMMatrix A) {b : Fin n → NonemptyInterval ℝ}
    (hb : ∀ i, (b i).snd ≤ 0) :
    hull A b h.isRegular = gaussInv A b ∧
      gaussInv A b = mulVec h.isInversePositive.invMatrix b := by
  obtain ⟨hl, hg⟩ := h.isInversePositive.isLeast_isGreatest_of_nonpos hb
  have hb' : ∀ k, (b k).fst ≤ 0 := fun k ↦ (b k).fst_le_snd.trans (hb k)
  refine h.hull_eq_gaussInv_of_isLeast_isGreatest ?_ ?_
  · rw [h.isInversePositive.fst_mulVec_invMatrix]
    convert hl using 1
    rw [show (fun k ↦ max (b k).fst 0) = 0 from funext fun k ↦ max_eq_right (hb' k),
      mulVec_zero, zero_sub, ← mulVec_neg]
    exact congrArg _ (funext fun k ↦ by
      simp only [Pi.neg_apply, max_eq_left (neg_nonneg.2 (hb' k)), neg_neg, Function.comp_apply])
  · rw [h.isInversePositive.snd_mulVec_invMatrix]
    convert hg using 1
    rw [show (fun k ↦ max (b k).snd 0) = 0 from funext fun k ↦ max_eq_right (hb k),
      mulVec_zero, zero_sub, ← mulVec_neg]
    exact congrArg _ (funext fun k ↦ by
      simp only [Pi.neg_apply, max_eq_left (neg_nonneg.2 (hb k)), neg_neg, Function.comp_apply])

end BarthNuding

end IntervalArith
end ConvexAnalysis
