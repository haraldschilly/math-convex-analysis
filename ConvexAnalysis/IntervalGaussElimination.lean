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
* `ConvexAnalysis.IntervalArith.div`: the quotient of intervals.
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
* Left out: Lemma 4.5.6 (ii), Examples 4.5.5 and 4.5.9, the preconditioned elimination and the
  results that need Section 4.4 (Theorems 4.5.10 to 4.5.13), and Sections 4.3 and 4.4.
* Mathlib search (December 2026): Mathlib has no interval Gauss elimination and no interval
  matrices. It has block determinant formulas with Schur complements
  (`Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`) and the reduction of a matrix to diagonal
  form by transvections (`Mathlib/LinearAlgebra/Matrix/Transvection.lean`); open pull request
  #43691 adds Gaussian elimination to triangular form with row exchanges, as an existence
  statement. None of these computes the elimination recursively, as the interval case needs.
  optlib and ReasBook have nothing on the topic.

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

/-! ### Interval division -/

section Div

variable {X X' Y Y' : NonemptyInterval ℝ} {x y : ℝ}

open Classical in
/-- The **quotient** `X / Y = {x / y | x ∈ X, y ∈ Y}` of intervals with `0 ∉ Y`, computed as
`X Y⁻¹`; it is `0` if `0 ∈ Y` (a junk value). -/
noncomputable def div (X Y : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  if h : (0 : ℝ) ∈ Y then 0 else mul X (inv Y h)

/-- The quotient for `0 ∉ Y` is the product with the inverse. -/
theorem div_of_notMem (h : (0 : ℝ) ∉ Y) : div X Y = mul X (inv Y h) := by
  simp [div, h]

/-- The **inclusion property** of interval division. -/
theorem div_mem_div (h : (0 : ℝ) ∉ Y) (hx : x ∈ X) (hy : y ∈ Y) : x / y ∈ div X Y := by
  rw [div_of_notMem h, div_eq_mul_inv]
  exact mul_mem_mul hx (inv_mem_inv h hy)

/-- **Division is exact**: every point of `X / Y` is a quotient of points of `X` and `Y`. -/
theorem exists_eq_div_of_mem (h : (0 : ℝ) ∉ Y) {z : ℝ} (hz : z ∈ div X Y) :
    ∃ x ∈ X, ∃ y ∈ Y, z = x / y := by
  rw [div_of_notMem h, ← SetLike.mem_coe, coe_mul, coe_inv] at hz
  obtain ⟨x, hx, w, ⟨y, hy, rfl⟩, rfl⟩ := hz
  exact ⟨x, hx, y, hy, (div_eq_mul_inv x y).symm⟩

/-- **Inclusion isotonicity** of interval division. -/
theorem div_mono (h : (0 : ℝ) ∉ Y') (hX : X ≤ X') (hY : Y ≤ Y') : div X Y ≤ div X' Y' := by
  have h' : (0 : ℝ) ∉ Y := fun h0 ↦ h (IntervalArith.mem_of_le_of_mem hY h0)
  rw [div_of_notMem h, div_of_notMem h']
  exact mul_mono hX (inv_mono h' h hY)

/-- The quotient of thin intervals is thin. -/
theorem div_pure_pure (a c : ℝ) :
    div (.pure a) (.pure c) = .pure (a / c) := by
  by_cases hc : c = 0
  · subst hc
    simp only [div, NonemptyInterval.mem_pure_self, dite_true, div_zero]
    rfl
  · have h : (0 : ℝ) ∉ NonemptyInterval.pure c := fun h0 ↦
      hc ((NonemptyInterval.mem_pure.1 h0).symm)
    refine le_antisymm ?_ ?_
    · rw [div_of_notMem h]
      refine (mul_le_iff).2 fun x hx y hy ↦ ?_
      rw [NonemptyInterval.mem_pure] at hx ⊢
      rw [← SetLike.mem_coe, coe_inv, NonemptyInterval.coe_pure, Set.image_singleton,
        Set.mem_singleton_iff] at hy
      rw [hx, hy, div_eq_mul_inv]
    · refine NonemptyInterval.le_def.2 ?_
      have := div_mem_div h (NonemptyInterval.mem_pure_self a) (NonemptyInterval.mem_pure_self c)
      exact ⟨this.1, this.2⟩

end Div

section Mag

variable {X Y : NonemptyInterval ℝ}

/-- The mignitude is at least `c` if every point has absolute value at least `c`. -/
theorem le_mig_of_forall {Z : NonemptyInterval ℝ} {c : ℝ} (h : ∀ z ∈ Z, c ≤ |z|) :
    c ≤ mig Z := by
  obtain ⟨z, hz, hzZ⟩ := exists_mem_abs_eq_mig Z
  exact hzZ ▸ h z hz

/-- `|X - Y| ≤ |X| + |Y|`. -/
theorem mag_sub_le (X Y : NonemptyInterval ℝ) : mag (X - Y) ≤ mag X + mag Y := by
  refine mag_le_of_forall fun z hz ↦ ?_
  rw [NonemptyInterval.mem_def, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub] at hz
  have h1 := abs_le.1 (abs_le_mag (fst_mem X))
  have h2 := abs_le.1 (abs_le_mag (snd_mem X))
  have h3 := abs_le.1 (abs_le_mag (fst_mem Y))
  have h4 := abs_le.1 (abs_le_mag (snd_mem Y))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `⟨X - Y⟩ ≥ ⟨X⟩ - |Y|`. -/
theorem mig_sub_mag_le (X Y : NonemptyInterval ℝ) : mig X - mag Y ≤ mig (X - Y) := by
  refine le_mig_of_forall fun z hz ↦ ?_
  rw [NonemptyInterval.mem_def, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub] at hz
  have h3 := abs_le.1 (abs_le_mag (fst_mem Y))
  have h4 := abs_le.1 (abs_le_mag (snd_mem Y))
  rw [sub_le_iff_le_add, mig]
  refine max_le (add_nonneg (abs_nonneg _) (mag_nonneg _)) (max_le ?_ ?_)
  · linarith [le_abs_self z]
  · linarith [neg_abs_le z]

/-- `|X Y| ≤ |X| |Y|`. -/
theorem mag_mul_le (X Y : NonemptyInterval ℝ) : mag (mul X Y) ≤ mag X * mag Y := by
  refine mag_le_of_forall fun z hz ↦ ?_
  rw [← SetLike.mem_coe, coe_mul] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  rw [abs_mul]
  exact mul_le_mul (abs_le_mag hx) (abs_le_mag hy) (abs_nonneg _) (mag_nonneg _)

/-- `|X / Y| ≤ |X| / ⟨Y⟩` for `0 ∉ Y`. -/
theorem mag_div_le (h : (0 : ℝ) ∉ Y) : mag (div X Y) ≤ mag X / mig Y := by
  refine mag_le_of_forall fun z hz ↦ ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_div_of_mem h hz
  rw [abs_div]
  have hm := mig_pos h
  exact div_le_div₀ (mag_nonneg _) (abs_le_mag hx) hm (mig_le_abs hy)

/-- `|∑ Fₖ| ≤ ∑ |Fₖ|`. -/
theorem mag_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → NonemptyInterval ℝ) :
    mag (∑ k ∈ s, F k) ≤ ∑ k ∈ s, mag (F k) := by
  refine mag_le_of_forall fun z hz ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_eq_sum_of_mem_sum hz
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ abs_le_mag (hf k hk))

end Mag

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
      refine ⟨Matrix.of fun i k ↦ B i.succ k.succ - B i.succ 0 / B 0 0 * B 0 k.succ,
        fun i k ↦ ?_, mem_box.2 fun i ↦ ?_⟩
      · exact NonemptyInterval.sub_mem_sub _ _ (hB _ _)
          (mul_mem_mul (div_mem_div h0 (hB _ _) (hB _ _)) (hB _ _))
      · have e : (Matrix.of fun i k ↦ B i.succ k.succ - B i.succ 0 / B 0 0 * B 0 k.succ) *ᵥ
            (fun i : Fin n ↦ x i.succ) = fun i : Fin n ↦ (B *ᵥ x) i.succ -
              B i.succ 0 / B 0 0 * (B *ᵥ x) 0 := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.of_apply, sub_mul,
            Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
          field_simp
          ring
        rw [e]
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

/-- Finite sums of intervals are inclusion isotone. -/
theorem sum_mono {ι : Type*} {s : Finset ι} {F G : ι → NonemptyInterval ℝ}
    (h : ∀ k ∈ s, F k ≤ G k) : ∑ k ∈ s, F k ≤ ∑ k ∈ s, G k := by
  rw [NonemptyInterval.le_def, fst_sum, fst_sum, snd_sum, snd_sum]
  exact ⟨Finset.sum_le_sum fun k hk ↦ (NonemptyInterval.le_def.1 (h k hk)).1,
    Finset.sum_le_sum fun k hk ↦ (NonemptyInterval.le_def.1 (h k hk)).2⟩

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

/-- The product of thin intervals is thin. -/
theorem mul_pure_pure (a c : ℝ) : mul (.pure a) (.pure c) = .pure (a * c) := by
  ext <;> simp [mul]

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

section Endpoints

variable {X Y : NonemptyInterval ℝ}

/-- The product of two nonpositive intervals: its lower endpoint. -/
theorem fst_mul_of_nonpos_of_nonpos (hX : X.snd ≤ 0) (hY : Y.snd ≤ 0) :
    (mul X Y).fst = X.snd * Y.snd := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  refine le_antisymm ((min_le_right _ _).trans (min_le_right _ _)) ?_
  change _ ≤ min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd))
  simp only [le_min_iff]
  refine ⟨⟨?_, ?_⟩, ?_, le_rfl⟩ <;> nlinarith

/-- The product of two nonpositive intervals: its upper endpoint. -/
theorem snd_mul_of_nonpos_of_nonpos (hX : X.snd ≤ 0) (hY : Y.snd ≤ 0) :
    (mul X Y).snd = X.fst * Y.fst := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  refine le_antisymm ?_ ((le_max_left _ _).trans (le_max_left _ _))
  change max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd)) ≤ _
  simp only [max_le_iff]
  refine ⟨⟨le_rfl, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The product of a nonpositive and a nonnegative interval: its lower endpoint. -/
theorem fst_mul_of_nonpos_of_nonneg (hX : X.snd ≤ 0) (hY : 0 ≤ Y.fst) :
    (mul X Y).fst = X.fst * Y.snd := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  refine le_antisymm ((min_le_left _ _).trans (min_le_right _ _)) ?_
  change _ ≤ min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd))
  simp only [le_min_iff]
  refine ⟨⟨?_, le_rfl⟩, ?_, ?_⟩ <;> nlinarith

/-- The product of a nonpositive and a nonnegative interval: its upper endpoint. -/
theorem snd_mul_of_nonpos_of_nonneg (hX : X.snd ≤ 0) (hY : 0 ≤ Y.fst) :
    (mul X Y).snd = X.snd * Y.fst := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  refine le_antisymm ?_ ((le_max_left _ _).trans (le_max_right _ _))
  change max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd)) ≤ _
  simp only [max_le_iff]
  refine ⟨⟨?_, ?_⟩, le_rfl, ?_⟩ <;> nlinarith

/-- The product of a nonnegative interval `P` and an interval `Y`: its lower endpoint is
`inf P (inf Y)⁺ - sup P (inf Y)⁻`. -/
theorem fst_mul_of_nonneg (hP : 0 ≤ X.fst) (Y : NonemptyInterval ℝ) :
    (mul X Y).fst = X.fst * max Y.fst 0 - X.snd * max (-Y.fst) 0 := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  change min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd)) = _
  rcases le_total 0 Y.fst with hY | hY
  · have e : X.fst * max Y.fst 0 - X.snd * max (-Y.fst) 0 = X.fst * Y.fst := by
      rw [max_eq_left hY, max_eq_right (by linarith : -Y.fst ≤ 0), mul_zero, sub_zero]
    rw [e]
    refine le_antisymm ((min_le_left _ _).trans (min_le_left _ _)) ?_
    simp only [le_min_iff]
    refine ⟨⟨le_rfl, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · have e : X.fst * max Y.fst 0 - X.snd * max (-Y.fst) 0 = X.snd * Y.fst := by
      rw [max_eq_right hY, max_eq_left (by linarith : 0 ≤ -Y.fst), mul_zero, zero_sub, mul_neg,
        neg_neg]
    rw [e]
    refine le_antisymm ((min_le_right _ _).trans (min_le_left _ _)) ?_
    simp only [le_min_iff]
    refine ⟨⟨?_, ?_⟩, le_rfl, ?_⟩ <;> nlinarith

/-- The product of a nonnegative interval `P` and an interval `Y`: its upper endpoint is
`sup P (sup Y)⁺ - inf P (sup Y)⁻`. -/
theorem snd_mul_of_nonneg (hP : 0 ≤ X.fst) (Y : NonemptyInterval ℝ) :
    (mul X Y).snd = X.snd * max Y.snd 0 - X.fst * max (-Y.snd) 0 := by
  have h1 := X.fst_le_snd
  have h2 := Y.fst_le_snd
  change max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd)) = _
  rcases le_total 0 Y.snd with hY | hY
  · have e : X.snd * max Y.snd 0 - X.fst * max (-Y.snd) 0 = X.snd * Y.snd := by
      rw [max_eq_left hY, max_eq_right (by linarith : -Y.snd ≤ 0), mul_zero, sub_zero]
    rw [e]
    refine le_antisymm ?_ ((le_max_right _ _).trans (le_max_right _ _))
    simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, le_rfl⟩ <;> nlinarith
  · have e : X.snd * max Y.snd 0 - X.fst * max (-Y.snd) 0 = X.fst * Y.snd := by
      rw [max_eq_right hY, max_eq_left (by linarith : 0 ≤ -Y.snd), mul_zero, zero_sub, mul_neg,
        neg_neg]
    rw [e]
    refine le_antisymm ?_ ((le_max_right _ _).trans (le_max_left _ _))
    simp only [max_le_iff]
    refine ⟨⟨?_, le_rfl⟩, ?_, ?_⟩ <;> nlinarith

/-- The quotient of a nonpositive by a positive interval: its lower endpoint. -/
theorem fst_div_of_nonpos_of_pos (hX : X.snd ≤ 0) (hY : 0 < Y.fst) :
    (div X Y).fst = X.fst / Y.fst := by
  have h : (0 : ℝ) ∉ Y := fun h ↦ (h.1.trans_lt hY).false
  rw [div_of_notMem h, fst_mul_of_nonpos_of_nonneg hX (inv_nonneg.2 (hY.le.trans Y.fst_le_snd)),
    div_eq_mul_inv]
  rfl

/-- The quotient of a nonpositive by a positive interval: its upper endpoint. -/
theorem snd_div_of_nonpos_of_pos (hX : X.snd ≤ 0) (hY : 0 < Y.fst) :
    (div X Y).snd = X.snd / Y.snd := by
  have h : (0 : ℝ) ∉ Y := fun h ↦ (h.1.trans_lt hY).false
  rw [div_of_notMem h, snd_mul_of_nonpos_of_nonneg hX (inv_nonneg.2 (hY.le.trans Y.fst_le_snd)),
    div_eq_mul_inv]
  rfl

/-- `X (-Y) = -(X Y)`. -/
theorem mul_neg_right (X Y : NonemptyInterval ℝ) : mul X (-Y) = -mul X Y := by
  refine le_antisymm (mul_le_iff.2 fun x hx y hy ↦ ?_) (neg_le_iff.2 fun z hz ↦ ?_)
  · have : -y ∈ Y := by
      rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg] at hy
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := mul_mem_mul hx this
    rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rw [← SetLike.mem_coe, coe_mul] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have : -y ∈ -Y := by
      rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [← mul_neg]
    exact mul_mem_mul hx this

/-- `(-X) Y = -(X Y)`. -/
theorem mul_neg_left (X Y : NonemptyInterval ℝ) : mul (-X) Y = -mul X Y := by
  refine le_antisymm (mul_le_iff.2 fun x hx y hy ↦ ?_) (neg_le_iff.2 fun z hz ↦ ?_)
  · have : -x ∈ X := by
      rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg] at hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := mul_mem_mul this hy
    rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rw [← SetLike.mem_coe, coe_mul] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have : -x ∈ -X := by
      rw [NonemptyInterval.mem_def, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [← neg_mul]
    exact mul_mem_mul this hy

/-- `(-X) / Y = -(X / Y)`. -/
theorem div_neg_left (X Y : NonemptyInterval ℝ) : div (-X) Y = -div X Y := by
  by_cases h : (0 : ℝ) ∈ Y
  · simp [div, h]
  · rw [div_of_notMem h, div_of_notMem h, mul_neg_left]

end Endpoints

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

/-- **The Schur complement of an interval M-matrix** ([Neumaier, Lemma 4.5.6 (iii)]
[Neumaier1990]): its lower endpoint matrix is the Schur complement of `inf A`. -/
theorem IsMMatrix.schur_map_fst {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (h : IsMMatrix A) :
    (schur A).map (·.fst) = ConvexAnalysis.schur (A.map (·.fst)) := by
  have hα : 0 < (A 0 0).fst := by simpa using h.1.diag_pos 0
  ext i k
  have ha' : (A i.succ 0).snd ≤ 0 := h.2 _ _ (Fin.succ_ne_zero i)
  have ha : (A 0 k.succ).snd ≤ 0 := h.2 _ _ (Fin.succ_ne_zero k).symm
  have hd : (div (A i.succ 0) (A 0 0)).snd ≤ 0 := by
    rw [snd_div_of_nonpos_of_pos ha' hα]
    exact div_nonpos_of_nonpos_of_nonneg ha' (hα.le.trans (A 0 0).fst_le_snd)
  simp only [Matrix.map_apply, schur, ConvexAnalysis.schur, Matrix.of_apply,
    NonemptyInterval.fst_sub, snd_mul_of_nonpos_of_nonpos hd ha,
    fst_div_of_nonpos_of_pos ha' hα]

/-- **The Schur complement of an interval M-matrix** ([Neumaier, Lemma 4.5.6 (iii)]
[Neumaier1990]): its upper endpoint matrix is the Schur complement of `sup A`. -/
theorem IsMMatrix.schur_map_snd {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (h : IsMMatrix A) :
    (schur A).map (·.snd) = ConvexAnalysis.schur (A.map (·.snd)) := by
  have hα : 0 < (A 0 0).fst := by simpa using h.1.diag_pos 0
  ext i k
  have ha' : (A i.succ 0).snd ≤ 0 := h.2 _ _ (Fin.succ_ne_zero i)
  have ha : (A 0 k.succ).snd ≤ 0 := h.2 _ _ (Fin.succ_ne_zero k).symm
  have hd : (div (A i.succ 0) (A 0 0)).snd ≤ 0 := by
    rw [snd_div_of_nonpos_of_pos ha' hα]
    exact div_nonpos_of_nonpos_of_nonneg ha' (hα.le.trans (A 0 0).fst_le_snd)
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
Barth and Nuding and to Beeck): for an interval M-matrix `A`, interval Gauss elimination runs
through and `Aᴴ b ⊆ Aᴳ b ⊆ A⁻¹ b`, where `A⁻¹ = [(sup A)⁻¹, (inf A)⁻¹]` is the interval
inverse. -/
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
