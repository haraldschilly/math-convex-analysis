/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.MMatrices

/-!
# Preconditioning and Krawczyk's method for linear interval equations

This file formalizes [Neumaier, Sections 4.1 and 4.2][Neumaier1990] on top of
`ConvexAnalysis.IntervalLinearSystems` and `ConvexAnalysis.MMatrices`. An interval matrix `M` is
**strongly regular** if its midpoint `Ǎ` is invertible and the preconditioned matrix `Ǎ⁻¹ M` is
regular. Strongly regular matrices are exactly those that preconditioning with real matrices on
both sides turns into H-matrices; for them the hull `Mᴴ b` is enclosed by the hull of a
preconditioned system, by explicit bounds, and by the limit of Krawczyk's iteration
`zˡ⁺¹ = (C b - (C M - I) zˡ) ∩ zˡ`, whose radius overestimates that of the hull by at most the
factor `(1 + β) / (1 - β)` when `‖C M - I‖ᵤ ≤ β < 1`.

## Main definitions

* `ConvexAnalysis.IntervalArith.IsStronglyRegular M`: `Ǎ` is invertible and `Ǎ⁻¹ M` is regular.
* `ConvexAnalysis.IntervalArith.krawczykStep`, `ConvexAnalysis.IntervalArith.krawczykIter`:
  **Krawczyk's iteration** for `M x = b` with a real preconditioner `C`
  ([Neumaier, Section 4.2][Neumaier1990], (5) there), with the intersection
  `ConvexAnalysis.IntervalArith.inter` of intervals;
  `ConvexAnalysis.IntervalArith.krawczykLimit`: the limit (intersection) of the nested iterates.

## Main statements

* `ConvexAnalysis.IntervalArith.isStronglyRegular_iff_exists`,
  `ConvexAnalysis.IntervalArith.isStronglyRegular_iff_exists_matrixScaledNorm`,
  `ConvexAnalysis.IntervalArith.isStronglyRegular_iff_isHMatrix`,
  `ConvexAnalysis.IntervalArith.isStronglyRegular_transpose_iff`: **characterizations of strong
  regularity** ([Neumaier, Proposition 4.1.1][Neumaier1990]): `|Ǎ⁻¹| rad M u < u` for some
  `u > 0` (the `u`-form of `ρ(|Ǎ⁻¹| rad M) < 1`), `‖Ǎ⁻¹ M - I‖ᵤ < 1` for some `u > 0`, `Ǎ⁻¹ M` an
  H-matrix, `Mᵀ` strongly regular.
* `ConvexAnalysis.IntervalArith.IsHMatrix.isStronglyRegular_of_matMul_matMul`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.exists_mem_solutionSet_matMul_matMul`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.hull_le_mulVec_hull`: **preconditioning on both sides**
  ([Neumaier, Theorem 4.1.2][Neumaier1990]): if `C M C'` is an H-matrix, `M` is strongly regular,
  `Σ(M, b) ⊆ C' Σ(C M C', C b)` and `Mᴴ b ⊆ C' (C M C')ᴴ (C b)`; with Corollary 4.1.3
  (`ConvexAnalysis.IntervalArith.IsStronglyRegular.mono`,
  `ConvexAnalysis.IntervalArith.IsStronglyRegular.isRegular`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.isStronglyRegular`).
* `ConvexAnalysis.IntervalArith.hull_le_hull_matMul`,
  `ConvexAnalysis.IntervalArith.hull_eq_hull_matMul_of_isMMatrix`: `Mᴴ b ⊆ (C M)ᴴ (C b)`, with
  equality for `C ≥ 0` and `C M` an M-matrix ([Neumaier, Theorem 4.1.5][Neumaier1990]), and
  Corollary 4.1.6 (`ConvexAnalysis.IntervalArith.IsInversePositive.hull_eq_hull_matMul`,
  `ConvexAnalysis.IntervalArith.IsMMatrix.hull_eq_hull_matMul_inv`).
* `ConvexAnalysis.IntervalArith.IsRegular.isStronglyRegular_of_inv_nonneg`,
  `ConvexAnalysis.IntervalArith.IsRegular.isHMatrix_of_isMMatrix_mid`
  ([Neumaier, Proposition 4.1.7][Neumaier1990]) and
  `ConvexAnalysis.IntervalArith.not_isStronglyRegular_example_4_1_8`: a regular matrix that is
  not strongly regular ([Neumaier, Example 4.1.8][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.IsHMatrix.mag_hull_le_of_matMul_matMul`,
  `ConvexAnalysis.IntervalArith.hull_le_symmInterval_of_matMul_matMul`: bounds for the hull
  ([Neumaier, Proposition 4.1.9][Neumaier1990]);
  `ConvexAnalysis.IntervalArith.IsStronglyRegular.mag_hull_le` and
  `ConvexAnalysis.IntervalArith.IsStronglyRegular.inv_mulVec_le`: the **midpoint inverse is the
  optimal preconditioner** for the bound (6) ([Neumaier, Theorem 4.1.10][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.abs_inv_sub_le_of_matrixScaledNorm_le`: an enclosure of the
  inverses ([Neumaier, Theorem 4.1.11][Neumaier1990]);
  `ConvexAnalysis.IntervalArith.IsStronglyRegular.abs_inv_mulVec_le_of_le`,
  `ConvexAnalysis.IntervalArith.IsStronglyRegular.inv_one_sub_le_of_le`: **Krawczyk's monotonicity
  theorem** ([Neumaier, Theorem 4.1.12][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.hull_le_add_hull_sub`,
  `ConvexAnalysis.IntervalArith.hull_le_add_symmInterval`: the residual enclosures of
  [Neumaier, Lemma 4.2.1][Neumaier1990] and (3) of Section 4.2.
* `ConvexAnalysis.IntervalArith.hull_le_krawczykIter`: every iterate of Krawczyk's iteration
  encloses the hull ([Neumaier, Section 4.2][Neumaier1990], (6) there); the iterates are nested
  and their endpoints converge to those of the limit
  (`ConvexAnalysis.IntervalArith.tendsto_fst_krawczykIter`).
* `ConvexAnalysis.IntervalArith.scaledNorm_rad_krawczykLimit`: the **radius bound**
  `‖rad Mᴴ b‖ᵤ ≤ ‖rad z‖ᵤ ≤ (1 + β) / (1 - β) ‖rad Mᴴ b‖ᵤ` for the limit `z`
  ([Neumaier, Theorem 4.2.4][Neumaier1990]), and the same for the preconditioned hull
  (`ConvexAnalysis.IntervalArith.scaledNorm_rad_hull_matMul`,
  [Neumaier, Corollary 4.2.5][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.krawczykLimit_le_of_isMMatrix`,
  `ConvexAnalysis.IntervalArith.IsStronglyRegular.krawczykLimit_le_krawczykInverse`,
  `ConvexAnalysis.IntervalArith.IsStronglyRegular.krawczykLimit_eq_krawczykInverse_iff`,
  `ConvexAnalysis.IntervalArith.IsStronglyRegular.scaledNorm_rad_krawczykInverse`: for `C = Ǎ⁻¹`
  the limit lies in the **preconditioned Krawczyk inverse** `(C M)ᴷ (C b)`, with equality iff
  `(C M)ᴷ (C b) ⊆ x`, and its radius obeys the same bound ([Neumaier, Theorem 4.2.6][Neumaier1990];
  (16') of Section 4.2 for general `C`).

## Implementation notes

* Spectral-radius conditions `ρ(P) < 1` for `P ≥ 0` are stated as `P u < u` for some `u > 0`, or
  as the M-matrix property of `I - P` (`ConvexAnalysis.isMMatrix_one_sub_iff`), as in
  `ConvexAnalysis.MMatrices`; Perron–Frobenius theory is not in Mathlib. Neumaier's uses of
  `ρ(X Y) = ρ(Y X)` and of monotonicity of `ρ` become
  `ConvexAnalysis.IsMMatrix.one_sub_mul_comm` and `ConvexAnalysis.IsMMatrix.one_sub_of_le`.
* Neumaier defines strong regularity as regularity of `Ǎ⁻¹ M`, which presupposes an invertible
  midpoint; `ConvexAnalysis.IntervalArith.IsStronglyRegular` makes that explicit.
* Interval vector intersections can be empty; `ConvexAnalysis.IntervalArith.inter X Y` returns
  `Y` when `X ∩ Y = ∅`. Krawczyk's iteration is only used for initial enclosures `x ⊇ Mᴴ b`,
  where all intersections contain the hull, so the convention never applies.
* The proof of Theorem 4.2.4 avoids Neumaier's distance `q` (Section 3.3): the excess of an
  enclosure over the hull is bounded directly. The proof of Theorem 4.2.6 uses the fixed point
  inclusion `z ⊆ C b - (C M - I) z` of the limit instead of a second iteration; it gives (16')
  for every `C` with `ρ(|C M - I|) < 1`.
* Hypotheses `IntervalArith.IsRegular M` that follow from the other hypotheses (as in Theorem
  4.2.4) are kept as arguments, since `ConvexAnalysis.IntervalArith.hull` takes a regularity
  proof.
* Left out: the numbers of Example 4.1.4 (`verify/NonVacuity.lean` applies Corollary 4.1.6 to
  the matrix of that example instead), the 3 × 3 matrix of Example 4.1.8 (its regularity is Example 3.4.6, not formalized in
  `ConvexAnalysis.IntervalLinearSystems`), the residual Krawczyk iteration, the quadratic
  approximation property and Example 4.2.7 of Section 4.2.
* Mathlib search (December 2026): Mathlib has no interval matrices, no preconditioning of interval
  systems and no Krawczyk method, and no open pull request on them (search terms "interval
  matrix", "Krawczyk", "preconditioning", "strongly regular", "interval arithmetic"). optlib and
  ReasBook have nothing on the topic.

## References

* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Sections 4.1 and 4.2.

## Tags

interval matrix, strongly regular, preconditioning, H-matrix, Krawczyk iteration, interval hull,
overestimation
-/

@[expose] public section

open Set Matrix Filter Topology

namespace ConvexAnalysis

/-! ### Nonnegative matrices and `ρ(P) < 1` -/

section Nonneg

variable {n : Type*} [Fintype n] [DecidableEq n] {P Q X Y : Matrix n n ℝ}

/-- For a nonnegative `P`, `I - P` is an M-matrix iff `x ≥ 0`, `x ≤ P x` imply `x = 0`; both are
forms of `ρ(P) < 1` ([Neumaier, Corollary 3.2.3][Neumaier1990]). -/
theorem isMMatrix_one_sub_iff_forall (hP : ∀ i k, 0 ≤ P i k) :
    IsMMatrix (1 - P) ↔ ∀ x : n → ℝ, 0 ≤ x → x ≤ P *ᵥ x → x = 0 := by
  have hZ : IsZMatrix (1 - P) := fun i k hik ↦ by
    simpa [Matrix.one_apply_ne hik] using hP i k
  rw [hZ.isMMatrix_iff_forall_eq_zero]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  rw [sub_mulVec, one_mulVec, sub_nonpos]

/-- `ρ(P) < 1` in the form of `ConvexAnalysis.isMMatrix_one_sub_iff_forall`, with absolute values:
`|x| ≤ P |x|` only for `x = 0`. -/
theorem isMMatrix_one_sub_iff_forall_abs (hP : ∀ i k, 0 ≤ P i k) :
    IsMMatrix (1 - P) ↔ ∀ x : n → ℝ, |x| ≤ P *ᵥ |x| → x = 0 := by
  rw [isMMatrix_one_sub_iff_forall hP]
  constructor
  · intro h x hx
    have h0 := h |x| (abs_nonneg x) hx
    exact funext fun i ↦ abs_eq_zero.1 (congrFun h0 i)
  · intro h x hx0 hx
    rw [← abs_of_nonneg hx0] at hx ⊢
    rw [h x hx, abs_zero]

/-- `ρ(P) < 1` is inherited by smaller nonnegative matrices. -/
theorem IsMMatrix.one_sub_of_le (h : IsMMatrix (1 - Q)) (hP : ∀ i k, 0 ≤ P i k)
    (hPQ : ∀ i k, P i k ≤ Q i k) : IsMMatrix (1 - P) := by
  have hQ : ∀ i k, 0 ≤ Q i k := fun i k ↦ (hP i k).trans (hPQ i k)
  rw [isMMatrix_one_sub_iff_forall hQ] at h
  rw [isMMatrix_one_sub_iff_forall hP]
  exact fun x hx hxP ↦ h x hx (hxP.trans (mulVec_le_mulVec_of_le hPQ hx))

/-- `ρ(X Y) = ρ(Y X)` for nonnegative `X`, `Y`, in the form `ρ(X Y) < 1 → ρ(Y X) < 1`
([Neumaier, Section 3.2][Neumaier1990], (9) there). -/
theorem IsMMatrix.one_sub_mul_comm (hX : ∀ i k, 0 ≤ X i k) (hY : ∀ i k, 0 ≤ Y i k)
    (h : IsMMatrix (1 - X * Y)) : IsMMatrix (1 - Y * X) := by
  rw [isMMatrix_one_sub_iff_forall (mul_nonneg_of_nonneg hX hY)] at h
  rw [isMMatrix_one_sub_iff_forall (mul_nonneg_of_nonneg hY hX)]
  intro y hy hyY
  have hx : X *ᵥ y = 0 := h (X *ᵥ y) (mulVec_nonneg hX hy) (by
    rw [mulVec_mulVec]
    have := mulVec_le_mulVec_of_nonneg hX hyY
    rwa [mulVec_mulVec, ← Matrix.mul_assoc] at this)
  refine le_antisymm ?_ hy
  rw [← mulVec_mulVec, hx, mulVec_zero] at hyY
  exact hyY

/-- `ρ(Pᵀ) = ρ(P)`, in the form `ρ(P) < 1 → ρ(Pᵀ) < 1`. -/
theorem IsMMatrix.one_sub_transpose (h : IsMMatrix (1 - P)) : IsMMatrix (1 - Pᵀ) := by
  simpa [Matrix.transpose_sub] using h.transpose

omit [Fintype n] [DecidableEq n] in
/-- `|X Y| ≤ |X| |Y|` entrywise. -/
theorem abs_mul_apply_le {m p : Type*} [Fintype m] (X : Matrix n m ℝ) (Y : Matrix m p ℝ)
    (i : n) (k : p) : |(X * Y) i k| ≤ (X.map abs * Y.map abs) i k := by
  simp only [Matrix.mul_apply, Matrix.map_apply, ← abs_mul]
  exact Finset.abs_sum_le_sum_abs _ _

omit [Fintype n] [DecidableEq n] in
/-- Products of nonnegative matrices are monotone in each factor. -/
theorem mul_apply_le_mul_apply {m p : Type*} [Fintype m] {X X' : Matrix n m ℝ}
    {Y Y' : Matrix m p ℝ} (hX : ∀ i k, 0 ≤ X i k) (hY : ∀ i k, 0 ≤ Y i k)
    (hXX : ∀ i k, X i k ≤ X' i k) (hYY : ∀ i k, Y i k ≤ Y' i k) (i : n) (k : p) :
    (X * Y) i k ≤ (X' * Y') i k := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul (hXX i j) (hYY j k) (hY j k)
    ((hX i j).trans (hXX i j))

omit [Fintype n] [DecidableEq n] in
/-- Products with a nonnegative left factor are monotone in the right factor. -/
theorem mul_apply_le_mul_apply_of_nonneg {m p : Type*} [Fintype m] {X : Matrix n m ℝ}
    {Y Y' : Matrix m p ℝ} (hX : ∀ i k, 0 ≤ X i k) (hYY : ∀ i k, Y i k ≤ Y' i k) (i : n)
    (k : p) : (X * Y) i k ≤ (X * Y') i k := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hYY j k) (hX i j)

omit [Fintype n] [DecidableEq n] in
/-- Products with a nonnegative right factor are monotone in the left factor. -/
theorem mul_apply_le_mul_apply_of_nonneg_right {m p : Type*} [Fintype m] {X X' : Matrix n m ℝ}
    {Y : Matrix m p ℝ} (hY : ∀ i k, 0 ≤ Y i k) (hXX : ∀ i k, X i k ≤ X' i k) (i : n)
    (k : p) : (X * Y) i k ≤ (X' * Y) i k := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hXX i j) (hY j k)

end Nonneg

namespace IntervalArith

/-! ### Thin identity matrices -/

section One

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n (NonemptyInterval ℝ)}

/-- The product of an interval with `1`. -/
@[simp]
theorem mul_one_right (X : NonemptyInterval ℝ) : mul X 1 = X := by
  ext <;> simp [mul, X.fst_le_snd]

/-- The product of `1` with an interval. -/
@[simp]
theorem mul_one_left (X : NonemptyInterval ℝ) : mul 1 X = X := by
  ext <;> simp [mul, X.fst_le_snd]

/-- The product of an interval with `0`. -/
@[simp]
theorem mul_zero_right (X : NonemptyInterval ℝ) : mul X 0 = 0 := by
  ext <;> simp [mul]

/-- The product of `0` with an interval. -/
@[simp]
theorem mul_zero_left (X : NonemptyInterval ℝ) : mul 0 X = 0 := by
  ext <;> simp [mul]

/-- Multiplying by the thin identity on the right does nothing. -/
theorem matMul_map_pure_one (M : Matrix n n (NonemptyInterval ℝ)) :
    matMul M ((1 : Matrix n n ℝ).map .pure) = M := by
  ext1 i k
  simp only [matMul, Matrix.of_apply, Matrix.map_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- Multiplying by the thin identity on the left does nothing. -/
theorem one_map_pure_matMul (M : Matrix n n (NonemptyInterval ℝ)) :
    matMul ((1 : Matrix n n ℝ).map .pure) M = M := by
  ext1 i k
  simp only [matMul, Matrix.of_apply, Matrix.map_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
  simp

/-- The thin identity matrix times an interval vector. -/
theorem mulVec_one_map_pure (X : n → NonemptyInterval ℝ) :
    mulVec ((1 : Matrix n n ℝ).map .pure) X = X := by
  ext1 i
  simp only [mulVec, Matrix.map_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
  simp

omit [Fintype n] in
/-- The comparison matrix of the identity is the identity. -/
@[simp]
theorem comparison_one : comparison (1 : Matrix n n (NonemptyInterval ℝ)) = 1 := by
  ext i k
  rcases eq_or_ne i k with rfl | hik
  · rw [comparison_apply_self, Matrix.one_apply_eq, Matrix.one_apply_eq,
      ← NonemptyInterval.pure_one, mig_pure, abs_one]
  · rw [comparison_apply_of_ne _ hik, Matrix.one_apply_ne hik, Matrix.one_apply_ne hik,
      show (0 : NonemptyInterval ℝ) = .pure 0 from rfl, mag_pure, abs_zero, neg_zero]

/-- The identity is an H-matrix. -/
theorem isHMatrix_one : IsHMatrix (1 : Matrix n n (NonemptyInterval ℝ)) :=
  ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ by simp⟩

end One

/-! ### Strongly regular interval matrices -/

section StronglyRegular

variable {n : Type*} [Fintype n] [DecidableEq n] {M N : Matrix n n (NonemptyInterval ℝ)}
  {b : n → NonemptyInterval ℝ} {C C' : Matrix n n ℝ}

/-- An interval matrix is **strongly regular** ([Neumaier, Section 4.1][Neumaier1990]) if its
midpoint matrix `Ǎ` is invertible and the matrix `Ǎ⁻¹ M`, preconditioned with the midpoint inverse,
is regular. -/
def IsStronglyRegular (M : Matrix n n (NonemptyInterval ℝ)) : Prop :=
  IsUnit (M.map mid) ∧ IntervalArith.IsRegular (matMul ((M.map mid)⁻¹.map .pure) M)

omit [DecidableEq n] in
/-- Regularity of a preconditioned matrix `C M` by Oettli–Prager: `|C Ǎ x| ≤ |C| rad M |x|` only
for `x = 0` ([Neumaier, Corollary 3.4.5][Neumaier1990]). -/
theorem isRegular_matMul_map_pure_iff (C : Matrix n n ℝ) :
    IntervalArith.IsRegular (matMul (C.map .pure) M) ↔
      ∀ x : n → ℝ, |(C * M.map mid) *ᵥ x| ≤ (C.map abs * M.map rad) *ᵥ |x| → x = 0 := by
  rw [isRegular_iff_abs_mulVec_le, map_mid_matMul_map_pure_left, map_rad_matMul_map_pure_left]

/-- The midpoint of the preconditioned matrix `Ǎ⁻¹ M` is the identity. -/
theorem map_mid_matMul_inv (h : IsUnit (M.map mid)) :
    (matMul ((M.map mid)⁻¹.map .pure) M).map mid = 1 := by
  rw [map_mid_matMul_map_pure_left, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 h)]

/-- The radius of the preconditioned matrix `Ǎ⁻¹ M` is `|Ǎ⁻¹| rad M`. -/
theorem map_rad_matMul_inv (M : Matrix n n (NonemptyInterval ℝ)) :
    (matMul ((M.map mid)⁻¹.map .pure) M).map rad = (M.map mid)⁻¹.map abs * M.map rad :=
  map_rad_matMul_map_pure_left _ _

/-- **Strong regularity in Oettli–Prager form**: `M` is strongly regular iff `Ǎ` is invertible and
`|x| ≤ |Ǎ⁻¹| rad M |x|` only for `x = 0`. -/
theorem isStronglyRegular_iff_forall :
    IsStronglyRegular M ↔ IsUnit (M.map mid) ∧
      ∀ x : n → ℝ, |x| ≤ ((M.map mid)⁻¹.map abs * M.map rad) *ᵥ |x| → x = 0 := by
  refine and_congr_right fun h ↦ ?_
  rw [isRegular_matMul_map_pure_iff, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 h)]
  simp

/-- `|Ǎ⁻¹| rad M` is nonnegative. -/
theorem inv_abs_mul_rad_nonneg (M : Matrix n n (NonemptyInterval ℝ)) (i k : n) :
    0 ≤ ((M.map mid)⁻¹.map abs * M.map rad) i k :=
  mul_nonneg_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ rad_nonneg _) i k

/-- Strong regularity as an M-matrix condition: `I - |Ǎ⁻¹| rad M` is an M-matrix, the form
`ρ(|Ǎ⁻¹| rad M) < 1` of [Neumaier, Proposition 4.1.1 (iv)][Neumaier1990] without the spectral
radius. -/
theorem isStronglyRegular_iff_isMMatrix :
    IsStronglyRegular M ↔ IsUnit (M.map mid) ∧
      ConvexAnalysis.IsMMatrix (1 - (M.map mid)⁻¹.map abs * M.map rad) := by
  rw [isStronglyRegular_iff_forall, isMMatrix_one_sub_iff_forall_abs (inv_abs_mul_rad_nonneg M)]

/-- **Characterization of strong regularity** ([Neumaier, Proposition 4.1.1][Neumaier1990],
(i) ⇔ (iv), in `u`-form): `M` is strongly regular iff `Ǎ` is invertible and
`|Ǎ⁻¹| rad M u < u` for some `u > 0`. Neumaier writes the second condition as
`ρ(|Ǎ⁻¹| rad M) < 1`; for nonnegative matrices the two are equivalent by Perron–Frobenius theory
([Neumaier, Corollary 3.2.3][Neumaier1990]), which Mathlib does not have. -/
theorem isStronglyRegular_iff_exists :
    IsStronglyRegular M ↔ IsUnit (M.map mid) ∧ ∃ u : n → ℝ, (∀ i, 0 < u i) ∧
      ∀ i, (((M.map mid)⁻¹.map abs * M.map rad) *ᵥ u) i < u i := by
  rw [isStronglyRegular_iff_isMMatrix, isMMatrix_one_sub_iff (inv_abs_mul_rad_nonneg M)]

/-- **Characterization of strong regularity** ([Neumaier, Proposition 4.1.1][Neumaier1990],
(i) ⇔ (vi)): `M` is strongly regular iff `Ǎ` is invertible and `Ǎ⁻¹ M` is an H-matrix. -/
theorem isStronglyRegular_iff_isHMatrix :
    IsStronglyRegular M ↔ IsUnit (M.map mid) ∧
      IsHMatrix (matMul ((M.map mid)⁻¹.map .pure) M) := by
  rw [isStronglyRegular_iff_exists]
  refine and_congr_right fun h ↦ ?_
  rw [isHMatrix_iff_mid, map_mid_matMul_inv h, map_rad_matMul_inv, map_pure_one, comparison_one,
    inv_one, Matrix.one_mul]
  exact ⟨fun h ↦ ⟨isHMatrix_one, h⟩, fun h ↦ h.2⟩

omit [DecidableEq n] in
/-- The scaled norm is `< 1` iff `|xᵢ| < uᵢ` for all `i`. -/
theorem scaledNorm_lt_one_iff {u x : n → ℝ} (hu : ∀ i, 0 < u i) :
    scaledNorm u x < 1 ↔ ∀ i, |x i| < u i := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [scaledNorm]
  · rw [scaledNorm, Finite.ciSup_lt_iff]
    exact forall_congr' fun i ↦ div_lt_one (hu i)

omit [Fintype n] in
/-- For an interval matrix `B` with midpoint `I`, `|B - I| = rad B`. -/
theorem map_mag_sub_one_of_map_mid_eq_one {B : Matrix n n (NonemptyInterval ℝ)}
    (hB : B.map mid = 1) : (B - 1).map mag = B.map rad := by
  ext i k
  have h := congrFun (congrFun hB i) k
  rw [Matrix.map_apply] at h
  rw [Matrix.map_apply, Matrix.map_apply, mag_eq_abs_mid_add_rad, ← map_pure_one,
    Matrix.sub_apply, Matrix.map_apply, mid_sub, rad_sub, mid_pure, rad_pure, h, sub_self,
    abs_zero, zero_add, add_zero]

/-- **Characterization of strong regularity** ([Neumaier, Proposition 4.1.1][Neumaier1990],
(i) ⇔ (v)): `M` is strongly regular iff `Ǎ` is invertible and `‖Ǎ⁻¹ M - I‖ᵤ < 1` for some
`u > 0` (Neumaier writes `‖I - Ǎ⁻¹ M‖ᵤ`; `|I - B| = |B - I|`). -/
theorem isStronglyRegular_iff_exists_matrixScaledNorm :
    IsStronglyRegular M ↔ IsUnit (M.map mid) ∧ ∃ u : n → ℝ, (∀ i, 0 < u i) ∧
      matrixScaledNorm u (matMul ((M.map mid)⁻¹.map .pure) M - 1) < 1 := by
  rw [isStronglyRegular_iff_exists]
  refine and_congr_right fun h ↦ exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  rw [matrixScaledNorm, map_mag_sub_one_of_map_mid_eq_one (map_mid_matMul_inv h),
    map_rad_matMul_inv, scaledNorm_lt_one_iff hu]
  refine forall_congr' fun i ↦ ?_
  rw [abs_of_nonneg (mulVec_nonneg (inv_abs_mul_rad_nonneg M) (fun k ↦ (hu k).le) i)]

/-- One direction of [Neumaier, Proposition 4.1.1][Neumaier1990], (i) ⇔ (ii): if `M` is strongly
regular, so is `Mᵀ`. -/
theorem IsStronglyRegular.transpose (h : IsStronglyRegular M) : IsStronglyRegular Mᵀ := by
  rw [isStronglyRegular_iff_isMMatrix] at h ⊢
  obtain ⟨hu, hM⟩ := h
  have hmid : Mᵀ.map mid = (M.map mid)ᵀ := Matrix.transpose_map
  refine ⟨by rw [hmid]; exact (Matrix.isUnit_transpose _).2 hu, ?_⟩
  set X := (M.map mid)⁻¹.map abs
  set R := M.map rad
  have hX : ∀ i k, 0 ≤ X i k := fun _ _ ↦ abs_nonneg _
  have hR : ∀ i k, 0 ≤ R i k := fun _ _ ↦ rad_nonneg _
  have e : (Mᵀ.map mid)⁻¹.map abs * Mᵀ.map rad = (R * X)ᵀ := by
    simp only [X, R, Matrix.transpose_mul, ← Matrix.transpose_map, Matrix.transpose_nonsing_inv]
  rw [e]
  exact (hM.one_sub_mul_comm hX hR).one_sub_transpose

/-- **Characterization of strong regularity** ([Neumaier, Proposition 4.1.1][Neumaier1990],
(i) ⇔ (ii)): `M` is strongly regular iff `Mᵀ` is. -/
theorem isStronglyRegular_transpose_iff : IsStronglyRegular Mᵀ ↔ IsStronglyRegular M :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩

/-- Strongly regular matrices are regular ([Neumaier, Corollary 4.1.3 (i)][Neumaier1990]). -/
theorem IsStronglyRegular.isRegular (h : IsStronglyRegular M) : IntervalArith.IsRegular M :=
  h.2.of_matMul_map_pure

/-! ### Preconditioning on both sides -/

omit [DecidableEq n] in
/-- The midpoint of `C M C'` is `C Ǎ C'`. -/
theorem map_mid_matMul_matMul (C C' : Matrix n n ℝ) (M : Matrix n n (NonemptyInterval ℝ)) :
    (matMul (matMul (C.map .pure) M) (C'.map .pure)).map mid = C * M.map mid * C' := by
  rw [map_mid_matMul_map_pure_right, map_mid_matMul_map_pure_left]

omit [DecidableEq n] in
/-- The radius of `C M C'` is `|C| rad M |C'|` ([Neumaier, Theorem 4.1.2][Neumaier1990], proof). -/
theorem map_rad_matMul_matMul (C C' : Matrix n n ℝ) (M : Matrix n n (NonemptyInterval ℝ)) :
    (matMul (matMul (C.map .pure) M) (C'.map .pure)).map rad =
      C.map abs * M.map rad * C'.map abs := by
  rw [map_rad_matMul_map_pure_right, map_rad_matMul_map_pure_left]

/-- If `C M C'` is an H-matrix, then `C`, `Ǎ` and `C'` are invertible. -/
theorem IsHMatrix.isUnit_of_matMul_matMul
    (h : IsHMatrix (matMul (matMul (C.map .pure) M) (C'.map .pure))) :
    IsUnit C ∧ IsUnit (M.map mid) ∧ IsUnit C' := by
  have hB := h.isHMatrix_of_mem (map_mid_mem_matrixBox _)
  rw [map_mid_matMul_matMul] at hB
  have hu := hB.isUnit_of_map_pure
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff,
    IsUnit.mul_iff] at hu
  simp only [Matrix.isUnit_iff_isUnit_det]
  exact ⟨hu.1.1, hu.1.2, hu.2⟩

/-- If `B = C M C'` is an H-matrix, then `Ǎ⁻¹ = C' B̌⁻¹ C`. -/
theorem IsHMatrix.inv_mid_eq
    (h : IsHMatrix (matMul (matMul (C.map .pure) M) (C'.map .pure))) :
    (M.map mid)⁻¹ = C' * (C * M.map mid * C')⁻¹ * C := by
  obtain ⟨hC, -, hC'⟩ := h.isUnit_of_matMul_matMul
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hC'), Matrix.one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hC),
    Matrix.mul_one]

/-- The bound (4) of [Neumaier, Theorem 4.1.2][Neumaier1990], proof: if `B = C M C'` is an
H-matrix, then `|Ǎ⁻¹| ≤ |C'| ⟨B̌⟩⁻¹ |C|`. -/
theorem IsHMatrix.abs_inv_mid_le
    (h : IsHMatrix (matMul (matMul (C.map .pure) M) (C'.map .pure))) (i k : n) :
    |(M.map mid)⁻¹ i k| ≤
      (C'.map abs * (comparison ((C * M.map mid * C').map .pure))⁻¹ * C.map abs) i k := by
  have hB := h.isHMatrix_of_mem (map_mid_mem_matrixBox _)
  rw [map_mid_matMul_matMul] at hB
  rw [h.inv_mid_eq]
  refine (abs_mul_apply_le _ _ i k).trans (mul_apply_le_mul_apply
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _) (fun i k ↦ ?_) (fun _ _ ↦ le_rfl) i k)
  refine (abs_mul_apply_le _ _ i k).trans (mul_apply_le_mul_apply
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ le_rfl) (fun j l ↦ ?_) i k)
  exact hB.abs_inv_le (mem_matrixBox_map_pure _) j l

/-- **Preconditioning on both sides** ([Neumaier, Theorem 4.1.2][Neumaier1990]): if
`B = C M C'` is an H-matrix for real matrices `C`, `C'`, then `M` is strongly regular. Neumaier's
proof compares spectral radii; here `ρ(P) < 1` is the M-matrix property of `I - P`, and
`ρ(X Y) = ρ(Y X)` is `ConvexAnalysis.IsMMatrix.one_sub_mul_comm`. -/
theorem IsHMatrix.isStronglyRegular_of_matMul_matMul
    (h : IsHMatrix (matMul (matMul (C.map .pure) M) (C'.map .pure))) : IsStronglyRegular M := by
  obtain ⟨-, hA, -⟩ := h.isUnit_of_matMul_matMul
  rw [isStronglyRegular_iff_isMMatrix]
  refine ⟨hA, ?_⟩
  have hB := h.isHMatrix_of_mem (map_mid_mem_matrixBox _)
  rw [map_mid_matMul_matMul] at hB
  set K := (comparison ((C * M.map mid * C').map .pure))⁻¹
  have hK : ∀ i k, 0 ≤ K i k := hB.isMMatrix_comparison.inv_nonneg
  have hCa : ∀ i k, 0 ≤ C.map abs i k := fun _ _ ↦ abs_nonneg _
  have hC'a : ∀ i k, 0 ≤ C'.map abs i k := fun _ _ ↦ abs_nonneg _
  have hR : ∀ i k, 0 ≤ M.map rad i k := fun _ _ ↦ rad_nonneg _
  have hY : ∀ i k, 0 ≤ (K * C.map abs * M.map rad) i k :=
    mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hK hCa) hR
  obtain ⟨-, v, hv, hKv⟩ := isHMatrix_iff_mid.1 h
  rw [map_mid_matMul_matMul, map_rad_matMul_matMul] at hKv
  have h1 : ConvexAnalysis.IsMMatrix (1 - (K * C.map abs * M.map rad) * C'.map abs) := by
    rw [isMMatrix_one_sub_iff (mul_nonneg_of_nonneg hY hC'a)]
    exact ⟨v, hv, by simpa only [K, Matrix.mul_assoc] using hKv⟩
  have h2 := h1.one_sub_mul_comm hY hC'a
  refine h2.one_sub_of_le (inv_abs_mul_rad_nonneg M) fun i k ↦ ?_
  have e : C'.map abs * (K * C.map abs * M.map rad) = (C'.map abs * K * C.map abs) * M.map rad := by
    simp only [Matrix.mul_assoc]
  rw [e]
  exact mul_apply_le_mul_apply (fun _ _ ↦ abs_nonneg _) hR
    (fun i k ↦ by simpa only [Matrix.map_apply] using h.abs_inv_mid_le i k) (fun _ _ ↦ le_rfl) i k

/-- **The solution set under two-sided preconditioning** ([Neumaier, Theorem 4.1.2][Neumaier1990],
(2) there): if `B = C M C'` is an H-matrix, every `x ∈ Σ(M, b)` is `C' z` with
`z ∈ Σ(B, C b)`. -/
theorem IsHMatrix.exists_mem_solutionSet_matMul_matMul
    (h : IsHMatrix (matMul (matMul (C.map .pure) M) (C'.map .pure))) {x : n → ℝ}
    (hx : x ∈ solutionSet M b) :
    ∃ z ∈ solutionSet (matMul (matMul (C.map .pure) M) (C'.map .pure))
      (mulVec (C.map .pure) b), x = C' *ᵥ z := by
  obtain ⟨-, -, hC'⟩ := h.isUnit_of_matMul_matMul
  have hdC' := (Matrix.isUnit_iff_isUnit_det _).1 hC'
  obtain ⟨A, hA, hAx⟩ := hx
  refine ⟨C'⁻¹ *ᵥ x, ⟨C * A * C', mul_mem_matrixBox_matMul (mul_mem_matrixBox_matMul
    (mem_matrixBox_map_pure C) hA) (mem_matrixBox_map_pure C'), ?_⟩, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdC',
      Matrix.mul_one, ← mulVec_mulVec]
    exact mulVec_mem_box (mem_matrixBox_map_pure C) hAx
  · rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdC', one_mulVec]

/-- **The hull under two-sided preconditioning** ([Neumaier, Theorem 4.1.2][Neumaier1990], (3)
there): if `B = C M C'` is an H-matrix, then `Mᴴ b ⊆ C' (Bᴴ (C b))`. -/
theorem IsHMatrix.hull_le_mulVec_hull
    (h : IsHMatrix (matMul (matMul (C.map .pure) M) (C'.map .pure)))
    (hM : IntervalArith.IsRegular M) (b : n → NonemptyInterval ℝ) :
    hull M b hM ≤ mulVec (C'.map .pure) (hull _ (mulVec (C.map .pure) b) h.isRegular) := by
  rw [hull_le_iff]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := h.exists_mem_solutionSet_matMul_matMul hx
  exact mulVec_mem_box (mem_matrixBox_map_pure C') (solutionSet_subset_box_hull _ hz)

/-- **Subsets of strongly regular matrices** ([Neumaier, Corollary 4.1.3 (i)][Neumaier1990]): an
interval matrix contained in a strongly regular one is strongly regular. -/
theorem IsStronglyRegular.mono (h : IsStronglyRegular M) (hNM : ∀ i k, N i k ≤ M i k) :
    IsStronglyRegular N := by
  have hH := (isStronglyRegular_iff_isHMatrix.1 h).2
  refine IsHMatrix.isStronglyRegular_of_matMul_matMul (C := (M.map mid)⁻¹) (C' := 1) ?_
  rw [matMul_map_pure_one]
  exact hH.mono (matMul_mono (fun _ _ ↦ le_rfl) hNM)

/-- **H-matrices are strongly regular** ([Neumaier, Corollary 4.1.3 (ii)][Neumaier1990]); in
particular, interval M-matrices are. -/
theorem IsHMatrix.isStronglyRegular (h : IsHMatrix M) : IsStronglyRegular M := by
  refine IsHMatrix.isStronglyRegular_of_matMul_matMul (C := 1) (C' := 1) ?_
  rwa [matMul_map_pure_one, one_map_pure_matMul]

/-! ### Preconditioning and the hull -/

omit [Fintype n] [DecidableEq n] in
/-- The lower endpoint of `c X` for `c ≥ 0`. -/
theorem fst_pure_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (X : NonemptyInterval ℝ) :
    (mul (.pure c) X).fst = c * X.fst := by
  change min (min (c * X.fst) (c * X.snd)) (min (c * X.fst) (c * X.snd)) = c * X.fst
  rw [min_self, min_eq_left (mul_le_mul_of_nonneg_left X.fst_le_snd hc)]

omit [Fintype n] [DecidableEq n] in
/-- The upper endpoint of `c X` for `c ≥ 0`. -/
theorem snd_pure_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (X : NonemptyInterval ℝ) :
    (mul (.pure c) X).snd = c * X.snd := by
  change max (max (c * X.fst) (c * X.snd)) (max (c * X.fst) (c * X.snd)) = c * X.snd
  rw [max_self, max_eq_right (mul_le_mul_of_nonneg_left X.fst_le_snd hc)]

omit [DecidableEq n] in
/-- For `C ≥ 0`, `inf (C M) = C inf M`. -/
theorem map_fst_matMul_map_pure_of_nonneg (hC : ∀ i k, 0 ≤ C i k)
    (M : Matrix n n (NonemptyInterval ℝ)) :
    (matMul (C.map .pure) M).map (·.fst) = C * M.map (·.fst) := by
  ext i k
  simp only [matMul, Matrix.map_apply, Matrix.of_apply, fst_sum, Matrix.mul_apply,
    fst_pure_mul_of_nonneg (hC _ _)]

omit [DecidableEq n] in
/-- For `C ≥ 0`, `sup (C M) = C sup M`. -/
theorem map_snd_matMul_map_pure_of_nonneg (hC : ∀ i k, 0 ≤ C i k)
    (M : Matrix n n (NonemptyInterval ℝ)) :
    (matMul (C.map .pure) M).map (·.snd) = C * M.map (·.snd) := by
  ext i k
  simp only [matMul, Matrix.map_apply, Matrix.of_apply, snd_sum, Matrix.mul_apply,
    snd_pure_mul_of_nonneg (hC _ _)]

omit [DecidableEq n] in
/-- For `C ≥ 0`, `inf (C b) = C inf b`. -/
theorem fst_mulVec_map_pure_of_nonneg (hC : ∀ i k, 0 ≤ C i k) (b : n → NonemptyInterval ℝ) :
    (·.fst) ∘ mulVec (C.map .pure) b = C *ᵥ ((·.fst) ∘ b) := by
  ext i
  simp only [Function.comp_apply, mulVec, Matrix.map_apply, fst_sum, Matrix.mulVec, dotProduct,
    fst_pure_mul_of_nonneg (hC _ _)]

omit [DecidableEq n] in
/-- For `C ≥ 0`, `sup (C b) = C sup b`. -/
theorem snd_mulVec_map_pure_of_nonneg (hC : ∀ i k, 0 ≤ C i k) (b : n → NonemptyInterval ℝ) :
    (·.snd) ∘ mulVec (C.map .pure) b = C *ᵥ ((·.snd) ∘ b) := by
  ext i
  simp only [Function.comp_apply, mulVec, Matrix.map_apply, snd_sum, Matrix.mulVec, dotProduct,
    snd_pure_mul_of_nonneg (hC _ _)]

omit [DecidableEq n] in
/-- For `C ≥ 0`, Neumaier's matrix `(C M)(x)` is `C M(x)` ([Neumaier, Theorem 4.1.5][Neumaier1990],
proof). -/
theorem signMatrix_matMul_map_pure_of_nonneg (hC : ∀ i k, 0 ≤ C i k) (x : n → ℝ) :
    signMatrix (matMul (C.map .pure) M) x = C * signMatrix M x := by
  ext i k
  simp only [signMatrix, Matrix.of_apply, Matrix.mul_apply]
  split_ifs
  · simpa [Matrix.mul_apply] using congrFun (congrFun (map_snd_matMul_map_pure_of_nonneg hC M) i) k
  · simpa [Matrix.mul_apply] using congrFun (congrFun (map_fst_matMul_map_pure_of_nonneg hC M) i) k

/-- **Preconditioning keeps the hull** ([Neumaier, Theorem 4.1.5][Neumaier1990], (5) there): if
`C M` is regular for a real matrix `C`, then `M` is regular
(`ConvexAnalysis.IntervalArith.IsRegular.of_matMul_map_pure`) and `Mᴴ b ⊆ (C M)ᴴ (C b)`. -/
theorem hull_le_hull_matMul (hM : IntervalArith.IsRegular M)
    (hC : IntervalArith.IsRegular (matMul (C.map .pure) M)) (b : n → NonemptyInterval ℝ) :
    hull M b hM ≤ hull (matMul (C.map .pure) M) (mulVec (C.map .pure) b) hC :=
  (hull_le_iff hM).2 ((solutionSet_subset_solutionSet_matMul C).trans
    (solutionSet_subset_box_hull hC))

/-- **Equality in the preconditioned hull** ([Neumaier, Theorem 4.1.5][Neumaier1990]): if `C ≥ 0`
and `C M` is an interval M-matrix, then `Mᴴ b = (C M)ᴴ (C b)`. The proof follows Neumaier's: `M`
is inverse positive, `(C M)(x) = C M(x)`, and the endpoints of both hulls solve the same
equations of [Neumaier, Theorem 3.6.7][Neumaier1990]. -/
theorem hull_eq_hull_matMul_of_isMMatrix (hM : IntervalArith.IsRegular M)
    (hC0 : ∀ i k, 0 ≤ C i k) (hCM : IsMMatrix (matMul (C.map .pure) M))
    (b : n → NonemptyInterval ℝ) :
    hull M b hM = hull (matMul (C.map .pure) M) (mulVec (C.map .pure) b) hCM.isRegular := by
  have hBip := hCM.isInversePositive
  have hCu : IsUnit C := by
    have := hCM.isRegular.isUnit (mul_mem_matrixBox_matMul (mem_matrixBox_map_pure C)
      (map_mid_mem_matrixBox M))
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at this
    exact (Matrix.isUnit_iff_isUnit_det _).2 this.1
  have hdC := (Matrix.isUnit_iff_isUnit_det _).1 hCu
  have hMip : IsInversePositive M := by
    refine ⟨hM, fun A hA i k ↦ ?_⟩
    have hCA := hCM.isMMatrix_of_mem (mul_mem_matrixBox_matMul (mem_matrixBox_map_pure C) hA)
    have e : A⁻¹ = (C * A)⁻¹ * C := by
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdC, Matrix.mul_one]
    rw [e]
    exact mul_nonneg_of_nonneg hCA.inv_nonneg hC0 i k
  have cancel : ∀ y z : n → ℝ, C *ᵥ y = C *ᵥ z → y = z := fun y z h ↦ by
    have := congrArg (C⁻¹ *ᵥ ·) h
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdC] using this
  obtain ⟨x, hx, -⟩ := hBip.exists_isLeast (mulVec (C.map .pure) b)
  obtain ⟨y, hy, -⟩ := hBip.exists_isGreatest (mulVec (C.map .pure) b)
  have hx' : signMatrix M x *ᵥ x = (·.fst) ∘ b := cancel _ _ (by
    rw [mulVec_mulVec, ← signMatrix_matMul_map_pure_of_nonneg hC0, hx,
      fst_mulVec_map_pure_of_nonneg hC0])
  have hy' : signMatrix M (-y) *ᵥ y = (·.snd) ∘ b := cancel _ _ (by
    rw [mulVec_mulVec, ← signMatrix_matMul_map_pure_of_nonneg hC0, hy,
      snd_mulVec_map_pure_of_nonneg hC0])
  funext i
  exact NonemptyInterval.ext (Prod.ext ((hMip.fst_hull hx' i).trans (hBip.fst_hull hx i).symm)
    ((hMip.snd_hull hy' i).trans (hBip.snd_hull hy i).symm))

/-- Preconditioning with the inverse of a matrix `D ≥ sup M`: if `D` and `inf M` are invertible
with nonnegative inverses, then `D⁻¹ M` is an interval M-matrix
([Neumaier, Corollary 4.1.6][Neumaier1990], proof). -/
theorem isMMatrix_matMul_inv_of_le {D : Matrix n n ℝ} (hD : IsUnit D)
    (hD0 : ∀ i k, 0 ≤ D⁻¹ i k) (hMD : ∀ i k, (M i k).snd ≤ D i k)
    (hL : IsUnit (M.map (·.fst))) (hL0 : ∀ i k, 0 ≤ (M.map (·.fst))⁻¹ i k) :
    IsMMatrix (matMul (D⁻¹.map .pure) M) := by
  have hdD := (Matrix.isUnit_iff_isUnit_det _).1 hD
  have hdL := (Matrix.isUnit_iff_isUnit_det _).1 hL
  have hZ : IsZMatrix (D⁻¹ * M.map (·.snd)) := fun i k hik ↦ by
    have h1 : (D⁻¹ * M.map (·.snd)) i k ≤ (D⁻¹ * D) i k :=
      mul_apply_le_mul_apply_of_nonneg hD0 (fun j l ↦ hMD j l) i k
    rwa [Matrix.nonsing_inv_mul _ hdD, Matrix.one_apply_ne hik] at h1
  refine ⟨?_, by rw [map_snd_matMul_map_pure_of_nonneg hD0]; exact hZ⟩
  rw [map_fst_matMul_map_pure_of_nonneg hD0]
  refine ⟨fun i k hik ↦ (mul_apply_le_mul_apply_of_nonneg hD0
    (fun j l ↦ (M j l).fst_le_snd) i k).trans (hZ i k hik), (M.map (·.fst))⁻¹ *ᵥ fun _ ↦ 1,
    pos_mulVec_of_isUnit_of_nonneg (isUnit_nonsing_inv_iff.2 hL) hL0 fun _ ↦ one_pos,
    fun i ↦ ?_⟩
  rw [← mulVec_mulVec, mulVec_mulVec (M := M.map (·.fst)), Matrix.mul_nonsing_inv _ hdL,
    one_mulVec]
  exact pos_mulVec_of_isUnit_of_nonneg (isUnit_nonsing_inv_iff.2 hD) hD0 (fun _ ↦ one_pos) i

/-- An inverse positive interval matrix preconditioned with `(sup M)⁻¹` is an interval M-matrix
([Neumaier, Corollary 4.1.6 (i)][Neumaier1990], proof). -/
theorem IsInversePositive.isMMatrix_matMul_inv_snd (h : IsInversePositive M) :
    IsMMatrix (matMul ((M.map (·.snd))⁻¹.map .pure) M) := by
  obtain ⟨⟨hL, hL0⟩, ⟨hU, hU0⟩⟩ := isInversePositive_iff.1 h
  exact isMMatrix_matMul_inv_of_le hU hU0 (fun _ _ ↦ le_rfl) hL hL0

/-- **Inverse positive matrices are strongly regular** ([Neumaier, Corollary 4.1.6 (i)]
[Neumaier1990]). -/
theorem IsInversePositive.isStronglyRegular (h : IsInversePositive M) : IsStronglyRegular M := by
  refine IsHMatrix.isStronglyRegular_of_matMul_matMul (C := (M.map (·.snd))⁻¹) (C' := 1) ?_
  rw [matMul_map_pure_one]
  exact h.isMMatrix_matMul_inv_snd.isHMatrix

/-- **The hull of an inverse positive matrix by preconditioning**
([Neumaier, Corollary 4.1.6 (i)][Neumaier1990]): for `C = (sup M)⁻¹`, `Mᴴ b = (C M)ᴴ (C b)`. -/
theorem IsInversePositive.hull_eq_hull_matMul (h : IsInversePositive M)
    (b : n → NonemptyInterval ℝ) :
    hull M b h.1 = hull (matMul ((M.map (·.snd))⁻¹.map .pure) M)
      (mulVec ((M.map (·.snd))⁻¹.map .pure) b) h.isMMatrix_matMul_inv_snd.isRegular :=
  hull_eq_hull_matMul_of_isMMatrix h.1 (isInversePositive_iff.1 h).2.2
    h.isMMatrix_matMul_inv_snd b

/-- **The hull of an interval M-matrix by preconditioning**
([Neumaier, Corollary 4.1.6 (ii)][Neumaier1990]): if `M` is an interval M-matrix and the real
matrix `D` lies between `sup M` and its diagonal part (`D` has the diagonal of `sup M` and
`sup Mᵢₖ ≤ Dᵢₖ ≤ 0` off the diagonal), then `Mᴴ b = (D⁻¹ M)ᴴ (D⁻¹ b)`. -/
theorem IsMMatrix.hull_eq_hull_matMul_inv {D : Matrix n n ℝ} (h : IsMMatrix M)
    (hdiag : ∀ i, D i i = (M i i).snd) (hoff : ∀ i k, i ≠ k → (M i k).snd ≤ D i k ∧ D i k ≤ 0)
    (b : n → NonemptyInterval ℝ) :
    ∃ hD : IsMMatrix (matMul (D⁻¹.map .pure) M),
      hull M b h.isRegular = hull _ (mulVec (D⁻¹.map .pure) b) hD.isRegular := by
  have hMD : ∀ i k, (M i k).snd ≤ D i k := fun i k ↦ by
    rcases eq_or_ne i k with rfl | hik
    · exact (hdiag i).ge
    · exact (hoff i k hik).1
  obtain ⟨⟨-, u, hu, hLu⟩, -⟩ := id h
  have hDM : ConvexAnalysis.IsMMatrix D := ⟨fun i k hik ↦ (hoff i k hik).2, u, hu, fun i ↦
    (hLu i).trans_le (mulVec_le_mulVec_of_le (fun i k ↦ ((M i k).fst_le_snd).trans (hMD i k))
      (fun k ↦ (hu k).le) i)⟩
  have hDinv := hDM.inv_nonneg
  have hD : IsMMatrix (matMul (D⁻¹.map .pure) M) := isMMatrix_matMul_inv_of_le hDM.isUnit
    hDinv hMD h.1.isUnit h.1.inv_nonneg
  exact ⟨hD, hull_eq_hull_matMul_of_isMMatrix h.isRegular hDinv hD b⟩

/-- **Regular matrices with an inverse positive midpoint are strongly regular**
([Neumaier, Proposition 4.1.7 (i)][Neumaier1990]). Neumaier argues with a Perron vector of
`rad M |Ǎ⁻¹|`; here the M-matrix property of `I - rad M Ǎ⁻¹` follows from regularity by
Oettli–Prager, and `ρ(X Y) = ρ(Y X)` gives that of `I - Ǎ⁻¹ rad M`. -/
theorem IsRegular.isStronglyRegular_of_inv_nonneg (hM : IntervalArith.IsRegular M)
    (hA : IsUnit (M.map mid)) (hA0 : ∀ i k, 0 ≤ (M.map mid)⁻¹ i k) : IsStronglyRegular M := by
  have hdA := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have habs : (M.map mid)⁻¹.map abs = (M.map mid)⁻¹ := by
    ext i k
    exact abs_of_nonneg (hA0 i k)
  have hR : ∀ i k, 0 ≤ M.map rad i k := fun _ _ ↦ rad_nonneg _
  rw [isStronglyRegular_iff_isMMatrix, habs]
  refine ⟨hA, IsMMatrix.one_sub_mul_comm hR hA0 ?_⟩
  rw [isMMatrix_one_sub_iff_forall (mul_nonneg_of_nonneg hR hA0)]
  intro u hu huP
  have hx0 : 0 ≤ (M.map mid)⁻¹ *ᵥ u := mulVec_nonneg hA0 hu
  have hAx : M.map mid *ᵥ ((M.map mid)⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdA, one_mulVec]
  have hx := isRegular_iff_abs_mulVec_le.1 hM ((M.map mid)⁻¹ *ᵥ u) (by
    rw [hAx, abs_of_nonneg hu, abs_of_nonneg hx0, mulVec_mulVec]
    exact huP)
  rw [← hAx, hx, mulVec_zero]

/-- **Regular matrices with an M-matrix midpoint are H-matrices**
([Neumaier, Proposition 4.1.7 (ii)][Neumaier1990]). -/
theorem IsRegular.isHMatrix_of_isMMatrix_mid (hM : IntervalArith.IsRegular M)
    (hA : ConvexAnalysis.IsMMatrix (M.map mid)) : IsHMatrix M := by
  have hS := hM.isStronglyRegular_of_inv_nonneg hA.isUnit hA.inv_nonneg
  obtain ⟨-, u, hu, hPu⟩ := isStronglyRegular_iff_exists.1 hS
  have hmid : IsMMatrix ((M.map mid).map .pure) := isMMatrix_map_pure_iff.2 hA
  have hcomp : comparison ((M.map mid).map .pure) = M.map mid := by
    rw [hmid.comparison_eq, map_fst_map_pure]
  have habs : (M.map mid)⁻¹.map abs = (M.map mid)⁻¹ := by
    ext i k
    exact abs_of_nonneg (hA.inv_nonneg i k)
  rw [isHMatrix_iff_mid, hcomp]
  exact ⟨hmid.isHMatrix, u, hu, by simpa only [habs] using hPu⟩

/-! ### Bounds for the hull -/

omit [Fintype n] [DecidableEq n] in
/-- An interval whose magnitude is at most `r ≥ 0` lies in `[-r, r]`. -/
theorem le_symmInterval_of_mag_le {X : NonemptyInterval ℝ} {r : ℝ} (h : mag X ≤ r) :
    X ≤ symmInterval r := by
  have h0 : 0 ≤ r := (mag_nonneg X).trans h
  have h1 := (abs_le_mag (fst_mem X)).trans h
  have h2 := (abs_le_mag (snd_mem X)).trans h
  rw [NonemptyInterval.le_def]
  change -|r| ≤ X.fst ∧ X.snd ≤ |r|
  rw [abs_of_nonneg h0]
  exact ⟨(abs_le.1 h1).1, (abs_le.1 h2).2⟩

omit [DecidableEq n] in
/-- The magnitude of `C b` for a real matrix `C` is attained: if `|(C y)ᵢ| ≤ r` for all `y ∈ b`,
then `|(C b)ᵢ| ≤ r`. -/
theorem mag_mulVec_map_pure_le {b : n → NonemptyInterval ℝ} {r : ℝ} {i : n}
    (h : ∀ y ∈ box b, |(C *ᵥ y) i| ≤ r) : mag (mulVec (C.map .pure) b i) ≤ r := by
  have hl : ∀ k, ∃ y ∈ b k, C i k * y = (mul (.pure (C i k)) (b k)).fst := fun k ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_mul_eq_fst (.pure (C i k)) (b k)
    rw [show x = C i k from le_antisymm hx.2 hx.1] at hxy
    exact ⟨y, hy, hxy⟩
  have hu : ∀ k, ∃ y ∈ b k, C i k * y = (mul (.pure (C i k)) (b k)).snd := fun k ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_mul_eq_snd (.pure (C i k)) (b k)
    rw [show x = C i k from le_antisymm hx.2 hx.1] at hxy
    exact ⟨y, hy, hxy⟩
  choose yl hyl hyl' using hl
  choose yu hyu hyu' using hu
  have e1 : (mulVec (C.map .pure) b i).fst = (C *ᵥ yl) i := by
    simp only [mulVec, Matrix.map_apply, fst_sum, Matrix.mulVec, dotProduct, hyl']
  have e2 : (mulVec (C.map .pure) b i).snd = (C *ᵥ yu) i := by
    simp only [mulVec, Matrix.map_apply, snd_sum, Matrix.mulVec, dotProduct, hyu']
  exact max_le (e1 ▸ h yl (mem_box.2 hyl)) (e2 ▸ h yu (mem_box.2 hyu))

/-- **A bound for the hull by preconditioning** ([Neumaier, Proposition 4.1.9 (i)][Neumaier1990],
(6) there): if `B = C M C'` is an H-matrix, then `|Mᴴ b| ≤ |C'| ⟨B⟩⁻¹ |C b|`. -/
theorem IsHMatrix.mag_hull_le_of_matMul_matMul
    (h : IsHMatrix (matMul (matMul (C.map .pure) M) (C'.map .pure)))
    (hM : IntervalArith.IsRegular M) (b : n → NonemptyInterval ℝ) (i : n) :
    mag (hull M b hM i) ≤ ((C'.map abs * (comparison (matMul (matMul (C.map .pure) M)
      (C'.map .pure)))⁻¹) *ᵥ (mag ∘ mulVec (C.map .pure) b)) i := by
  refine mag_boxHull_le fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := h.exists_mem_solutionSet_matMul_matMul hx
  rw [← mulVec_mulVec]
  exact (abs_mulVec_le C' z i).trans (mulVec_le_mulVec_of_nonneg (fun _ _ ↦ abs_nonneg _)
    (h.abs_le_of_mem_solutionSet hz) i)

/-- **A crude bound for the hull by preconditioning**
([Neumaier, Proposition 4.1.9 (ii)][Neumaier1990], (7) there): if `⟨C M C'⟩ u ≥ v > 0` for some
`u ≥ 0`, then `|Mᴴ b| ≤ ‖C b‖ᵥ |C'| u`. -/
theorem mag_hull_le_scaledNorm_of_matMul_matMul {u v : n → ℝ} (hu : 0 ≤ u)
    (hv : ∀ i, 0 < v i)
    (huv : v ≤ comparison (matMul (matMul (C.map .pure) M) (C'.map .pure)) *ᵥ u)
    (hM : IntervalArith.IsRegular M) (b : n → NonemptyInterval ℝ) (i : n) :
    mag (hull M b hM i) ≤
      scaledNorm v (mag ∘ mulVec (C.map .pure) b) * (C'.map abs *ᵥ u) i := by
  have hB : IsHMatrix (matMul (matMul (C.map .pure) M) (C'.map .pure)) :=
    isHMatrix_iff_isMMatrix_comparison.2 ((isZMatrix_comparison _).isMMatrix_of_nonneg hu
      fun i ↦ (hv i).trans_le (huv i))
  refine mag_boxHull_le fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := hB.exists_mem_solutionSet_matMul_matMul hx
  have h1 := hB.abs_le_scaledNorm_smul_of_mem_solutionSet hv huv hz
  refine (abs_mulVec_le C' z i).trans ?_
  rw [← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul]
  exact mulVec_le_mulVec_of_nonneg (fun _ _ ↦ abs_nonneg _) h1 i

/-- **A crude enclosure of the hull by preconditioning**
([Neumaier, Proposition 4.1.9 (ii)][Neumaier1990], (8) there): if `⟨C M C'⟩ u ≥ v > 0` for some
`u ≥ 0`, then `Mᴴ b ⊆ ‖C b‖ᵥ |C'| [-u, u]`. -/
theorem hull_le_symmInterval_of_matMul_matMul {u v : n → ℝ} (hu : 0 ≤ u)
    (hv : ∀ i, 0 < v i)
    (huv : v ≤ comparison (matMul (matMul (C.map .pure) M) (C'.map .pure)) *ᵥ u)
    (hM : IntervalArith.IsRegular M) (b : n → NonemptyInterval ℝ) :
    hull M b hM ≤ fun i ↦
      symmInterval (scaledNorm v (mag ∘ mulVec (C.map .pure) b) * (C'.map abs *ᵥ u) i) :=
  fun i ↦ le_symmInterval_of_mag_le (mag_hull_le_scaledNorm_of_matMul_matMul hu hv huv hM b i)

/-- The comparison matrix of `Ǎ⁻¹ M` for a strongly regular `M` is `I - |Ǎ⁻¹| rad M`
([Neumaier, Theorem 4.1.10][Neumaier1990], proof). -/
theorem IsStronglyRegular.comparison_matMul_inv (h : IsStronglyRegular M) :
    comparison (matMul ((M.map mid)⁻¹.map .pure) M) =
      1 - (M.map mid)⁻¹.map abs * M.map rad := by
  obtain ⟨hu, hH⟩ := isStronglyRegular_iff_isHMatrix.1 h
  rw [hH.comparison_eq, map_mid_matMul_inv hu, map_rad_matMul_inv, map_pure_one, comparison_one]

omit [Fintype n] in
/-- `|I| = I`. -/
theorem one_map_abs : (1 : Matrix n n ℝ).map abs = 1 := by
  ext i k
  rcases eq_or_ne i k with rfl | hik
  · simp
  · simp [Matrix.one_apply_ne hik]

/-- **The midpoint inverse is the optimal preconditioner** for the bound (6)
([Neumaier, Theorem 4.1.10][Neumaier1990], (9) there), first inequality: for a strongly regular
`M`, `|Mᴴ b| ≤ ⟨Ǎ⁻¹ M⟩⁻¹ |Ǎ⁻¹ b|`. -/
theorem IsStronglyRegular.mag_hull_le (h : IsStronglyRegular M) (b : n → NonemptyInterval ℝ)
    (i : n) :
    mag (hull M b h.isRegular i) ≤ ((comparison (matMul ((M.map mid)⁻¹.map .pure) M))⁻¹ *ᵥ
      (mag ∘ mulVec ((M.map mid)⁻¹.map .pure) b)) i := by
  have hH := (isStronglyRegular_iff_isHMatrix.1 h).2
  have hH' : IsHMatrix (matMul (matMul ((M.map mid)⁻¹.map .pure) M) ((1 : Matrix n n ℝ).map .pure))
    := by rwa [matMul_map_pure_one]
  have := hH'.mag_hull_le_of_matMul_matMul h.isRegular b i
  rwa [matMul_map_pure_one, one_map_abs, Matrix.one_mul] at this

/-- **The midpoint inverse is the optimal preconditioner** for the bound (6)
([Neumaier, Theorem 4.1.10][Neumaier1990], (9) there), second inequality: for a strongly regular
`M` and all real `C`, `C'` with `B = C M C'` an H-matrix,
`⟨Ǎ⁻¹ M⟩⁻¹ |Ǎ⁻¹ b| ≤ |C'| ⟨B⟩⁻¹ |C b|`. -/
theorem IsStronglyRegular.inv_mulVec_le (h : IsStronglyRegular M)
    (hB : IsHMatrix (matMul (matMul (C.map .pure) M) (C'.map .pure)))
    (b : n → NonemptyInterval ℝ) :
    (comparison (matMul ((M.map mid)⁻¹.map .pure) M))⁻¹ *ᵥ
        (mag ∘ mulVec ((M.map mid)⁻¹.map .pure) b) ≤
      (C'.map abs * (comparison (matMul (matMul (C.map .pure) M) (C'.map .pure)))⁻¹) *ᵥ
        (mag ∘ mulVec (C.map .pure) b) := by
  set B := matMul (matMul (C.map .pure) M) (C'.map .pure)
  set P := (M.map mid)⁻¹.map abs * M.map rad
  set G := comparison ((C * M.map mid * C').map .pure)
  set c : n → ℝ := mag ∘ mulVec (C.map .pure) b
  have hK0 := (isStronglyRegular_iff_isHMatrix.1 h).2.isMMatrix_comparison
  rw [h.comparison_matMul_inv] at hK0 ⊢
  have hBm := hB.isMMatrix_comparison
  have hG := (hB.isHMatrix_of_mem (map_mid_mem_matrixBox B))
  rw [map_mid_matMul_matMul] at hG
  have hGm := hG.isMMatrix_comparison
  have hdG := (Matrix.isUnit_iff_isUnit_det _).1 hGm.isUnit
  have hcB : comparison B = G - C.map abs * M.map rad * C'.map abs := by
    rw [hB.comparison_eq, map_mid_matMul_matMul, map_rad_matMul_matMul]
  have hC'a : ∀ i k, 0 ≤ C'.map abs i k := fun _ _ ↦ abs_nonneg _
  have hR : ∀ i k, 0 ≤ M.map rad i k := fun _ _ ↦ rad_nonneg _
  -- step 1: `|C'| G⁻¹ ⟨B⟩ ≤ (I - P) |C'|`
  have step1 : ∀ i k, (C'.map abs * G⁻¹ * comparison B) i k ≤
      ((1 - P) * C'.map abs) i k := fun i k ↦ by
    have e1 : C'.map abs * G⁻¹ * comparison B =
        C'.map abs - C'.map abs * G⁻¹ * C.map abs * M.map rad * C'.map abs := by
      rw [hcB, Matrix.mul_sub, Matrix.mul_assoc (C'.map abs) G⁻¹ G,
        Matrix.nonsing_inv_mul _ hdG, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.sub_apply,
      sub_le_sub_iff_left]
    have hP : ∀ i k, P i k ≤ (C'.map abs * G⁻¹ * C.map abs * M.map rad) i k :=
      mul_apply_le_mul_apply (X := (M.map mid)⁻¹.map abs) (fun _ _ ↦ abs_nonneg _) hR
        (fun i k ↦ by simpa only [Matrix.map_apply] using hB.abs_inv_mid_le i k)
        (fun _ _ ↦ le_rfl)
    exact mul_apply_le_mul_apply (inv_abs_mul_rad_nonneg M) hC'a hP (fun _ _ ↦ le_rfl) i k
  -- step 2: `|Ǎ⁻¹ b| ≤ |C'| G⁻¹ |C b|`
  have hGinv := hGm.inv_nonneg
  have step2 : mag ∘ mulVec ((M.map mid)⁻¹.map .pure) b ≤ (C'.map abs * G⁻¹) *ᵥ c := by
    intro i
    refine mag_mulVec_map_pure_le fun y hy ↦ ?_
    have hdB := (Matrix.isUnit_iff_isUnit_det _).1 hG.isUnit_of_map_pure
    have h1 := hG.abs_le_inv_mulVec (mem_matrixBox_map_pure _) ((C * M.map mid * C')⁻¹ *ᵥ
      (C *ᵥ y))
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdB,
      Matrix.one_mul] at h1
    have h2 : |C *ᵥ y| ≤ c := fun j ↦ abs_le_mag (mem_box.1 (mulVec_mem_box
      (mem_matrixBox_map_pure C) hy) j)
    rw [hB.inv_mid_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec (M := C'.map abs)]
    refine (abs_mulVec_le C' _ i).trans (mulVec_le_mulVec_of_nonneg hC'a
      (h1.trans (mulVec_le_mulVec_of_nonneg hGinv h2)) i)
  -- step 3
  have hBinv := hBm.inv_nonneg
  have hdBc := (Matrix.isUnit_iff_isUnit_det _).1 hBm.isUnit
  have hdK0 := (Matrix.isUnit_iff_isUnit_det _).1 hK0.isUnit
  have hc : 0 ≤ c := fun _ ↦ mag_nonneg _
  have hw : 0 ≤ (comparison B)⁻¹ *ᵥ c := mulVec_nonneg hBinv hc
  have h3 : (C'.map abs * G⁻¹) *ᵥ c ≤ ((1 - P) * C'.map abs) *ᵥ ((comparison B)⁻¹ *ᵥ c) := by
    have e : (C'.map abs * G⁻¹) *ᵥ c = (C'.map abs * G⁻¹ * comparison B) *ᵥ
        ((comparison B)⁻¹ *ᵥ c) := by
      rw [mulVec_mulVec, Matrix.mul_assoc _ (comparison B), Matrix.mul_nonsing_inv _ hdBc,
        Matrix.mul_one]
    rw [e]
    exact mulVec_le_mulVec_of_le step1 hw
  have h4 := mulVec_le_mulVec_of_nonneg hK0.inv_nonneg (step2.trans h3)
  rwa [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdK0, Matrix.one_mul,
    mulVec_mulVec] at h4

/-- Matrices close to the identity after preconditioning: if `‖C M - I‖ᵤ < 1` for some `u > 0`,
then `M` is strongly regular ([Neumaier, Theorem 4.1.11][Neumaier1990], proof). -/
theorem isStronglyRegular_of_matrixScaledNorm_lt_one {u : n → ℝ} (hu : ∀ i, 0 < u i)
    (h : matrixScaledNorm u (matMul (C.map .pure) M - 1) < 1) : IsStronglyRegular M := by
  refine IsHMatrix.isStronglyRegular_of_matMul_matMul (C := C) (C' := 1) ?_
  rw [matMul_map_pure_one]
  exact (isHMatrix_of_matrixScaledNorm_lt_one hu h).1

/-- **An enclosure of the inverses** ([Neumaier, Theorem 4.1.11][Neumaier1990], (10) there): if
`‖C M - I‖ᵤ ≤ β < 1` for some `u > 0` and `|C| ≤ u wᵀ` with `w ≥ 0`, then every `A ∈ M` satisfies
`|A⁻¹ - C| ≤ β / (1 - β) u wᵀ`, that is, `A⁻¹ ∈ C + β / (1 - β) [-u wᵀ, u wᵀ]`. -/
theorem abs_inv_sub_le_of_matrixScaledNorm_le {u w : n → ℝ} {β : ℝ} (hu : ∀ i, 0 < u i)
    (hβ : β < 1) (hCM : matrixScaledNorm u (matMul (C.map .pure) M - 1) ≤ β) (hw : 0 ≤ w)
    (hCw : ∀ i k, |C i k| ≤ u i * w k) {A : Matrix n n ℝ} (hA : A ∈ matrixBox M) (i k : n) :
    |A⁻¹ i k - C i k| ≤ β / (1 - β) * (u i * w k) := by
  set B := matMul (C.map .pure) M
  obtain ⟨hB, hBu⟩ := isHMatrix_of_matrixScaledNorm_lt_one hu (hCM.trans_lt hβ)
  have hCA : C * A ∈ matrixBox B := mul_mem_matrixBox_matMul (mem_matrixBox_map_pure C) hA
  have hu' := hB.isRegular.isUnit hCA
  have hdCA := (Matrix.isUnit_iff_isUnit_det _).1 hu'
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff] at hu'
  have hdC := hu'.1
  have hdA := hu'.2
  set K := (comparison B)⁻¹
  have hK : ∀ i k, 0 ≤ K i k := hB.isMMatrix_comparison.inv_nonneg
  set E := (B - 1).map mag
  have hE : ∀ i k, 0 ≤ E i k := fun _ _ ↦ mag_nonneg _
  -- `A⁻¹ - C = -(C A)⁻¹ (C A - I) C`
  have e : A⁻¹ - C = -((C * A)⁻¹ * (C * A - 1) * C) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdCA, Matrix.mul_one, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdC,
      Matrix.mul_one, neg_sub]
  have h1 : |(A⁻¹ - C) i k| ≤ ((K * E) * C.map abs) i k := by
    rw [e, Matrix.neg_apply, abs_neg]
    refine (abs_mul_apply_le _ _ i k).trans (mul_apply_le_mul_apply (fun _ _ ↦ abs_nonneg _)
      (fun _ _ ↦ abs_nonneg _) (fun i k ↦ ?_) (fun _ _ ↦ le_rfl) i k)
    refine (abs_mul_apply_le _ _ i k).trans (mul_apply_le_mul_apply (fun _ _ ↦ abs_nonneg _)
      (fun _ _ ↦ abs_nonneg _) (fun i k ↦ hB.abs_inv_le hCA i k) (fun j l ↦ ?_) i k)
    exact abs_sub_one_le_mag hCA j l
  have h2 : ((K * E) * C.map abs) i k ≤ ((K * E) *ᵥ u) i * w k := by
    simp only [Matrix.mul_apply (M := K * E), Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using hCw j k)
        (mul_nonneg_of_nonneg hK hE i j)
  have h3 : (K * E) *ᵥ u ≤ (β / (1 - β)) • u := by
    have hEu : E *ᵥ u ≤ β • u := fun j ↦ by
      have := mag_mulVec_le_matrixScaledNorm hu (B - 1) j
      simp only [Pi.smul_apply, smul_eq_mul]
      exact this.trans (mul_le_mul_of_nonneg_right hCM (hu j).le)
    have hKu : (1 - β) • (K *ᵥ u) ≤ u := by
      have h4 : (1 - β) • u ≤ comparison B *ᵥ u := fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (by linarith) (hu j).le).trans (hBu j)
      have := mulVec_le_mulVec_of_nonneg hK h4
      rwa [mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).1 hB.isMMatrix_comparison.isUnit), one_mulVec] at this
    rw [← mulVec_mulVec]
    refine (mulVec_le_mulVec_of_nonneg hK hEu).trans fun j ↦ ?_
    have := hKu j
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have hβ0 : 0 ≤ β := (scaledNorm_nonneg hu _).trans hCM
    nlinarith [mul_le_mul_of_nonneg_left this hβ0]
  rw [← Matrix.sub_apply]
  calc |(A⁻¹ - C) i k| ≤ ((K * E) *ᵥ u) i * w k := h1.trans h2
    _ ≤ β / (1 - β) * u i * w k := mul_le_mul_of_nonneg_right (h3 i) (hw k)
    _ = β / (1 - β) * (u i * w k) := by ring

omit [Fintype n] [DecidableEq n] in
/-- For `X ⊆ Y`, `|Y̌ - X̌| ≤ rad Y - rad X`. -/
theorem abs_mid_sub_mid_le {X Y : NonemptyInterval ℝ} (h : X ≤ Y) :
    |mid Y - mid X| ≤ rad Y - rad X := by
  have := NonemptyInterval.le_def.1 h
  unfold mid rad
  rw [abs_le]
  constructor <;> linarith

/-- The key estimate (12) in the proof of [Neumaier, Theorem 4.1.12][Neumaier1990]: for a strongly
regular `M` and `N ⊆ M`, there is a nonnegative `F` (Neumaier's `I + |E|`) with `I ≤ F`,
`|Ň⁻¹ v| ≤ F |Ǎ⁻¹ v|` for all `v` and `F (I - r(M)) ≤ I - r(N)`, where
`r(M) = |Ǎ⁻¹| rad M`. -/
theorem IsStronglyRegular.exists_le_of_le (h : IsStronglyRegular M)
    (hNM : ∀ i k, N i k ≤ M i k) :
    ∃ F : Matrix n n ℝ, (∀ i k, (1 : Matrix n n ℝ) i k ≤ F i k) ∧
      (∀ v : n → ℝ, |(N.map mid)⁻¹ *ᵥ v| ≤ F *ᵥ |(M.map mid)⁻¹ *ᵥ v|) ∧
      ∀ i k, (F * (1 - (M.map mid)⁻¹.map abs * M.map rad)) i k ≤
        (1 - (N.map mid)⁻¹.map abs * N.map rad) i k := by
  have hdA := (Matrix.isUnit_iff_isUnit_det _).1 h.1
  have hdB := (Matrix.isUnit_iff_isUnit_det _).1 (h.mono hNM).1
  set A := M.map mid
  set B := N.map mid
  set E := B⁻¹ * (A - B)
  have hIE : 1 + E = B⁻¹ * A := by
    rw [show E = B⁻¹ * (A - B) from rfl, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdB,
      add_sub_cancel]
  have hE1 : B⁻¹ = (1 + E) * A⁻¹ := by
    rw [hIE, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdA, Matrix.mul_one]
  set rB := B⁻¹.map abs * N.map rad
  set Ea := E.map abs
  have hEa : ∀ i k, 0 ≤ Ea i k := fun _ _ ↦ abs_nonneg _
  have habs : ∀ i k, |(1 + E) i k| ≤ (1 + Ea) i k := fun i k ↦ by
    rcases eq_or_ne i k with rfl | hik
    · simp only [Matrix.add_apply, Matrix.one_apply_eq]
      exact (abs_add_le _ _).trans (by simp [Ea])
    · simp [Matrix.one_apply_ne hik, Ea]
  refine ⟨1 + Ea, fun i k ↦ ?_, fun v ↦ ?_, fun i k ↦ ?_⟩
  · rw [Matrix.add_apply]
    linarith [hEa i k]
  · rw [hE1, ← mulVec_mulVec]
    exact (abs_mulVec_le _ _).trans (mulVec_le_mulVec_of_le habs (abs_nonneg _))
  -- `|E| ≤ |B⁻¹| (rad M - rad N)`
  have h1 : Ea i k ≤ (B⁻¹.map abs * M.map rad) i k - rB i k := by
    rw [← Matrix.sub_apply, ← Matrix.mul_sub]
    refine (abs_mul_apply_le _ _ i k).trans (mul_apply_le_mul_apply_of_nonneg
      (fun _ _ ↦ abs_nonneg _) (fun j l ↦ ?_) i k)
    simpa [A, B, Matrix.sub_apply] using abs_mid_sub_mid_le (hNM j l)
  -- `|B⁻¹| rad M ≤ (I + |E|) r(M)`
  have h3 : (B⁻¹.map abs * M.map rad) i k ≤
      ((1 + Ea) * (A⁻¹.map abs * M.map rad)) i k := by
    rw [← Matrix.mul_assoc]
    refine mul_apply_le_mul_apply_of_nonneg_right (fun _ _ ↦ rad_nonneg _) (fun j l ↦ ?_) i k
    rw [Matrix.map_apply, hE1]
    exact (abs_mul_apply_le _ _ j l).trans (mul_apply_le_mul_apply_of_nonneg_right
      (fun _ _ ↦ abs_nonneg _) habs j l)
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply] at h1 h3 ⊢
  linarith

/-- **Krawczyk's monotonicity theorem** ([Neumaier, Theorem 4.1.12 (i)][Neumaier1990]): for a
strongly regular `M`, `N ⊆ M`, a real vector `b` and `u ≥ 0`,
`|Ǎ⁻¹ b| ≤ u - r(M) u` implies `|Ň⁻¹ b| ≤ u - r(N) u`, where `r(M) = |Ǎ⁻¹| rad M`. -/
theorem IsStronglyRegular.abs_inv_mulVec_le_of_le (h : IsStronglyRegular M)
    (hNM : ∀ i k, N i k ≤ M i k) {b u : n → ℝ} (hu : 0 ≤ u)
    (hb : |(M.map mid)⁻¹ *ᵥ b| ≤ u - ((M.map mid)⁻¹.map abs * M.map rad) *ᵥ u) :
    |(N.map mid)⁻¹ *ᵥ b| ≤ u - ((N.map mid)⁻¹.map abs * N.map rad) *ᵥ u := by
  obtain ⟨F, hF1, hFv, hF⟩ := h.exists_le_of_le hNM
  have hF0 : ∀ i k, 0 ≤ F i k := fun i k ↦ by
    rcases eq_or_ne i k with rfl | hik
    · exact zero_le_one.trans ((Matrix.one_apply_eq i).symm.trans_le (hF1 i i))
    · exact (Matrix.one_apply_ne hik).symm.trans_le (hF1 i k)
  have e : ∀ (P : Matrix n n ℝ), u - P *ᵥ u = (1 - P) *ᵥ u := fun P ↦ by
    rw [Matrix.sub_mulVec, one_mulVec]
  rw [e] at hb ⊢
  refine (hFv b).trans ((mulVec_le_mulVec_of_nonneg hF0 hb).trans ?_)
  rw [mulVec_mulVec]
  exact mulVec_le_mulVec_of_le hF hu

/-- **Krawczyk's monotonicity theorem** ([Neumaier, Theorem 4.1.12 (ii), (iii)][Neumaier1990]):
for a strongly regular `M`, `N ⊆ M` and a real vector `b`,
`(I - r(N))⁻¹ |Ň⁻¹ b| ≤ (I - r(M))⁻¹ |Ǎ⁻¹ b|` and `(I - r(N))⁻¹ ≤ (I - r(M))⁻¹`, where
`r(M) = |Ǎ⁻¹| rad M`. -/
theorem IsStronglyRegular.inv_one_sub_le_of_le (h : IsStronglyRegular M)
    (hNM : ∀ i k, N i k ≤ M i k) :
    (∀ b : n → ℝ, (1 - (N.map mid)⁻¹.map abs * N.map rad)⁻¹ *ᵥ |(N.map mid)⁻¹ *ᵥ b| ≤
      (1 - (M.map mid)⁻¹.map abs * M.map rad)⁻¹ *ᵥ |(M.map mid)⁻¹ *ᵥ b|) ∧
    ∀ i k, (1 - (N.map mid)⁻¹.map abs * N.map rad)⁻¹ i k ≤
      (1 - (M.map mid)⁻¹.map abs * M.map rad)⁻¹ i k := by
  have hMM := (isStronglyRegular_iff_isMMatrix.1 h).2
  have hNN := (isStronglyRegular_iff_isMMatrix.1 (h.mono hNM)).2
  set PA := 1 - (M.map mid)⁻¹.map abs * M.map rad
  set PB := 1 - (N.map mid)⁻¹.map abs * N.map rad
  have hdA := (Matrix.isUnit_iff_isUnit_det _).1 hMM.isUnit
  have hdB := (Matrix.isUnit_iff_isUnit_det _).1 hNN.isUnit
  refine ⟨fun b ↦ ?_, fun i k ↦ ?_⟩
  · set u := PA⁻¹ *ᵥ |(M.map mid)⁻¹ *ᵥ b|
    have hu : 0 ≤ u := mulVec_nonneg hMM.inv_nonneg (abs_nonneg _)
    have hPu : PA *ᵥ u = |(M.map mid)⁻¹ *ᵥ b| := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdA, one_mulVec]
    have h1 := h.abs_inv_mulVec_le_of_le hNM hu (b := b) (by
      rw [show u - _ = PA *ᵥ u by simp [PA, Matrix.sub_mulVec]]
      exact hPu.ge)
    rw [show u - _ = PB *ᵥ u by simp [PB, Matrix.sub_mulVec]] at h1
    have h2 := mulVec_le_mulVec_of_nonneg hNN.inv_nonneg h1
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdB, one_mulVec] at h2
  · obtain ⟨F, hF1, -, hF⟩ := h.exists_le_of_le hNM
    -- `I ≤ F = F (I - r(M)) (I - r(M))⁻¹ ≤ (I - r(N)) (I - r(M))⁻¹`
    have h1 : ∀ i k, (1 : Matrix n n ℝ) i k ≤ (PB * PA⁻¹) i k := fun i k ↦ by
      refine (hF1 i k).trans ?_
      have := mul_apply_le_mul_apply_of_nonneg_right hMM.inv_nonneg hF i k
      rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdA, Matrix.mul_one] at this
    have := mul_apply_le_mul_apply_of_nonneg hNN.inv_nonneg h1 i k
    rwa [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdB, Matrix.one_mul] at this

end StronglyRegular

/-! ### Krawczyk's iteration -/

section Krawczyk

/-- The **intersection** `X ∩ Y` of two intervals, with the convention that the result is `Y` if
`X` and `Y` do not meet (Krawczyk's iteration then keeps its current box). -/
noncomputable def inter (X Y : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  if h : max X.fst Y.fst ≤ min X.snd Y.snd then ⟨(max X.fst Y.fst, min X.snd Y.snd), h⟩ else Y

variable {X Y Z : NonemptyInterval ℝ}

/-- The intersection lies in its second argument. -/
theorem inter_le_right (X Y : NonemptyInterval ℝ) : inter X Y ≤ Y := by
  unfold inter
  split_ifs with h
  · exact NonemptyInterval.le_def.2 ⟨le_max_right _ _, min_le_right _ _⟩
  · exact le_rfl

/-- An interval contained in `X` and `Y` is contained in `X ∩ Y`. -/
theorem le_inter (hX : Z ≤ X) (hY : Z ≤ Y) : Z ≤ inter X Y := by
  rw [NonemptyInterval.le_def] at hX hY
  have h : max X.fst Y.fst ≤ min X.snd Y.snd :=
    max_le (le_min (hX.1.trans (Z.fst_le_snd.trans hX.2)) (hX.1.trans (Z.fst_le_snd.trans hY.2)))
      (le_min (hY.1.trans (Z.fst_le_snd.trans hX.2)) (hY.1.trans (Z.fst_le_snd.trans hY.2)))
  unfold inter
  split_ifs
  exact NonemptyInterval.le_def.2 ⟨max_le hX.1 hY.1, le_min hX.2 hY.2⟩

/-- If `X` and `Y` meet, `X ∩ Y` lies in `X`. -/
theorem inter_le_left (hX : Z ≤ X) (hY : Z ≤ Y) : inter X Y ≤ X := by
  rw [NonemptyInterval.le_def] at hX hY
  have h : max X.fst Y.fst ≤ min X.snd Y.snd :=
    max_le (le_min (hX.1.trans (Z.fst_le_snd.trans hX.2)) (hX.1.trans (Z.fst_le_snd.trans hY.2)))
      (le_min (hY.1.trans (Z.fst_le_snd.trans hX.2)) (hY.1.trans (Z.fst_le_snd.trans hY.2)))
  unfold inter
  split_ifs
  exact NonemptyInterval.le_def.2 ⟨le_max_left _ _, min_le_left _ _⟩

/-- A point of a finite sum of intervals is a sum of points of the summands: interval addition is
exact. -/
theorem exists_eq_sum_of_mem_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {F : ι → NonemptyInterval ℝ} {y : ℝ} (h : y ∈ ∑ j ∈ s, F j) :
    ∃ f : ι → ℝ, (∀ j ∈ s, f j ∈ F j) ∧ ∑ j ∈ s, f j = y := by
  induction s using Finset.induction_on generalizing y with
  | empty =>
    rw [Finset.sum_empty, show (0 : NonemptyInterval ℝ) = .pure 0 from rfl,
      NonemptyInterval.mem_pure] at h
    exact ⟨0, by simp, by simp [h]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← SetLike.mem_coe, coe_add] at h
    obtain ⟨x, hx, y', hy', rfl⟩ := Set.mem_add.1 h
    obtain ⟨f, hf, hfs⟩ := ih hy'
    have hne : ∀ j ∈ s, j ≠ a := fun j hj hja ↦ ha (hja ▸ hj)
    refine ⟨Function.update f a x, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        exact hx
      · rw [Function.update_of_ne (hne j hj)]
        exact hf j hj
    · rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl fun j hj ↦
        Function.update_of_ne (hne j hj) x f, hfs]

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n (NonemptyInterval ℝ)}
  {b : n → NonemptyInterval ℝ} {C : Matrix n n ℝ}

/-- **The residual form of the hull** ([Neumaier, Lemma 4.2.1][Neumaier1990], (2) there): for a
regular `M` and a real vector `x̃`, `Mᴴ b ⊆ x̃ + Mᴴ (b - M x̃)`. -/
theorem hull_le_add_hull_sub (hM : IntervalArith.IsRegular M) (b : n → NonemptyInterval ℝ)
    (x : n → ℝ) :
    hull M b hM ≤ fun i ↦ .pure (x i) +
      hull M (b - mulVec M fun k ↦ .pure (x k)) hM i := by
  rw [hull_le_iff]
  rintro y ⟨A, hA, hAy⟩
  have hyx : y - x ∈ solutionSet M (b - mulVec M fun k ↦ .pure (x k)) := by
    refine ⟨A, hA, mem_box.2 fun i ↦ ?_⟩
    rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply]
    exact NonemptyInterval.sub_mem_sub _ _ (mem_box.1 hAy i)
      (mem_box.1 (mulVec_mem_box hA (mem_box.2 fun k ↦ NonemptyInterval.mem_pure_self _)) i)
  refine mem_box.2 fun i ↦ ?_
  have := add_mem_add (NonemptyInterval.mem_pure_self (x i))
    (mem_box.1 (solutionSet_subset_box_hull hM hyx) i)
  rwa [Pi.sub_apply, add_sub_cancel] at this

/-- **An enclosure of linear approximation order** ([Neumaier, Section 4.2][Neumaier1990], (3)
there): if `⟨C M⟩ u ≥ v > 0` for some `u ≥ 0`, then for every real vector `x̃`,
`Mᴴ b ⊆ x̃ + ‖C (b - M x̃)‖ᵥ [-u, u]`. Neumaier asks for `u > 0`. -/
theorem hull_le_add_symmInterval {u v : n → ℝ} (hu : 0 ≤ u) (hv : ∀ i, 0 < v i)
    (huv : v ≤ comparison (matMul (C.map .pure) M) *ᵥ u) (hM : IntervalArith.IsRegular M)
    (b : n → NonemptyInterval ℝ) (x : n → ℝ) :
    hull M b hM ≤ fun i ↦ .pure (x i) + symmInterval
      (scaledNorm v (mag ∘ mulVec (C.map .pure) (b - mulVec M fun k ↦ .pure (x k))) * u i) := by
  have h1 := hull_le_symmInterval_of_matMul_matMul (C' := 1) hu hv
    (by rwa [matMul_map_pure_one]) hM (b - mulVec M fun k ↦ .pure (x k))
  simp only [one_map_abs, one_mulVec] at h1
  exact (hull_le_add_hull_sub hM b x).trans fun i ↦ add_mono le_rfl (h1 i)

omit [Fintype n] in
/-- The entries of the identity interval matrix are thin. -/
theorem one_apply_eq_pure (i k : n) :
    (1 : Matrix n n (NonemptyInterval ℝ)) i k = .pure ((1 : Matrix n n ℝ) i k) := by
  rw [← map_pure_one, Matrix.map_apply]

/-- **Exactness of `C b`**: every point of `(C b)ᵢ` is `(C y)ᵢ` for some `y ∈ b`. -/
theorem exists_mulVec_eq_of_mem {i : n} {y : ℝ} (hy : y ∈ mulVec (C.map .pure) b i) :
    ∃ z ∈ box b, (C *ᵥ z) i = y := by
  obtain ⟨f, hf, hfs⟩ := exists_eq_sum_of_mem_sum hy
  have hk : ∀ k, ∃ z ∈ b k, C i k * z = f k := fun k ↦ by
    have := hf k (Finset.mem_univ k)
    rw [Matrix.map_apply, ← SetLike.mem_coe, coe_mul, NonemptyInterval.coe_pure] at this
    obtain ⟨c, hc, z, hz, hcz⟩ := this
    rw [Set.mem_singleton_iff] at hc
    exact ⟨z, hz, hc ▸ hcz⟩
  choose z hz hzf using hk
  exact ⟨z, mem_box.2 hz, by simp only [Matrix.mulVec, dotProduct, hzf, hfs]⟩

/-- **Exactness of `(C M - I) z`** ([Neumaier, Theorem 4.2.4][Neumaier1990], proof): every point of
`((C M - I) z)ᵢ` is `((C A - I) y)ᵢ` for some `A ∈ M` and `y ∈ z`. -/
theorem exists_matMul_sub_one_mulVec_eq_of_mem {z : n → NonemptyInterval ℝ} {i : n} {y : ℝ}
    (hy : y ∈ mulVec (matMul (C.map .pure) M - 1) z i) :
    ∃ A ∈ matrixBox M, ∃ w ∈ box z, ((C * A - 1) *ᵥ w) i = y := by
  obtain ⟨f, hf, hfs⟩ := exists_eq_sum_of_mem_sum hy
  have hk : ∀ k, ∃ e ∈ (matMul (C.map .pure) M - 1) i k, ∃ w ∈ z k, e * w = f k := fun k ↦ by
    have := hf k (Finset.mem_univ k)
    rw [← SetLike.mem_coe, coe_mul] at this
    obtain ⟨e, he, w, hw, hew⟩ := this
    exact ⟨e, he, w, hw, hew⟩
  choose e he w hw hew using hk
  have ha : ∀ k, ∃ a : n → ℝ, (∀ j, a j ∈ M j k) ∧
      ∑ j, C i j * a j = e k + (1 : Matrix n n ℝ) i k := fun k ↦ by
    have h1 := he k
    rw [Matrix.sub_apply, one_apply_eq_pure, mem_sub_pure_iff] at h1
    obtain ⟨g, hg, hgs⟩ := exists_eq_sum_of_mem_sum h1
    have hj : ∀ j, ∃ a ∈ M j k, C i j * a = g j := fun j ↦ by
      have := hg j (Finset.mem_univ j)
      rw [Matrix.map_apply, ← SetLike.mem_coe, coe_mul, NonemptyInterval.coe_pure] at this
      obtain ⟨c, hc, a, ha, hca⟩ := this
      rw [Set.mem_singleton_iff] at hc
      exact ⟨a, ha, hc ▸ hca⟩
    choose a ha hag using hj
    exact ⟨a, ha, by simp only [hag, hgs]⟩
  choose a ha has using ha
  set A : Matrix n n ℝ := Matrix.of fun j k ↦ a k j
  refine ⟨A, fun j k ↦ ha k j, w, mem_box.2 hw, ?_⟩
  have hrow : ∀ k, (C * A - 1) i k = e k := fun k ↦ by
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [A, Matrix.of_apply, has, add_sub_cancel_right]
  simp only [Matrix.mulVec, dotProduct, hrow, hew, hfs]

/-- `C A - I ∈ C M - I` for `A ∈ M`. -/
theorem mul_sub_one_mem_matrixBox {A : Matrix n n ℝ} (hA : A ∈ matrixBox M) :
    C * A - 1 ∈ matrixBox (matMul (C.map .pure) M - 1) := fun i k ↦ by
  rw [Matrix.sub_apply, Matrix.sub_apply, one_apply_eq_pure]
  exact NonemptyInterval.sub_mem_sub _ _
    (mul_mem_matrixBox_matMul (mem_matrixBox_map_pure C) hA i k)
    (NonemptyInterval.mem_pure_self _)

/-- **The hull stays in the Krawczyk operator** ([Neumaier, Section 4.2][Neumaier1990], (4)
there): if `Mᴴ b ⊆ z`, then `Mᴴ b ⊆ C b - (C M - I) z`. -/
theorem hull_le_krawczyk (hM : IntervalArith.IsRegular M) {z : n → NonemptyInterval ℝ}
    (hz : hull M b hM ≤ z) :
    hull M b hM ≤ mulVec (C.map .pure) b - mulVec (matMul (C.map .pure) M - 1) z := by
  rw [hull_le_iff]
  rintro x ⟨A, hA, hAx⟩
  have hx : x ∈ box z := box_mono hz (solutionSet_subset_box_hull hM ⟨A, hA, hAx⟩)
  have hE := mul_sub_one_mem_matrixBox (C := C) hA
  have e : x = C *ᵥ (A *ᵥ x) - (C * A - 1) *ᵥ x := by
    rw [Matrix.sub_mulVec, one_mulVec, mulVec_mulVec, sub_sub_cancel]
  rw [e]
  refine mem_box.2 fun i ↦ NonemptyInterval.sub_mem_sub _ _ ?_ ?_
  · exact mem_box.1 (mulVec_mem_box (mem_matrixBox_map_pure C) hAx) i
  · exact mem_box.1 (mulVec_mem_box hE hx) i

/-- One step `z ↦ (C b - (C M - I) z) ∩ z` of **Krawczyk's iteration** for the linear interval
equation `M x = b` with the preconditioner `C` ([Neumaier, Section 4.2][Neumaier1990], (5) there).
-/
noncomputable def krawczykStep (C : Matrix n n ℝ) (M : Matrix n n (NonemptyInterval ℝ))
    (b z : n → NonemptyInterval ℝ) : n → NonemptyInterval ℝ :=
  fun i ↦ inter (mulVec (C.map .pure) b i - mulVec (matMul (C.map .pure) M - 1) z i) (z i)

/-- The iterates `z⁰ = x`, `zˡ⁺¹ = (C b - (C M - I) zˡ) ∩ zˡ` of **Krawczyk's iteration**
([Neumaier, Section 4.2][Neumaier1990], (5) there). -/
noncomputable def krawczykIter (C : Matrix n n ℝ) (M : Matrix n n (NonemptyInterval ℝ))
    (b x : n → NonemptyInterval ℝ) (l : ℕ) : n → NonemptyInterval ℝ :=
  (krawczykStep C M b)^[l] x

variable {x : n → NonemptyInterval ℝ}

/-- The iteration starts at `x`. -/
@[simp]
theorem krawczykIter_zero : krawczykIter C M b x 0 = x := rfl

/-- One step of the iteration. -/
theorem krawczykIter_succ (l : ℕ) :
    krawczykIter C M b x (l + 1) = krawczykStep C M b (krawczykIter C M b x l) :=
  Function.iterate_succ_apply' _ _ _

/-- **The iterates are nested** ([Neumaier, Section 4.2][Neumaier1990]). -/
theorem krawczykIter_succ_le (l : ℕ) : krawczykIter C M b x (l + 1) ≤ krawczykIter C M b x l := by
  rw [krawczykIter_succ]
  exact fun i ↦ inter_le_right _ _

/-- The iterates are nested. -/
theorem krawczykIter_anti : Antitone (krawczykIter C M b x) :=
  antitone_nat_of_succ_le krawczykIter_succ_le

/-- **Every iterate encloses the hull** ([Neumaier, Section 4.2][Neumaier1990], (6) there): if
`Mᴴ b ⊆ x`, then `Mᴴ b ⊆ zˡ` for all `l`. -/
theorem hull_le_krawczykIter (hM : IntervalArith.IsRegular M) (hx : hull M b hM ≤ x) (l : ℕ) :
    hull M b hM ≤ krawczykIter C M b x l := by
  induction l with
  | zero => exact hx
  | succ l ih =>
    rw [krawczykIter_succ]
    exact fun i ↦ le_inter (hull_le_krawczyk (C := C) hM ih i) (ih i)

/-- If the hull lies in the iterates, the step is the plain intersection: its lower endpoint is at
least that of `C b - (C M - I) zˡ`. -/
theorem krawczykStep_le (hM : IntervalArith.IsRegular M) {z : n → NonemptyInterval ℝ}
    (hz : hull M b hM ≤ z) :
    krawczykStep C M b z ≤ mulVec (C.map .pure) b - mulVec (matMul (C.map .pure) M - 1) z :=
  fun i ↦ inter_le_left (hull_le_krawczyk (C := C) hM hz i) (hz i)

/-- The lower endpoints of the iterates lie below the upper endpoints of all iterates. -/
theorem fst_krawczykIter_le_snd (i : n) (l m : ℕ) :
    (krawczykIter C M b x l i).fst ≤ (krawczykIter C M b x m i).snd := by
  have h1 := krawczykIter_anti (C := C) (M := M) (b := b) (x := x) (le_max_left l m) i
  have h2 := krawczykIter_anti (C := C) (M := M) (b := b) (x := x) (le_max_right l m) i
  rw [NonemptyInterval.le_def] at h1 h2
  exact h1.1.trans ((krawczykIter C M b x (max l m) i).fst_le_snd.trans h2.2)

/-- The **limit of Krawczyk's iteration**, the intersection of the nested iterates
([Neumaier, Theorem 4.2.4][Neumaier1990]). -/
noncomputable def krawczykLimit (C : Matrix n n ℝ) (M : Matrix n n (NonemptyInterval ℝ))
    (b x : n → NonemptyInterval ℝ) : n → NonemptyInterval ℝ :=
  fun i ↦ ⟨(⨆ l, (krawczykIter C M b x l i).fst, ⨅ l, (krawczykIter C M b x l i).snd),
    ciSup_le fun l ↦ le_ciInf fun m ↦ fst_krawczykIter_le_snd i l m⟩

/-- The lower endpoints of the iterates are bounded above. -/
theorem bddAbove_fst_krawczykIter (i : n) :
    BddAbove (Set.range fun l ↦ (krawczykIter C M b x l i).fst) :=
  ⟨(x i).snd, by rintro _ ⟨l, rfl⟩; exact fst_krawczykIter_le_snd i l 0⟩

/-- The upper endpoints of the iterates are bounded below. -/
theorem bddBelow_snd_krawczykIter (i : n) :
    BddBelow (Set.range fun l ↦ (krawczykIter C M b x l i).snd) :=
  ⟨(x i).fst, by rintro _ ⟨l, rfl⟩; exact fst_krawczykIter_le_snd i 0 l⟩

/-- The limit lies in every iterate. -/
theorem krawczykLimit_le (l : ℕ) : krawczykLimit C M b x ≤ krawczykIter C M b x l := fun i ↦
  NonemptyInterval.le_def.2 ⟨le_ciSup (bddAbove_fst_krawczykIter i) l,
    ciInf_le (bddBelow_snd_krawczykIter i) l⟩

/-- The limit is the largest interval vector in all iterates. -/
theorem le_krawczykLimit {z : n → NonemptyInterval ℝ} (h : ∀ l, z ≤ krawczykIter C M b x l) :
    z ≤ krawczykLimit C M b x := fun i ↦
  NonemptyInterval.le_def.2 ⟨ciSup_le fun l ↦ (NonemptyInterval.le_def.1 (h l i)).1,
    le_ciInf fun l ↦ (NonemptyInterval.le_def.1 (h l i)).2⟩

/-- The lower endpoints of the iterates converge to those of the limit. -/
theorem tendsto_fst_krawczykIter (i : n) :
    Tendsto (fun l ↦ (krawczykIter C M b x l i).fst) atTop (𝓝 (krawczykLimit C M b x i).fst) :=
  tendsto_atTop_ciSup (fun _ _ hlm ↦ (NonemptyInterval.le_def.1 (krawczykIter_anti hlm i)).1)
    (bddAbove_fst_krawczykIter i)

/-- The upper endpoints of the iterates converge to those of the limit. -/
theorem tendsto_snd_krawczykIter (i : n) :
    Tendsto (fun l ↦ (krawczykIter C M b x l i).snd) atTop (𝓝 (krawczykLimit C M b x i).snd) :=
  tendsto_atTop_ciInf (fun _ _ hlm ↦ (NonemptyInterval.le_def.1 (krawczykIter_anti hlm i)).2)
    (bddBelow_snd_krawczykIter i)

/-! ### The limit of Krawczyk's iteration -/

omit [Fintype n] [DecidableEq n] in
/-- The lower endpoint of `X Y` depends continuously on the endpoints of `Y`. -/
theorem tendsto_fst_mul {X : NonemptyInterval ℝ} {Y : ℕ → NonemptyInterval ℝ}
    {Y' : NonemptyInterval ℝ} (h1 : Tendsto (fun l ↦ (Y l).fst) atTop (𝓝 Y'.fst))
    (h2 : Tendsto (fun l ↦ (Y l).snd) atTop (𝓝 Y'.snd)) :
    Tendsto (fun l ↦ (mul X (Y l)).fst) atTop (𝓝 (mul X Y').fst) :=
  ((h1.const_mul X.fst).min (h2.const_mul X.fst)).min
    ((h1.const_mul X.snd).min (h2.const_mul X.snd))

omit [Fintype n] [DecidableEq n] in
/-- The upper endpoint of `X Y` depends continuously on the endpoints of `Y`. -/
theorem tendsto_snd_mul {X : NonemptyInterval ℝ} {Y : ℕ → NonemptyInterval ℝ}
    {Y' : NonemptyInterval ℝ} (h1 : Tendsto (fun l ↦ (Y l).fst) atTop (𝓝 Y'.fst))
    (h2 : Tendsto (fun l ↦ (Y l).snd) atTop (𝓝 Y'.snd)) :
    Tendsto (fun l ↦ (mul X (Y l)).snd) atTop (𝓝 (mul X Y').snd) :=
  ((h1.const_mul X.fst).max (h2.const_mul X.fst)).max
    ((h1.const_mul X.snd).max (h2.const_mul X.snd))

omit [DecidableEq n] in
/-- The lower endpoints of `E Z` depend continuously on the endpoints of `Z`. -/
theorem tendsto_fst_mulVec (E : Matrix n n (NonemptyInterval ℝ)) {Z : ℕ → n → NonemptyInterval ℝ}
    {Z' : n → NonemptyInterval ℝ} (h1 : ∀ k, Tendsto (fun l ↦ (Z l k).fst) atTop (𝓝 (Z' k).fst))
    (h2 : ∀ k, Tendsto (fun l ↦ (Z l k).snd) atTop (𝓝 (Z' k).snd)) (i : n) :
    Tendsto (fun l ↦ (mulVec E (Z l) i).fst) atTop (𝓝 (mulVec E Z' i).fst) := by
  simp only [mulVec, fst_sum]
  exact tendsto_finsetSum _ fun k _ ↦ tendsto_fst_mul (h1 k) (h2 k)

omit [DecidableEq n] in
/-- The upper endpoints of `E Z` depend continuously on the endpoints of `Z`. -/
theorem tendsto_snd_mulVec (E : Matrix n n (NonemptyInterval ℝ)) {Z : ℕ → n → NonemptyInterval ℝ}
    {Z' : n → NonemptyInterval ℝ} (h1 : ∀ k, Tendsto (fun l ↦ (Z l k).fst) atTop (𝓝 (Z' k).fst))
    (h2 : ∀ k, Tendsto (fun l ↦ (Z l k).snd) atTop (𝓝 (Z' k).snd)) (i : n) :
    Tendsto (fun l ↦ (mulVec E (Z l) i).snd) atTop (𝓝 (mulVec E Z' i).snd) := by
  simp only [mulVec, snd_sum]
  exact tendsto_finsetSum _ fun k _ ↦ tendsto_snd_mul (h1 k) (h2 k)

/-- **The limit of Krawczyk's iteration lies in its Krawczyk operator**
([Neumaier, Theorem 4.2.4][Neumaier1990], (14) there, first inclusion): if `Mᴴ b ⊆ x`, the limit
`z` satisfies `z ⊆ C b - (C M - I) z`. -/
theorem krawczykLimit_le_krawczyk (hM : IntervalArith.IsRegular M) (hx : hull M b hM ≤ x) :
    krawczykLimit C M b x ≤
      mulVec (C.map .pure) b - mulVec (matMul (C.map .pure) M - 1) (krawczykLimit C M b x) := by
  intro i
  have hst : ∀ l, krawczykIter C M b x (l + 1) i ≤ (mulVec (C.map .pure) b -
      mulVec (matMul (C.map .pure) M - 1) (krawczykIter C M b x l) :
        n → NonemptyInterval ℝ) i := fun l ↦ by
    rw [krawczykIter_succ]
    exact krawczykStep_le hM (hull_le_krawczykIter hM hx l) i
  have hf := tendsto_fst_mulVec (matMul (C.map .pure) M - 1) (Z := krawczykIter C M b x)
    tendsto_fst_krawczykIter tendsto_snd_krawczykIter i
  have hs := tendsto_snd_mulVec (matMul (C.map .pure) M - 1) (Z := krawczykIter C M b x)
    tendsto_fst_krawczykIter tendsto_snd_krawczykIter i
  have hl1 := (tendsto_fst_krawczykIter (C := C) (M := M) (b := b) (x := x) i).comp
    (tendsto_add_atTop_nat 1)
  have hl2 := (tendsto_snd_krawczykIter (C := C) (M := M) (b := b) (x := x) i).comp
    (tendsto_add_atTop_nat 1)
  rw [NonemptyInterval.le_def, Pi.sub_apply, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub]
  constructor
  · refine le_of_tendsto_of_tendsto' (hs.const_sub _) hl1 fun l ↦ ?_
    have := (NonemptyInterval.le_def.1 (hst l)).1
    rw [Pi.sub_apply, NonemptyInterval.fst_sub] at this
    exact this
  · refine le_of_tendsto_of_tendsto' hl2 (hf.const_sub _) fun l ↦ ?_
    have := (NonemptyInterval.le_def.1 (hst l)).2
    rw [Pi.sub_apply, NonemptyInterval.snd_sub] at this
    exact this

/-- The key step in the proof of [Neumaier, Theorem 4.2.4][Neumaier1990]: if `y₁ ∈ (C b)ᵢ` and
`y₂ ∈ ((C M - I) z)ᵢ`, then `y₁ - y₂` is within `(|C M - I| d)ᵢ` of the `i`-th coordinate of a
point of `Mᴴ b`, for every `d` with `sup Mᴴ b - inf z ≤ d` and `sup z - inf Mᴴ b ≤ d`. -/
theorem exists_abs_sub_le_of_mem (hM : IntervalArith.IsRegular M)
    {z : n → NonemptyInterval ℝ} {d : n → ℝ}
    (hd : ∀ k, (hull M b hM k).snd - (z k).fst ≤ d k ∧ (z k).snd - (hull M b hM k).fst ≤ d k)
    {i : n} {y₁ y₂ : ℝ} (h₁ : y₁ ∈ mulVec (C.map .pure) b i)
    (h₂ : y₂ ∈ mulVec (matMul (C.map .pure) M - 1) z i) :
    ∃ t ∈ box (hull M b hM), |y₁ - y₂ - t i| ≤
      ((matMul (C.map .pure) M - 1).map mag *ᵥ d) i := by
  obtain ⟨bt, hbt, hb1⟩ := exists_mulVec_eq_of_mem h₁
  obtain ⟨A, hA, w, hw, hAw⟩ := exists_matMul_sub_one_mulVec_eq_of_mem h₂
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (hM.isUnit hA)
  obtain ⟨t, rfl⟩ : ∃ t, bt = A *ᵥ t :=
    ⟨A⁻¹ *ᵥ bt, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]⟩
  have ht : t ∈ box (hull M b hM) := solutionSet_subset_box_hull hM ⟨A, hA, hbt⟩
  refine ⟨t, ht, ?_⟩
  have e : y₁ - y₂ - t i = ((C * A - 1) *ᵥ (t - w)) i := by
    rw [← hb1, ← hAw]
    simp only [Matrix.sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, Pi.sub_apply]
    ring
  rw [e]
  have hE := mul_sub_one_mem_matrixBox (C := C) hA
  refine (abs_mulVec_le _ _ i).trans ((mulVec_le_mulVec_of_le
    (fun j k ↦ abs_le_mag (hE j k)) (abs_nonneg _) i).trans
    (mulVec_le_mulVec_of_nonneg (fun _ _ ↦ mag_nonneg _) (fun k ↦ ?_) i))
  have h1 := NonemptyInterval.mem_def.1 (mem_box.1 ht k)
  have h2 := NonemptyInterval.mem_def.1 (mem_box.1 hw k)
  rw [Pi.abs_apply, Pi.sub_apply, abs_le]
  constructor <;> linarith [hd k]

omit [DecidableEq n] in
/-- The radius is monotone. -/
theorem rad_le_rad {X Y : NonemptyInterval ℝ} (h : X ≤ Y) : rad X ≤ rad Y := by
  have := NonemptyInterval.le_def.1 h
  unfold rad
  linarith

omit [DecidableEq n] in
/-- The scaled norm of the radius is monotone. -/
theorem scaledNorm_rad_le_scaledNorm_rad {u : n → ℝ} (hu : ∀ i, 0 < u i)
    {X Y : n → NonemptyInterval ℝ} (h : X ≤ Y) :
    scaledNorm u (fun i ↦ rad (X i)) ≤ scaledNorm u (fun i ↦ rad (Y i)) := by
  rw [scaledNorm_le_iff hu (scaledNorm_nonneg hu _)]
  intro i
  have := abs_le_scaledNorm_mul hu (fun i ↦ rad (Y i)) i
  rw [abs_of_nonneg (rad_nonneg _)] at this ⊢
  exact (rad_le_rad (h i)).trans this

/-- **The radius bound of Krawczyk's method** ([Neumaier, Theorem 4.2.4][Neumaier1990], (13)
there, proof): if `‖C M - I‖ᵤ ≤ β < 1` for some `u > 0`, every interval vector `z` with
`Mᴴ b ⊆ z ⊆ C b - (C M - I) z` satisfies `‖rad z‖ᵤ ≤ (1 + β) / (1 - β) ‖rad Mᴴ b‖ᵤ`. -/
theorem scaledNorm_rad_le_of_le_krawczyk (hM : IntervalArith.IsRegular M) {u : n → ℝ}
    (hu : ∀ i, 0 < u i) {β : ℝ} (hβ : β < 1)
    (hE : matrixScaledNorm u (matMul (C.map .pure) M - 1) ≤ β) {z : n → NonemptyInterval ℝ}
    (hz : hull M b hM ≤ z)
    (hzK : z ≤ mulVec (C.map .pure) b - mulVec (matMul (C.map .pure) M - 1) z) :
    scaledNorm u (fun i ↦ rad (z i)) ≤
      (1 + β) / (1 - β) * scaledNorm u (fun i ↦ rad (hull M b hM i)) := by
  obtain ⟨q, hq⟩ : ∃ q : n → ℝ, ∀ k,
      q k = max ((hull M b hM k).fst - (z k).fst) ((z k).snd - (hull M b hM k).snd) :=
    ⟨_, fun _ ↦ rfl⟩
  have hq1 : ∀ k, (hull M b hM k).fst - (z k).fst ≤ q k := fun k ↦ (hq k) ▸ le_max_left _ _
  have hq2 : ∀ k, (z k).snd - (hull M b hM k).snd ≤ q k := fun k ↦ (hq k) ▸ le_max_right _ _
  have hq0 : ∀ k, 0 ≤ q k := fun k ↦ by
    have := NonemptyInterval.le_def.1 (hz k)
    linarith [hq1 k]
  have hd : ∀ k, (hull M b hM k).snd - (z k).fst ≤ 2 * rad (hull M b hM k) + q k ∧
      (z k).snd - (hull M b hM k).fst ≤ 2 * rad (hull M b hM k) + q k := fun k ↦ by
    unfold rad
    constructor <;> linarith [hq1 k, hq2 k]
  have hkey : ∀ i, q i ≤ ((matMul (C.map .pure) M - 1).map mag *ᵥ
      fun k ↦ 2 * rad (hull M b hM k) + q k) i := fun i ↦ by
    have hzi := NonemptyInterval.le_def.1 (hzK i)
    rw [Pi.sub_apply, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub] at hzi
    obtain ⟨t1, ht1, e1⟩ := exists_abs_sub_le_of_mem hM hd (fst_mem (mulVec (C.map .pure) b i))
      (snd_mem (mulVec (matMul (C.map .pure) M - 1) z i))
    obtain ⟨t2, ht2, e2⟩ := exists_abs_sub_le_of_mem hM hd (snd_mem (mulVec (C.map .pure) b i))
      (fst_mem (mulVec (matMul (C.map .pure) M - 1) z i))
    have m1 := NonemptyInterval.mem_def.1 (mem_box.1 ht1 i)
    have m2 := NonemptyInterval.mem_def.1 (mem_box.1 ht2 i)
    rw [abs_le] at e1 e2
    rw [hq i]
    exact max_le (by linarith) (by linarith)
  have hβ0 : 0 ≤ β := (scaledNorm_nonneg hu _).trans hE
  obtain ⟨r, hr⟩ : ∃ r, r = scaledNorm u (fun i ↦ rad (hull M b hM i)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = scaledNorm u q := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ scaledNorm_nonneg hu _
  have hs0 : 0 ≤ s := hs ▸ scaledNorm_nonneg hu _
  have hrad : ∀ k, rad (hull M b hM k) ≤ r * u k := fun k ↦ by
    have := abs_le_scaledNorm_mul hu (fun i ↦ rad (hull M b hM i)) k
    rwa [abs_of_nonneg (rad_nonneg _), ← hr] at this
  have hqs : ∀ k, q k ≤ s * u k := fun k ↦ by
    have := abs_le_scaledNorm_mul hu q k
    rwa [abs_of_nonneg (hq0 k), ← hs] at this
  have hdu : (fun k ↦ 2 * rad (hull M b hM k) + q k) ≤ (2 * r + s) • u := fun k ↦ by
    rw [Pi.smul_apply, smul_eq_mul]
    nlinarith [hrad k, hqs k]
  have hsle : s ≤ (2 * r + s) * β := by
    rw [hs, scaledNorm_le_iff hu (mul_nonneg (by linarith) hβ0)]
    intro i
    rw [abs_of_nonneg (hq0 i)]
    have h1 := mulVec_le_mulVec_of_nonneg
      (P := (matMul (C.map .pure) M - 1).map mag) (fun _ _ ↦ mag_nonneg _) hdu i
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
    have h2 := (mag_mulVec_le_matrixScaledNorm hu (matMul (C.map .pure) M - 1) i).trans
      (mul_le_mul_of_nonneg_right hE (hu i).le)
    calc q i ≤ _ := (hkey i).trans h1
      _ ≤ (2 * r + s) * (β * u i) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by rw [← hs]; ring
  have hradz : scaledNorm u (fun i ↦ rad (z i)) ≤ r + s := by
    rw [scaledNorm_le_iff hu (by linarith)]
    intro i
    rw [abs_of_nonneg (rad_nonneg _)]
    have : rad (z i) ≤ rad (hull M b hM i) + q i := by
      unfold rad
      linarith [hq1 i, hq2 i]
    nlinarith [hrad i, hqs i]
  refine hradz.trans ?_
  rw [← hr, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **The radius bound of Krawczyk's method** ([Neumaier, Theorem 4.2.4][Neumaier1990], (13)
there): if `‖C M - I‖ᵤ ≤ β < 1` for some `u > 0` and `Mᴴ b ⊆ x`, the limit `z` of Krawczyk's
iteration satisfies `‖rad Mᴴ b‖ᵤ ≤ ‖rad z‖ᵤ ≤ (1 + β) / (1 - β) ‖rad Mᴴ b‖ᵤ`. The radius of the
limit overestimates that of the hull by a factor independent of `b`. (The regularity of `M`
follows from the norm condition,
`ConvexAnalysis.IntervalArith.isStronglyRegular_of_matrixScaledNorm_lt_one`.) -/
theorem scaledNorm_rad_krawczykLimit (hM : IntervalArith.IsRegular M) {u : n → ℝ}
    (hu : ∀ i, 0 < u i) {β : ℝ} (hβ : β < 1)
    (hE : matrixScaledNorm u (matMul (C.map .pure) M - 1) ≤ β) (hx : hull M b hM ≤ x) :
    scaledNorm u (fun i ↦ rad (hull M b hM i)) ≤
        scaledNorm u (fun i ↦ rad (krawczykLimit C M b x i)) ∧
      scaledNorm u (fun i ↦ rad (krawczykLimit C M b x i)) ≤
        (1 + β) / (1 - β) * scaledNorm u (fun i ↦ rad (hull M b hM i)) := by
  have hz := le_krawczykLimit (C := C) fun l ↦ hull_le_krawczykIter hM hx l
  exact ⟨scaledNorm_rad_le_scaledNorm_rad hu hz,
    scaledNorm_rad_le_of_le_krawczyk hM hu hβ hE hz (krawczykLimit_le_krawczyk hM hx)⟩

/-- **The preconditioned hull overestimates little** ([Neumaier, Corollary 4.2.5][Neumaier1990]):
if `‖C M - I‖ᵤ ≤ β < 1` for some `u > 0`, then
`‖rad Mᴴ b‖ᵤ ≤ ‖rad (C M)ᴴ (C b)‖ᵤ ≤ (1 + β) / (1 - β) ‖rad Mᴴ b‖ᵤ`. (Both regularity assumptions
follow from the norm condition.) -/
theorem scaledNorm_rad_hull_matMul (hM : IntervalArith.IsRegular M)
    (hC : IntervalArith.IsRegular (matMul (C.map .pure) M)) {u : n → ℝ}
    (hu : ∀ i, 0 < u i) {β : ℝ} (hβ : β < 1)
    (hE : matrixScaledNorm u (matMul (C.map .pure) M - 1) ≤ β) :
    scaledNorm u (fun i ↦ rad (hull M b hM i)) ≤
        scaledNorm u (fun i ↦ rad (hull _ (mulVec (C.map .pure) b) hC i)) ∧
      scaledNorm u (fun i ↦ rad (hull _ (mulVec (C.map .pure) b) hC i)) ≤
        (1 + β) / (1 - β) * scaledNorm u (fun i ↦ rad (hull M b hM i)) := by
  have hz := hull_le_hull_matMul hM hC b
  have hzK := hull_le_krawczyk (C := 1) (b := mulVec (C.map .pure) b) hC le_rfl
  rw [mulVec_one_map_pure, one_map_pure_matMul] at hzK
  exact ⟨scaledNorm_rad_le_scaledNorm_rad hu hz,
    scaledNorm_rad_le_of_le_krawczyk hM hu hβ hE hz hzK⟩

omit [Fintype n] [DecidableEq n] in
/-- Inclusion isotonicity of interval subtraction. -/
theorem sub_mono {X X' Y Y' : NonemptyInterval ℝ} (hX : X ≤ X') (hY : Y ≤ Y') :
    X - Y ≤ X' - Y' := by
  rw [NonemptyInterval.le_def] at hX hY ⊢
  rw [NonemptyInterval.fst_sub, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
    NonemptyInterval.snd_sub]
  constructor <;> linarith [hX.1, hX.2, hY.1, hY.2]

omit [Fintype n] [DecidableEq n] in
/-- The magnitude is at most `r` if every point has absolute value at most `r`. -/
theorem mag_le_of_forall {X : NonemptyInterval ℝ} {r : ℝ} (h : ∀ y ∈ X, |y| ≤ r) : mag X ≤ r :=
  max_le (h _ (fst_mem X)) (h _ (snd_mem X))

omit [DecidableEq n] in
/-- `|E z| ≤ |E| |z|` for an interval matrix `E` and an interval vector `z`. -/
theorem mag_mulVec_le (E : Matrix n n (NonemptyInterval ℝ)) (z : n → NonemptyInterval ℝ)
    (i : n) : mag (mulVec E z i) ≤ (E.map mag *ᵥ (mag ∘ z)) i := by
  classical
  refine mag_le_of_forall fun y hy ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_eq_sum_of_mem_sum hy
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have := hf k (Finset.mem_univ k)
  rw [← SetLike.mem_coe, coe_mul] at this
  obtain ⟨e, he, w, hw, hew⟩ := this
  rw [← hew]
  simp only [abs_mul, Matrix.map_apply, Function.comp_apply]
  exact mul_le_mul (abs_le_mag he) (abs_le_mag hw) (abs_nonneg _) (mag_nonneg _)

omit [Fintype n] [DecidableEq n] in
/-- For an interval `X` with midpoint `0`, `X Y ⊇ |X| |Y| [-1, 1]`: the lower endpoint of `X Y` is
at most `-|X| |Y|`. -/
theorem fst_mul_le_of_mid_eq_zero {X : NonemptyInterval ℝ} (hX : mid X = 0)
    (Y : NonemptyInterval ℝ) : (mul X Y).fst ≤ -(mag X * mag Y) := by
  obtain ⟨y, hy, hyY⟩ := exists_mem_abs_eq_mag Y
  have h1 : X.fst = -X.snd := by unfold mid at hX; linarith
  have hm : mag X = X.snd := by
    rw [mag, h1, abs_neg, max_self, abs_of_nonneg]
    linarith [X.fst_le_snd]
  rw [← hyY, hm]
  rcases le_total 0 y with h0 | h0
  · have := (NonemptyInterval.mem_def.1 (mul_mem_mul (fst_mem X) hy)).1
    rw [h1, abs_of_nonneg h0] at *
    linarith
  · have := (NonemptyInterval.mem_def.1 (mul_mem_mul (snd_mem X) hy)).1
    rw [abs_of_nonpos h0]
    linarith

omit [Fintype n] [DecidableEq n] in
/-- For an interval `X` with midpoint `0`, the upper endpoint of `X Y` is at least `|X| |Y|`. -/
theorem le_snd_mul_of_mid_eq_zero {X : NonemptyInterval ℝ} (hX : mid X = 0)
    (Y : NonemptyInterval ℝ) : mag X * mag Y ≤ (mul X Y).snd := by
  obtain ⟨y, hy, hyY⟩ := exists_mem_abs_eq_mag Y
  have h1 : X.fst = -X.snd := by unfold mid at hX; linarith
  have hm : mag X = X.snd := by
    rw [mag, h1, abs_neg, max_self, abs_of_nonneg]
    linarith [X.fst_le_snd]
  rw [← hyY, hm]
  rcases le_total 0 y with h0 | h0
  · have := (NonemptyInterval.mem_def.1 (mul_mem_mul (snd_mem X) hy)).2
    rw [abs_of_nonneg h0]
    linarith
  · have := (NonemptyInterval.mem_def.1 (mul_mem_mul (fst_mem X) hy)).2
    rw [h1, abs_of_nonpos h0] at *
    linarith

omit [Fintype n] [DecidableEq n] in
/-- `|X + w [-1, 1]| ≥ |X| + w` for `w ≥ 0` (in fact with equality). -/
theorem add_le_mag_add_symmInterval (X : NonemptyInterval ℝ) {w : ℝ} (hw : 0 ≤ w) :
    mag X + w ≤ mag (X + symmInterval w) := by
  obtain ⟨y, hy, hyX⟩ := exists_mem_abs_eq_mag X
  rcases le_total 0 y with h0 | h0
  · have := abs_le_mag (add_mem_add hy (mem_symmInterval.2 (le_refl |w|)))
    rw [abs_of_nonneg (add_nonneg h0 hw)] at this
    rw [← hyX, abs_of_nonneg h0]
    exact this
  · have := abs_le_mag (add_mem_add hy (mem_symmInterval.2 (abs_neg w).le))
    rw [abs_of_nonpos (by linarith : y + -w ≤ 0)] at this
    rw [← hyX, abs_of_nonpos h0]
    linarith

/-- **The limit of Krawczyk's iteration for a general preconditioner**
([Neumaier, Section 4.2][Neumaier1990], (16') there): if `Mᴴ b ⊆ x` and `I - |C M - I|` is an
M-matrix (Neumaier's `ρ(|C M - I|) < 1`), the limit `z` of Krawczyk's iteration satisfies
`z ⊆ C b + (I - |C M - I|)⁻¹ |C M - I| |C b| [-1, 1]`. -/
theorem krawczykLimit_le_of_isMMatrix (hM : IntervalArith.IsRegular M) (hx : hull M b hM ≤ x)
    (hE : ConvexAnalysis.IsMMatrix (1 - (matMul (C.map .pure) M - 1).map mag)) :
    krawczykLimit C M b x ≤ fun i ↦ mulVec (C.map .pure) b i +
      symmInterval (((1 - (matMul (C.map .pure) M - 1).map mag)⁻¹ *ᵥ
        ((matMul (C.map .pure) M - 1).map mag *ᵥ (mag ∘ mulVec (C.map .pure) b))) i) := by
  set E := matMul (C.map .pure) M - 1
  set P := E.map mag
  set c := mulVec (C.map .pure) b
  set z := krawczykLimit C M b x
  have hP : ∀ i k, 0 ≤ P i k := fun _ _ ↦ mag_nonneg _
  have hz := krawczykLimit_le_krawczyk (C := C) hM hx
  set w : n → ℝ := fun i ↦ max 0 (max ((c i).fst - (z i).fst) ((z i).snd - (c i).snd))
  have hw0 : 0 ≤ w := fun i ↦ le_max_left _ _
  have hw1 : ∀ i, (c i).fst - w i ≤ (z i).fst := fun i ↦ by
    have := (le_max_left _ _).trans (le_max_right 0 (max ((c i).fst - (z i).fst)
      ((z i).snd - (c i).snd)))
    linarith
  have hw2 : ∀ i, (z i).snd ≤ (c i).snd + w i := fun i ↦ by
    have := (le_max_right _ _).trans (le_max_right 0 (max ((c i).fst - (z i).fst)
      ((z i).snd - (c i).snd)))
    linarith
  -- `w ≤ |E| |z|`
  have hwE : w ≤ P *ᵥ (mag ∘ z) := fun i ↦ by
    have hzi := NonemptyInterval.le_def.1 (hz i)
    rw [Pi.sub_apply, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub] at hzi
    have hm := mag_mulVec_le E z i
    have h1 := (abs_le.1 ((abs_le_mag (fst_mem (mulVec E z i))).trans hm))
    have h2 := (abs_le.1 ((abs_le_mag (snd_mem (mulVec E z i))).trans hm))
    refine max_le ((mag_nonneg _).trans hm) (max_le (by linarith) (by linarith))
  -- `|z| ≤ |c| + w`
  have hzc : mag ∘ z ≤ mag ∘ c + w := fun k ↦ by
    have h1 := hw1 k
    have h2 := hw2 k
    have h3 := (z k).fst_le_snd
    have ha := abs_le.1 (abs_le_mag (fst_mem (c k)))
    have hb := abs_le.1 (abs_le_mag (snd_mem (c k)))
    simp only [Function.comp_apply, Pi.add_apply]
    refine max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hdE := (Matrix.isUnit_iff_isUnit_det _).1 hE.isUnit
  have hw : w ≤ (1 - P)⁻¹ *ᵥ (P *ᵥ (mag ∘ c)) := by
    have h1 : (1 - P) *ᵥ w ≤ P *ᵥ (mag ∘ c) := by
      have := hwE.trans (mulVec_le_mulVec_of_nonneg hP hzc)
      rw [mulVec_add] at this
      rw [Matrix.sub_mulVec, one_mulVec]
      intro i
      have := this i
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
    have := mulVec_le_mulVec_of_nonneg hE.inv_nonneg h1
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdE, one_mulVec] at this
  intro i
  rw [NonemptyInterval.le_def]
  simp only [symmInterval, NonemptyInterval.fst_add, NonemptyInterval.snd_add]
  have hw' := hw i
  rw [abs_of_nonneg ((hw0 i).trans hw')]
  constructor <;> linarith [hw1 i, hw2 i]

/-- For a strongly regular `M` and `C = Ǎ⁻¹`, `I - |C M - I|` is the comparison matrix `⟨C M⟩`. -/
theorem IsStronglyRegular.one_sub_map_mag_eq (h : IsStronglyRegular M) :
    1 - (matMul ((M.map mid)⁻¹.map .pure) M - 1).map mag =
      comparison (matMul ((M.map mid)⁻¹.map .pure) M) := by
  rw [h.comparison_matMul_inv, map_mag_sub_one_of_map_mid_eq_one (map_mid_matMul_inv h.1),
    map_rad_matMul_inv]

/-- **The limit of Krawczyk's iteration with the midpoint inverse**
([Neumaier, Theorem 4.2.6][Neumaier1990], (16) there): for a strongly regular `M`, `C = Ǎ⁻¹` and
an initial enclosure `x` of `Mᴴ b`, the limit of Krawczyk's iteration lies in the preconditioned
Krawczyk inverse `(C M)ᴷ (C b)`. -/
theorem IsStronglyRegular.krawczykLimit_le_krawczykInverse (h : IsStronglyRegular M)
    (hx : hull M b h.isRegular ≤ x) :
    krawczykLimit (M.map mid)⁻¹ M b x ≤ krawczykInverse (matMul ((M.map mid)⁻¹.map .pure) M)
      (mulVec ((M.map mid)⁻¹.map .pure) b) := by
  have hE := (isStronglyRegular_iff_isHMatrix.1 h).2.isMMatrix_comparison
  rw [← h.one_sub_map_mag_eq] at hE
  have := krawczykLimit_le_of_isMMatrix h.isRegular hx hE
  rwa [h.one_sub_map_mag_eq] at this

/-- The preconditioned Krawczyk inverse `z* = (C M)ᴷ (C b)` for `C = Ǎ⁻¹` is a fixed point of the
Krawczyk operator: `z* ⊆ C b - (C M - I) z*` ([Neumaier, Theorem 4.2.6][Neumaier1990], proof;
Neumaier shows equality). -/
theorem IsStronglyRegular.krawczykInverse_le_krawczyk (h : IsStronglyRegular M) :
    krawczykInverse (matMul ((M.map mid)⁻¹.map .pure) M) (mulVec ((M.map mid)⁻¹.map .pure) b) ≤
      mulVec ((M.map mid)⁻¹.map .pure) b -
        mulVec (matMul ((M.map mid)⁻¹.map .pure) M - 1)
          (krawczykInverse (matMul ((M.map mid)⁻¹.map .pure) M)
            (mulVec ((M.map mid)⁻¹.map .pure) b)) := by
  set B := matMul ((M.map mid)⁻¹.map .pure) M
  set c := mulVec ((M.map mid)⁻¹.map .pure) b
  set E := B - 1
  set P := E.map mag
  have hK := (isStronglyRegular_iff_isHMatrix.1 h).2.isMMatrix_comparison
  rw [← h.one_sub_map_mag_eq] at hK
  have hdK := (Matrix.isUnit_iff_isUnit_det _).1 hK.isUnit
  have hP : ∀ i k, 0 ≤ P i k := fun _ _ ↦ mag_nonneg _
  set w := (1 - P)⁻¹ *ᵥ (P *ᵥ (mag ∘ c))
  have hw0 : 0 ≤ w := mulVec_nonneg hK.inv_nonneg (mulVec_nonneg hP fun _ ↦ mag_nonneg _)
  have hzw : krawczykInverse B c = fun i ↦ c i + symmInterval (w i) := by
    change (fun i ↦ c i + symmInterval (((comparison B)⁻¹ *ᵥ ((B - 1).map mag *ᵥ (mag ∘ c))) i))
      = _
    rw [← h.one_sub_map_mag_eq]
  -- `w = |E| (|c| + w)`
  have hwP : P *ᵥ (mag ∘ c + w) = w := by
    have : (1 - P) *ᵥ w = P *ᵥ (mag ∘ c) := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdK, one_mulVec]
    rw [Matrix.sub_mulVec, one_mulVec] at this
    rw [mulVec_add, ← this, sub_add_cancel]
  have hmid : ∀ i k, mid (E i k) = 0 := fun i k ↦ by
    have := congrFun (congrFun (map_mid_matMul_inv h.1) i) k
    rw [Matrix.map_apply] at this
    change mid ((B - 1) i k) = 0
    rw [Matrix.sub_apply, one_apply_eq_pure, mid_sub, mid_pure, this]
    exact sub_self _
  have hEz : ∀ i, w i ≤ (mulVec E (krawczykInverse B c) i).snd ∧
      (mulVec E (krawczykInverse B c) i).fst ≤ -w i := fun i ↦ by
    have hle : ∀ k, P i k * (mag (c k) + w k) ≤ mag (E i k) * mag (krawczykInverse B c k) :=
      fun k ↦ by
        rw [hzw]
        exact mul_le_mul_of_nonneg_left (add_le_mag_add_symmInterval _ (hw0 k)) (hP i k)
    have hs : w i ≤ ∑ k, P i k * (mag (c k) + w k) := by
      conv_lhs => rw [← hwP]
      rfl
    simp only [mulVec, fst_sum, snd_sum]
    constructor
    · exact hs.trans (Finset.sum_le_sum fun k _ ↦ (hle k).trans
        (le_snd_mul_of_mid_eq_zero (hmid i k) _))
    · rw [← neg_le_neg_iff, neg_neg, ← Finset.sum_neg_distrib]
      exact hs.trans (Finset.sum_le_sum fun k _ ↦ (hle k).trans
        (le_neg_of_le_neg (fst_mul_le_of_mid_eq_zero (hmid i k) _)))
  intro i
  obtain ⟨h1, h2⟩ := hEz i
  have hz1 : (krawczykInverse B c i).fst = (c i).fst - w i := by
    rw [hzw]
    simp [symmInterval, abs_of_nonneg (hw0 i), sub_eq_add_neg]
  have hz2 : (krawczykInverse B c i).snd = (c i).snd + w i := by
    rw [hzw]
    simp [symmInterval, abs_of_nonneg (hw0 i)]
  rw [NonemptyInterval.le_def, Pi.sub_apply, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
    hz1, hz2]
  constructor <;> linarith

/-- **Equality in Theorem 4.2.6** ([Neumaier, Theorem 4.2.6][Neumaier1990]): for a strongly
regular `M`, `C = Ǎ⁻¹` and an initial enclosure `x` of `Mᴴ b`, the limit of Krawczyk's iteration
is the preconditioned Krawczyk inverse `(C M)ᴷ (C b)` iff `(C M)ᴷ (C b) ⊆ x`. -/
theorem IsStronglyRegular.krawczykLimit_eq_krawczykInverse_iff (h : IsStronglyRegular M)
    (hx : hull M b h.isRegular ≤ x) :
    krawczykLimit (M.map mid)⁻¹ M b x =
        krawczykInverse (matMul ((M.map mid)⁻¹.map .pure) M)
          (mulVec ((M.map mid)⁻¹.map .pure) b) ↔
      krawczykInverse (matMul ((M.map mid)⁻¹.map .pure) M)
        (mulVec ((M.map mid)⁻¹.map .pure) b) ≤ x := by
  constructor
  · intro he
    rw [← he]
    exact krawczykLimit_le 0
  · intro hzx
    refine le_antisymm (h.krawczykLimit_le_krawczykInverse hx) (le_krawczykLimit fun l ↦ ?_)
    induction l with
    | zero => exact hzx
    | succ l ih =>
      rw [krawczykIter_succ]
      intro i
      refine le_inter ((h.krawczykInverse_le_krawczyk i).trans ?_) (ih i)
      exact sub_mono le_rfl (mulVec_mono (fun _ _ ↦ le_rfl) ih i)

/-- **The radius bound for the preconditioned Krawczyk inverse**
([Neumaier, Theorem 4.2.6][Neumaier1990], (17) there): for a strongly regular `M`, `C = Ǎ⁻¹` and
`‖C M - I‖ᵤ ≤ β < 1` for some `u > 0`,
`‖rad Mᴴ b‖ᵤ ≤ ‖rad (C M)ᴷ (C b)‖ᵤ ≤ (1 + β) / (1 - β) ‖rad Mᴴ b‖ᵤ`. (Neumaier writes
`‖I - C M‖ᵤ`; `|I - C M| = |C M - I|`.) -/
theorem IsStronglyRegular.scaledNorm_rad_krawczykInverse (h : IsStronglyRegular M) {u : n → ℝ}
    (hu : ∀ i, 0 < u i) {β : ℝ} (hβ : β < 1)
    (hE : matrixScaledNorm u (matMul ((M.map mid)⁻¹.map .pure) M - 1) ≤ β) :
    scaledNorm u (fun i ↦ rad (hull M b h.isRegular i)) ≤
        scaledNorm u (fun i ↦ rad (krawczykInverse (matMul ((M.map mid)⁻¹.map .pure) M)
          (mulVec ((M.map mid)⁻¹.map .pure) b) i)) ∧
      scaledNorm u (fun i ↦ rad (krawczykInverse (matMul ((M.map mid)⁻¹.map .pure) M)
          (mulVec ((M.map mid)⁻¹.map .pure) b) i)) ≤
        (1 + β) / (1 - β) * scaledNorm u (fun i ↦ rad (hull M b h.isRegular i)) := by
  have hH := (isStronglyRegular_iff_isHMatrix.1 h).2
  have hx : hull M b h.isRegular ≤ krawczykInverse (matMul ((M.map mid)⁻¹.map .pure) M)
      (mulVec ((M.map mid)⁻¹.map .pure) b) :=
    (hull_le_hull_matMul h.isRegular hH.isRegular b).trans (hH.hull_le_krawczykInverse _)
  have he := (h.krawczykLimit_eq_krawczykInverse_iff hx).2 le_rfl
  rw [← he]
  exact scaledNorm_rad_krawczykLimit h.isRegular hu hβ hE hx

end Krawczyk

/-! ### Examples -/

section Examples

/-- The matrix `([0, 2], 1; -1, [0, 2])` of [Neumaier, Example 4.1.8][Neumaier1990] is regular:
every member has determinant `A₁₁ A₂₂ + 1 ≥ 1`. -/
theorem isRegular_example_4_1_8 :
    IntervalArith.IsRegular !![(⟨(0, 2), by norm_num⟩ : NonemptyInterval ℝ), .pure 1;
      .pure (-1), ⟨(0, 2), by norm_num⟩] := by
  rw [isRegular_iff_forall_isUnit]
  intro A hA
  have h00 := hA 0 0
  have h01 := hA 0 1
  have h10 := hA 1 0
  have h11 := hA 1 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, NonemptyInterval.mem_pure] at h00 h01 h10 h11
  rw [NonemptyInterval.mem_def] at h00 h11
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two, h01, h10]
  nlinarith [mul_nonneg h00.1 h11.1]

/-- **A regular matrix that is not strongly regular** ([Neumaier, Example 4.1.8][Neumaier1990]):
for `M = ([0, 2], 1; -1, [0, 2])`, `Ǎ⁻¹ = (1, -1; 1, 1) / 2` and `|Ǎ⁻¹| rad M e = e` for the
all-one vector `e`, so `ρ(|Ǎ⁻¹| rad M) = 1`. -/
theorem not_isStronglyRegular_example_4_1_8 :
    ¬ IsStronglyRegular !![(⟨(0, 2), by norm_num⟩ : NonemptyInterval ℝ), .pure 1;
      .pure (-1), ⟨(0, 2), by norm_num⟩] := by
  rw [isStronglyRegular_iff_forall]
  rintro ⟨-, h⟩
  have hmid : (!![(⟨(0, 2), by norm_num⟩ : NonemptyInterval ℝ), .pure 1;
      .pure (-1), ⟨(0, 2), by norm_num⟩]).map mid = !![1, 1; -1, 1] := by
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [mid]
  have hrad : (!![(⟨(0, 2), by norm_num⟩ : NonemptyInterval ℝ), .pure 1;
      .pure (-1), ⟨(0, 2), by norm_num⟩]).map rad = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;> norm_num [rad]
  have hinv : (!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 / 2, -1 / 2; 1 / 2, 1 / 2] :=
    Matrix.inv_eq_left_inv (by ext i k; fin_cases i <;> fin_cases k <;> norm_num)
  have := h (fun _ ↦ 1) (by
    rw [hmid, hinv, hrad, Matrix.mul_one]
    intro i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  simpa using congrFun this 0

end Examples

end IntervalArith

end ConvexAnalysis
