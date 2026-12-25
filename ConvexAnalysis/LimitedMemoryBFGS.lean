/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ConvergenceRates
public import ConvexAnalysis.LineSearchRates
public import ConvexAnalysis.QuasiNewton
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The limited-memory BFGS method

L-BFGS [NW, Section 7.2][NW] keeps only the last pairs `(s, y)` of steps and changes of gradients.
In every iteration it applies the BFGS updates of the inverse Hessian approximation with these pairs
to a simple matrix `H₀ k`. This file has the two-loop recursion, the linear convergence of
[Liu–Nocedal][LiuNocedal1989] for strongly convex functions, with an explicit factor and in every
real Hilbert space, and the compact representation of BFGS matrices.

## Main definitions

* `ConvexAnalysis.lbfgsInv H₀ l`: the L-BFGS approximation (7.19) of the inverse Hessian for a list
  `l` of pairs, newest first; `ConvexAnalysis.lbfgsMatrix`: the updates (6.19) of `B₀ = H₀⁻¹`.
* `ConvexAnalysis.lbfgsTwoLoop H₀ l q`: the two-loop recursion [NW, Algorithm 7.4][NW].
* `ConvexAnalysis.IsLBFGSRun`: runs of the method [NW, Algorithm 7.5][NW];
  `ConvexAnalysis.lbfgsPairs`: the pairs that the method stores.
* `ConvexAnalysis.bfgsMiddleMatrix`: the middle matrix of the compact representation (7.24).

## Main statements

* `ConvexAnalysis.lbfgsTwoLoop_eq`: **the two-loop recursion computes `H q`**.
* `ConvexAnalysis.inner_lbfgsInv_apply_self_pos`: the L-BFGS matrix is positive definite;
  `ConvexAnalysis.lbfgsMatrix_apply_lbfgsInv_apply`: its inverse is `lbfgsMatrix`.
* `ConvexAnalysis.lbfgsInv_bounds`: **uniform bounds** for the L-BFGS matrices, from the bounds for
  one update, `ConvexAnalysis.le_inner_bfgsInvUpdate` and `ConvexAnalysis.inner_bfgsInvUpdate_le`.
* `ConvexAnalysis.IsLBFGSRun.convergesRLinearly`: **R-linear convergence of L-BFGS**
  [Liu–Nocedal, Theorem 6.1][LiuNocedal1989];
  `ConvexAnalysis.IsLBFGSRun.convergesRLinearly_of_scaling` for the scaling (7.20), and
  `ConvexAnalysis.IsLBFGSRun.sub_le_pow_mul` for the function values under the Polyak–Łojasiewicz
  inequality along the run.
* `ConvexAnalysis.neg_lbfgsInv_one_apply_eq`: memoryless BFGS with exact line searches is the
  Hestenes–Stiefel method (7.23).
* `ConvexAnalysis.bfgs_apply_eq_compact`: **the compact representation** [NW, Theorem 7.4][NW], with
  `ConvexAnalysis.det_bfgsMiddleMatrix_ne_zero`.

## Implementation notes

*Numbering.* The results of Liu and Nocedal are cited with the numbers of the preprint on Nocedal's
home page, where the convergence section is Section 7 but its algorithm, assumptions and theorem
have the number 6.1.

*The proof of the bounds.* Liu and Nocedal bound the trace of `B_k = H_k⁻¹` from above and its
determinant from below, which needs finite dimension and gives an unspecified constant. Here the
quadratic form of `H⁺` is estimated directly. With `ρ = 1 / ⟪y, s⟫` and `w = z - ρ ⟪s, z⟫ y`,
`⟪H⁺ z, z⟫ = ⟪H w, w⟫ + ρ ⟪s, z⟫²`. From `‖y‖² ≤ M ⟪y, s⟫` and the Cauchy–Schwarz inequality,
`H ≥ a` gives `H⁺ ≥ (1 / a + M)⁻¹`. The map `z ↦ w` is the oblique projection along `y` onto the
orthogonal complement of `s`, with the norm `‖s‖ ‖y‖ / ⟪y, s⟫ ≤ √(M / m)`, so `H ≤ b` gives
`H⁺ ≤ (M / m) b + 1 / m`. Hence `cos² θ_k ≥ a' / b'` for the angle between `-∇f (x k)` and the
direction, and one Wolfe step reduces the error by a fixed factor
(`ConvexAnalysis.WolfeConditions.sub_le_mul_of_inner_bounds`, for every quasi-Newton method with
bounded matrices).

*Zero gradients.* At a critical point the run stays where it is, the later pairs are `(0, 0)`, and
an update with this pair changes nothing (`ConvexAnalysis.bfgsInvUpdate_zero_zero`). The scaling
factor (7.20) is then `0 / 0 = 0`; bounds for `H₀ k` are therefore required only at a nonzero
gradient.

*The compact representation* is proved without matrix inverses: a solution `w` of the system with
the middle matrix is split into the coefficients of the last pair, which are those of the last
update, and a solution for the other pairs. The same induction shows that the matrix is nonsingular.
NW prove neither (`This result can be proved by induction`).

Left out: the compact representation of SR1 matrices (7.30) and the unrolled formulas
(7.31)–(7.33); the proof that memoryless BFGS with exact line searches on a quadratic function is
the conjugate gradient method; backtracking line searches, for which Liu and Nocedal refer to Byrd
and Nocedal.

Mathlib has no quasi-Newton method, and no open pull request covers one (searched on 2026-12-25 for
BFGS, quasi-Newton, limited memory). optlib has no quasi-Newton methods. ReasBook (branch v4.30.0,
[Sun–Yuan][SunYuan2006], Section 5.7) defines the two-loop recursion and the method with matrices
and states the R-linear rate (Theorem 5.7.7) with `sorry`; nothing is adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 7.2.
* [D. C. Liu, J. Nocedal, *On the limited memory BFGS method for large scale
  optimization*][LiuNocedal1989], Math. Program. 45 (1989), 503–528.

## Tags

L-BFGS, limited-memory BFGS, two-loop recursion, quasi-Newton method, compact representation,
R-linear convergence, memoryless BFGS
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Bounds for one inverse BFGS update -/

section Bounds

variable {Hm : E →L[ℝ] E} {s y : E} {a b m M : ℝ}

/-- The BFGS update of the inverse with a zero step and a zero change of gradients changes
nothing. -/
theorem bfgsInvUpdate_zero_zero (Hm : E →L[ℝ] E) : bfgsInvUpdate Hm 0 0 = Hm := by
  ext z
  simp [bfgsInvUpdate_apply]

/-- **The lower bound of one inverse BFGS update**: if `a ‖z‖² ≤ ⟪H z, z⟫` for all `z`, `a > 0`, and
`‖y‖² ≤ M ⟪y, s⟫`, then `⟪H⁺ z, z⟫ ≥ (1 / a + M)⁻¹ ‖z‖²`. The bound of the inverse matrices grows
by at most `M`. -/
theorem le_inner_bfgsInvUpdate (ha : 0 < a) (hH : ∀ z, a * ‖z‖ ^ 2 ≤ ⟪Hm z, z⟫_ℝ)
    (hτ : 0 < ⟪y, s⟫_ℝ) (hM : ‖y‖ ^ 2 ≤ M * ⟪y, s⟫_ℝ) (z : E) :
    (a⁻¹ + M)⁻¹ * ‖z‖ ^ 2 ≤ ⟪bfgsInvUpdate Hm s y z, z⟫_ℝ := by
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hM) hτ
  rw [inner_bfgsInvUpdate_apply]
  set τ := ⟪y, s⟫_ℝ
  set t := ⟪s, z⟫_ℝ / τ
  set w := z - t • y
  have ht : ⟪s, z⟫_ℝ * ⟪s, z⟫_ℝ / τ = τ * t ^ 2 := by simp only [t]; field_simp
  rw [ht]
  have hz : ‖z‖ ≤ ‖w‖ + |t| * ‖y‖ := by
    have : z = w + t • y := by simp [w]
    calc ‖z‖ = ‖w + t • y‖ := by rw [← this]
      _ ≤ ‖w‖ + ‖t • y‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖z‖ ^ 2 ≤ (a⁻¹ + M) * (a * ‖w‖ ^ 2 + τ * t ^ 2) := by
    have h2 : (|t| * ‖y‖) ^ 2 ≤ M * (τ * t ^ 2) := by
      rw [mul_pow, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hM (sq_nonneg t)]
    have h3 : 2 * (‖w‖ * (|t| * ‖y‖)) ≤ a⁻¹ * (τ * t ^ 2) + M * (a * ‖w‖ ^ 2) := by
      have hP : 0 ≤ a⁻¹ * (τ * t ^ 2) := by positivity
      have hQ : 0 ≤ M * (a * ‖w‖ ^ 2) := by positivity
      refine le_of_sq_le_sq ?_ (add_nonneg hP hQ)
      have h4 : (‖w‖ * (|t| * ‖y‖)) ^ 2 ≤ a⁻¹ * (τ * t ^ 2) * (M * (a * ‖w‖ ^ 2)) := by
        rw [mul_pow]
        calc ‖w‖ ^ 2 * (|t| * ‖y‖) ^ 2 ≤ ‖w‖ ^ 2 * (M * (τ * t ^ 2)) := by gcongr
          _ = _ := by field_simp
      nlinarith [sq_nonneg (a⁻¹ * (τ * t ^ 2) - M * (a * ‖w‖ ^ 2))]
    calc ‖z‖ ^ 2 ≤ (‖w‖ + |t| * ‖y‖) ^ 2 := by gcongr
      _ = ‖w‖ ^ 2 + 2 * (‖w‖ * (|t| * ‖y‖)) + (|t| * ‖y‖) ^ 2 := by ring
      _ ≤ ‖w‖ ^ 2 + (a⁻¹ * (τ * t ^ 2) + M * (a * ‖w‖ ^ 2)) + M * (τ * t ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have h5 : 0 < a⁻¹ + M := by positivity
  rw [inv_mul_le_iff₀ h5]
  exact h1.trans (by gcongr; exact hH w)

/-- The norm of the oblique projection along `y` onto the orthogonal complement of `s`:
`‖z - (⟪s, z⟫ / ⟪y, s⟫) y‖ ≤ (‖s‖ ‖y‖ / ⟪y, s⟫) ‖z‖`, in squared form. -/
theorem sq_norm_sub_smul_le (hτ : ⟪y, s⟫_ℝ ≠ 0) (z : E) :
    ‖z - (⟪s, z⟫_ℝ / ⟪y, s⟫_ℝ) • y‖ ^ 2 ≤ ‖s‖ ^ 2 * ‖y‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2 * ‖z‖ ^ 2 := by
  have hy : y ≠ 0 := by rintro rfl; simp at hτ
  have hyn : 0 < ‖y‖ ^ 2 := by have := norm_pos_iff.2 hy; positivity
  set τ := ⟪y, s⟫_ℝ
  have hτ2 : 0 < τ ^ 2 := by positivity
  -- subtract the component of `z` along `y`
  set u := z - (⟪y, z⟫_ℝ / ‖y‖ ^ 2) • y with hu
  have hyu : ⟪y, u⟫_ℝ = 0 := by
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hzu : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have : z = u + (⟪y, z⟫_ℝ / ‖y‖ ^ 2) • y := by simp [hu]
    have h2 : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖(⟪y, z⟫_ℝ / ‖y‖ ^ 2) • y‖ ^ 2 := by
      conv_lhs => rw [this]
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm y u, hyu]
      ring
    rw [h2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsu : z - (⟪s, z⟫_ℝ / τ) • y = u - (⟪s, u⟫_ℝ / τ) • y := by
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_comm y s, sub_div,
      mul_div_cancel_right₀ _ hτ, sub_smul]
    abel
  -- the part of `s` orthogonal to `y`
  have hs' : ⟪s, u⟫_ℝ ^ 2 ≤ (‖s‖ ^ 2 - τ ^ 2 / ‖y‖ ^ 2) * ‖u‖ ^ 2 := by
    set v := s - (τ / ‖y‖ ^ 2) • y with hv
    have h1 : ⟪v, u⟫_ℝ = ⟪s, u⟫_ℝ := by
      rw [hv, inner_sub_left, real_inner_smul_left, hyu, mul_zero, sub_zero]
    have h2 : ‖v‖ ^ 2 = ‖s‖ ^ 2 - τ ^ 2 / ‖y‖ ^ 2 := by
      rw [hv, norm_sub_sq_real, real_inner_smul_right, real_inner_comm y s, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      change _ - 2 * (τ / ‖y‖ ^ 2 * τ) + _ = _
      field_simp
      ring
    rw [← h1, ← h2, ← mul_pow, ← sq_abs]
    gcongr
    exact abs_real_inner_le_norm v u
  have h3 : ‖u - (⟪s, u⟫_ℝ / τ) • y‖ ^ 2 = ‖u‖ ^ 2 + ⟪s, u⟫_ℝ ^ 2 * (‖y‖ ^ 2 / τ ^ 2) := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm y u, hyu, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [hsu, h3]
  calc ‖u‖ ^ 2 + ⟪s, u⟫_ℝ ^ 2 * (‖y‖ ^ 2 / τ ^ 2)
      ≤ ‖u‖ ^ 2 + (‖s‖ ^ 2 - τ ^ 2 / ‖y‖ ^ 2) * ‖u‖ ^ 2 * (‖y‖ ^ 2 / τ ^ 2) := by gcongr
    _ = ‖s‖ ^ 2 * ‖y‖ ^ 2 / τ ^ 2 * ‖u‖ ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

/-- **The upper bound of one inverse BFGS update**: if `⟪H z, z⟫ ≤ b ‖z‖²` for all `z`, `b ≥ 0`,
`m ‖s‖² ≤ ⟪y, s⟫` and `‖y‖² ≤ M ⟪y, s⟫`, then `⟪H⁺ z, z⟫ ≤ (M / m * b + 1 / m) ‖z‖²`. -/
theorem inner_bfgsInvUpdate_le (hb : 0 ≤ b) (hH : ∀ z, ⟪Hm z, z⟫_ℝ ≤ b * ‖z‖ ^ 2)
    (hτ : 0 < ⟪y, s⟫_ℝ) (hm : 0 < m) (hs : m * ‖s‖ ^ 2 ≤ ⟪y, s⟫_ℝ)
    (hM : ‖y‖ ^ 2 ≤ M * ⟪y, s⟫_ℝ) (z : E) :
    ⟪bfgsInvUpdate Hm s y z, z⟫_ℝ ≤ (M / m * b + 1 / m) * ‖z‖ ^ 2 := by
  rw [inner_bfgsInvUpdate_apply]
  set τ := ⟪y, s⟫_ℝ
  have hs' : ‖s‖ ^ 2 ≤ τ / m := (le_div_iff₀' hm).2 hs
  have h1 : ‖s‖ ^ 2 * ‖y‖ ^ 2 / τ ^ 2 ≤ M / m := by
    rw [div_le_iff₀ (by positivity)]
    calc ‖s‖ ^ 2 * ‖y‖ ^ 2 ≤ τ / m * (M * τ) := by gcongr
      _ = _ := by ring
  have h2 : ⟪s, z⟫_ℝ * ⟪s, z⟫_ℝ / τ ≤ 1 / m * ‖z‖ ^ 2 := by
    rw [div_le_iff₀ hτ]
    calc ⟪s, z⟫_ℝ * ⟪s, z⟫_ℝ ≤ (‖s‖ * ‖z‖) * (‖s‖ * ‖z‖) :=
          abs_le_iff_mul_self_le.1 ((abs_real_inner_le_norm s z).trans (le_abs_self _))
      _ = ‖s‖ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ τ / m * ‖z‖ ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ b * ‖z - (⟪s, z⟫_ℝ / τ) • y‖ ^ 2 + 1 / m * ‖z‖ ^ 2 := add_le_add (hH _) h2
    _ ≤ b * (M / m * ‖z‖ ^ 2) + 1 / m * ‖z‖ ^ 2 := by
        gcongr
        exact (sq_norm_sub_smul_le hτ.ne' z).trans (by gcongr)
    _ = _ := by ring

end Bounds

/-! ### The L-BFGS matrix and the two-loop recursion -/

section Matrix

variable {H₀ : E →L[ℝ] E} {l : List (E × E)}

/-- The **L-BFGS approximation** of the inverse Hessian [NW, (7.19)][NW]: the inverse BFGS updates
with the stored pairs `(s, y)`, applied to `H₀`. The list starts with the newest pair, which is
used last. -/
noncomputable def lbfgsInv (H₀ : E →L[ℝ] E) : List (E × E) → E →L[ℝ] E
  | [] => H₀
  | (s, y) :: l => bfgsInvUpdate (lbfgsInv H₀ l) s y

/-- The BFGS updates (6.19) of `B₀` with the stored pairs `(s, y)`, newest pair first. -/
noncomputable def lbfgsMatrix (B₀ : E →L[ℝ] E) : List (E × E) → E →L[ℝ] E
  | [] => B₀
  | (s, y) :: l => bfgsUpdate (lbfgsMatrix B₀ l) s y

/-- The **L-BFGS two-loop recursion** [NW, Algorithm 7.4][NW], for a list of pairs `(s, y)` that
starts with the newest one. The way down the list is the first loop (`α = ⟪s, q⟫ / ⟪y, s⟫`,
`q ← q - α y`), then `r = H₀ q`, and the way back is the second loop (`β = ⟪y, r⟫ / ⟪y, s⟫`,
`r ← r + (α - β) s`). -/
noncomputable def lbfgsTwoLoop (H₀ : E →L[ℝ] E) : List (E × E) → E → E
  | [], q => H₀ q
  | (s, y) :: l, q =>
    let α := ⟪s, q⟫_ℝ / ⟪y, s⟫_ℝ
    let r := lbfgsTwoLoop H₀ l (q - α • y)
    let β := ⟪y, r⟫_ℝ / ⟪y, s⟫_ℝ
    r + (α - β) • s

/-- **The two-loop recursion computes the product with the L-BFGS matrix**
[NW, Algorithm 7.4][NW]. -/
theorem lbfgsTwoLoop_eq (H₀ : E →L[ℝ] E) (l : List (E × E)) (q : E) :
    lbfgsTwoLoop H₀ l q = lbfgsInv H₀ l q := by
  induction l generalizing q with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨s, y⟩ := p
    simp only [lbfgsTwoLoop, lbfgsInv, bfgsInvUpdate_apply, ih, sub_smul]
    abel

/-- The L-BFGS matrix is symmetric for symmetric `H₀`. -/
theorem isSymmetric_lbfgsInv (hH : (H₀ : E →ₗ[ℝ] E).IsSymmetric) (l : List (E × E)) :
    (lbfgsInv H₀ l : E →ₗ[ℝ] E).IsSymmetric := by
  induction l with
  | nil => exact hH
  | cons p l ih => exact isSymmetric_bfgsInvUpdate ih _ _

/-- **The L-BFGS matrix is positive definite** if `H₀` is and all stored pairs satisfy the curvature
condition `⟪y, s⟫ > 0`. -/
theorem inner_lbfgsInv_apply_self_pos (hH : ∀ z, z ≠ 0 → 0 < ⟪H₀ z, z⟫_ℝ)
    (hl : ∀ p ∈ l, 0 < ⟪p.2, p.1⟫_ℝ) {z : E} (hz : z ≠ 0) : 0 < ⟪lbfgsInv H₀ l z, z⟫_ℝ := by
  induction l generalizing z with
  | nil => exact hH z hz
  | cons p l ih =>
    exact inner_bfgsInvUpdate_apply_self_pos
      (fun w hw ↦ ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) hw) (hl p List.mem_cons_self) hz

/-- The **secant equation** of the L-BFGS matrix for the newest pair, `H y = s`. -/
theorem lbfgsInv_cons_apply_self (H₀ : E →L[ℝ] E) {s y : E} (l : List (E × E))
    (hτ : ⟪y, s⟫_ℝ ≠ 0) : lbfgsInv H₀ ((s, y) :: l) y = s :=
  bfgsInvUpdate_apply_self hτ

/-- The BFGS updates of `B₀` are symmetric positive definite if `B₀` is and all pairs satisfy the
curvature condition. -/
theorem isSymmetric_lbfgsMatrix_and_pos {B₀ : E →L[ℝ] E} (hB : (B₀ : E →ₗ[ℝ] E).IsSymmetric)
    (hB0 : ∀ z, z ≠ 0 → 0 < ⟪B₀ z, z⟫_ℝ) (hl : ∀ p ∈ l, 0 < ⟪p.2, p.1⟫_ℝ) :
    (lbfgsMatrix B₀ l : E →ₗ[ℝ] E).IsSymmetric ∧
      ∀ z, z ≠ 0 → 0 < ⟪lbfgsMatrix B₀ l z, z⟫_ℝ := by
  induction l with
  | nil => exact ⟨hB, hB0⟩
  | cons p l ih =>
    have h := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    exact ⟨isSymmetric_bfgsUpdate h.1 _ _,
      fun z hz ↦ inner_bfgsUpdate_apply_self_pos h.1 h.2 (hl p List.mem_cons_self) hz⟩

/-- The L-BFGS matrix is the inverse of the matrix that results from the BFGS updates (6.19) of
`B₀ = H₀⁻¹` with the same pairs. -/
theorem lbfgsMatrix_apply_lbfgsInv_apply {B₀ : E →L[ℝ] E} (hB : (B₀ : E →ₗ[ℝ] E).IsSymmetric)
    (hB0 : ∀ z, z ≠ 0 → 0 < ⟪B₀ z, z⟫_ℝ) (hBH : ∀ z, B₀ (H₀ z) = z)
    (hl : ∀ p ∈ l, 0 < ⟪p.2, p.1⟫_ℝ) (z : E) : lbfgsMatrix B₀ l (lbfgsInv H₀ l z) = z := by
  induction l generalizing z with
  | nil => exact hBH z
  | cons p l ih =>
    have hl' : ∀ q ∈ l, 0 < ⟪q.2, q.1⟫_ℝ := fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    have h := isSymmetric_lbfgsMatrix_and_pos hB hB0 hl'
    have hτ := hl p List.mem_cons_self
    have hs : p.1 ≠ 0 := by rintro h; simp [h] at hτ
    refine bfgsUpdate_apply_bfgsInvUpdate_apply h.1 (ih hl') ?_ hτ.ne' z
    rw [real_inner_comm]
    exact (h.2 _ hs).ne'

/-- **Uniform bounds for the L-BFGS matrices**: with at most `n` pairs that satisfy
`m ‖s‖² ≤ ⟪y, s⟫` and `‖y‖² ≤ M ⟪y, s⟫`, `0 < m ≤ M`, and `a ‖z‖² ≤ ⟪H₀ z, z⟫ ≤ b ‖z‖²`,
`⟪H z, z⟫` lies between `(1 / a + n M)⁻¹ ‖z‖²` and
`((M / m) ^ n b + (∑ i < n, (M / m) ^ i) / m) ‖z‖²`. -/
theorem lbfgsInv_bounds {a b m M : ℝ} {n : ℕ} (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 < m) (hmM : m ≤ M)
    (hHa : ∀ z, a * ‖z‖ ^ 2 ≤ ⟪H₀ z, z⟫_ℝ) (hHb : ∀ z, ⟪H₀ z, z⟫_ℝ ≤ b * ‖z‖ ^ 2)
    (hn : l.length ≤ n)
    (hl : ∀ p ∈ l, m * ‖p.1‖ ^ 2 ≤ ⟪p.2, p.1⟫_ℝ ∧ ‖p.2‖ ^ 2 ≤ M * ⟪p.2, p.1⟫_ℝ) (z : E) :
    (a⁻¹ + n * M)⁻¹ * ‖z‖ ^ 2 ≤ ⟪lbfgsInv H₀ l z, z⟫_ℝ ∧
      ⟪lbfgsInv H₀ l z, z⟫_ℝ ≤
        ((M / m) ^ n * b + (∑ i ∈ Finset.range n, (M / m) ^ i) / m) * ‖z‖ ^ 2 := by
  have hM : 0 < M := hm.trans_le hmM
  have hκ : 1 ≤ M / m := (one_le_div hm).2 hmM
  induction l generalizing n z with
  | nil =>
    refine ⟨(mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (hHa z),
      (hHb z).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
    · exact inv_le_of_inv_le₀ ha (le_add_of_nonneg_right (by positivity))
    · have h1 : b ≤ (M / m) ^ n * b := le_mul_of_one_le_left hb (one_le_pow₀ hκ)
      have h2 : 0 ≤ (∑ i ∈ Finset.range n, (M / m) ^ i) / m := by positivity
      linarith
  | cons p l ih =>
    obtain ⟨s, y⟩ := p
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h := ih (n := n) (by simpa using hn) fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := hl _ List.mem_cons_self
    simp only at h1 h2
    have hc0 : 0 < (a⁻¹ + n * M)⁻¹ := by positivity
    have hd0 : 0 ≤ (M / m) ^ n * b + (∑ i ∈ Finset.range n, (M / m) ^ i) / m := by positivity
    have hea : ((a⁻¹ + n * M)⁻¹)⁻¹ + M = a⁻¹ + ((n + 1 : ℕ) : ℝ) * M := by
      push_cast; rw [inv_inv]; ring
    have heb : M / m * ((M / m) ^ n * b + (∑ i ∈ Finset.range n, (M / m) ^ i) / m) + 1 / m =
        (M / m) ^ (n + 1) * b + (∑ i ∈ Finset.range (n + 1), (M / m) ^ i) / m := by
      rw [Finset.sum_range_succ', pow_zero, pow_succ, add_div]
      simp only [pow_succ, ← Finset.sum_mul]
      ring
    have hτ0 : 0 ≤ ⟪y, s⟫_ℝ := (by positivity : 0 ≤ m * ‖s‖ ^ 2).trans h1
    rcases hτ0.eq_or_lt with hτ | hτ
    · -- a zero pair leaves the matrix unchanged
      have hs : s = 0 := by
        have : ‖s‖ ^ 2 ≤ 0 := by nlinarith
        simpa using le_antisymm this (sq_nonneg _)
      have hy : y = 0 := by
        have : ‖y‖ ^ 2 ≤ 0 := by nlinarith
        simpa using le_antisymm this (sq_nonneg _)
      rw [lbfgsInv, hs, hy, bfgsInvUpdate_zero_zero]
      refine ⟨(mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (h z).1,
        (h z).2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
      · rw [← hea]
        exact inv_le_of_inv_le₀ hc0 (le_add_of_nonneg_right hM.le)
      · rw [← heb]
        have : 0 ≤ 1 / m := by positivity
        linarith [le_mul_of_one_le_left hd0 hκ]
    · rw [← hea, ← heb]
      exact ⟨le_inner_bfgsInvUpdate hc0 (fun w ↦ (h w).1) hτ h2 z,
        inner_bfgsInvUpdate_le hd0 (fun w ↦ (h w).2) hτ hm h1 h2 z⟩

end Matrix

/-! ### Memoryless BFGS -/

/-- **Memoryless BFGS with exact line searches is the Hestenes–Stiefel method** [NW, (7.23)][NW]:
one update of the identity with the pair `(α p, y)`, `α ≠ 0`, gives for a gradient `g` with
`⟪g, p⟫ = 0` the direction `-H g = -g + (⟪g, y⟫ / ⟪y, p⟫) p`. -/
theorem neg_lbfgsInv_one_apply_eq {p y g : E} {α : ℝ} (hα : α ≠ 0) (hg : ⟪g, p⟫_ℝ = 0) :
    -lbfgsInv (1 : E →L[ℝ] E) [(α • p, y)] g = -g + (⟪g, y⟫_ℝ / ⟪y, p⟫_ℝ) • p := by
  have h : ⟪α • p, g⟫_ℝ = 0 := by rw [real_inner_smul_left, real_inner_comm, hg, mul_zero]
  simp only [lbfgsInv, bfgsInvUpdate_apply, h, zero_div, zero_smul, sub_zero, add_zero,
    one_apply_eq_self, real_inner_smul_right, smul_smul, real_inner_comm g y, zero_mul]
  have : ⟪g, y⟫_ℝ / (α * ⟪y, p⟫_ℝ) * α = ⟪g, y⟫_ℝ / ⟪y, p⟫_ℝ := by field_simp
  rw [this]
  abel

/-! ### Convergence with a linear rate -/

section Convergence

/-- A symmetric positive semidefinite `H` with `⟪H z, z⟫ ≤ b ‖z‖²` has `‖H z‖² ≤ b ⟪H z, z⟫`. -/
theorem sq_norm_apply_le_of_inner_le {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {b : ℝ}
    (hb : 0 < b) (h0 : ∀ z, 0 ≤ ⟪H z, z⟫_ℝ) (hHb : ∀ z, ⟪H z, z⟫_ℝ ≤ b * ‖z‖ ^ 2) (z : E) :
    ‖H z‖ ^ 2 ≤ b * ⟪H z, z⟫_ℝ := by
  have h1 := h0 (z - b⁻¹ • H z)
  have h2 := hHb (H z)
  have h3 : ⟪H (H z), z⟫_ℝ = ‖H z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; exact hH (H z) z
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, h3,
    real_inner_self_eq_norm_sq] at h1
  have h4 : b⁻¹ * (b⁻¹ * ⟪H (H z), H z⟫_ℝ) ≤ b⁻¹ * ‖H z‖ ^ 2 := by
    gcongr
    rwa [inv_mul_le_iff₀ hb]
  have h5 : b⁻¹ * ‖H z‖ ^ 2 ≤ ⟪H z, z⟫_ℝ := by linarith
  rwa [inv_mul_le_iff₀ hb] at h5

variable {f : E → ℝ} {f' : E → E} {c₁ c₂ : ℝ}

/-- **One Wolfe step of a quasi-Newton method** `x⁺ = x - α H ∇f(x)` with a symmetric `H` and
`a ‖z‖² ≤ ⟪H z, z⟫ ≤ b ‖z‖²`: under the Polyak–Łojasiewicz inequality
`2 μ (f x - f⋆) ≤ ‖∇f(x)‖²` at `x` the error `f - f⋆` decreases by the factor
`1 - 2 μ c₁ (1 - c₂) a / (b L)`. -/
theorem WolfeConditions.sub_le_mul_of_inner_bounds {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {a b L μ α fs : ℝ} {x : E} (ha : 0 < a) (hb : 0 < b)
    (hL0 : 0 < L) (hHa : ∀ z, a * ‖z‖ ^ 2 ≤ ⟪H z, z⟫_ℝ) (hHb : ∀ z, ⟪H z, z⟫_ℝ ≤ b * ‖z‖ ^ 2)
    (hW : WolfeConditions f f' c₁ c₂ x (-H (f' x)) α) (hc₁ : 0 ≤ c₁) (hc₂ : c₂ < 1) (hα : 0 ≤ α)
    (hL : ‖f' (x + α • -H (f' x)) - f' x‖ ≤ L * ‖x + α • -H (f' x) - x‖)
    (hPL : 2 * μ * (f x - fs) ≤ ‖f' x‖ ^ 2) :
    f (x + α • -H (f' x)) - fs ≤ (1 - 2 * μ * c₁ * (1 - c₂) * a / (b * L)) * (f x - fs) := by
  have hc : 0 ≤ c₁ * (1 - c₂) := mul_nonneg hc₁ (by linarith)
  have hfac : 2 * μ * c₁ * (1 - c₂) * a / (b * L) * (f x - fs) =
      c₁ * (1 - c₂) * (a / (b * L)) * (2 * μ * (f x - fs)) := by ring
  have hbd : 2 * μ * c₁ * (1 - c₂) * a / (b * L) * (f x - fs) ≤
      c₁ * (1 - c₂) * (a / (b * L)) * ‖f' x‖ ^ 2 := by
    rw [hfac]
    gcongr
  rcases eq_or_ne (f' x) 0 with hg | hg
  · simp only [hg, map_zero, neg_zero, smul_zero, add_zero, norm_zero] at hbd ⊢
    linarith
  set g := f' x
  have hgn : 0 < ‖g‖ ^ 2 := by have := norm_pos_iff.2 hg; positivity
  have ht : 0 < ⟪H g, g⟫_ℝ := (mul_pos ha hgn).trans_le (hHa g)
  have hgp : ⟪g, -H g⟫_ℝ = -⟪H g, g⟫_ℝ := by rw [inner_neg_right, real_inner_comm]
  have h1 := (hW.mul_inner_sq_div_le hc₁ hc₂ hα (by rw [hgp]; linarith) hL).1
  have h2 := sq_norm_apply_le_of_inner_le hH hb
    (fun z ↦ (by positivity : 0 ≤ a * ‖z‖ ^ 2).trans (hHa z)) hHb g
  have hpn : 0 < ‖H g‖ ^ 2 := by
    have : H g ≠ 0 := by rintro h; simp [h] at ht
    have := norm_pos_iff.2 this
    positivity
  rw [hgp, neg_sq, norm_neg] at h1
  have h3 : a / b * ‖g‖ ^ 2 ≤ ⟪H g, g⟫_ℝ ^ 2 / ‖H g‖ ^ 2 := by
    rw [le_div_iff₀ hpn]
    calc a / b * ‖g‖ ^ 2 * ‖H g‖ ^ 2 ≤ a / b * ‖g‖ ^ 2 * (b * ⟪H g, g⟫_ℝ) := by gcongr
      _ = a * ‖g‖ ^ 2 * ⟪H g, g⟫_ℝ := by field_simp
      _ ≤ ⟪H g, g⟫_ℝ * ⟪H g, g⟫_ℝ := by gcongr; exact hHa g
      _ = _ := by ring
  have h4 : c₁ * (1 - c₂) * (a / b * ‖g‖ ^ 2) ≤ L * (f x - f (x + α • -H g)) :=
    (mul_le_mul_of_nonneg_left h3 hc).trans h1
  have h5 : c₁ * (1 - c₂) * (a / (b * L)) * ‖g‖ ^ 2 ≤ f x - f (x + α • -H g) := by
    rw [← mul_le_mul_iff_right₀ hL0]
    calc _ = c₁ * (1 - c₂) * (a / b * ‖g‖ ^ 2) := by field_simp
      _ ≤ _ := h4
  linarith

/-- The stored pairs of the L-BFGS method with memory `n` at the iteration `k`, newest first:
`(x (j + 1) - x j, g (j + 1) - g j)` for `j = k - 1, k - 2, …`, at most `n` of them
[NW, Algorithm 7.5][NW]. -/
def lbfgsPairs (x g : ℕ → E) (n k : ℕ) : List (E × E) :=
  (List.range (min k n)).map fun i ↦
    (x (k - 1 - i + 1) - x (k - 1 - i), g (k - 1 - i + 1) - g (k - 1 - i))

/-- A **run of the limited-memory BFGS method** [NW, Algorithm 7.5][NW], in the generality of
[Liu–Nocedal, Algorithm 6.1][LiuNocedal1989]: `x (k + 1) = x k - α k H_k ∇f (x k)` with steps
`α k ≥ 0` that satisfy the Wolfe conditions, where `H_k` results from `H₀ k` by the inverse BFGS
updates with a list `l k` of at most `n` pairs `(x (j + 1) - x j, ∇f (x (j + 1)) - ∇f (x j))` with
`j < k`, in any order. `ConvexAnalysis.lbfgsPairs` is the list of the `n` newest pairs. -/
structure IsLBFGSRun (f : E → ℝ) (f' : E → E) (c₁ c₂ : ℝ) (n : ℕ) (H₀ : ℕ → E →L[ℝ] E)
    (l : ℕ → List (E × E)) (x : ℕ → E) (α : ℕ → ℝ) : Prop where
  /-- The step, with the direction from the two-loop recursion. -/
  x_succ : ∀ k, x (k + 1) = x k + α k • -lbfgsInv (H₀ k) (l k) (f' (x k))
  /-- The steps are nonnegative. -/
  nonneg : ∀ k, 0 ≤ α k
  /-- The steps satisfy the Wolfe conditions. -/
  wolfe : ∀ k, WolfeConditions f f' c₁ c₂ (x k) (-lbfgsInv (H₀ k) (l k) (f' (x k))) (α k)
  /-- At most `n` pairs are stored. -/
  length_le : ∀ k, (l k).length ≤ n
  /-- The stored pairs come from previous steps. -/
  exists_of_mem : ∀ k, ∀ q ∈ l k, ∃ j < k, q = (x (j + 1) - x j, f' (x (j + 1)) - f' (x j))

omit [InnerProductSpace ℝ E] in
/-- At most `n` pairs are stored. -/
theorem length_lbfgsPairs_le (x g : ℕ → E) (n k : ℕ) : (lbfgsPairs x g n k).length ≤ n := by
  simp [lbfgsPairs]

omit [InnerProductSpace ℝ E] in
/-- The stored pairs come from previous steps. -/
theorem exists_of_mem_lbfgsPairs {x g : ℕ → E} {n k : ℕ} {q : E × E}
    (hq : q ∈ lbfgsPairs x g n k) : ∃ j < k, q = (x (j + 1) - x j, g (j + 1) - g j) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
  exact ⟨k - 1 - i, by have := List.mem_range.1 hi; omega, rfl⟩

/-- The linear factor of `ConvexAnalysis.IsLBFGSRun.sub_le_pow_mul`:
`1 - 2 μ c₁ (1 - c₂) a' / (b' M)` with the bounds `a'`, `b'` of `ConvexAnalysis.lbfgsInv_bounds` for
the L-BFGS matrices with memory `n`. -/
noncomputable def lbfgsFactor (a b m M μ c₁ c₂ : ℝ) (n : ℕ) : ℝ :=
  1 - 2 * μ * c₁ * (1 - c₂) * (a⁻¹ + n * M)⁻¹ /
    (((M / m) ^ n * b + (∑ i ∈ Finset.range n, (M / m) ^ i) / m) * M)

/-- The linear factor is less than `1`. -/
theorem lbfgsFactor_lt_one {a b m M μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hM : 0 < M)
    (hμ : 0 < μ) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (n : ℕ) : lbfgsFactor a b m M μ c₁ c₂ n < 1 := by
  have : 0 < 1 - c₂ := by linarith
  unfold lbfgsFactor
  have : 0 < 2 * μ * c₁ * (1 - c₂) * (a⁻¹ + n * M)⁻¹ /
    (((M / m) ^ n * b + (∑ i ∈ Finset.range n, (M / m) ^ i) / m) * M) := by positivity
  linarith

namespace IsLBFGSRun

variable {H₀ : ℕ → E →L[ℝ] E} {l : ℕ → List (E × E)} {x : ℕ → E} {α : ℕ → ℝ} {n : ℕ}
  {a b m M μ fs : ℝ}

/-- The bounds of `ConvexAnalysis.lbfgsInv_bounds` at the iteration `k` of a run, if the previous
steps satisfy `m ‖s‖² ≤ ⟪y, s⟫` and `‖y‖² ≤ M ⟪y, s⟫`. -/
theorem bounds (h : IsLBFGSRun f f' c₁ c₂ n H₀ l x α) (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 < m)
    (hmM : m ≤ M) {k : ℕ}
    (hHa : ∀ z, a * ‖z‖ ^ 2 ≤ ⟪H₀ k z, z⟫_ℝ) (hHb : ∀ z, ⟪H₀ k z, z⟫_ℝ ≤ b * ‖z‖ ^ 2)
    (hs : ∀ j < k, m * ‖x (j + 1) - x j‖ ^ 2 ≤
      ⟪f' (x (j + 1)) - f' (x j), x (j + 1) - x j⟫_ℝ)
    (hy : ∀ j < k, ‖f' (x (j + 1)) - f' (x j)‖ ^ 2 ≤
      M * ⟪f' (x (j + 1)) - f' (x j), x (j + 1) - x j⟫_ℝ) (z : E) :
    (a⁻¹ + n * M)⁻¹ * ‖z‖ ^ 2 ≤ ⟪lbfgsInv (H₀ k) (l k) z, z⟫_ℝ ∧
      ⟪lbfgsInv (H₀ k) (l k) z, z⟫_ℝ ≤
        ((M / m) ^ n * b + (∑ i ∈ Finset.range n, (M / m) ^ i) / m) * ‖z‖ ^ 2 :=
  lbfgsInv_bounds ha hb hm hmM hHa hHb (h.length_le k) (fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := h.exists_of_mem k q hq
    exact ⟨hs j hj, hy j hj⟩) z

/-- **Linear convergence of the function values of L-BFGS** along a run whose steps satisfy
`m ‖s‖² ≤ ⟪y, s⟫` and `‖y‖² ≤ M ⟪y, s⟫` and whose iterates satisfy the Polyak–Łojasiewicz inequality
`2 μ (f x - f⋆) ≤ ‖∇f(x)‖²`: `f (x k) - f⋆ ≤ r ^ k (f (x 0) - f⋆)` with the explicit factor
`r = lbfgsFactor a b m M μ c₁ c₂ n`. The matrices `H₀ k` are symmetric with
`a ‖z‖² ≤ ⟪H₀ k z, z⟫ ≤ b ‖z‖²`, at all iterates where the gradient does not vanish. -/
theorem sub_le_pow_mul (h : IsLBFGSRun f f' c₁ c₂ n H₀ l x α) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hmM : m ≤ M) (hH : ∀ k, f' (x k) ≠ 0 → (H₀ k : E →ₗ[ℝ] E).IsSymmetric ∧
      ∀ z, a * ‖z‖ ^ 2 ≤ ⟪H₀ k z, z⟫_ℝ ∧ ⟪H₀ k z, z⟫_ℝ ≤ b * ‖z‖ ^ 2)
    (hs : ∀ k, m * ‖x (k + 1) - x k‖ ^ 2 ≤
      ⟪f' (x (k + 1)) - f' (x k), x (k + 1) - x k⟫_ℝ)
    (hy : ∀ k, ‖f' (x (k + 1)) - f' (x k)‖ ^ 2 ≤
      M * ⟪f' (x (k + 1)) - f' (x k), x (k + 1) - x k⟫_ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ < 1) (hfs : ∀ k, fs ≤ f (x k))
    (hPL : ∀ k, 2 * μ * (f (x k) - fs) ≤ ‖f' (x k)‖ ^ 2) (k : ℕ) :
    f (x k) - fs ≤ lbfgsFactor a b m M μ c₁ c₂ n ^ k * (f (x 0) - fs) := by
  have hM : 0 < M := hm.trans_le hmM
  refine le_pow_mul_of_succ_le (u := fun k ↦ f (x k) - fs) (fun k ↦ sub_nonneg.2 (hfs k))
    (fun k ↦ ?_) k
  have hc : 0 ≤ 1 - c₂ := by linarith
  rcases eq_or_ne (f' (x k)) 0 with hg | hg
  · have h1 := hPL k
    have h2 : f (x (k + 1)) = f (x k) := by rw [h.x_succ, hg]; simp
    rw [hg, norm_zero] at h1
    have h3 : (1 - lbfgsFactor a b m M μ c₁ c₂ n) * (f (x k) - fs) =
        c₁ * (1 - c₂) * ((a⁻¹ + n * M)⁻¹ /
          (((M / m) ^ n * b + (∑ i ∈ Finset.range n, (M / m) ^ i) / m) * M)) *
          (2 * μ * (f (x k) - fs)) := by
      unfold lbfgsFactor; ring
    have h4 : (1 - lbfgsFactor a b m M μ c₁ c₂ n) * (f (x k) - fs) ≤ 0 := by
      rw [h3]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa using h1)
    rw [h2]
    linarith
  · obtain ⟨hsym, hbd⟩ := hH k hg
    have hB := h.bounds ha hb.le hm hmM (fun z ↦ (hbd z).1) (fun z ↦ (hbd z).2)
      (fun j _ ↦ hs j) (fun j _ ↦ hy j)
    have hL := norm_le_mul_norm_of_norm_sq_le_mul_inner hM.le (hy k)
    rw [h.x_succ k] at hL ⊢
    exact WolfeConditions.sub_le_mul_of_inner_bounds (isSymmetric_lbfgsInv hsym (l k))
      (by positivity) (by positivity) hM (fun z ↦ (hB z).1) (fun z ↦ (hB z).2) (h.wolfe k) hc₁ hc₂
      (h.nonneg k) hL (hPL k)

/-- The iterates of L-BFGS stay in the level set of `x 0`, and the bounds for `H₀ k` may be shown
along the run: it suffices to prove them at `k` for a nonzero gradient, iterates `x 0, …, x k` in
the level set, and a nonzero last step. -/
theorem apply_le_and_bounds (h : IsLBFGSRun f f' c₁ c₂ n H₀ l x α) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hmM : m ≤ M)
    (hmono : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) → m * ‖y - z‖ ^ 2 ≤ ⟪f' y - f' z, y - z⟫_ℝ)
    (hcoco : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      ‖f' y - f' z‖ ^ 2 ≤ M * ⟪f' y - f' z, y - z⟫_ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : c₂ < 1)
    (hH : ∀ k, f' (x k) ≠ 0 → (∀ j ≤ k, f (x j) ≤ f (x 0)) → (∀ j, k = j + 1 → x (j + 1) ≠ x j) →
      (H₀ k : E →ₗ[ℝ] E).IsSymmetric ∧
        ∀ z, a * ‖z‖ ^ 2 ≤ ⟪H₀ k z, z⟫_ℝ ∧ ⟪H₀ k z, z⟫_ℝ ≤ b * ‖z‖ ^ 2) (k : ℕ) :
    f (x k) ≤ f (x 0) ∧ (f' (x k) ≠ 0 → (H₀ k : E →ₗ[ℝ] E).IsSymmetric ∧
      ∀ z, a * ‖z‖ ^ 2 ≤ ⟪H₀ k z, z⟫_ℝ ∧ ⟪H₀ k z, z⟫_ℝ ≤ b * ‖z‖ ^ 2) := by
  have hM : 0 < M := hm.trans_le hmM
  -- where the gradient does not vanish, the direction is a descent direction
  have hdesc : ∀ k, (∀ j ≤ k, f (x j) ≤ f (x 0)) → f' (x k) ≠ 0 →
      (∀ z, a * ‖z‖ ^ 2 ≤ ⟪H₀ k z, z⟫_ℝ ∧ ⟪H₀ k z, z⟫_ℝ ≤ b * ‖z‖ ^ 2) →
      ⟪f' (x k), -lbfgsInv (H₀ k) (l k) (f' (x k))⟫_ℝ < 0 := fun k hk hg hbd ↦ by
    have hB := (h.bounds ha hb.le hm hmM (fun z ↦ (hbd z).1) (fun z ↦ (hbd z).2)
      (fun j hj ↦ hmono _ _ (hk _ hj) (hk _ hj.le))
      (fun j hj ↦ hcoco _ _ (hk _ hj) (hk _ hj.le)) (f' (x k))).1
    have hgn : 0 < ‖f' (x k)‖ ^ 2 := by have := norm_pos_iff.2 hg; positivity
    rw [inner_neg_right, real_inner_comm, neg_lt_zero]
    exact (by positivity : 0 < (a⁻¹ + n * M)⁻¹ * ‖f' (x k)‖ ^ 2).trans_le hB
  suffices hmain : ∀ k, (∀ j ≤ k, f (x j) ≤ f (x 0)) ∧ (f' (x k) ≠ 0 →
      (H₀ k : E →ₗ[ℝ] E).IsSymmetric ∧
      ∀ z, a * ‖z‖ ^ 2 ≤ ⟪H₀ k z, z⟫_ℝ ∧ ⟪H₀ k z, z⟫_ℝ ≤ b * ‖z‖ ^ 2) from
    ⟨(hmain k).1 k le_rfl, (hmain k).2⟩
  intro k
  induction k with
  | zero =>
    have h0 : ∀ j ≤ 0, f (x j) ≤ f (x 0) := fun j hj ↦ by rw [Nat.le_zero.1 hj]
    exact ⟨h0, fun hg ↦ hH 0 hg h0 fun j hj ↦ absurd hj (by omega)⟩
  | succ k ih =>
    obtain ⟨hlev, hbd⟩ := ih
    have hle : f (x (k + 1)) ≤ f (x k) := by
      rcases eq_or_ne (f' (x k)) 0 with hg | hg
      · rw [h.x_succ, hg]; simp
      · rw [h.x_succ]
        exact (h.wolfe k).1.le hc₁ (h.nonneg k) (hdesc k hlev hg (hbd hg).2).le
    have hlev' : ∀ j ≤ k + 1, f (x j) ≤ f (x 0) := fun j hj ↦ by
      rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · exact hlev j (by omega)
      · rw [show j = k + 1 by omega]
        exact hle.trans (hlev k le_rfl)
    refine ⟨hlev', fun hg ↦ hH (k + 1) hg hlev' ?_⟩
    rintro j hj heq
    obtain rfl : j = k := by omega
    -- a zero step contradicts the curvature condition
    rw [heq] at hg
    have h1 := hdesc j hlev hg (hbd hg).2
    have h2 := (h.wolfe j).2
    rw [← h.x_succ, heq] at h2
    nlinarith

end IsLBFGSRun

/-- **Existence of the minimizer**: a function on a real Hilbert space with gradient `f'` that is
`m`-strongly convex, `m > 0`, on its level set `{y | f y ≤ f x₀}` has a minimizer. -/
theorem exists_isMinOn_of_strongConvexOn_setOf_le [CompleteSpace E] {m : ℝ} {x₀ : E}
    (hf' : ∀ y, HasGradientAt f (f' y) y) (hm : 0 < m)
    (hconv : StrongConvexOn {y | f y ≤ f x₀} m f) : ∃ xs, IsMinOn f univ xs := by
  set S := {y | f y ≤ f x₀}
  have hx0 : x₀ ∈ S := le_refl (f x₀)
  have hcont : Continuous f :=
    continuous_iff_continuousAt.2 fun y ↦ (hf' y).differentiableAt.continuousAt
  have hbdd : BddBelow (f '' S) := by
    refine ⟨f x₀ - ‖f' x₀‖ ^ 2 / (2 * m), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 := StrongConvexOn.add_hasGradientWithinAt_add_le hconv hx0 hy
      (HasGradientAt.hasGradientWithinAt (hf' x₀))
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (f' x₀) (y - x₀))
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (m * ‖y - x₀‖ - ‖f' x₀‖)]
  have hne : (f '' S).Nonempty := ⟨_, x₀, hx0, rfl⟩
  set I := sInf (f '' S)
  have hI : ∀ y ∈ S, I ≤ f y := fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩
  -- a minimizing sequence is a Cauchy sequence
  have hseq : ∀ k : ℕ, ∃ y ∈ S, f y < I + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne
      (show I < I + 1 / ((k : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
    exact ⟨y, hy, h⟩
  choose u huS hu using hseq
  have hmid : ∀ y ∈ S, ∀ z ∈ S, m / 8 * ‖y - z‖ ^ 2 ≤ (f y - I) / 2 + (f z - I) / 2 := by
    intro y hy z hz
    have h1 := hconv.2 hy hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h2 := hI _ (hconv.1 hy hz (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    simp only [smul_eq_mul] at h1
    linarith
  have hlim0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcau : CauchySeq u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim0).2 (m / 8 * ε ^ 2) (by positivity)).exists
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hmid _ (huS k) _ (huS N)
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have h3 : m / 8 * ‖u k - u N‖ ^ 2 < m / 8 * ε ^ 2 := by linarith [hu k, hu N]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h3 (by positivity))
  obtain ⟨xs, hxs⟩ := cauchySeq_tendsto_of_complete hcau
  have hval : f xs ≤ I := by
    have h1 : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f xs)) := (hcont.tendsto xs).comp hxs
    have h2 : Tendsto (fun k : ℕ ↦ I + 1 / ((k : ℝ) + 1)) atTop (𝓝 I) := by
      simpa using hlim0.const_add I
    exact le_of_tendsto_of_tendsto' h1 h2 fun k ↦ (hu k).le
  refine ⟨xs, fun y _ ↦ ?_⟩
  change f xs ≤ f y
  rcases le_or_gt (f y) (f x₀) with hy | hy
  · exact hval.trans (hI y hy)
  · exact (hval.trans (hI x₀ hx0)).trans hy.le

namespace IsLBFGSRun

variable {H₀ : ℕ → E →L[ℝ] E} {l : ℕ → List (E × E)} {x : ℕ → E} {α : ℕ → ℝ} {n : ℕ}
  {a b m M : ℝ}

/-- **R-linear convergence of L-BFGS** [Liu–Nocedal, Theorem 6.1][LiuNocedal1989]: let `f` be
`m`-strongly convex, `m > 0`, on its level set `{y | f y ≤ f (x 0)}` (which is then convex), with a
gradient `f'` that is `1 / M`-cocoercive there, `m ≤ M`, and let the matrices `H₀ k` be symmetric
with `a ‖z‖² ≤ ⟪H₀ k z, z⟫ ≤ b ‖z‖²`, `a, b > 0`. Then an L-BFGS run with Wolfe steps,
`0 < c₁`, `c₂ < 1`, satisfies `f (x k) - f x⋆ ≤ r ^ k (f (x 0) - f x⋆)` for the unique minimizer
`x⋆` with the explicit `r = lbfgsFactor a b m M m c₁ c₂ n < 1`, and `x k → x⋆` R-linearly with the
factor `√r`. Liu and Nocedal assume `f` twice continuously differentiable on `ℝⁿ` with Hessian
bounds and prove that some `r` exists; here only a gradient is needed, in every Hilbert space. -/
theorem convergesRLinearly [CompleteSpace E] (h : IsLBFGSRun f f' c₁ c₂ n H₀ l x α)
    (hf' : ∀ y, HasGradientAt f (f' y) y) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hmM : m ≤ M)
    (hconv : StrongConvexOn {y | f y ≤ f (x 0)} m f)
    (hcoco : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      ‖f' y - f' z‖ ^ 2 ≤ M * ⟪f' y - f' z, y - z⟫_ℝ)
    (hH : ∀ k, f' (x k) ≠ 0 → (H₀ k : E →ₗ[ℝ] E).IsSymmetric ∧
      ∀ z, a * ‖z‖ ^ 2 ≤ ⟪H₀ k z, z⟫_ℝ ∧ ⟪H₀ k z, z⟫_ℝ ≤ b * ‖z‖ ^ 2)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    ∃ xs, IsMinOn f univ xs ∧ (∀ y, IsMinOn f univ y → y = xs) ∧
      (∀ k, f (x k) - f xs ≤ lbfgsFactor a b m M m c₁ c₂ n ^ k * (f (x 0) - f xs)) ∧
      ConvergesRLinearly (√(lbfgsFactor a b m M m c₁ c₂ n)) x xs := by
  have hgr := fun y ↦ HasGradientAt.hasGradientWithinAt (s := {y | f y ≤ f (x 0)}) (hf' y)
  have hgrowth : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      f y + ⟪f' y, z - y⟫_ℝ + m / 2 * ‖z - y‖ ^ 2 ≤ f z := fun y z hy hz ↦
    StrongConvexOn.add_hasGradientWithinAt_add_le hconv hy hz (hgr y)
  have hmono : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      m * ‖y - z‖ ^ 2 ≤ ⟪f' y - f' z, y - z⟫_ℝ := fun y z hy hz ↦ by
    have := StrongConvexOn.mul_norm_sub_sq_le_inner_of_hasGradientWithinAt hconv hy hz
      (hgr y) (hgr z)
    rwa [real_inner_comm] at this
  have hlev := fun k ↦ (h.apply_le_and_bounds ha hb hm hmM hmono hcoco hc₁.le hc₂
    (fun k hg _ _ ↦ hH k hg) k).1
  obtain ⟨xs, hmin⟩ := exists_isMinOn_of_strongConvexOn_setOf_le hf' hm hconv
  have hmin' : ∀ y, f xs ≤ f y := fun y ↦ hmin (mem_univ y)
  have hg0 : f' xs = 0 := gradient_eq_zero_of_isMinOn (hf' xs) hmin
  have hsq : ∀ y, f y ≤ f (x 0) → m / 2 * ‖y - xs‖ ^ 2 ≤ f y - f xs := fun y hy ↦ by
    have := hgrowth xs y (hmin' _) hy
    rw [hg0, inner_zero_left, add_zero] at this
    linarith
  have hrate : ∀ k, f (x k) - f xs ≤ lbfgsFactor a b m M m c₁ c₂ n ^ k * (f (x 0) - f xs) := by
    refine h.sub_le_pow_mul ha hb hm hmM hH (fun k ↦ hmono _ _ (hlev _) (hlev _))
      (fun k ↦ hcoco _ _ (hlev _) (hlev _)) hc₁.le hc₂ (fun k ↦ hmin' _) fun k ↦ ?_
    have h1 := hgrowth (x k) xs (hlev k) (hmin' _)
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (f' (x k)) (xs - x k))
    nlinarith [sq_nonneg (m * ‖xs - x k‖ - ‖f' (x k)‖)]
  refine ⟨xs, hmin, fun y hy ↦ ?_, hrate, ?_, √(2 / m * (f (x 0) - f xs)),
    Eventually.of_forall fun k ↦ ?_⟩
  · have hy' : f y ≤ f xs := hy (mem_univ xs)
    have h1 := hsq y (hy'.trans (hmin' _))
    have h2 : ‖y - xs‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h2 (sq_nonneg _))))
  · rw [Real.sqrt_lt' one_pos, one_pow]
    exact lbfgsFactor_lt_one ha hb hm (hm.trans_le hmM) hm hc₁ hc₂ n
  · set r := lbfgsFactor a b m M m c₁ c₂ n
    have hD : 0 ≤ f (x 0) - f xs := sub_nonneg.2 (hmin' _)
    have h1 : f (x k) - f xs ≤ (√r ^ k) ^ 2 * (f (x 0) - f xs) := by
      rcases le_or_gt 0 r with hr | hr
      · rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hr]
        exact hrate k
      · -- a negative factor is possible only if `x 0` is the minimizer
        have h2 : f (x 0) - f xs = 0 := by
          have h3 := hrate 1
          rw [pow_one] at h3
          have h4 := hmin' (x 1)
          nlinarith
        have h5 := hrate k
        rw [h2, mul_zero] at h5 ⊢
        exact h5
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2 := hsq _ (hlev k)
    calc ‖x k - xs‖ ^ 2 = 2 / m * (m / 2 * ‖x k - xs‖ ^ 2) := by field_simp
      _ ≤ 2 / m * ((√r ^ k) ^ 2 * (f (x 0) - f xs)) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
      _ = _ := by ring

/-- **R-linear convergence of L-BFGS with the scaling (7.20)** [NW, Algorithm 7.5][NW],
[Liu–Nocedal, Theorem 6.1][LiuNocedal1989]: `ConvexAnalysis.IsLBFGSRun.convergesRLinearly` for
`H₀ 0 = γ₀ I`, `γ₀ > 0`, and `H₀ (k + 1) = (⟪s k, y k⟫ / ⟪y k, y k⟫) I` with the last step `s k` and
the last change of gradients `y k`. The scaling factors lie in `[1 / M, 1 / m]`. -/
theorem convergesRLinearly_of_scaling [CompleteSpace E] {γ₀ : ℝ}
    (h : IsLBFGSRun f f' c₁ c₂ n H₀ l x α)
    (hf' : ∀ y, HasGradientAt f (f' y) y) (hm : 0 < m) (hmM : m ≤ M)
    (hconv : StrongConvexOn {y | f y ≤ f (x 0)} m f)
    (hcoco : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      ‖f' y - f' z‖ ^ 2 ≤ M * ⟪f' y - f' z, y - z⟫_ℝ)
    (hγ₀ : 0 < γ₀) (hH0 : H₀ 0 = γ₀ • 1)
    (hH : ∀ k, H₀ (k + 1) = (⟪x (k + 1) - x k, f' (x (k + 1)) - f' (x k)⟫_ℝ /
      ⟪f' (x (k + 1)) - f' (x k), f' (x (k + 1)) - f' (x k)⟫_ℝ) • 1)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) :
    ∃ xs, IsMinOn f univ xs ∧ (∀ y, IsMinOn f univ y → y = xs) ∧
      (∀ k, f (x k) - f xs ≤
        lbfgsFactor (min γ₀ (1 / M)) (max γ₀ (1 / m)) m M m c₁ c₂ n ^ k * (f (x 0) - f xs)) ∧
      ConvergesRLinearly (√(lbfgsFactor (min γ₀ (1 / M)) (max γ₀ (1 / m)) m M m c₁ c₂ n)) x xs := by
  have hM : 0 < M := hm.trans_le hmM
  have hgr := fun y ↦ HasGradientAt.hasGradientWithinAt (s := {y | f y ≤ f (x 0)}) (hf' y)
  have hmono : ∀ y z, f y ≤ f (x 0) → f z ≤ f (x 0) →
      m * ‖y - z‖ ^ 2 ≤ ⟪f' y - f' z, y - z⟫_ℝ := fun y z hy hz ↦ by
    have := StrongConvexOn.mul_norm_sub_sq_le_inner_of_hasGradientWithinAt hconv hy hz
      (hgr y) (hgr z)
    rwa [real_inner_comm] at this
  have ha : 0 < min γ₀ (1 / M) := lt_min hγ₀ (by positivity)
  have hb : 0 < max γ₀ (1 / m) := lt_max_of_lt_left hγ₀
  -- multiples of the identity
  have key : ∀ γ : ℝ, min γ₀ (1 / M) ≤ γ → γ ≤ max γ₀ (1 / m) →
      ((γ • 1 : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ z, min γ₀ (1 / M) * ‖z‖ ^ 2 ≤
        ⟪(γ • 1 : E →L[ℝ] E) z, z⟫_ℝ ∧
        ⟪(γ • 1 : E →L[ℝ] E) z, z⟫_ℝ ≤ max γ₀ (1 / m) * ‖z‖ ^ 2 := fun γ h1 h2 ↦ by
    refine ⟨fun u v ↦ ?_, fun z ↦ ?_⟩
    · simp [real_inner_smul_left, real_inner_smul_right]
    · have : ⟪(γ • 1 : E →L[ℝ] E) z, z⟫_ℝ = γ * ‖z‖ ^ 2 := by
        simp [real_inner_smul_left]
      rw [this]
      constructor <;> gcongr
  refine h.convergesRLinearly hf' ha hb hm hmM hconv hcoco (fun k ↦ (h.apply_le_and_bounds ha hb hm
    hmM hmono hcoco hc₁.le hc₂ (fun k _ hlev hne ↦ ?_) k).2) hc₁ hc₂
  rcases k with - | k
  · rw [hH0]
    exact key γ₀ (min_le_left _ _) (le_max_left _ _)
  · rw [hH k]
    have hs0 : 0 < ‖x (k + 1) - x k‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (hne k rfl))
      positivity
    have h1 := hmono _ _ (hlev (k + 1) le_rfl) (hlev k (by omega))
    have h2 := hcoco _ _ (hlev (k + 1) le_rfl) (hlev k (by omega))
    have h3 := abs_real_inner_le_norm (f' (x (k + 1)) - f' (x k)) (x (k + 1) - x k)
    rw [real_inner_self_eq_norm_sq, real_inner_comm]
    set s := x (k + 1) - x k
    set y := f' (x (k + 1)) - f' (x k)
    have hτ : 0 < ⟪y, s⟫_ℝ := (mul_pos hm hs0).trans_le h1
    have hy0 : 0 < ‖y‖ ^ 2 := by
      have : y ≠ 0 := by rintro h; simp [h] at hτ
      have := norm_pos_iff.2 this
      positivity
    refine key _ ((min_le_right _ _).trans ?_) (le_trans ?_ (le_max_right _ _))
    · rw [div_le_div_iff₀ hM hy0]
      linarith
    · rw [div_le_div_iff₀ hy0 hm, one_mul]
      have h4 : ⟪y, s⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 * ‖s‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        gcongr
      refine le_of_mul_le_mul_right ?_ hτ
      calc ⟪y, s⟫_ℝ * m * ⟪y, s⟫_ℝ = m * ⟪y, s⟫_ℝ ^ 2 := by ring
        _ ≤ m * (‖y‖ ^ 2 * ‖s‖ ^ 2) := by gcongr
        _ = ‖y‖ ^ 2 * (m * ‖s‖ ^ 2) := by ring
        _ ≤ _ := by gcongr

end IsLBFGSRun

end Convergence

/-! ### The compact representation of BFGS matrices -/

section Compact

variable {B : ℕ → E →L[ℝ] E} {s y : ℕ → E}

/-- The BFGS matrices `B 0, …, B n` along curvature pairs `⟪y k, s k⟫ > 0`, `k < n`, are symmetric
positive definite if `B 0` is. -/
theorem bfgs_isSymmetric_and_pos_of_lt {n : ℕ} (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ) (hB : ∀ k < n, B (k + 1) = bfgsUpdate (B k) (s k) (y k))
    (hsy : ∀ k < n, 0 < ⟪y k, s k⟫_ℝ) : ∀ k ≤ n, (B k : E →ₗ[ℝ] E).IsSymmetric ∧
      ∀ z, z ≠ 0 → 0 < ⟪B k z, z⟫_ℝ := by
  intro k hk
  induction k with
  | zero => exact ⟨hB0, hB0pd⟩
  | succ k ih =>
    have h := ih (by omega)
    rw [hB k hk]
    exact ⟨isSymmetric_bfgsUpdate h.1 _ _,
      fun z hz ↦ inner_bfgsUpdate_apply_self_pos h.1 h.2 (hsy k hk) hz⟩

/-- The compact representation in terms of solutions of the linear system with the middle matrix of
[NW, (7.24)][NW], written with sums over `ℕ`: the last pair is split off in the induction. -/
private theorem bfgs_apply_eq_sub_sum {n : ℕ} (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ) (hB : ∀ k < n, B (k + 1) = bfgsUpdate (B k) (s k) (y k))
    (hsy : ∀ k < n, 0 < ⟪y k, s k⟫_ℝ) (z : E) (u v : ℕ → ℝ)
    (h1 : ∀ j < n, ⟪s j, B 0 (z - ∑ i ∈ Finset.range n, u i • s i)⟫_ℝ =
      ∑ i ∈ Finset.range j, v i * ⟪s j, y i⟫_ℝ)
    (h2 : ∀ j < n, ⟪y j, z⟫_ℝ =
      (∑ i ∈ Finset.range n, if j < i then u i * ⟪s i, y j⟫_ℝ else 0) - v j * ⟪s j, y j⟫_ℝ) :
    B n z = B 0 (z - ∑ i ∈ Finset.range n, u i • s i) - ∑ i ∈ Finset.range n, v i • y i ∧
      (z = 0 → ∀ i < n, u i = 0 ∧ v i = 0) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    obtain ⟨hsym, hpos⟩ := bfgs_isSymmetric_and_pos_of_lt hB0 hB0pd (n := n)
      (fun k hk ↦ hB k (by omega)) (fun k hk ↦ hsy k (by omega)) n le_rfl
    have hτ := hsy n n.lt_succ_self
    have hs : s n ≠ 0 := by rintro h; simp [h] at hτ
    have hσ : 0 < ⟪s n, B n (s n)⟫_ℝ := by rw [real_inner_comm]; exact hpos _ hs
    have hz' : z - ∑ i ∈ Finset.range (n + 1), u i • s i =
        (z - u n • s n) - ∑ i ∈ Finset.range n, u i • s i := by
      rw [Finset.sum_range_succ]; abel
    -- the pairs before the last one solve the system for `z - u n • s n`
    obtain ⟨h3, h4⟩ := ih (fun k hk ↦ hB k (by omega)) (fun k hk ↦ hsy k (by omega))
      (z - u n • s n) (fun j hj ↦ by rw [← hz']; exact h1 j (by omega)) fun j hj ↦ by
        rw [inner_sub_right, real_inner_smul_right, h2 j (by omega), Finset.sum_range_succ,
          ite_eq_left hj, real_inner_comm (y j) (s n)]
        ring
    -- the last two equations
    have h5 : ⟪s n, B n (z - u n • s n)⟫_ℝ = 0 := by
      rw [h3, inner_sub_right, ← hz', h1 n n.lt_succ_self, inner_sum]
      simp [real_inner_smul_right]
    have hun : ⟪B n (s n), z⟫_ℝ = u n * ⟪s n, B n (s n)⟫_ℝ := by
      rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, sub_eq_zero] at h5
      rw [← h5]
      exact hsym (s n) z
    have hvn : ⟪y n, z⟫_ℝ = -v n * ⟪y n, s n⟫_ℝ := by
      rw [h2 n n.lt_succ_self, Finset.sum_eq_zero fun i hi ↦
        ite_eq_right (by have := Finset.mem_range.1 hi; omega), real_inner_comm (y n) (s n)]
      ring
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [hB n n.lt_succ_self, bfgsUpdate_apply, hun, hvn, mul_div_cancel_right₀ _ hσ.ne',
        mul_div_cancel_right₀ _ hτ.ne', hz', Finset.sum_range_succ, ← sub_sub, ← h3, map_sub,
        map_smul, neg_smul]
      abel
    · have hu0 : u n = 0 := by
        rw [h0, inner_zero_right] at hun
        exact (mul_eq_zero.1 hun.symm).resolve_right hσ.ne'
      have hv0 : v n = 0 := by
        rw [h0, inner_zero_right] at hvn
        exact neg_eq_zero.1 ((mul_eq_zero.1 hvn.symm).resolve_right hτ.ne')
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h4 (by rw [h0, hu0]; simp) i hi
      · exact ⟨hu0, hv0⟩

/-- The `2n × 2n` **middle matrix of the compact representation** [NW, (7.24)][NW] for the pairs
`(s i, y i)`, `i < n`, with the blocks `Sᵀ B₀ S`, `L`, `Lᵀ` and `-D`, where `L i j = ⟪s i, y j⟫` for
`i > j` and `0` otherwise (7.26), and `D` is diagonal with the entries `⟪s i, y i⟫` (7.27). -/
noncomputable def bfgsMiddleMatrix (B₀ : E →L[ℝ] E) (s y : ℕ → E) (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (.of fun i j ↦ ⟪s i, B₀ (s j)⟫_ℝ)
    (.of fun i j ↦ if j < i then ⟪s i, y j⟫_ℝ else 0)
    (.of fun i j ↦ if i < j then ⟪s j, y i⟫_ℝ else 0)
    (-Matrix.diagonal fun i : Fin n ↦ ⟪s i, y i⟫_ℝ)

/-- A solution of the system with the middle matrix, in terms of sums over `ℕ`. -/
private theorem bfgsMiddleMatrix_system {n : ℕ} {z : E} {w : Fin n ⊕ Fin n → ℝ}
    (hw : (bfgsMiddleMatrix (B 0) s y n).mulVec w =
      Sum.elim (fun i : Fin n ↦ ⟪s i, B 0 z⟫_ℝ) fun i : Fin n ↦ ⟪y i, z⟫_ℝ) :
    let u : ℕ → ℝ := fun i ↦ if h : i < n then w (.inl ⟨i, h⟩) else 0
    let v : ℕ → ℝ := fun i ↦ if h : i < n then w (.inr ⟨i, h⟩) else 0
    (∀ j < n, ⟪s j, B 0 (z - ∑ i ∈ Finset.range n, u i • s i)⟫_ℝ =
      ∑ i ∈ Finset.range j, v i * ⟪s j, y i⟫_ℝ) ∧
    ∀ j < n, ⟪y j, z⟫_ℝ =
      (∑ i ∈ Finset.range n, if j < i then u i * ⟪s i, y j⟫_ℝ else 0) - v j * ⟪s j, y j⟫_ℝ := by
  intro u v
  have hu : ∀ i : Fin n, u i = w (.inl i) := fun i ↦ by simp [u]
  have hv : ∀ i : Fin n, v i = w (.inr i) := fun i ↦ by simp [v]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have h := congrFun hw (.inl ⟨j, hj⟩)
    simp only [bfgsMiddleMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Sum.elim_inl,
      ← hu, ← hv] at h
    have e1 : ∑ i : Fin n, ⟪s j, B 0 (s i)⟫_ℝ * u i =
        ∑ i ∈ Finset.range n, ⟪s j, B 0 (s i)⟫_ℝ * u i :=
      Fin.sum_univ_eq_sum_range (fun i ↦ ⟪s j, B 0 (s i)⟫_ℝ * u i) n
    have e2 : ∑ i : Fin n, (if i < (⟨j, hj⟩ : Fin n) then ⟪s j, y i⟫_ℝ else 0) * v i =
        ∑ i ∈ Finset.range j, v i * ⟪s j, y i⟫_ℝ := by
      have := Fin.sum_univ_eq_sum_range
        (fun i ↦ (if i < j then ⟪s j, y i⟫_ℝ else 0) * v i) n
      simp only [Fin.lt_def]
      rw [this, ← Finset.sum_subset (Finset.range_subset_range.2 hj.le)]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          rw [ite_eq_left (Finset.mem_range.1 hi), mul_comm]
      · intro i _ hi
        rw [ite_eq_right (by simpa using hi), zero_mul]
    rw [e1, e2] at h
    rw [map_sub, inner_sub_right, map_sum, inner_sum, ← h]
    simp [real_inner_smul_right, mul_comm]
  · have h := congrFun hw (.inr ⟨j, hj⟩)
    simp only [bfgsMiddleMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inr,
      ← hu, ← hv, Matrix.neg_apply, Matrix.diagonal_apply] at h
    have e1 : ∑ i : Fin n, (if (⟨j, hj⟩ : Fin n) < i then ⟪s i, y j⟫_ℝ else 0) * u i =
        ∑ i ∈ Finset.range n, if j < i then u i * ⟪s i, y j⟫_ℝ else 0 := by
      have := Fin.sum_univ_eq_sum_range
        (fun i ↦ (if j < i then ⟪s i, y j⟫_ℝ else 0) * u i) n
      simp only [Fin.lt_def]
      rw [this]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have e2 : ∑ i : Fin n, -(if (⟨j, hj⟩ : Fin n) = i then ⟪s j, y j⟫_ℝ else 0) * v i =
        -(v j * ⟪s j, y j⟫_ℝ) := by
      rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi ↦ by simp [hi.symm]) (by simp)]
      simp [mul_comm]
    rw [e1, e2] at h
    rw [← h, sub_eq_add_neg]

/-- **The middle matrix is nonsingular** for a symmetric positive definite `B 0` and pairs with
`⟪y k, s k⟫ > 0`, which NW note after [NW, Theorem 7.4][NW]. -/
theorem det_bfgsMiddleMatrix_ne_zero {n : ℕ} {B₀ : E →L[ℝ] E}
    (hB0 : (B₀ : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B₀ z, z⟫_ℝ)
    (hsy : ∀ k < n, 0 < ⟪y k, s k⟫_ℝ) : (bfgsMiddleMatrix B₀ s y n).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let B : ℕ → E →L[ℝ] E := fun k ↦ k.rec B₀ fun k A ↦ bfgsUpdate A (s k) (y k)
  obtain ⟨h1, h2⟩ := bfgsMiddleMatrix_system (B := B) (s := s) (y := y) (z := 0) (w := w) <| by
    rw [show B 0 = B₀ from rfl, hw]
    ext i
    rcases i with i | i <;> simp
  have h := (bfgs_apply_eq_sub_sum (B := B) hB0 hB0pd (fun _ _ ↦ rfl) hsy 0 _ _ h1 h2).2 rfl
  refine hw0 (funext fun i ↦ ?_)
  rcases i with i | i
  · simpa using (h i i.2).1
  · simpa using (h i i.2).2

/-- **The compact representation of BFGS matrices** [NW, Theorem 7.4][NW]: if `B 0` is symmetric
positive definite, `B (k + 1)` is the BFGS update (6.19) of `B k` with the pair `(s k, y k)` and
`⟪y k, s k⟫ > 0` for `k < n`, then `B n = B₀ - [B₀ S, Y] M⁻¹ [B₀ S, Y]ᵀ` (7.24) with the middle
matrix `M` (`ConvexAnalysis.bfgsMiddleMatrix`), here applied to a vector `z`: with
`w = M⁻¹ (Sᵀ B₀ z, Yᵀ z)`, `B n z = B₀ z - ∑ i, w₁ i B₀ (s i) - ∑ i, w₂ i y i`. No finite dimension
is needed. -/
theorem bfgs_apply_eq_compact {n : ℕ} (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ) (hB : ∀ k < n, B (k + 1) = bfgsUpdate (B k) (s k) (y k))
    (hsy : ∀ k < n, 0 < ⟪y k, s k⟫_ℝ) (z : E) :
    let w := (bfgsMiddleMatrix (B 0) s y n)⁻¹.mulVec
      (Sum.elim (fun i : Fin n ↦ ⟪s i, B 0 z⟫_ℝ) fun i : Fin n ↦ ⟪y i, z⟫_ℝ)
    B n z = B 0 z - ∑ i : Fin n, w (.inl i) • B 0 (s i) - ∑ i : Fin n, w (.inr i) • y i := by
  intro w
  have hM := (isUnit_iff_ne_zero.2 (det_bfgsMiddleMatrix_ne_zero hB0 hB0pd hsy) :
    IsUnit (bfgsMiddleMatrix (B 0) s y n).det)
  have hw : (bfgsMiddleMatrix (B 0) s y n).mulVec w =
      Sum.elim (fun i : Fin n ↦ ⟪s i, B 0 z⟫_ℝ) fun i : Fin n ↦ ⟪y i, z⟫_ℝ := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  obtain ⟨h1, h2⟩ := bfgsMiddleMatrix_system hw
  rw [(bfgs_apply_eq_sub_sum hB0 hB0pd hB hsy z _ _ h1 h2).1, ← Fin.sum_univ_eq_sum_range
    (fun i ↦ (if h : i < n then w (.inl ⟨i, h⟩) else 0) • s i), ← Fin.sum_univ_eq_sum_range
    (fun i ↦ (if h : i < n then w (.inr ⟨i, h⟩) else 0) • y i), map_sub, map_sum]
  simp

end Compact

end ConvexAnalysis
