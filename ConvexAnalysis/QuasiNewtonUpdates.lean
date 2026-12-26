/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.QuasiNewton
public import ConvexAnalysis.ConjugateGradient

/-!
# Quasi-Newton updates: DFP, SR1 and the Broyden class

The quasi-Newton updates of [NW, Sections 6.1–6.3][NW] besides BFGS (`QuasiNewton.lean`): the DFP
update and its inverse form, the symmetric rank-one (SR1) update with its skipping rule, and the
Broyden class, which contains BFGS, DFP and SR1. For each: the secant equation, symmetry and,
where it holds, positive definiteness; the duality between DFP and BFGS; the degenerate value of
the Broyden class at which the update becomes singular. On quadratics: the hereditary secant
property and termination of SR1 ([NW, Theorem 6.1][NW]), and the hereditary secant property,
conjugacy, termination and `B n = A` for the Broyden class with exact line searches
([NW, Theorem 6.4][NW]).

## Main definitions

* `ConvexAnalysis.dfpUpdate B s y`, `ConvexAnalysis.dfpInvUpdate H s y`: the DFP update (6.13) of
  a Hessian approximation and (6.15) of an inverse Hessian approximation.
* `ConvexAnalysis.sr1Update B s y`: the SR1 update (6.24); (6.25) is `sr1Update H y s`.
* `ConvexAnalysis.SR1Condition r B s y`: the condition (6.26) under which the SR1 update is
  applied; `ConvexAnalysis.sr1SkipUpdate r B s y` applies the update if it holds and keeps `B`
  otherwise.
* `ConvexAnalysis.broydenVec B s y`, `ConvexAnalysis.broydenUpdate B s y φ`: the vector `v`
  (6.33) and the Broyden class (6.32).
* `ConvexAnalysis.broydenMu B H s y`: `μ = ⟪y, H y⟫ ⟪s, B s⟫ / ⟪y, s⟫²` (6.38) with `H = B⁻¹`;
  the degenerate value (6.37) is `φᶜ = 1 / (1 - μ)`.

## Main statements

* `ConvexAnalysis.dfpUpdate_eq_bfgsInvUpdate`, `ConvexAnalysis.dfpInvUpdate_eq_bfgsUpdate`:
  **DFP and BFGS are dual**: each is the other with `s` and `y` exchanged
  [NW, Section 6.1][NW].
* `ConvexAnalysis.dfpUpdate_apply_self`, `ConvexAnalysis.isSymmetric_dfpUpdate`,
  `ConvexAnalysis.inner_dfpUpdate_apply_self_pos`,
  `ConvexAnalysis.dfpInvUpdate_apply_dfpUpdate_apply`: the secant equation, symmetry, positive
  definiteness for `⟪y, s⟫ > 0`, and the inverse.
* `ConvexAnalysis.sr1Update_apply_self`, `ConvexAnalysis.isSymmetric_sr1Update`,
  `ConvexAnalysis.SR1Condition.inner_ne_zero`, `ConvexAnalysis.sr1SkipUpdate_apply_self`: SR1 is
  well defined and satisfies the secant equation where (6.26) holds.
* `ConvexAnalysis.broydenUpdate_zero`, `ConvexAnalysis.broydenUpdate_one`,
  `ConvexAnalysis.broydenUpdate_eq_add`, `ConvexAnalysis.broydenUpdate_eq_sr1Update`: **BFGS,
  DFP and SR1 are members of the Broyden class**, and `B⁺ = (1 - φ) B_BFGS + φ B_DFP`.
* `ConvexAnalysis.broydenUpdate_apply_self`, `ConvexAnalysis.isSymmetric_broydenUpdate`,
  `ConvexAnalysis.inner_broydenUpdate_apply_self_pos`: the Broyden class satisfies the secant
  equation, is symmetric, and is **positive definite for `φ ≥ 0`** if `B` is and `⟪y, s⟫ > 0`
  [NW, Section 6.3][NW].
* `ConvexAnalysis.broydenUpdate_apply_eq_zero`,
  `ConvexAnalysis.inner_broydenUpdate_apply_self_pos_of_one_add_mul_pos`: **the degenerate value**
  [NW, (6.37)][NW]: the update is singular for `1 + φ (μ - 1) = 0` and positive definite for
  `1 + φ (μ - 1) > 0`; `ConvexAnalysis.one_le_broydenMu`: `μ ≥ 1`, so `φᶜ ≤ 0`.
* `ConvexAnalysis.sr1_hereditary`, `ConvexAnalysis.sr1_apply_apply_eq`,
  `ConvexAnalysis.sr1_quadratic_termination_of_inner_ne_zero`,
  `ConvexAnalysis.sr1_quadratic_termination`: **SR1 on quadratics** [NW, Theorem 6.1][NW]: the
  hereditary secant property (6.29), `H n = A⁻¹` after `n` independent steps, and termination
  after at most `n + 1` steps.
* `ConvexAnalysis.sr1_not_forall_inner_ne_zero`, `ConvexAnalysis.sr1_eq_zero_of_inner_ne_zero`,
  `ConvexAnalysis.sr1_iterate_one_eq_half_and_iterate_two_eq_zero`,
  `ConvexAnalysis.sr1_iterate_succ_eq_and_inner_eq`: **[NW, Theorem 6.1][NW] fails as stated**:
  its hypothesis is vacuous, `n` steps do not suffice, and SR1 can stall from a positive definite
  `H 0`.
* `ConvexAnalysis.broyden_quadratic_hereditary`, `ConvexAnalysis.broyden_quadratic_pos`,
  `ConvexAnalysis.broyden_quadratic_pos_of_one_add_mul_pos`,
  `ConvexAnalysis.broyden_quadratic_eq_zero`, `ConvexAnalysis.broyden_quadratic_eq`: **the
  Broyden class with exact line searches on quadratics** [NW, Theorem 6.4][NW]: hereditary
  secant equations, conjugate steps, positive definiteness above the degenerate value,
  termination in at most `n` steps and `B n = A`.

## Implementation notes

Operators are `E →L[ℝ] E` on a real inner product space, rank-one terms are
`InnerProductSpace.rankOne`, and symmetry and positive definiteness are stated as in
`QuasiNewton.lean`. With Lean's `x / 0 = 0` the updates are total; the theorems state the
nondegeneracy they need (`⟪y, s⟫ ≠ 0`, `⟪s, B s⟫ ≠ 0`, `⟪y - B s, s⟫ ≠ 0`).
The Broyden class is written as `bfgsUpdate B s y + φ ⟪s, B s⟫ v vᵀ`, (6.32). The degenerate
value is handled without matrix determinants: `B_BFGS⁻¹ v` is the vector that `B⁺` maps to
`(1 + φ (μ - 1)) v`, and positive definiteness for `1 + φ (μ - 1) > 0` follows from the
Cauchy–Schwarz inequality for the form of `B_BFGS`.

The quadratic theorems use the hereditary property and the fact that among `s 0, …, s n` in
dimension `n` some `s k` lies in the span of the earlier ones
(`ConvexAnalysis.exists_le_finrank_mem_span_image_Iio`).

**[NW, Theorem 6.1][NW] needs corrections.** NW assume `⟪s k - H k y k, y k⟫ ≠ 0` for all `k`.
(a) This hypothesis is vacuous, both literally and for the iterations performed: at the first
`k ≤ n` with `s k` in the span of the earlier steps, `H k y k = s k`
(`ConvexAnalysis.sr1_not_forall_inner_ne_zero`), and a unit step from `∇f_k ≠ 0` to the solution
has a vanishing denominator, so the condition for all `k` with `∇f_k ≠ 0` forces `∇f_0 = 0`
(`ConvexAnalysis.sr1_eq_zero_of_inner_ne_zero`). (b) Only the reading "for the updates whose
result is used" (`∇f_{k+1} ≠ 0`) is satisfiable, and under it the bound "at most `n` steps" is
false: on `ℝ`, `x² / 2` from `x 0 = 1` with `H 0 = 1/2` needs two steps
(`ConvexAnalysis.sr1_iterate_one_eq_half_and_iterate_two_eq_zero`). `n + 1` steps suffice
(`ConvexAnalysis.sr1_quadratic_termination_of_inner_ne_zero`), as NW's own proof says: "the step
taken at `x_n` is the Newton step, and so the next iterate `x_{n+1}` will be the solution, and the
algorithm terminates". (c) With NW's convention that the update is skipped when `s k = H k y k`,
NW's proof uses the nonsingularity of `H k`, which is not assumed and need not be preserved, even
from a positive definite `H 0`: for `‖x‖² / 2` on `ℝ²` from `x 0 = (1, 1)` with
`H 0 = diag (3/5, 6/5)`, `H 1` is singular and the method stalls at `x 1 = (2/5, -1/5)`
(`ConvexAnalysis.sr1_iterate_succ_eq_and_inner_eq`). `ConvexAnalysis.sr1_quadratic_termination`
assumes `H 0, …, H n` injective. `A` need only be symmetric, not positive definite.

**[NW, Theorem 6.4][NW]** is stated without proof. Here (ii) includes `j = 0` (NW list
`j = k - 1, …, 1`, a slip), and the hereditary secant property and the conjugacy hold for every
symmetric `B 0` and every `φ k`, as long as the directions `p k` exist, without positive
definiteness of `B k` (NW's remark after the theorem allows nonsingular `B k`); the hypotheses
are needed only for the first `k` steps, so the results apply to runs that break down later.
NW's hypothesis `φ k ≥ φᶜ` admits `φ k = φᶜ`, where `B (k + 1)` is singular
(`ConvexAnalysis.broydenUpdate_apply_eq_zero`); termination is proved for positive definite
`B k`, which `φ k ≥ 0` gives (as NW state in Section 6.3, `ConvexAnalysis.broyden_quadratic_pos`)
and more generally `1 + φ k (μ k - 1) > 0`
(`ConvexAnalysis.broyden_quadratic_pos_of_one_add_mul_pos`).

Left out: the claims of Theorem 6.4 that the iterates do not depend on `φ k` and coincide with
those of the conjugate gradient method for `B 0 = I`; the eigenvalue interlacing of
[NW, Theorem 6.3][NW] (it needs ordered eigenvalues of `A^(1/2) B⁻¹ A^(1/2)` and an interlacing
theorem for rank-two perturbations, which Mathlib lacks); the convergence of the SR1 matrices
[NW, Theorem 6.2][NW] and the `n + 1`-step superlinear convergence of the SR1 trust-region method
[NW, Theorem 6.7][NW] (both from the literature NW cite, with long proofs); and the
Sherman–Morrison form of the inverse SR1 update. The superlinear convergence of BFGS is in
`QuasiNewtonSuperlinear.lean`.

Mathlib has no quasi-Newton methods, and no open Mathlib PR proposes them (searched on 2026-12-03
for BFGS, quasi-Newton, SR1, DFP, Broyden, secant update, Dennis–Moré, superlinear). optlib has
no quasi-Newton method. ReasBook's formalization of [Sun–Yuan][SunYuan2006] (branch v4.30.0,
Chapter 5, matrices on `EuclideanSpace ℝ (Fin n)`) proves the positive definiteness criteria of
DFP and of the Broyden class (Theorems 5.1.5, 5.2.2) and the degenerate value (Theorem 5.2.3)
without `sorry`; its quadratic termination theorems for SR1 and the Broyden class
(Theorems 5.1.2, 5.2.1) contain `sorry` there and are proved on its later branch
`book/optimization-lean432`. Its Theorem 5.1.2 states termination of SR1 after `n + 1` steps.
Nothing is adapted from it.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections
  6.1–6.3 ((6.13)–(6.38), Theorems 6.1 and 6.4).
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapter 5.

## Tags

quasi-Newton method, DFP update, SR1 update, Broyden class, secant equation, positive
definiteness, quadratic termination, conjugate directions
-/

@[expose] public section

open Set Filter Topology Asymptotics
open scoped InnerProductSpace
open InnerProductSpace (rankOne)

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The DFP update -/

section DFP

/-- The **DFP update** of a Hessian approximation `B` [NW, (6.13)][NW]:
`B⁺ = (I - ρ y sᵀ) B (I - ρ s yᵀ) + ρ y yᵀ` with `ρ = 1 / ⟪y, s⟫`. It is the inverse BFGS
update with `s` and `y` exchanged (`ConvexAnalysis.dfpUpdate_eq_bfgsInvUpdate`). -/
noncomputable def dfpUpdate (B : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  (1 - (⟪y, s⟫_ℝ)⁻¹ • rankOne ℝ y s) ∘L B ∘L (1 - (⟪y, s⟫_ℝ)⁻¹ • rankOne ℝ s y) +
    (⟪y, s⟫_ℝ)⁻¹ • rankOne ℝ y y

/-- The **DFP update of the inverse Hessian approximation** `Hm` [NW, (6.15)][NW]:
`H⁺ = Hm - (Hm y) (Hm y)ᵀ / ⟪y, Hm y⟫ + s sᵀ / ⟪y, s⟫`; for symmetric `Hm`, `(Hm y) (Hm y)ᵀ`
is NW's `Hm y yᵀ Hm`. It is the BFGS update with `s` and `y` exchanged
(`ConvexAnalysis.dfpInvUpdate_eq_bfgsUpdate`). -/
noncomputable def dfpInvUpdate (Hm : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  Hm - (⟪y, Hm y⟫_ℝ)⁻¹ • rankOne ℝ (Hm y) (Hm y) + (⟪y, s⟫_ℝ)⁻¹ • rankOne ℝ s s

variable {B Hm : E →L[ℝ] E} {s y : E}

/-- **DFP is dual to BFGS** [NW, Section 6.1][NW]: the DFP update of `B` is the inverse BFGS
update with the roles of `s` and `y` exchanged. -/
theorem dfpUpdate_eq_bfgsInvUpdate (B : E →L[ℝ] E) (s y : E) :
    dfpUpdate B s y = bfgsInvUpdate B y s := by
  rw [dfpUpdate, bfgsInvUpdate, real_inner_comm s y]

/-- **DFP is dual to BFGS** [NW, Section 6.1][NW]: the DFP update of the inverse `Hm` is the
BFGS update with the roles of `s` and `y` exchanged. -/
theorem dfpInvUpdate_eq_bfgsUpdate (Hm : E →L[ℝ] E) (s y : E) :
    dfpInvUpdate Hm s y = bfgsUpdate Hm y s := by
  rw [dfpInvUpdate, bfgsUpdate, real_inner_comm s y]

/-- The DFP update applied to `z`: with `w = z - (⟪y, z⟫ / ⟪y, s⟫) s`,
`B⁺ z = B w - (⟪s, B w⟫ / ⟪y, s⟫) y + (⟪y, z⟫ / ⟪y, s⟫) y`. -/
theorem dfpUpdate_apply (B : E →L[ℝ] E) (s y z : E) :
    dfpUpdate B s y z =
      B (z - (⟪y, z⟫_ℝ / ⟪y, s⟫_ℝ) • s) -
        (⟪s, B (z - (⟪y, z⟫_ℝ / ⟪y, s⟫_ℝ) • s)⟫_ℝ / ⟪y, s⟫_ℝ) • y +
        (⟪y, z⟫_ℝ / ⟪y, s⟫_ℝ) • y := by
  rw [dfpUpdate_eq_bfgsInvUpdate, bfgsInvUpdate_apply, real_inner_comm s y]

/-- The **secant equation** of the DFP update, `B⁺ s = y` [NW, (6.6)][NW], if `⟪y, s⟫ ≠ 0`. -/
theorem dfpUpdate_apply_self (hτ : ⟪y, s⟫_ℝ ≠ 0) : dfpUpdate B s y s = y := by
  rw [dfpUpdate_eq_bfgsInvUpdate]
  exact bfgsInvUpdate_apply_self (by rwa [real_inner_comm])

/-- The **secant equation** of the inverse DFP update, `H⁺ y = s`, if `⟪y, Hm y⟫ ≠ 0` and
`⟪y, s⟫ ≠ 0`. -/
theorem dfpInvUpdate_apply_self (hσ : ⟪y, Hm y⟫_ℝ ≠ 0) (hτ : ⟪y, s⟫_ℝ ≠ 0) :
    dfpInvUpdate Hm s y y = s := by
  rw [dfpInvUpdate_eq_bfgsUpdate]
  exact bfgsUpdate_apply_self hσ (by rwa [real_inner_comm])

/-- The DFP update of a symmetric `B` is symmetric. -/
theorem isSymmetric_dfpUpdate (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (s y : E) :
    (dfpUpdate B s y : E →ₗ[ℝ] E).IsSymmetric := by
  rw [dfpUpdate_eq_bfgsInvUpdate]
  exact isSymmetric_bfgsInvUpdate hB y s

/-- The inverse DFP update of a symmetric `Hm` is symmetric. -/
theorem isSymmetric_dfpInvUpdate (hH : (Hm : E →ₗ[ℝ] E).IsSymmetric) (s y : E) :
    (dfpInvUpdate Hm s y : E →ₗ[ℝ] E).IsSymmetric := by
  rw [dfpInvUpdate_eq_bfgsUpdate]
  exact isSymmetric_bfgsUpdate hH y s

/-- **The DFP update preserves positive definiteness** under the curvature condition
`⟪y, s⟫ > 0` [NW, Section 6.1][NW]; symmetry of `B` is not needed. -/
theorem inner_dfpUpdate_apply_self_pos (hB : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ)
    (hτ : 0 < ⟪y, s⟫_ℝ) {z : E} (hz : z ≠ 0) : 0 < ⟪dfpUpdate B s y z, z⟫_ℝ := by
  rw [dfpUpdate_eq_bfgsInvUpdate]
  exact inner_bfgsInvUpdate_apply_self_pos hB (by rwa [real_inner_comm]) hz

/-- **The inverse DFP update preserves positive definiteness** under the curvature condition
`⟪y, s⟫ > 0`, for symmetric positive definite `Hm`. -/
theorem inner_dfpInvUpdate_apply_self_pos (hH : (Hm : E →ₗ[ℝ] E).IsSymmetric)
    (hHpd : ∀ z, z ≠ 0 → 0 < ⟪Hm z, z⟫_ℝ) (hτ : 0 < ⟪y, s⟫_ℝ) {z : E} (hz : z ≠ 0) :
    0 < ⟪dfpInvUpdate Hm s y z, z⟫_ℝ := by
  rw [dfpInvUpdate_eq_bfgsUpdate]
  exact inner_bfgsUpdate_apply_self_pos hH hHpd (by rwa [real_inner_comm]) hz

/-- The two forms of the DFP update are inverse to each other (NW derive (6.15) from (6.13) by
the Sherman–Morrison–Woodbury formula): if `Hm` is symmetric, `Hm (B z) = z` for all `z`,
`⟪y, Hm y⟫ ≠ 0` and `⟪y, s⟫ ≠ 0`, then `H⁺ (B⁺ z) = z`. -/
theorem dfpInvUpdate_apply_dfpUpdate_apply (hH : (Hm : E →ₗ[ℝ] E).IsSymmetric)
    (hHB : ∀ z, Hm (B z) = z) (hσ : ⟪y, Hm y⟫_ℝ ≠ 0) (hτ : ⟪y, s⟫_ℝ ≠ 0) (z : E) :
    dfpInvUpdate Hm s y (dfpUpdate B s y z) = z := by
  rw [dfpInvUpdate_eq_bfgsUpdate, dfpUpdate_eq_bfgsInvUpdate]
  exact bfgsUpdate_apply_bfgsInvUpdate_apply hH hHB hσ (by rwa [real_inner_comm]) z

end DFP

/-! ### The SR1 update -/

section SR1

/-- The **symmetric rank-one (SR1) update** [NW, (6.24)][NW]:
`B⁺ = B + (y - B s) (y - B s)ᵀ / ⟪y - B s, s⟫`. The update of the inverse approximation
[NW, (6.25)][NW] is the same formula with `s` and `y` exchanged, `sr1Update Hm y s`. With Lean's
`0⁻¹ = 0`, `B⁺ = B` when `⟪y - B s, s⟫ = 0`. -/
noncomputable def sr1Update (B : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  B + (⟪y - B s, s⟫_ℝ)⁻¹ • rankOne ℝ (y - B s) (y - B s)

/-- The **SR1 skipping rule** [NW, (6.26)][NW]: the update is applied only if
`|⟪s, y - B s⟫| ≥ r ‖s‖ ‖y - B s‖`. -/
def SR1Condition (r : ℝ) (B : E →L[ℝ] E) (s y : E) : Prop :=
  r * (‖s‖ * ‖y - B s‖) ≤ |⟪s, y - B s⟫_ℝ|

open Classical in
/-- The SR1 update with the skipping rule of [NW, Algorithm 6.2][NW]: `sr1Update B s y` if
`ConvexAnalysis.SR1Condition r B s y` holds, and `B` otherwise. -/
noncomputable def sr1SkipUpdate (r : ℝ) (B : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  if SR1Condition r B s y then sr1Update B s y else B

variable {B : E →L[ℝ] E} {s y : E}

/-- The SR1 update applied to `z`: `B⁺ z = B z + (⟪y - B s, z⟫ / ⟪y - B s, s⟫) (y - B s)`. -/
theorem sr1Update_apply (B : E →L[ℝ] E) (s y z : E) :
    sr1Update B s y z = B z + (⟪y - B s, z⟫_ℝ / ⟪y - B s, s⟫_ℝ) • (y - B s) := by
  simp only [sr1Update, add_apply, smul_apply, InnerProductSpace.rankOne_apply, div_eq_inv_mul,
    mul_smul]

/-- If `B s = y`, the SR1 update leaves `B` unchanged (NW's second case). -/
theorem sr1Update_of_apply_eq (h : B s = y) : sr1Update B s y = B := by
  simp [sr1Update, h]

/-- The **secant equation** of the SR1 update, `B⁺ s = y` [NW, (6.6)][NW], whenever the update
is well defined in NW's sense: `⟪y - B s, s⟫ ≠ 0` unless `y = B s`. -/
theorem sr1Update_apply_self (h : y - B s ≠ 0 → ⟪y - B s, s⟫_ℝ ≠ 0) :
    sr1Update B s y s = y := by
  by_cases hy : y - B s = 0
  · rw [sr1Update_of_apply_eq (sub_eq_zero.1 hy).symm, (sub_eq_zero.1 hy)]
  · rw [sr1Update_apply, div_self (h hy), one_smul]
    abel

/-- The SR1 update of a symmetric `B` is symmetric. -/
theorem isSymmetric_sr1Update (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (s y : E) :
    (sr1Update B s y : E →ₗ[ℝ] E).IsSymmetric := by
  intro z w
  simp only [ContinuousLinearMap.coe_coe, sr1Update_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  have := hB z w
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this, real_inner_comm z (y - B s)]
  ring

/-- Under the skipping rule with `r > 0` and `s ≠ 0`, the SR1 update is well defined
(`⟪y - B s, s⟫ ≠ 0` unless `y = B s`), so it satisfies the secant equation. -/
theorem SR1Condition.inner_ne_zero {r : ℝ} (h : SR1Condition r B s y) (hr : 0 < r)
    (hs : s ≠ 0) (hy : y - B s ≠ 0) : ⟪y - B s, s⟫_ℝ ≠ 0 := by
  intro h0
  rw [SR1Condition, real_inner_comm, h0, abs_zero] at h
  have : 0 < r * (‖s‖ * ‖y - B s‖) := by
    have := norm_pos_iff.2 hs
    have := norm_pos_iff.2 hy
    positivity
  linarith

/-- The SR1 update with the skipping rule satisfies the secant equation `B⁺ s = y` if the
update is not skipped (`r > 0`, `s ≠ 0`). -/
theorem sr1SkipUpdate_apply_self {r : ℝ} (h : SR1Condition r B s y) (hr : 0 < r) (hs : s ≠ 0) :
    sr1SkipUpdate r B s y s = y := by
  simp only [sr1SkipUpdate, h, ↓reduceIte]
  exact sr1Update_apply_self (h.inner_ne_zero hr hs)

/-- The SR1 update with the skipping rule keeps a symmetric `B` symmetric. -/
theorem isSymmetric_sr1SkipUpdate {r : ℝ} (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (s y : E) :
    (sr1SkipUpdate r B s y : E →ₗ[ℝ] E).IsSymmetric := by
  unfold sr1SkipUpdate
  split_ifs
  · exact isSymmetric_sr1Update hB s y
  · exact hB

end SR1

/-! ### The Broyden class -/

section Broyden

/-- The vector `v = y / ⟪y, s⟫ - B s / ⟪s, B s⟫` of the Broyden class [NW, (6.33)][NW]. -/
noncomputable def broydenVec (B : E →L[ℝ] E) (s y : E) : E :=
  (⟪y, s⟫_ℝ)⁻¹ • y - (⟪s, B s⟫_ℝ)⁻¹ • B s

/-- The **Broyden class** of updates [NW, (6.32)][NW]:
`B⁺ = B_BFGS + φ ⟪s, B s⟫ v vᵀ` with `v = ConvexAnalysis.broydenVec B s y`. The parameter
`φ = 0` gives BFGS, `φ = 1` DFP (`ConvexAnalysis.broydenUpdate_one`), and
`φ = ⟪y, s⟫ / (⟪y, s⟫ - ⟪s, B s⟫)` SR1 (`ConvexAnalysis.broydenUpdate_eq_sr1Update`); the
restricted class is `φ ∈ [0, 1]`. -/
noncomputable def broydenUpdate (B : E →L[ℝ] E) (s y : E) (φ : ℝ) : E →L[ℝ] E :=
  bfgsUpdate B s y + (φ * ⟪s, B s⟫_ℝ) • rankOne ℝ (broydenVec B s y) (broydenVec B s y)

variable {B Hm : E →L[ℝ] E} {s y : E} {φ : ℝ}

/-- The Broyden update applied to `z`: `B⁺ z = B_BFGS z + φ ⟪s, B s⟫ ⟪v, z⟫ v`. -/
theorem broydenUpdate_apply (B : E →L[ℝ] E) (s y : E) (φ : ℝ) (z : E) :
    broydenUpdate B s y φ z =
      bfgsUpdate B s y z + (φ * ⟪s, B s⟫_ℝ * ⟪broydenVec B s y, z⟫_ℝ) • broydenVec B s y := by
  simp [broydenUpdate, mul_smul]

/-- The Broyden class with `φ = 0` is the BFGS update. -/
@[simp] theorem broydenUpdate_zero (B : E →L[ℝ] E) (s y : E) :
    broydenUpdate B s y 0 = bfgsUpdate B s y := by
  simp [broydenUpdate]

/-- With `s = y = 0` every Broyden update leaves `B` unchanged (with Lean's `0⁻¹ = 0`). -/
theorem broydenUpdate_zero_zero (B : E →L[ℝ] E) (φ : ℝ) : broydenUpdate B 0 0 φ = B := by
  simp [broydenUpdate, broydenVec, bfgsUpdate_zero_zero]

/-- `⟪v, s⟫ = 0` for the vector `v` of the Broyden class, if `⟪y, s⟫ ≠ 0` and `⟪s, B s⟫ ≠ 0`. -/
theorem inner_broydenVec_self (hσ : ⟪s, B s⟫_ℝ ≠ 0) (hτ : ⟪y, s⟫_ℝ ≠ 0) :
    ⟪broydenVec B s y, s⟫_ℝ = 0 := by
  rw [broydenVec, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm s (B s), inv_mul_cancel₀ hτ, inv_mul_cancel₀ hσ, sub_self]

/-- The **secant equation** of the Broyden class, `B⁺ s = y` [NW, Section 6.3][NW], if
`⟪s, B s⟫ ≠ 0` and `⟪y, s⟫ ≠ 0`. -/
theorem broydenUpdate_apply_self (hσ : ⟪s, B s⟫_ℝ ≠ 0) (hτ : ⟪y, s⟫_ℝ ≠ 0) (φ : ℝ) :
    broydenUpdate B s y φ s = y := by
  rw [broydenUpdate_apply, inner_broydenVec_self hσ hτ, bfgsUpdate_apply_self hσ hτ]
  simp

/-- The Broyden update of a symmetric `B` is symmetric. -/
theorem isSymmetric_broydenUpdate (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (s y : E) (φ : ℝ) :
    (broydenUpdate B s y φ : E →ₗ[ℝ] E).IsSymmetric := by
  intro z w
  have h := isSymmetric_bfgsUpdate hB s y z w
  simp only [ContinuousLinearMap.coe_coe] at h ⊢
  rw [broydenUpdate_apply, broydenUpdate_apply, inner_add_left, inner_add_right, h,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm z (broydenVec B s y)]
  ring

/-- The quadratic form of the Broyden update:
`⟪B⁺ z, z⟫ = ⟪B_BFGS z, z⟫ + φ ⟪s, B s⟫ ⟪v, z⟫²`. -/
theorem inner_broydenUpdate_apply_self (B : E →L[ℝ] E) (s y : E) (φ : ℝ) (z : E) :
    ⟪broydenUpdate B s y φ z, z⟫_ℝ =
      ⟪bfgsUpdate B s y z, z⟫_ℝ + φ * ⟪s, B s⟫_ℝ * ⟪broydenVec B s y, z⟫_ℝ ^ 2 := by
  rw [broydenUpdate_apply, inner_add_left, real_inner_smul_left]
  ring

/-- **The Broyden class with `φ ≥ 0` preserves positive definiteness** under the curvature
condition `⟪y, s⟫ > 0` [NW, Section 6.3][NW]; this contains the restricted class `φ ∈ [0, 1]`. -/
theorem inner_broydenUpdate_apply_self_pos (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hBpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) (hτ : 0 < ⟪y, s⟫_ℝ) (hφ : 0 ≤ φ) {z : E}
    (hz : z ≠ 0) : 0 < ⟪broydenUpdate B s y φ z, z⟫_ℝ := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hτ
  have hσ : 0 < ⟪s, B s⟫_ℝ := by
    rw [real_inner_comm]
    exact hBpd s hs
  rw [inner_broydenUpdate_apply_self]
  have := inner_bfgsUpdate_apply_self_pos hB hBpd hτ hz
  have : 0 ≤ φ * ⟪s, B s⟫_ℝ * ⟪broydenVec B s y, z⟫_ℝ ^ 2 := by positivity
  linarith

/-- **DFP is the member `φ = 1` of the Broyden class** [NW, Section 6.3][NW], for symmetric `B`
with `⟪s, B s⟫ ≠ 0`. -/
theorem broydenUpdate_one (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hσ : ⟪s, B s⟫_ℝ ≠ 0) :
    broydenUpdate B s y 1 = dfpUpdate B s y := by
  have hsym : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := fun u v ↦ hB u v
  ext z
  rw [broydenUpdate_apply, bfgsUpdate_apply, dfpUpdate_apply, broydenVec, map_sub, map_smul,
    inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, ← hsym s z]
  match_scalars <;> field_simp <;> ring

/-- **The Broyden class is the line through BFGS and DFP** [NW, Section 6.3][NW]:
`B⁺ = (1 - φ) B_BFGS + φ B_DFP` for symmetric `B` with `⟪s, B s⟫ ≠ 0`. -/
theorem broydenUpdate_eq_add (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hσ : ⟪s, B s⟫_ℝ ≠ 0)
    (φ : ℝ) :
    broydenUpdate B s y φ = (1 - φ) • bfgsUpdate B s y + φ • dfpUpdate B s y := by
  rw [← broydenUpdate_one hB hσ]
  ext z
  simp only [broydenUpdate_apply, add_apply, smul_apply]
  module

/-- **SR1 is a member of the Broyden class** [NW, Section 6.3][NW]: for symmetric `B`,
`⟪s, B s⟫ ≠ 0`, `⟪y, s⟫ ≠ 0` and `⟪y, s⟫ ≠ ⟪s, B s⟫`, the Broyden update with
`φ = ⟪y, s⟫ / (⟪y, s⟫ - ⟪s, B s⟫)` is the SR1 update. -/
theorem broydenUpdate_eq_sr1Update (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hσ : ⟪s, B s⟫_ℝ ≠ 0)
    (hτ : ⟪y, s⟫_ℝ ≠ 0) (hτσ : ⟪y, s⟫_ℝ - ⟪s, B s⟫_ℝ ≠ 0) :
    broydenUpdate B s y (⟪y, s⟫_ℝ / (⟪y, s⟫_ℝ - ⟪s, B s⟫_ℝ)) = sr1Update B s y := by
  have hsym : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := fun u v ↦ hB u v
  have hden : ⟪y - B s, s⟫_ℝ = ⟪y, s⟫_ℝ - ⟪s, B s⟫_ℝ := by
    rw [inner_sub_left, real_inner_comm s (B s)]
  ext z
  rw [broydenUpdate_apply, bfgsUpdate_apply, sr1Update_apply, hden, broydenVec, inner_sub_left,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  match_scalars <;> field_simp <;> ring

/-- The number `μ = ⟪y, Hm y⟫ ⟪s, B s⟫ / ⟪y, s⟫²` of [NW, (6.38)][NW], with `Hm` the inverse of
`B`. -/
noncomputable def broydenMu (B Hm : E →L[ℝ] E) (s y : E) : ℝ :=
  ⟪y, Hm y⟫_ℝ * ⟪s, B s⟫_ℝ / ⟪y, s⟫_ℝ ^ 2

/-- `μ ≥ 1` [NW, (6.38)][NW] (Cauchy–Schwarz), for symmetric positive semidefinite `B` with a
right inverse `Hm` and `⟪y, s⟫ ≠ 0`; so the degenerate value `φᶜ = 1 / (1 - μ)` of (6.37) is
`≤ 0` when `μ ≠ 1`. -/
theorem one_le_broydenMu (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ)
    (hBH : ∀ z, B (Hm z) = z) (hτ : ⟪y, s⟫_ℝ ≠ 0) : 1 ≤ broydenMu B Hm s y := by
  have h := inner_map_sq_le_mul hB hB0 (Hm y) s
  simp only [ContinuousLinearMap.coe_coe, hBH] at h
  rw [real_inner_comm s (B s)] at h
  rw [broydenMu, le_div_iff₀ (by positivity), one_mul]
  exact h

/-- The quadratic form of the inverse BFGS update at the Broyden vector:
`⟪s, B s⟫ ⟪H_BFGS v, v⟫ = μ - 1`, for symmetric `B`, `Hm` with `B (Hm z) = z`. -/
theorem mul_inner_bfgsInvUpdate_broydenVec (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hH : (Hm : E →ₗ[ℝ] E).IsSymmetric) (hBH : ∀ z, B (Hm z) = z) (hσ : ⟪s, B s⟫_ℝ ≠ 0)
    (hτ : ⟪y, s⟫_ℝ ≠ 0) :
    ⟪s, B s⟫_ℝ * ⟪bfgsInvUpdate Hm s y (broydenVec B s y), broydenVec B s y⟫_ℝ =
      broydenMu B Hm s y - 1 := by
  have hBs : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := fun u v ↦ hB u v
  have hHs : ∀ u v, ⟪Hm u, v⟫_ℝ = ⟪u, Hm v⟫_ℝ := fun u v ↦ hH u v
  have hsv : ⟪s, broydenVec B s y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_broydenVec_self hσ hτ
  rw [inner_bfgsInvUpdate_apply]
  simp only [hsv, zero_div, zero_smul, sub_zero, zero_mul, add_zero]
  rw [broydenVec]
  have e1 : ⟪Hm y, B s⟫_ℝ = ⟪y, s⟫_ℝ := by rw [← hBs, hBH]
  have e2 : ⟪Hm (B s), B s⟫_ℝ = ⟪s, B s⟫_ℝ := by rw [← hBs, hBH, real_inner_comm]
  have e3 : ⟪Hm (B s), y⟫_ℝ = ⟪y, s⟫_ℝ := by rw [hHs, hBs, hBH, real_inner_comm]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, e1, e2, e3, broydenMu, real_inner_comm (Hm y) y]
  field_simp
  ring

/-- **The Broyden update at the inverse BFGS image of `v`**: for symmetric `B`, `Hm` with
`B (Hm z) = z`, `⟪s, B s⟫ ≠ 0` and `⟪y, s⟫ ≠ 0`,
`B⁺ (H_BFGS v) = (1 + φ (μ - 1)) v`. In particular `B⁺` is singular at the degenerate value
`φᶜ = 1 / (1 - μ)` of [NW, (6.37)][NW] (`ConvexAnalysis.broydenUpdate_apply_eq_zero`). -/
theorem broydenUpdate_apply_bfgsInvUpdate_broydenVec (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hH : (Hm : E →ₗ[ℝ] E).IsSymmetric) (hBH : ∀ z, B (Hm z) = z) (hσ : ⟪s, B s⟫_ℝ ≠ 0)
    (hτ : ⟪y, s⟫_ℝ ≠ 0) (φ : ℝ) :
    broydenUpdate B s y φ (bfgsInvUpdate Hm s y (broydenVec B s y)) =
      (1 + φ * (broydenMu B Hm s y - 1)) • broydenVec B s y := by
  have key := mul_inner_bfgsInvUpdate_broydenVec hB hH hBH hσ hτ
  rw [real_inner_comm (broydenVec B s y)] at key
  rw [broydenUpdate_apply, bfgsUpdate_apply_bfgsInvUpdate_apply hB hBH hσ hτ, mul_assoc, key]
  module

/-- **The Broyden update is singular at the degenerate value** `φᶜ = 1 / (1 - μ)`
[NW, (6.37)][NW]: if `1 + φ (μ - 1) = 0`, then `B⁺` maps the nonzero vector `H_BFGS v` to `0`. -/
theorem broydenUpdate_apply_eq_zero (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hH : (Hm : E →ₗ[ℝ] E).IsSymmetric) (hBH : ∀ z, B (Hm z) = z) (hσ : ⟪s, B s⟫_ℝ ≠ 0)
    (hτ : ⟪y, s⟫_ℝ ≠ 0) (hφ : 1 + φ * (broydenMu B Hm s y - 1) = 0) :
    broydenUpdate B s y φ (bfgsInvUpdate Hm s y (broydenVec B s y)) = 0 ∧
      bfgsInvUpdate Hm s y (broydenVec B s y) ≠ 0 := by
  refine ⟨by rw [broydenUpdate_apply_bfgsInvUpdate_broydenVec hB hH hBH hσ hτ, hφ, zero_smul],
    fun h ↦ ?_⟩
  have key := mul_inner_bfgsInvUpdate_broydenVec hB hH hBH hσ hτ
  simp only [h, inner_zero_left, mul_zero] at key
  rw [← key, mul_zero, add_zero] at hφ
  exact one_ne_zero hφ

/-- **The Broyden update preserves positive definiteness for `φ > φᶜ`** [NW, Section 6.3][NW]:
for symmetric positive definite `B` with a symmetric right inverse `Hm`, `⟪y, s⟫ > 0` and
`1 + φ (μ - 1) > 0` (which holds for every `φ ≥ 0`, as `μ ≥ 1`, and is NW's condition
`φ > φᶜ = 1 / (1 - μ)` when `μ > 1`), `B⁺` is positive definite. -/
theorem inner_broydenUpdate_apply_self_pos_of_one_add_mul_pos
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hBpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ)
    (hH : (Hm : E →ₗ[ℝ] E).IsSymmetric)
    (hBH : ∀ z, B (Hm z) = z) (hτ : 0 < ⟪y, s⟫_ℝ) (hφ : 0 < 1 + φ * (broydenMu B Hm s y - 1))
    {z : E} (hz : z ≠ 0) : 0 < ⟪broydenUpdate B s y φ z, z⟫_ℝ := by
  rcases le_or_gt 0 φ with hφ0 | hφ0
  · exact inner_broydenUpdate_apply_self_pos hB hBpd hτ hφ0 hz
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hτ
  have hσ : 0 < ⟪s, B s⟫_ℝ := by
    rw [real_inner_comm]
    exact hBpd s hs
  set Bb := bfgsUpdate B s y
  set v := broydenVec B s y
  set u := bfgsInvUpdate Hm s y v
  have hBb : (Bb : E →ₗ[ℝ] E).IsSymmetric := isSymmetric_bfgsUpdate hB s y
  have hBb0 : ∀ w, 0 ≤ ⟪Bb w, w⟫_ℝ := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (inner_bfgsUpdate_apply_self_pos hB hBpd hτ hw).le
  have hBu : Bb u = v := bfgsUpdate_apply_bfgsInvUpdate_apply hB hBH hσ.ne' hτ.ne' v
  have hcs := inner_map_sq_le_mul hBb hBb0 u z
  simp only [ContinuousLinearMap.coe_coe, hBu] at hcs
  have hμ : ⟪s, B s⟫_ℝ * ⟪v, u⟫_ℝ = broydenMu B Hm s y - 1 := by
    rw [← real_inner_comm v u]
    exact mul_inner_bfgsInvUpdate_broydenVec hB hH hBH hσ.ne' hτ.ne'
  have hpos := inner_bfgsUpdate_apply_self_pos hB hBpd hτ hz
  rw [inner_broydenUpdate_apply_self]
  have h1 : φ * ⟪s, B s⟫_ℝ * (⟪v, u⟫_ℝ * ⟪Bb z, z⟫_ℝ) ≤ φ * ⟪s, B s⟫_ℝ * ⟪v, z⟫_ℝ ^ 2 :=
    mul_le_mul_of_nonpos_left hcs (mul_neg_of_neg_of_pos hφ0 hσ).le
  have h2 : ⟪Bb z, z⟫_ℝ * (1 + φ * (broydenMu B Hm s y - 1)) =
      ⟪Bb z, z⟫_ℝ + φ * ⟪s, B s⟫_ℝ * ⟪v, u⟫_ℝ * ⟪Bb z, z⟫_ℝ := by
    rw [← hμ]
    ring
  nlinarith [mul_pos hpos hφ]


/-- A positive definite operator on a finite-dimensional space is invertible. -/
theorem isInvertible_of_inner_pos [FiniteDimensional ℝ E] {B : E →L[ℝ] E}
    (hpd : ∀ z, z ≠ 0 → 0 < ⟪B z, z⟫_ℝ) : B.IsInvertible := by
  have hinj : Function.Injective (B : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    by_contra hne
    have h := hpd z hne
    simp only [ContinuousLinearMap.coe_coe] at hz
    rw [hz, inner_zero_left] at h
    exact lt_irrefl _ h
  exact ⟨(LinearEquiv.ofInjectiveEndo (B : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- The inverse of an invertible symmetric operator is symmetric. -/
theorem isSymmetric_inverse {B : E →L[ℝ] E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hinv : B.IsInvertible) : ((B.inverse : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe]
  have h := hB (B.inverse u) (B.inverse v)
  simp only [ContinuousLinearMap.coe_coe, hinv.self_apply_inverse] at h
  exact h.symm

end Broyden

/-! ### Quadratic termination of SR1 and of the Broyden class -/

section Quadratic

/-- Among `s 0, …, s n` in a space of dimension `n`, some `s k` lies in the span of the vectors
before it. -/
theorem exists_le_finrank_mem_span_image_Iio [FiniteDimensional ℝ E] (s : ℕ → E) :
    ∃ k ≤ Module.finrank ℝ E, s k ∈ Submodule.span ℝ (s '' Iio k) := by
  by_contra h
  push Not at h
  have hli : ∀ k ≤ Module.finrank ℝ E + 1, LinearIndepOn ℝ s (Iio k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show Iio (k + 1) = insert k (Iio k) by ext j; simp]
      exact (ih (by omega)).insert (h k (by omega))
  have := (hli _ le_rfl).fintype_card_le_finrank
  simp at this

/-- If a linear map `T` satisfies `T (A (s j)) = s j` for `j < k`, then `T (A w) = w` for every
`w` in the span of `s 0, …, s (k - 1)`. -/
theorem apply_apply_eq_of_mem_span {A T : E →L[ℝ] E} {s : ℕ → E} {k : ℕ}
    (h : ∀ j < k, T (A (s j)) = s j) {w : E} (hw : w ∈ Submodule.span ℝ (s '' Iio k)) :
    T (A w) = w := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    exact h j hj
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, map_add, hu, hw]
  | smul a u _ hu => rw [map_smul, map_smul, hu]

/-- Two linear maps that agree on `n = dim E` linearly independent vectors are equal. -/
theorem eq_of_linearIndependent_of_apply_eq [FiniteDimensional ℝ E] {S T : E →L[ℝ] E}
    {s : ℕ → E} (hli : LinearIndependent ℝ fun j : Fin (Module.finrank ℝ E) ↦ s j)
    (h : ∀ j < Module.finrank ℝ E, S (s j) = T (s j)) : S = T := by
  refine ContinuousLinearMap.coe_injective
    (LinearMap.ext_on_range (hli.span_eq_top_of_card_eq_finrank' (by simp)) fun i ↦ ?_)
  simpa using h i i.2

variable {A : E →L[ℝ] E}

section SR1

variable {s y : ℕ → E} {H : ℕ → E →L[ℝ] E}

/-- **The hereditary secant property of SR1 on quadratics** ((6.29) in the proof of
[NW, Theorem 6.1][NW]): if `y j = A (s j)` with symmetric `A` (the changes of gradients of a
quadratic), `H 0` is symmetric and, for `j < k`, `H (j + 1)` is the SR1 update (6.25) of `H j`,
well defined in NW's sense (`⟪s j - H j (y j), y j⟫ ≠ 0` unless `s j = H j (y j)`, in which case
the update leaves `H j` unchanged), then `H k` is symmetric and `H k (y j) = s j` for all `j < k`.
The steps `s j` can be any vectors: no line search, no positive definiteness of `A` or `H j`,
and no linear independence is needed. -/
theorem sr1_hereditary (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (hy : ∀ k, y k = A (s k))
    (hH0 : (H 0 : E →ₗ[ℝ] E).IsSymmetric) (k : ℕ)
    (hH : ∀ j < k, H (j + 1) = sr1Update (H j) (y j) (s j))
    (hden : ∀ j < k, s j - H j (y j) ≠ 0 → ⟪s j - H j (y j), y j⟫_ℝ ≠ 0) :
    (H k : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ j < k, H k (y j) = s j := by
  induction k with
  | zero => exact ⟨hH0, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    have ih := ih (fun j hj ↦ hH j (by omega)) (fun j hj ↦ hden j (by omega))
    refine ⟨by rw [hH k (by omega)]; exact isSymmetric_sr1Update ih.1 _ _, fun j hj ↦ ?_⟩
    rw [hH k (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | rfl
    · have e1 : ⟪H k (y k), y j⟫_ℝ = ⟪y k, s j⟫_ℝ := by
        have := ih.1 (y k) (y j)
        simp only [ContinuousLinearMap.coe_coe] at this
        rw [this, ih.2 j hjk]
      have e2 : ⟪s k - H k (y k), y j⟫_ℝ = 0 := by
        have := hA (s k) (s j)
        simp only [ContinuousLinearMap.coe_coe] at this
        rw [inner_sub_left, e1, hy k, hy j, this, sub_self]
      rw [sr1Update_apply, ih.2 j hjk, e2, zero_div, zero_smul, add_zero]
    · exact sr1Update_apply_self (hden j (by omega))

/-- **SR1 recovers the inverse Hessian of a quadratic** ([NW, Theorem 6.1][NW], second part): under
the hypotheses of `ConvexAnalysis.sr1_hereditary` for `k = n = dim E`, if `s 0, …, s (n - 1)` are
linearly independent, then `H n (A z) = z` for all `z`, that is, `H n = A⁻¹`. -/
theorem sr1_apply_apply_eq [FiniteDimensional ℝ E] (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hy : ∀ k, y k = A (s k)) (hH0 : (H 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hH : ∀ j < Module.finrank ℝ E, H (j + 1) = sr1Update (H j) (y j) (s j))
    (hden : ∀ j < Module.finrank ℝ E, s j - H j (y j) ≠ 0 → ⟪s j - H j (y j), y j⟫_ℝ ≠ 0)
    (hli : LinearIndependent ℝ fun j : Fin (Module.finrank ℝ E) ↦ s j) (z : E) :
    H (Module.finrank ℝ E) (A z) = z := by
  have h := eq_of_linearIndependent_of_apply_eq (S := (H (Module.finrank ℝ E)).comp A)
    (T := ContinuousLinearMap.id ℝ E) hli fun j hj ↦ by
      rw [ContinuousLinearMap.comp_apply, ← hy, ContinuousLinearMap.id_apply]
      exact (sr1_hereditary hA hy hH0 _ hH hden).2 j hj
  simpa using congrArg (fun T : E →L[ℝ] E ↦ T z) h

/-- Under the hereditary property, at the first `k ≤ n = dim E` at which `s k` lies in the span of
`s 0, …, s (k - 1)`, `H k (y k) = s k`: the SR1 denominator `⟪s k - H k (y k), y k⟫` vanishes. -/
theorem sr1_exists_apply_eq [FiniteDimensional ℝ E] (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hy : ∀ k, y k = A (s k)) (hH0 : (H 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hH : ∀ j < Module.finrank ℝ E, H (j + 1) = sr1Update (H j) (y j) (s j))
    (hden : ∀ j < Module.finrank ℝ E, ⟪s j - H j (y j), y j⟫_ℝ ≠ 0) :
    ∃ k ≤ Module.finrank ℝ E, H k (y k) = s k := by
  obtain ⟨k, hkn, hk⟩ := exists_le_finrank_mem_span_image_Iio s
  have hered := (sr1_hereditary hA hy hH0 k (fun j hj ↦ hH j (by omega))
    (fun j hj _ ↦ hden j (by omega))).2
  refine ⟨k, hkn, ?_⟩
  rw [hy k]
  exact apply_apply_eq_of_mem_span (fun j hj ↦ by rw [← hy j]; exact hered j hj) hk

/-- **The hypothesis of [NW, Theorem 6.1][NW] cannot hold**: NW assume
`⟪s k - H k (y k), y k⟫ ≠ 0` for all `k`. Under the hereditary property, this fails at the first
`k ≤ n = dim E` at which `s k` lies in the span of `s 0, …, s (k - 1)`, since then
`H k (y k) = s k`. So the theorem as stated is vacuous; see also
`ConvexAnalysis.sr1_eq_zero_of_inner_ne_zero` for the condition restricted to the iterations
performed. -/
theorem sr1_not_forall_inner_ne_zero [FiniteDimensional ℝ E] (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hy : ∀ k, y k = A (s k)) (hH0 : (H 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hH : ∀ k, H (k + 1) = sr1Update (H k) (y k) (s k)) :
    ¬ ∀ k, ⟪s k - H k (y k), y k⟫_ℝ ≠ 0 := by
  intro hall
  obtain ⟨k, -, h⟩ := sr1_exists_apply_eq hA hy hH0 (fun j _ ↦ hH j) (fun j _ ↦ hall j)
  exact hall k (by rw [h, sub_self, inner_zero_left])

/-- **SR1 with NW's condition at the iterations performed never reaches a stationary point**: for
any `f'` and the SR1 method with unit steps `x (k + 1) = x k - H k (f' (x k))` ((6.28)), if
`⟪s k - H k (y k), y k⟫ ≠ 0` whenever `f' (x k) ≠ 0` (`s k = x (k + 1) - x k`,
`y k = f' (x (k + 1)) - f' (x k)`), then `f' (x 0) ≠ 0` implies `f' (x k) ≠ 0` for all `k`: a
unit step from `f' (x k) ≠ 0` to `f' (x (k + 1)) = 0` gives `y k = -f' (x k)` and
`s k = -H k (f' (x k)) = H k (y k)`, so the denominator vanishes. -/
theorem sr1_ne_zero_of_inner_ne_zero {f' : E → E} {x : ℕ → E}
    (hx : ∀ k, x (k + 1) = x k - H k (f' (x k)))
    (hden : ∀ k, f' (x k) ≠ 0 → ⟪x (k + 1) - x k - H k (f' (x (k + 1)) - f' (x k)),
      f' (x (k + 1)) - f' (x k)⟫_ℝ ≠ 0) (h0 : f' (x 0) ≠ 0) (k : ℕ) : f' (x k) ≠ 0 := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro hk
    apply hden k ih
    rw [hk, zero_sub, map_neg, hx k]
    have e : x k - H k (f' (x k)) - x k - -H k (f' (x k)) = 0 := by abel
    rw [e, inner_zero_left]

/-- **NW's condition at the iterations performed forces a stationary start** (the hypothesis of
[NW, Theorem 6.1][NW] restricted to the `k` with `∇f (x k) ≠ 0`): for `f' z = A z - b` with
symmetric `A` on a space of dimension `n` and the SR1 method (6.25), (6.28) from a symmetric
`H 0`, if `⟪s k - H k (y k), y k⟫ ≠ 0` whenever `f' (x k) ≠ 0`, then `f' (x 0) = 0`. Only the
condition for the updates whose result is used, `f' (x (k + 1)) ≠ 0`, can hold along a run that
moves (`ConvexAnalysis.sr1_quadratic_termination_of_inner_ne_zero`). -/
theorem sr1_eq_zero_of_inner_ne_zero [FiniteDimensional ℝ E] (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    {b : E} {f' : E → E} (hf' : ∀ z, f' z = A z - b) {x : ℕ → E}
    (hx : ∀ k, x (k + 1) = x k - H k (f' (x k))) (hH0 : (H 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hH : ∀ k, H (k + 1) = sr1Update (H k) (f' (x (k + 1)) - f' (x k)) (x (k + 1) - x k))
    (hden : ∀ k, f' (x k) ≠ 0 → ⟪x (k + 1) - x k - H k (f' (x (k + 1)) - f' (x k)),
      f' (x (k + 1)) - f' (x k)⟫_ℝ ≠ 0) : f' (x 0) = 0 := by
  by_contra h0
  have hne := sr1_ne_zero_of_inner_ne_zero hx hden h0
  have hy : ∀ k, f' (x (k + 1)) - f' (x k) = A (x (k + 1) - x k) := fun k ↦ by
    simp only [hf', map_sub]
    abel
  exact sr1_not_forall_inner_ne_zero (s := fun k ↦ x (k + 1) - x k) hA hy hH0 hH
    fun k ↦ hden k (hne k)

/-- If `f' (x m) = 0` and `x (j + 1) = x j - H j (f' (x j))` for `m ≤ j < M`, then
`f' (x M) = 0`: the SR1 iteration stays at a stationary point. -/
theorem sr1_stay {f' : E → E} {x : ℕ → E} {m M : ℕ} (hmM : m ≤ M)
    (hx : ∀ j, m ≤ j → j < M → x (j + 1) = x j - H j (f' (x j))) (hm : f' (x m) = 0) :
    f' (x M) = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmM
  clear hmM
  induction i with
  | zero => exact hm
  | succ i ih =>
    have h := ih fun j h1 h2 ↦ hx j h1 (by omega)
    rw [← add_assoc, hx _ (by omega) (by omega), h, map_zero, sub_zero, h]

/-- **Termination of SR1 on quadratics after at most `n + 1` steps, with skipping** (corrected
form of [NW, Theorem 6.1][NW]): for `f' z = A z - b` with symmetric `A` (the gradient of a
quadratic) on a space of dimension `n`, the SR1 method with unit steps
`x (k + 1) = x k - H k (f' (x k))` ((6.28)) and the update (6.25), well defined in NW's sense
(see `ConvexAnalysis.sr1_hereditary`), for `k ≤ n` reaches `f' (x (n + 1)) = 0`, provided
`H 0, …, H n` are injective. NW claim `n` steps; in dimension `1` the method from `H 0 ≠ A⁻¹`
needs two (`ConvexAnalysis.sr1_iterate_one_eq_half_and_iterate_two_eq_zero`). NW's proof uses the
nonsingularity of `H k`, which the SR1 update need not preserve, even from a positive definite
`H 0` (`ConvexAnalysis.sr1_iterate_succ_eq_and_inner_eq`). `A` need not be positive definite. -/
theorem sr1_quadratic_termination [FiniteDimensional ℝ E] (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    {b : E} {f' : E → E} (hf' : ∀ z, f' z = A z - b) {x : ℕ → E}
    (hx : ∀ k ≤ Module.finrank ℝ E, x (k + 1) = x k - H k (f' (x k)))
    (hH0 : (H 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hH : ∀ k < Module.finrank ℝ E,
      H (k + 1) = sr1Update (H k) (f' (x (k + 1)) - f' (x k)) (x (k + 1) - x k))
    (hden : ∀ k < Module.finrank ℝ E, x (k + 1) - x k - H k (f' (x (k + 1)) - f' (x k)) ≠ 0 →
      ⟪x (k + 1) - x k - H k (f' (x (k + 1)) - f' (x k)), f' (x (k + 1)) - f' (x k)⟫_ℝ ≠ 0)
    (hinj : ∀ k ≤ Module.finrank ℝ E, Function.Injective (H k)) :
    f' (x (Module.finrank ℝ E + 1)) = 0 := by
  set s : ℕ → E := fun k ↦ x (k + 1) - x k
  have hy : ∀ k, f' (x (k + 1)) - f' (x k) = A (s k) := fun k ↦ by
    simp only [s, hf', map_sub]
    abel
  obtain ⟨k, hkn, hk⟩ := exists_le_finrank_mem_span_image_Iio s
  have hered := (sr1_hereditary hA hy hH0 k (fun j hj ↦ hH j (by omega))
    (fun j hj ↦ hden j (by omega))).2
  have h1 : H k (f' (x (k + 1)) - f' (x k)) = s k := by
    rw [hy k]
    exact apply_apply_eq_of_mem_span (fun j hj ↦ by rw [← hy j]; exact hered j hj) hk
  have h2 : H k (f' (x (k + 1))) = 0 := by
    have e : H k (f' (x k)) = x k - x (k + 1) := by rw [hx k hkn]; abel
    rw [map_sub, e] at h1
    have : H k (f' (x (k + 1))) = s k + (x k - x (k + 1)) := by rw [← h1]; abel
    rw [this]
    simp only [s]
    abel
  have hk1 : f' (x (k + 1)) = 0 := hinj k hkn (by rw [h2, map_zero])
  exact sr1_stay (by omega) (fun j _ hj ↦ hx j (by omega)) hk1

/-- **Termination of SR1 on quadratics after at most `n + 1` steps, under NW's condition for the
updates that are used** (corrected form of [NW, Theorem 6.1][NW]): for `f' z = A z - b` with
symmetric `A` on a space of dimension `n`, the SR1 method (6.25), (6.28) from a symmetric `H 0`
with `⟪s k - H k (y k), y k⟫ ≠ 0` whenever `f' (x (k + 1)) ≠ 0` (for `k ≤ n`) reaches
`f' (x (n + 1)) = 0`. No nonsingularity of `H k` is needed: at the first dependent step the
denominator vanishes, so the condition forces `f' (x (k + 1)) = 0`. The bound `n + 1` is sharp
(`ConvexAnalysis.sr1_iterate_one_eq_half_and_iterate_two_eq_zero`); NW's own proof ends with
"the next iterate `x_{n+1}` will be the solution". -/
theorem sr1_quadratic_termination_of_inner_ne_zero [FiniteDimensional ℝ E]
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {b : E} {f' : E → E} (hf' : ∀ z, f' z = A z - b)
    {x : ℕ → E} (hx : ∀ k ≤ Module.finrank ℝ E, x (k + 1) = x k - H k (f' (x k)))
    (hH0 : (H 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hH : ∀ k < Module.finrank ℝ E,
      H (k + 1) = sr1Update (H k) (f' (x (k + 1)) - f' (x k)) (x (k + 1) - x k))
    (hden : ∀ k ≤ Module.finrank ℝ E, f' (x (k + 1)) ≠ 0 →
      ⟪x (k + 1) - x k - H k (f' (x (k + 1)) - f' (x k)), f' (x (k + 1)) - f' (x k)⟫_ℝ ≠ 0) :
    f' (x (Module.finrank ℝ E + 1)) = 0 := by
  set n := Module.finrank ℝ E
  by_contra hn
  have hne : ∀ k ≤ n, f' (x (k + 1)) ≠ 0 := fun k hk h ↦
    hn (sr1_stay (by omega) (fun j _ hj ↦ hx j (by omega)) h)
  have hy : ∀ k, f' (x (k + 1)) - f' (x k) = A (x (k + 1) - x k) := fun k ↦ by
    simp only [hf', map_sub]
    abel
  obtain ⟨k, hkn, h⟩ := sr1_exists_apply_eq (s := fun k ↦ x (k + 1) - x k) hA hy hH0 hH
    fun j hj ↦ hden j hj.le (hne j hj.le)
  exact hden k hkn (hne k hkn) (by
    rw [show H k (f' (x (k + 1)) - f' (x k)) = x (k + 1) - x k from h, sub_self,
      inner_zero_left])

/-- **SR1 on a quadratic in dimension `1` needs two steps** (a counterexample to [NW, Theorem
6.1][NW], whose bound is `n`): for `f (x) = x² / 2` on `ℝ` (`A = 1`, `f' = id`) from `x 0 = 1` with
`H 0 = 1/2`, the SR1 method (6.25), (6.28) gives `x 1 = 1/2`, which is not the minimizer, with
the SR1 denominator `⟪s 0 - H 0 y 0, y 0⟫ = 1/8 ≠ 0` (so NW's condition holds for the update that
is used), and then `x 2 = 0`. -/
theorem sr1_iterate_one_eq_half_and_iterate_two_eq_zero {x : ℕ → ℝ} {H : ℕ → ℝ →L[ℝ] ℝ}
    (hx0 : x 0 = 1) (hH0 : H 0 = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (hx : ∀ k, x (k + 1) = x k - H k (x k))
    (hH : ∀ k, H (k + 1) = sr1Update (H k) (x (k + 1) - x k) (x (k + 1) - x k)) :
    x 1 = 1 / 2 ∧ ⟪x 1 - x 0 - H 0 (x 1 - x 0), x 1 - x 0⟫_ℝ = 1 / 8 ∧ x 2 = 0 := by
  have h1 : x 1 = 1 / 2 := by
    rw [hx 0, hH0, hx0]
    simp
    norm_num
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, hx0, hH0]
    simp
    norm_num
  · rw [hx 1, hH 0, sr1Update_apply, h1, hx0, hH0]
    simp
    norm_num

/-- **SR1 from a positive definite `H 0` can stall away from the solution**, against "any
symmetric starting matrix" in [NW, Theorem 6.1][NW] under NW's convention that the update is
skipped when `s k = H k y k`: for `f (x) = ‖x‖² / 2` on `ℝ²` (`f' = id`) from `x 0 = (1, 1)` with
`H 0 = diag (3/5, 6/5)`, the first update is well defined (denominator `-18/125`), but
`H 1 = [[1/5, 2/5], [2/5, 4/5]]` is singular with `H 1 (x 1) = 0`, so the iterates stay at
`x 1 = (2/5, -1/5) ≠ 0` forever (every later update is skipped since `s k = y k = 0`). So the
injectivity hypothesis of `ConvexAnalysis.sr1_quadratic_termination` cannot be dropped. -/
theorem sr1_iterate_succ_eq_and_inner_eq {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    {H : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 = !₂[1, 1])
    (hH0 : ∀ z, H 0 z = !₂[3 / 5 * z 0, 6 / 5 * z 1]) (hx : ∀ k, x (k + 1) = x k - H k (x k))
    (hH : ∀ k, H (k + 1) = sr1Update (H k) (x (k + 1) - x k) (x (k + 1) - x k)) :
    (∀ k, x (k + 1) = !₂[2 / 5, -1 / 5]) ∧
      ⟪x 1 - x 0 - H 0 (x 1 - x 0), x 1 - x 0⟫_ℝ = -18 / 125 := by
  have hin : ∀ a b : EuclideanSpace ℝ (Fin 2), ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h1 : x 1 = !₂[2 / 5, -1 / 5] := by
    rw [hx 0, hx0, hH0]
    ext i; fin_cases i <;> simp <;> norm_num
  have hs : x 1 - x 0 = !₂[-3 / 5, -6 / 5] := by
    rw [h1, hx0]
    ext i; fin_cases i <;> simp <;> norm_num
  have hu : x 1 - x 0 - H 0 (x 1 - x 0) = !₂[-6 / 25, 6 / 25] := by
    rw [hs, hH0]
    ext i; fin_cases i <;> simp <;> norm_num
  have hden : ⟪x 1 - x 0 - H 0 (x 1 - x 0), x 1 - x 0⟫_ℝ = -18 / 125 := by
    rw [hu, hs, hin]
    simp
    norm_num
  have hH1 : H 1 (x 1) = 0 := by
    rw [hH 0, sr1Update_apply, hden, hu, h1, hH0, hin]
    ext i; fin_cases i <;> simp <;> norm_num
  refine ⟨fun k ↦ ?_, hden⟩
  have key : ∀ k, x (k + 1) = x 1 ∧ H (k + 1) = H 1 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hxk : x (k + 2) = x 1 := by rw [hx (k + 1), ih.1, ih.2, hH1, sub_zero]
      refine ⟨hxk, ?_⟩
      rw [hH (k + 1), hxk, ih.1, sub_self]
      exact (sr1Update_of_apply_eq (map_zero _)).trans ih.2
  rw [(key k).1, h1]

end SR1

section Broyden

variable {b : E} {f' : E → E} {x p : ℕ → E} {α : ℕ → ℝ} {B : ℕ → E →L[ℝ] E} {φ : ℕ → ℝ}

/-- **The Broyden class with exact line searches on a quadratic** ([NW, Theorem 6.4][NW],
(ii) and (iii)): for `f' z = A z - b` with symmetric positive definite `A`, a symmetric `B 0`, and
for `j < k` the iteration `x (j + 1) = x j + α j p j`, `B j (p j) = -f' (x j)`, exact line searches
`⟪f' (x (j + 1)), p j⟫ = 0` and Broyden updates `B (j + 1)` with any parameters `φ j`, the steps
`s j = x (j + 1) - x j` satisfy: `B k` is symmetric, the **secant equations hold for all previous
steps** `B k (s j) = y j` (`j < k`, including `j = 0`; NW list `j = k - 1, …, 1`), the steps are
**conjugate**, `⟪A (s i), s j⟫ = 0` for `i ≠ j < k` (NW state this for `B 0 = I`), and the gradient
is orthogonal to them, `⟪f' (x k), s j⟫ = 0`. The hypotheses concern only the first `k` steps, so
the statement applies to a run that breaks down later (at the degenerate value `φᶜ`, where the
next direction need not exist). No positive definiteness of `B j` and no condition on `φ j` is
needed, as long as the directions `p j` exist. -/
theorem broyden_quadratic_hereditary (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hApd : ∀ z, z ≠ 0 → 0 < ⟪A z, z⟫_ℝ) (hf' : ∀ z, f' z = A z - b) (k : ℕ)
    (hx : ∀ j < k, x (j + 1) = x j + α j • p j) (hp : ∀ j < k, B j (p j) = -f' (x j))
    (hexact : ∀ j < k, ⟪f' (x (j + 1)), p j⟫_ℝ = 0) (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hB : ∀ j < k, B (j + 1) =
      broydenUpdate (B j) (x (j + 1) - x j) (f' (x (j + 1)) - f' (x j)) (φ j)) :
    (B k : E →ₗ[ℝ] E).IsSymmetric ∧
      (∀ j < k, B k (x (j + 1) - x j) = f' (x (j + 1)) - f' (x j)) ∧
      (∀ i < k, ∀ j < k, i ≠ j → ⟪A (x (i + 1) - x i), x (j + 1) - x j⟫_ℝ = 0) ∧
      ∀ j < k, ⟪f' (x k), x (j + 1) - x j⟫_ℝ = 0 := by
  set s : ℕ → E := fun j ↦ x (j + 1) - x j with hs_def
  have hsA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := fun u v ↦ hA u v
  have hy : ∀ j, f' (x (j + 1)) - f' (x j) = A (s j) := fun j ↦ by
    simp only [s, hf', map_sub]
    abel
  have hs : ∀ j < k, s j = α j • p j := fun j hj ↦ by
    simp only [s, hx j hj, add_sub_cancel_left]
  have hg : ∀ j, f' (x (j + 1)) = f' (x j) + A (s j) := fun j ↦ by rw [← hy j]; abel
  suffices H : ∀ m ≤ k, (B m : E →ₗ[ℝ] E).IsSymmetric ∧ (∀ j < m, B m (s j) = A (s j)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → ⟪A (s i), s j⟫_ℝ = 0) ∧ ∀ j < m, ⟪f' (x m), s j⟫_ℝ = 0 by
    obtain ⟨h1, h2, h3, h4⟩ := H k le_rfl
    exact ⟨h1, fun j hj ↦ by rw [hy j]; exact h2 j hj, h3, h4⟩
  intro m hm
  induction m with
  | zero => exact ⟨hB0, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨hsym, hsec, hconj, horth⟩ := ih (by omega)
    have hmk : m < k := by omega
    have hBs : ∀ u v, ⟪B m u, v⟫_ℝ = ⟪u, B m v⟫_ℝ := fun u v ↦ hsym u v
    -- `⟪B m (s m), s j⟫ = 0` and the new conjugacy relations
    have hBsk : ∀ j < m, ⟪B m (s m), s j⟫_ℝ = 0 := fun j hj ↦ by
      rw [hs m hmk, map_smul, hp m hmk, real_inner_smul_left, inner_neg_left, horth j hj,
        neg_zero, mul_zero]
    have hnew : ∀ j < m, ⟪A (s m), s j⟫_ℝ = 0 := fun j hj ↦ by
      rw [hsA, ← hsec j hj, ← hBs, hBsk j hj]
    have hBm : B (m + 1) = broydenUpdate (B m) (s m) (A (s m)) (φ m) := by
      rw [hB m hmk, hy m]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hBm]
      exact isSymmetric_broydenUpdate hsym _ _ _
    · intro j hj
      rw [hBm]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjm | rfl
      · have hv : ⟪broydenVec (B m) (s m) (A (s m)), s j⟫_ℝ = 0 := by
          rw [broydenVec, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hBsk j hjm,
            hnew j hjm, mul_zero, mul_zero, sub_zero]
        rw [broydenUpdate_apply, bfgsUpdate_apply, hv, hBsk j hjm, hnew j hjm, hsec j hjm]
        simp
      · by_cases hs0 : s j = 0
        · rw [hs0, map_zero, map_zero]
        · have hα : α j ≠ 0 := fun h ↦ hs0 (by rw [hs j hmk, h, zero_smul])
          have hpj : p j ≠ 0 := fun h ↦ hs0 (by rw [hs j hmk, h, smul_zero])
          have hτ : 0 < ⟪A (s j), s j⟫_ℝ := hApd _ hs0
          have hex : ⟪f' (x j), p j⟫_ℝ = -(α j * ⟪A (p j), p j⟫_ℝ) := by
            have := hexact j hmk
            rw [hg j, hs j hmk, inner_add_left, map_smul, real_inner_smul_left] at this
            linarith
          have hσ : ⟪s j, B j (s j)⟫_ℝ ≠ 0 := by
            rw [hs j hmk, map_smul, hp j hmk, real_inner_smul_left, real_inner_smul_right,
              inner_neg_right, real_inner_comm, hex]
            have := hApd _ hpj
            have : α j ^ 3 * ⟪A (p j), p j⟫_ℝ ≠ 0 := by positivity
            intro h
            apply this
            linear_combination h
          exact broydenUpdate_apply_self hσ hτ.ne' (φ j)
    · intro i hi j hj hij
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with him | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjm | rfl
        · exact hconj i him j hjm hij
        · rw [hsA, real_inner_comm]
          exact hnew i him
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjm | rfl
        · exact hnew j hjm
        · exact absurd rfl hij
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjm | rfl
      · rw [hg m, inner_add_left, horth j hjm, hnew j hjm, add_zero]
      · rw [hs j hmk, real_inner_smul_right, hexact j hmk, mul_zero]

/-- **The restricted Broyden class stays positive definite on quadratics** (NW state this for
`φ ≥ 0` in Section 6.3): for `f' z = A z - b` with positive definite `A`, a symmetric positive
definite `B 0` and Broyden updates with `φ j ≥ 0` for `j < k` (in particular `φ j ∈ [0, 1]`),
`B k` is symmetric positive definite; no line search is needed. -/
theorem broyden_quadratic_pos (hApd : ∀ z, z ≠ 0 → 0 < ⟪A z, z⟫_ℝ) (hf' : ∀ z, f' z = A z - b)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ) (k : ℕ)
    (hB : ∀ j < k, B (j + 1) =
      broydenUpdate (B j) (x (j + 1) - x j) (f' (x (j + 1)) - f' (x j)) (φ j))
    (hφ : ∀ j < k, 0 ≤ φ j) :
    (B k : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ z, z ≠ 0 → 0 < ⟪B k z, z⟫_ℝ := by
  suffices H : ∀ m ≤ k, (B m : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ z, z ≠ 0 → 0 < ⟪B m z, z⟫_ℝ from
    H k le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨hB0, hB0pd⟩
  | succ m ih =>
    obtain ⟨hsym, hpd⟩ := ih (by omega)
    have hy : f' (x (m + 1)) - f' (x m) = A (x (m + 1) - x m) := by
      simp only [hf', map_sub]
      abel
    rw [hB m (by omega), hy]
    refine ⟨isSymmetric_broydenUpdate hsym _ _ _, fun z hz ↦ ?_⟩
    by_cases hs0 : x (m + 1) - x m = 0
    · rw [hs0, map_zero, broydenUpdate_zero_zero]
      exact hpd z hz
    · exact inner_broydenUpdate_apply_self_pos hsym hpd (hApd _ hs0) (hφ m (by omega)) hz

/-- **The Broyden class stays positive definite on quadratics above the degenerate value**
([NW, Section 6.3][NW], (6.37)): for `f' z = A z - b` with positive definite `A` on a
finite-dimensional space, a symmetric positive definite `B 0` and Broyden updates with
`1 + φ j (μ j - 1) > 0` for the nonzero steps `j < k`, where `μ j` is (6.38) with `B j⁻¹`, `B k`
is symmetric positive definite. This is NW's range `φ j > φᶜ` (when `μ j > 1`); it includes
negative `φ j`. -/
theorem broyden_quadratic_pos_of_one_add_mul_pos [FiniteDimensional ℝ E]
    (hApd : ∀ z, z ≠ 0 → 0 < ⟪A z, z⟫_ℝ) (hf' : ∀ z, f' z = A z - b)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric) (hB0pd : ∀ z, z ≠ 0 → 0 < ⟪B 0 z, z⟫_ℝ) (k : ℕ)
    (hB : ∀ j < k, B (j + 1) =
      broydenUpdate (B j) (x (j + 1) - x j) (f' (x (j + 1)) - f' (x j)) (φ j))
    (hφ : ∀ j < k, x (j + 1) - x j ≠ 0 → 0 < 1 + φ j * (broydenMu (B j) (B j).inverse
      (x (j + 1) - x j) (f' (x (j + 1)) - f' (x j)) - 1)) :
    (B k : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ z, z ≠ 0 → 0 < ⟪B k z, z⟫_ℝ := by
  suffices H : ∀ m ≤ k, (B m : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ z, z ≠ 0 → 0 < ⟪B m z, z⟫_ℝ from
    H k le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨hB0, hB0pd⟩
  | succ m ih =>
    obtain ⟨hsym, hpd⟩ := ih (by omega)
    have hy : f' (x (m + 1)) - f' (x m) = A (x (m + 1) - x m) := by
      simp only [hf', map_sub]
      abel
    have hφm := hφ m (by omega)
    rw [hy] at hφm
    rw [hB m (by omega), hy]
    refine ⟨isSymmetric_broydenUpdate hsym _ _ _, fun z hz ↦ ?_⟩
    by_cases hs0 : x (m + 1) - x m = 0
    · rw [hs0, map_zero, broydenUpdate_zero_zero]
      exact hpd z hz
    · have hinv := isInvertible_of_inner_pos hpd
      exact inner_broydenUpdate_apply_self_pos_of_one_add_mul_pos hsym hpd
        (isSymmetric_inverse hsym hinv) hinv.self_apply_inverse (hApd _ hs0) (hφm hs0) hz

/-- **Finite termination of the Broyden class with exact line searches on a quadratic**
([NW, Theorem 6.4 (i)][NW]): under the hypotheses of
`ConvexAnalysis.broyden_quadratic_hereditary` for `k = n = dim E`, with positive definite `B j`
for `j < n` (for `φ j ≥ 0` by `ConvexAnalysis.broyden_quadratic_pos`), `f' (x n) = 0`: the method
reaches the minimizer in at most `n` iterations (and stays there, since `p j = 0` at a zero
gradient). -/
theorem broyden_quadratic_eq_zero [FiniteDimensional ℝ E] (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hApd : ∀ z, z ≠ 0 → 0 < ⟪A z, z⟫_ℝ) (hf' : ∀ z, f' z = A z - b)
    (hx : ∀ j < Module.finrank ℝ E, x (j + 1) = x j + α j • p j)
    (hp : ∀ j < Module.finrank ℝ E, B j (p j) = -f' (x j))
    (hexact : ∀ j < Module.finrank ℝ E, ⟪f' (x (j + 1)), p j⟫_ℝ = 0)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hB : ∀ j < Module.finrank ℝ E, B (j + 1) =
      broydenUpdate (B j) (x (j + 1) - x j) (f' (x (j + 1)) - f' (x j)) (φ j))
    (hpd : ∀ j < Module.finrank ℝ E, ∀ z, z ≠ 0 → 0 < ⟪B j z, z⟫_ℝ) :
    f' (x (Module.finrank ℝ E)) = 0 := by
  set n := Module.finrank ℝ E
  have hp0 : ∀ j < n, f' (x j) = 0 → p j = 0 := fun j hj hk ↦ by
    by_contra hne
    have := hpd j hj _ hne
    rw [hp j hj, hk, neg_zero, inner_zero_left] at this
    exact lt_irrefl _ this
  have hstay : ∀ j, f' (x j) = 0 → ∀ i, j + i ≤ n → f' (x (j + i)) = 0 := fun j hj i ↦ by
    induction i with
    | zero => exact fun _ ↦ hj
    | succ i ih =>
      intro hi
      have hlt : j + i < n := by omega
      rw [← add_assoc, hx _ hlt, hp0 _ hlt (ih (by omega)), smul_zero, add_zero]
      exact ih (by omega)
  have hzero : ∀ j < n, x (j + 1) - x j = 0 → f' (x j) = 0 := fun j hjn hj ↦ by
    have hpj : p j = 0 := by
      by_contra hne
      rw [hx j hjn, add_sub_cancel_left, smul_eq_zero] at hj
      have hα := hj.resolve_right hne
      have h1 := hexact j hjn
      rw [hx j hjn, hα, zero_smul, add_zero] at h1
      have := hpd j hjn _ hne
      rw [hp j hjn, inner_neg_left, h1, neg_zero] at this
      exact lt_irrefl _ this
    rw [← neg_eq_zero, ← hp j hjn, hpj, map_zero]
  by_cases hs : ∀ j < n, x (j + 1) - x j ≠ 0
  · obtain ⟨-, -, hconj, horth⟩ := broyden_quadratic_hereditary hA hApd hf' n hx hp hexact hB0 hB
    have hli : LinearIndependent ℝ fun j : Fin n ↦ x (j + 1) - x j :=
      linearIndependent_of_inner_map_eq_zero hApd (fun j ↦ hs j j.2)
        fun i j hij ↦ hconj i i.2 j j.2 (Fin.val_injective.ne hij)
    have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [n])
    have hrange : Set.range (fun j : Fin n ↦ x (j + 1) - x j) =
        (fun j ↦ x (j + 1) - x j) '' Iio n := by
      ext w
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [hrange] at hspan
    have h := inner_eq_zero_of_mem_span_image horth (hspan ▸ Submodule.mem_top (x := f' (x n)))
    rwa [inner_self_eq_zero] at h
  · push Not at hs
    obtain ⟨j, hj, hs0⟩ := hs
    have := hstay j (hzero j hj hs0) (n - j) (by omega)
    rwa [Nat.add_sub_cancel' hj.le] at this

/-- **The Broyden class recovers the Hessian of a quadratic** ([NW, Theorem 6.4 (iv)][NW]): under
the hypotheses of `ConvexAnalysis.broyden_quadratic_hereditary` for `k = n = dim E`, if the first
`n` steps `x (j + 1) - x j` are nonzero (`n` iterations are performed), then `B n = A`. No positive
definiteness of `B j` is needed. The steps are then a basis of conjugate directions to which
`f' (x n)` is orthogonal, so also `f' (x n) = 0` (`ConvexAnalysis.broyden_quadratic_eq_zero`). -/
theorem broyden_quadratic_eq [FiniteDimensional ℝ E] (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hApd : ∀ z, z ≠ 0 → 0 < ⟪A z, z⟫_ℝ) (hf' : ∀ z, f' z = A z - b)
    (hx : ∀ j < Module.finrank ℝ E, x (j + 1) = x j + α j • p j)
    (hp : ∀ j < Module.finrank ℝ E, B j (p j) = -f' (x j))
    (hexact : ∀ j < Module.finrank ℝ E, ⟪f' (x (j + 1)), p j⟫_ℝ = 0)
    (hB0 : (B 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hB : ∀ j < Module.finrank ℝ E, B (j + 1) =
      broydenUpdate (B j) (x (j + 1) - x j) (f' (x (j + 1)) - f' (x j)) (φ j))
    (hs : ∀ j < Module.finrank ℝ E, x (j + 1) - x j ≠ 0) : B (Module.finrank ℝ E) = A := by
  obtain ⟨-, hsec, hconj, -⟩ :=
    broyden_quadratic_hereditary hA hApd hf' (Module.finrank ℝ E) hx hp hexact hB0 hB
  have hli : LinearIndependent ℝ fun j : Fin (Module.finrank ℝ E) ↦ x (j + 1) - x j :=
    linearIndependent_of_inner_map_eq_zero hApd (fun j ↦ hs j j.2)
      fun i j hij ↦ hconj i i.2 j j.2 (Fin.val_injective.ne hij)
  refine eq_of_linearIndependent_of_apply_eq (s := fun j ↦ x (j + 1) - x j) hli fun j hj ↦ ?_
  rw [hsec j hj, hf', hf', map_sub]
  abel

end Broyden

end Quadratic

end ConvexAnalysis
