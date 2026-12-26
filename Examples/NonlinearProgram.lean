/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# A smooth nonlinear program

We minimize `x₀² + x₁²` subject to `x₀ x₁ ≥ 1`: which points of the region bounded by the hyperbola
are closest to the origin? The feasible set has two separate parts and is not convex. By symmetry
`(1, 1)` and `(-1, -1)` are both solutions, so the right notion at `(1, 1)` is a local one.

We check the KKT conditions with the multiplier `2`, a constraint qualification and the second-order
sufficient condition. They show that `(1, 1)` is a strict local solution and that the SQP method
converges to it quadratically.

Conventions of the library: constraints are `c i x ≥ 0` (or `c i x = 0` for the indices `i` in a set
`E`), and the Lagrangian is `f - ∑ i, λ i * c i`.
-/

open Set Filter Topology ConvexAnalysis
open scoped InnerProductSpace

namespace Examples.NonlinearProgram

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### 1. The problem and its derivatives

The theorems take gradients as functions with values in the space, and Hessians as linear maps. -/

/-- The objective. -/
def f (x : Plane) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The only constraint, `c 0 x ≥ 0`. -/
def c (_ : Fin 1) (x : Plane) : ℝ := x 0 * x 1 - 1

/-- The gradient of `f`. -/
def f' (x : Plane) : Plane := (2 : ℝ) • x

/-- The Hessian of `f`. -/
noncomputable def Hf : Plane →L[ℝ] Plane := (2 : ℝ) • ContinuousLinearMap.id ℝ Plane

/-- The Hessian of the constraint, the matrix `[0 1; 1 0]`. -/
noncomputable def Hc : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin !![0, 1; 1, 0])

/-- The gradient of the constraint, `(x₁, x₀)`. -/
def c' (_ : Fin 1) (x : Plane) : Plane := !₂[x 1, x 0]

/-- The coordinate `x ↦ x i` has the derivative `v ↦ v i`. -/
theorem hasFDerivAt_coord (i : Fin 2) (x : Plane) :
    HasFDerivAt (fun x : Plane ↦ x i) (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt

/-- `f'` is the gradient of `f`. Mathlib's rules give the derivative in coordinates, and
`hasGradientAt_of_hasFDerivAt` turns it into a gradient. -/
theorem hasGradientAt_f (x : Plane) : HasGradientAt f (f' x) x := by
  refine hasGradientAt_of_hasFDerivAt
    (((hasFDerivAt_coord 0 x).pow 2).add ((hasFDerivAt_coord 1 x).pow 2)) fun v ↦ ?_
  simp [f', PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `c'` is the gradient of the constraint. -/
theorem hasGradientAt_c (i : Fin 1) (x : Plane) : HasGradientAt (c i) (c' i x) x := by
  refine hasGradientAt_of_hasFDerivAt
    (((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x)).sub_const 1) fun v ↦ ?_
  simp [c', PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `Hf` is the derivative of `f'`. -/
theorem hasFDerivAt_f' (x : Plane) : HasFDerivAt f' Hf x := Hf.hasFDerivAt

/-- `Hc` swaps the coordinates. -/
theorem Hc_apply (v : Plane) : Hc v = !₂[v 1, v 0] := by
  ext j
  fin_cases j <;> simp [Hc, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]

/-- `Hc` is the derivative of `c'`, since `c'` is this linear map. -/
theorem hasFDerivAt_c' (i : Fin 1) (x : Plane) : HasFDerivAt (c' i) Hc x := by
  rw [show c' i = Hc from funext fun v ↦ (Hc_apply v).symm]
  exact Hc.hasFDerivAt

/-! ### 2. The KKT point -/

/-- The candidate. -/
def xs : Plane := !₂[1, 1]

/-- Its multiplier. -/
def lam : Fin 1 → ℝ := fun _ ↦ 2

/-- **`(1, 1)` is a KKT point** with the multiplier `2`: `∇f = (2, 2) = 2 • (1, 1) = 2 • ∇c`. The
set `E` of equality constraints is empty. -/
theorem isKKTPoint : IsKKTPoint ∅ f c xs lam where
  mem_feasibleSet := ⟨by simp, by simp [c, xs]⟩
  gradient_eq := by
    simp only [(hasGradientAt_f _).gradient, (hasGradientAt_c _ _).gradient, Fin.sum_univ_one]
    ext j
    fin_cases j <;> simp [f', c', xs, lam]
  nonneg := by simp [lam]
  complementary := by simp [c, xs]

/-- **LICQ**: the gradients of the active constraints are linearly independent. There is only one,
and it is not zero. -/
theorem licqAt : LICQAt ∅ c xs := by
  have h : ∀ i, gradient (c i) xs ≠ 0 := fun i h ↦ by
    rw [(hasGradientAt_c i xs).gradient] at h
    simpa [c', xs] using congrArg (fun v : Plane ↦ v 0) h
  exact LinearIndependent.of_subsingleton (⟨0, Or.inr (by simp [c, xs])⟩ : activeSet ∅ c xs) (h 0)

/-- With LICQ the multiplier is unique. -/
example (l : Fin 1 → ℝ) (hl : IsKKTPoint ∅ f c xs l) : l = lam :=
  licqAt.eq_of_isKKTPoint hl isKKTPoint

/-! ### 3. The second-order condition -/

/-- The Hessian of the Lagrangian is `[2 -2; -2 2]`. It is singular: it vanishes on `(1, 1)`. But
the critical cone contains only directions with `w₀ + w₁ = 0`, along the hyperbola, and there it is
positive. -/
theorem hessian_pos (w : Plane) (hw : w ∈ criticalCone ∅ c xs lam) (hw0 : w ≠ 0) :
    0 < ⟪(Hf - ∑ i, lam i • Hc) w, w⟫_ℝ := by
  have h : w 0 + w 1 = 0 := by
    -- the constraint is active and its multiplier is positive, so `⟪∇c, w⟫ = 0`
    have := hw.2 0 (by simp) (by simp [c, xs]) (by simp [lam])
    rw [(hasGradientAt_c 0 xs).gradient] at this
    simpa [c', xs, PiLp.inner_apply, Fin.sum_univ_two] using this
  have h1 : w 1 = -w 0 := by linarith
  have h0 : w 0 ≠ 0 := fun h0 ↦ hw0 (by ext j; fin_cases j <;> simp [h0, h1])
  have hq : ⟪(Hf - ∑ i, lam i • Hc) w, w⟫_ℝ = 8 * w 0 ^ 2 := by
    simp [Hf, Hc_apply, lam, PiLp.inner_apply, Fin.sum_univ_two, h1]
    ring
  rw [hq]
  positivity

/-- **`(1, 1)` is a strict local solution**: every other feasible point near it has a larger
objective value. The filter `𝓝[S] x` means "near `x`, within `S`". -/
theorem strict_local_solution : ∀ᶠ y in 𝓝[feasibleSet ∅ c \ {xs}] xs, f xs < f y :=
  isKKTPoint.eventually_lt_of_hasGradientAt (.of_forall hasGradientAt_f) (hasFDerivAt_f' xs)
    (fun i ↦ .of_forall (hasGradientAt_c i)) (fun i ↦ hasFDerivAt_c' i xs) hessian_pos

/-! ### 4. A method started near the solution

The SQP method solves in each step a quadratic program with the current Hessian of the Lagrangian
and the linearized constraints. `IsSQPStep` states the KKT conditions of this quadratic program for
the step `x (k + 1) - x k` and the new multipliers `l (k + 1)`. -/

/-- **SQP converges quadratically** if it starts close to `(1, 1)` and `2` and takes short
steps. The hypotheses are the ones proved above, and strict complementarity (`2 > 0`). The theorem
of the library also says that such a sequence exists for every start in the ball. -/
theorem sqp_converges : ∃ ρ > 0, ∃ δ > 0, ∃ C, ∀ (x : ℕ → Plane) (l : ℕ → Fin 1 → ℝ),
    (x 0, l 0) ∈ Metric.closedBall (xs, lam) ρ →
    (∀ k, ‖x (k + 1) - x k‖ ≤ δ ∧ IsSQPStep ∅ (f' (x k)) (Hf - ∑ i, l k i • Hc)
      (fun i ↦ c i (x k)) (fun i ↦ c' i (x k)) (x (k + 1) - x k) (l (k + 1))) →
    Tendsto (fun k ↦ (x k, l k)) atTop (𝓝 (xs, lam)) ∧
      ∀ k, ‖(x (k + 1), l (k + 1)) - (xs, lam)‖ ≤ C * ‖(x k, l k) - (xs, lam)‖ ^ 2 := by
  have hsosc (w : Plane) (hw : w ∈ criticalCone ∅ c xs lam) (hw0 : w ≠ 0) :
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) xs w w := by
    rw [fderiv_fderiv_nlpLagrangian_apply_eq (Hf := fun _ ↦ Hf) (Hc := fun _ _ ↦ Hc)
      (.of_forall hasGradientAt_f) (fun i ↦ .of_forall (hasGradientAt_c i)) (hasFDerivAt_f' xs)
      (fun i ↦ hasFDerivAt_c' i xs)]
    exact hessian_pos w hw hw0
  obtain ⟨ρ, hρ, δ, hδ, C, -, h⟩ := isKKTPoint.sqp_quadratic_of_strictComplementarity licqAt
    (by simp [lam]) hsosc (Hf := fun _ ↦ Hf) (Hc := fun _ _ ↦ Hc)
    (.of_forall hasGradientAt_f) (.of_forall hasFDerivAt_f') (by simp [Asymptotics.isBigO_zero])
    (fun i ↦ .of_forall (hasGradientAt_c i)) (fun i ↦ .of_forall (hasFDerivAt_c' i))
    (fun _ ↦ by simp [Asymptotics.isBigO_zero])
  exact ⟨ρ, hρ, δ, hδ, C, fun x l h0 hstep ↦
    ⟨(h x l h0 hstep).1, fun k ↦ ((h x l h0 hstep).2 k).1⟩⟩

end Examples.NonlinearProgram
