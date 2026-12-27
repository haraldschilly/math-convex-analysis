/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# A linear program and its certificate

A workshop builds small shelves (`x₀`) and large shelves (`x₁`).

| | small | large | available |
|---|---|---|---|
| sawing (hours) | 2 | 3 | 36 |
| painting (hours) | 1 | 3 | 24 |
| glass doors | 0 | 1 | 8 |
| profit | 30 | 60 | |

So we maximize `30 x₀ + 60 x₁` subject to `A x ≤ b` and `x ≥ 0`. A solver returns the plan
`x = (12, 4)` and the dual prices `y = (10, 10, 0)`. Lean does not have to trust the solver: the
prices are a certificate that no plan is better.

Linear programs of the library use matrices and plain functions `Fin n → ℝ`, with Mathlib's
`A *ᵥ x` (matrix times vector), `y ᵥ* A` (row vector times matrix) and `c ⬝ᵥ x` (dot product).
-/

open Set Matrix ConvexAnalysis

namespace Examples.LinearProgram

/-! ### 1. The data -/

/-- Hours and doors needed for each kind of shelf. -/
def A : Matrix (Fin 3) (Fin 2) ℝ := !![2, 3; 1, 3; 0, 1]

/-- What is available. -/
def b : Fin 3 → ℝ := ![36, 24, 8]

/-- The profit for each kind of shelf. -/
def c : Fin 2 → ℝ := ![30, 60]

/-- The production plan. -/
def x : Fin 2 → ℝ := ![12, 4]

/-- The dual solution: a price for each resource. -/
def y : Fin 3 → ℝ := ![10, 10, 0]

/-! ### 2. Checking the certificate

Each check is an inequality between vectors. `Fin.forall_fin_succ` splits it into its components and
`norm_num` computes them. -/

/-- The plan is feasible. -/
theorem x_feasible : 0 ≤ x ∧ A *ᵥ x ≤ b := by
  constructor <;> simp only [Pi.le_def, Fin.forall_fin_succ] <;>
    norm_num [A, b, x, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The prices are feasible for the dual program: they are nonnegative, and the resources in each
shelf cost at least the profit of the shelf. -/
theorem y_feasible : 0 ≤ y ∧ c ≤ y ᵥ* A := by
  constructor <;> simp only [Pi.le_def, Fin.forall_fin_succ] <;>
    norm_num [A, c, y, vecMul, dotProduct, Fin.sum_univ_succ]

/-- Both have the value `600`. -/
theorem values : c ⬝ᵥ x = 600 ∧ b ⬝ᵥ y = 600 := by
  constructor <;> norm_num [b, c, x, y, dotProduct, Fin.sum_univ_succ]

/-! ### 3. Optimality -/

/-- **The plan is optimal**, and so are the prices. `lp_le_isMaxOn_and_isMinOn_of_eq` asks for two
feasible points with equal values. `IsMaxOn f S x` says that no point of `S` has a larger value than
`x`; that `x` is in `S` is a separate fact, here `x_feasible`. -/
theorem optimal :
    IsMaxOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x ≤ b} x ∧
      IsMinOn (fun y ↦ b ⬝ᵥ y) {y | 0 ≤ y ∧ c ≤ y ᵥ* A} y :=
  lp_le_isMaxOn_and_isMinOn_of_eq A b c x_feasible.1 x_feasible.2 y_feasible.1 y_feasible.2
    (values.1.trans values.2.symm)

/-- **The optimal value is `600`**: it is the greatest value of a feasible plan. So `sSup` of these
values is `600` as well (`optimal_value.csSup_eq`). -/
theorem optimal_value : IsGreatest ((fun x ↦ c ⬝ᵥ x) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) 600 :=
  ⟨⟨x, x_feasible, values.1⟩, forall_mem_image.2 fun _ hz ↦ (optimal.1 hz).trans_eq values.1⟩

/-- **What is one more hour worth?** The dual program does not change when `b` changes, so `y` stays
feasible. Weak duality then bounds the profit for every other supply `b'`. With `s` more hours of
sawing the profit is at most `600 + 10 s`. -/
example (s : ℝ) (x' : Fin 2 → ℝ) (hx' : 0 ≤ x') (h : A *ᵥ x' ≤ ![36 + s, 24, 8]) :
    c ⬝ᵥ x' ≤ 600 + 10 * s := by
  refine (lp_le_weak_duality A _ c hx' h y_feasible.1 y_feasible.2).trans_eq ?_
  simp [y, dotProduct, Fin.sum_univ_succ]
  ring

/-! ### 4. Standard form

Most theorems on linear programs, including those on the simplex and interior point methods, are
stated for the standard form `min c ⬝ᵥ x` subject to `A x = b`, `x ≥ 0`. A slack variable for each
row brings the program into this form; a maximum becomes the minimum of the negative objective. -/

/-- The matrix `[A I]`. -/
def Aₛ : Matrix (Fin 3) (Fin 5) ℝ := !![2, 3, 1, 0, 0; 1, 3, 0, 1, 0; 0, 1, 0, 0, 1]

/-- The negative profit; the slack variables cost nothing. -/
def cₛ : Fin 5 → ℝ := ![-30, -60, 0, 0, 0]

/-- The plan with its slacks: only glass doors are left over. -/
def xₛ : Fin 5 → ℝ := ![12, 4, 0, 0, 4]

/-- `xₛ` is feasible. -/
theorem xₛ_feasible : 0 ≤ xₛ ∧ Aₛ *ᵥ xₛ = b := by
  constructor
  · simp only [Pi.le_def, Fin.forall_fin_succ]
    norm_num [xₛ]
  · simp only [funext_iff, Fin.forall_fin_succ]
    norm_num [Aₛ, b, xₛ, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The negative prices are feasible for the dual program. -/
theorem neg_y_feasible : (-y) ᵥ* Aₛ ≤ cₛ := by
  simp only [Pi.le_def, Fin.forall_fin_succ]
  norm_num [Aₛ, cₛ, y, vecMul, dotProduct, Fin.sum_univ_succ]

/-- **Optimality by complementary slackness.** For feasible `xₛ` and `-y`,
`lp_complementary_slackness` says that the values agree if and only if every product
`(cₛ j - ((-y)ᵀ Aₛ) j) * xₛ j` is zero. -/
example : IsMinOn (fun x ↦ cₛ ⬝ᵥ x) {x | 0 ≤ x ∧ Aₛ *ᵥ x = b} xₛ := by
  have hslack : ∀ j, (cₛ j - ((-y) ᵥ* Aₛ) j) * xₛ j = 0 := by
    simp only [Fin.forall_fin_succ]
    norm_num [Aₛ, cₛ, xₛ, y, vecMul, dotProduct, Fin.sum_univ_succ]
  exact (lp_isMinOn_and_isMaxOn_of_eq Aₛ b cₛ xₛ_feasible.1 xₛ_feasible.2 neg_y_feasible
    ((lp_complementary_slackness Aₛ b cₛ xₛ_feasible.1 xₛ_feasible.2 neg_y_feasible).2 hslack)).1

/-! ### 5. The optimal value as a function of the supplies

`lpValue Aₛ cₛ b'` is the optimal value for the supplies `b'`, an extended real number: `⊤` if no
plan is feasible. -/

/-- **The optimal value is a polyhedral convex function of the supplies**: the largest of finitely
many affine functions, where the program is feasible. The only hypothesis is that the dual program
has a feasible point. -/
theorem isPolyhedralFun_value : IsPolyhedralFun (lpValue Aₛ cₛ) :=
  isPolyhedralFun_lpValue_iff.2 ⟨-y, neg_y_feasible⟩

/-- For the given supplies the value is `-600`, the negative profit. -/
theorem value_eq : lpValue Aₛ cₛ b = ((-600 : ℝ) : EReal) := by
  have h : b ⬝ᵥ -y = -600 := by rw [dotProduct_neg, values.2]
  rw [← h]
  refine lpValue_eq_of_eq xₛ_feasible.1 xₛ_feasible.2 neg_y_feasible (h ▸ ?_)
  norm_num [cₛ, xₛ, dotProduct, Fin.sum_univ_succ]

/-- **The prices are a subgradient of the value**: for all supplies `b'` the value is at least
`-600 - (b' - b) ⬝ᵥ y`. By `forall_lpValue_add_le_iff` the vectors with this property are exactly
the solutions of the dual program. -/
example (b' : Fin 3 → ℝ) :
    ((-600 : ℝ) : EReal) + (((b' - b) ⬝ᵥ -y : ℝ) : EReal) ≤ lpValue Aₛ cₛ b' := by
  have h := (forall_lpValue_add_le_iff (y := -y) (value_eq ▸ EReal.coe_ne_bot _)).2
    ⟨neg_y_feasible, by rw [value_eq, dotProduct_neg, values.2]⟩ b'
  rwa [value_eq] at h

end Examples.LinearProgram
