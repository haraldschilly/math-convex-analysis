/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# Global optimization with verified bounds

The function `f x = x⁴ - 3 x² + x` is not convex. On `[-2, 2]` it has two local minima, near `-1.30`
and near `1.13`. A descent method may stop at the wrong one. We prove that the global minimum lies
in `[-3.514, -3.5139]` and that it is attained at exactly one point, which lies in
`[-1.31, -1.29]`.

The work is done by two tactics. `dyadic_bound` proves an inequality on a box: it splits the box and
encloses the values of the function on each piece by interval arithmetic. `dyadic_unique_zero`
proves that an equation has exactly one solution in a box. Both search for the parameters of a test,
and Lean's kernel then evaluates the test. No floating-point result has to be trusted.
-/

open Set Filter Topology ConvexAnalysis

namespace Examples.GlobalOptimization

/-! ### 1. Bounds for the minimum -/

/-- The objective. -/
def f (x : ℝ) : ℝ := x ^ 4 - 3 * x ^ 2 + x

/-- **A global lower bound**, by interval arithmetic and bisection. -/
theorem lower_bound : ∀ x ∈ Icc (-2 : ℝ) 2, -3.514 ≤ f x := by
  dyadic_bound

/-- **An upper bound** for the minimum is the value at any point. -/
theorem f_neg_le : f (-1.3) ≤ -3.5139 := by
  norm_num [f]

/-- So the minimum is known up to `10⁻⁴`. -/
example : sInf (f '' Icc (-2) 2) ∈ Icc (-3.514) (-3.5139) := by
  have hne : (f '' Icc (-2) 2).Nonempty := ⟨_, -1.3, by norm_num, rfl⟩
  exact ⟨le_csInf hne (forall_mem_image.2 lower_bound),
    (csInf_le ⟨_, forall_mem_image.2 lower_bound⟩ ⟨-1.3, by norm_num, rfl⟩).trans f_neg_le⟩

/-! ### 2. Where the minimizer is -/

/-- Outside `[-1.31, -1.29]` all values are larger than `f (-1.3)`. This discards both remaining
intervals, as a branch and bound method would. -/
theorem lt_of_outside :
    (∀ x ∈ Icc (-2 : ℝ) (-1.31), -3.5139 < f x) ∧ ∀ x ∈ Icc (-1.29 : ℝ) 2, -3.5139 < f x := by
  constructor <;> dyadic_bound

/-- The derivative has exactly one zero in `[-1.31, -1.29]`. -/
theorem unique_zero : ∃! x ∈ Icc (-1.31 : ℝ) (-1.29), 4 * x ^ 3 - 6 * x + 1 = 0 := by
  dyadic_unique_zero

/-- The derivative of `f`. -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (4 * x ^ 3 - 6 * x + 1) x := by
  have h := ((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 2 x).const_mul 3)).add (hasDerivAt_id' x)
  refine h.congr_deriv ?_
  norm_num
  ring

/-- A minimizer lies in `[-1.31, -1.29]`, and the derivative vanishes there. -/
theorem of_isMinOn {x : ℝ} (hx : x ∈ Icc (-2) 2) (hmin : IsMinOn f (Icc (-2) 2) x) :
    x ∈ Icc (-1.31) (-1.29) ∧ 4 * x ^ 3 - 6 * x + 1 = 0 := by
  have hle : f x ≤ -3.5139 := (hmin (by norm_num : (-1.3 : ℝ) ∈ Icc (-2) 2)).trans f_neg_le
  have h1 : -1.31 < x := not_le.1 fun h ↦ (lt_of_outside.1 x ⟨hx.1, h⟩).not_ge hle
  have h2 : x < -1.29 := not_le.1 fun h ↦ (lt_of_outside.2 x ⟨h, hx.2⟩).not_ge hle
  -- `x` is an interior point of `[-2, 2]`, so Fermat's theorem applies
  have hloc : IsLocalMin f x := hmin.isLocalMin (Icc_mem_nhds (by linarith) (by linarith))
  exact ⟨⟨h1.le, h2.le⟩, hloc.hasDerivAt_eq_zero (hasDerivAt_f x)⟩

/-- **There is exactly one global minimizer.** It exists since `f` is continuous and `[-2, 2]` is
compact. -/
theorem existsUnique_minimizer : ∃! x, x ∈ Icc (-2) 2 ∧ IsMinOn f (Icc (-2) 2) x := by
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : (-2 : ℝ) ≤ 2))
    hf.continuousOn
  exact ⟨x, ⟨hx, hmin⟩, fun z hz ↦ unique_zero.unique (of_isMinOn hz.1 hz.2) (of_isMinOn hx hmin)⟩

/-! ### 3. Two variables

For several variables, quantify over one interval after the other. -/

/-- The minimum of `x⁴ + y⁴ - 4 x y` is `-2`, at `(1, 1)` and at `(-1, -1)`. The tactic needs some
room between the bound and the minimum. The kernel checks this one for several seconds, since boxes
near both minimizers have to be small. -/
example : ∀ x ∈ Icc (-2 : ℝ) 2, ∀ y ∈ Icc (-2 : ℝ) 2, -2.1 ≤ x ^ 4 + y ^ 4 - 4 * x * y := by
  dyadic_bound

/-! ### 4. A method with a convergence theorem

The Piyavskii–Shubert method needs only a Lipschitz constant `K`. It evaluates `f` where the lower
bound `max_j (f (x j) - K |t - x j|)` from the points so far is smallest. -/

/-- `22` is a Lipschitz constant of `f` on `[-2, 2]`, since it bounds the derivative there. -/
theorem lipschitzOnWith_f : LipschitzOnWith 22 f (Icc (-2) 2) := by
  have h : ∀ x ∈ Icc (-2 : ℝ) 2, |4 * x ^ 3 - 6 * x + 1| ≤ 22 := by dyadic_bound
  exact (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_f x).hasDerivWithinAt) h

/-- **Convergence.** For every run of the method, started at any point of `[-2, 2]`, the best value
found so far converges to the global minimum. Runs exist by `exists_isPiyavskiiRun`. -/
example (x : ℕ → ℝ) (hx : IsPiyavskiiRun f 22 (-2) 2 x) :
    ∃ z ∈ Icc (-2) 2, IsMinOn f (Icc (-2) 2) z ∧ Tendsto (bestValue f x) atTop (𝓝 (f z)) := by
  obtain ⟨z, hz, hmin, -, h⟩ := hx.exists_isMinOn_and_tendsto lipschitzOnWith_f le_rfl
  exact ⟨z, hz, hmin, h⟩

end Examples.GlobalOptimization
