/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.KKT

/-!
# The Lagrangian dual function and bounds from multipliers

For the program `min f y` subject to `y ∈ X` and `g i y ≤ 0` for `i : ι`, this file defines the dual
function `q μ = inf_{y ∈ X} f y + ∑ μ i g i y` and the violation `‖(max (g i y) 0)_i‖₂` of the
constraints, and proves what methods for the dual problem need: concavity and subgradients of `q`,
the boundedness of its superlevel sets from a Slater point, and separate bounds on the value and on
the violation from a bound on `f y - p + ρ ‖(g y)₊‖`.

## Main definitions

* `ConvexAnalysis.dualFunction f g X μ`: the dual function, with values in `EReal`.
* `ConvexAnalysis.constraintVec g y`: the vector `(g i y)_i` in `EuclideanSpace ℝ ι`.
* `ConvexAnalysis.infeasibility g y`: the Euclidean norm of the positive part of this vector.

## Main statements

* `ConvexAnalysis.convexFun_neg_dualFunction`: `q` is concave;
  `ConvexAnalysis.hasSubgradientAt_neg_dualFunction`: if `x` minimizes the Lagrangian at `μ`, then
  `-g x` is a subgradient of `-q` at `μ`.
* `ConvexAnalysis.sum_le_div_of_le_dualFunction`, `ConvexAnalysis.norm_le_div_of_le_dualFunction`:
  **superlevel sets of the dual function are bounded** [Beck, Theorem 8.42][Beck];
  `ConvexAnalysis.exists_multiplier_sum_le_of_slater`: there is a dual solution with this bound.
* `ConvexAnalysis.abs_sub_le_and_mul_infeasibility_le`: **bounds on the value and the violation**
  [Beck, Theorem 3.60][Beck], from the scalar statement
  `ConvexAnalysis.abs_le_and_mul_le_two_mul_of_add_mul_le`;
  `ConvexAnalysis.abs_sub_le_and_mul_infeasibility_le_of_norm_le` is the form for the rates of dual
  methods.
* `ConvexAnalysis.isMinOn_of_isMinOn_lagrangian`: a minimizer of the Lagrangian with
  `0 ≤ ∑ μ i g i x` solves the program, if it is feasible.

## Implementation notes

**Products in place of quotients.** [Beck, Theorem 3.60][Beck] concludes `‖(g y)₊‖ ≤ 2 δ / ρ` from
`ρ ≥ 2 ‖μ‖`. For `μ = 0` this allows `ρ = 0`, and the bound divides by zero; the conclusion here is
`ρ ‖(g y)₊‖ ≤ 2 δ`, which is the same for `ρ > 0` and true for `ρ = 0`.

**Values.** `X` is a set in any type, and the dual function is `⊤` for `X = ∅` and `⊥` where the
Lagrangian is unbounded below. `ConvexAnalysis.nlpDual` (`Sensitivity.lean`) is the case `X = univ`
with constraints `c i y ≥ 0` (`ConvexAnalysis.nlpDual_eq_dualFunction`). Strong duality is
`ConvexAnalysis.exists_dual_eq_primal` in `KKT.lean`.

**Mathlib** has no Lagrangian dual function (searched on 2026-12-26, also in open pull requests, for
Lagrangian dual, Slater and dual function). optlib proves weak duality. ReasBook (branch
`v4.30.0`) has [Beck, Theorem 8.42 and Corollary 8.43][Beck]. No proof was adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Sections 3.5 and 8.5.
* [A. Nedić, A. Ozdaglar, *Approximate Primal Solutions and Rate Analysis for Dual Subgradient
  Methods*][NedicOzdaglar2009], SIAM J. Optim. 19 (2009).

## Tags

Lagrangian duality, dual function, Slater's condition, bounded multipliers, constraint violation
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {ι : Type*} [Fintype ι] {E : Type*} {f : E → ℝ} {g : ι → E → ℝ} {X : Set E} {x y z : E}

/-! ### The violation of the constraints -/

/-- The vector `(g i y)_i` of the constraint functions at `y`, in Euclidean space. -/
noncomputable def constraintVec (g : ι → E → ℝ) (y : E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ g i y

omit [Fintype ι] in
/-- The entries of `constraintVec g y` are the values `g i y`. -/
@[simp]
theorem constraintVec_apply (g : ι → E → ℝ) (y : E) (i : ι) : constraintVec g y i = g i y := rfl

/-- The violation of the constraints `g i y ≤ 0`: the Euclidean norm of the vector of the positive
parts `max (g i y) 0`. -/
noncomputable def infeasibility (g : ι → E → ℝ) (y : E) : ℝ :=
  ‖(WithLp.toLp 2 fun i ↦ max (g i y) 0 : EuclideanSpace ℝ ι)‖

/-- The violation is nonnegative. -/
theorem infeasibility_nonneg (g : ι → E → ℝ) (y : E) : 0 ≤ infeasibility g y := norm_nonneg _

/-- The violation is `0` iff all constraints hold. -/
theorem infeasibility_eq_zero_iff : infeasibility g y = 0 ↔ ∀ i, g i y ≤ 0 := by
  rw [infeasibility, norm_eq_zero, WithLp.toLp_eq_zero, funext_iff]
  simp

/-- The square of the violation. -/
theorem infeasibility_sq (g : ι → E → ℝ) (y : E) :
    infeasibility g y ^ 2 = ∑ i, max (g i y) 0 ^ 2 := by
  rw [infeasibility, EuclideanSpace.real_norm_sq_eq]

/-- Each constraint is violated by at most `infeasibility g y`. -/
theorem le_infeasibility (g : ι → E → ℝ) (y : E) (i : ι) : g i y ≤ infeasibility g y := by
  refine (le_max_left _ 0).trans ?_
  have h := PiLp.norm_apply_le (WithLp.toLp 2 fun i ↦ max (g i y) 0 : EuclideanSpace ℝ ι) i
  rwa [PiLp.toLp_apply, Real.norm_of_nonneg (le_max_right _ _)] at h

/-- For `μ ≥ 0`, `∑ μ i g i y ≤ ‖μ‖ ‖(g y)₊‖`. -/
theorem sum_mul_le_norm_mul_infeasibility {μ : EuclideanSpace ℝ ι} (hμ : ∀ i, 0 ≤ μ i) (y : E) :
    ∑ i, μ i * g i y ≤ ‖μ‖ * infeasibility g y := by
  refine le_trans ?_ (real_inner_le_norm μ (WithLp.toLp 2 fun i ↦ max (g i y) 0))
  rw [PiLp.inner_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (le_max_left (g i y) 0) (hμ i)

/-- For `ρ ≥ 0` some `μ ≥ 0` with `‖μ‖ ≤ ρ` has `∑ μ i g i y = ρ ‖(g y)₊‖`: the multiple of the
positive part of `g y` with norm `ρ`. -/
theorem exists_norm_le_and_sum_mul_eq (g : ι → E → ℝ) (y : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ μ : EuclideanSpace ℝ ι, (∀ i, 0 ≤ μ i) ∧ ‖μ‖ ≤ ρ ∧
      ∑ i, μ i * g i y = ρ * infeasibility g y := by
  rcases (infeasibility_nonneg g y).eq_or_lt with h0 | h0
  · exact ⟨0, by simp, by simpa, by simp [← h0]⟩
  refine ⟨(ρ / infeasibility g y) • WithLp.toLp 2 fun i ↦ max (g i y) 0, fun i ↦ ?_, ?_, ?_⟩
  · exact mul_nonneg (div_nonneg hρ h0.le) (le_max_right _ _)
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ h0.le), ← infeasibility,
      div_mul_cancel₀ _ h0.ne']
  · have h1 : ∀ i, max (g i y) 0 * g i y = max (g i y) 0 ^ 2 := fun i ↦ by
      rcases le_total (g i y) 0 with h | h
      · simp [max_eq_right h]
      · rw [max_eq_left h, sq]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, h1]
    rw [← Finset.mul_sum, ← infeasibility_sq]
    field_simp

/-! ### Bounds on the value and the violation -/

/-- **From a penalized bound to separate bounds**, the scalar form of [Beck, Theorem 3.60][Beck]:
let `s₁, s₂ ≥ 0` measure the violation of two groups of constraints, `b₁, b₂` be the norms of
multipliers, so that `0 ≤ a + b₁ s₁ + b₂ s₂` for the error `a` of the value, and `2 b₁ ≤ ρ₁`,
`2 b₂ ≤ ρ₂`. If `a + ρ₁ s₁ + ρ₂ s₂ ≤ δ`, then `|a| ≤ δ`, `ρ₁ s₁ ≤ 2 δ` and `ρ₂ s₂ ≤ 2 δ`. The norms
can be any pair of a norm and its dual; the case of one group is `s₂ = 0`. -/
theorem abs_le_and_mul_le_two_mul_of_add_mul_le {a b₁ b₂ s₁ s₂ ρ₁ ρ₂ δ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (h : 0 ≤ a + b₁ * s₁ + b₂ * s₂)
    (hρ₁ : 2 * b₁ ≤ ρ₁) (hρ₂ : 2 * b₂ ≤ ρ₂) (hδ : a + ρ₁ * s₁ + ρ₂ * s₂ ≤ δ) :
    |a| ≤ δ ∧ ρ₁ * s₁ ≤ 2 * δ ∧ ρ₂ * s₂ ≤ 2 * δ := by
  have h1 := mul_le_mul_of_nonneg_right hρ₁ hs₁
  have h2 := mul_le_mul_of_nonneg_right hρ₂ hs₂
  have h3 := mul_nonneg hb₁ hs₁
  have h4 := mul_nonneg hb₂ hs₂
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **Bounds on the value and the violation**, more general than [Beck, Theorem 3.60][Beck]: let
`μ ≥ 0` and `ν` be multipliers at `y` for the value `p`, that is
`p ≤ f y + ∑ μ i g i y + ⟪r, ν⟫` with the residual `r` of the equality constraints. If
`f y - p + ρ₁ ‖(g y)₊‖ + ρ₂ ‖r‖ ≤ δ` with `ρ₁ ≥ 2 ‖μ‖` and `ρ₂ ≥ 2 ‖ν‖`, then `|f y - p| ≤ δ`,
`ρ₁ ‖(g y)₊‖ ≤ 2 δ` and `ρ₂ ‖r‖ ≤ 2 δ`. [Beck] has convex functions, affine equality constraints,
the optimal value `p`, a dual solution `(μ, ν)`, only the upper bound for `f y - p`, and divides by
`ρ₁` and `ρ₂`, which must therefore be positive. -/
theorem abs_sub_le_and_mul_infeasibility_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {p ρ₁ ρ₂ δ : ℝ} {μ : EuclideanSpace ℝ ι} {r ν : K} (hμ : ∀ i, 0 ≤ μ i)
    (hp : p ≤ f y + ∑ i, μ i * g i y + ⟪r, ν⟫_ℝ) (hρ₁ : 2 * ‖μ‖ ≤ ρ₁) (hρ₂ : 2 * ‖ν‖ ≤ ρ₂)
    (hδ : f y - p + ρ₁ * infeasibility g y + ρ₂ * ‖r‖ ≤ δ) :
    |f y - p| ≤ δ ∧ ρ₁ * infeasibility g y ≤ 2 * δ ∧ ρ₂ * ‖r‖ ≤ 2 * δ := by
  refine abs_le_and_mul_le_two_mul_of_add_mul_le (infeasibility_nonneg g y) (norm_nonneg r)
    (norm_nonneg μ) (norm_nonneg ν) ?_ hρ₁ hρ₂ hδ
  linarith [sum_mul_le_norm_mul_infeasibility (g := g) hμ y, real_inner_le_norm r ν,
    mul_comm ‖r‖ ‖ν‖]

/-- **From a penalized bound to separate bounds**: let `μ ≥ 0` be a multiplier at `y` for the value
`p`, that is `p ≤ f y + ∑ μ i g i y`, and `‖μ‖ ≤ c`. If `f y - p + 2 c ‖(g y)₊‖ ≤ B`, then
`|f y - p| ≤ B` and `c ‖(g y)₊‖ ≤ B`. -/
theorem abs_sub_le_and_mul_infeasibility_le_of_norm_le {p c B : ℝ} {μ : EuclideanSpace ℝ ι}
    (hμ : ∀ i, 0 ≤ μ i) (hp : p ≤ f y + ∑ i, μ i * g i y) (hc : ‖μ‖ ≤ c)
    (hB : f y - p + 2 * c * infeasibility g y ≤ B) :
    |f y - p| ≤ B ∧ c * infeasibility g y ≤ B := by
  obtain ⟨h1, h2, -⟩ := abs_sub_le_and_mul_infeasibility_le (r := (0 : ℝ)) (ν := 0) (ρ₂ := 0) hμ
    (by simpa using hp) (mul_le_mul_of_nonneg_left hc zero_le_two) (by simp) (by simpa using hB)
  exact ⟨h1, by linarith⟩

/-- **The value of an infeasible point is not much too small**: if `p ≤ f y + ∑ μ i g i y` with
`μ ≥ 0` and `‖μ‖ ≤ c`, then `p ≤ f y + c ‖(g y)₊‖`. -/
theorem le_add_norm_mul_infeasibility {p c : ℝ} {μ : EuclideanSpace ℝ ι} (hμ : ∀ i, 0 ≤ μ i)
    (hc : ‖μ‖ ≤ c) (hp : p ≤ f y + ∑ i, μ i * g i y) : p ≤ f y + c * infeasibility g y := by
  linarith [sum_mul_le_norm_mul_infeasibility (g := g) hμ y,
    mul_le_mul_of_nonneg_right hc (infeasibility_nonneg g y)]

/-! ### The dual function -/

/-- The **Lagrangian dual function** `q μ = inf_{y ∈ X} f y + ∑ μ i g i y` of the program `min f`
on `{y ∈ X | ∀ i, g i y ≤ 0}` [Beck, (8.63)][Beck], with values in `EReal`: `q μ = ⊥` if the
Lagrangian is unbounded below on `X`. -/
noncomputable def dualFunction (f : E → ℝ) (g : ι → E → ℝ) (X : Set E) (μ : ι → ℝ) : EReal :=
  ⨅ y ∈ X, ((f y + ∑ i, μ i * g i y : ℝ) : EReal)

/-- The dual function is at most the Lagrangian at every point of `X`. -/
theorem dualFunction_le (hy : y ∈ X) (μ : ι → ℝ) :
    dualFunction f g X μ ≤ ((f y + ∑ i, μ i * g i y : ℝ) : EReal) :=
  iInf₂_le y hy

/-- A real number is at most `q μ` iff it is at most the Lagrangian on `X`. -/
theorem coe_le_dualFunction_iff {p : ℝ} {μ : ι → ℝ} :
    (p : EReal) ≤ dualFunction f g X μ ↔ ∀ y ∈ X, p ≤ f y + ∑ i, μ i * g i y := by
  simp only [dualFunction, le_iInf_iff, EReal.coe_le_coe_iff]

/-- At a minimizer of the Lagrangian on `X` the dual function is the value of the Lagrangian. -/
theorem dualFunction_eq_of_isMinOn {μ : ι → ℝ} (hx : x ∈ X)
    (h : IsMinOn (fun y ↦ f y + ∑ i, μ i * g i y) X x) :
    dualFunction f g X μ = ((f x + ∑ i, μ i * g i x : ℝ) : EReal) :=
  le_antisymm (dualFunction_le hx μ) (coe_le_dualFunction_iff.2 fun _ hy ↦ h hy)

/-- **Weak duality**: `q μ ≤ p` for `μ ≥ 0` and the infimum `p` of `f` on the feasible set. -/
theorem dualFunction_le_of_isGLB {p : ℝ} (hp : IsGLB (f '' {y ∈ X | ∀ i, g i y ≤ 0}) p)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) : dualFunction f g X μ ≤ p := by
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hyr⟩ := (isGLB_lt_iff hp).1 (EReal.coe_lt_coe_iff.1 hr)
  refine (dualFunction_le hy.1 μ).trans (EReal.coe_le_coe_iff.2 ?_)
  linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hμ i) (hy.2 i)]

/-- **The dual function is concave**: `-q` is convex, for all functions and every set `X`. -/
theorem convexFun_neg_dualFunction (f : E → ℝ) (g : ι → E → ℝ) (X : Set E) :
    ConvexFun fun μ : ι → ℝ ↦ -dualFunction f g X μ := by
  have h : (fun μ : ι → ℝ ↦ -dualFunction f g X μ) =
      fun μ ↦ ⨆ y : X, ((-(f y + ∑ i, μ i * g i y) : ℝ) : EReal) := by
    funext μ
    simp only [dualFunction, EReal.coe_neg, iInf_subtype']
    exact EReal.negOrderIso.map_iInf _
  rw [h]
  refine ConvexFun.iSup fun y ↦ convexFun_coe_iff.2 ⟨convex_univ, fun a _ b _ s t _ _ hst ↦ ?_⟩
  refine le_of_eq ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  linear_combination (f y) * hst

/-- **Subgradients of the dual function**: if `x ∈ X` minimizes the Lagrangian at `μ` on `X`, then
`-(g i x)_i` is a subgradient of `-q` at `μ`. No convexity is needed and `μ` may have any signs. -/
theorem hasSubgradientAt_neg_dualFunction {μ : EuclideanSpace ℝ ι} (hx : x ∈ X)
    (h : IsMinOn (fun y ↦ f y + ∑ i, μ i * g i y) X x) :
    HasSubgradientAt (fun η : EuclideanSpace ℝ ι ↦ -dualFunction f g X η)
      (-constraintVec g x) μ := by
  have hμ : -dualFunction f g X μ = ((-(f x + ∑ i, μ i * g i x) : ℝ) : EReal) := by
    rw [dualFunction_eq_of_isMinOn hx h, EReal.coe_neg]
  rw [hasSubgradientAt_iff_of_eq_coe
    (f := fun η : EuclideanSpace ℝ ι ↦ -dualFunction f g X η) hμ]
  intro η
  refine le_trans (EReal.coe_le_coe_iff.2 (le_of_eq ?_))
    ((EReal.coe_neg _).le.trans (EReal.neg_le_neg_iff.2 (dualFunction_le hx η)))
  have e : ⟪η - μ, -constraintVec g x⟫_ℝ = ∑ i, μ i * g i x - ∑ i, η i * g i x := by
    rw [inner_neg_right, PiLp.inner_apply, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring
  rw [e]
  ring

/-! ### Bounds from a Slater point -/

/-- **Superlevel sets of the dual function are bounded, in the `ℓ₁` norm**, sharper than
[Beck, Theorem 8.42][Beck]: if `z ∈ X` satisfies `g i z ≤ -β` for all `i` with `β > 0`, then every
`μ ≥ 0` with `q μ ≥ p` has `∑ μ i ≤ (f z - p) / β`. [Beck] bounds the Euclidean norm, which is
smaller, with `β = min_i (-g i z)`; no convexity is needed. -/
theorem sum_le_div_of_le_dualFunction {β p : ℝ} (hz : z ∈ X) (hβ : 0 < β) (hzg : ∀ i, g i z ≤ -β)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hp : p ≤ dualFunction f g X μ) :
    ∑ i, μ i ≤ (f z - p) / β := by
  rw [le_div_iff₀ hβ, Finset.sum_mul]
  have h1 := coe_le_dualFunction_iff.1 hp z hz
  have h2 : ∑ i, μ i * g i z ≤ -∑ i, μ i * β := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by linarith [mul_le_mul_of_nonneg_left (hzg i) (hμ i)]
  linarith

/-- For `μ ≥ 0` the Euclidean norm is at most the sum of the entries. -/
theorem norm_le_sum_of_nonneg {μ : EuclideanSpace ℝ ι} (hμ : ∀ i, 0 ≤ μ i) : ‖μ‖ ≤ ∑ i, μ i := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ hμ i) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hμ i

/-- **Superlevel sets of the dual function are bounded** [Beck, Theorem 8.42][Beck],
[NedicOzdaglar2009]: if `z ∈ X` satisfies `g i z ≤ -β` for all `i` with `β > 0`, then every `μ ≥ 0`
with `q μ ≥ p` has `‖μ‖ ≤ (f z - p) / β`. For the optimal value `p` this bounds the dual solutions
[Beck, Corollary 8.43][Beck]. -/
theorem norm_le_div_of_le_dualFunction {β p : ℝ} (hz : z ∈ X) (hβ : 0 < β) (hzg : ∀ i, g i z ≤ -β)
    {μ : EuclideanSpace ℝ ι} (hμ : ∀ i, 0 ≤ μ i) (hp : p ≤ dualFunction f g X μ) :
    ‖μ‖ ≤ (f z - p) / β :=
  (norm_le_sum_of_nonneg hμ).trans (sum_le_div_of_le_dualFunction hz hβ hzg hμ hp)

/-- **A bounded dual solution under Slater's condition**, from strong duality and
[Beck, Corollary 8.43][Beck]: for convex `f`, `g i` on `X`, a lower bound `p` of `f` on the feasible
set and `z ∈ X` with `g i z ≤ -β < 0`, there is `μ ≥ 0` with `∑ μ i ≤ (f z - p) / β` and
`p ≤ f y + ∑ μ i g i y` for all `y ∈ X`. The Euclidean norm of `μ` has the same bound
(`ConvexAnalysis.exists_multiplier_norm_le_of_slater`). -/
theorem exists_multiplier_sum_le_of_slater [AddCommGroup E] [Module ℝ E] {β p : ℝ}
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i)) (hz : z ∈ X) (hβ : 0 < β)
    (hzg : ∀ i, g i z ≤ -β) (hp : ∀ y ∈ X, (∀ i, g i y ≤ 0) → p ≤ f y) :
    ∃ μ : EuclideanSpace ℝ ι, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i ≤ (f z - p) / β ∧
      ∀ y ∈ X, p ≤ f y + ∑ i, μ i * g i y := by
  obtain ⟨μ, hμ, h⟩ := exists_lagrangeMultipliers_of_le hf hg
    ⟨z, hz, fun i ↦ (hzg i).trans_lt (neg_lt_zero.2 hβ)⟩ hp
  exact ⟨WithLp.toLp 2 μ, hμ, sum_le_div_of_le_dualFunction hz hβ hzg hμ
    (coe_le_dualFunction_iff.2 h), h⟩

/-- `ConvexAnalysis.exists_multiplier_sum_le_of_slater` with the Euclidean norm of the multiplier.
-/
theorem exists_multiplier_norm_le_of_slater [AddCommGroup E] [Module ℝ E] {β p : ℝ}
    (hf : ConvexOn ℝ X f) (hg : ∀ i, ConvexOn ℝ X (g i)) (hz : z ∈ X) (hβ : 0 < β)
    (hzg : ∀ i, g i z ≤ -β) (hp : ∀ y ∈ X, (∀ i, g i y ≤ 0) → p ≤ f y) :
    ∃ μ : EuclideanSpace ℝ ι, (∀ i, 0 ≤ μ i) ∧ ‖μ‖ ≤ (f z - p) / β ∧
      ∀ y ∈ X, p ≤ f y + ∑ i, μ i * g i y :=
  let ⟨μ, hμ, h1, h2⟩ := exists_multiplier_sum_le_of_slater hf hg hz hβ hzg hp
  ⟨μ, hμ, (norm_le_sum_of_nonneg hμ).trans h1, h2⟩

/-- **Minimizers of the Lagrangian that solve the program**, more general than
[Beck, Lemma 8.44][Beck]: if `x` minimizes `f + ∑ μ i g i` on `X` for some `μ ≥ 0` and
`0 ≤ ∑ μ i g i x`, then `f x ≤ f y` for every feasible `y`. If `x ∈ X` is feasible, it is a
solution. [Beck] assumes `g x = 0`, the case in which the dual subgradient method stops; no
convexity is needed. -/
theorem isMinOn_of_isMinOn_lagrangian {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (h : IsMinOn (fun y ↦ f y + ∑ i, μ i * g i y) X x) (hx : 0 ≤ ∑ i, μ i * g i x) :
    IsMinOn f {y ∈ X | ∀ i, g i y ≤ 0} x := fun y hy ↦ by
  have h1 : f x + ∑ i, μ i * g i x ≤ f y + ∑ i, μ i * g i y := h hy.1
  have h2 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hμ i) (hy.2 i)
  show f x ≤ f y
  linarith

end ConvexAnalysis
