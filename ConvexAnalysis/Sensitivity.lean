/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.AugmentedLagrangian
public import ConvexAnalysis.LagrangeDual

/-!
# Sensitivity and Lagrangian duality for nonlinear programs

Lagrange multipliers as sensitivities of the optimal value [NW, Section 12.8][NW] and the
Lagrangian dual of a nonlinear program [NW, Section 12.9][NW], in the setting of
`ConvexAnalysis.NonlinearProgramming`.

NW derive the sensitivity formula `d f(x⋆(ε)) / dε = -λ i ‖∇c i x⋆‖` [NW, (12.80)][NW]
informally, assuming that the perturbed solutions keep the active set and the multipliers change
little, and remark that this can be made rigorous with strict complementarity and second-order
conditions. Here it is proved for the local optimal value of the perturbed problems with
constraints `c i y = u i` (`i ∈ E`), `c i y ≥ u i` (`i ∉ E`) on a small closed ball: under LICQ,
strict complementarity and the second-order sufficient conditions, this value is differentiable
at `u = 0` with gradient `λ`. The proof is a two-sided estimate: quadratic growth of
`L + (μ / 2) ∑_{i active} c i²` (from `ConvexAnalysis.AugmentedLagrangian`) gives the lower bound,
metric regularity of the active constraints (from `ConvexAnalysis.PenaltyMethods`) a feasible
point close to `x` for the upper bound. Strict complementarity enters only through the lower
bound and is not necessary for the differentiability of the value; it is kept to reuse the
quadratic growth lemma.

For duality, the dual function `q λ = inf_x L(x, λ)` takes values in `EReal`. Its concavity, weak
duality and NW's Theorems 12.12–12.14 are short consequences of the KKT conditions and convexity
of the Lagrangian; they are stated for equality and inequality constraints, with convexity of
`L(·, λ)` as a hypothesis (`ConvexAnalysis.convexOn_nlpLagrangian` gives it in NW's setting).

## Main definitions

* `ConvexAnalysis.nlpLocalValue E f c x r u`: the optimal value of the perturbed problem on the
  closed ball of radius `r` around `x`.
* `ConvexAnalysis.nlpDual f c λ`: the dual function `q λ = inf_x L(x, λ)` [NW, (12.82)][NW].
* `ConvexAnalysis.wolfeDualFeasibleSet E f c`: the feasible set of the Wolfe dual
  [NW, (12.88)][NW].

## Main statements

* `ConvexAnalysis.IsKKTPoint.exists_hasFDerivAt_nlpLocalValue`: **Lagrange multipliers as
  sensitivities**, a precise form of [NW, Section 12.8][NW].
* `ConvexAnalysis.IsKKTPoint.exists_hasDerivAt_nlpLocalValue_single`: the sensitivity formula
  [NW, (12.80)][NW].
* `ConvexAnalysis.convexFun_neg_nlpDual`, `ConvexAnalysis.convex_setOf_bot_lt_nlpDual`:
  **[NW, Theorem 12.10][NW]**, the dual function is concave and its domain is convex.
* `ConvexAnalysis.nlpDual_le_of_mem_feasibleSet`: **weak duality** [NW, Theorem 12.11][NW].
* `ConvexAnalysis.IsKKTPoint.nlpDual_eq`: **[NW, Theorem 12.12][NW]**, KKT multipliers solve the
  dual problem.
* `ConvexAnalysis.eq_of_isMinOn_nlpLagrangian`,
  `ConvexAnalysis.IsKKTPoint.eq_of_isMinOn_nlpLagrangian`,
  `ConvexAnalysis.IsKKTPoint.eq_of_le_of_isMinOn_nlpLagrangian`: **[NW, Theorem 12.13][NW]**,
  recovering the primal solution from a dual solution, and its uniqueness.
* `ConvexAnalysis.IsKKTPoint.isMaxOn_wolfeDualFeasibleSet`: **[NW, Theorem 12.14][NW]**, KKT
  points solve the Wolfe dual [NW, (12.88)][NW] (`ConvexAnalysis.wolfeDualFeasibleSet`).

## Implementation notes

`ConvexAnalysis.nlpLocalValue` is a local value function: the infimum over a fixed small ball, as in
the sensitivity theory of nonconvex programs (without the ball the perturbed problems may have
better solutions far from `x`). If the perturbed feasible set within the ball is empty its value is
`0`; this does not happen for small perturbations under the hypotheses of the theorem. For Lipschitz
data, without second-order conditions, `PerturbedValue.lean` has the generalized gradient of the
global value function.

[NW, Theorems 12.12–12.14][NW] assume that `x̄` is a solution satisfying LICQ (Theorems 12.13 and
12.14) and that `f` and `-c i` are convex and continuously differentiable. Two hypotheses are
replaced here: a KKT point instead of a solution with LICQ (LICQ only serves to produce the
multipliers, and a KKT point of a convex problem is a solution), and convexity of the Lagrangian
instead of convex `f` and concave `c i`: of `L(·, λ̄)` in Theorems 12.12 and 12.13, of `L(·, λ)` for
every `λ` with `λ i ≥ 0` for `i ∉ E` (the multipliers of equality constraints are free) in Theorem
12.14. Theorem 12.13 still assumes strict convexity of `L(·, λ̂)`. Strong duality and the convex
sensitivity theory under Slater's condition are in `ConvexAnalysis.KKT`
(`ConvexAnalysis.exists_dual_eq_primal`,
`ConvexAnalysis.exists_neg_mem_subdifferential_valueFunction`), the duality of convex problems with
affine constraints in `ConvexAnalysis.PolyhedralDuality`; NW's Example 12.11 (linear programming
duality) is covered there as well. These results are not repeated here.

Mathlib search (December 2026): Mathlib has Lagrange multipliers for equality constraints
(`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`) but no sensitivity results, dual
functions of nonlinear programs or Wolfe duality; pull request searches for "sensitivity",
"Lagrangian duality", "Wolfe dual" and "dual function" found nothing related. optlib proves weak
duality and that KKT multipliers solve the dual problem (`Optlib/Optimality/Weak_Duality.lean`) in
its own setting of constrained problems; the proofs here are independent.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections 12.8
  and 12.9.

## Tags

sensitivity, Lagrange multiplier, value function, Lagrangian duality, dual function, weak duality,
Wolfe dual
-/

@[expose] public section

open Set Filter Topology Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

section Sensitivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {E : Set ι} {f : H → ℝ} {c : ι → H → ℝ} {x : H} {lam : ι → ℝ}

/-- The **local optimal value** of the perturbed problem `min f y` subject to `c i y = u i` for
`i ∈ E`, `c i y ≥ u i` for `i ∉ E` and `‖y - x‖ ≤ r`: the infimum of `f` over this set. As Lean's
`sInf` on `ℝ`, it is `0` if the set is empty or `f` is unbounded below on it; neither happens for
small `u` under the hypotheses of `ConvexAnalysis.IsKKTPoint.exists_hasFDerivAt_nlpLocalValue`. -/
noncomputable def nlpLocalValue (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) (x : H) (r : ℝ)
    (u : ι → ℝ) : ℝ :=
  sInf (f '' (Metric.closedBall x r ∩ feasibleSet E fun i y ↦ c i y - u i))

variable [ProperSpace H]

/-- **Lower estimate for the perturbed problems**: at a KKT point with strict complementarity at
which the second-order sufficient conditions hold, there is `μ ≥ 0` such that near `x` every point
`y` feasible for the constraints `c i y = u i` (`i ∈ E`), `c i y ≥ u i` (`i ∉ E`) satisfies
`f y ≥ f x + ∑ i, λ i u i - (μ / 2) ∑ i, u i ²`. -/
theorem IsKKTPoint.exists_eventually_add_sum_le (hKKT : IsKKTPoint E f c x lam)
    (hsc : ∀ i ∉ E, c i x = 0 → 0 < lam i)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i ∈ activeSet E c x, DifferentiableAt ℝ (c i) x)
    (hc2 : ∀ i, lam i ≠ 0 → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (hpos : ∀ w ∈ criticalCone E c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w) :
    ∃ μ, 0 ≤ μ ∧ ∀ᶠ y in 𝓝 x, ∀ u : ι → ℝ, y ∈ feasibleSet E (fun i y ↦ c i y - u i) →
      f x + ∑ i, lam i * u i - μ / 2 * ∑ i, u i ^ 2 ≤ f y := by
  classical
  have hx := hKKT.mem_feasibleSet
  set A := activeSet E c x
  set g : ι → H → ℝ := fun i ↦ if i ∈ A then c i else fun _ ↦ 0 with hg_def
  obtain ⟨hL1, hL2⟩ := differentiableAt_fderiv_nlpLagrangian (lam := lam) hf hf' hc2 hc'
  have hD := hKKT.fderiv_nlpLagrangian_eq_zero hf.self_of_nhds fun i hi ↦ (hc2 i hi).self_of_nhds
  have hg0 : ∀ i, g i x = 0 := fun i ↦ by
    by_cases hi : i ∈ A
    · simp only [g, hi, ↓reduceIte]
      exact (mem_activeSet_iff_of_mem_feasibleSet hx).1 hi
    · simp [g, hi]
  have hgd : ∀ i, DifferentiableAt ℝ (g i) x := fun i ↦ by
    by_cases hi : i ∈ A
    · simp only [g, hi, ↓reduceIte]
      exact hc i hi
    · simp only [g, hi, ↓reduceIte]
      exact differentiableAt_const _
  have hposg : ∀ w ≠ 0, (∀ i, ⟪gradient (g i) x, w⟫_ℝ = 0) →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w := by
    intro w hw hgw
    have hA : ∀ i ∈ A, ⟪gradient (c i) x, w⟫_ℝ = 0 := fun i hi ↦ by
      simpa [g, hi] using hgw i
    exact hpos w ⟨⟨fun i hi ↦ hA i (Or.inl hi), fun i _ hci ↦ (hA i (Or.inr hci)).ge⟩,
      fun i _ hci _ ↦ hA i (Or.inr hci)⟩ hw
  obtain ⟨μbar, σ, hσ, hμbar⟩ := exists_forall_add_sq_le_add_sum_sq hL1 hL2 hD hg0 hgd hposg
  set μ := max μbar 0
  have hμ0 : 0 ≤ μ := le_max_right _ _
  have hev := hμbar μ (le_max_left _ _)
  have hact : ∀ᶠ y in 𝓝 x, ∀ i, i ∈ A → i ∉ E → μ * c i y ≤ lam i := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : i ∈ A ∧ i ∉ E
    · have hci : c i x = 0 := (mem_activeSet_iff_of_mem_feasibleSet hx).1 hi.1
      have hl := hsc i hi.2 hci
      have ht : Tendsto (fun y ↦ μ * c i y) (𝓝 x) (𝓝 (μ * c i x)) :=
        (hc i hi.1).continuousAt.tendsto.const_mul μ
      rw [hci, mul_zero] at ht
      filter_upwards [ht.eventually (ge_mem_nhds hl)] with y hy _ _ using hy
    · exact .of_forall fun y h1 h2 ↦ absurd ⟨h1, h2⟩ hi
  refine ⟨μ, hμ0, ?_⟩
  filter_upwards [hev, hact] with y hy hyA u hu
  have hterm : ∀ i, lam i * u i - μ / 2 * u i ^ 2 ≤ lam i * c i y - μ / 2 * g i y ^ 2 := by
    intro i
    by_cases hiA : i ∈ A
    · simp only [g, hiA, ↓reduceIte]
      by_cases hiE : i ∈ E
      · have : c i y = u i := sub_eq_zero.1 (hu.1 i hiE)
        rw [this]
      · have h1 : u i ≤ c i y := sub_nonneg.1 (hu.2 i hiE)
        have h2 := hyA i hiA hiE
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
          mul_nonneg hμ0 (sq_nonneg (c i y - u i))]
    · have hl : lam i = 0 :=
        (mul_eq_zero.1 (hKKT.complementary i)).resolve_right fun h ↦ hiA (Or.inr h)
      simp only [g, hiA, ↓reduceIte, hl, zero_mul]
      nlinarith [mul_nonneg hμ0 (sq_nonneg (u i))]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [hKKT.nlpLagrangian_eq] at hy
  simp only [nlpLagrangian] at hy
  nlinarith [mul_nonneg hσ.le (sq_nonneg ‖y - x‖)]

/-- **Upper estimate for the perturbed problems**: at a KKT point satisfying LICQ, for every
`r > 0` and `ε > 0` and all small perturbations `u` there is a point `p` with `‖p - x‖ ≤ r`,
feasible for the constraints `c i p = u i` (`i ∈ E`), `c i p ≥ u i` (`i ∉ E`), with
`f p ≤ f x + ∑ i, λ i u i + ε ‖u‖`. -/
theorem IsKKTPoint.eventually_exists_le_add_sum (hKKT : IsKKTPoint E f c x lam)
    (hL : LICQAt E c x) (hf : DifferentiableAt ℝ f x)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x) {r : ℝ} (hr : 0 < r) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (0 : ι → ℝ), ∃ p ∈ Metric.closedBall x r ∩ feasibleSet E (fun i y ↦ c i y - u i),
      f p ≤ f x + ∑ i, lam i * u i + ε * ‖u‖ := by
  classical
  have hx := hKKT.mem_feasibleSet
  set A := activeSet E c x
  -- metric regularity of the active constraints
  obtain ⟨K, hK0, hK⟩ := hL.exists_eventually_norm_sub_le hc
  have hGx : (fun i : A ↦ c i x) = 0 :=
    funext fun i ↦ (mem_activeSet_iff_of_mem_feasibleSet hx).1 i.2
  -- the Lagrangian has derivative `0` at `x`
  have hlamA : ∀ i, lam i ≠ 0 → i ∈ A := fun i hi ↦ hKKT.mem_activeSet hi
  have hcl : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (c i) x := fun i hi ↦
    (hc i (hlamA i hi)).differentiableAt
  have hLd : HasFDerivAt (nlpLagrangian f c lam) (0 : H →L[ℝ] ℝ) x :=
    hKKT.fderiv_nlpLagrangian_eq_zero hf hcl ▸
      (hasFDerivAt_nlpLagrangian hf hcl).differentiableAt.hasFDerivAt
  have hε' : 0 < ε / (K + 1) := by positivity
  have hI : ∀ᶠ y in 𝓝 x, ∀ i ∉ A, c i x / 2 < c i y := eventually_all.2 fun i ↦ by
    by_cases hi : i ∈ A
    · exact .of_forall fun _ h ↦ absurd hi h
    · have hpos : 0 < c i x :=
        lt_of_le_of_ne (hx.2 i fun h ↦ hi (Or.inl h)) fun h ↦ hi (Or.inr h.symm)
      filter_upwards [(hcont i hi).eventually (lt_mem_nhds (half_lt_self hpos))] with y hy _
      exact hy
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 ((hLd.isLittleO.def hε').and hI)
  -- conditions on `u`
  have hq : Tendsto (fun u : ι → ℝ ↦ (x, fun i : A ↦ u i)) (𝓝 0) (𝓝 (x, fun i : A ↦ c i x)) := by
    rw [hGx]
    exact tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun i ↦
      ((continuous_apply (i : ι)).tendsto (0 : ι → ℝ)))
  have hsmall : ∀ᶠ u : ι → ℝ in 𝓝 0, K * ‖u‖ < min δ r := by
    have : Tendsto (fun u : ι → ℝ ↦ K * ‖u‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ι → ℝ)).const_mul K
    exact this.eventually (gt_mem_nhds (lt_min hδ hr))
  have hinact : ∀ᶠ u : ι → ℝ in 𝓝 0, ∀ i ∉ A, u i < c i x / 2 := eventually_all.2 fun i ↦ by
    by_cases hi : i ∈ A
    · exact .of_forall fun _ h ↦ absurd hi h
    · have hpos : 0 < c i x :=
        lt_of_le_of_ne (hx.2 i fun h ↦ hi (Or.inl h)) fun h ↦ hi (Or.inr h.symm)
      filter_upwards [((continuous_apply i).tendsto (0 : ι → ℝ)).eventually
        (gt_mem_nhds (half_pos hpos))] with u hu _
      exact hu
  filter_upwards [hq.eventually hK, hsmall, hinact] with u hpu hu hu'
  obtain ⟨p, hpG, hpx⟩ := hpu
  rw [hGx, sub_zero] at hpx
  have hnorm : ‖(fun i : A ↦ u i)‖ ≤ ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦ norm_le_pi_norm u i
  have hpx' : ‖p - x‖ ≤ K * ‖u‖ := hpx.trans (mul_le_mul_of_nonneg_left hnorm hK0)
  have hpd : dist p x < δ := by
    rw [dist_eq_norm]
    linarith [min_le_left δ r]
  obtain ⟨hpL, hpI⟩ := hδb hpd
  have hcp : ∀ i ∈ A, c i p = u i := fun i hi ↦ congrFun hpG ⟨i, hi⟩
  have hpF : p ∈ feasibleSet E (fun i y ↦ c i y - u i) := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · show c i p - u i = 0
      rw [hcp i (Or.inl hi), sub_self]
    · show 0 ≤ c i p - u i
      by_cases hiA : i ∈ A
      · rw [hcp i hiA, sub_self]
      · linarith [hpI i hiA, hu' i hiA]
  refine ⟨p, ⟨Metric.mem_closedBall.2 ?_, hpF⟩, ?_⟩
  · rw [dist_eq_norm]
    linarith [min_le_right δ r]
  have hsum : ∑ i, lam i * c i p = ∑ i, lam i * u i := Finset.sum_congr rfl fun i _ ↦ by
    by_cases hl : lam i = 0
    · simp [hl]
    · rw [hcp i (hlamA i hl)]
  rw [hKKT.nlpLagrangian_eq] at hpL
  simp only [nlpLagrangian, zero_apply, sub_zero, Real.norm_eq_abs] at hpL
  rw [hsum] at hpL
  have h2 : ε / (K + 1) * ‖p - x‖ ≤ ε * ‖u‖ := by
    calc ε / (K + 1) * ‖p - x‖ ≤ ε / (K + 1) * (K * ‖u‖) :=
          mul_le_mul_of_nonneg_left hpx' hε'.le
      _ ≤ ε * ‖u‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg u, mul_nonneg hε.le (norm_nonneg u)]
  linarith [le_abs_self (f p - ∑ i, lam i * u i - f x)]

/-- **Lagrange multipliers as sensitivities** [NW, Section 12.8][NW], a precise version of
[NW, (12.80)][NW]: at a KKT point `(x, λ)` satisfying LICQ, strict complementarity and the
second-order sufficient conditions, the local optimal value `p(u)` of the perturbed problems with
constraints `c i y = u i` (`i ∈ E`), `c i y ≥ u i` (`i ∉ E`), restricted to a small closed ball
around `x`, satisfies `p(0) = f x` and is differentiable at `0` with `∂p/∂u i = λ i`.

Here `f` and the `c i` with `λ i ≠ 0` are twice differentiable at `x`, the active `c i` strictly
differentiable at `x`, and the inactive ones continuous at `x`. Strict complementarity is used
only for the lower estimate `ConvexAnalysis.IsKKTPoint.exists_eventually_add_sum_le`, through the
quadratic growth of `L + (μ / 2) ∑_{i active} c i²`; it is not necessary for the differentiability
of the value (a compactness argument as in the proof of [NW, Theorem 12.6][NW] gives the lower
estimate without it), only for the differentiability of the solution map. -/
theorem IsKKTPoint.exists_hasFDerivAt_nlpLocalValue (hKKT : IsKKTPoint E f c x lam)
    (hL : LICQAt E c x) (hsc : ∀ i ∉ E, c i x = 0 → 0 < lam i)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hc2 : ∀ i, lam i ≠ 0 → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x)
    (hpos : ∀ w ∈ criticalCone E c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, nlpLocalValue E f c x r 0 = f x ∧
      HasFDerivAt (nlpLocalValue E f c x r)
        (∑ i, lam i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) 0 := by
  classical
  obtain ⟨μ, hμ0, hlow⟩ := hKKT.exists_eventually_add_sum_le hsc hf hf'
    (fun i hi ↦ (hc i hi).differentiableAt) hc2 hc' hpos
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hlow
  refine ⟨δ / 2, by positivity, fun r hr ↦ ?_⟩
  have hball : ∀ y ∈ Metric.closedBall x r, dist y x < δ := fun y hy ↦
    lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith [hr.2])
  have hlow' : ∀ u : ι → ℝ,
      ∀ z ∈ f '' (Metric.closedBall x r ∩ feasibleSet E fun i y ↦ c i y - u i),
      f x + ∑ i, lam i * u i - μ / 2 * ∑ i, u i ^ 2 ≤ z := by
    rintro u _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact hδb (hball y hy1) u hy2
  have hV : ∀ ε > 0, ∀ᶠ u in 𝓝 (0 : ι → ℝ),
      f x + ∑ i, lam i * u i - μ / 2 * ∑ i, u i ^ 2 ≤ nlpLocalValue E f c x r u ∧
        nlpLocalValue E f c x r u ≤ f x + ∑ i, lam i * u i + ε * ‖u‖ := by
    intro ε hε
    filter_upwards [hKKT.eventually_exists_le_add_sum hL hf.self_of_nhds hc hcont hr.1 hε]
      with u hu
    obtain ⟨p, hp, hpu⟩ := hu
    exact ⟨le_csInf ⟨f p, mem_image_of_mem f hp⟩ (hlow' u),
      (csInf_le ⟨_, hlow' u⟩ (mem_image_of_mem f hp)).trans hpu⟩
  have hV0 : nlpLocalValue E f c x r 0 = f x := by
    obtain ⟨h1, h2⟩ := (hV 1 one_pos).self_of_nhds
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, sub_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1 h2
    exact le_antisymm h2 h1
  refine ⟨hV0, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsq : ∀ᶠ u : ι → ℝ in 𝓝 0, μ / 2 * ∑ i, u i ^ 2 ≤ ε * ‖u‖ := by
    have hM : 0 < μ / 2 * Fintype.card ι + 1 := by positivity
    have ht : Tendsto (fun u : ι → ℝ ↦ ‖u‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0 : ι → ℝ)
    filter_upwards [ht.eventually (ge_mem_nhds (div_pos hε hM))] with u hu
    have h1 : ∑ i, u i ^ 2 ≤ Fintype.card ι * ‖u‖ ^ 2 := by
      calc ∑ i, u i ^ 2 ≤ ∑ _i : ι, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs, ← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
        _ = _ := by simp
    have h2 : (μ / 2 * Fintype.card ι + 1) * ‖u‖ ≤ ε := by
      rw [le_div_iff₀ hM] at hu
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ μ / 2)
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg u), sq_nonneg ‖u‖]
  filter_upwards [hV ε hε, hsq] with u hu h3
  obtain ⟨h1, h2⟩ := hu
  have hD : (∑ i, lam i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) u =
      ∑ i, lam i * u i := by
    simp
  rw [zero_add, hV0, hD, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **The sensitivity formula** [NW, (12.80)][NW]: under the hypotheses of
`ConvexAnalysis.IsKKTPoint.exists_hasFDerivAt_nlpLocalValue`, relaxing the `i`-th constraint to
`c i y ≥ -ε ‖∇c i x‖` (or `c i y = -ε ‖∇c i x‖`) changes the local optimal value at the rate
`-λ i ‖∇c i x‖`. -/
theorem IsKKTPoint.exists_hasDerivAt_nlpLocalValue_single [DecidableEq ι]
    (hKKT : IsKKTPoint E f c x lam)
    (hL : LICQAt E c x) (hsc : ∀ i ∉ E, c i x = 0 → 0 < lam i)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hc : ∀ i ∈ activeSet E c x, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x)
    (hc2 : ∀ i, lam i ≠ 0 → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (c i) y)
    (hc' : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (fderiv ℝ (c i)) x)
    (hcont : ∀ i ∉ activeSet E c x, ContinuousAt (c i) x)
    (hpos : ∀ w ∈ criticalCone E c x lam, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lam)) x w w) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ i, HasDerivAt
      (fun ε : ℝ ↦ nlpLocalValue E f c x r (ε • (Pi.single i (-‖gradient (c i) x‖) : ι → ℝ)))
      (-(lam i * ‖gradient (c i) x‖)) 0 := by
  classical
  obtain ⟨r₀, hr₀, h⟩ := hKKT.exists_hasFDerivAt_nlpLocalValue hL hsc hf hf' hc hc2 hc' hcont hpos
  refine ⟨r₀, hr₀, fun r hr i ↦ ?_⟩
  have hg : HasDerivAt (fun ε : ℝ ↦ ε • (Pi.single i (-‖gradient (c i) x‖) : ι → ℝ))
      (Pi.single i (-‖gradient (c i) x‖)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (-‖gradient (c i) x‖) : ι → ℝ)
  convert (h r hr).2.comp_hasDerivAt_of_eq 0 hg (by simp) using 1
  · rfl
  · simp [Pi.single_apply]

end Sensitivity

section Duality

variable {H : Type*} {ι : Type*} [Fintype ι] {E : Set ι} {f : H → ℝ} {c : ι → H → ℝ}

/-- The **Lagrangian dual function** `q λ = inf_x L(x, λ)` [NW, (12.82)][NW], with values in
`EReal` (`q λ = ⊥` when the Lagrangian is unbounded below). -/
noncomputable def nlpDual (f : H → ℝ) (c : ι → H → ℝ) (lam : ι → ℝ) : EReal :=
  ⨅ y, (nlpLagrangian f c lam y : EReal)

/-- `q λ ≤ L(y, λ)` for every `y`. -/
theorem nlpDual_le (lam : ι → ℝ) (y : H) : nlpDual f c lam ≤ nlpLagrangian f c lam y :=
  iInf_le (fun y ↦ (nlpLagrangian f c lam y : EReal)) y

/-- `ConvexAnalysis.nlpDual` is the dual function `ConvexAnalysis.dualFunction` of the constraints
`-c i y ≤ 0` on the whole space. -/
theorem nlpDual_eq_dualFunction (lam : ι → ℝ) :
    nlpDual f c lam = dualFunction f (fun i y ↦ -c i y) univ lam := by
  simp [nlpDual, dualFunction, nlpLagrangian, sub_eq_add_neg]

/-- **The dual function is concave** [NW, Theorem 12.10][NW]: `-q` is convex as an extended real
valued function on `ι → ℝ`. -/
theorem convexFun_neg_nlpDual : ConvexFun fun lam : ι → ℝ ↦ -nlpDual f c lam := by
  convert (convexFun_neg_dualFunction f (fun i y ↦ -c i y) univ) using 2 with lam
  rw [nlpDual_eq_dualFunction]

/-- **The domain of the dual function is convex** [NW, Theorem 12.10][NW]: the set
`D = {λ | q λ > -∞}` is convex. -/
theorem convex_setOf_bot_lt_nlpDual : Convex ℝ {lam : ι → ℝ | ⊥ < nlpDual f c lam} := by
  convert (convexFun_neg_nlpDual (f := f) (c := c)).convex_effectiveDomain using 1
  ext lam
  simp [effectiveDomain, EReal.neg_lt_comm (a := nlpDual f c lam) (b := ⊤)]

/-- **Weak duality** [NW, Theorem 12.11][NW]: `q λ ≤ f y` for every feasible `y` and every `λ`
with `λ i ≥ 0` for `i ∉ E`. NW state it for inequality constraints only. -/
theorem nlpDual_le_of_mem_feasibleSet {lam : ι → ℝ} (hlam : ∀ i ∉ E, 0 ≤ lam i) {y : H}
    (hy : y ∈ feasibleSet E c) : nlpDual f c lam ≤ f y :=
  (nlpDual_le lam y).trans (EReal.coe_le_coe_iff.2 (nlpLagrangian_le_of_mem_feasibleSet hlam hy))

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a convex function, a point with gradient `0` is a global minimizer. -/
theorem ConvexOn.isMinOn_of_hasGradientAt_eq_zero {φ : H → ℝ} (hφ : ConvexOn ℝ univ φ) {x : H}
    (h : HasGradientAt φ 0 x) : IsMinOn φ univ x :=
  isMinOn_iff.2 fun y _ ↦ by
    simpa using ConvexOn.add_hasGradientAt_le hφ (mem_univ x) (mem_univ y) h

omit [CompleteSpace H] in
/-- The Lagrangian of convex `f`, concave inequality constraints and `λ ≥ 0` is convex. For
equality constraints `c i` affine is needed instead; this case is covered by stating convexity of
the Lagrangian as a hypothesis in the theorems below. -/
theorem convexOn_nlpLagrangian (hf : ConvexOn ℝ univ f) (hc : ∀ i, ConcaveOn ℝ univ (c i))
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) : ConvexOn ℝ univ (nlpLagrangian f c lam) := by
  have h := ConvexOn.add_sum_mul hf (fun i ↦ (hc i).neg) hlam
  convert h using 1
  funext y
  simp [nlpLagrangian, sub_eq_add_neg, ← Finset.sum_neg_distrib]

/-- At a KKT point the Lagrangian has gradient `0`. -/
theorem IsKKTPoint.hasGradientAt_nlpLagrangian {x : H} {lam : ι → ℝ}
    (hKKT : IsKKTPoint E f c x lam) (hf : DifferentiableAt ℝ f x)
    (hc : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (c i) x) :
    HasGradientAt (nlpLagrangian f c lam) 0 x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  exact hKKT.fderiv_nlpLagrangian_eq_zero hf hc ▸
    (hasFDerivAt_nlpLagrangian hf hc).differentiableAt.hasFDerivAt

/-- **KKT multipliers solve the dual problem** [NW, Theorem 12.12][NW]: if `(x̄, λ̄)` is a KKT
point and `L(·, λ̄)` is convex (for instance `f` convex, the `c i` concave for `i ∉ E` and affine
for `i ∈ E`), then `q λ̄ = f x̄` and `λ̄` maximizes `q` over `{λ | λ i ≥ 0 for i ∉ E}`. NW assume
moreover that `x̄` is a solution; this follows from the other hypotheses. -/
theorem IsKKTPoint.nlpDual_eq {x : H} {lam : ι → ℝ} (hKKT : IsKKTPoint E f c x lam)
    (hconv : ConvexOn ℝ univ (nlpLagrangian f c lam)) (hf : DifferentiableAt ℝ f x)
    (hc : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (c i) x) :
    nlpDual f c lam = f x ∧
      ∀ lam' : ι → ℝ, (∀ i ∉ E, 0 ≤ lam' i) → nlpDual f c lam' ≤ nlpDual f c lam := by
  have hmin := isMinOn_iff.1
    (ConvexOn.isMinOn_of_hasGradientAt_eq_zero hconv (hKKT.hasGradientAt_nlpLagrangian hf hc))
  have heq : nlpDual f c lam = f x := by
    refine le_antisymm ((nlpDual_le lam x).trans_eq (by rw [hKKT.nlpLagrangian_eq])) ?_
    refine le_iInf fun y ↦ EReal.coe_le_coe_iff.2 ?_
    rw [← hKKT.nlpLagrangian_eq]
    exact hmin y (mem_univ y)
  exact ⟨heq, fun lam' hlam' ↦ heq ▸ nlpDual_le_of_mem_feasibleSet hlam' hKKT.mem_feasibleSet⟩

omit [CompleteSpace H] in
/-- **Recovering the primal solution from the dual** [NW, Theorem 12.13][NW], in a general form:
if `x̄` is feasible, `λ̂ i ≥ 0` for `i ∉ E`, there is no duality gap, `f x̄ ≤ q λ̂`, and
`L(·, λ̂)` is strictly convex with minimizer `x̂`, then `x̄ = x̂` and `f x̄ = L(x̂, λ̂)`. -/
theorem eq_of_isMinOn_nlpLagrangian {xbar xhat : H} {lamhat : ι → ℝ}
    (hxbar : xbar ∈ feasibleSet E c) (hlam : ∀ i ∉ E, 0 ≤ lamhat i)
    (hgap : (f xbar : EReal) ≤ nlpDual f c lamhat)
    (hstrict : StrictConvexOn ℝ univ (nlpLagrangian f c lamhat))
    (hmin : IsMinOn (nlpLagrangian f c lamhat) univ xhat) :
    xbar = xhat ∧ f xbar = nlpLagrangian f c lamhat xhat := by
  have h0 : f xbar ≤ nlpLagrangian f c lamhat xhat :=
    EReal.coe_le_coe_iff.1 (hgap.trans (nlpDual_le lamhat xhat))
  have h1 : nlpLagrangian f c lamhat xbar ≤ nlpLagrangian f c lamhat xhat :=
    (nlpLagrangian_le_of_mem_feasibleSet hlam hxbar).trans h0
  have heq : xbar = xhat := by
    by_contra hne
    have h2 := hstrict.2 (mem_univ xbar) (mem_univ xhat) hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h3 := isMinOn_iff.1 hmin ((1 / 2 : ℝ) • xbar + (1 / 2 : ℝ) • xhat) (mem_univ _)
    simp only [smul_eq_mul] at h2
    linarith
  refine ⟨heq, le_antisymm h0 ?_⟩
  rw [← heq]
  exact nlpLagrangian_le_of_mem_feasibleSet hlam hxbar

/-- **Recovering the primal solution from the dual** [NW, Theorem 12.13][NW], NW's form: if
`(x̄, λ̄)` is a KKT point with `L(·, λ̄)` convex, `λ̂` solves the dual problem (it suffices that
`q λ̄ ≤ q λ̂`), and `L(·, λ̂)` is strictly convex with minimizer `x̂`, then `x̄ = x̂` and
`f x̄ = L(x̂, λ̂)`. NW assume moreover that `x̄` is a solution at which LICQ holds; this only serves
to produce `λ̄`. -/
theorem IsKKTPoint.eq_of_isMinOn_nlpLagrangian {xbar xhat : H} {lambar lamhat : ι → ℝ}
    (hKKT : IsKKTPoint E f c xbar lambar) (hconv : ConvexOn ℝ univ (nlpLagrangian f c lambar))
    (hf : DifferentiableAt ℝ f xbar) (hc : ∀ i, lambar i ≠ 0 → DifferentiableAt ℝ (c i) xbar)
    (hlam : ∀ i ∉ E, 0 ≤ lamhat i) (hdual : nlpDual f c lambar ≤ nlpDual f c lamhat)
    (hstrict : StrictConvexOn ℝ univ (nlpLagrangian f c lamhat))
    (hmin : IsMinOn (nlpLagrangian f c lamhat) univ xhat) :
    xbar = xhat ∧ f xbar = nlpLagrangian f c lamhat xhat :=
  ConvexAnalysis.eq_of_isMinOn_nlpLagrangian hKKT.mem_feasibleSet hlam
    ((hKKT.nlpDual_eq hconv hf hc).1 ▸ hdual) hstrict hmin

/-- **The primal solution is unique** [NW, Theorem 12.13][NW]: under the hypotheses of
`ConvexAnalysis.IsKKTPoint.eq_of_isMinOn_nlpLagrangian`, every feasible `y` with `f y ≤ f x̄`, in
particular every solution, is `x̂`. -/
theorem IsKKTPoint.eq_of_le_of_isMinOn_nlpLagrangian {xbar xhat y : H} {lambar lamhat : ι → ℝ}
    (hKKT : IsKKTPoint E f c xbar lambar) (hconv : ConvexOn ℝ univ (nlpLagrangian f c lambar))
    (hf : DifferentiableAt ℝ f xbar) (hc : ∀ i, lambar i ≠ 0 → DifferentiableAt ℝ (c i) xbar)
    (hlam : ∀ i ∉ E, 0 ≤ lamhat i) (hdual : nlpDual f c lambar ≤ nlpDual f c lamhat)
    (hstrict : StrictConvexOn ℝ univ (nlpLagrangian f c lamhat))
    (hmin : IsMinOn (nlpLagrangian f c lamhat) univ xhat) (hy : y ∈ feasibleSet E c)
    (hfy : f y ≤ f xbar) : y = xhat := by
  have hgap : (f y : EReal) ≤ nlpDual f c lamhat :=
    (EReal.coe_le_coe_iff.2 hfy).trans ((hKKT.nlpDual_eq hconv hf hc).1 ▸ hdual)
  exact (ConvexAnalysis.eq_of_isMinOn_nlpLagrangian hy hlam hgap hstrict hmin).1

/-- The feasible set of the **Wolfe dual** `max L(x, λ)` subject to `∇ₓL(x, λ) = 0` and `λ i ≥ 0`
for `i ∉ E` [NW, (12.88)][NW] (NW: inequality constraints only, `λ ≥ 0`; the multipliers of
equality constraints are free). -/
def wolfeDualFeasibleSet (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) : Set (H × (ι → ℝ)) :=
  {p | HasGradientAt (nlpLagrangian f c p.2) 0 p.1 ∧ ∀ i ∉ E, 0 ≤ p.2 i}

/-- **KKT points solve the Wolfe dual** [NW, Theorem 12.14][NW]: if `(x̄, λ̄)` is a KKT point and
`L(·, λ)` is convex for every `λ` with `λ i ≥ 0` for `i ∉ E`, then `(x̄, λ̄)` lies in the feasible
set of the Wolfe dual and maximizes `L` over it. NW assume that `x̄` is a solution satisfying LICQ,
which gives the KKT point by [NW, Theorem 12.1][NW], and that `f` and `-c i` are convex and
continuously differentiable. -/
theorem IsKKTPoint.isMaxOn_wolfeDualFeasibleSet {x : H} {lam : ι → ℝ}
    (hKKT : IsKKTPoint E f c x lam)
    (hconv : ∀ lam' : ι → ℝ, (∀ i ∉ E, 0 ≤ lam' i) → ConvexOn ℝ univ (nlpLagrangian f c lam'))
    (hf : DifferentiableAt ℝ f x) (hc : ∀ i, lam i ≠ 0 → DifferentiableAt ℝ (c i) x) :
    (x, lam) ∈ wolfeDualFeasibleSet E f c ∧
      IsMaxOn (fun p : H × (ι → ℝ) ↦ nlpLagrangian f c p.2 p.1) (wolfeDualFeasibleSet E f c)
        (x, lam) := by
  refine ⟨⟨hKKT.hasGradientAt_nlpLagrangian hf hc, hKKT.nonneg⟩, isMaxOn_iff.2 ?_⟩
  rintro ⟨y, lam'⟩ ⟨hy, hlam'⟩
  show nlpLagrangian f c lam' y ≤ nlpLagrangian f c lam x
  rw [hKKT.nlpLagrangian_eq]
  exact (isMinOn_iff.1 (ConvexOn.isMinOn_of_hasGradientAt_eq_zero (hconv lam' hlam') hy) x
    (mem_univ x)).trans (nlpLagrangian_le_of_mem_feasibleSet hlam' hKKT.mem_feasibleSet)

end Duality

end ConvexAnalysis
