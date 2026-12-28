/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ConvexAlternative
public import ConvexAnalysis.FiniteSum
public import ConvexAnalysis.Gradient
public import Mathlib.Order.SaddlePoint

/-!
# Lagrange multipliers, the KKT conditions and Lagrangian duality

We consider the convex program

  minimize `f₀ x` subject to `g i x ≤ 0` for `i : ι` (finitely many) and `A x = b`,

with convex `f₀, g i : H → ℝ` on a Hilbert space `H`, a bounded linear map `A : H → K` into a
finite-dimensional space `K`, and `b : K`; its Lagrangian is
`lagrangian f₀ g A b μ ν y = f₀ y + ∑ μ i g i y + ⟪A y - b, ν⟫`. This file proves the existence of
Lagrange multipliers under Slater's condition, the KKT conditions, and weak duality.

## Main statements

* `ConvexAnalysis.exists_lagrangeMultipliers_of_le`: under Slater's condition (a point `z` of a
  convex set `C` with `g i z < 0` for all `i`), every lower bound `p` of `f₀` on `{y ∈ C | g y ≤ 0}`
  is a lower bound of `f₀ + ∑ μ i g i` on `C` for some `μ ≥ 0`; no minimizer, no topology and no
  continuity are needed. `ConvexAnalysis.exists_lagrangeMultipliers` adds complementary slackness at
  a minimizer, and `ConvexAnalysis.exists_dual_eq_primal` is the resulting zero duality gap with
  dual attainment, with no lower bound needed.
  `ConvexAnalysis.exists_neg_mem_subdifferential_valueFunction`: sensitivity, `-μ` is a subgradient
  at `0` of the value function of the perturbed problems `g i y ≤ u i`.
* `ConvexAnalysis.exists_fritzJohnMultipliers_of_le`,
  `ConvexAnalysis.exists_fritzJohn_of_isMinOn_of_convex`: **Fritz John conditions**, without
  Slater's condition and with a multiplier `l ≥ 0` of the objective, which can be `0`;
  `ConvexAnalysis.isMinOn_iff_isMinOn_iSup_option`: the solutions are the minimizers of the maximum
  of `f₀ - p` and the `g i`, where `p` is the infimum of the problem. For Lipschitz data without
  convexity see `ClarkeMultiplierRule.lean`.
* `ConvexAnalysis.exists_kkt_of_isMinOn_of_convex`: **KKT conditions are necessary** under
  Slater's condition with an abstract convex constraint set `C` (compare
  [BC, Proposition 27.21][BC]): there are `μ ≥ 0`, subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` and
  `w ∈ N_C x` with `u₀ + ∑ μ i • u i + w = 0` and `μ i g i x = 0`.
* `ConvexAnalysis.isMinOn_of_kkt`: **KKT conditions are sufficient**, for any functions;
  `ConvexAnalysis.isMinOn_of_kkt_of_forall_le` without equality constraints, and
  `ConvexAnalysis.isMinOn_of_kkt_of_hasGradientAt` with gradients of convex functions.
* `ConvexAnalysis.ConvexOn.add_sum_mul`: `f₀ + ∑ μ i g i` is convex for `μ ≥ 0`;
  `ConvexAnalysis.mem_subdifferential_add_sum_mul_iff`: its subgradients are the sums
  `u₀ + ∑ μ i • u i` of subgradients, with no continuity of `f₀`.
* `ConvexAnalysis.lagrangian_le`: weak duality.

Strong Lagrangian duality for `A y = b`, `g i y ≤ 0` with dual attainment without a primal minimizer
(`ConvexAnalysis.exists_le_lagrangian_of_le`, `ConvexAnalysis.exists_iInf_lagrangian_eq`), the
saddle point of the Lagrangian at a minimizer
(`ConvexAnalysis.exists_isMinOn_lagrangian_of_isMinOn`, `ConvexAnalysis.isSaddlePointOn_lagrangian`)
and the necessary KKT conditions with `A† ν` (`ConvexAnalysis.exists_kkt_of_isMinOn`,
`ConvexAnalysis.isMinOn_iff_exists_kkt`, `ConvexAnalysis.exists_kkt_of_isMinOn_of_hasGradientAt`,
`ConvexAnalysis.exists_kkt_euclidean`) need no continuity of `f₀`. They are in
`PolyhedralDuality.lean`, as cases of duality under the refined Slater condition.

## Implementation notes

The multipliers come from a theorem of the alternative (`ConvexAlternative.lean`) for the convex
functions `f₀ - p` and `g i`, which cannot all be negative at a point of `C`; Slater's condition
makes the multiplier of `f₀` positive. The KKT conditions follow from the optimality condition
for the Lagrangian on the constraint set and the sum rule for its continuous summands.

Completeness of `H` is needed for the KKT conditions: on the finitely supported sequences with the
`ℓ²` norm and `a = (1 / n) ∉ H`, minimizing `-⟪a, y⟫` subject to `⟪a, y⟫ ≤ 1` has the minimizer
`e₁` and the Slater point `0`, but `∂f₀ = ∅`. Continuity of every `g i` is needed for the stated
form, which asks for subgradients also of inactive constraints. For equality constraints, some
condition on `A` such as a finite-dimensional `K` is needed (`A = diag (1 / n)` on `ℓ²`).

*Other libraries* (statements read, nothing adapted). ReasBook (`optpku/ReasBook`, branch `v4.30.0`
at 27b1884) has the results of Beck for constraints `g i ≤ 0` without a set `C`, in the folder of
[Beck][Beck], `Chap03`, under numbers other than those of the book: `Lemma_3_5.lean` has [Beck,
Lemma 3.76][Beck] for functions on any type, if the infimum is attained; `Theorem_3_36.lean` has
[Beck, Theorem 3.77][Beck] and `Theorem_3_37.lean` the KKT conditions under Slater's condition, both
in finite-dimensional normed spaces with functionals. Here `C` is a convex set, the infimum in the
lemma need not be attained, and the Fritz John and KKT conditions hold in any Hilbert space, for
continuous functions. LMLExplore (`LeanMachineLearning/LMLExplore`, commit fcf5ddb,
`LagrangeDuality.lean`) has Fritz John multipliers and duality under Slater's condition for jointly
convex-like functions on any set, without a linear structure, which is more general than
`ConvexAnalysis.exists_fritzJohnMultipliers_of_le` and
`ConvexAnalysis.exists_lagrangeMultipliers_of_le`; it has no subgradients.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 19 and 27.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Section 3.7.
* [S. Boyd, L. Vandenberghe, *Convex Optimization*][BV], Cambridge University Press, 2004, Chapter
  5.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 28
  (Corollary 28.2.1, Theorem 28.3, Corollary 28.3.1) and Theorem 29.1.

## Tags

KKT conditions, Karush–Kuhn–Tucker conditions, Fritz John conditions, Lagrange
multipliers, Slater's condition, Lagrangian duality, weak duality, sensitivity, convex program
-/

@[expose] public section

open Set
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

section Multipliers

variable {ι : Type*} [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Fritz John multipliers for convex data**: if `p` is a lower bound of the convex `f₀` on
`{y ∈ C | ∀ i, g i y ≤ 0}` for convex `g i` and a nonempty convex set `C`, then there are `l ≥ 0`
and `μ ≥ 0` with `l + ∑ μ i = 1` and `l p ≤ l f₀ y + ∑ μ i g i y` for all `y ∈ C`. There is no
constraint qualification, and `l = 0` is possible; `E` is any real vector space. Under Slater's
condition `l > 0`, see `ConvexAnalysis.exists_lagrangeMultipliers_of_le`. -/
theorem exists_fritzJohnMultipliers_of_le {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E}
    (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i)) (hC : C.Nonempty)
    {p : ℝ} (hp : ∀ y ∈ C, (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ (l : ℝ) (μ : ι → ℝ), 0 ≤ l ∧ (∀ i, 0 ≤ μ i) ∧ l + ∑ i, μ i = 1 ∧
      ∀ y ∈ C, l * p ≤ l * f₀ y + ∑ i, μ i * g i y := by
  obtain ⟨w, hw, hw1, h⟩ := ConvexOn.exists_weights_of_forall_exists_nonneg
    (φ := fun i : Option ι ↦ i.elim (fun y ↦ f₀ y - p) g)
    (Option.rec (hf₀.sub (concaveOn_const p hf₀.1)) hg) hC fun y hy ↦ by
      by_contra! hneg
      exact (hp y hy fun i ↦ (hneg (some i)).le).not_gt (sub_neg.1 (hneg none))
  rw [Fintype.sum_option] at hw1
  refine ⟨w none, fun i ↦ w (some i), hw none, fun i ↦ hw (some i), hw1, fun y hy ↦ ?_⟩
  have := h y hy
  rw [Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some] at this
  linarith

omit [AddCommGroup E] [Module ℝ E] in
/-- **A constrained problem as an unconstrained minimax problem**, more general than
[Beck, Lemma 3.76][Beck]: if `p` is the infimum of `f₀` on `{y ∈ C | ∀ i, g i y ≤ 0}`, then the
solutions of the problem are the minimizers over `C` of the maximum of `f₀ - p` and the `g i`. In
Beck `C` is the whole space and the infimum is attained; no structure on `E` is used. -/
theorem isMinOn_iff_isMinOn_iSup_option {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E} {p : ℝ}
    (hp : IsGLB (f₀ '' {y ∈ C | ∀ i, g i y ≤ 0}) p) {x : E} :
    ((∀ i, g i x ≤ 0) ∧ IsMinOn f₀ {y ∈ C | ∀ i, g i y ≤ 0} x) ↔
      IsMinOn (fun y ↦ ⨆ i : Option ι, i.elim (f₀ y - p) (g · y)) C x := by
  set F : E → ℝ := fun y ↦ ⨆ i : Option ι, i.elim (f₀ y - p) (g · y)
  have hF : ∀ y t, F y ≤ t ↔ f₀ y - p ≤ t ∧ ∀ i, g i y ≤ t := fun y t ↦ by
    simp [F, ciSup_le_iff (finite_range _).bddAbove, Option.forall]
  have hF0 : ∀ y ∈ C, 0 ≤ F y := fun y hy ↦ by
    by_contra! hneg
    obtain ⟨h1, h2⟩ := (hF y _).1 le_rfl
    have := hp.1 ⟨y, ⟨hy, fun i ↦ (h2 i).trans hneg.le⟩, rfl⟩
    linarith
  constructor
  · rintro ⟨hgx, hmin⟩ y hy
    have h1 : f₀ x ≤ p := hp.2 (forall_mem_image.2 fun z hz ↦ hmin hz)
    exact ((hF x 0).2 ⟨sub_nonpos.2 h1, hgx⟩).trans (hF0 y hy)
  · intro hmin
    have h1 : F x ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, -, hlt⟩ := hp.exists_between (lt_add_of_pos_right p hε)
      exact (hmin hy.1).trans
        ((hF y _).2 ⟨by linarith, fun i ↦ (hy.2 i).trans (by linarith)⟩)
    obtain ⟨h2, h3⟩ := (hF x 0).1 h1
    exact ⟨h3, fun y hy ↦ (sub_nonpos.1 h2).trans (hp.1 ⟨y, hy, rfl⟩)⟩

/-- **Lagrange multipliers under Slater's condition** [R, Corollary 28.2.1][R], [BV, Chapter 5][BV]:
if `p` is a lower bound of the convex `f₀` on `{y ∈ C | ∀ i, g i y ≤ 0}` for convex `g i` and a
convex set `C` that contains a point `z` with `g i z < 0` for all `i`, then there are `μ ≥ 0` with
`p ≤ f₀ y + ∑ μ i g i y` for all `y ∈ C`. No minimizer is needed, and `E` is any real vector space
(Rockafellar: `ℝⁿ` and `p` the infimum). -/
theorem exists_lagrangeMultipliers_of_le {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E}
    (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0)
    {p : ℝ} (hp : ∀ y ∈ C, (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ ∀ y ∈ C, p ≤ f₀ y + ∑ i, μ i * g i y := by
  obtain ⟨z, hzC, hzg⟩ := hslater
  obtain ⟨l, μ, hl, hμ, hsum, h⟩ := exists_fritzJohnMultipliers_of_le hf₀ hg ⟨z, hzC⟩ hp
  -- for `l = 0` the inequality fails at the Slater point
  have hl0 : 0 < l := by
    refine hl.lt_of_ne' fun h0 ↦ ?_
    rw [h0, zero_add] at hsum
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have h1 := h z hzC
    rw [h0, zero_mul, zero_mul, zero_add] at h1
    exact h1.not_gt (Finset.sum_neg' (fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hμ j) (hzg j).le)
      ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg ((hμ i).lt_of_ne' hi) (hzg i)⟩)
  refine ⟨fun i ↦ μ i / l, fun i ↦ div_nonneg (hμ i) hl, fun y hy ↦ ?_⟩
  have h1 := h y hy
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [← sub_le_iff_le_add', le_div_iff₀ hl0]
  linarith

/-- **Lagrange multipliers at a minimizer**: under Slater's condition, a minimizer `x` of `f₀` on
`{y ∈ C | ∀ i, g i y ≤ 0}` has multipliers `μ ≥ 0` with `f₀ x ≤ f₀ y + ∑ μ i g i y` for all
`y ∈ C` and complementary slackness `μ i g i x = 0`. -/
theorem exists_lagrangeMultipliers {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E}
    (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0)
    {x : E} (hxC : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y ∈ C | ∀ i, g i y ≤ 0} x) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      ∀ y ∈ C, f₀ x ≤ f₀ y + ∑ i, μ i * g i y := by
  obtain ⟨μ, hμ, key⟩ := exists_lagrangeMultipliers_of_le hf₀ hg hslater
    (fun y hy hgy ↦ hx ⟨hy, hgy⟩)
  refine ⟨μ, hμ, ?_, key⟩
  have hterm : ∀ i, μ i * g i x ≤ 0 := fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgx i)
  have hs : ∑ i, μ i * g i x = 0 :=
    le_antisymm (Finset.sum_nonpos fun i _ ↦ hterm i) (by linarith [key x hxC])
  exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hterm i).1 hs i (Finset.mem_univ i)

omit [AddCommGroup E] [Module ℝ E] in
/-- On a set `S` on which `f` is bounded below, the infimum of `f` in `EReal` is the real
infimum. -/
private theorem iInf_coe_eq_sInf_image {f : E → ℝ} {S : Set E} (hS : S.Nonempty)
    (hbdd : BddBelow (f '' S)) : ⨅ y ∈ S, ((f y : ℝ) : EReal) = ((sInf (f '' S) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.2 (csInf_le hbdd ⟨y, hy, rfl⟩))
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ :=
    exists_lt_of_csInf_lt (hS.image f) (EReal.coe_lt_coe_iff.1 hr)
  exact (iInf₂_le y hy).trans (EReal.coe_le_coe_iff.2 hy'.le)

/-- **Zero duality gap with dual attainment** for inequality constraints under Slater's condition
[BV, Chapter 5][BV]: there are `μ ≥ 0` with `⨅ y ∈ C, f₀ y + ∑ μ i g i y = ⨅ feasible f₀` in
`EReal`, where the feasible set is `{y ∈ C | ∀ i, g i y ≤ 0}`. No primal minimizer and no lower
bound are needed: if `f₀` is unbounded below on the feasible set, both sides are `⊥` (with
`μ = 0`). By weak duality, `μ` solves the dual problem. -/
theorem exists_dual_eq_primal {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E}
    (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧
      ⨅ y ∈ C, ((f₀ y + ∑ i, μ i * g i y : ℝ) : EReal) =
        ⨅ y ∈ {y ∈ C | ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) := by
  obtain ⟨z, hzC, hzg⟩ := hslater
  -- weak duality
  have hweak : ∀ μ : ι → ℝ, (∀ i, 0 ≤ μ i) → ⨅ y ∈ C, ((f₀ y + ∑ i, μ i * g i y : ℝ) : EReal) ≤
      ⨅ y ∈ {y ∈ C | ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) := fun μ hμ ↦
    le_iInf₂ fun y hy ↦ (iInf₂_le y hy.1).trans <| by
      have : ∑ i, μ i * g i y ≤ 0 := Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hμ i) (hy.2 i)
      exact_mod_cast (by linarith : f₀ y + ∑ i, μ i * g i y ≤ f₀ y)
  by_cases hbdd : BddBelow (f₀ '' {y ∈ C | ∀ i, g i y ≤ 0})
  · set p := sInf (f₀ '' {y ∈ C | ∀ i, g i y ≤ 0})
    have hp : ∀ y ∈ C, (∀ i, g i y ≤ 0) → p ≤ f₀ y := fun y hy hgy ↦
      csInf_le hbdd ⟨y, ⟨hy, hgy⟩, rfl⟩
    obtain ⟨μ, hμ, key⟩ := exists_lagrangeMultipliers_of_le hf₀ hg ⟨z, hzC, hzg⟩ hp
    refine ⟨μ, hμ, le_antisymm (hweak μ hμ) ?_⟩
    -- strong duality: both sides are `≥ p`, and the primal infimum is `p`
    rw [iInf_coe_eq_sInf_image (S := {y ∈ C | ∀ i, g i y ≤ 0}) ⟨z, hzC, fun i ↦ (hzg i).le⟩ hbdd]
    exact le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.2 (key y hy)
  · -- the primal value is `⊥`
    refine ⟨0, fun _ ↦ le_rfl, le_antisymm (hweak 0 fun _ ↦ le_rfl) ?_⟩
    have : ⨅ y ∈ {y ∈ C | ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) = ⊥ := by
      refine (EReal.eq_bot_iff_forall_lt _).2 fun r ↦ ?_
      obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := not_bddBelow_iff.1 hbdd r
      exact (iInf₂_le y hy).trans_lt (EReal.coe_lt_coe_iff.2 hlt)
    rw [this]
    exact bot_le

/-- **Sensitivity: multipliers as subgradients of the value function** [BV, Chapter 5][BV],
[R, Theorem 29.1][R] (see also the remarks in [R, Section 28][R]): under
Slater's condition, if `f₀` is bounded below on the feasible set `{y ∈ C | ∀ i, g i y ≤ 0}`, there
is `μ ≥ 0` such that `-μ` is a subgradient at `0` of the value function
`v u = inf {f₀ y | y ∈ C, ∀ i, g i y ≤ u i}` of the perturbed problems, that is,
`v 0 - ∑ μ i u i ≤ v u` for every `u`. At `u = (g i y)_i` this is `v 0 ≤ f₀ y + ∑ μ i g i y` for
`y ∈ C`, so `μ` is a Lagrange multiplier vector. -/
theorem exists_neg_mem_subdifferential_valueFunction {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E}
    (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0)
    (hbdd : BddBelow (f₀ '' {y ∈ C | ∀ i, g i y ≤ 0})) :
    ∃ μ : EuclideanSpace ℝ ι, (∀ i, 0 ≤ μ i) ∧
      -μ ∈ subdifferential (fun u : EuclideanSpace ℝ ι ↦
        ⨅ y ∈ {y ∈ C | ∀ i, g i y ≤ u i}, ((f₀ y : ℝ) : EReal)) 0 := by
  obtain ⟨z, hzC, hzg⟩ := hslater
  set p := sInf (f₀ '' {y ∈ C | ∀ i, g i y ≤ 0})
  have hp : ∀ y ∈ C, (∀ i, g i y ≤ 0) → p ≤ f₀ y := fun y hy hgy ↦
    csInf_le hbdd ⟨y, ⟨hy, hgy⟩, rfl⟩
  obtain ⟨μ, hμ, key⟩ := exists_lagrangeMultipliers_of_le hf₀ hg ⟨z, hzC, hzg⟩ hp
  set v : EuclideanSpace ℝ ι → EReal := fun u ↦
    ⨅ y ∈ {y ∈ C | ∀ i, g i y ≤ u i}, ((f₀ y : ℝ) : EReal)
  have hv0 : v 0 = p := by
    simp only [v, PiLp.zero_apply]
    exact iInf_coe_eq_sInf_image (S := {y ∈ C | ∀ i, g i y ≤ 0}) ⟨z, hzC, fun i ↦ (hzg i).le⟩ hbdd
  refine ⟨WithLp.toLp 2 μ, hμ, ?_⟩
  rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe hv0]
  intro u
  refine le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.2 ?_
  have h1 := key y hy.1
  have h2 : ∑ i, μ i * g i y ≤ ∑ i, μ i * u i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy.2 i) (hμ i)
  have h3 : ⟪u - 0, -WithLp.toLp 2 μ⟫_ℝ = -∑ i, μ i * u i := by
    simp [PiLp.inner_apply]
  rw [h3]
  linarith

/-- For `μ ≥ 0`, the Lagrangian `f₀ + ∑ μ i g i` of convex inequality constraints is convex. -/
theorem ConvexOn.add_sum_mul {f₀ : E → ℝ} {g : ι → E → ℝ} {s : Set E} (hf₀ : ConvexOn ℝ s f₀)
    (hg : ∀ i, ConvexOn ℝ s (g i)) {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    ConvexOn ℝ s fun y ↦ f₀ y + ∑ i, μ i * g i y :=
  hf₀.add (convexOn_finsetSum hf₀.1 fun i _ ↦ (hg i).smul (hμ i))

end Multipliers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι] {f₀ : H → ℝ} {g : ι → H → ℝ}

/-- The **Lagrangian** `L(y, μ, ν) = f₀ y + ∑ μ i g i y + ⟪A y - b, ν⟫` of the convex program. -/
noncomputable def lagrangian (f₀ : H → ℝ) (g : ι → H → ℝ) (A : H →L[ℝ] K) (b : K) (μ : ι → ℝ)
    (ν : K) (y : H) : ℝ :=
  f₀ y + ∑ i, μ i * g i y + ⟪A y - b, ν⟫_ℝ

omit [CompleteSpace H] [CompleteSpace K] in
/-- **Weak Lagrangian duality**: for `μ ≥ 0`, the Lagrangian is at most `f₀` on the feasible
set. -/
theorem lagrangian_le (f₀ : H → ℝ) (g : ι → H → ℝ) (A : H →L[ℝ] K) (b : K) (μ : ι → ℝ) (ν : K)
    (hμ : ∀ i, 0 ≤ μ i) {y : H} (hAy : A y = b) (hgy : ∀ i, g i y ≤ 0) :
    lagrangian f₀ g A b μ ν y ≤ f₀ y := by
  rw [lagrangian, hAy, sub_self, inner_zero_left, add_zero]
  have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgy i)
  linarith

omit [CompleteSpace H] [CompleteSpace K] in
/-- With complementary slackness at a feasible point, the Lagrangian equals `f₀` there. -/
theorem lagrangian_eq_of_complementary (A : H →L[ℝ] K) (b : K) (μ : ι → ℝ) (ν : K) {x : H}
    (hAx : A x = b) (hcs : ∀ i, μ i * g i x = 0) : lagrangian f₀ g A b μ ν x = f₀ x := by
  simp [lagrangian, hcs, hAx]

/-- Stationarity `u₀ + ∑ μ i • u i + A† ν = 0` with `μ ≥ 0` and subgradients `u₀ ∈ ∂f₀ x`,
`u i ∈ ∂(g i) x` makes `x` a minimizer of the Lagrangian over all of `H`, for any functions. -/
theorem isMinOn_lagrangian_of_stationary (A : H →L[ℝ] K) (b : K) {x : H} (μ : ι → ℝ) (ν : K)
    (u₀ : H) (u : ι → H) (hμ : ∀ i, 0 ≤ μ i)
    (hu₀ : u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x)
    (hu : ∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x)
    (hstat : u₀ + ∑ i, μ i • u i + (A†) ν = 0) :
    IsMinOn (lagrangian f₀ g A b μ ν) univ x := by
  intro y _
  rw [mem_subdifferential, hasSubgradientAt_coe_iff] at hu₀
  have h0 := congrArg (fun v ↦ ⟪y - x, v⟫_ℝ) hstat
  simp only [inner_add_right, inner_sum, real_inner_smul_right, inner_zero_right,
    ContinuousLinearMap.adjoint_inner_right, map_sub] at h0
  have h1 : ∑ i, μ i * (g i x + ⟪y - x, u i⟫_ℝ) ≤ ∑ i, μ i * g i y :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (hasSubgradientAt_coe_iff.1 (hu i) y) (hμ i)
  simp only [mul_add, Finset.sum_add_distrib] at h1
  have h2 : ⟪A y - b, ν⟫_ℝ - ⟪A x - b, ν⟫_ℝ = ⟪A y - A x, ν⟫_ℝ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  show lagrangian f₀ g A b μ ν x ≤ lagrangian f₀ g A b μ ν y
  simp only [lagrangian]
  linarith [hu₀ y]

/-- **KKT conditions are sufficient** [BV, Chapter 5][BV], part of [R, Theorem 28.3][R], for any
functions: if `A x = b` and there are `μ ≥ 0`, `ν` and subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x`
with `u₀ + ∑ μ i • u i + A† ν = 0` and `μ i g i x = 0`, then `f₀ x ≤ f₀ y` for every feasible `y`.
(`IsMinOn` does not say that `x` is feasible; with `g i x ≤ 0` it is a minimizer.) -/
theorem isMinOn_of_kkt (A : H →L[ℝ] K) (b : K) {x : H} (hAx : A x = b) (μ : ι → ℝ) (ν : K)
    (u₀ : H) (u : ι → H) (hμ : ∀ i, 0 ≤ μ i) (hcs : ∀ i, μ i * g i x = 0)
    (hu₀ : u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x)
    (hu : ∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x)
    (hstat : u₀ + ∑ i, μ i • u i + (A†) ν = 0) :
    IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x := by
  rintro y ⟨hAy, hgy⟩
  have h : lagrangian f₀ g A b μ ν x ≤ lagrangian f₀ g A b μ ν y :=
    isMinOn_lagrangian_of_stationary A b μ ν u₀ u hμ hu₀ hu hstat (mem_univ y)
  rw [lagrangian_eq_of_complementary A b μ ν hAx hcs] at h
  exact h.trans (lagrangian_le f₀ g A b μ ν hμ hAy hgy)

/-- **KKT conditions are sufficient, without equality constraints**: the case `A = 0`, `b = 0` of
`ConvexAnalysis.isMinOn_of_kkt`. No convexity is assumed. `IsMinOn` does not say that `x` is
feasible. -/
theorem isMinOn_of_kkt_of_forall_le {x : H} (μ : ι → ℝ) (u₀ : H) (u : ι → H) (hμ : ∀ i, 0 ≤ μ i)
    (hcs : ∀ i, μ i * g i x = 0) (hu₀ : u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x)
    (hu : ∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x)
    (hstat : u₀ + ∑ i, μ i • u i = 0) : IsMinOn f₀ {y | ∀ i, g i y ≤ 0} x := by
  simpa using isMinOn_of_kkt (0 : H →L[ℝ] ℝ) 0 rfl μ 0 u₀ u hμ hcs hu₀ hu (by simpa using hstat)

/-- **KKT conditions with gradients are sufficient** for a convex `f₀` and convex constraints
`g i y ≤ 0`: if `f₀`, `g i` have the gradients `d₀`, `d i` at `x`, and there are multipliers `μ ≥ 0`
with `d₀ + ∑ μ i • d i = 0` and `μ i g i x = 0`, then `x` minimizes `f₀` on the feasible set,
provided that it is feasible. With constraints `c i y ≥ 0` and Mathlib's `gradient` this is
`ConvexAnalysis.IsKKTPoint.isMinOn_of_convex`; the converse, with a Slater point, is
`ConvexAnalysis.exists_kkt_of_isMinOn_of_hasGradientAt`. -/
theorem isMinOn_of_kkt_of_hasGradientAt (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) {x d₀ : H} {d : ι → H} (hd₀ : HasGradientAt f₀ d₀ x)
    (hd : ∀ i, HasGradientAt (g i) (d i) x) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hcs : ∀ i, μ i * g i x = 0) (hstat : d₀ + ∑ i, μ i • d i = 0) :
    IsMinOn f₀ {y | ∀ i, g i y ≤ 0} x :=
  isMinOn_of_kkt_of_forall_le μ d₀ d hμ hcs (hasSubgradientAt_coe_of_hasGradientAt hf₀ hd₀)
    (fun i ↦ hasSubgradientAt_coe_of_hasGradientAt (hg i) (hd i)) hstat

/-- **Subgradients of the Lagrangian of the inequality constraints**: for convex `f₀`, convex
continuous `g i` and `μ ≥ 0`, the subgradients of `f₀ + ∑ μ i g i` at `x` are the vectors
`u₀ + ∑ μ i • u i` with `u₀ ∈ ∂f₀ x` and `u i ∈ ∂(g i) x`. No continuity of `f₀` is needed (sum
rule with the continuous summands `μ i g i`); continuity of `g i` gives subgradients also where
`μ i = 0`. -/
theorem mem_subdifferential_add_sum_mul_iff (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i)) {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {x v : H} :
    v ∈ subdifferential (fun y ↦ ((f₀ y + ∑ i, μ i * g i y : ℝ) : EReal)) x ↔
      ∃ (u₀ : H) (u : ι → H), u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
        (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧ u₀ + ∑ i, μ i • u i = v := by
  classical
  have hgμ : ∀ i, ConvexOn ℝ univ (fun y ↦ μ i * g i y) := fun i ↦ by
    simpa [smul_eq_mul] using (hg i).smul (hμ i)
  have hmul : ∀ i, (fun y ↦ ((μ i * g i y : ℝ) : EReal)) =
      fun y ↦ (μ i : EReal) * (g i y : EReal) := fun i ↦ by
    funext y
    rw [EReal.coe_mul]
  have hfun : (fun y ↦ ((f₀ y + ∑ i, μ i * g i y : ℝ) : EReal)) =
      (fun y ↦ (f₀ y : EReal)) + ∑ i, fun y ↦ ((μ i * g i y : ℝ) : EReal) := by
    funext y
    simp [EReal.coe_finsetSum, Finset.sum_apply]
  rw [hfun, subdifferential_add_sum (g := fun y ↦ (f₀ y : EReal))
    (f := fun i y ↦ ((μ i * g i y : ℝ) : EReal)) (s := Finset.univ) (convexFun_coe_iff.2 hf₀)
    (fun i _ ↦ convexFun_coe_iff.2 (hgμ i))
    (x₀ := x) (by simp) (fun i _ ↦ by rw [mem_effectiveDomain]; exact EReal.coe_lt_top _)
    (fun i _ ↦ (continuous_coe_real_ereal.comp (continuous_const.mul (hgc i))).continuousAt) x]
  constructor
  · rintro ⟨u₀, hu₀, w, hw, rfl⟩
    obtain ⟨w', hw', rfl⟩ := (Set.mem_finsetSum _ _ _).1 hw
    have hsplit : ∀ i, ∃ ui ∈ subdifferential (fun y ↦ (g i y : EReal)) x, w' i = μ i • ui := by
      intro i
      have hwi := hw' (Finset.mem_univ i)
      rcases (hμ i).eq_or_lt with h | h
      · have h0 : (fun y ↦ ((μ i * g i y : ℝ) : EReal)) = 0 := by
          funext y
          simp [← h]
        rw [h0, subdifferential_zero, mem_singleton_iff] at hwi
        obtain ⟨ui, hui⟩ := nonempty_subdifferential_of_continuous (hg i) (hgc i) x
        exact ⟨ui, hui, by rw [hwi, ← h, zero_smul]⟩
      · rw [hmul, mem_subdifferential_const_mul_iff h] at hwi
        exact ⟨_, hwi, (smul_inv_smul₀ h.ne' _).symm⟩
    choose u hu hwu using hsplit
    exact ⟨u₀, u, hu₀, hu, by rw [Finset.sum_congr rfl fun i _ ↦ hwu i]⟩
  · rintro ⟨u₀, u, hu₀, hu, rfl⟩
    refine Set.add_mem_add hu₀
      ((Set.mem_finsetSum _ _ _).2 ⟨fun i ↦ μ i • u i, fun {i} _ ↦ ?_, rfl⟩)
    rw [hmul]
    exact HasSubgradientAt.const_mul (hu i) (hμ i)

/-- **Fritz John conditions for convex functions**, more general than
[Beck, Theorem 3.77][Beck]: at a minimizer `x` of `f₀` on `{y ∈ C | ∀ i, g i y ≤ 0}` there are
`l ≥ 0` and `μ ≥ 0` with `l + ∑ μ i = 1`, subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` and a normal
vector `w ∈ N_C x` with `l • u₀ + ∑ μ i • u i + w = 0` and `μ i g i x = 0`. There is no constraint
qualification, so `l = 0` is possible; under Slater's condition see
`ConvexAnalysis.exists_kkt_of_isMinOn_of_convex`. Beck has a Euclidean space and no set `C`. -/
theorem exists_fritzJohn_of_isMinOn_of_convex {C : Set H} (hC : Convex ℝ C)
    (hf₀ : ConvexOn ℝ univ f₀) (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hgc : ∀ i, Continuous (g i)) {x : H} (hxC : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y ∈ C | ∀ i, g i y ≤ 0} x) :
    ∃ (l : ℝ) (μ : ι → ℝ) (u₀ : H) (u : ι → H) (w : H), 0 ≤ l ∧ (∀ i, 0 ≤ μ i) ∧
      l + ∑ i, μ i = 1 ∧ (∀ i, μ i * g i x = 0) ∧
        u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
          (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧ w ∈ normalCone C x ∧
            l • u₀ + ∑ i, μ i • u i + w = 0 := by
  obtain ⟨l, μ, hl, hμ, hsum, h⟩ := exists_fritzJohnMultipliers_of_le (C := C) (p := f₀ x)
    (hf₀.subset (subset_univ _) hC) (fun i ↦ (hg i).subset (subset_univ _) hC) ⟨x, hxC⟩
    fun y hy hgy ↦ hx ⟨hy, hgy⟩
  have hcs : ∀ i, μ i * g i x = 0 := fun i ↦ by
    have hle : ∀ i, μ i * g i x ≤ 0 := fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgx i)
    refine (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hle i).1
      (le_antisymm (Finset.sum_nonpos fun i _ ↦ hle i) ?_) i (Finset.mem_univ i)
    linarith [h x hxC]
  -- the Lagrangian as a weighted sum over `Option ι`, with the weight `l` for the objective
  set φ : Option ι → H → ℝ := fun i ↦ i.elim f₀ g
  set m : Option ι → ℝ := fun i ↦ i.elim l μ
  have hφ : ∀ i, ConvexOn ℝ univ (φ i) := Option.rec hf₀ hg
  have hφc : ∀ i, Continuous (φ i) := Option.rec hf₀c hgc
  have hm : ∀ i, 0 ≤ m i := Option.rec hl hμ
  have h0 : ConvexOn ℝ univ fun _ : H ↦ (0 : ℝ) := convexOn_const 0 convex_univ
  have hLmin : IsMinOn (fun y ↦ 0 + ∑ i, m i * φ i y) C x := fun y hy ↦ by
    simpa [m, φ, Fintype.sum_option, hcs] using h y hy
  obtain ⟨w, hw, hwN⟩ := (isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone
    (ConvexOn.add_sum_mul h0 hφ hm) (by fun_prop) hC hxC).1 hLmin
  obtain ⟨u₀, u, hu₀, hu, rfl⟩ := (mem_subdifferential_add_sum_mul_iff h0 hφ hφc hm).1 hw
  have hu₀' : u₀ = 0 := by
    have : (fun _ : H ↦ ((0 : ℝ) : EReal)) = 0 := rfl
    rwa [this, subdifferential_zero, mem_singleton_iff] at hu₀
  refine ⟨l, μ, u none, fun i ↦ u (some i), _, hl, hμ, hsum, hcs, hu none, fun i ↦ hu (some i),
    hwN, ?_⟩
  simp [hu₀', Fintype.sum_option, m]

/-- **KKT conditions with an abstract convex constraint set** `C`, necessary under Slater's
condition (a point of `C` with `g i < 0`; no interior point of `C` is needed): there are `μ ≥ 0`,
subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` and a normal vector `w ∈ N_C x` with
`u₀ + ∑ μ i • u i + w = 0` and `μ i g i x = 0`. Compare [BC, Proposition 27.21][BC], for lower
semicontinuous `f₀`, `g i` with values in `]-∞, +∞]` and no set `C`. -/
theorem exists_kkt_of_isMinOn_of_convex {C : Set H} (hC : Convex ℝ C)
    (hf₀ : ConvexOn ℝ univ f₀) (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hgc : ∀ i, Continuous (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0) {x : H} (hxC : x ∈ C)
    (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y ∈ C | ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (u₀ : H) (u : ι → H) (w : H), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧ w ∈ normalCone C x ∧
      u₀ + ∑ i, μ i • u i + w = 0 := by
  obtain ⟨μ, hμ, hcs, hL⟩ := exists_lagrangeMultipliers (C := C) (hf₀.subset (subset_univ _) hC)
    (fun i ↦ (hg i).subset (subset_univ _) hC) hslater hxC hgx hx
  set L : H → ℝ := fun y ↦ f₀ y + ∑ i, μ i * g i y
  have hLc : Continuous L := by fun_prop
  have hLmin : IsMinOn L C x := fun y hy ↦ by
    change L x ≤ L y
    rw [show L x = f₀ x by simp [L, hcs]]
    exact hL y hy
  obtain ⟨w, hw, hwN⟩ := (isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone
    (ConvexOn.add_sum_mul hf₀ hg hμ) hLc hC hxC).1 hLmin
  obtain ⟨u₀, u, hu₀, hu, rfl⟩ := (mem_subdifferential_add_sum_mul_iff hf₀ hg hgc hμ).1 hw
  exact ⟨μ, u₀, u, _, hμ, hcs, hu₀, hu, hwN, add_neg_cancel _⟩

end ConvexAnalysis
