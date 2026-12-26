/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.BregmanDistance
public import ConvexAnalysis.ProjectedSubgradient
public import ConvexAnalysis.SumRule
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Mirror steps

A step of mirror descent from `x` minimizes `t (g y + h y) + B(y, x)` over `y ∈ C`, where `B` is the
Bregman distance of `w`, `g` a linear functional (a subgradient of the objective at `x`) and `h` a
convex function that is not linearized (`h = 0` for the plain method). This file characterizes the
step by a variational inequality, proves that it exists and is unique, and answers the question
whether it stays in the set where `w` has a derivative.

## Main definitions

* `ConvexAnalysis.IsMirrorStep C h w' t g x x'`: `x' ∈ C` and
  `t h x' ≤ t h y + (t g + w' x' - w' x) (y - x')` for all `y ∈ C`, the variational inequality of
  the step from `x` to `x'`.

## Main statements

* `ConvexAnalysis.isMirrorStep_iff_isMinOn`: for `w` and `h` convex on `C`, `t ≥ 0` and a derivative
  `w' x'` of `w` within `C` at `x'`, the variational inequality holds iff `x'` minimizes
  `t (g y + h y) + B(y, x)` over `C`. This is the **non-Euclidean second prox theorem**
  [Beck, Theorem 9.12][Beck], here with its converse
  (`ConvexAnalysis.isMinOn_add_iff_forall_le` for two convex functions).
* `ConvexAnalysis.existsUnique_isMinOn_mirrorStep`: on a nonempty closed set `C` of a Banach space
  the problem has **exactly one minimizer**, if `w` is strongly convex on `C`, `h` convex on `C` and
  both are lower semicontinuous on `C`. If `w` has derivatives within `C` at all points of `C`,
  there are runs with any choice of subgradients and steps `≥ 0`
  (`ConvexAnalysis.exists_forall_isMirrorStep`).
* `ConvexAnalysis.isMirrorStep_innerSL_iff`: for `w = ‖·‖² / 2` the step is the proximal step
  `x' = prox_{t h + ι_C} (x - t g)`, for `h = 0` the projection of `x - t g` onto `C`
  (`ConvexAnalysis.isMirrorStep_zero_innerSL_iff`), [Beck, Example 9.9, Remark 9.23][Beck].
* `ConvexAnalysis.nonempty_subdifferential_of_isMinOn_add`: **the minimizer stays where `ω` has
  subgradients**: if `ψ` and `ω` are proper convex functions on a Hilbert space and `ω` is
  continuous at some point of `dom ψ ∩ dom ω`, then `∂ω z ≠ ∅` at every minimizer `z` of `ω + ψ`. In
  finite dimension it suffices that `dom ψ` meets the interior of `dom ω`
  (`ConvexAnalysis.nonempty_subdifferential_of_isMinOn_add_of_mem_interior`).
* `ConvexAnalysis.exists_isMinOn_add_subdifferential_eq_empty`: without a common point of this kind
  the conclusion fails, so [Beck, Lemma 9.7][Beck], and with it [Beck, Theorems 9.8 and 9.12][Beck],
  is **false as stated**.

## Implementation notes

**The step as a variational inequality.** The rates of mirror descent use only the variational
inequality, so it is the definition; it makes sense in every normed space, for every map `w'`, and
does not mention `w`. The step size multiplies `g` and `h`, as in the mirror-C method of
[Beck, Section 9.3][Beck], whose extended valued `g` enters here through its domain `C` and its real
values `h` on `C`. The non-Euclidean proximal gradient method takes the same step.

**The counterexample.** [Beck, Lemma 9.7][Beck] assumes that `ω` is proper, closed, convex and
differentiable over `dom ∂ω`, that `dom ψ ⊆ dom ω`, and that `ω + δ_{dom ψ}` is strongly convex; it
claims that the minimizer of `ψ + ω` lies in `dom ∂ω`. The proof applies the sum rule for
subdifferentials ([Beck, Theorem 3.40][Beck]), which needs a common point of the relative interiors
of the two domains; this is not among the assumptions. If `dom ψ` lies in the boundary of `dom ω`
the claim fails: for `ω x = x log x` on `[0, ∞)` and `ψ = ι_{0}` the minimizer is `0`, where `ω` has
no subgradient. Theorem 9.8 is the case `ψ = a + δ_C`, Theorem 9.12 the case `ψ - ∇ω(b)`; in Theorem
9.12 the point `b ∈ dom ∂ω` need not lie in `dom ψ`. The mirror descent method itself is not
affected: it starts in `C ∩ dom ∂ω`, and in finite dimension a point of `C` where `ω` is
differentiable is an interior point of `dom ω`, which is the condition of the corrected statement.
The library's version is for extended valued functions, as the domain is the point of the statement.

**Existence.** Beck's setting is finite-dimensional; here a minimizing sequence is a Cauchy sequence
by strong convexity (`ConvexAnalysis.StrongConvexOn.existsUnique_isMinOn`), so completeness is
enough.

**Mathlib** has neither Bregman distances nor proximal steps; no pull request proposes them
(searched on 2026-12-26 for Bregman, mirror descent, proximal).

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Sections 9.1–9.3.

## Tags

mirror descent, Bregman distance, proximal step, variational inequality, mirror-C method
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x'` is a **mirror step** from `x` with step size `t`, linear functional `g` and additional term
`h` on `C`: `x' ∈ C` and `t h x' ≤ t h y + (t g + w' x' - w' x) (y - x')` for all `y ∈ C`. For
convex data and a derivative `w'` of `w` this says that `x'` minimizes `t (g y + h y) + B(y, x)`
over `C` (`ConvexAnalysis.isMirrorStep_iff_isMinOn`). Mirror descent is the case `h = 0`, the
mirror-C method of [Beck, Section 9.3][Beck] the general one. -/
def IsMirrorStep (C : Set E) (h : E → ℝ) (w' : E → StrongDual ℝ E) (t : ℝ) (g : StrongDual ℝ E)
    (x x' : E) : Prop :=
  x' ∈ C ∧ ∀ y ∈ C, t * h x' ≤ t * h y + (t • g + w' x' - w' x) (y - x')

variable {C : Set E} {h w ψ : E → ℝ} {w' : E → StrongDual ℝ E} {t σ : ℝ} {g L : StrongDual ℝ E}
  {a x x' : E}

/-- The new point of a mirror step lies in `C`. -/
theorem IsMirrorStep.mem (hx : IsMirrorStep C h w' t g x x') : x' ∈ C :=
  hx.1

/-- **Minimizers of a sum with one differentiable summand**: if `ψ` and `w` are convex on `C` and
`w` has the derivative `L` within `C` at `a ∈ C`, then `a` minimizes `ψ + w` on `C` iff
`ψ a ≤ ψ y + L (y - a)` for all `y ∈ C`. -/
theorem isMinOn_add_iff_forall_le (hψ : ConvexOn ℝ C ψ) (hw : ConvexOn ℝ C w) (ha : a ∈ C)
    (hL : HasFDerivWithinAt w L C a) :
    IsMinOn (fun y ↦ ψ y + w y) C a ↔ ∀ y ∈ C, ψ a ≤ ψ y + L (y - a) := by
  rw [isMinOn_iff]
  constructor
  · intro hmin y hy
    have h1 := tendsto_slope_of_hasFDerivWithinAt hψ.1 hy ha hL
    have h2 : ψ a - ψ y ≤ L (y - a) := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      have hin : a + s • (y - a) ∈ C := hψ.1.add_smul_sub_mem ha hy ⟨hs.1.le, hs.2.le⟩
      have h3 := hmin _ hin
      have h4 := hψ.2 hy ha hs.1.le (sub_nonneg.2 hs.2.le) (by ring)
      rw [show s • y + (1 - s) • a = a + s • (y - a) by module] at h4
      simp only [smul_eq_mul] at h4
      rw [le_div_iff₀ hs.1]
      linarith
    linarith
  · intro hle y hy
    have h1 := ConvexOn.bregmanDist_nonneg (w' := fun _ ↦ L) hw hy ha hL
    rw [bregmanDist] at h1
    linarith [hle y hy]

/-- **The mirror step is a minimizer** (the non-Euclidean second prox theorem,
[Beck, Theorem 9.12][Beck], and its converse): for `h` and `w` convex on `C`, `t ≥ 0` and a
derivative `w' x'` of `w` within `C` at `x'`, `x'` is a mirror step from `x` iff `x' ∈ C` and `x'`
minimizes `t (g y + h y) + B(y, x)` over `y ∈ C`. No differentiability at `x` is needed. [Beck]
states the direction from the minimizer to the inequality; for his claim that `x'` is a point where
`ω` is differentiable see `ConvexAnalysis.nonempty_subdifferential_of_isMinOn_add`. -/
theorem isMirrorStep_iff_isMinOn (hh : ConvexOn ℝ C h) (hw : ConvexOn ℝ C w) (ht : 0 ≤ t)
    (hw' : x' ∈ C → HasFDerivWithinAt w (w' x') C x') :
    IsMirrorStep C h w' t g x x' ↔
      x' ∈ C ∧ IsMinOn (fun y ↦ t * (g y + h y) + bregmanDist w w' y x) C x' := by
  refine and_congr_right fun hx' ↦ ?_
  have hψ : ConvexOn ℝ C fun y ↦ t * h y + ((t • g - w' x) y + (w' x x - w x)) :=
    (hh.smul ht).add (((t • g - w' x).toLinearMap.convexOn hh.1).add_const _)
  have e : (fun y ↦ t * (g y + h y) + bregmanDist w w' y x) =
      fun y ↦ (t * h y + ((t • g - w' x) y + (w' x x - w x))) + w y := by
    funext y
    simp only [bregmanDist, sub_apply, smul_apply, smul_eq_mul, map_sub]
    ring
  rw [e, isMinOn_add_iff_forall_le hψ hw hx' (hw' hx')]
  refine forall₂_congr fun y _ ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, map_sub]
  constructor <;> intro h1 <;> linarith

/-- **Existence and uniqueness of the mirror step** ([Beck, Theorems 9.8 and 9.24][Beck] without the
claim on `dom ∂ω`): on a nonempty closed set `C` of a Banach space, `t (g y + h y) + B(y, x)` has
exactly one minimizer over `y ∈ C`, if `w` is `σ`-strongly convex on `C` with `σ > 0`, `h` is convex
on `C`, both are lower semicontinuous on `C` and `t ≥ 0`. Here `x` is any point and `w'` any map. -/
theorem existsUnique_isMinOn_mirrorStep [CompleteSpace E] (hC : IsClosed C) (hne : C.Nonempty)
    (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hwl : LowerSemicontinuousOn w C)
    (hh : ConvexOn ℝ C h) (hhl : LowerSemicontinuousOn h C) (ht : 0 ≤ t) (w' : E → StrongDual ℝ E)
    (g : StrongDual ℝ E) (x : E) :
    ∃! x', x' ∈ C ∧ IsMinOn (fun y ↦ t * (g y + h y) + bregmanDist w w' y x) C x' := by
  refine StrongConvexOn.existsUnique_isMinOn
    (strongConvexOn_bregmanDist hw (((g.toLinearMap.convexOn hh.1).add hh).smul ht) w' x)
    hσ hC hne ?_
  have h1 : LowerSemicontinuousOn (fun y ↦ t * h y) C := by
    rcases ht.eq_or_lt with rfl | ht
    · simpa using lowerSemicontinuousOn_const
    · intro y hy c hc
      have := hhl y hy (c / t) ((div_lt_iff₀' ht).2 hc)
      filter_upwards [this] with z hz
      exact (div_lt_iff₀' ht).1 hz
  have h2 : Continuous fun y ↦ t * g y + (-w x - w' x (y - x)) := by fun_prop
  have h3 := (h1.add hwl).add h2.continuousOn.lowerSemicontinuousOn
  have e : (fun y ↦ t * (g y + h y) + bregmanDist w w' y x) =
      fun y ↦ t * h y + w y + (t * g y + (-w x - w' x (y - x))) := by
    funext y
    simp only [bregmanDist]
    ring
  exact e ▸ h3

/-- **Existence of runs of mirror descent**: let `C` be a closed set of a Banach space, `w` strongly
convex on `C` with derivatives `w' y` within `C` at all points `y ∈ C`, and `h` convex and lower
semicontinuous on `C`. For every start `x₀ ∈ C`, every choice `G k y` of functionals and `T k y ≥ 0`
of step sizes, there is a sequence of mirror steps with the functionals `G k (x k)` and the steps
`T k (x k)`. (If `w` is differentiable only on a part of `C`, as the entropy on the simplex, the
steps must be shown to stay there.) -/
theorem exists_forall_isMirrorStep [CompleteSpace E] (hC : IsClosed C) (hw : StrongConvexOn C σ w)
    (hσ : 0 < σ) (hw' : ∀ y ∈ C, HasFDerivWithinAt w (w' y) C y) (hh : ConvexOn ℝ C h)
    (hhl : LowerSemicontinuousOn h C) (G : ℕ → E → StrongDual ℝ E) {T : ℕ → E → ℝ}
    (hT : ∀ k, ∀ y ∈ C, 0 ≤ T k y) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ x : ℕ → E, x 0 = x₀ ∧
      ∀ k, IsMirrorStep C h w' (T k (x k)) (G k (x k)) (x k) (x (k + 1)) := by
  have hstep : ∀ k : ℕ, ∀ y : C, ∃ z : C, IsMirrorStep C h w' (T k y) (G k y) y z := fun k y ↦ by
    obtain ⟨z, hz, -⟩ := existsUnique_isMinOn_mirrorStep hC ⟨x₀, hx₀⟩ hw hσ
      (fun y hy ↦ (hw' y hy).continuousWithinAt.lowerSemicontinuousWithinAt) hh hhl (hT k y y.2) w'
      (G k y) y
    exact ⟨⟨z, hz.1⟩, (isMirrorStep_iff_isMinOn hh
      (hw.strictConvexOn hσ).convexOn (hT k y y.2) (hw' z)).2 hz⟩
  choose S hS using hstep
  refine ⟨fun k ↦ (Nat.rec (⟨x₀, hx₀⟩ : C) S k : C), rfl, fun k ↦ hS k _⟩

end Normed

section Euclidean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H} {h : H → ℝ} {t : ℝ}
  {u x x' : H}

/-- **The Euclidean mirror step is the proximal subgradient step** [Beck, Remark 9.23][Beck]: for
`w = ‖·‖² / 2` with derivative `⟪y, ·⟫` at `y`, `h` convex on a nonempty convex set `C` and `t ≥ 0`,
`x'` is a mirror step from `x` with the functional `⟪u, ·⟫` iff `x' = prox_{t h + ι_C} (x - t u)`.
-/
theorem isMirrorStep_innerSL_iff (hh : ConvexOn ℝ C h) (hne : C.Nonempty) (ht : 0 ≤ t) :
    IsMirrorStep C h (innerSL ℝ) t (innerSL ℝ u) x x' ↔
      IsProxAt ((fun y ↦ ((t * h y : ℝ) : EReal)) + convexIndicator C) x' (x - t • u) := by
  obtain ⟨z, hz⟩ := hne
  have hcx : ConvexOn ℝ C fun y ↦ t * h y := hh.smul ht
  rw [isProxAt_iff_hasSubgradientAt (convexFun_coe_add_convexIndicator_iff.2 hcx) ?_,
    hasSubgradientAt_coe_add_convexIndicator_iff_forall, IsMirrorStep]
  · refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
    have e : ⟪y - x', x - t • u - x'⟫_ℝ =
        -(t * ⟪u, y - x'⟫_ℝ + ⟪x', y - x'⟫_ℝ - ⟪x, y - x'⟫_ℝ) := by
      rw [real_inner_comm, inner_sub_left, inner_sub_left, real_inner_smul_left]
      ring
    rw [e]
    constructor <;> intro h1 <;> linarith
  · refine ⟨fun y ↦ ?_, z, ?_⟩
    · by_cases hy : y ∈ C
      · rw [Pi.add_apply, convexIndicator_of_mem hy, add_zero]
        exact EReal.bot_lt_coe _
      · rw [Pi.add_apply, convexIndicator_of_notMem hy, EReal.coe_add_top]
        exact bot_lt_top
    · rw [mem_effectiveDomain, Pi.add_apply, convexIndicator_of_mem hz, add_zero]
      exact EReal.coe_lt_top _

/-- **The Euclidean mirror step without `h` is the projected subgradient step**
[Beck, Example 9.9][Beck]: for `w = ‖·‖² / 2` and a nonempty convex set `C`, `x'` is a mirror step
from `x` with the functional `⟪u, ·⟫` iff `x'` is the nearest point of `C` to `x - t u`. -/
theorem isMirrorStep_zero_innerSL_iff (hC : Convex ℝ C) (hne : C.Nonempty) (ht : 0 ≤ t) :
    IsMirrorStep C 0 (innerSL ℝ) t (innerSL ℝ u) x x' ↔
      IsProxAt (convexIndicator C) x' (x - t • u) := by
  rw [isMirrorStep_innerSL_iff (h := 0) (convexOn_const 0 hC) hne ht]
  congr! 1
  funext y
  simp

/-- **The minimizer stays where `ω` has subgradients** (the corrected form of
[Beck, Lemma 9.7][Beck], for the claim on `dom ∂ω`): let `ω` and `ψ` be proper convex functions on a
Hilbert space such that `ω` is continuous at some point `y₀ ∈ dom ω ∩ dom ψ`. Then `ω` has a
subgradient at every minimizer of `ω + ψ`. The condition on `y₀` cannot be omitted
(`ConvexAnalysis.exists_isMinOn_add_subdifferential_eq_empty`). -/
theorem nonempty_subdifferential_of_isMinOn_add [CompleteSpace H] {ω ψ : H → EReal}
    (hω : ConvexFun ω) (hωp : IsProper ω) (hψ : ConvexFun ψ) (hψp : IsProper ψ) {y₀ z : H}
    (hy₀ω : y₀ ∈ effectiveDomain ω) (hy₀ψ : y₀ ∈ effectiveDomain ψ) (hc : ContinuousAt ω y₀)
    (hz : IsMinOn (ω + ψ) univ z) : (subdifferential ω z).Nonempty := by
  have hp : IsProper (ω + ψ) :=
    ⟨fun y ↦ EReal.bot_lt_add_iff.2 ⟨hωp.1 y, hψp.1 y⟩, y₀, EReal.add_lt_top hy₀ω.ne hy₀ψ.ne⟩
  have h0 := hp.zero_mem_subdifferential_iff.2 hz
  rw [subdifferential_add hω hψ hy₀ω hy₀ψ hc] at h0
  obtain ⟨u, hu, -⟩ := Set.mem_add.1 h0
  exact ⟨u, hu⟩

/-- `ConvexAnalysis.nonempty_subdifferential_of_isMinOn_add` in finite dimension: it suffices that
`dom ψ` meets the interior of `dom ω`. If `ω` is differentiable at the points where it has
subgradients, these are the interior points of `dom ω`, so the condition is `dom ψ ∩ dom ∂ω ≠ ∅` in
the setting of [Beck, Lemma 9.7][Beck]. -/
theorem nonempty_subdifferential_of_isMinOn_add_of_mem_interior [FiniteDimensional ℝ H]
    {ω ψ : H → EReal} (hω : ConvexFun ω) (hωp : IsProper ω) (hψ : ConvexFun ψ) (hψp : IsProper ψ)
    {y₀ z : H} (hy₀ω : y₀ ∈ interior (effectiveDomain ω)) (hy₀ψ : y₀ ∈ effectiveDomain ψ)
    (hz : IsMinOn (ω + ψ) univ z) : (subdifferential ω z).Nonempty := by
  have hp : IsProper (ω + ψ) :=
    ⟨fun y ↦ EReal.bot_lt_add_iff.2 ⟨hωp.1 y, hψp.1 y⟩, y₀,
      EReal.add_lt_top (interior_subset hy₀ω).ne hy₀ψ.ne⟩
  have h0 := hp.zero_mem_subdifferential_iff.2 hz
  rw [subdifferential_add_of_mem_interior hω hψ hy₀ω hy₀ψ] at h0
  obtain ⟨u, hu, -⟩ := Set.mem_add.1 h0
  exact ⟨u, hu⟩

end Euclidean

section Counterexample

/-- `x log x` has no subgradient at `0` within `[0, ∞)`: there is no `u` with `u y ≤ y log y` for
all `y ≥ 0`. -/
private theorem not_forall_mul_le_mul_log (u : ℝ) : ¬ ∀ y : ℝ, 0 ≤ y → y * u ≤ y * Real.log y := by
  intro h
  have h1 := le_of_mul_le_mul_left (h (Real.exp (u - 1)) (Real.exp_pos _).le) (Real.exp_pos _)
  rw [Real.log_exp] at h1
  linarith

/-- **[Beck, Lemma 9.7, Theorems 9.8 and 9.12][Beck] are false as stated.** For `ω x = x log x` on
`[0, ∞)` (`⊤` elsewhere) and the indicator function `ψ` of `C = {0}`: `ω` and `ψ` are proper, convex
and lower semicontinuous; at every point where `ω` has a subgradient, `ω` is finite nearby and
differentiable, and there are such points; `dom ψ ⊆ dom ω`; `ω + ψ` is `σ`-strongly convex for every
`σ` (and `ψ` is also the indicator function of its domain). For every `a : ℝ` the function
`ω x + (a x + ψ x)` has the unique minimizer `0`, but `∂ω 0 = ∅`. The choice `a = 0` refutes Lemma
9.7, arbitrary `a` Theorem 9.8, and `a = -ω' b` Theorem 9.12. -/
theorem exists_isMinOn_add_subdifferential_eq_empty :
    ∃ ω : ℝ → EReal, IsProper ω ∧ ConvexFun ω ∧ LowerSemicontinuous ω ∧
      (∀ x, (subdifferential ω x).Nonempty →
        x ∈ interior (effectiveDomain ω) ∧ DifferentiableAt ℝ (fun y ↦ (ω y).toReal) x) ∧
      (∃ x, (subdifferential ω x).Nonempty) ∧
      IsProper (convexIndicator {(0 : ℝ)}) ∧ ConvexFun (convexIndicator {(0 : ℝ)}) ∧
      LowerSemicontinuous (convexIndicator {(0 : ℝ)}) ∧
      effectiveDomain (convexIndicator {(0 : ℝ)}) ⊆ effectiveDomain ω ∧
      (∀ σ : ℝ, StrongConvexFun σ (ω + convexIndicator {(0 : ℝ)})) ∧
      (∀ a z : ℝ,
        IsMinOn (ω + ((fun x ↦ ((a * x : ℝ) : EReal)) + convexIndicator {(0 : ℝ)})) univ z ↔
          z = 0) ∧
      subdifferential ω 0 = ∅ := by
  set ω : ℝ → EReal := (fun x ↦ ((x * Real.log x : ℝ) : EReal)) + convexIndicator (Ici 0) with hω
  have hωs : ∀ {x : ℝ}, 0 ≤ x → ω x = ((x * Real.log x : ℝ) : EReal) := fun hx ↦ by
    simp [hω, convexIndicator_of_mem (mem_Ici.2 hx)]
  have hωn : ∀ {x : ℝ}, x < 0 → ω x = ⊤ := fun {x} hx ↦ by
    rw [hω, Pi.add_apply, convexIndicator_of_notMem (show x ∉ Ici (0 : ℝ) from not_le.2 hx)]
    exact EReal.coe_add_top _
  have hdom : effectiveDomain ω = Ici 0 := by
    ext x
    rw [mem_effectiveDomain, mem_Ici]
    rcases lt_or_ge x 0 with hx | hx
    · simp [hωn hx, hx]
    · simp only [hωs hx, hx, iff_true]
      exact EReal.coe_lt_top _
  have h00 : ω 0 = 0 := by simp [hωs le_rfl]
  have hsub0 : subdifferential ω 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu ↦ not_forall_mul_le_mul_log u fun y hy ↦ ?_
    have := (hasSubgradientAt_iff_of_eq_coe (r := 0) (by simpa using h00)).1
      (mem_subdifferential.1 hu) y
    rw [hωs hy, EReal.coe_le_coe_iff] at this
    simpa [mul_comm] using this
  have hprop : IsProper ω := by
    refine ⟨fun x ↦ ?_, 0, by simp [h00]⟩
    rcases lt_or_ge x 0 with hx | hx
    · simp [hωn hx]
    · rw [hωs hx]
      exact EReal.bot_lt_coe _
  have hconv : ConvexFun ω := convexFun_coe_add_convexIndicator_iff.2 Real.convexOn_mul_log
  have hint : ∀ x, (subdifferential ω x).Nonempty → 0 < x := by
    rintro x ⟨u, hu⟩
    have hx : x ∈ effectiveDomain ω := (mem_subdifferential.1 hu).mem_effectiveDomain
    rw [hdom, mem_Ici] at hx
    refine hx.lt_of_ne ?_
    rintro rfl
    rw [hsub0] at hu
    exact hu
  have h0s : ∀ {x : ℝ} {c : EReal}, x ≠ 0 → c ≠ ⊥ → c + convexIndicator {(0 : ℝ)} x = ⊤ :=
    fun hx hc ↦ by
      rw [convexIndicator_of_notMem (by simpa using hx)]
      exact EReal.add_top_of_ne_bot hc
  refine ⟨ω, hprop, hconv, (lowerSemicontinuous_coe_add_convexIndicator_iff isClosed_Ici).2
    Real.continuous_mul_log.continuousOn.lowerSemicontinuousOn, fun x hx ↦ ?_, ?_,
    isProper_convexIndicator_iff.2 (singleton_nonempty _),
    convexFun_convexIndicator_iff.2 (convex_singleton _), ?_, ?_, fun σ ↦ ?_, fun a z ↦ ?_, hsub0⟩
  · have hx0 := hint x hx
    refine ⟨by rw [hdom, interior_Ici]; exact hx0, ?_⟩
    refine (Real.hasDerivAt_mul_log hx0.ne').differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx0] with y hy
    rw [hωs hy.le, EReal.toReal_coe]
  · refine ⟨1, Real.log 1 + 1, ?_⟩
    rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe (hωs zero_le_one)]
    intro y
    rcases lt_or_ge y 0 with hy | hy
    · simp [hωn hy]
    · rw [hωs hy, EReal.coe_le_coe_iff]
      have := InformationTheory.klFun_nonneg hy
      rw [InformationTheory.klFun_apply] at this
      simp
      linarith
  · exact lowerSemicontinuous_convexIndicator_iff.2 isClosed_singleton
  · intro x hx
    rw [hdom]
    rw [effectiveDomain_convexIndicator, mem_singleton_iff] at hx
    exact hx ▸ self_mem_Ici
  · intro x y s t hx hy b c hb hc hbc
    have key : ∀ {x : ℝ} {s : ℝ}, (ω + convexIndicator {(0 : ℝ)}) x ≤ s → x = 0 ∧ 0 ≤ s := by
      intro x s hx
      have hx0 : x = 0 := by
        by_contra h
        rw [Pi.add_apply, h0s h (hprop.1 x).ne', top_le_iff] at hx
        exact EReal.coe_ne_top _ hx
      subst hx0
      refine ⟨rfl, ?_⟩
      simpa [h00] using hx
    obtain ⟨rfl, hs⟩ := key hx
    obtain ⟨rfl, ht⟩ := key hy
    simp only [smul_zero, add_zero, Pi.add_apply, h00, zero_add, sub_self, norm_zero]
    rw [convexIndicator_of_mem (show (0 : ℝ) ∈ ({0} : Set ℝ) from rfl), ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    have := add_nonneg (mul_nonneg hb hs) (mul_nonneg hc ht)
    simpa using this
  · rw [isMinOn_univ_iff]
    have hval0 : (ω + ((fun x ↦ ((a * x : ℝ) : EReal)) + convexIndicator {(0 : ℝ)})) 0 = 0 := by
      simp [h00]
    have hvaln : ∀ {x : ℝ}, x ≠ 0 →
        (ω + ((fun x ↦ ((a * x : ℝ) : EReal)) + convexIndicator {(0 : ℝ)})) x = ⊤ := fun hx ↦ by
      rw [Pi.add_apply, Pi.add_apply, h0s hx (EReal.coe_ne_bot _)]
      exact EReal.add_top_of_ne_bot (hprop.1 _).ne'
    constructor
    · intro h
      by_contra hz
      have := h 0
      rw [hvaln hz, hval0, top_le_iff] at this
      exact EReal.zero_ne_top this
    · rintro rfl y
      by_cases hy : y = 0
      · rw [hy]
      · rw [hvaln hy]
        exact le_top

end Counterexample

end ConvexAnalysis
