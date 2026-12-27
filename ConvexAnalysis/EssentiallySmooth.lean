/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.BregmanDistance
public import ConvexAnalysis.EpsSubdifferential
public import ConvexAnalysis.PolyhedralCalculus
public import ConvexAnalysis.SriQualification
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Essentially smooth and essentially strictly convex functions

A proper convex function is essentially smooth if it is differentiable in the interior of its
domain, which is not empty, and its gradients blow up at the boundary. This file proves that these
are the functions with at most one subgradient at each point, and that conjugation exchanges them
with the functions that are strictly convex where they have subgradients. Functions with both
properties are the subject of `ConvexAnalysis.LegendreFunction`, examples are in
`ConvexAnalysis.LegendreExamples`.

## Main definitions

* `ConvexAnalysis.IsEssentiallySmooth f`: `f` is convex and proper, `int (dom f)` is not empty, `f`
  is differentiable there, and `‖f'(y)‖ → ∞` as `y` tends within `int (dom f)` to a boundary point.
* `ConvexAnalysis.IsEssentiallyStrictlyConvex f`: `f` is convex and proper, and strictly convex on
  every convex set of points where it has subgradients.

## Main statements

* `ConvexAnalysis.ConvexFun.isEssentiallySmooth_iff_forall_subsingleton`: in finite dimension a
  proper lower semicontinuous convex function is **essentially smooth iff it has at most one
  subgradient at each point** [R, Theorem 26.1][R]. One direction holds in every normed space
  without lower semicontinuity: a point with a subgradient lies in the interior of the domain, and
  the subgradient is the derivative
  (`ConvexAnalysis.IsEssentiallySmooth.mem_interior_and_eq_fderiv`).
* `ConvexAnalysis.ConvexFun.tendsto_norm_fderiv_atTop_iff`,
  `ConvexAnalysis.ConvexFun.isEssentiallySmooth_iff_tendsto_inner`: the boundary condition in terms
  of **directional derivatives** along segments from the boundary into the interior
  [R, Lemma 26.2][R].
* `ConvexAnalysis.ConvexFun.isEssentiallyStrictlyConvex_iff_forall_subsingleton`: a proper convex
  function on an inner product space is **essentially strictly convex iff no two points have a
  common subgradient**.
* `ConvexAnalysis.ConvexFun.isEssentiallySmooth_fenchelConjugate_iff`,
  `ConvexAnalysis.ConvexFun.isEssentiallyStrictlyConvex_fenchelConjugate_iff`: **duality**, `f*` is
  essentially smooth iff `f` is essentially strictly convex, and conversely
  [R, Theorem 26.3][R]; with the consequences for one-to-one subdifferentials
  (`ConvexAnalysis.ConvexFun.forall_subsingleton_and_iff`), infimal convolutions
  (`ConvexAnalysis.IsEssentiallySmooth.infimalConvolution`) and images under surjective linear maps
  (`ConvexAnalysis.IsEssentiallySmooth.iInf_fiber`), [R, Corollaries 26.3.1–26.3.3][R].
* Facts on subgradients in finite dimension: they are locally bounded in the interior of the domain
  (`ConvexAnalysis.ConvexFun.exists_eventually_norm_le_of_mem_interior`); a convex function with
  exactly one subgradient at a point is differentiable there
  (`ConvexAnalysis.ConvexFun.hasGradientAt_of_subdifferential_eq_singleton`); the gradient is
  continuous (`ConvexAnalysis.ConvexFun.continuousOn_gradient`).

## Implementation notes

**The definitions.** `IsEssentiallySmooth` has the three conditions of [R, Section 26][R] for the
real function `fun y ↦ (f y).toReal`. It is stated with the Fréchet derivative, so that it makes
sense in normed spaces, where mirror descent takes place; in a Hilbert space the norm of the
derivative is that of the gradient, and `ConvexAnalysis.isEssentiallySmooth_iff_forall_seq` is the
form with gradients and sequences. Rockafellar defines both notions for proper convex functions, so
convexity and properness are fields. Properness matters: `(⊥ : EReal).toReal = 0`, so the constant
`⊥` would satisfy the other conditions of both definitions on every space. Lower semicontinuity is
not a part of the definitions and is assumed where it is needed.

**Infinite dimension.** Bauschke, Borwein and Combettes extend the notions to lower semicontinuous
proper convex functions on Banach spaces: essentially smooth means that `∂f` is single-valued and
locally bounded on its domain, essentially strictly convex that `f` is strictly convex on the convex
subsets of `dom ∂f` and `(∂f)⁻¹` is locally bounded on its domain
([BauschkeBorweinCombettes2001, Definition 5.2][BauschkeBorweinCombettes2001]). On Euclidean spaces
these are the classical notions
([BauschkeBorweinCombettes2001, Theorem 5.11][BauschkeBorweinCombettes2001]). In every Banach space
their essential smoothness is equivalent to the classical conditions, and also to `int (dom f) ≠ ∅`
together with a single-valued `∂f`
([BauschkeBorweinCombettes2001, Theorem 5.6][BauschkeBorweinCombettes2001]). So
`IsEssentiallySmooth` differs from it only in the kind of derivative: they obtain a differentiable
function from a single subgradient, which in infinite dimension gives a Gâteaux derivative, and this
file asks for a Fréchet derivative. Essential strict convexity does change: without the local
boundedness, which this file does not ask for, the duality theorem fails in infinite dimension
(`ConvexAnalysis.exists_isLegendre_interior_effectiveDomain_fenchelConjugate_eq_empty`).
In finite dimension `int (dom f) ≠ ∅` follows from the single-valued `∂f`.

**Proofs.** That a boundary point `b` has no subgradient is proved without the description of `∂f b`
by limits of gradients that Rockafellar uses: a subgradient at `b` bounds the derivatives on the
segment from `b` to an interior point (`ConvexAnalysis.mul_norm_le_of_forall_add_le`), as in
[BauschkeBorweinCombettes2001, Lemma 4.4][BauschkeBorweinCombettes2001]. The converse uses that a
boundary point of the domain with a subgradient has an unbounded set of them, and that points with
subgradients are dense in the domain. Lower semicontinuity cannot be dropped in it: `0` on an open
ball and `⊤` elsewhere has at most one subgradient at each point and bounded gradients.

**Related work.** Mathlib has no essentially smooth functions (searched on 2026-12-26, also the open
pull requests). ReasBook (branch `v4.26.0`) formalizes [R, Section 26][R], with Theorems 26.1 to
26.5 for functions `(Fin n → ℝ) → EReal`. Its definition of essential smoothness describes the
gradient as the unique subgradient, where this file asks for a Fréchet derivative. Nothing was
adapted.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 26.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapter 16.
* [H. H. Bauschke, J. M. Borwein, P. L. Combettes, *Essential smoothness, essential strict
  convexity, and Legendre functions in Banach spaces*][BauschkeBorweinCombettes2001], 2001, Sections
  4 and 5.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorem 3.13.

## Tags

essentially smooth, essentially strictly convex, subdifferential, gradient, conjugate function
-/

@[expose] public section

open Set Filter Topology Gradient
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {a b x : E}
  {L : StrongDual ℝ E}

/-- A convex function `f : E → EReal` is **essentially smooth** [R, Section 26][R] if it is proper,
the interior of its domain is not empty, `f` is differentiable there, and the norm of the derivative
tends to `∞` at every boundary point of this interior. -/
structure IsEssentiallySmooth (f : E → EReal) : Prop where
  /-- The function is convex. -/
  convexFun : ConvexFun f
  /-- The function is proper. -/
  isProper : IsProper f
  /-- The interior of the domain is not empty. -/
  nonempty_interior : (interior (effectiveDomain f)).Nonempty
  /-- The function is differentiable in the interior of its domain. -/
  differentiableAt : ∀ x ∈ interior (effectiveDomain f),
    DifferentiableAt ℝ (fun y ↦ (f y).toReal) x
  /-- The norms of the derivatives tend to `∞` at each boundary point of the interior of the
  domain. -/
  tendsto_norm_fderiv : ∀ x ∈ frontier (interior (effectiveDomain f)),
    Tendsto (fun y ↦ ‖fderiv ℝ (fun z ↦ (f z).toReal) y‖) (𝓝[interior (effectiveDomain f)] x) atTop

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A proper function has real values on its domain. -/
theorem IsProper.coe_toReal_of_mem (hp : IsProper f) (hx : x ∈ effectiveDomain f) :
    ((f x).toReal : EReal) = f x :=
  EReal.coe_toReal hx.ne (hp.ne_bot x)

/-- The **gradient inequality for extended valued convex functions**: at an interior point `x` of
the domain where `f` is differentiable, `f x + f'(x) (y - x) ≤ f y` for every `y`. -/
theorem ConvexFun.add_fderiv_le (hf : ConvexFun f) (hp : IsProper f)
    (hx : x ∈ interior (effectiveDomain f)) (hd : DifferentiableAt ℝ (fun y ↦ (f y).toReal) x)
    (y : E) : f x + (fderiv ℝ (fun z ↦ (f z).toReal) x (y - x) : ℝ) ≤ f y := by
  by_cases hy : y ∈ effectiveDomain f
  · have h := ConvexOn.bregmanDist_nonneg (w' := fderiv ℝ fun z ↦ (f z).toReal)
      (hf.convexOn_toReal hf.convex_effectiveDomain subset_rfl fun z _ ↦ hp.1 z) hy
      (interior_subset hx) hd.hasFDerivAt.hasFDerivWithinAt
    rw [bregmanDist] at h
    rw [← hp.coe_toReal_of_mem hy, ← hp.coe_toReal_of_mem (interior_subset hx), ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith
  · rw [mem_effectiveDomain, not_lt, top_le_iff] at hy
    rw [hy]
    exact le_top

/-- At an interior point of the domain where `f` has the derivative `G`, every affine minorant that
touches `f` there has the slope `G`. No convexity is needed. -/
theorem eq_of_forall_add_le_of_hasFDerivAt {G : StrongDual ℝ E} (hp : IsProper f)
    (hx : x ∈ interior (effectiveDomain f)) (hG : HasFDerivAt (fun y ↦ (f y).toReal) G x)
    (hL : ∀ y, f x + (L (y - x) : ℝ) ≤ f y) : L = G := by
  have hmin : IsLocalMin (fun y ↦ (f y).toReal - L y) x := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    have h := hL y
    rw [← hp.coe_toReal_of_mem hy, ← hp.coe_toReal_of_mem (interior_subset hx), ← EReal.coe_add,
      EReal.coe_le_coe_iff, map_sub] at h
    linarith
  exact (sub_eq_zero.1 (IsLocalMin.hasFDerivAt_eq_zero hmin (hG.sub L.hasFDerivAt))).symm

/-- An affine minorant of `f` that touches `f` at `z` has a slope bounded by the values of `f` on a
ball around another point `a`: `δ ‖L‖ ≤ M - f z - L (a - z)` if `f ≤ M` on the closed ball. -/
theorem mul_norm_le_of_forall_add_le {z : E} {δ M r : ℝ} (hδ : 0 < δ) (hr : f z = r)
    (hM : ∀ y ∈ Metric.closedBall a δ, f y ≤ M) (hL : ∀ y, f z + (L (y - z) : ℝ) ≤ f y) :
    δ * ‖L‖ ≤ M - r - L (a - z) := by
  have h1 : ∀ v : E, ‖v‖ ≤ δ → L v ≤ M - r - L (a - z) := fun v hv ↦ by
    have h := (hL (a + v)).trans (hM _ (by simpa [mem_closedBall_iff_norm] using hv))
    rw [hr, ← EReal.coe_add, EReal.coe_le_coe_iff, show a + v - z = (a - z) + v by abel,
      map_add] at h
    linarith
  have h0 : 0 ≤ M - r - L (a - z) := by simpa using h1 0 (by simpa using hδ.le)
  have h2 : ‖L‖ ≤ (M - r - L (a - z)) / δ := by
    refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have key : ∀ w : E, ‖w‖ = ‖v‖ → L w ≤ (M - r - L (a - z)) / δ * ‖v‖ := fun w hw ↦ by
      have h := h1 ((δ / ‖v‖) • w) (by
        rw [norm_smul, hw, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv'.ne'])
      rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, div_le_iff₀ hv'] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := key (-v) (norm_neg v)
      rw [map_neg] at this
      linarith
    · exact key v rfl
  rwa [le_div_iff₀ hδ, mul_comm] at h2

/-- A proper function that is differentiable at an interior point of its domain is bounded above on
a ball around this point. -/
private theorem exists_closedBall_le (hp : IsProper f) (ha : a ∈ interior (effectiveDomain f))
    (hd : DifferentiableAt ℝ (fun y ↦ (f y).toReal) a) :
    ∃ δ > 0, ∃ M : ℝ, ∀ y ∈ Metric.closedBall a δ, f y ≤ M := by
  have h1 : ∀ᶠ y in 𝓝 a, f y ≤ ((f a).toReal + 1 : ℝ) := by
    filter_upwards [mem_interior_iff_mem_nhds.1 ha,
      hd.continuousAt.eventually (gt_mem_nhds (lt_add_one _))] with y hy h
    rw [← hp.coe_toReal_of_mem hy, EReal.coe_le_coe_iff]
    exact h.le
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  exact ⟨δ, hδ, _, fun y hy ↦ h hy⟩

/-- The points `x + t (a - x)`, `t → 0+`, of a segment from a point `x` in the closure of a convex
set to an interior point `a` tend to `x` within the interior. -/
private theorem tendsto_segment {C : Set E} (hC : Convex ℝ C) (ha : a ∈ interior C)
    (hx : x ∈ closure C) :
    Tendsto (fun t : ℝ ↦ x + t • (a - x)) (𝓝[>] 0) (𝓝[interior C] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous fun t : ℝ ↦ x + t • (a - x) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    exact hC.add_smul_sub_mem_interior' hx ha ht

/-- **An essentially smooth function has subgradients only in the interior of its domain** (part of
[R, Theorem 26.1][R], here in a normed space, with functionals): if `f b + L (y - b) ≤ f y` for all
`y`, then `b` is an interior point of `dom f` and `L` is the derivative of `f` at `b`. The proof
bounds the derivatives of `f` along a segment from `b` to an interior point. -/
theorem IsEssentiallySmooth.mem_interior_and_eq_fderiv (hf : IsEssentiallySmooth f)
    (hL : ∀ y, f b + (L (y - b) : ℝ) ≤ f y) :
    b ∈ interior (effectiveDomain f) ∧ L = fderiv ℝ (fun y ↦ (f y).toReal) b := by
  have hp := hf.isProper
  have hC := hf.convexFun.convex_effectiveDomain
  suffices hb : b ∈ interior (effectiveDomain f) from
    ⟨hb, eq_of_forall_add_le_of_hasFDerivAt hp hb (hf.differentiableAt b hb).hasFDerivAt hL⟩
  by_contra hbi
  obtain ⟨a, ha⟩ := hf.nonempty_interior
  have hbd : b ∈ effectiveDomain f := by
    by_contra h
    rw [mem_effectiveDomain, not_lt, top_le_iff] at h
    have h2 := hL a
    rw [h, EReal.top_add_coe, top_le_iff] at h2
    exact (interior_subset ha).ne h2
  have hr := (hp.coe_toReal_of_mem hbd).symm
  obtain ⟨δ, hδ, M, hM⟩ := exists_closedBall_le hp ha (hf.differentiableAt a ha)
  have hfr : b ∈ frontier (interior (effectiveDomain f)) := by
    rw [frontier, interior_interior]
    refine ⟨?_, hbi⟩
    rw [hC.closure_interior_eq_closure_of_nonempty_interior ⟨a, ha⟩]
    exact subset_closure hbd
  have hseg := tendsto_segment hC ha (subset_closure hbd)
  have hblow := (hf.tendsto_norm_fderiv b hfr).comp hseg
  obtain ⟨t, ht, hti, ht1⟩ := ((hblow.eventually_gt_atTop ((M - (f b).toReal - L (a - b)) / δ)).and
    ((tendsto_nhdsWithin_iff.1 hseg).2.and (Ioo_mem_nhdsGT one_pos))).exists
  set z := b + t • (a - b) with hz
  set G := fderiv ℝ (fun y ↦ (f y).toReal) z with hG
  have hzr := (hp.coe_toReal_of_mem (interior_subset hti)).symm
  have hGz := hf.convexFun.add_fderiv_le hp hti (hf.differentiableAt z hti)
  have h1 := mul_norm_le_of_forall_add_le hδ hzr hM hGz
  have h2 := hL z
  have h3 := hGz b
  rw [← hG, hr, hzr, ← EReal.coe_add, EReal.coe_le_coe_iff,
    show b - z = -(t • (a - b)) by rw [hz]; abel, map_neg, map_smul, smul_eq_mul] at h3
  rw [hr, hzr, ← EReal.coe_add, EReal.coe_le_coe_iff,
    show z - b = t • (a - b) by rw [hz]; abel, map_smul, smul_eq_mul] at h2
  rw [← hG, show a - z = (1 - t) • (a - b) by rw [hz]; module, map_smul, smul_eq_mul] at h1
  have h4 : L (a - b) ≤ G (a - b) := le_of_mul_le_mul_left (by linarith) ht1.1
  have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 ht1.2.le)
  rw [Function.comp_apply, div_lt_iff₀ hδ] at ht
  linarith

/-- For an essentially smooth function, `fderiv` is a derivative at every point with a subgradient,
and these points lie in the interior of the domain. This is the hypothesis on the function `ω` in
`ConvexAnalysis.existsUnique_isMirrorStep_mem_interior`. -/
theorem IsEssentiallySmooth.hasFDerivAt_of_forall_le (hf : IsEssentiallySmooth f) (b : E)
    (L : StrongDual ℝ E) (hL : ∀ y, f b + (L (y - b) : ℝ) ≤ f y) :
    b ∈ interior (effectiveDomain f) ∧
      HasFDerivAt (fun y ↦ (f y).toReal) (fderiv ℝ (fun y ↦ (f y).toReal) b) b :=
  have hb := (hf.mem_interior_and_eq_fderiv hL).1
  ⟨hb, (hf.differentiableAt b hb).hasFDerivAt⟩

/-- **The directional form of the boundary condition** (more general than [R, Lemma 26.2][R]), point
by point and in a normed space: let `f` be proper and convex, differentiable in the interior `C` of
its domain, `a ∈ C` and `x` in the closure of `C`. Then `‖f'(y)‖ → ∞` as `y → x` in `C` iff the
slope `f'(x + t (a - x)) (a - x)` tends to `-∞` as `t → 0+`. In [R] `x` runs through the boundary
points of `C` and `a` through `C`; here one `a` is enough. -/
theorem ConvexFun.tendsto_norm_fderiv_atTop_iff (hf : ConvexFun f) (hp : IsProper f)
    (hd : ∀ y ∈ interior (effectiveDomain f), DifferentiableAt ℝ (fun y ↦ (f y).toReal) y)
    (ha : a ∈ interior (effectiveDomain f)) (hx : x ∈ closure (interior (effectiveDomain f))) :
    Tendsto (fun y ↦ ‖fderiv ℝ (fun z ↦ (f z).toReal) y‖) (𝓝[interior (effectiveDomain f)] x)
        atTop ↔
      Tendsto (fun t : ℝ ↦ fderiv ℝ (fun z ↦ (f z).toReal) (x + t • (a - x)) (a - x)) (𝓝[>] 0)
        atBot := by
  have hC := hf.convex_effectiveDomain
  have hseg := tendsto_segment hC ha (closure_mono interior_subset hx)
  have hmem := (tendsto_nhdsWithin_iff.1 hseg).2
  set G := fderiv ℝ fun z ↦ (f z).toReal with hG
  have hsub : ∀ z ∈ interior (effectiveDomain f), ∀ y ∈ interior (effectiveDomain f),
      (f z).toReal + G z (y - z) ≤ (f y).toReal := fun z hz y hy ↦ by
    have h := hf.add_fderiv_le hp hz (hd z hz) y
    rwa [← hp.coe_toReal_of_mem (interior_subset hz), ← hp.coe_toReal_of_mem (interior_subset hy),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  constructor
  · intro h
    obtain ⟨δ, hδ, M, hM⟩ := exists_closedBall_le hp ha (hd a ha)
    refine tendsto_atBot.2 fun K ↦ ?_
    set m := (f a).toReal - |G a (a - x)| with hm
    filter_upwards [(h.comp hseg).eventually_gt_atTop ((M - m + |K|) / δ), hmem,
      Ioo_mem_nhdsGT one_pos] with t h1 h2 ht
    by_contra! hK
    have h3 := mul_norm_le_of_forall_add_le hδ (hp.coe_toReal_of_mem (interior_subset h2)).symm hM
      (hf.add_fderiv_le hp h2 (hd _ h2))
    have h4 := hsub a ha _ h2
    rw [← hG, show a - (x + t • (a - x)) = (1 - t) • (a - x) by module, map_smul, smul_eq_mul] at h3
    rw [show x + t • (a - x) - a = -((1 - t) • (a - x)) by module, map_neg, map_smul,
      smul_eq_mul] at h4
    rw [Function.comp_apply, div_lt_iff₀ hδ] at h1
    have h5 : (1 - t) * G a (a - x) ≤ |G a (a - x)| := by
      nlinarith [le_abs_self (G a (a - x)), abs_nonneg (G a (a - x)), ht.1, ht.2]
    have h6 : -|K| ≤ (1 - t) * G (x + t • (a - x)) (a - x) := by
      have := mul_le_mul_of_nonneg_left hK.le (sub_nonneg.2 ht.2.le)
      nlinarith [neg_abs_le K, abs_nonneg K, ht.1, ht.2]
    linarith
  · intro h
    refine tendsto_atTop.2 fun R ↦ ?_
    by_contra hR
    rw [not_eventually] at hR
    -- the slopes are bounded below by `-R ‖a - x‖`
    have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, -(R * ‖a - x‖) ≤ G (x + t • (a - x)) (a - x) := by
      filter_upwards [hmem, self_mem_nhdsWithin] with t h1 ht
      have ht : 0 < t := ht
      set z := x + t • (a - x) with hz
      have hc : Tendsto (fun y ↦ -(R * ‖z - y‖) - G z (z - y)) (𝓝[interior (effectiveDomain f)] x)
          (𝓝 (-(R * ‖z - x‖) - G z (z - x))) :=
        (Continuous.tendsto (by fun_prop) x).mono_left nhdsWithin_le_nhds
      have h2 : -(R * ‖z - x‖) - G z (z - x) ≤ 0 := by
        by_contra! h3
        obtain ⟨y, h4, h5, h6⟩ := (hR.and_eventually ((hc.eventually (lt_mem_nhds h3)).and
          self_mem_nhdsWithin)).exists
        have h7 := hsub z h1 y h6
        have h8 := hsub y h6 z h1
        rw [← neg_sub z y, map_neg] at h7
        have h9 : -(R * ‖z - y‖) ≤ G y (z - y) := by
          have := (abs_le.1 ((G y).le_opNorm (z - y))).1
          have := mul_le_mul_of_nonneg_right (not_le.1 h4).le (norm_nonneg (z - y))
          linarith
        linarith
      rw [show z - x = t • (a - x) by rw [hz]; abel, map_smul, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg ht.le] at h2
      exact le_of_mul_le_mul_left (by linarith) ht
    obtain ⟨t, h1, h2⟩ := (hbd.and (h.eventually_lt_atBot (-(R * ‖a - x‖)))).exists
    linarith

/-- The domain of `φ + ι_s` for a real valued `φ` is `s`. -/
theorem effectiveDomain_coe_add_convexIndicator {α : Type*} (φ : α → ℝ) (s : Set α) :
    effectiveDomain ((fun x ↦ (φ x : EReal)) + convexIndicator s) = s := by
  ext x
  by_cases hx : x ∈ s
  · simp [mem_effectiveDomain, hx]
  · simp [mem_effectiveDomain, hx]

omit [NormedSpace ℝ E] in
/-- In the interior of `s` the real values of `φ + ι_s` are those of `φ`, also near the point. -/
theorem eventuallyEq_toReal_coe_add_convexIndicator {φ : E → ℝ} {s : Set E}
    (hx : x ∈ interior s) :
    (fun y ↦ (((fun x ↦ (φ x : EReal)) + convexIndicator s) y).toReal) =ᶠ[𝓝 x] φ := by
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
  rw [Pi.add_apply, convexIndicator_of_mem hy, add_zero, EReal.toReal_coe]

/-- **Essential smoothness of a real function on a set**: for `φ : E → ℝ` and `s ⊆ E`, the function
`φ + ι_s` (`φ` on `s`, `⊤` elsewhere) is essentially smooth if `φ` is convex on `s`, the interior of
`s` is not empty, `φ` is differentiable there and `‖φ'(y)‖ → ∞` at the boundary points of the
interior. -/
theorem isEssentiallySmooth_coe_add_convexIndicator {φ : E → ℝ} {s : Set E}
    (hφ : ConvexOn ℝ s φ) (hne : (interior s).Nonempty)
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ φ x)
    (hb : ∀ x ∈ frontier (interior s), Tendsto (fun y ↦ ‖fderiv ℝ φ y‖) (𝓝[interior s] x) atTop) :
    IsEssentiallySmooth ((fun x ↦ (φ x : EReal)) + convexIndicator s) := by
  have hdom := effectiveDomain_coe_add_convexIndicator φ s
  refine ⟨convexFun_coe_add_convexIndicator_iff.2 hφ, ⟨fun x ↦ ?_, ?_⟩, by rwa [hdom],
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ s
    · rw [Pi.add_apply, convexIndicator_of_mem hx, add_zero]
      exact EReal.bot_lt_coe _
    · rw [Pi.add_apply, convexIndicator_of_notMem hx, EReal.coe_add_top]
      exact bot_lt_top
  · rw [hdom]
    exact hne.mono interior_subset
  · rw [hdom] at hx
    exact (hd x hx).congr_of_eventuallyEq (eventuallyEq_toReal_coe_add_convexIndicator hx)
  · rw [hdom] at hx ⊢
    refine (hb x hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [(eventuallyEq_toReal_coe_add_convexIndicator hy).fderiv_eq]

/-- A real valued convex function that is differentiable everywhere is essentially smooth
([R, Section 26][R], the remark after the definition), in every normed space. -/
theorem isEssentiallySmooth_coe {φ : E → ℝ} (hφ : ConvexOn ℝ univ φ) (hd : Differentiable ℝ φ) :
    IsEssentiallySmooth fun x ↦ (φ x : EReal) := by
  have h := isEssentiallySmooth_coe_add_convexIndicator hφ (by simp) (fun x _ ↦ hd x) (by simp)
  simpa using h

end Normed

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal} {u v x : H}

/-- A subgradient `u` as the functional `⟪u, ·⟫`. -/
theorem HasSubgradientAt.add_innerSL_le (hu : HasSubgradientAt f u x) (y : H) :
    f x + (innerSL ℝ u (y - x) : ℝ) ≤ f y := by
  rw [innerSL_apply_apply, real_inner_comm]
  exact hu.le y

/-- The points where `u` is a subgradient of a proper lower semicontinuous convex `f` form the
subdifferential of `f*` at `u`: `∂f* = (∂f)⁻¹` ([BC, Corollary 16.30][BC],
[R, Corollary 23.5.1][R]). -/
theorem ConvexFun.setOf_mem_subdifferential_eq [CompleteSpace H] (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) (u : H) :
    {x | u ∈ subdifferential f x} = subdifferential (fenchelConjugate f) u := by
  by_cases hb : ∀ x, f x ≠ ⊥
  · exact Set.ext fun _ ↦ (hf.hasSubgradientAt_fenchelConjugate_iff hl hb).symm
  · push Not at hb
    obtain ⟨z, hz⟩ := hb
    ext x
    exact iff_of_false (fun h ↦ (HasSubgradientAt.isProper h).ne_bot z hz) fun h ↦
      (HasSubgradientAt.mem_effectiveDomain h).ne (fenchelConjugate_eq_top_of_eq_bot hz u)

section Gradient

variable [CompleteSpace H]

/-- The norm of the gradient is the norm of the derivative. -/
theorem norm_gradient_eq_norm_fderiv (φ : H → ℝ) (x : H) : ‖∇ φ x‖ = ‖fderiv ℝ φ x‖ :=
  (InnerProductSpace.toDual ℝ H).symm.norm_map _

/-- **Essential smoothness with gradients and sequences**, the form of the definition in
[R, Section 26][R]: `f` is proper and convex, `C = int (dom f)` is not empty, `f` is differentiable
in `C`, and `‖∇f (y k)‖ → ∞` for every sequence `y k ∈ C` that converges to a boundary point
of `C`. -/
theorem isEssentiallySmooth_iff_forall_seq :
    IsEssentiallySmooth f ↔ ConvexFun f ∧ IsProper f ∧ (interior (effectiveDomain f)).Nonempty ∧
      (∀ x ∈ interior (effectiveDomain f), DifferentiableAt ℝ (fun y ↦ (f y).toReal) x) ∧
      ∀ y : ℕ → H, (∀ k, y k ∈ interior (effectiveDomain f)) →
        ∀ x ∈ frontier (interior (effectiveDomain f)), Tendsto y atTop (𝓝 x) →
          Tendsto (fun k ↦ ‖∇ (fun z ↦ (f z).toReal) (y k)‖) atTop atTop := by
  simp only [norm_gradient_eq_norm_fderiv]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, fun y hy x hx h ↦ (h5 x hx).comp
      (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hy⟩)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, fun x hx ↦ tendsto_of_seq_tendsto fun y hy ↦ ?_⟩
    obtain ⟨hy1, hy2⟩ := tendsto_nhdsWithin_iff.1 hy
    obtain ⟨N, hN⟩ := eventually_atTop.1 hy2
    exact (tendsto_add_atTop_iff_nat N).1 (h5 (fun k ↦ y (k + N)) (fun k ↦ hN _ (by omega)) x hx
      ((tendsto_add_atTop_iff_nat N).2 hy1))

/-- At an interior point of the domain where a proper convex function is differentiable, the
gradient is the only subgradient (part of [R, Theorem 25.1][R]). -/
theorem ConvexFun.subdifferential_eq_singleton_gradient (hf : ConvexFun f) (hp : IsProper f)
    (hx : x ∈ interior (effectiveDomain f)) (hd : DifferentiableAt ℝ (fun y ↦ (f y).toReal) x) :
    subdifferential f x = {∇ (fun y ↦ (f y).toReal) x} := by
  refine Subset.antisymm (fun u hu ↦ ?_) (singleton_subset_iff.2 ?_)
  · have h := eq_of_forall_add_le_of_hasFDerivAt hp hx hd.hasFDerivAt
      (HasSubgradientAt.add_innerSL_le hu)
    rw [mem_singleton_iff, gradient, ← h]
    exact ((InnerProductSpace.toDual ℝ H).symm_apply_apply u).symm
  · refine hp.hasSubgradientAt_iff.2 fun y ↦ ?_
    have h := hf.add_fderiv_le hp hx hd y
    rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm] at h

/-- **The subdifferential of a differentiable function under constraints at an interior point**: if
`φ` is convex on `C` and has the gradient `g` at an interior point `x` of `C`, then
`∂(φ + ι_C) x = {g}`. With this the multiplier theorems of `ConvexAnalysis.PolyhedralOptimality`,
which end with a subgradient of `φ + ι_C`, become equations with the gradient; an example is the
negative entropy with `C` the nonnegative orthant and `x` a positive vector. -/
theorem subdifferential_coe_add_convexIndicator_eq_singleton_of_hasGradientAt {C : Set H}
    {φ : H → ℝ} {g : H} (hφ : ConvexOn ℝ C φ) (hx : x ∈ interior C) (hg : HasGradientAt φ g x) :
    subdifferential ((fun y ↦ (φ y : EReal)) + convexIndicator C) x = {g} := by
  set F : H → EReal := (fun y ↦ (φ y : EReal)) + convexIndicator C
  have hF : ∀ y ∈ C, F y = φ y := fun y hy ↦ by simp [F, hy]
  have hdom : effectiveDomain F = C := by
    ext y
    by_cases hy : y ∈ C
    · simp [mem_effectiveDomain, hF y hy, hy]
    · simp [mem_effectiveDomain, F, hy]
  have hg' : HasGradientAt (fun y ↦ (F y).toReal) g x := hg.congr_of_eventuallyEq <| by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    rw [hF y hy, EReal.toReal_coe]
  have hp : IsProper F := ⟨fun y ↦ by
    by_cases hy : y ∈ C
    · simp [hF y hy]
    · simp [F, hy], x, by rw [hdom]; exact interior_subset hx⟩
  rw [(convexFun_coe_add_convexIndicator_iff.2 hφ).subdifferential_eq_singleton_gradient hp
    (by rwa [hdom]) hg'.differentiableAt, hg'.gradient]

/-- **The subdifferential of an essentially smooth function is its gradient in the interior of the
domain** (part of [R, Theorem 26.1][R]). No lower semicontinuity and no finite dimension is
needed. -/
theorem IsEssentiallySmooth.subdifferential_eq_singleton (hf : IsEssentiallySmooth f)
    (hx : x ∈ interior (effectiveDomain f)) :
    subdifferential f x = {∇ (fun y ↦ (f y).toReal) x} :=
  hf.convexFun.subdifferential_eq_singleton_gradient hf.isProper hx (hf.differentiableAt x hx)

omit [CompleteSpace H] in
/-- **An essentially smooth function has no subgradient outside the interior of its domain** (part
of [R, Theorem 26.1][R]). No lower semicontinuity and no finite dimension is needed. -/
theorem IsEssentiallySmooth.subdifferential_eq_empty (hf : IsEssentiallySmooth f)
    (hx : x ∉ interior (effectiveDomain f)) : subdifferential f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hu ↦
    hx (hf.mem_interior_and_eq_fderiv (HasSubgradientAt.add_innerSL_le hu)).1

omit [CompleteSpace H] in
/-- The subdifferential of an essentially smooth function has at most one element at each point
(part of [R, Theorem 26.1][R]). -/
theorem IsEssentiallySmooth.subsingleton_subdifferential (hf : IsEssentiallySmooth f) (x : H) :
    (subdifferential f x).Subsingleton := fun u hu v hv ↦ by
  have h1 := (hf.mem_interior_and_eq_fderiv (HasSubgradientAt.add_innerSL_le hu)).2
  have h2 := (hf.mem_interior_and_eq_fderiv (HasSubgradientAt.add_innerSL_le hv)).2
  exact innerSL_inj.1 (h1.trans h2.symm)

/-- The domain of the subdifferential of an essentially smooth function is the interior of its
domain (part of [R, Theorem 26.1][R]). -/
theorem IsEssentiallySmooth.setOf_nonempty_subdifferential (hf : IsEssentiallySmooth f) :
    {x | (subdifferential f x).Nonempty} = interior (effectiveDomain f) := by
  ext x
  by_cases hx : x ∈ interior (effectiveDomain f)
  · simp [hf.subdifferential_eq_singleton hx, hx]
  · simp [hf.subdifferential_eq_empty hx, hx]

/-- For an essentially smooth function, `u ∈ ∂f x` iff `x` is an interior point of the domain with
`∇f x = u`. -/
theorem IsEssentiallySmooth.mem_subdifferential_iff (hf : IsEssentiallySmooth f) :
    u ∈ subdifferential f x ↔
      x ∈ interior (effectiveDomain f) ∧ ∇ (fun y ↦ (f y).toReal) x = u := by
  by_cases hx : x ∈ interior (effectiveDomain f)
  · rw [hf.subdifferential_eq_singleton hx, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨hx, h.symm⟩, fun h ↦ h.2.symm⟩
  · rw [hf.subdifferential_eq_empty hx]
    simp [hx]

/-- **[R, Lemma 26.2][R]**, in a Hilbert space: let `f` be proper and convex, with `C = int (dom f)`
not empty and `f` differentiable in `C`. Then the gradients blow up at the boundary of `C`, that is,
`f` is essentially smooth, iff `⟪∇f (x + t (a - x)), a - x⟫ → -∞` as `t → 0+` for every `a ∈ C` and
every boundary point `x` of `C`. The inner product is the directional derivative
`f'(x + t (a - x); a - x)` of [R]. For a single boundary point see
`ConvexAnalysis.ConvexFun.tendsto_norm_fderiv_atTop_iff`. -/
theorem ConvexFun.isEssentiallySmooth_iff_tendsto_inner (hf : ConvexFun f) (hp : IsProper f)
    (hne : (interior (effectiveDomain f)).Nonempty)
    (hd : ∀ y ∈ interior (effectiveDomain f), DifferentiableAt ℝ (fun y ↦ (f y).toReal) y) :
    IsEssentiallySmooth f ↔ ∀ a ∈ interior (effectiveDomain f),
      ∀ x ∈ frontier (interior (effectiveDomain f)),
        Tendsto (fun t : ℝ ↦ ⟪∇ (fun y ↦ (f y).toReal) (x + t • (a - x)), a - x⟫_ℝ) (𝓝[>] 0)
          atBot := by
  simp only [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  constructor
  · intro h a ha x hx
    exact (hf.tendsto_norm_fderiv_atTop_iff hp hd ha (frontier_subset_closure hx)).1
      (h.tendsto_norm_fderiv x hx)
  · intro h
    obtain ⟨a, ha⟩ := hne
    exact ⟨hf, hp, ⟨a, ha⟩, hd, fun x hx ↦
      (hf.tendsto_norm_fderiv_atTop_iff hp hd ha (frontier_subset_closure hx)).2 (h a ha x hx)⟩

end Gradient

/-! ### Uniqueness of subgradients in finite dimension -/

section FiniteDimensional

variable [FiniteDimensional ℝ H]

/-- **A point outside the interior of a nonempty convex set has a normal vector** in finite
dimension [Beck, Theorem 3.13][Beck]: there is `n ≠ 0` with `⟪y - x, n⟫ ≤ 0` for all `y ∈ C`
(variant of [R, Corollary 11.6.1][R], which is for boundary points in every convex set). -/
theorem Convex.exists_ne_zero_forall_inner_sub_nonpos {C : Set H} (hC : Convex ℝ C)
    (hne : C.Nonempty) (hx : x ∉ interior C) : ∃ n ≠ 0, ∀ y ∈ C, ⟪y - x, n⟫_ℝ ≤ 0 := by
  rcases (interior C).eq_empty_or_nonempty with hi | ⟨a, ha⟩
  · -- `C` lies in a hyperplane
    obtain ⟨c, hc⟩ := hne
    have h1 : affineSpan ℝ C ≠ ⊤ := fun h ↦ by
      have := hC.interior_nonempty_iff_affineSpan_eq_top.2 h
      rw [hi] at this
      exact this.ne_empty rfl
    have h2 : (affineSpan ℝ C).direction ≠ ⊤ := fun h ↦
      h1 ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨c, subset_affineSpan ℝ C hc⟩).1 h)
    obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.orthogonal_eq_bot_iff.1 h2)
    have h3 : ∀ y ∈ C, ⟪y - x, n⟫_ℝ = ⟪c - x, n⟫_ℝ := fun y hy ↦ by
      have h := Submodule.inner_right_of_mem_orthogonal (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ C hy) (subset_affineSpan ℝ C hc)) hn
      rw [vsub_eq_sub, ← sub_sub_sub_cancel_right y c x, inner_sub_left] at h
      linarith
    rcases le_total ⟪c - x, n⟫_ℝ 0 with h | h
    · exact ⟨n, hn0, fun y hy ↦ (h3 y hy).trans_le h⟩
    · exact ⟨-n, neg_ne_zero.2 hn0, fun y hy ↦ by rw [inner_neg_right, h3 y hy]; linarith⟩
  · obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hx
    have hn : ∀ y, ⟪y, (InnerProductSpace.toDual ℝ H).symm φ⟫_ℝ = φ y := fun y ↦ by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    refine ⟨(InnerProductSpace.toDual ℝ H).symm φ, fun h ↦ ?_, fun y hy ↦ ?_⟩
    · have h1 := hφ a ha
      rw [← hn, ← hn, h, inner_zero_right, inner_zero_right] at h1
      exact h1.false
    · have h1 : closure (interior C) ⊆ {y | φ y ≤ φ x} :=
        closure_minimal (fun y hy ↦ (hφ y hy).le) (isClosed_le φ.continuous continuous_const)
      rw [hC.closure_interior_eq_closure_of_nonempty_interior ⟨a, ha⟩] at h1
      have h2 : φ y ≤ φ x := h1 (subset_closure hy)
      rw [hn, map_sub]
      linarith

omit [FiniteDimensional ℝ H] in
/-- Adding a normal vector of the domain to a subgradient gives a subgradient. -/
theorem HasSubgradientAt.add_of_forall_inner_sub_nonpos {n : H} (hu : HasSubgradientAt f u x)
    (hn : ∀ y ∈ effectiveDomain f, ⟪y - x, n⟫_ℝ ≤ 0) : HasSubgradientAt f (u + n) x := by
  have hp := hu.isProper
  refine hp.hasSubgradientAt_iff.2 fun y ↦ ?_
  by_cases hy : y ∈ effectiveDomain f
  · refine le_trans ?_ (hu.le y)
    gcongr
    rw [inner_add_right]
    linarith [hn y hy]
  · rw [ConvexAnalysis.mem_effectiveDomain, not_lt, top_le_iff] at hy
    rw [hy]
    exact le_top

/-- In finite dimension, a convex function with exactly one subgradient at `x` is finite near `x`:
otherwise a normal vector of the domain at `x` could be added to the subgradient. -/
theorem ConvexFun.mem_interior_of_subsingleton_subdifferential (hf : ConvexFun f)
    (hu : u ∈ subdifferential f x) (hs : (subdifferential f x).Subsingleton) :
    x ∈ interior (effectiveDomain f) := by
  by_contra hx
  obtain ⟨n, hn, h⟩ := Convex.exists_ne_zero_forall_inner_sub_nonpos hf.convex_effectiveDomain
    ⟨x, HasSubgradientAt.mem_effectiveDomain hu⟩ hx
  exact hn (add_eq_left.1 (hs (HasSubgradientAt.add_of_forall_inner_sub_nonpos hu h) hu))

/-- **The subdifferential is locally bounded in the interior of the domain** (part of
[R, Theorem 24.7][R]): the subgradients at all points near `x ∈ int (dom f)` have a common bound. -/
theorem ConvexFun.exists_eventually_norm_le_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) :
    ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ v ∈ subdifferential f y, ‖v‖ ≤ R := by
  by_cases hp : IsProper f
  swap
  · exact ⟨0, Eventually.of_forall fun y v hv ↦ absurd (HasSubgradientAt.isProper hv) hp⟩
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_of_mem_interior hx
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 hM
  have h2 : ∀ᶠ y in 𝓝 x, (((f x).toReal - 1 : ℝ) : EReal) < f y :=
    (hf.continuousAt_of_mem_interior hx).eventually (lt_mem_nhds (by
      nth_rw 2 [← hp.coe_toReal_of_mem (interior_subset hx)]
      exact EReal.coe_lt_coe_iff.2 (by linarith)))
  refine ⟨(M - ((f x).toReal - 1)) / (δ / 2), ?_⟩
  filter_upwards [h2, Metric.ball_mem_nhds x (half_pos hδ),
    mem_interior_iff_mem_nhds.1 hx] with y hy hyx hyd v hv
  refine (norm_le_of_mem_subdifferential (half_pos hδ) (fun z hz ↦ h1 z ?_) hv).trans ?_
  · rw [Metric.mem_ball] at *
    linarith [dist_triangle z y x]
  · rw [← hp.coe_toReal_of_mem hyd, EReal.coe_lt_coe_iff] at hy
    gcongr

/-- **Continuity of the subdifferential at a point with one subgradient** (special case of
[R, Corollary 24.5.1][R]): if `u` is the only possible subgradient of `f` at the interior point `x`
of the domain, then all subgradients at the points near `x` are close to `u`. -/
theorem ConvexFun.eventually_forall_norm_sub_lt (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) (hu : subdifferential f x ⊆ {u}) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, ∀ v ∈ subdifferential f y, ‖v - u‖ < ε := by
  obtain ⟨R, hR⟩ := hf.exists_eventually_norm_le_of_mem_interior hx
  by_contra h
  rw [not_eventually] at h
  obtain ⟨y, hy, h1⟩ := exists_seq_forall_of_frequently (h.and_eventually hR)
  have h2 : ∀ k, ∃ v ∈ subdifferential f (y k), ε ≤ ‖v - u‖ := fun k ↦ by
    have := (h1 k).1
    push Not at this
    exact this
  choose v hv hvu using h2
  obtain ⟨v₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : H) R).tendsto_subseq
    fun k ↦ mem_closedBall_zero_iff.2 ((h1 k).2 (v k) (hv k))
  have h3 := hasSubgradientAt_of_tendsto
    (hf.continuousAt_of_mem_interior hx).lowerSemicontinuousAt (hy.comp hφ.tendsto_atTop) hlim
    (Eventually.of_forall fun k ↦ hv (φ k))
  have h4 : ε ≤ ‖v₀ - u‖ := ge_of_tendsto (hlim.sub_const u).norm
    (Eventually.of_forall fun k ↦ hvu (φ k))
  rw [hu h3, sub_self, norm_zero] at h4
  linarith

/-- **A convex function with exactly one subgradient is differentiable** (part of
[R, Theorem 25.1][R]): in finite dimension, if `∂f x = {u}`, then `x` is an interior point of
`dom f` and `u` is the gradient of `f` at `x`. -/
theorem ConvexFun.hasGradientAt_of_subdifferential_eq_singleton (hf : ConvexFun f)
    (hu : subdifferential f x = {u}) :
    x ∈ interior (effectiveDomain f) ∧ HasGradientAt (fun y ↦ (f y).toReal) u x := by
  have hu' : HasSubgradientAt f u x := by
    rw [← mem_subdifferential, hu]
    exact rfl
  have hp := hu'.isProper
  have hx := hf.mem_interior_of_subsingleton_subdifferential hu' (hu ▸ subsingleton_singleton)
  refine ⟨hx, ?_⟩
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hf.eventually_forall_norm_sub_lt hx hu.subset hε,
    isOpen_interior.mem_nhds hx] with y hy hyi
  obtain ⟨v, hv⟩ := hf.nonempty_subdifferential_of_mem_interior hyi (hp.1 y)
  have h1 := hu'.le y
  have h2 := HasSubgradientAt.le hv x
  rw [← hp.coe_toReal_of_mem (interior_subset hx), ← hp.coe_toReal_of_mem (interior_subset hyi),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  rw [← neg_sub y x, inner_neg_left] at h2
  have h3 : ⟪y - x, v - u⟫_ℝ ≤ ε * ‖y - x‖ := by
    have := real_inner_le_norm (y - x) (v - u)
    nlinarith [hy v hv, norm_nonneg (y - x)]
  rw [inner_sub_right] at h3
  rw [real_inner_comm, Real.norm_eq_abs, abs_le]
  constructor
  · have := mul_nonneg hε.le (norm_nonneg (y - x))
    linarith
  · linarith

/-- **The gradient of a convex function is continuous** in the interior of the domain, if the
function is differentiable there (part of [R, Theorem 25.5][R]); finite dimension. -/
theorem ConvexFun.continuousOn_gradient (hf : ConvexFun f) (hp : IsProper f)
    (hd : ∀ x ∈ interior (effectiveDomain f), DifferentiableAt ℝ (fun y ↦ (f y).toReal) x) :
    ContinuousOn (∇ fun y ↦ (f y).toReal) (interior (effectiveDomain f)) := by
  refine fun x hx ↦ ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
  filter_upwards [hf.eventually_forall_norm_sub_lt hx
    (hf.subdifferential_eq_singleton_gradient hp hx (hd x hx)).subset hε,
    isOpen_interior.mem_nhds hx] with y hy hyi
  rw [dist_eq_norm]
  exact hy _ (by
    rw [hf.subdifferential_eq_singleton_gradient hp hyi (hd y hyi)]
    exact mem_singleton_self _)

/-- **[R, Theorem 26.1][R]**: the subdifferential of a proper lower semicontinuous convex function
on a finite-dimensional space has at most one element at each point iff the function is essentially
smooth. In this case it is `{∇f x}` in the interior of the domain and empty elsewhere
(`ConvexAnalysis.IsEssentiallySmooth.subdifferential_eq_singleton`,
`ConvexAnalysis.IsEssentiallySmooth.subdifferential_eq_empty`). -/
theorem ConvexFun.isEssentiallySmooth_iff_forall_subsingleton (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) (hp : IsProper f) :
    IsEssentiallySmooth f ↔ ∀ x, (subdifferential f x).Subsingleton := by
  refine ⟨fun h ↦ h.subsingleton_subdifferential, fun hs ↦ ?_⟩
  have hd : ∀ x ∈ interior (effectiveDomain f),
      DifferentiableAt ℝ (fun y ↦ (f y).toReal) x := fun x hx ↦ by
    obtain ⟨u, hu⟩ := hf.nonempty_subdifferential_of_mem_interior hx (hp.1 x)
    exact (hf.hasGradientAt_of_subdifferential_eq_singleton
      ((hs x).eq_singleton_of_mem hu)).2.differentiableAt
  refine isEssentiallySmooth_iff_forall_seq.2 ⟨hf, hp, ?_, hd, fun y hy x hx hyx ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hp.nonempty_effectiveDomain
    obtain ⟨x, u, hu⟩ := closure_nonempty_iff.1
      ⟨z, hf.effectiveDomain_subset_closure_setOf_nonempty_subdifferential hl hp.ne_bot hz⟩
    exact ⟨x, hf.mem_interior_of_subsingleton_subdifferential hu (hs x)⟩
  · refine tendsto_atTop.2 fun R ↦ ?_
    by_contra h
    obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
    obtain ⟨v₀, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : H) R).tendsto_subseq
      fun k ↦ mem_closedBall_zero_iff.2 (not_le.1 (h1 k)).le
    have h2 := hasSubgradientAt_of_tendsto (hl x)
      (hyx.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)) hlim (Eventually.of_forall fun k ↦ by
        rw [← mem_subdifferential, Function.comp_apply, Function.comp_apply,
          hf.subdifferential_eq_singleton_gradient hp (hy _) (hd _ (hy _))]
        exact mem_singleton_self _)
    rw [frontier, interior_interior] at hx
    exact hx.2 (hf.mem_interior_of_subsingleton_subdifferential h2 (hs x))

end FiniteDimensional

/-! ### Essentially strictly convex functions -/

/-- A convex function `f : H → EReal` is **essentially strictly convex** [R, Section 26][R] if it is
proper and strictly convex on every convex set of points where it has subgradients. The set of all
these points need not be convex. -/
structure IsEssentiallyStrictlyConvex (f : H → EReal) : Prop where
  /-- The function is convex. -/
  convexFun : ConvexFun f
  /-- The function is proper. -/
  isProper : IsProper f
  /-- The function is strictly convex on the convex subsets of `dom ∂f`. -/
  strictConvexOn : ∀ S ⊆ {x | (subdifferential f x).Nonempty}, Convex ℝ S →
    StrictConvexOn ℝ S fun x ↦ (f x).toReal

/-- A common subgradient at two points is a subgradient on the whole segment. -/
theorem ConvexFun.hasSubgradientAt_of_mem_segment (hf : ConvexFun f) {y z : H}
    (hx : HasSubgradientAt f u x) (hy : HasSubgradientAt f u y) (hz : z ∈ segment ℝ x y) :
    HasSubgradientAt f u z ∧ (f z).toReal = (f x).toReal + ⟪z - x, u⟫_ℝ := by
  have hp := hx.isProper
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  obtain ⟨r, hr⟩ := hx.exists_coe
  obtain ⟨s, hs⟩ := hy.exists_coe
  have hxy := hx.le y
  have hyx := hy.le x
  rw [hr, hs, ← EReal.coe_add, EReal.coe_le_coe_iff] at hxy hyx
  have hle := hf.apply_smul_add_smul_le hr.le hs.le ha hb hab
  have hge := hx.le (a • x + b • y)
  have hz : a • x + b • y - x = b • (y - x) := by
    obtain rfl : a = 1 - b := by linarith
    module
  rw [← neg_sub y x, inner_neg_left] at hyx
  have hs' : s = r + ⟪y - x, u⟫_ℝ := by linarith
  have hval : f (a • x + b • y) = ((r + b * ⟪y - x, u⟫_ℝ : ℝ) : EReal) := by
    refine le_antisymm (hle.trans_eq ?_) (le_trans (le_of_eq ?_) hge)
    · rw [hs']
      congr 1
      obtain rfl : a = 1 - b := by linarith
      ring
    · rw [hr, hz, real_inner_smul_left, EReal.coe_add]
  refine ⟨hp.hasSubgradientAt_iff.2 fun w ↦ (le_of_eq ?_).trans (hx.le w), ?_⟩
  · rw [hval, hr, ← EReal.coe_add, ← EReal.coe_add,
      show w - (a • x + b • y) = (w - x) - (a • x + b • y - x) by abel, hz,
      inner_sub_left (w - x), real_inner_smul_left]
    congr 1
    ring
  · rw [hval, hr, EReal.toReal_coe, EReal.toReal_coe, hz, real_inner_smul_left]

/-- **Essential strict convexity means that no two points have a common subgradient** (key step of
[R, Theorem 26.3][R]), in every inner product space. -/
theorem ConvexFun.isEssentiallyStrictlyConvex_iff_forall_subsingleton (hf : ConvexFun f)
    (hp : IsProper f) :
    IsEssentiallyStrictlyConvex f ↔ ∀ u, {x | u ∈ subdifferential f x}.Subsingleton := by
  constructor
  · intro h u x hx y hy
    by_contra hxy
    have hseg := fun z hz ↦ hf.hasSubgradientAt_of_mem_segment (z := z) hx hy hz
    have h1 := (h.strictConvexOn (segment ℝ x y) (fun z hz ↦ ⟨u, (hseg z hz).1⟩)
      (convex_segment x y)).2 (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) hxy
      (half_pos one_pos) (half_pos one_pos) (add_halves 1)
    have h2 := (hseg _ ⟨1 / 2, 1 / 2, by positivity, by positivity, add_halves 1, rfl⟩).2
    have h3 := (hseg y (right_mem_segment ℝ x y)).2
    simp only [smul_eq_mul] at h1
    rw [h2, h3, show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - x = (1 / 2 : ℝ) • (y - x) by module,
      real_inner_smul_left] at h1
    linarith
  · intro h
    refine ⟨hf, hp, fun S hS hSc ↦ ⟨hSc, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩⟩
    by_contra! hle
    obtain ⟨u, hu⟩ := hS (hSc hx hy ha.le hb.le hab)
    have hdom : ∀ z ∈ S, z ∈ effectiveDomain f := fun z hz ↦
      HasSubgradientAt.mem_effectiveDomain (hS hz).some_mem
    set z := a • x + b • y with hz
    have hzd := HasSubgradientAt.mem_effectiveDomain hu
    have hux := hu.le x
    have huy := hu.le y
    rw [← hp.coe_toReal_of_mem hzd, ← hp.coe_toReal_of_mem (hdom x hx), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hux
    rw [← hp.coe_toReal_of_mem hzd, ← hp.coe_toReal_of_mem (hdom y hy), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at huy
    simp only [smul_eq_mul] at hle
    have h0 : a * ⟪x - z, u⟫_ℝ + b * ⟪y - z, u⟫_ℝ = 0 := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left,
        show a • (x - z) + b • (y - z) = z - (a + b) • z by rw [hz]; module, hab, one_smul,
        sub_self, inner_zero_left]
    -- both inequalities are equalities, so `u` is a subgradient at `x` and at `y`
    have h1 := mul_le_mul_of_nonneg_left hux ha.le
    have h2 := mul_le_mul_of_nonneg_left huy hb.le
    have h3 : (f z).toReal = a * (f z).toReal + b * (f z).toReal := by rw [← add_mul, hab, one_mul]
    have key : ∀ w ∈ S, (f w).toReal = (f z).toReal + ⟪w - z, u⟫_ℝ →
        u ∈ subdifferential f w := fun w hw hwe ↦ hp.hasSubgradientAt_iff.2 fun v ↦ by
      refine (le_of_eq ?_).trans (hu.le v)
      rw [← hp.coe_toReal_of_mem (hdom w hw), ← hp.coe_toReal_of_mem hzd, ← EReal.coe_add,
        ← EReal.coe_add, hwe, show v - z = (w - z) + (v - w) by abel, inner_add_left]
      congr 1
      ring
    refine hxy (h u (key x hx ?_) (key y hy ?_))
    · exact le_antisymm (le_of_mul_le_mul_left (by linarith) ha) hux
    · exact le_antisymm (le_of_mul_le_mul_left (by linarith) hb) huy

section FiniteDimensional

variable [FiniteDimensional ℝ H]

/-- **[R, Theorem 26.3][R]**: a lower semicontinuous convex function on a finite-dimensional space
is essentially strictly convex iff its conjugate is essentially smooth. Properness is not assumed:
both sides include it, and it passes from `f*` to `f`. -/
theorem ConvexFun.isEssentiallySmooth_fenchelConjugate_iff (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) :
    IsEssentiallySmooth (fenchelConjugate f) ↔ IsEssentiallyStrictlyConvex f := by
  by_cases hp : IsProper f
  swap
  · exact iff_of_false (fun h ↦ hp (IsProper.of_fenchelConjugate h.isProper)) fun h ↦ hp h.isProper
  rw [(convexFun_fenchelConjugate f).isEssentiallySmooth_iff_forall_subsingleton
    (lowerSemicontinuous_fenchelConjugate f) (hp.isProper_fenchelConjugate hf hl),
    hf.isEssentiallyStrictlyConvex_iff_forall_subsingleton hp]
  simp only [hf.setOf_mem_subdifferential_eq hl]

/-- [R, Theorem 26.3][R] applied to the conjugate: a lower semicontinuous convex function on a
finite-dimensional space is essentially smooth iff its conjugate is essentially strictly convex. -/
theorem ConvexFun.isEssentiallyStrictlyConvex_fenchelConjugate_iff (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) :
    IsEssentiallyStrictlyConvex (fenchelConjugate f) ↔ IsEssentiallySmooth f := by
  by_cases hp : IsProper f
  swap
  · exact iff_of_false (fun h ↦ hp (IsProper.of_fenchelConjugate h.isProper)) fun h ↦ hp h.isProper
  rw [← (convexFun_fenchelConjugate f).isEssentiallySmooth_fenchelConjugate_iff
    (lowerSemicontinuous_fenchelConjugate f),
    hf.fenchelConjugate_fenchelConjugate_eq hl hp.ne_bot]

/-- **[R, Corollary 26.3.1][R]**: the subdifferential of a proper lower semicontinuous convex
function on a finite-dimensional space is one-to-one (at most one subgradient at each point, and no
common subgradient of two points) iff the function is essentially smooth and strictly convex in the
interior of its domain. -/
theorem ConvexFun.forall_subsingleton_and_iff (hf : ConvexFun f) (hl : LowerSemicontinuous f)
    (hp : IsProper f) :
    ((∀ x, (subdifferential f x).Subsingleton) ∧ ∀ u, {x | u ∈ subdifferential f x}.Subsingleton) ↔
      StrictConvexOn ℝ (interior (effectiveDomain f)) (fun x ↦ (f x).toReal) ∧
        IsEssentiallySmooth f := by
  rw [← hf.isEssentiallySmooth_iff_forall_subsingleton hl hp,
    ← hf.isEssentiallyStrictlyConvex_iff_forall_subsingleton hp, and_comm]
  refine and_congr_left fun h ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ⟨hf, hp, fun S hS hSc ↦ ?_⟩⟩
  · exact h1.strictConvexOn _ h.setOf_nonempty_subdifferential.ge
      hf.convex_effectiveDomain.interior
  · exact h1.subset (hS.trans h.setOf_nonempty_subdifferential.le) hSc

/-- **[R, Corollary 26.3.2][R]**: the infimal convolution `f □ g` of proper lower semicontinuous
convex functions on a finite-dimensional space is essentially smooth if `f` is, provided that the
relative interiors of `dom f*` and `dom g*` have a common point. -/
theorem IsEssentiallySmooth.infimalConvolution (hf : IsEssentiallySmooth f)
    (hfl : LowerSemicontinuous f) (hg : ConvexFun g) (hgl : LowerSemicontinuous g)
    (hgp : IsProper g) (h : (intrinsicInterior ℝ (effectiveDomain (fenchelConjugate f)) ∩
      intrinsicInterior ℝ (effectiveDomain (fenchelConjugate g))).Nonempty) :
    IsEssentiallySmooth (infimalConvolution f g) := by
  have hfc := convexFun_fenchelConjugate f
  have hgc := convexFun_fenchelConjugate g
  have hfcl := lowerSemicontinuous_fenchelConjugate f
  have hgcl := lowerSemicontinuous_fenchelConjugate g
  have hfcp := hf.isProper.isProper_fenchelConjugate hf.convexFun hfl
  have hgcp := hgp.isProper_fenchelConjugate hg hgl
  have hfs := (hf.convexFun.isEssentiallyStrictlyConvex_fenchelConjugate_iff hfl).2 hf
  have hc := hfc.add hgc hfcp.1
  have hp : IsProper (fenchelConjugate f + fenchelConjugate g) := by
    obtain ⟨z, hz1, hz2⟩ := h
    exact ⟨fun u ↦ EReal.bot_lt_add_iff.2 ⟨hfcp.1 u, hgcp.1 u⟩, z,
      EReal.add_lt_top (intrinsicInterior_subset hz1).ne (intrinsicInterior_subset hz2).ne⟩
  rw [infimalConvolution_eq_fenchelConjugate_add_of_zero_mem_strongRelativeInterior hf.convexFun hg
      hfl hgl (zero_mem_strongRelativeInterior_effectiveDomain_sub_of_intrinsicInterior hfc hgc h),
    hc.isEssentiallySmooth_fenchelConjugate_iff (LowerSemicontinuous.add_ereal hfcl hgcl)]
  refine ⟨hc, hp, fun S hS hSc ↦ ?_⟩
  have h1 : ∀ u ∈ S, (subdifferential (fenchelConjugate f) u).Nonempty ∧
      (subdifferential (fenchelConjugate g) u).Nonempty := fun u hu ↦ by
    have := hS hu
    rwa [mem_ofPred_eq, subdifferential_add_of_intrinsicInterior hfc hgc h,
      Set.add_nonempty] at this
  have h2 : ∀ u ∈ S, u ∈ effectiveDomain (fenchelConjugate f) := fun u hu ↦
    HasSubgradientAt.mem_effectiveDomain (h1 u hu).1.some_mem
  have h3 : ∀ u ∈ S, u ∈ effectiveDomain (fenchelConjugate g) := fun u hu ↦
    HasSubgradientAt.mem_effectiveDomain (h1 u hu).2.some_mem
  refine ((hfs.strictConvexOn S (fun u hu ↦ (h1 u hu).1) hSc).add_convexOn
    (hgc.convexOn_toReal hSc h3 fun u _ ↦ hgcp.1 u)).congr fun u hu ↦ ?_
  exact (EReal.toReal_add (h2 u hu).ne (hfcp.ne_bot u) (h3 u hu).ne (hgcp.ne_bot u)).symm

/-- **[R, Corollary 26.3.3][R]**: for a surjective linear map `A` between finite-dimensional spaces
and an essentially smooth lower semicontinuous `f`, the image function
`(A f) y = inf {f x | A x = y}` is essentially smooth, provided that `A† w` lies in the relative
interior of `dom f*` for some `w`. -/
theorem IsEssentiallySmooth.iInf_fiber {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] (hf : IsEssentiallySmooth f) (hfl : LowerSemicontinuous f)
    {A : H →L[ℝ] K} (hA : Function.Surjective A) {w : K}
    (hw : (A†) w ∈ intrinsicInterior ℝ (effectiveDomain (fenchelConjugate f))) :
    IsEssentiallySmooth fun y ↦ ⨅ (x : H) (_ : A x = y), f x := by
  have hfc := convexFun_fenchelConjugate f
  have hfcl := lowerSemicontinuous_fenchelConjugate f
  have hfcp := hf.isProper.isProper_fenchelConjugate hf.convexFun hfl
  have hfs := (hf.convexFun.isEssentiallyStrictlyConvex_fenchelConjugate_iff hfl).2 hf
  have hc : ConvexFun (fenchelConjugate f ∘ (A†)) := hfc.comp_linearMap (A†).toLinearMap
  have hcl : LowerSemicontinuous (fenchelConjugate f ∘ (A†)) := hfcl.comp (A†).continuous
  have hp : IsProper (fenchelConjugate f ∘ (A†)) :=
    ⟨fun u ↦ hfcp.1 _, w, (intrinsicInterior_subset hw : (A†) w ∈ effectiveDomain _)⟩
  have hsri : (0 : H) ∈ strongRelativeInterior
      (effectiveDomain (fenchelConjugate f) - range (A†)) := by
    have := zero_mem_strongRelativeInterior_sub_image_of_intrinsicInterior_image (A†)
      convex_univ hfc.convex_effectiveDomain ⟨_, hw, w, interior_subset_intrinsicInterior
        (by rw [interior_univ]; exact mem_univ w), rfl⟩
    rwa [image_univ] at this
  have hinj : Function.Injective (A†) := fun u v huv ↦ by
    refine ext_inner_left ℝ fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hA y
    rw [← ContinuousLinearMap.adjoint_inner_right, huv, ContinuousLinearMap.adjoint_inner_right]
  have he : (fun y ↦ ⨅ (x : H) (_ : A x = y), f x) =
      fenchelConjugate (fenchelConjugate f ∘ (A†)) := by
    funext y
    rw [fenchelConjugate_comp_eq_iInf_of_zero_mem_strongRelativeInterior hfc hfcl (A†) hsri,
      ContinuousLinearMap.adjoint_adjoint,
      hf.convexFun.fenchelConjugate_fenchelConjugate_eq hfl hf.isProper.ne_bot]
  rw [he, hc.isEssentiallySmooth_fenchelConjugate_iff hcl]
  refine ⟨hc, hp, fun S hS hSc ↦ ⟨hSc, fun u hu v hv huv a b ha hb hab ↦ ?_⟩⟩
  have h1 : (A†) '' S ⊆ {x | (subdifferential (fenchelConjugate f) x).Nonempty} := by
    rintro _ ⟨u, hu, rfl⟩
    have := hS hu
    rw [mem_ofPred_eq, subdifferential_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior
      hfc hfcl _ hsri] at this
    exact this.of_image
  have h2 := (hfs.strictConvexOn _ h1 (hSc.linear_image (A†).toLinearMap)).2
    (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) (hinj.ne huv) ha hb hab
  simpa only [Function.comp_apply, map_add, map_smul] using h2

end FiniteDimensional

end InnerProduct

end ConvexAnalysis
