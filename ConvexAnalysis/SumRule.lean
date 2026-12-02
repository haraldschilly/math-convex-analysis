/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.SubgradientExistence
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The sum rule, the chain rule and the optimality condition

Subdifferential calculus for convex functions on real Hilbert spaces with a continuity
qualification: the sandwich theorem, the rule `∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for a bounded
linear map `A`, with the Moreau–Rockafellar sum rule and the chain rule as special cases, the chain
rule for surjective `A` without qualification, and the optimality condition `0 ∈ ∂f x + N_C x`.

## Main statements

* `ConvexAnalysis.exists_affine_sandwich`: the **sandwich theorem**. If `f + g ∘ A ≥ c` for convex
  `f : H → EReal`, `g : K → EReal`, a bounded linear map `A`, and `g` is bounded above near `A x₀`
  for a point `x₀ ∈ dom f`, then an affine function separates: there are `w : K` and `β : ℝ` with
  `β + ⟪z, w⟫ ≤ g z` for all `z` and `c - β - ⟪A y, w⟫ ≤ f y` for all `y`.
* `ConvexAnalysis.subdifferential_add_comp_continuousLinearMap`: the sum rule with a bounded
  linear map `A : H → K` between Hilbert spaces, `∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for
  convex `f : H → EReal` and `g : K → EReal`, if `g` is continuous at `A x₀` for a point
  `x₀ ∈ dom f` with `A x₀ ∈ dom g`.
* `ConvexAnalysis.subdifferential_comp_continuousLinearMap`: the **chain rule**
  `∂(f ∘ A) x = A† (∂f (A x))` for a convex `f`, if `f` is continuous at a point of `dom f` in the
  range of `A`.
* `ConvexAnalysis.subdifferential_comp_continuousLinearMap_of_surjective`: the chain rule for a
  surjective `A`, for every `f`, with no qualification; it has its own proof, by the open mapping
  theorem and Riesz instead of separation. Corollaries for affine maps and isometries.
* `ConvexAnalysis.normalCone_preimage_singleton`: the normal cone of `{y | A y = b}` is `(ker A)ᗮ`,
  and the range of `A†` in finite dimension
  (`ConvexAnalysis.normalCone_preimage_singleton_eq_range`).
* `ConvexAnalysis.subdifferential_add`: the **Moreau–Rockafellar sum rule**
  `∂(f + g) x = ∂f x + ∂g x` for convex `f`, `g : H → EReal` on a Hilbert space, if `f` is
  continuous at a point of `dom f ∩ dom g`. Variants:
  `ConvexAnalysis.subdifferential_add_of_continuousAt_right` (`g` continuous),
  `ConvexAnalysis.subdifferential_add_of_eventually_le` (`f` bounded above near a point of `dom g`,
  which for convex `f` is the same condition), and
  `ConvexAnalysis.subdifferential_add_of_mem_interior` (finite dimension, a point of
  `interior (dom f) ∩ dom g`), and for lower semicontinuous `g`
  `ConvexAnalysis.subdifferential_add_of_lowerSemicontinuous` (a point of
  `dom f ∩ interior (dom g)`, [BC, Corollary 16.48 (ii)][BC]) and
  `ConvexAnalysis.subdifferential_add_of_effectiveDomain_eq_univ` (`dom g = H`,
  [BC, Corollary 16.48 (iii)][BC]).
* `ConvexAnalysis.subdifferential_add_convexIndicator`: `∂(f + ι_C) x = ∂f x + N_C x`.
* `ConvexAnalysis.isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone`: for a proper convex
  `f` that is continuous at a point of `dom f ∩ C`, a point `x ∈ C` minimizes `f` on `C` iff
  `0 ∈ ∂f x + N_C x` (compare [R, Theorem 27.4][R]).
* `ConvexAnalysis.subdifferential_coe_add_convexIndicator` and
  `ConvexAnalysis.isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone`: the same for a
  continuous convex `f : H → ℝ`.

## Implementation notes

All rules with a qualification are proved once, in
`ConvexAnalysis.subdifferential_add_comp_continuousLinearMap_of_eventually_le`; the sum rule is the
case `A = id` and the chain rule the case `f = 0`. The roles follow [BC, Theorem 16.47][BC]: `f`
lives on `H`, and `g` on `K` carries the continuity condition. The inclusion `⊇` holds for all `f`
and `g`. For `⊆`, let `u` be a subgradient of `f + g ∘ A` at `x`, with value `r`. The sandwich
theorem for `y ↦ f y - ⟪y, u⟫`, `g` and the bound `r - ⟪x, u⟫` gives an affine function `β + ⟪·, w⟫`
below `g` that touches `g` at `A x`, so `w ∈ ∂g (A x)`, and the other half of the sandwich says
`u - A† w ∈ ∂f x`. The sandwich theorem itself separates the interior of `epi g` from the image
under `A × id` of `{(y, t) | f y ≤ c - t}`
(`ConvexAnalysis.ConvexFun.exists_separation_interior_epigraph`); the qualification makes the
separating functional non-vertical.

The continuity condition must be on `g` in `K`; on `f`, or on `g ∘ A` in `H`, the rule fails. With
`A = 0`, `f = 0` and `g t = -√t` (`⊤` for `t < 0`), `∂(f + g ∘ A) 0 = {0}` but `∂g 0 = ∅`.

No properness is assumed: if `f + g ∘ A` has a subgradient anywhere, then `f > ⊥` everywhere, and
`g > ⊥` everywhere because `g` is convex and `A x₀` is an interior point of `dom g`. Nor is lower
semicontinuity assumed; this is the classical form of the theorem with a continuity condition, as
in [ET, Chapter I][ET].

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Theorem 16.47, Corollaries 16.48 and 16.53.
* [I. Ekeland, R. Temam, *Convex Analysis and Variational Problems*][ET], North-Holland, 1976,
  Chapter I.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 23.8, 23.9
  and 27.4.

## Tags

subdifferential, sum rule, chain rule, Moreau–Rockafellar theorem, sandwich theorem, constraint
qualification, normal cone, optimality condition
-/

public section

open Set Filter Topology
open scoped InnerProduct InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section LinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

section Complete

variable [CompleteSpace K]

/-- A subgradient `w` of `f` at `A x` gives the subgradient `A† w` of `f ∘ A` at `x`. -/
theorem HasSubgradientAt.comp_continuousLinearMap {f : K → EReal} {w : K} {x : H}
    (A : H →L[ℝ] K) (h : HasSubgradientAt f w (A x)) :
    HasSubgradientAt (f ∘ A) ((A†) w) x := by
  obtain ⟨r, hr⟩ := h.exists_coe
  rw [hasSubgradientAt_iff_of_eq_coe (f := f ∘ A) hr]
  intro y
  have hy := (hasSubgradientAt_iff_of_eq_coe hr).1 h (A y)
  rw [ContinuousLinearMap.adjoint_inner_right, map_sub]
  exact hy

/-- The easy inclusion of the chain rule, for any `g`: `A† (∂g (A x)) ⊆ ∂(g ∘ A) x`. -/
theorem subset_subdifferential_comp_continuousLinearMap (g : K → EReal) (A : H →L[ℝ] K) (x : H) :
    (A†) '' subdifferential g (A x) ⊆ subdifferential (g ∘ A) x := by
  rintro _ ⟨w, hw, rfl⟩
  exact hw.comp_continuousLinearMap A

/-- The easy inclusion of the sum rule with a linear map, for any `f` and `g`:
`∂f x + A† (∂g (A x)) ⊆ ∂(f + g ∘ A) x`. -/
theorem subset_subdifferential_add_comp_continuousLinearMap (f : H → EReal) (g : K → EReal)
    (A : H →L[ℝ] K) (x : H) :
    subdifferential f x + (A†) '' subdifferential g (A x) ⊆ subdifferential (f + g ∘ A) x := by
  rintro _ ⟨v, hv, _, ⟨w, hw, rfl⟩, rfl⟩
  exact hv.add (hw.comp_continuousLinearMap A)

omit [CompleteSpace H] in
/-- **Sandwich theorem** (Borwein–Lewis; the continuity form of [ET, Chapter I][ET]): if
`c ≤ f y + g (A y)` for all `y`, for convex `f`, `g`
with `g` bounded above near `A x₀` for some `x₀ ∈ dom f`, then there are `w` and `β` with
`β + ⟪z, w⟫ ≤ g z` for all `z` and `c - β - ⟪A y, w⟫ ≤ f y` for all `y`. -/
theorem exists_affine_sandwich {f : H → EReal} {g : K → EReal} (hf : ConvexFun f)
    (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) {c : ℝ}
    (hc : ∀ y, (c : EReal) ≤ f y + g (A y)) :
    ∃ w : K, ∃ β : ℝ, (∀ z, ((β + ⟪z, w⟫_ℝ : ℝ) : EReal) ≤ g z) ∧
      ∀ y, ((c - β - ⟪A y, w⟫_ℝ : ℝ) : EReal) ≤ f y := by
  -- `f` and `g` are greater than `⊥`
  have hb := fun y ↦ EReal.bot_lt_add_iff.1 ((EReal.bot_lt_coe c).trans_le (hc y))
  have hfb : ∀ y, ⊥ < f y := fun y ↦ (hb y).1
  have hint₀ : A x₀ ∈ interior (effectiveDomain g) := by
    rw [mem_interior_iff_mem_nhds]
    exact hM.mono fun z hz ↦ hz.trans_lt (EReal.coe_lt_top M)
  have hgb : ∀ z, ⊥ < g z := hg.bot_lt_of_mem_interior hint₀ (hb x₀).2
  -- the set below `c - f`, mapped to `K × ℝ`
  set B₀ : Set (H × ℝ) := {p | f p.1 ≤ ((c - p.2 : ℝ) : EReal)}
  have hB₀c : Convex ℝ B₀ := by
    intro p hp q hq s t hs ht hst
    have h := hf.apply_smul_add_smul_le (show f p.1 ≤ _ from hp) (show f q.1 ≤ _ from hq) hs ht hst
    show f (s • p + t • q).1 ≤ ((c - (s • p + t • q).2 : ℝ) : EReal)
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    refine h.trans_eq ?_
    congr 1
    obtain rfl : t = 1 - s := by linarith
    ring
  set L : H × ℝ →ₗ[ℝ] K × ℝ := (A : H →ₗ[ℝ] K).prodMap LinearMap.id
  have hL' : ∀ p : H × ℝ, L p = (A p.1, p.2) := fun p ↦ rfl
  set B : Set (K × ℝ) := L '' B₀
  have hBc : Convex ℝ B := hB₀c.linear_image L
  have hdisj : Disjoint (interior (epigraph g)) B := by
    rw [Set.disjoint_left]
    rintro _ hA ⟨⟨y, t⟩, hyB, rfl⟩
    rw [hL'] at hA
    have h1 : g (A y) < t := lt_of_mem_interior_epigraph hA
    have h2 : f y ≤ ((c - t : ℝ) : EReal) := hyB
    obtain ⟨r, hr⟩ : ∃ r : ℝ, g (A y) = r :=
      ⟨_, (EReal.coe_toReal (h1.trans (EReal.coe_lt_top t)).ne (hgb _).ne').symm⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, f y = s :=
      ⟨_, (EReal.coe_toReal (h2.trans_lt (EReal.coe_lt_top _)).ne (hfb y).ne').symm⟩
    have h3 := hc y
    rw [hr, EReal.coe_lt_coe_iff] at h1
    rw [hs, EReal.coe_le_coe_iff] at h2
    rw [hs, hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
    linarith
  -- a non-vertical separating functional, through the point `(A x₀, c - f x₀)` of `B`
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, f x₀ = r := ⟨_, (EReal.coe_toReal hx₀.ne (hfb x₀).ne').symm⟩
  obtain ⟨φ, d, hφ0, hφepi, hφB⟩ := hg.exists_separation_interior_epigraph hM hBc hdisj
    (t₀ := c - r₀) ⟨(x₀, c - r₀), show f x₀ ≤ ((c - (c - r₀) : ℝ) : EReal) by
      rw [hr₀, sub_sub_cancel], hL' _⟩
  set α := φ ((0 : K), (1 : ℝ))
  set v := (InnerProductSpace.toDual ℝ K).symm (φ.comp (ContinuousLinearMap.inl ℝ K ℝ))
  have hsplit : ∀ z s, φ (z, s) = ⟪z, v⟫_ℝ + s * α := fun z s ↦ strongDual_prod_apply_eq_inner φ z s
  have hpos : 0 < -α := neg_pos.2 hφ0
  refine ⟨(-α)⁻¹ • v, (-α)⁻¹ * (-d), fun z ↦ ?_, fun y ↦ ?_⟩
  · refine (le_of_eq ?_).trans (affine_le_of_forall_mem_epigraph_le φ hφ0 hφepi z)
    congr 1
    ring
  · rcases eq_or_ne (f y) ⊤ with h | h
    · rw [h]
      exact le_top
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f y = r := ⟨_, (EReal.coe_toReal h (hfb y).ne').symm⟩
    have hyB : ((A y, c - r) : K × ℝ) ∈ B :=
      ⟨(y, c - r), show f y ≤ ((c - (c - r) : ℝ) : EReal) by rw [hr, sub_sub_cancel], hL' _⟩
    have h1 := hφB _ hyB
    rw [hsplit] at h1
    rw [hr, EReal.coe_le_coe_iff, real_inner_smul_right]
    have h2 : c - r ≤ (-α)⁻¹ * (⟪A y, v⟫_ℝ - d) := by
      rw [le_inv_mul_iff₀ hpos]
      nlinarith
    have e : (-α)⁻¹ * (-d) = -((-α)⁻¹ * d) := by ring
    rw [mul_sub] at h2
    linarith


/-- **Sum rule with a linear map** (Moreau–Rockafellar): for convex `f : H → EReal` and
`g : K → EReal` and a bounded linear map `A : H → K`, if `g` is bounded above near `A x₀` for a
point `x₀ ∈ dom f`, then `∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x`. The sum rule is the
case `A = id`, the chain rule the case `f = 0`. Without lower semicontinuity this is the classical
continuity form [ET, Chapter I][ET]; [BC, Theorem 16.47][BC] states it for lower semicontinuous
functions under weaker qualifications, and [R, Theorem 23.8][R] (sum rule) and
[R, Theorem 23.9][R] (chain rule) give the two special cases on `ℝⁿ` under relative interior
conditions. -/
theorem subdifferential_add_comp_continuousLinearMap_of_eventually_le {f : H → EReal}
    {g : K → EReal} (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) (x : H) :
    subdifferential (f + g ∘ A) x =
      subdifferential f x + (A†) '' subdifferential g (A x) := by
  refine Subset.antisymm (fun u hu ↦ ?_)
    (subset_subdifferential_add_comp_continuousLinearMap f g A x)
  obtain ⟨r, hr⟩ := hu.exists_coe
  have hsub := (hasSubgradientAt_iff_of_eq_coe hr).1 hu
  obtain ⟨b, a, hb, ha⟩ := ereal_exists_coe_of_add_eq_coe (a := f x) (b := g (A x)) hr
  have hab : b + a = r := by
    rw [Pi.add_apply, Function.comp_apply, hb, ha, ← EReal.coe_add] at hr
    exact EReal.coe_injective hr
  -- the sandwich theorem for `f - ⟪·, u⟫` and `g`, with the constant `r - ⟪x, u⟫`
  have hlin : ConvexOn ℝ univ fun y : H ↦ -⟪y, u⟫_ℝ :=
    ⟨convex_univ, fun y _ z _ s t _ _ _ ↦ le_of_eq (by
      simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]; ring)⟩
  have hf₁ : ConvexFun (fun y ↦ f y + ((-⟪y, u⟫_ℝ : ℝ) : EReal)) :=
    hf.add_of_bot_lt_right (convexFun_coe_iff.2 hlin) fun _ ↦ EReal.bot_lt_coe _
  have hc : ∀ y, ((r - ⟪x, u⟫_ℝ : ℝ) : EReal) ≤ f y + ((-⟪y, u⟫_ℝ : ℝ) : EReal) + g (A y) := by
    intro y
    rw [add_right_comm, show ((r - ⟪x, u⟫_ℝ : ℝ) : EReal) =
      ((r + ⟪y - x, u⟫_ℝ : ℝ) : EReal) + ((-⟪y, u⟫_ℝ : ℝ) : EReal) by
        rw [← EReal.coe_add, inner_sub_left]; ring_nf]
    exact add_le_add (hsub y) le_rfl
  obtain ⟨w, β, hgw, hfw⟩ := exists_affine_sandwich hf₁ hg A
    (EReal.add_lt_top hx₀.ne (EReal.coe_ne_top _)) hM hc
  have hβ : β + ⟪A x, w⟫_ℝ = a := by
    have h1 := hgw (A x)
    have h2 := hfw x
    rw [ha, EReal.coe_le_coe_iff] at h1
    rw [hb, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    linarith
  -- `w ∈ ∂g (A x)` and `u - A† w ∈ ∂f x`
  have hgv : HasSubgradientAt g w (A x) := (hasSubgradientAt_iff_of_eq_coe ha).2 fun z ↦
    (le_of_eq (by rw [inner_sub_left]; congr 1; linarith)).trans (hgw z)
  have hfv : HasSubgradientAt f (u - (A†) w) x := (hasSubgradientAt_iff_of_eq_coe hb).2 fun y ↦ by
    have h := add_le_add (hfw y) (le_refl ((⟪y, u⟫_ℝ : ℝ) : EReal))
    rw [add_assoc, ← EReal.coe_add, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
      add_zero] at h
    refine (le_of_eq ?_).trans h
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left,
      inner_sub_left]
    congr 1
    linarith
  exact Set.mem_add.2 ⟨u - (A†) w, hfv, (A†) w, ⟨w, hgv, rfl⟩, sub_add_cancel u _⟩

/-- **Sum rule with a linear map**: for convex `f : H → EReal` and `g : K → EReal` and a bounded
linear map `A`, if `g` is continuous at `A x₀` for a point `x₀ ∈ dom f` with `A x₀ ∈ dom g`, then
`∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x` [ET, Chapter I][ET]; compare
[BC, Theorem 16.47][BC]. -/
theorem subdifferential_add_comp_continuousLinearMap {f : H → EReal} {g : K → EReal}
    (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H} (hx₀f : x₀ ∈ effectiveDomain f)
    (hx₀g : A x₀ ∈ effectiveDomain g) (hgc : ContinuousAt g (A x₀)) (x : H) :
    subdifferential (f + g ∘ A) x =
      subdifferential f x + (A†) '' subdifferential g (A x) := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hgc.upperSemicontinuousAt hx₀g
  exact subdifferential_add_comp_continuousLinearMap_of_eventually_le hf hg A hx₀f hM x

/-- **Chain rule**: for a convex `f : K → EReal` and a bounded linear map `A`, if `f` is bounded
above near a point of the range of `A`, then `∂(f ∘ A) x = A† (∂f (A x))` for every `x`. -/
theorem subdifferential_comp_continuousLinearMap_of_eventually_le {f : K → EReal}
    (hf : ConvexFun f) (A : H →L[ℝ] K) {x₀ : H} {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), f z ≤ M)
    (x : H) : subdifferential (f ∘ A) x = (A†) '' subdifferential f (A x) := by
  have h := subdifferential_add_comp_continuousLinearMap_of_eventually_le convexFun_zero hf A
    (x₀ := x₀) (by simp) hM x
  rwa [zero_add, subdifferential_zero, Set.singleton_zero, zero_add] at h

/-- **Chain rule**: for a convex `f : K → EReal` and a bounded linear map `A`, if `f` is continuous
at a point `A x₀` of its domain, then `∂(f ∘ A) x = A† (∂f (A x))` for every `x`
[ET, Chapter I][ET]; compare [BC, Corollary 16.53][BC] and, on `ℝⁿ` with a relative interior
condition, [R, Theorem 23.9][R]. The hypothesis `A x₀ ∈ dom f` is needed: for
`A t = (t, 0)` and `f (a, b) = -√b` on `{a ≤ 0, b ≥ 0}` (`⊤` elsewhere), `f` is continuous at
`A 1 ∉ dom f`, and `∂(f ∘ A) 0 = [0, ∞)` while `∂f 0 = ∅`. -/
theorem subdifferential_comp_continuousLinearMap {f : K → EReal} (hf : ConvexFun f)
    (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : A x₀ ∈ effectiveDomain f) (hfc : ContinuousAt f (A x₀)) (x : H) :
    subdifferential (f ∘ A) x = (A†) '' subdifferential f (A x) := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc.upperSemicontinuousAt hx₀
  exact subdifferential_comp_continuousLinearMap_of_eventually_le hf A hM x

omit [CompleteSpace H] [CompleteSpace K] in
/-- The normal cone of the affine subspace `{y | A y = b}` at one of its points is the orthogonal
complement of `ker A`. Unless `A = 0`, the indicator of this set is continuous at none of its
points (a proper closed affine subspace has empty interior), so the sum and chain rules above do
not give its subdifferential. -/
theorem normalCone_preimage_singleton (A : H →L[ℝ] K) {b : K} {x : H} (hx : A x = b) :
    normalCone (A ⁻¹' {b}) x = (A.ker)ᗮ := by
  ext u
  simp only [mem_normalCone, mem_preimage, mem_singleton_iff, SetLike.mem_coe,
    Submodule.mem_orthogonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨-, h⟩ z hz
    have h1 := h (x + z) (by rw [map_add, hz, add_zero, hx])
    have h2 := h (x - z) (by rw [map_sub, hz, sub_zero, hx])
    rw [add_sub_cancel_left] at h1
    rw [sub_sub_cancel_left, inner_neg_left] at h2
    linarith
  · intro h
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [h (y - x) (by rw [map_sub, hy, hx, sub_self])]

omit [CompleteSpace H] [CompleteSpace K] in
/-- Every subgradient of `f ∘ A` is orthogonal to `ker A`, for any `f` and `A`: `f ∘ A` is constant
along `ker A`. -/
theorem subdifferential_comp_continuousLinearMap_subset_orthogonal_ker (f : K → EReal)
    (A : H →L[ℝ] K) (x : H) : subdifferential (f ∘ A) x ⊆ (A.ker)ᗮ := by
  intro u hu
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu
  rw [← normalCone_preimage_singleton A rfl]
  refine ⟨rfl, fun y hy ↦ ?_⟩
  have h := (hasSubgradientAt_iff_of_eq_coe hr).1 hu y
  rw [Function.comp_apply, show A y = A x from hy, show f (A x) = r from hr,
    EReal.coe_le_coe_iff] at h
  linarith

/-- **Chain rule for a surjective linear map**, with no qualification and no convexity: if `A` is
surjective, then `∂(f ∘ A) x = A† (∂f (A x))` for every `f : K → EReal`. A subgradient `u` of
`f ∘ A` is orthogonal to `ker A`, so `A y ↦ ⟪y, u⟫` is a well defined linear functional on `K`.
It is bounded by the open mapping theorem, and the vector `w` that represents it (Riesz)
satisfies `A† w = u` and is a subgradient of `f` at `A x`. -/
theorem subdifferential_comp_continuousLinearMap_of_surjective (f : K → EReal) (A : H →L[ℝ] K)
    (hA : Function.Surjective A) (x : H) :
    subdifferential (f ∘ A) x = (A†) '' subdifferential f (A x) := by
  refine subset_antisymm (fun u hu ↦ ?_) (subset_subdifferential_comp_continuousLinearMap f A x)
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu
  have hu' := (hasSubgradientAt_iff_of_eq_coe hr).1 hu
  have hker : ∀ z, A z = 0 → ⟪z, u⟫_ℝ = 0 :=
    Submodule.mem_orthogonal _ _ |>.1
      (subdifferential_comp_continuousLinearMap_subset_orthogonal_ker f A x hu)
  -- the functional `A y ↦ ⟪y, u⟫` on `K`, through a bounded right inverse `g` of `A`
  set g := A.nonlinearRightInverseOfSurjective (LinearMap.range_eq_top.2 hA)
  have hg : ∀ k, A (g k) = k := g.right_inv
  have hgA : ∀ y, ⟪g (A y), u⟫_ℝ = ⟪y, u⟫_ℝ := fun y ↦ by
    simpa [inner_sub_left, sub_eq_zero] using hker (g (A y) - y) (by simp [hg])
  let ψ : K →ₗ[ℝ] ℝ :=
    { toFun := fun k ↦ ⟪g k, u⟫_ℝ
      map_add' := fun k l ↦ by
        simpa [inner_sub_left, inner_add_left, sub_eq_zero] using
          hker (g (k + l) - (g k + g l)) (by simp [hg])
      map_smul' := fun c k ↦ by
        simpa [inner_sub_left, real_inner_smul_left, sub_eq_zero] using
          hker (g (c • k) - c • g k) (by simp [hg]) }
  let ψc : StrongDual ℝ K := ψ.mkContinuous (g.nnNorm * ‖u‖) fun k ↦ by
    change ‖⟪g k, u⟫_ℝ‖ ≤ g.nnNorm * ‖u‖ * ‖k‖
    calc ‖⟪g k, u⟫_ℝ‖ ≤ ‖g k‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ g.nnNorm * ‖k‖ * ‖u‖ := by gcongr; exact g.bound k
      _ = g.nnNorm * ‖u‖ * ‖k‖ := by ring
  set w := (InnerProductSpace.toDual ℝ K).symm ψc
  have hw : ∀ y, ⟪A y, w⟫_ℝ = ⟪y, u⟫_ℝ := fun y ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, LinearMap.mkContinuous_apply]
    exact hgA y
  refine ⟨w, (hasSubgradientAt_iff_of_eq_coe (f := f) (x := A x) hr).2 fun k ↦ ?_, ?_⟩
  · have h := hu' (g k)
    rwa [Function.comp_apply, hg, ← hw, map_sub, hg] at h
  · exact ext_inner_right ℝ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (A y) w, hw, real_inner_comm u y]

/-- The chain rule for an affine map `y ↦ A y + b` with surjective `A`, for every `f`. -/
theorem subdifferential_comp_continuousLinearMap_add_of_surjective (f : K → EReal)
    (A : H →L[ℝ] K) (hA : Function.Surjective A) (b : K) (x : H) :
    subdifferential (fun y ↦ f (A y + b)) x = (A†) '' subdifferential f (A x + b) := by
  have h := subdifferential_comp_continuousLinearMap_of_surjective (fun z ↦ f (z + b)) A hA x
  rwa [subdifferential_comp_add_right] at h

/-- The chain rule for a linear isometry equivalence `e`: `∂(f ∘ e) x = e⁻¹ (∂f (e x))`. -/
theorem subdifferential_comp_linearIsometryEquiv (f : K → EReal) (e : H ≃ₗᵢ[ℝ] K) (x : H) :
    subdifferential (f ∘ e) x = e.symm '' subdifferential f (e x) := by
  have h := subdifferential_comp_continuousLinearMap_of_surjective f
    (e : H →L[ℝ] K) e.surjective x
  rw [LinearIsometryEquiv.adjoint_eq_symm] at h
  exact h

end Complete

/-! In finite dimension `K` is complete, and an interior point of `dom g` suffices. -/

/-- The sum rule with a linear map in finite dimension: it suffices that `A x₀` is an interior
point of `dom g` for some `x₀ ∈ dom f`. -/
theorem subdifferential_add_comp_continuousLinearMap_of_mem_interior [FiniteDimensional ℝ K]
    {f : H → EReal} {g : K → EReal} (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K)
    {x₀ : H} (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : A x₀ ∈ interior (effectiveDomain g))
    (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) := by
  obtain ⟨M, hM⟩ := hg.exists_eventually_le_of_mem_interior hx₀g
  exact subdifferential_add_comp_continuousLinearMap_of_eventually_le hf hg A hx₀f hM x

/-- In finite dimension the normal cone of `{y | A y = b}` is the range of `A†`: the normal
vectors are the vectors `A† ν`, the form in which Lagrange multipliers of equality constraints
appear. -/
theorem normalCone_preimage_singleton_eq_range [FiniteDimensional ℝ K] (A : H →L[ℝ] K) {b : K}
    {x : H} (hx : A x = b) : normalCone (A ⁻¹' {b}) x = Set.range (A†) := by
  rw [normalCone_preimage_singleton A hx, A.orthogonal_ker]
  have hcl : IsClosed (((A†).range : Submodule ℝ H) : Set H) :=
    Submodule.isClosed_of_finiteDimensional _
  rw [hcl.submodule_topologicalClosure_eq]
  ext v
  simp

end LinearMap

section SumRule

variable {f g : H → EReal}

/-- **Sum rule** (Moreau–Rockafellar): for convex `f` and `g`, if `f` is bounded above near a point
`x₀` of `dom g`, then `∂(f + g) x = ∂f x + ∂g x` for every `x`. For convex `f`, being bounded above
near `x₀` is the same as `x₀ ∈ dom f` with `f` continuous at `x₀`
(`ConvexAnalysis.ConvexFun.continuousAt_of_eventually_le`, `subdifferential_add`). -/
theorem subdifferential_add_of_eventually_le (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain g) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  have h := subdifferential_add_comp_continuousLinearMap_of_eventually_le hg hf
    (ContinuousLinearMap.id ℝ H) hx₀ (by simpa using hM) x
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', Function.comp_id,
    Set.image_id, id_eq] at h
  rw [add_comm f g, h, add_comm]

/-- **Sum rule** (Moreau–Rockafellar): for convex `f` and `g`, if `f` is continuous at a point
`x₀ ∈ dom f ∩ dom g`, then `∂(f + g) x = ∂f x + ∂g x` for every `x`. This is the classical form
with a continuity condition and without lower semicontinuity [ET, Chapter I][ET].
[BC, Corollary 16.48][BC] gives the sum rule for lower semicontinuous functions (its parts (ii)
and (iii) are `ConvexAnalysis.subdifferential_add_of_lowerSemicontinuous` and
`ConvexAnalysis.subdifferential_add_of_effectiveDomain_eq_univ`), and
[R, Theorem 23.8][R] proves the rule on `ℝⁿ` under `ri (dom f) ∩ ri (dom g) ≠ ∅`. -/
theorem subdifferential_add (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : x₀ ∈ effectiveDomain g) (hfc : ContinuousAt f x₀)
    (x : H) : subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc.upperSemicontinuousAt hx₀f
  exact subdifferential_add_of_eventually_le hf hg hx₀g hM x

/-- The sum rule with the continuity condition on the second function. -/
theorem subdifferential_add_of_continuousAt_right (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : x₀ ∈ effectiveDomain g) (hgc : ContinuousAt g x₀)
    (x : H) : subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  rw [add_comm f g, subdifferential_add hg hf hx₀g hx₀f hgc x, add_comm]

omit [CompleteSpace H] in
/-- The sum rule in finite dimension: it suffices that some point of `dom g` is an interior point
of `dom f`. -/
theorem subdifferential_add_of_mem_interior [FiniteDimensional ℝ H] (hf : ConvexFun f)
    (hg : ConvexFun g) {x₀ : H} (hx₀f : x₀ ∈ interior (effectiveDomain f))
    (hx₀g : x₀ ∈ effectiveDomain g) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_of_mem_interior hx₀f
  exact subdifferential_add_of_eventually_le hf hg hx₀g hM x

/-- **Sum rule** for a lower semicontinuous function [BC, Corollary 16.48 (ii)][BC]: for convex
`f` and `g` with `g` lower semicontinuous, if `dom f ∩ int dom g ≠ ∅`, then
`∂(f + g) x = ∂f x + ∂g x` for every `x`. [BC] assumes `f`, `g ∈ Γ₀(H)`; here `f` need not be
lower semicontinuous and neither function need be proper. A lower semicontinuous convex function
is bounded above near every interior point of its domain (Baire,
`ConvexAnalysis.ConvexFun.exists_eventually_le_of_lowerSemicontinuous`). -/
theorem subdifferential_add_of_lowerSemicontinuous (hf : ConvexFun f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) {x₀ : H} (hx₀f : x₀ ∈ effectiveDomain f)
    (hx₀g : x₀ ∈ interior (effectiveDomain g)) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  obtain ⟨M, hM⟩ :=
    hg.exists_eventually_le_of_lowerSemicontinuous (hglsc.lowerSemicontinuousOn _) hx₀g
  rw [add_comm f g, subdifferential_add_of_eventually_le hg hf hx₀f hM x, add_comm]

/-- **Sum rule** for a lower semicontinuous function that is finite everywhere
[BC, Corollary 16.48 (iii)][BC]: for convex `f` and `g`, with `g` lower semicontinuous and
`dom g = H`, `∂(f + g) x = ∂f x + ∂g x` for every `x`. If `dom f = ∅`, both sides are empty. -/
theorem subdifferential_add_of_effectiveDomain_eq_univ (hf : ConvexFun f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hdom : effectiveDomain g = univ) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  by_cases hne : (effectiveDomain f).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact subdifferential_add_of_lowerSemicontinuous hf hg hglsc hx₀
      (by rw [hdom, interior_univ]; trivial) x
  · have hfx : f x = ⊤ := by
      by_contra h
      exact hne ⟨x, mem_effectiveDomain.2 (lt_top_iff_ne_top.2 h)⟩
    rw [subdifferential_eq_empty_of_eq_top hfx, Set.empty_add]
    rcases eq_or_ne (g x) ⊥ with hb | hb
    · exact subdifferential_eq_empty_of_eq_bot (by simp [hfx, hb])
    · exact subdifferential_eq_empty_of_eq_top (by simp [hfx, EReal.top_add_of_ne_bot hb])

end SumRule

section Indicator

variable {f : H → EReal} {C : Set H}

/-- **Sum rule** with an indicator function: for a convex `f` and a convex set `C`, if `f` is
continuous at a point of `dom f ∩ C`, then `∂(f + ι_C) x = ∂f x + N_C x` for every `x`. -/
theorem subdifferential_add_convexIndicator (hf : ConvexFun f) (hC : Convex ℝ C) {x₀ : H}
    (hx₀f : x₀ ∈ effectiveDomain f) (hx₀C : x₀ ∈ C) (hfc : ContinuousAt f x₀) (x : H) :
    subdifferential (f + convexIndicator C) x = subdifferential f x + normalCone C x := by
  rw [← subdifferential_convexIndicator]
  exact subdifferential_add hf (convexFun_convexIndicator_iff.2 hC) hx₀f (by simpa using hx₀C)
    hfc x

/-- **Optimality condition for nonsmooth convex problems**: for a proper convex `f` that is
continuous at a point of `dom f ∩ C`, with `C` convex, a point `x ∈ C` minimizes `f` on `C` iff
there is a subgradient `u ∈ ∂f x` with `-u ∈ N_C x`, that is, `0 ∈ ∂f x + N_C x`. Rockafellar
proves this on `ℝⁿ` under the relative interior condition `ri (dom f) ∩ ri C ≠ ∅`, which is
weaker there, or for polyhedral `C` [R, Theorem 27.4][R]. -/
theorem isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone (hf : ConvexFun f)
    (hp : IsProper f) (hC : Convex ℝ C) {x₀ : H} (hx₀f : x₀ ∈ effectiveDomain f) (hx₀C : x₀ ∈ C)
    (hfc : ContinuousAt f x₀) {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔ ∃ u ∈ subdifferential f x, -u ∈ normalCone C x := by
  refine ⟨fun hmin ↦ ?_, fun ⟨u, hu, hnu⟩ ↦
    isMinOn_of_mem_subdifferential_neg_mem_normalCone hu hnu⟩
  have htop : ∀ y, f y + ⊤ = ⊤ := fun y ↦ EReal.add_top_of_ne_bot (hp.bot_lt y).ne'
  have hpC : IsProper (f + convexIndicator C) := by
    refine ⟨fun y ↦ ?_, x₀, by simpa [hx₀C] using hx₀f⟩
    by_cases hy : y ∈ C
    · simpa [hy] using hp.bot_lt y
    · simp [hy, htop]
  have hmin' : IsMinOn (f + convexIndicator C) univ x := by
    rw [isMinOn_iff]
    intro y _
    by_cases hy : y ∈ C
    · simpa [hx, hy] using isMinOn_iff.1 hmin y hy
    · simp [hy, htop]
  have h0 := hpC.zero_mem_subdifferential_iff.2 hmin'
  rw [subdifferential_add_convexIndicator hf hC hx₀f hx₀C hfc x, Set.mem_add] at h0
  obtain ⟨u, hu, w, hw, huw⟩ := h0
  exact ⟨u, hu, by rwa [neg_eq_of_add_eq_zero_right huw]⟩

end Indicator

section RealValued

variable {f : H → ℝ} {C : Set H}

/-- **Sum rule** with an indicator function, for a continuous convex `f : H → ℝ` and a convex set
`C`: `∂(f + ι_C) x = ∂f x + N_C x` at every `x`. Both sides are empty if `x ∉ C`. -/
theorem subdifferential_coe_add_convexIndicator (hf : ConvexOn ℝ univ f) (hfc : Continuous f)
    (hC : Convex ℝ C) (x : H) :
    subdifferential ((fun y ↦ (f y : EReal)) + convexIndicator C) x =
      subdifferential (fun y ↦ (f y : EReal)) x + normalCone C x := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have htop : ((fun y ↦ (f y : EReal)) + convexIndicator (∅ : Set H)) x = ⊤ := by simp
    rw [subdifferential_eq_empty_of_eq_top htop, normalCone_of_notMem (notMem_empty x),
      add_empty]
  exact subdifferential_add_convexIndicator (convexFun_coe_iff.2 hf) hC (x₀ := x₀) (by simp) hx₀
    (continuous_coe_real_ereal.comp hfc).continuousAt x

/-- **Optimality condition** for a continuous convex `f : H → ℝ` and a convex set `C`: a point
`x ∈ C` minimizes `f` on `C` iff `0 ∈ ∂f x + N_C x`. -/
theorem isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone (hf : ConvexOn ℝ univ f)
    (hfc : Continuous f) (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔
      ∃ u ∈ subdifferential (fun y ↦ (f y : EReal)) x, -u ∈ normalCone C x := by
  rw [← isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone (convexFun_coe_iff.2 hf)
    ⟨fun _ ↦ EReal.bot_lt_coe _, x, EReal.coe_lt_top _⟩ hC (x₀ := x) (EReal.coe_lt_top _) hx
    (continuous_coe_real_ereal.comp hfc).continuousAt hx]
  simp only [isMinOn_iff, EReal.coe_le_coe_iff]

omit [CompleteSpace H] in
/-- The optimality condition in finite dimension, where convexity implies continuity. -/
theorem isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone_of_finiteDimensional
    [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f) (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔
      ∃ u ∈ subdifferential (fun y ↦ (f y : EReal)) x, -u ∈ normalCone C x :=
  isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone hf
    hf.locallyLipschitz.continuous hC hx

end RealValued

end ConvexAnalysis
