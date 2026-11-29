/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.SubgradientExistence

/-!
# The sum rule and the optimality condition

## Main results

* `ConvexAnalysis.subdifferential_add`: the **Moreau–Rockafellar sum rule**
  `∂(f + g) x = ∂f x + ∂g x` for convex `f`, `g : H → EReal` on a Hilbert space, if `f` is
  continuous at a point of `dom f ∩ dom g`. `subdifferential_add_of_eventually_le` assumes instead
  that `f` is bounded above near a point of `dom g`.
* `ConvexAnalysis.subdifferential_add_convexIndicator`: `∂(f + ι_C) x = ∂f x + N_C x` for a
  continuous convex `f : H → ℝ` and a convex set `C`.
* `ConvexAnalysis.isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone`: for a continuous
  convex `f : H → ℝ` and a convex `C`, `x ∈ C` minimizes `f` on `C` iff `0 ∈ ∂f x + N_C x`.
* `ConvexAnalysis.nonempty_subdifferential_of_continuous`: a continuous convex `f : H → ℝ` has a
  subgradient everywhere.

## Implementation notes

The inclusion `⊇` holds for all `f` and `g` (`HasSubgradientAt.add`). For `⊆`, let `u` be a
subgradient of `f + g` at `x`. The interior of `epi f` is nonempty and does not meet the convex set
`B = {(y, t) | g y ≤ f x + g x + ⟪y - x, u⟫ - t}`. A separating functional is not vertical, because
`B` contains points `(x₀, t)` with `t` below `f` near `x₀`, and it supports `epi f` at
`(x, f x)`. So it gives a subgradient `v` of `f` at `x`
(`hasSubgradientAt_of_forall_mem_epigraph_le`), and the inequality on `B` says that `u - v` is a
subgradient of `g` at `x`.

No properness is assumed: if `f + g` has a subgradient anywhere, then `f` and `g` never take the
value `⊥`.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapter 16.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Sections 23 and 27.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section SumRule

variable {f g : H → EReal}

/-- **Sum rule** (Moreau–Rockafellar) [BC, Chapter 16]: for convex `f` and `g`, if `f` is bounded
above near a point `x₀` of `dom g`, then `∂(f + g) x = ∂f x + ∂g x` for every `x`. -/
theorem subdifferential_add_of_eventually_le (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain g) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  refine Subset.antisymm ?_ ?_
  swap
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    exact HasSubgradientAt.add hv hw
  intro u hu
  -- `f` and `g` are greater than `⊥`, and finite at `x`
  have hfgp := HasSubgradientAt.isProper hu
  have hfb : ∀ y, ⊥ < f y := fun y ↦ by
    have := hfgp.bot_lt y
    by_contra h
    rw [not_lt, le_bot_iff] at h
    simp [h] at this
  have hgb : ∀ y, ⊥ < g y := fun y ↦ by
    have := hfgp.bot_lt y
    by_contra h
    rw [not_lt, le_bot_iff] at h
    simp [h] at this
  have hxdom : f x + g x < ⊤ := hu.mem_effectiveDomain
  have hfx : f x ≠ ⊤ := fun h ↦ by
    rw [h, EReal.top_add_of_ne_bot (hgb x).ne'] at hxdom
    exact lt_irrefl _ hxdom
  have hgx : g x ≠ ⊤ := fun h ↦ by
    rw [h, EReal.add_top_of_ne_bot (hfb x).ne'] at hxdom
    exact lt_irrefl _ hxdom
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f x = a := ⟨_, (EReal.coe_toReal hfx (hfb x).ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, g x = b := ⟨_, (EReal.coe_toReal hgx (hgb x).ne').symm⟩
  have hfg : (f + g) x = ((a + b : ℝ) : EReal) := by simp [ha, hb]
  have hsub := (hasSubgradientAt_iff_of_eq_coe hfg).1 hu
  -- the set `B`, below the shifted negative of `g`
  set B : Set (H × ℝ) := {p | g p.1 ≤ ((a + b + ⟪p.1 - x, u⟫_ℝ - p.2 : ℝ) : EReal)} with hB
  have hBc : Convex ℝ B := by
    intro p hp q hq s t hs ht hst
    have h := hg.apply_smul_add_smul_le (show g p.1 ≤ _ from hp) (show g q.1 ≤ _ from hq) hs ht hst
    show g (s • p + t • q).1 ≤ ((a + b + ⟪(s • p + t • q).1 - x, u⟫_ℝ - (s • p + t • q).2 : ℝ) :
      EReal)
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    refine h.trans_eq ?_
    congr 1
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    obtain rfl : t = 1 - s := by linarith
    ring
  have hdisj : Disjoint (interior (epigraph f)) B := by
    rw [Set.disjoint_left]
    rintro ⟨y, t⟩ hA hyB
    have h1 : f y < t := lt_of_mem_interior_epigraph hA
    have h2 : g y ≤ ((a + b + ⟪y - x, u⟫_ℝ - t : ℝ) : EReal) := hyB
    have h3 := hsub y
    obtain ⟨α', hα'⟩ : ∃ r : ℝ, f y = r :=
      ⟨_, (EReal.coe_toReal (h1.trans (EReal.coe_lt_top t)).ne (hfb y).ne').symm⟩
    obtain ⟨β', hβ'⟩ : ∃ r : ℝ, g y = r :=
      ⟨_, (EReal.coe_toReal (h2.trans_lt (EReal.coe_lt_top _)).ne (hgb y).ne').symm⟩
    rw [hα'] at h1
    rw [hβ'] at h2
    simp only [Pi.add_apply, hα', hβ', ← EReal.coe_add] at h3
    have e1 := EReal.coe_lt_coe_iff.1 h1
    have e2 := EReal.coe_le_coe_iff.1 h2
    have e3 := EReal.coe_le_coe_iff.1 h3
    linarith
  have hint := mem_interior_epigraph_of_eventually_le hM (lt_add_one M)
  obtain ⟨φ, c, hφA, hφB⟩ := geometric_hahn_banach_open hf.interior isOpen_interior hBc hdisj
  have hφepi : ∀ p ∈ epigraph f, φ p ≤ c := by
    intro p hp
    have hcl : p ∈ closure (interior (epigraph f)) := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior hf ⟨_, hint⟩]
      exact subset_closure hp
    exact closure_minimal (fun q hq ↦ (hφA q hq).le)
      (isClosed_le φ.continuous continuous_const) hcl
  have hxa : ((x, a) : H × ℝ) ∈ B := by
    show g x ≤ ((a + b + ⟪x - x, u⟫_ℝ - a : ℝ) : EReal)
    rw [hb]
    simp
  have hcxa : c ≤ φ (x, a) := hφB _ hxa
  -- the functional is not vertical
  set T₀ : ℝ := a + b + ⟪x₀ - x, u⟫_ℝ - (g x₀).toReal
  have hx₀B : ((x₀, min T₀ (M + 1)) : H × ℝ) ∈ B := by
    show g x₀ ≤ ((a + b + ⟪x₀ - x, u⟫_ℝ - min T₀ (M + 1) : ℝ) : EReal)
    rw [← EReal.coe_toReal (mem_effectiveDomain.1 hx₀).ne (hgb x₀).ne']
    exact EReal.coe_le_coe_iff.2 (by have := min_le_left T₀ (M + 1); linarith)
  have hφ0 : φ ((0 : H), (1 : ℝ)) < 0 := by
    have h1 := hφA _ hint
    have h2 := hφB _ hx₀B
    rw [strongDual_prod_apply φ] at h1 h2
    by_contra hα0
    rw [not_lt] at hα0
    have := mul_le_mul_of_nonneg_right (min_le_right T₀ (M + 1)) hα0
    linarith
  have hv := hasSubgradientAt_of_forall_mem_epigraph_le φ hφ0 ha
    (fun p hp ↦ (hφepi p hp).trans hcxa)
  set α : ℝ := φ ((0 : H), (1 : ℝ)) with hα
  set w : StrongDual ℝ H := φ.comp (ContinuousLinearMap.inl ℝ H ℝ) with hw
  set v : H := (-α)⁻¹ • (InnerProductSpace.toDual ℝ H).symm w with hvdef
  have hpos : 0 < -α := neg_pos.2 hφ0
  have hinner : ∀ y, ⟪y - x, v⟫_ℝ = (-α)⁻¹ * (w y - w x) := fun y ↦ by
    rw [hvdef, real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply,
      map_sub]
  -- `u - v` is a subgradient of `g`
  have hgv : HasSubgradientAt g (u - v) x := by
    rw [hasSubgradientAt_iff_of_eq_coe hb]
    intro y
    by_cases hy : g y = ⊤
    · rw [hy]
      exact le_top
    obtain ⟨β', hβ'⟩ : ∃ r : ℝ, g y = r := ⟨_, (EReal.coe_toReal hy (hgb y).ne').symm⟩
    have hyB : ((y, a + b + ⟪y - x, u⟫_ℝ - β') : H × ℝ) ∈ B := by
      show g y ≤ ((a + b + ⟪y - x, u⟫_ℝ - (a + b + ⟪y - x, u⟫_ℝ - β') : ℝ) : EReal)
      rw [hβ']
      exact EReal.coe_le_coe_iff.2 (le_of_eq (by ring))
    have h := (hφepi (x, a) (mem_epigraph.2 ha.le)).trans (hφB _ hyB)
    rw [strongDual_prod_apply φ x a, strongDual_prod_apply φ y, ← hw, ← hα] at h
    rw [hβ', inner_sub_right, hinner y]
    apply EReal.coe_le_coe_iff.2
    have key : (b + ⟪y - x, u⟫_ℝ - β') * -α ≤ w y - w x := by linarith
    have key' : b + ⟪y - x, u⟫_ℝ - β' ≤ (-α)⁻¹ * (w y - w x) := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact key
    linarith
  exact Set.mem_add.2 ⟨v, hv, u - v, hgv, add_sub_cancel v u⟩

/-- **Sum rule** (Moreau–Rockafellar) [BC, Chapter 16]: for convex `f` and `g`, if `f` is
continuous at a point `x₀ ∈ dom f ∩ dom g`, then `∂(f + g) x = ∂f x + ∂g x` for every `x`. -/
theorem subdifferential_add (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : x₀ ∈ effectiveDomain g) (hfc : ContinuousAt f x₀)
    (x : H) : subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc.upperSemicontinuousAt hx₀f
  exact subdifferential_add_of_eventually_le hf hg hx₀g hM x

end SumRule

section RealValued

variable {f : H → ℝ} {C : Set H}

/-- A continuous convex function `f : H → ℝ` has a subgradient at every point [BC, Chapter 16]. -/
theorem nonempty_subdifferential_of_continuous (hf : ConvexOn ℝ univ f) (hfc : Continuous f)
    (x : H) : (subdifferential (fun y ↦ (f y : EReal)) x).Nonempty :=
  (convexFun_coe_iff.2 hf).nonempty_subdifferential_of_continuousAt
    (continuous_coe_real_ereal.comp hfc).continuousAt (by simp) (by simp)

/-- **Sum rule** with an indicator function [BC, Chapter 16]: for a continuous convex
`f : H → ℝ` and a convex set `C`, `∂(f + ι_C) x = ∂f x + N_C x` at every `x`. Both sides are
empty if `x ∉ C`. -/
theorem subdifferential_add_convexIndicator (hf : ConvexOn ℝ univ f) (hfc : Continuous f)
    (hC : Convex ℝ C) (x : H) :
    subdifferential ((fun y ↦ (f y : EReal)) + convexIndicator C) x =
      subdifferential (fun y ↦ (f y : EReal)) x + normalCone C x := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have htop : ((fun y ↦ (f y : EReal)) + convexIndicator (∅ : Set H)) x = ⊤ := by simp
    rw [subdifferential_eq_empty_of_eq_top htop, normalCone_of_notMem (notMem_empty x),
      add_empty]
  rw [← subdifferential_convexIndicator]
  exact subdifferential_add (convexFun_coe_iff.2 hf) (convexFun_convexIndicator_iff.2 hC)
    (x₀ := x₀) (by simp) (by simpa using hx₀) (continuous_coe_real_ereal.comp hfc).continuousAt x

/-- **Optimality condition for nonsmooth convex problems**: for a continuous convex `f : H → ℝ`
and a convex set `C`, a point `x ∈ C` minimizes `f` on `C` iff there is a subgradient `u ∈ ∂f x`
with `-u ∈ N_C x`, that is, `0 ∈ ∂f x + N_C x`. Rockafellar proves this on `ℝⁿ` for proper
convex `f` under a relative interior condition [R, Section 27]. -/
theorem isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone (hf : ConvexOn ℝ univ f)
    (hfc : Continuous f) (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔
      ∃ u ∈ subdifferential (fun y ↦ (f y : EReal)) x, -u ∈ normalCone C x := by
  have hp : IsProper ((fun y ↦ (f y : EReal)) + convexIndicator C) := by
    refine ⟨fun y ↦ ?_, x, by simp [hx]⟩
    by_cases hy : y ∈ C <;> simp [hy]
  -- `x` minimizes `f` on `C` iff it minimizes `f + ι_C`
  have hmin : IsMinOn f C x ↔ IsMinOn ((fun y ↦ (f y : EReal)) + convexIndicator C) univ x := by
    simp only [isMinOn_iff, mem_univ, true_implies, Pi.add_apply]
    constructor
    · intro h y
      by_cases hy : y ∈ C
      · simpa [hx, hy] using h y hy
      · simp [hy]
    · intro h y hy
      simpa [hx, hy] using h y
  rw [hmin, ← hp.zero_mem_subdifferential_iff, subdifferential_add_convexIndicator hf hfc hC x,
    Set.mem_add]
  constructor
  · rintro ⟨u, hu, w, hw, huw⟩
    refine ⟨u, hu, ?_⟩
    rwa [neg_eq_of_add_eq_zero_right huw]
  · rintro ⟨u, hu, hnu⟩
    exact ⟨u, hu, -u, hnu, add_neg_cancel u⟩

omit [CompleteSpace H] in
/-- The optimality condition in finite dimension, where convexity implies continuity. -/
theorem isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone_of_finiteDimensional
    [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f) (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔
      ∃ u ∈ subdifferential (fun y ↦ (f y : EReal)) x, -u ∈ normalCone C x :=
  isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone hf
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hC hx

end RealValued

end ConvexAnalysis
