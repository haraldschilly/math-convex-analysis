/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.Subgradient
public import Mathlib.Analysis.Convex.Topology

/-!
# Existence and boundedness of subgradients

An extended valued function `f : H → EReal` that is bounded above near `x` has a bounded
subdifferential at `x`. If `f` is moreover convex and `f x > ⊥`, then `f` has a subgradient at `x`.
This holds in particular at a point of the domain where `f` is continuous, and, in finite
dimension, at every interior point of the domain of a proper convex function.

## Main results

* `ConvexAnalysis.isBounded_subdifferential_of_eventually_le`: `∂f x` is bounded if `f` is bounded
  above near `x`. No convexity is needed.
* `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_eventually_le`: a convex `f` with `f x > ⊥`
  that is bounded above near `x` has a subgradient at `x` (complete `H`).
* `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_continuousAt` and
  `ConvexAnalysis.isBounded_subdifferential_of_continuousAt`: the same at a point of the domain
  where `f` is continuous.
* `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_mem_interior`: in finite dimension, a
  proper convex function has a subgradient at every interior point of its domain.

## Implementation notes

The existence proof separates the interior of the epigraph, which is nonempty because `f` is
bounded above near `x`, from the point `(x, f x)` (Hahn–Banach), and extends the inequality to the
whole epigraph by `closure (interior epi f) = closure (epi f)`. The separating functional is
not vertical because the interior contains points `(x, t)` with `t > f x`; the Riesz
representation turns it into a vector of `H`.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 8 and 16.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 23.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

/-- A function that is continuous at a point of its domain is bounded above near that point. -/
theorem exists_eventually_le_of_continuousAt {α : Type*} [TopologicalSpace α] {g : α → EReal}
    {a : α} (hgc : ContinuousAt g a) (ha : a ∈ effectiveDomain g) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 a, g y ≤ M := by
  obtain ⟨M, hM, -⟩ := EReal.lt_iff_exists_real_btwn.1 (mem_effectiveDomain.1 ha)
  exact ⟨M, (hgc.eventually (gt_mem_nhds hM)).mono fun y hy ↦ hy.le⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x : H}

/-- If `f` is bounded above by `M` near `x`, then `∂f x` is bounded. No convexity is needed: a
subgradient `u` gives `f x + δ ‖u‖ / 2 ≤ M` at the point `x + (δ / 2) • u / ‖u‖`. -/
theorem isBounded_subdifferential_of_eventually_le {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) :
    Bornology.IsBounded (subdifferential f x) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hM
  rcases (subdifferential f x).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
  · rw [h]
    exact Bornology.isBounded_empty
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu₀
  have hrM : r ≤ M := by
    have h := hball (Metric.mem_ball_self hδ)
    rw [hr] at h
    exact EReal.coe_le_coe_iff.1 h
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 * (M - r) / δ, fun u hu ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  rcases eq_or_ne u 0 with rfl | hu0
  · have : 0 ≤ M - r := by linarith
    simp only [norm_zero]
    positivity
  have hnorm : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set y := x + (δ / 2 / ‖u‖) • u with hy
  have hyx : dist y x < δ := by
    rw [dist_eq_norm, hy, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hnorm.ne']
    linarith
  have h1 := ((hasSubgradientAt_iff_of_eq_coe hr).1 hu y).trans (hball hyx)
  have h2 := EReal.coe_le_coe_iff.1 h1
  have hin : ⟪y - x, u⟫_ℝ = δ / 2 * ‖u‖ := by
    rw [hy, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [hin] at h2
  rw [le_div_iff₀ hδ]
  linarith

/-- At a point of its domain where `f` is continuous, `∂f x` is bounded. -/
theorem isBounded_subdifferential_of_continuousAt (hfc : ContinuousAt f x)
    (hx : x ∈ effectiveDomain f) : Bornology.IsBounded (subdifferential f x) := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_continuousAt hfc hx
  exact isBounded_subdifferential_of_eventually_le hM

/-- A continuous linear functional on `H × ℝ` is `(y, t) ↦ w y + t * α`. -/
private theorem strongDual_prod_apply (φ : StrongDual ℝ (H × ℝ)) (y : H) (t : ℝ) :
    φ (y, t) = φ.comp (ContinuousLinearMap.inl ℝ H ℝ) y + t * φ ((0 : H), (1 : ℝ)) := by
  have : ((y, t) : H × ℝ) = (y, 0) + t • ((0 : H), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, smul_eq_mul]
  simp

section Complete

variable [CompleteSpace H]

/-- **Existence of subgradients** [BC, Chapter 16]: a convex function `f` with `f x > ⊥` that is
bounded above on a neighborhood of `x` has a subgradient at `x`. -/
theorem ConvexFun.nonempty_subdifferential_of_eventually_le (hf : ConvexFun f) (hx : ⊥ < f x)
    {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) : (subdifferential f x).Nonempty := by
  have hxM : f x ≤ M := hM.self_of_nhds
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
    ⟨(f x).toReal, (EReal.coe_toReal (hxM.trans_lt (EReal.coe_lt_top M)).ne hx.ne').symm⟩
  have hrM : r ≤ M := EReal.coe_le_coe_iff.1 (hr ▸ hxM)
  -- `(x, M + 1)` is an interior point of the epigraph
  have hint : ((x, M + 1) : H × ℝ) ∈ interior (epigraph f) := by
    rw [mem_interior_iff_mem_nhds]
    have hprod : {y | f y ≤ (M : EReal)} ×ˢ Ioi M ∈ 𝓝 ((x, M + 1) : H × ℝ) :=
      prod_mem_nhds hM (Ioi_mem_nhds (by linarith))
    refine mem_of_superset hprod ?_
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact le_trans (show f y ≤ (M : EReal) from hy) (EReal.coe_le_coe_iff.2 (le_of_lt ht))
  -- `(x, f x)` is not an interior point: the points `(x, t)` with `t < f x` are outside
  have hnot : ((x, r) : H × ℝ) ∉ interior (epigraph f) := by
    intro h
    rw [mem_interior_iff_mem_nhds] at h
    have h' : (fun t : ℝ ↦ ((x, t) : H × ℝ)) ⁻¹' epigraph f ∈ 𝓝 r :=
      (Continuous.continuousAt (by fun_prop)).preimage_mem_nhds h
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h'
    have hmem : r - ε / 2 ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    have h2 := hball hmem
    simp only [mem_preimage, mem_epigraph, hr, EReal.coe_le_coe_iff] at h2
    linarith
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hf.interior isOpen_interior hnot
  -- the inequality extends from the interior to the whole epigraph
  have hφepi : ∀ p ∈ epigraph f, φ p ≤ φ (x, r) := by
    intro p hp
    have hcl : p ∈ closure (interior (epigraph f)) := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior hf ⟨_, hint⟩]
      exact subset_closure hp
    exact closure_minimal (fun q hq ↦ (hφ q hq).le)
      (isClosed_le φ.continuous continuous_const) hcl
  set w : StrongDual ℝ H := φ.comp (ContinuousLinearMap.inl ℝ H ℝ) with hw
  set α : ℝ := φ ((0 : H), (1 : ℝ)) with hα
  have hsplit : ∀ y t, φ (y, t) = w y + t * α := strongDual_prod_apply φ
  -- the functional is not vertical: `α < 0`
  have hαneg : α < 0 := by
    have h1 := hφ _ hint
    rw [hsplit, hsplit] at h1
    by_contra hα0
    rw [not_lt] at hα0
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ M + 1 - r by linarith) hα0]
  have hpos : 0 < -α := neg_pos.2 hαneg
  refine ⟨(1 / -α) • (InnerProductSpace.toDual ℝ H).symm w, ?_⟩
  rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe hr]
  intro y
  -- the affine minorant lies below every real `t ≥ f y`
  have key : ∀ t : ℝ, f y ≤ t →
      r + ⟪y - x, (1 / -α) • (InnerProductSpace.toDual ℝ H).symm w⟫_ℝ ≤ t := by
    intro t ht
    have h := hφepi (y, t) ht
    rw [hsplit, hsplit] at h
    rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply, map_sub]
    have h3 : 1 / -α * (w y - w x) ≤ t - r := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
      linarith
    linarith
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  exact (not_le.2 (EReal.coe_lt_coe_iff.1 ht2)) (key t ht1.le)

/-- A convex function has a subgradient at every point of its domain where it is continuous and
greater than `⊥` [BC, Chapter 16]. -/
theorem ConvexFun.nonempty_subdifferential_of_continuousAt (hf : ConvexFun f)
    (hfc : ContinuousAt f x) (hx : x ∈ effectiveDomain f) (hbot : ⊥ < f x) :
    (subdifferential f x).Nonempty := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_continuousAt hfc hx
  exact hf.nonempty_subdifferential_of_eventually_le hbot hM

end Complete

section FiniteDimensional

variable [FiniteDimensional ℝ H]

/-- In finite dimension, a proper convex function is bounded above near every interior point of
its domain: there it is a real valued convex function on an open set, hence continuous. -/
theorem ConvexFun.exists_eventually_le_of_mem_interior (hf : ConvexFun f) (hp : IsProper f)
    (hx : x ∈ interior (effectiveDomain f)) : ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M := by
  set s := interior (effectiveDomain f) with hs
  have hfs : ∀ y ∈ s, f y = ((f y).toReal : EReal) := fun y hy ↦
    (EReal.coe_toReal (mem_effectiveDomain.1 (interior_subset hy)).ne (hp.bot_lt y).ne').symm
  have hconv : ConvexOn ℝ s (fun y ↦ (f y).toReal) := by
    rw [← convexFun_coe_add_convexIndicator_iff, ConvexFun, epigraph_coe_add_convexIndicator]
    have heq : {p : H × ℝ | p.1 ∈ s ∧ (f p.1).toReal ≤ p.2} = epigraph f ∩ s ×ˢ univ := by
      ext ⟨y, t⟩
      simp only [mem_ofPred_eq, mem_inter_iff, mem_epigraph, mem_prod, mem_univ, and_true]
      constructor
      · rintro ⟨hy, ht⟩
        exact ⟨by rw [hfs y hy]; exact EReal.coe_le_coe_iff.2 ht, hy⟩
      · rintro ⟨ht, hy⟩
        rw [hfs y hy] at ht
        exact ⟨hy, EReal.coe_le_coe_iff.1 ht⟩
    rw [heq]
    exact hf.inter (hf.convex_effectiveDomain.interior.prod convex_univ)
  have hxs : s ∈ 𝓝 x := isOpen_interior.mem_nhds hx
  have hcont := (hconv.continuousOn isOpen_interior).continuousAt hxs
  refine ⟨(f x).toReal + 1, ?_⟩
  filter_upwards [hcont.eventually (gt_mem_nhds (lt_add_one _)), hxs] with y hy hys
  rw [hfs y hys]
  exact EReal.coe_le_coe_iff.2 hy.le

/-- In finite dimension, `∂f x` is bounded at every interior point of the domain of a proper
convex function. -/
theorem ConvexFun.isBounded_subdifferential_of_mem_interior (hf : ConvexFun f) (hp : IsProper f)
    (hx : x ∈ interior (effectiveDomain f)) : Bornology.IsBounded (subdifferential f x) := by
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_of_mem_interior hp hx
  exact isBounded_subdifferential_of_eventually_le hM

/-- In finite dimension, a proper convex function has a subgradient at every interior point of its
domain [R, Section 23]. -/
theorem ConvexFun.nonempty_subdifferential_of_mem_interior (hf : ConvexFun f) (hp : IsProper f)
    (hx : x ∈ interior (effectiveDomain f)) : (subdifferential f x).Nonempty := by
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_of_mem_interior hp hx
  exact hf.nonempty_subdifferential_of_eventually_le (hp.bot_lt x) hM

end FiniteDimensional

end ConvexAnalysis
