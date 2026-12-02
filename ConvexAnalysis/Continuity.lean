/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# Continuity of extended valued convex functions

A convex function `f : E → EReal` on a real normed space that is bounded above near `x` is
continuous at `x`; in finite dimension, and for lower semicontinuous `f` on a Banach space, this
holds at every interior point of the domain. No properness is needed: a convex function that takes
the value `⊥` is `⊥` on the interior of its domain, and so continuous there.

## Main statements

* `ConvexAnalysis.ConvexFun.eq_bot_of_mem_interior`: a convex function that takes the value `⊥`
  somewhere is `⊥` on the interior of its domain, in any real topological vector space
  ([R, Theorem 7.2][R] for the relative interior on `ℝⁿ`).
* `ConvexAnalysis.ConvexFun.convexOn_toReal`: on a convex subset of the domain where `f > ⊥`, the
  real part of `f` is convex in the sense of Mathlib's `ConvexOn` (no topology needed).
* `ConvexAnalysis.ConvexFun.continuousAt_of_eventually_le`: a convex function that is bounded
  above near `x` is continuous at `x`; if it is bounded above near one point, it is bounded above
  near every interior point of its domain
  (`ConvexAnalysis.ConvexFun.exists_eventually_le_of_eventually_le`, from the proof of
  [BC, Theorem 8.38][BC]).
* `ConvexAnalysis.ConvexFun.continuousAt_of_lowerSemicontinuous`: on a Banach space, a convex
  function that is lower semicontinuous on the interior of its domain is continuous at every
  interior point of its domain, and so bounded above near it
  (`ConvexAnalysis.ConvexFun.exists_eventually_le_of_lowerSemicontinuous`); `cont f = int dom f`
  ([BC, Corollary 8.39 (ii)][BC],
  `ConvexAnalysis.ConvexFun.setOf_continuousAt_inter_effectiveDomain_eq_interior`).
* `ConvexAnalysis.ConvexFun.continuousAt_of_mem_interior`,
  `ConvexAnalysis.ConvexFun.exists_eventually_le_of_mem_interior`: in finite dimension, a convex
  function is continuous at every interior point of its domain, and so bounded above near it
  ([R, Theorem 10.1][R] for the relative interior).

## Implementation notes

On a ball where `f` is finite, `f` is the coercion of a real valued convex function, and Mathlib's
`ConvexOn.continuousOn_tfae` (bounded above near one point iff continuous on the open set) applies.
In finite dimension Mathlib's `ConvexOn.continuousOn` gives continuity on the interior of the
domain directly. For a lower semicontinuous `f` on a Banach space, Baire's theorem applied to the
closed sets `{f ≤ n} ∪ (int dom f)ᶜ`, which cover the space, gives a ball in `int dom f` on which
`f` is bounded above, and `ConvexOn.continuousOn_tfae` moves the bound to every interior point of
the domain. Lower semicontinuity is needed only on `int dom f`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Theorem 8.38 and Corollary 8.39.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 7.2 and
  10.1.

## Tags

convex function, continuity, extended real valued function, effective domain, Baire category
theorem
-/

public section

open Set Filter Topology

namespace ConvexAnalysis

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → EReal} {x : E}

/-- On a convex set `s` inside the domain where `f > ⊥`, the real part of a convex `f` is convex
in the sense of Mathlib's `ConvexOn`. -/
theorem ConvexFun.convexOn_toReal (hf : ConvexFun f) {s : Set E} (hs : Convex ℝ s)
    (hsd : s ⊆ effectiveDomain f) (hsb : ∀ y ∈ s, ⊥ < f y) :
    ConvexOn ℝ s (fun y ↦ (f y).toReal) := by
  have hfs : ∀ y ∈ s, f y = ((f y).toReal : EReal) := fun y hy ↦
    (EReal.coe_toReal (mem_effectiveDomain.1 (hsd hy)).ne (hsb y hy).ne').symm
  rw [← convexFun_coe_add_convexIndicator_iff, ConvexFun, epigraph_coe_add_convexIndicator]
  have heq : {p : E × ℝ | p.1 ∈ s ∧ (f p.1).toReal ≤ p.2} = epigraph f ∩ s ×ˢ univ := by
    ext ⟨y, t⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_epigraph, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨hy, ht⟩
      exact ⟨by rw [hfs y hy]; exact EReal.coe_le_coe_iff.2 ht, hy⟩
    · rintro ⟨ht, hy⟩
      rw [hfs y hy] at ht
      exact ⟨hy, EReal.coe_le_coe_iff.1 ht⟩
  rw [heq]
  exact hf.inter (hs.prod convex_univ)

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- A convex function that takes the value `⊥` somewhere is `⊥` on the interior of its domain.
[R, Theorem 7.2][R] states this for the relative interior of the domain in `ℝⁿ`; here the space
is any real topological vector space and the interior is taken. -/
theorem ConvexFun.eq_bot_of_mem_interior (hf : ConvexFun f) {z y : E} (hz : f z = ⊥)
    (hy : y ∈ interior (effectiveDomain f)) : f y = ⊥ := by
  -- `y` lies on the open segment from `z` to a point `y + ε • (y - z)` of the domain
  have hc : ContinuousAt (fun ε : ℝ ↦ y + ε • (y - z)) 0 := by fun_prop
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), y + ε • (y - z) ∈ effectiveDomain f :=
    Filter.Eventually.mono (hc.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hy))
      fun _ h ↦ interior_subset h
  obtain ⟨ε, hε, hεdom⟩ := hev.exists_gt
  have hyeq : (ε * (1 + ε)⁻¹) • z + (1 + ε)⁻¹ • (y + ε • (y - z)) = y := by
    match_scalars <;> field_simp
    ring
  rw [← hyeq]
  exact hf.apply_smul_add_smul_eq_bot hz hεdom (by positivity) (by positivity)
    (by field_simp; ring)

/-- If a convex function is greater than `⊥` at an interior point of its domain, it is greater
than `⊥` everywhere. -/
theorem ConvexFun.bot_lt_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) (hbot : ⊥ < f x) (y : E) : ⊥ < f y :=
  bot_lt_iff_ne_bot.2 fun hy ↦ hbot.ne' (hf.eq_bot_of_mem_interior hy hx)

end TopologicalVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}

/-- A convex function that is bounded above near `x` is continuous at `x`
[BC, Theorem 8.38][BC] (there for proper `f` on a Hilbert space). If `f x = ⊥`, then `f` is `⊥`
near `x` (`ConvexAnalysis.ConvexFun.eq_bot_of_mem_interior`). -/
theorem ConvexFun.continuousAt_of_eventually_le (hf : ConvexFun f) {M : ℝ}
    (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) : ContinuousAt f x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hM
  set s := Metric.ball x δ with hs
  have hsdom : s ⊆ effectiveDomain f := fun y hy ↦ (hball hy).trans_lt (EReal.coe_lt_top M)
  have hxint : x ∈ interior (effectiveDomain f) :=
    interior_mono hsdom (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hδ)
  rcases eq_bot_or_bot_lt (f x) with hbot | hbot
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [isOpen_interior.mem_nhds hxint] with y hy
    rw [hbot, hf.eq_bot_of_mem_interior hbot hy]
  have hsb : ∀ y ∈ s, ⊥ < f y := fun y _ ↦ hf.bot_lt_of_mem_interior hxint hbot y
  have hfs : ∀ y ∈ s, f y = ((f y).toReal : EReal) := fun y hy ↦
    (EReal.coe_toReal (hsdom hy).ne (hsb y hy).ne').symm
  have hconv := hf.convexOn_toReal (convex_ball x δ) hsdom hsb
  have hxs : s ∈ 𝓝 x := Metric.ball_mem_nhds x hδ
  have hbdd : (𝓝 x).IsBoundedUnder (· ≤ ·) (fun y ↦ (f y).toReal) := by
    refine ⟨M, ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [hxs] with y hy
    have := hball hy
    rw [hfs y hy] at this
    exact EReal.coe_le_coe_iff.1 this
  have h42 := (hconv.continuousOn_tfae Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩).out 4 2
  have hcont : ContinuousOn (fun y ↦ (f y).toReal) s := h42.1 ⟨x, Metric.mem_ball_self hδ, hbdd⟩
  have hca : ContinuousAt (fun y ↦ (((f y).toReal : ℝ) : EReal)) x :=
    continuous_coe_real_ereal.continuousAt.comp (hcont.continuousAt hxs)
  refine hca.congr ?_
  filter_upwards [hxs] with y hy
  exact (hfs y hy).symm

/-- A convex function that is bounded above near one point `z` is bounded above near every
interior point `x` of its domain, from the proof of [BC, Theorem 8.38][BC] ((8.45)–(8.46); there
for proper `f` on a Hilbert space). No properness is needed: if `f` takes the value `⊥`, it is `⊥`
on `int dom f`; otherwise Mathlib's `ConvexOn.continuousOn_tfae` applies to the real part of `f` on
`int dom f`. -/
theorem ConvexFun.exists_eventually_le_of_eventually_le (hf : ConvexFun f) {z : E} {M : ℝ}
    (hM : ∀ᶠ y in 𝓝 z, f y ≤ M) (hx : x ∈ interior (effectiveDomain f)) :
    ∃ M' : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M' := by
  set U := interior (effectiveDomain f)
  have hzU : z ∈ U := mem_interior_iff_mem_nhds.2 <|
    Filter.mem_of_superset hM fun y hy ↦ mem_effectiveDomain.2 (hy.trans_lt (EReal.coe_lt_top M))
  by_cases hb : ∃ w, f w = ⊥
  · obtain ⟨w, hw⟩ := hb
    refine ⟨0, Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦ ?_⟩
    rw [hf.eq_bot_of_mem_interior hw hy]
    exact bot_le
  have hsb : ∀ y, ⊥ < f y := fun y ↦ bot_lt_iff_ne_bot.2 fun h ↦ hb ⟨y, h⟩
  have hc := hf.convexOn_toReal hf.convex_effectiveDomain.interior interior_subset fun y _ ↦ hsb y
  have h45 := (hc.continuousOn_tfae isOpen_interior ⟨x, hx⟩).out 4 5
  have hzb : (𝓝 z).IsBoundedUnder (· ≤ ·) (fun y ↦ (f y).toReal) :=
    Filter.isBoundedUnder_of_eventually_le (a := M) <| hM.mono fun y hy ↦
      (EReal.toReal_le_toReal hy (hsb y).ne' (EReal.coe_ne_top M)).trans (by simp)
  obtain ⟨r, hr⟩ := h45.1 ⟨z, hzU, hzb⟩ hx
  refine ⟨r, ?_⟩
  simp only [Filter.eventually_map] at hr
  filter_upwards [hr, isOpen_interior.mem_nhds hx] with y hy hyU
  rw [← EReal.coe_toReal (mem_effectiveDomain.1 (interior_subset hyU)).ne (hsb y).ne']
  exact EReal.coe_le_coe_iff.2 hy

section Complete

variable [CompleteSpace E]

/-- On a Banach space, a convex function that is lower semicontinuous at the interior points of
its domain is bounded above near every such point ([BC, Corollary 8.39 (ii)][BC], there for
proper lower semicontinuous `f` on a Hilbert space). By Baire's theorem one of the closed sets
`{f ≤ n} ∪ (int dom f)ᶜ` has an interior point in `int dom f`, near which `f ≤ n`; then
`ConvexAnalysis.ConvexFun.exists_eventually_le_of_eventually_le`. No properness is needed. -/
theorem ConvexFun.exists_eventually_le_of_lowerSemicontinuous (hf : ConvexFun f)
    (hlsc : LowerSemicontinuousOn f (interior (effectiveDomain f)))
    (hx : x ∈ interior (effectiveDomain f)) : ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M := by
  set U := interior (effectiveDomain f)
  set F : ℕ → Set E := fun n ↦ {y | f y ≤ ((n : ℝ) : EReal)} ∪ Uᶜ
  have hFc : ∀ n, IsClosed (F n) := fun n ↦ by
    obtain ⟨u, hu, hUu⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.1 hlsc ((n : ℝ) : EReal)
    have hF : F n = (U ∩ u)ᶜ := by
      rw [← hUu]
      ext y
      simp [F, or_comm]
    rw [hF]
    exact (isOpen_interior.inter hu).isClosed_compl
  have hFU : ⋃ n, F n = univ := by
    refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
    by_cases hy : y ∈ U
    · obtain ⟨n, hn⟩ := exists_nat_ge (f y).toReal
      exact ⟨n, Or.inl ((EReal.le_coe_toReal (mem_effectiveDomain.1 (interior_subset hy)).ne).trans
        (EReal.coe_le_coe_iff.2 hn))⟩
    · exact ⟨0, Or.inr hy⟩
  obtain ⟨z, hzU, hz⟩ :=
    (dense_iUnion_interior_of_closed hFc hFU).inter_open_nonempty U isOpen_interior ⟨x, hx⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz
  have hM : ∀ᶠ y in 𝓝 z, f y ≤ ((n : ℝ) : EReal) := by
    filter_upwards [isOpen_interior.mem_nhds hzU, isOpen_interior.mem_nhds hn] with y hyU hyF
    exact (interior_subset hyF).resolve_right (not_not_intro hyU)
  exact hf.exists_eventually_le_of_eventually_le hM hx

/-- On a Banach space, a convex function that is lower semicontinuous at the interior points of
its domain is continuous at each of them, the inclusion `int dom f ⊆ cont f` of
[BC, Corollary 8.39 (ii)][BC] (there for proper lower semicontinuous `f` on a Hilbert space); the
equality is `ConvexAnalysis.ConvexFun.setOf_continuousAt_inter_effectiveDomain_eq_interior`. No
properness is needed. -/
theorem ConvexFun.continuousAt_of_lowerSemicontinuous (hf : ConvexFun f)
    (hlsc : LowerSemicontinuousOn f (interior (effectiveDomain f)))
    (hx : x ∈ interior (effectiveDomain f)) : ContinuousAt f x :=
  let ⟨_, hM⟩ := hf.exists_eventually_le_of_lowerSemicontinuous hlsc hx
  hf.continuousAt_of_eventually_le hM

/-- `cont f = int dom f` [BC, Corollary 8.39 (ii)][BC]: on a Banach space, the points of the
domain at which a convex function that is lower semicontinuous at the interior points of its
domain is continuous are exactly the interior points of its domain. [BC] assumes `f` proper and
lower semicontinuous, and its `cont f` also requires `f x ∈ ℝ`, which holds for proper `f`. The
inclusion `⊆` holds for every `f`. -/
theorem ConvexFun.setOf_continuousAt_inter_effectiveDomain_eq_interior (hf : ConvexFun f)
    (hlsc : LowerSemicontinuousOn f (interior (effectiveDomain f))) :
    {x | ContinuousAt f x} ∩ effectiveDomain f = interior (effectiveDomain f) := by
  refine Subset.antisymm (fun x ⟨hc, hx⟩ ↦ mem_interior_iff_mem_nhds.2 ?_)
    fun x hx ↦ ⟨hf.continuousAt_of_lowerSemicontinuous hlsc hx, interior_subset hx⟩
  exact hc.eventually (gt_mem_nhds (mem_effectiveDomain.1 hx))

end Complete

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- In finite dimension, a convex function is continuous at every interior point of its domain.
[R, Theorem 10.1][R] states this for the relative interior; like it, no properness is needed (a
convex function that takes the value `⊥` is `⊥` on the interior of its domain). -/
theorem ConvexFun.continuousAt_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) : ContinuousAt f x := by
  have hxs : interior (effectiveDomain f) ∈ 𝓝 x := isOpen_interior.mem_nhds hx
  by_cases hb : ∃ z, f z = ⊥
  · obtain ⟨z, hz⟩ := hb
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hxs] with y hy
    rw [hf.eq_bot_of_mem_interior hz hy, hf.eq_bot_of_mem_interior hz hx]
  have hsb : ∀ y, ⊥ < f y := fun y ↦ bot_lt_iff_ne_bot.2 fun h ↦ hb ⟨y, h⟩
  have hconv := hf.convexOn_toReal hf.convex_effectiveDomain.interior interior_subset
    (fun y _ ↦ hsb y)
  have hcont := (hconv.continuousOn isOpen_interior).continuousAt hxs
  refine (continuous_coe_real_ereal.continuousAt.comp hcont).congr ?_
  filter_upwards [hxs] with y hy
  exact EReal.coe_toReal (mem_effectiveDomain.1 (interior_subset hy)).ne (hsb y).ne'

/-- In finite dimension, a convex function is bounded above near every interior point of its
domain, by the continuity of [R, Theorem 10.1][R]
(`ConvexAnalysis.ConvexFun.continuousAt_of_mem_interior`). No properness is needed. -/
theorem ConvexFun.exists_eventually_le_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) : ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M := by
  obtain ⟨M, hM, -⟩ :=
    EReal.lt_iff_exists_real_btwn.1 (mem_effectiveDomain.1 (interior_subset hx))
  exact ⟨M, ((hf.continuousAt_of_mem_interior hx).eventually (gt_mem_nhds hM)).mono
    fun _ h ↦ h.le⟩

/-- In finite dimension a convex function is upper semicontinuous at every interior point of its
domain. -/
theorem ConvexFun.upperSemicontinuousAt_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior (effectiveDomain f)) : UpperSemicontinuousAt f x :=
  (hf.continuousAt_of_mem_interior hx).upperSemicontinuousAt

end FiniteDimensional

end ConvexAnalysis
