/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.SubgradientExistence
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The max rule

## Main results

* `ConvexAnalysis.subdifferential_iSup`: the **max rule**. For finitely many convex
  `f i : H → EReal` that are upper semicontinuous (for example continuous) at `x`, the
  subdifferential of `F = ⨆ i, f i` at `x` is the closed convex hull of the subdifferentials of the
  active functions, those with `f i x = F x` (complete `H`).
* `ConvexAnalysis.subdifferential_iSup_of_finiteDimensional`: in finite dimension the convex hull
  is already closed.
* `ConvexAnalysis.closedConvexHull_subset_subdifferential_iSup`: the easy inclusion, for any
  family.
* `ConvexAnalysis.isCompact_convexHull`: in finite dimension the convex hull of a compact set is
  compact (Carathéodory). Mathlib has this for finite sets only.

## Implementation notes

For the inclusion `⊆`, let `u ∈ ∂F x` lie outside the closed convex hull `K`. A separating vector
`d` gives `⟪d, v⟫ < σ < ⟪d, u⟫` for `v ∈ K`. For an active `f i`, the max formula
(`ConvexFun.exists_mem_subdifferential_le_inner`) gives a `t₀ > 0` with
`f i (x + t₀ • d) < F x + t₀ σ`, and convexity on the segment gives `f i (x + t • d) < F x + t σ`
for `0 < t ≤ t₀`. An inactive `f i` satisfies the same inequality for small `t` by upper
semicontinuity. So `F (x + t • d) < F x + t σ < F x + t ⟪d, u⟫` for small `t > 0`, against the
subgradient inequality of `u`.

In infinite dimension the convex hull is closed as well, because each `∂f i x` is weakly compact;
Mathlib has Banach–Alaoglu only for `WeakDual`, so we state the rule with the closed convex hull.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 16 and 18.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Sections 17 and 23.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section ConvexHull

/-- A sum over a finite type equals the sum over an embedded type if the summand vanishes off the
range of the embedding. -/
private theorem sum_eq_sum_comp_of_eq_zero {ι κ M : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid M] (e : ι ↪ κ) (g : κ → M) (hg : ∀ j, (¬∃ i, e i = j) → g j = 0) :
    ∑ j, g j = ∑ i, g (e i) := by
  classical
  rw [← Finset.sum_map Finset.univ e g]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hg j ?_).symm
  rintro ⟨i, rfl⟩
  exact hj (Finset.mem_map_of_mem e (Finset.mem_univ i))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimension the convex hull of a compact set is compact. By Carathéodory's theorem it
is the image of the compact set `Δ × sⁿ⁺¹`, with `n = finrank ℝ E` and `Δ` the standard simplex in
`ℝⁿ⁺¹`, under `(w, z) ↦ ∑ j, w j • z j`. Mathlib has the case of a finite set,
`Set.Finite.isCompact_convexHull`; a candidate for Mathlib. -/
theorem isCompact_convexHull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  set n := Module.finrank ℝ E + 1
  let Φ : (Fin n → ℝ) × (Fin n → E) → E := fun q ↦ ∑ j, q.1 j • q.2 j
  have hΦ : Continuous Φ := continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd)
  -- the standard simplex
  set Δ : Set (Fin n → ℝ) := univ.pi (fun _ ↦ Icc 0 1) ∩ {w | ∑ j, w j = 1}
  have hT : IsCompact (Δ ×ˢ univ.pi fun _ : Fin n ↦ s) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const)).prod
      (isCompact_univ_pi fun _ ↦ hs)
  suffices h : convexHull ℝ s = Φ '' (Δ ×ˢ univ.pi fun _ : Fin n ↦ s) by
    rw [h]
    exact hT.image hΦ
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨ι, _, z, w, hzs, hai, hw0, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact hai.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    -- extend `w` by `0` and `z` by `p` off the range of `e`
    set w' : Fin n → ℝ := Function.extend e w 0
    set z' : Fin n → E := Function.extend e z fun _ ↦ p
    have hw' : ∀ i, w' (e i) = w i := fun i ↦ e.injective.extend_apply w 0 i
    have hz' : ∀ i, z' (e i) = z i := fun i ↦ e.injective.extend_apply z _ i
    have hw'0 : ∀ j, (¬∃ i, e i = j) → w' j = 0 := fun j hj ↦ by
      simp only [w', Function.extend_apply' _ _ _ hj, Pi.zero_apply]
    have hz'p : ∀ j, (¬∃ i, e i = j) → z' j = p := fun j hj ↦ Function.extend_apply' _ _ _ hj
    have hw'0le : ∀ j, 0 ≤ w' j := fun j ↦ by
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [hw']
        exact (hw0 i).le
      · rw [hw'0 j hj]
    have hw'1 : ∑ j, w' j = 1 := by
      rw [sum_eq_sum_comp_of_eq_zero e w' hw'0]
      simpa [hw'] using hw1
    refine ⟨(w', z'), ⟨⟨fun j _ ↦ ⟨hw'0le j, ?_⟩, hw'1⟩, fun j _ ↦ ?_⟩, ?_⟩
    · rw [← hw'1]
      exact Finset.single_le_sum (fun i _ ↦ hw'0le i) (Finset.mem_univ j)
    · change z' j ∈ s
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [hz']
        exact hzs (mem_range_self i)
      · rw [hz'p j hj]
        exact hp
    · change ∑ j, w' j • z' j = ∑ i, w i • z i
      rw [sum_eq_sum_comp_of_eq_zero e (fun j ↦ w' j • z' j) fun j hj ↦ by
        rw [hw'0 j hj, zero_smul]]
      simp [hw', hz']
  · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun j _ ↦ (hw.1 j (mem_univ j)).1) hw.2
      fun j _ ↦ subset_convexHull ℝ s (hz j (mem_univ j))

end ConvexHull

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {f : ι → H → EReal} {x : H}

/-- The easy inclusion of the max rule, for any family: subgradients of an active function `f i`
(one with `f i x = ⨆ j, f j x`), and their closed convex hull, are subgradients of the
supremum. -/
theorem closedConvexHull_subset_subdifferential_iSup (f : ι → H → EReal) (x : H) :
    closedConvexHull ℝ (⋃ (i) (_ : f i x = ⨆ j, f j x), subdifferential (f i) x) ⊆
      subdifferential (fun y ↦ ⨆ i, f i y) x := by
  refine closedConvexHull_min ?_ (convex_subdifferential _ x) (isClosed_subdifferential _ x)
  simp only [iUnion_subset_iff]
  intro i hi v hv
  obtain ⟨r, hr⟩ := hv.exists_coe
  rw [mem_subdifferential,
    hasSubgradientAt_iff_of_eq_coe (f := fun y ↦ ⨆ i, f i y) (x := x) (hi.symm.trans hr)]
  intro y
  exact ((hasSubgradientAt_iff_of_eq_coe hr).1 hv y).trans (le_iSup (fun j ↦ f j y) i)

variable [CompleteSpace H]

/-- **Max rule** [BC, Chapter 18], [R, Section 23]: for finitely many convex `f i : H → EReal`
that are upper semicontinuous at `x` (for example continuous there), the subdifferential of
`⨆ i, f i` at `x` is the closed convex hull of the subdifferentials of the active functions, those
with `f i x = ⨆ j, f j x`. -/
theorem subdifferential_iSup [Finite ι] (hf : ∀ i, ConvexFun (f i))
    (hc : ∀ i, UpperSemicontinuousAt (f i) x) :
    subdifferential (fun y ↦ ⨆ i, f i y) x =
      closedConvexHull ℝ (⋃ (i) (_ : f i x = ⨆ j, f j x), subdifferential (f i) x) := by
  refine Subset.antisymm (fun u hu ↦ ?_) (closedConvexHull_subset_subdifferential_iSup f x)
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu
  change (⨆ i, f i x) = r at hr
  have hu' := (hasSubgradientAt_iff_of_eq_coe (f := fun y ↦ ⨆ i, f i y) (x := x) hr).1 hu
  by_contra huK
  obtain ⟨φ, σ, hφK, hφu⟩ :=
    geometric_hahn_banach_closed_point convex_closedConvexHull isClosed_closedConvexHull huK
  set d := (InnerProductSpace.toDual ℝ H).symm φ
  have hd : ∀ v, ⟪d, v⟫_ℝ = φ v := fun v ↦ InnerProductSpace.toDual_symm_apply
  have hray : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝[>] 0) (𝓝 x) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  -- along the ray `x + t • d`, every `f i` is eventually below `r + t σ`
  have hev : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), f i (x + t • d) < ((r + t * σ : ℝ) : EReal) := by
    intro i
    rcases (le_iSup (fun j ↦ f j x) i).lt_or_eq with hlt | heq
    · -- an inactive function, by upper semicontinuity
      rw [hr] at hlt
      obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f i (x + t • d) < c := hray.eventually (hc i c hc1)
      have hlin : Tendsto (fun t : ℝ ↦ r + t * σ) (𝓝[>] 0) (𝓝 r) :=
        ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 r
          (by simp)).mono_left nhdsWithin_le_nhds
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), c < r + t * σ :=
        hlin.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.1 hc2))
      filter_upwards [h1, h2] with t h1 h2
      exact h1.trans (EReal.coe_lt_coe_iff.2 h2)
    · -- an active function: no subgradient has `⟪d, v⟫ ≥ σ`, so the max formula fails for `σ`
      have hfi : f i x = r := heq.trans hr
      obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt (hc i)
        (by rw [mem_effectiveDomain, hfi]; exact EReal.coe_lt_top r)
      have hnot : ¬∀ t : ℝ, 0 < t → f i x + ((t * σ : ℝ) : EReal) ≤ f i (x + t • d) := by
        intro h
        obtain ⟨v, hv, hσv⟩ :=
          (hf i).exists_mem_subdifferential_le_inner (by rw [hfi]; exact EReal.bot_lt_coe r) hM h
        have hvK := hφK v (subset_closedConvexHull (mem_iUnion₂.2 ⟨i, heq, hv⟩))
        rw [← hd] at hvK
        linarith
      push Not at hnot
      obtain ⟨t₀, ht₀, hlt⟩ := hnot
      rw [hfi, ← EReal.coe_add] at hlt
      obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have hc2' : c < r + t₀ * σ := EReal.coe_lt_coe_iff.1 hc2
      filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
      -- convexity on the segment from `x` to `x + t₀ • d`
      have hl : 0 < t / t₀ := div_pos ht.1 ht₀
      have hl1 : t / t₀ ≤ 1 := (div_le_one ht₀).2 ht.2
      have hconv := (hf i).apply_smul_add_smul_le (x := x) (y := x + t₀ • d) hfi.le hc1.le
        (sub_nonneg.2 hl1) hl.le (sub_add_cancel 1 (t / t₀))
      have hpt : (1 - t / t₀) • x + (t / t₀) • (x + t₀ • d) = x + t • d := by
        rw [smul_add, smul_smul, div_mul_cancel₀ t ht₀.ne', ← add_assoc, ← add_smul,
          sub_add_cancel, one_smul]
      rw [hpt] at hconv
      refine hconv.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
      have h3 : t / t₀ * c < t / t₀ * (r + t₀ * σ) := mul_lt_mul_of_pos_left hc2' hl
      have h4 : t / t₀ * (r + t₀ * σ) = t / t₀ * r + t * σ := by
        rw [mul_add, ← mul_assoc, div_mul_cancel₀ t ht₀.ne']
      linarith
  -- a small `t > 0` where every `f i` is below `r + t σ`
  obtain ⟨t, hti, ht⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [iSup_of_empty] at hr
    exact EReal.coe_ne_bot r hr.symm
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ f i (x + t • d))
  have h1 := hu' (x + t • d)
  rw [add_sub_cancel_left, real_inner_smul_left, hd] at h1
  have h2 : (⨆ i, f i (x + t • d)) < ((r + t * σ : ℝ) : EReal) := hj ▸ hti j
  have h3 := EReal.coe_lt_coe_iff.1 (h1.trans_lt h2)
  have h4 : t * σ < t * φ u := mul_lt_mul_of_pos_left hφu ht
  linarith

omit [CompleteSpace H] in
/-- **Max rule in finite dimension**: the subdifferential of `⨆ i, f i` at `x` is the convex hull
of the subdifferentials of the active functions. Each `∂f i x` is compact, so the convex hull of
their union is compact, hence closed. -/
theorem subdifferential_iSup_of_finiteDimensional [FiniteDimensional ℝ H] [Finite ι]
    (hf : ∀ i, ConvexFun (f i)) (hc : ∀ i, UpperSemicontinuousAt (f i) x) :
    subdifferential (fun y ↦ ⨆ i, f i y) x =
      convexHull ℝ (⋃ (i) (_ : f i x = ⨆ j, f j x), subdifferential (f i) x) := by
  rw [subdifferential_iSup hf hc, closedConvexHull_eq_closure_convexHull]
  refine (isCompact_convexHull ?_).isClosed.closure_eq
  refine isCompact_iUnion fun i ↦ isCompact_iUnion fun _ ↦ ?_
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_subdifferential _ x)
    (isBounded_subdifferential_of_upperSemicontinuousAt (hc i))

end ConvexAnalysis
