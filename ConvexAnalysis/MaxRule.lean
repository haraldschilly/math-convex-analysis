/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.SubgradientExistence
public import ConvexAnalysis.WeakConvergence
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Join
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The max rule

The subdifferential of the maximum `F = ⨆ i, f i` of finitely many functions
`f i : H → EReal` on a real Hilbert space, at a point `x` where all `f i` are upper
semicontinuous and the active ones are convex, is the convex hull of the subdifferentials of the
active functions: the Dubovitskii–Milyutin theorem [BC, Theorem 18.5][BC], which assumes convexity
of all `f i` and continuity at `x`.

## Main statements

* `ConvexAnalysis.subdifferential_iSup_eq_convexHull`: the **max rule**. For finitely many
  `f i : H → EReal` on a real Hilbert space that are upper semicontinuous (for example
  continuous) at `x`, the subdifferential of `F = ⨆ i, f i` at `x` is the convex hull of the
  subdifferentials of the active functions, those with `f i x = F x`, if these are convex; the
  inactive functions need not be convex. The convex hull is closed, so it is also the closed
  convex hull.
* `ConvexAnalysis.subdifferential_iSup_of_finiteDimensional`: the same in finite dimension, and
  `ConvexAnalysis.subdifferential_iSup_of_mem_interior` at a common interior point of the domains.
* `ConvexAnalysis.subdifferential_coe_iSup_eq_convexHull`: the same for continuous convex
  `g i : H → ℝ`.
* `ConvexAnalysis.HasSubgradientAt.iSup` and
  `ConvexAnalysis.closedConvexHull_subset_subdifferential_iSup`: the easy inclusion, for any
  family.
* `ConvexAnalysis.convexHull_eq_image_fin`: Carathéodory's theorem with `finrank + 1` points.
* `ConvexAnalysis.isCompact_convexHull`: in finite dimension the convex hull of a compact set is
  compact (Carathéodory; [R, Theorem 17.2][R]), used in `ConvexAnalysis.ClarkeGradientLimits`.
  Mathlib has this for finite sets only.
* `ConvexAnalysis.isCompact_convexHull_iUnion`: in a real topological vector space the convex hull
  of finitely many compact convex sets is compact; `ConvexAnalysis.isCompact_convexJoin`.
* `ConvexAnalysis.isClosed_convexHull_iUnion`: in a Hilbert space the convex hull of finitely many
  bounded closed convex sets is closed.

## Implementation notes

For the inclusion `⊆`, let `u ∈ ∂F x` lie outside the closed convex hull `K` (that the convex hull
is closed is shown afterwards). A separating vector `d` gives `⟪d, v⟫ < σ < ⟪d, u⟫` for `v ∈ K`. For
an active `f i`, the max formula (`ConvexAnalysis.ConvexFun.exists_mem_subdifferential_le_inner`)
gives a `t₀ > 0` with `f i (x + t₀ • d) < F x + t₀ σ`, and convexity on the segment
(`ConvexAnalysis.ConvexFun.apply_add_smul_lt_of_lt`) gives `f i (x + t • d) < F x + t σ` for
`0 < t ≤ t₀`. An inactive `f i` satisfies the same inequality for small `t` by upper semicontinuity
alone, so its convexity is not needed. So `F (x + t • d) < F x + t σ < F x + t ⟪d, u⟫` for small
`t > 0`, against the subgradient inequality of `u`.

The convex hull is closed in every Hilbert space. Each `∂f i x` is bounded, closed and convex, hence
weakly compact: closed balls are weakly compact by the Banach–Alaoglu theorem in the dual,
transported by the Riesz isometry (`ConvexAnalysis.isCompact_image_toWeakSpace_closedBall`), and
closed convex sets are weakly closed. The convex hull of finitely many compact convex sets in the
topological vector space `WeakSpace ℝ H` is compact (`ConvexAnalysis.isCompact_convexHull_iUnion`,
by induction with convex joins), so it is weakly closed (the weak topology is Hausdorff), hence
closed.

Upper semicontinuity is needed for inactive and for active functions. On `ℝ`, `f₁ = 0` and
`f₂ = ι_{(-∞, 0]} - 1` (inactive at `0`, not upper semicontinuous there) give
`∂(max f₁ f₂) 0 = [0, ∞)`, but the hull is `{0}`. In `ℝ²`, the indicators of two closed unit discs
that touch at `0` (both active) give `∂(max) 0 = ℝ²`, but the hull is a line.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Theorem 17.18 (the max formula) and Theorem 18.5 (the max
  rule, of Dubovitskii and Milyutin).
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Corollary
  9.8.2, Theorems 17.1 (Carathéodory's theorem) and 17.2, and Theorem 23.4 (the max formula).
  Section 23 has no rule for the subdifferential of a maximum.

## Tags

max rule, Dubovitskii–Milyutin theorem, subdifferential of a maximum, active functions,
convex hull, weak compactness
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section ConvexHull

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- **Carathéodory's theorem with a fixed number of points**, special case of
[R, Theorem 17.1][R], which also allows directions: in a space of
dimension `n`, the convex hull of a nonempty set `s` is the image of `Δ × sⁿ⁺¹`, with `Δ` the
standard simplex in `ℝⁿ⁺¹`, under `(w, z) ↦ ∑ j, w j • z j`. Mathlib's
`eq_pos_convex_span_of_mem_convexHull` gives affinely independent points, at most `n + 1` of
them; the rest is padding with the weight `0`. -/
theorem convexHull_eq_image_fin {s : Set E} (hs : s.Nonempty) :
    convexHull ℝ s = (fun q : (Fin (Module.finrank ℝ E + 1) → ℝ) ×
        (Fin (Module.finrank ℝ E + 1) → E) ↦ ∑ j, q.1 j • q.2 j) ''
      ((univ.pi (fun _ ↦ Icc 0 1) ∩ {w | ∑ j, w j = 1}) ×ˢ univ.pi fun _ ↦ s) := by
  classical
  obtain ⟨p, hp⟩ := hs
  set n := Module.finrank ℝ E + 1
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
    have hw'0 : ∀ j ∉ range e, w' j = 0 := fun j hj ↦ by
      simp only [w', Function.extend_apply' _ _ _ hj, Pi.zero_apply]
    have hz'p : ∀ j ∉ range e, z' j = p := fun j hj ↦ Function.extend_apply' _ _ _ hj
    have hw'0le : ∀ j, 0 ≤ w' j := fun j ↦ by
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        exact hw' i ▸ (hw0 i).le
      · rw [hw'0 j hj]
    have hw'1 : ∑ j, w' j = 1 :=
      (Fintype.sum_of_injective e e.injective w w' hw'0 fun i ↦ (hw' i).symm).symm.trans hw1
    refine ⟨(w', z'), ⟨⟨fun j _ ↦ ⟨hw'0le j, ?_⟩, hw'1⟩, fun j _ ↦ ?_⟩, ?_⟩
    · exact hw'1 ▸ Finset.single_le_sum (fun i _ ↦ hw'0le i) (Finset.mem_univ j)
    · change z' j ∈ s
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        exact (hz' i).symm ▸ hzs (mem_range_self i)
      · exact (hz'p j hj).symm ▸ hp
    · exact (Fintype.sum_of_injective e e.injective _ (fun j ↦ w' j • z' j)
        (fun j hj ↦ by simp [hw'0 j hj]) fun i ↦ by simp [hw', hz']).symm
  · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun j _ ↦ (hw.1 j (mem_univ j)).1) hw.2
      fun j _ ↦ subset_convexHull ℝ s (hz j (mem_univ j))

/-- In finite dimension the convex hull of a compact set is compact [R, Theorem 17.2][R] (there in
`ℝⁿ`, here in any finite-dimensional real topological vector space): by Carathéodory's theorem
(`ConvexAnalysis.convexHull_eq_image_fin`) it is the image of a compact set. Mathlib has the case
of a finite set, `Set.Finite.isCompact_convexHull`; a candidate for Mathlib. -/
theorem isCompact_convexHull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  rw [convexHull_eq_image_fin hne]
  refine (((isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const)).prod
    (isCompact_univ_pi fun _ ↦ hs)).image ?_
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd)

end ConvexHull

section ConvexJoin

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- The convex join of two compact sets is compact: it is the image of `[0, 1] × s × t` under
`(θ, a, b) ↦ (1 - θ) • a + θ • b`. -/
theorem isCompact_convexJoin {s t : Set E} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin ℝ s t) := by
  have h : convexJoin ℝ s t =
      (fun p : ℝ × E × E ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2) '' (Icc 0 1 ×ˢ s ×ˢ t) := by
    ext z
    simp only [mem_convexJoin, segment_eq_image, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, θ, hθ, rfl⟩
      exact ⟨θ, a, b, ⟨hθ, ha, hb⟩, rfl⟩
    · rintro ⟨θ, a, b, ⟨hθ, ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, θ, hθ, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod (hs.prod ht)).image (by fun_prop)

/-- The convex hull of the union of finitely many compact convex sets is compact, more general than
[R, Corollary 9.8.2][R]: here in any real topological vector space. By induction on the number of
sets: the convex hull of `s ∪ t` is the convex join of the convex hulls (`convexHull_union`), and
`isCompact_convexJoin`. -/
theorem isCompact_convexHull_iUnion {ι : Type*} [Finite ι] {K : ι → Set E}
    (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, Convex ℝ (K i)) :
    IsCompact (convexHull ℝ (⋃ i, K i)) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ t : Finset ι, IsCompact (convexHull ℝ (⋃ i ∈ t, K i)) by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    rcases (K a).eq_empty_or_nonempty with h | h
    · rwa [h, empty_union]
    rcases (⋃ i ∈ t, K i).eq_empty_or_nonempty with h' | h'
    · rw [h', union_empty, (hKc a).convexHull_eq]
      exact hK a
    rw [convexHull_union h h', (hKc a).convexHull_eq]
    exact isCompact_convexJoin (hK a) ih

end ConvexJoin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
  {f : ι → H → EReal} {u x : H}

/-- A subgradient of an active function `f i`, one with `f i x = ⨆ j, f j x`, is a subgradient of
the supremum. -/
theorem HasSubgradientAt.iSup {i : ι} (h : HasSubgradientAt (f i) u x)
    (hi : f i x = ⨆ j, f j x) : HasSubgradientAt (fun y ↦ ⨆ j, f j y) u x := by
  refine ⟨?_, ?_, fun y ↦ ?_⟩
  · exact ConvexAnalysis.mem_effectiveDomain.2 (hi ▸ h.mem_effectiveDomain)
  · exact hi ▸ h.bot_lt
  · exact hi ▸ (h.le y).trans (le_iSup (fun j ↦ f j y) i)

/-- The easy inclusion of the max rule, for any family: the closed convex hull of the
subgradients of the active functions consists of subgradients of the supremum. -/
theorem closedConvexHull_subset_subdifferential_iSup (f : ι → H → EReal) (x : H) :
    closedConvexHull ℝ (⋃ (i) (_ : f i x = ⨆ j, f j x), subdifferential (f i) x) ⊆
      subdifferential (fun y ↦ ⨆ i, f i y) x := by
  refine closedConvexHull_min ?_ (convex_subdifferential _ x) (isClosed_subdifferential _ x)
  simp only [iUnion_subset_iff]
  exact fun i hi v hv ↦ HasSubgradientAt.iSup hv hi

variable [CompleteSpace H]

/-- In a Hilbert space, the convex hull of the union of finitely many bounded closed convex sets
is closed. The sets are weakly compact (`Convex.isCompact_image_toWeakSpace`), so the convex hull
of their union is weakly compact (`isCompact_convexHull_iUnion` in `WeakSpace ℝ H`), hence weakly
closed, hence closed. -/
theorem isClosed_convexHull_iUnion [Finite ι] {K : ι → Set H} (hK : ∀ i, Convex ℝ (K i))
    (hKc : ∀ i, IsClosed (K i)) (hKb : ∀ i, Bornology.IsBounded (K i)) :
    IsClosed (convexHull ℝ (⋃ i, K i)) := by
  have h := isCompact_convexHull_iUnion
    (fun i ↦ Convex.isCompact_image_toWeakSpace (hK i) (hKc i) (hKb i))
    (fun i ↦ (hK i).linear_image (toWeakSpace ℝ H).toLinearMap)
  rw [← image_iUnion, ← LinearEquiv.coe_toLinearMap, ← LinearMap.image_convexHull] at h
  exact isClosed_of_isClosed_image_toWeakSpace h.isClosed

/-- The max rule with the closed convex hull, by separation; `subdifferential_iSup_eq_convexHull`
shows that the closure is not needed. -/
private theorem subdifferential_iSup_eq_closedConvexHull [Finite ι]
    (hf : ∀ i, f i x = ⨆ j, f j x → ConvexFun (f i)) (hc : ∀ i, UpperSemicontinuousAt (f i) x) :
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
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 x (by simp))
  -- along the ray `x + t • d`, every `f i` is eventually below `r + t σ`
  have hev : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), f i (x + t • d) < ((r + t * σ : ℝ) : EReal) := by
    intro i
    rcases (le_iSup (fun j ↦ f j x) i).lt_or_eq with hlt | heq
    · -- an inactive function, by upper semicontinuity
      rw [hr] at hlt
      obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), c < r + t * σ :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 r (by simp))
          |>.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.1 hc2))
      filter_upwards [hray.eventually (hc i c hc1), h2] with t h1 h2
      exact h1.trans (EReal.coe_lt_coe_iff.2 h2)
    · -- an active function: no subgradient has `⟪d, v⟫ ≥ σ`, so the max formula fails for `σ`
      have hfi : f i x = r := heq.trans hr
      obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt (hc i)
        (by rw [mem_effectiveDomain, hfi]; exact EReal.coe_lt_top r)
      have hnot : ¬∀ t : ℝ, 0 < t → f i x + ((t * σ : ℝ) : EReal) ≤ f i (x + t • d) := by
        intro h
        obtain ⟨v, hv, hσv⟩ :=
          (hf i heq).exists_mem_subdifferential_le_inner (by rw [hfi]; exact EReal.bot_lt_coe r)
            hM h
        have hvK := hφK v (subset_closedConvexHull (mem_iUnion₂.2 ⟨i, heq, hv⟩))
        rw [← hd] at hvK
        linarith
      push Not at hnot
      obtain ⟨t₀, ht₀, hlt⟩ := hnot
      rw [hfi, ← EReal.coe_add] at hlt
      filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
      exact (hf i heq).apply_add_smul_lt_of_lt hfi.le ht.1 ht.2 hlt
  -- a small `t > 0` where every `f i` is below `r + t σ`
  obtain ⟨t, hti, ht⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  have := Fintype.ofFinite ι
  have h2 : (⨆ i, f i (x + t • d)) < ((r + t * σ : ℝ) : EReal) := by
    rw [← Finset.sup_univ_eq_iSup]
    exact (Finset.sup_lt_iff (EReal.bot_lt_coe _)).2 fun i _ ↦ hti i
  have h1 := hu' (x + t • d)
  rw [add_sub_cancel_left, real_inner_smul_left, hd] at h1
  have h3 := EReal.coe_lt_coe_iff.1 (h1.trans_lt h2)
  have h4 : t * σ < t * φ u := mul_lt_mul_of_pos_left hφu ht
  linarith

/-- **Max rule** in a Hilbert space (the Dubovitskii–Milyutin theorem [BC, Theorem 18.5][BC],
there for convex functions continuous at `x`): for finitely many `f i : H → EReal` that are upper
semicontinuous at `x` (for example continuous there), of which the active ones, those with
`f i x = ⨆ j, f j x`, are convex, the subdifferential of `⨆ i, f i` at `x` is the convex hull of
the subdifferentials of the active functions. The inactive functions need not be convex, and no
properness is assumed. Separation gives the closed convex hull; each `∂f i x` is bounded, closed
and convex, so the convex hull of their union is already closed (`isClosed_convexHull_iUnion`). -/
theorem subdifferential_iSup_eq_convexHull [Finite ι]
    (hf : ∀ i, f i x = ⨆ j, f j x → ConvexFun (f i)) (hc : ∀ i, UpperSemicontinuousAt (f i) x) :
    subdifferential (fun y ↦ ⨆ i, f i y) x =
      convexHull ℝ (⋃ (i) (_ : f i x = ⨆ j, f j x), subdifferential (f i) x) := by
  rw [subdifferential_iSup_eq_closedConvexHull hf hc, closedConvexHull_eq_closure_convexHull]
  refine (isClosed_convexHull_iUnion (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)).closure_eq <;>
    by_cases hi : f i x = ⨆ j, f j x <;> simp only [hi, iUnion_true, iUnion_false]
  exacts [convex_subdifferential _ x, convex_empty, isClosed_subdifferential _ x, isClosed_empty,
    isBounded_subdifferential_of_upperSemicontinuousAt (hc i), Bornology.isBounded_empty]

/-- The max rule without closure for continuous convex `g i : H → ℝ`, for example a maximum of
affine functions: the subdifferential is the convex hull of the subdifferentials of the active
functions. -/
theorem subdifferential_coe_iSup_eq_convexHull [Finite ι] [Nonempty ι] {g : ι → H → ℝ}
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i)) (x : H) :
    subdifferential (fun y ↦ ((⨆ i, g i y : ℝ) : EReal)) x =
      convexHull ℝ (⋃ (i) (_ : g i x = ⨆ j, g j x),
        subdifferential (fun y ↦ (g i y : EReal)) x) := by
  have hcoe : ∀ y, ((⨆ i, g i y : ℝ) : EReal) = ⨆ i, (g i y : EReal) := fun y ↦
    Finite.map_iSup_of_monotone _ EReal.coe_strictMono.monotone
  simp_rw [hcoe]
  have hact : ∀ i, (g i x = ⨆ j, g j x) ↔ ((g i x : EReal) = ⨆ j, (g j x : EReal)) := fun i ↦ by
    rw [← hcoe, EReal.coe_eq_coe_iff]
  simp_rw [hact]
  exact subdifferential_iSup_eq_convexHull (fun i _ ↦ convexFun_coe_iff.2 (hg i))
    fun i ↦ (continuous_coe_real_ereal.comp (hgc i)).continuousAt.upperSemicontinuousAt

omit [CompleteSpace H] in
/-- **Max rule in finite dimension**: the subdifferential of `⨆ i, f i` at `x` is the convex hull
of the subdifferentials of the active functions, which are assumed convex. A finite-dimensional
space is complete, so this is `subdifferential_iSup_eq_convexHull`. -/
theorem subdifferential_iSup_of_finiteDimensional [FiniteDimensional ℝ H] [Finite ι]
    (hf : ∀ i, f i x = ⨆ j, f j x → ConvexFun (f i)) (hc : ∀ i, UpperSemicontinuousAt (f i) x) :
    subdifferential (fun y ↦ ⨆ i, f i y) x =
      convexHull ℝ (⋃ (i) (_ : f i x = ⨆ j, f j x), subdifferential (f i) x) :=
  subdifferential_iSup_eq_convexHull hf hc

omit [CompleteSpace H] in
/-- The max rule in finite dimension at a common interior point of the domains. -/
theorem subdifferential_iSup_of_mem_interior [FiniteDimensional ℝ H] [Finite ι]
    (hf : ∀ i, ConvexFun (f i)) (hx : ∀ i, x ∈ interior (effectiveDomain (f i))) :
    subdifferential (fun y ↦ ⨆ i, f i y) x =
      convexHull ℝ (⋃ (i) (_ : f i x = ⨆ j, f j x), subdifferential (f i) x) :=
  subdifferential_iSup_of_finiteDimensional (fun i _ ↦ hf i)
    fun i ↦ (hf i).upperSemicontinuousAt_of_mem_interior (hx i)

end ConvexAnalysis
