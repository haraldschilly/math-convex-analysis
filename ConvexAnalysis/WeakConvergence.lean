/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Weak convergence

A sequence `x` in a real Hilbert space `H` converges weakly to `z` if `⟪x k, y⟫ → ⟪z, y⟫` for
every `y`. We express weak convergence with Mathlib's weak topology `WeakSpace ℝ H`, as
`Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z))`, so that the topological
API (closed sets, semicontinuity, uniqueness of limits) applies. A *weak sequential cluster point*
of `x` is a `z` with `x ∘ φ ⇀ z` for some strictly monotone `φ`; statements spell this out.

## Main results

In a real locally convex space `E`:

* `ConvexAnalysis.tendsto_toWeakSpace_of_tendsto`: convergence implies weak convergence.
* `ConvexAnalysis.Convex.isClosed_image_toWeakSpace`: closed convex sets are weakly closed, and
  `ConvexAnalysis.Convex.mem_of_tendsto_toWeakSpace`: they contain the weak limits of their
  sequences.
* `ConvexAnalysis.ConvexFun.lowerSemicontinuous_comp_toWeakSpace_symm`: a lower semicontinuous
  convex `f : E → EReal` is weakly lower semicontinuous, and
  `ConvexAnalysis.ConvexFun.le_liminf_of_tendsto_toWeakSpace`: `f z ≤ liminf f (x k)` for `x ⇀ z`.

In a real inner product space `H`:

* `ConvexAnalysis.tendsto_toWeakSpace_iff_forall_inner_tendsto`: in a Hilbert space, weak
  convergence is convergence of the inner products with every `y` (Riesz).
* `ConvexAnalysis.tendsto_toWeakSpace_unique`: weak limits are unique.
* `ConvexAnalysis.isBounded_range_of_tendsto_toWeakSpace`: weakly convergent sequences in a
  Hilbert space are bounded (uniform boundedness), and
  `ConvexAnalysis.norm_le_liminf_of_tendsto_toWeakSpace`: `‖z‖ ≤ liminf ‖x k‖`.
* `ConvexAnalysis.tendsto_toWeakSpace_subseq_of_isBounded`: **weak sequential compactness**,
  every bounded sequence in a Hilbert space has a weakly convergent subsequence. The proof
  applies the sequential Banach–Alaoglu theorem in the dual of the closed span of the sequence,
  which is separable, and the Riesz representation in that subspace.
* `ConvexAnalysis.tendsto_toWeakSpace_of_isBounded_of_forall_eq`: a bounded sequence whose weak
  sequential cluster points all equal `z` converges weakly to `z`.
* `ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_norm_sub`: **Opial's lemma**: if
  `‖x k - z‖` converges for every `z ∈ C` and every weak sequential cluster point of `x` lies in
  `C ≠ ∅`, then `x` converges weakly to a point of `C`.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 2, 3 and 9.
* Z. Opial, *Weak convergence of the sequence of successive approximations for nonexpansive
  mappings*, Bull. Amer. Math. Soc. 73 (1967), 591–597.
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped InnerProductSpace

namespace ConvexAnalysis

/-- The sublevel sets `{x | f x ≤ t}`, `t : ℝ`, of a convex function are convex. -/
theorem ConvexFun.convex_setOf_le_coe {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → EReal}
    (hf : ConvexFun f) (t : ℝ) : Convex ℝ {x | f x ≤ t} := by
  intro x hx y hy a b ha hb hab
  have h := hf (show (x, t) ∈ epigraph f from hx) (show (y, t) ∈ epigraph f from hy) ha hb hab
  simp only [mem_epigraph, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
  rwa [← add_mul, hab, one_mul] at h

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- Convergence implies weak convergence. -/
theorem tendsto_toWeakSpace_of_tendsto {ι : Type*} {l : Filter ι} {x : ι → E} {z : E}
    (h : Tendsto x l (𝓝 z)) :
    Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z)) :=
  (WeakSpace.continuous_toWeakSpace.tendsto z).comp h

/-- A closed convex set is weakly closed [BC, Chapter 3]. -/
theorem Convex.isClosed_image_toWeakSpace {s : Set E} (hs : Convex ℝ s) (hsc : IsClosed s) :
    IsClosed (toWeakSpace ℝ E '' s) := by
  have h := hs.toWeakSpace_closure ℝ
  rw [hsc.closure_eq] at h
  rw [h]
  exact isClosed_closure

/-- A closed convex set contains the weak limits of its sequences [BC, Chapter 3]. -/
theorem Convex.mem_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι} [l.NeBot] {s : Set E}
    (hs : Convex ℝ s) (hsc : IsClosed s) {x : ι → E} {z : E}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z)))
    (hx : ∀ᶠ k in l, x k ∈ s) : z ∈ s := by
  obtain ⟨y, hy, hyz⟩ := (Convex.isClosed_image_toWeakSpace hs hsc).mem_of_tendsto h
    (hx.mono fun k hk ↦ mem_image_of_mem _ hk)
  rwa [(toWeakSpace ℝ E).injective hyz] at hy

/-- **Weak lower semicontinuity** [BC, Chapter 9]: a lower semicontinuous convex function is
lower semicontinuous for the weak topology. -/
theorem ConvexFun.lowerSemicontinuous_comp_toWeakSpace_symm {f : E → EReal} (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) : LowerSemicontinuous (f ∘ (toWeakSpace ℝ E).symm) := by
  intro w y hy
  obtain ⟨t, hyt, htf⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have hS : IsClosed (toWeakSpace ℝ E '' {x | f x ≤ t}) :=
    Convex.isClosed_image_toWeakSpace (hf.convex_setOf_le_coe t) (hlsc.isClosed_preimage t)
  have hw : w ∈ (toWeakSpace ℝ E '' {x | f x ≤ t})ᶜ := by
    rintro ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply] at htf
    exact (not_le.2 htf) hx
  filter_upwards [hS.isOpen_compl.mem_nhds hw] with w' hw'
  refine hyt.trans (not_le.1 fun h ↦ hw' ⟨_, h, ?_⟩)
  simp

/-- **Weak lower semicontinuity**, sequential form [BC, Chapter 9]: for a lower semicontinuous
convex `f` and `x ⇀ z`, `f z ≤ liminf f (x k)`. -/
theorem ConvexFun.le_liminf_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι} {f : E → EReal}
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) {x : ι → E} {z : E}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z))) :
    f z ≤ liminf (fun k ↦ f (x k)) l := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  have hev := hf.lowerSemicontinuous_comp_toWeakSpace_symm hlsc (toWeakSpace ℝ E z) c
    (by simpa using hc)
  filter_upwards [h.eventually hev] with k hk
  simpa using hk.le

end LocallyConvex

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak limits are unique. -/
theorem tendsto_toWeakSpace_unique {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → H} {z z' : H}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z)))
    (h' : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z'))) : z = z' :=
  (toWeakSpace ℝ H).injective (tendsto_nhds_unique h h')

/-- Weak convergence implies convergence of the inner products with every `y`. -/
theorem tendsto_inner_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι} {x : ι → H} {z : H}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z))) (y : H) :
    Tendsto (fun k ↦ ⟪x k, y⟫_ℝ) l (𝓝 ⟪z, y⟫_ℝ) := by
  have := ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ H) (innerSL ℝ y)).tendsto
    _).comp h
  simpa [Function.comp_def, real_inner_comm y] using this

/-- In a Hilbert space, **weak convergence** `x ⇀ z` means `⟪x k, y⟫ → ⟪z, y⟫` for every `y`
[BC, Chapter 2], since every continuous linear functional is an inner product (Riesz). -/
theorem tendsto_toWeakSpace_iff_forall_inner_tendsto [CompleteSpace H] {ι : Type*}
    {l : Filter ι} {x : ι → H} {z : H} :
    Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z)) ↔
      ∀ y, Tendsto (fun k ↦ ⟪x k, y⟫_ℝ) l (𝓝 ⟪z, y⟫_ℝ) := by
  refine ⟨tendsto_inner_of_tendsto_toWeakSpace, fun h ↦ ?_⟩
  rw [(LinearMap.IsWeak.isInducing (WeakSpace.pairing ℝ H)).tendsto_nhds_iff, tendsto_pi_nhds]
  intro f
  have hf := h ((InnerProductSpace.toDual ℝ H).symm f)
  simp only [real_inner_comm ((InnerProductSpace.toDual ℝ H).symm f),
    InnerProductSpace.toDual_symm_apply] at hf
  simpa [Function.comp_def] using hf

/-- A weakly convergent sequence in a Hilbert space is bounded [BC, Chapter 2], by the uniform
boundedness principle. -/
theorem isBounded_range_of_tendsto_toWeakSpace [CompleteSpace H] {x : ℕ → H} {z : H}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) :
    IsBounded (range x) := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k ↦ innerSL ℝ (x k)) fun y ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (tendsto_inner_of_tendsto_toWeakSpace h y))
    exact ⟨C, fun k ↦ by simpa using hC _ ⟨k, rfl⟩⟩
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  simpa [innerSL_apply_norm] using hC k

/-- The norm is weakly sequentially lower semicontinuous: `x ⇀ z` implies
`‖z‖ ≤ liminf ‖x k‖` [BC, Chapter 2]. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace [CompleteSpace H] {x : ℕ → H} {z : H}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) :
    ‖z‖ ≤ liminf (fun k ↦ ‖x k‖) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace h)
  have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖x k‖) :=
    isCoboundedUnder_ge_of_le atTop fun k ↦ hC _ ⟨k, rfl⟩
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le hcob ?_
  rcases le_or_gt c 0 with hc0 | hc0
  · exact Eventually.of_forall fun k ↦ hc0.trans (norm_nonneg _)
  have hz : 0 < ‖z‖ := hc0.trans hc
  have hlim := tendsto_inner_of_tendsto_toWeakSpace h z
  rw [real_inner_self_eq_norm_sq] at hlim
  have hcz : c * ‖z‖ < ‖z‖ ^ 2 := by nlinarith
  filter_upwards [hlim.eventually (lt_mem_nhds hcz)] with k hk
  exact (lt_of_mul_lt_mul_right (hk.trans_le (real_inner_le_norm (x k) z)) hz.le).le

/-- **Weak sequential compactness** [BC, Chapter 2]: every bounded sequence in a Hilbert space
has a weakly convergent subsequence. -/
theorem tendsto_toWeakSpace_subseq_of_isBounded [CompleteSpace H] {x : ℕ → H}
    (hx : IsBounded (range x)) :
    ∃ z, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hx
  -- the closed span `V` of the sequence is a separable Hilbert space
  set V : Submodule ℝ H := (Submodule.span ℝ (range x)).topologicalClosure
  have hxV : ∀ k, x k ∈ V := fun k ↦
    (Submodule.span ℝ (range x)).le_topologicalClosure (Submodule.subset_span ⟨k, rfl⟩)
  have : TopologicalSpace.SeparableSpace V := by
    have hsep : TopologicalSpace.IsSeparable (V : Set H) := by
      rw [Submodule.topologicalClosure_coe]
      exact (countable_range x).isSeparable.span.closure
    exact hsep.separableSpace
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- the functionals `⟪x k, ·⟫` on `V` lie in a ball of the dual (sequential Banach–Alaoglu)
  let ℓ : ℕ → WeakDual ℝ V := fun k ↦ StrongDual.toWeakDual (innerSL ℝ (⟨x k, hxV k⟩ : V))
  have hℓ : ∀ k, ℓ k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R := fun k ↦ by
    have h1 : ‖innerSL ℝ (⟨x k, hxV k⟩ : V)‖ ≤ R := by
      simpa [innerSL_apply_norm] using hR _ ⟨k, rfl⟩
    exact mem_closedBall_zero_iff.2 h1
  obtain ⟨ℓ₀, -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ V 0 R hℓ
  set w : V := (InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual ℓ₀)
  refine ⟨w, φ, hφ, tendsto_toWeakSpace_iff_forall_inner_tendsto.2 fun y ↦ ?_⟩
  -- reduce to `y ∈ V` with the orthogonal projection onto `V`
  have hP : ∀ u ∈ V, ⟪u, y⟫_ℝ = ⟪u, V.starProjection y⟫_ℝ := fun u hu ↦ by
    have h0 := Submodule.starProjection_inner_eq_zero y u hu
    rw [inner_sub_left] at h0
    rw [real_inner_comm y u, real_inner_comm (V.starProjection y) u]
    linarith
  have hy := WeakDual.tendsto_iff_forall_eval_tendsto.1 hlim
    ⟨V.starProjection y, V.starProjection_apply_mem y⟩
  rw [hP _ w.2]
  simp only [hP _ (hxV _)]
  have hw : ⟪w, (⟨V.starProjection y, V.starProjection_apply_mem y⟩ : V)⟫_ℝ =
      ℓ₀ ⟨V.starProjection y, V.starProjection_apply_mem y⟩ :=
    InnerProductSpace.toDual_symm_apply
  rw [Submodule.coe_inner] at hw
  rw [hw]
  simpa [ℓ, Function.comp_def] using hy

/-- A bounded sequence whose weak sequential cluster points all equal `z` converges weakly to `z`
[BC, Chapter 2]. -/
theorem tendsto_toWeakSpace_of_isBounded_of_forall_eq [CompleteSpace H] {x : ℕ → H} {z : H}
    (hx : IsBounded (range x))
    (h : ∀ z' (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z')) → z' = z) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  by_contra hne
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hne
  obtain ⟨φ, hφ, hφU⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨z', ψ, hψ, hz'⟩ := tendsto_toWeakSpace_subseq_of_isBounded (x := fun k ↦ x (φ k))
    (hx.subset (range_comp_subset_range φ x))
  rw [h z' (φ ∘ ψ) (hφ.comp hψ) hz'] at hz'
  obtain ⟨k, hk⟩ := (hz'.eventually_mem hU).exists
  exact hφU _ hk

/-- **Opial's lemma** [BC, Chapter 2]: if `‖x k - z‖` converges for every `z` in a nonempty set
`C`, and every weak sequential cluster point of `x` lies in `C`, then `x` converges weakly to a
point of `C`. -/
theorem exists_mem_tendsto_toWeakSpace_of_tendsto_norm_sub [CompleteSpace H] {C : Set H}
    {x : ℕ → H} (hC : C.Nonempty) (hconv : ∀ z ∈ C, ∃ a, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 a))
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨c, hc⟩ := hC
  have hbdd : IsBounded (range x) := by
    obtain ⟨a, ha⟩ := hconv c hc
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ ha)
    refine isBounded_iff_forall_norm_le.2 ⟨M + ‖c‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk := hM _ ⟨k, rfl⟩
    rw [norm_norm] at hk
    calc ‖x k‖ = ‖(x k - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖x k - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ M + ‖c‖ := by linarith
  obtain ⟨z, φ, hφ, hz⟩ := tendsto_toWeakSpace_subseq_of_isBounded hbdd
  have hzC := hclus z φ hφ hz
  refine ⟨z, hzC, tendsto_toWeakSpace_of_isBounded_of_forall_eq hbdd fun z' ψ hψ hz' ↦ ?_⟩
  -- two weak cluster points `z`, `z'` in `C` coincide
  obtain ⟨a, ha⟩ := hconv z hzC
  obtain ⟨b, hb⟩ := hconv z' (hclus z' ψ hψ hz')
  have key : ∀ k, 2 * ⟪x k, z - z'⟫_ℝ = ‖x k - z'‖ ^ 2 - ‖x k - z‖ ^ 2 - ‖z'‖ ^ 2 + ‖z‖ ^ 2 := by
    intro k
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    ring
  have hlim : Tendsto (fun k ↦ 2 * ⟪x k, z - z'⟫_ℝ) atTop
      (𝓝 (b ^ 2 - a ^ 2 - ‖z'‖ ^ 2 + ‖z‖ ^ 2)) := by
    simp_rw [key]
    exact (((hb.pow 2).sub (ha.pow 2)).sub_const _).add_const _
  have e1 := tendsto_nhds_unique ((tendsto_inner_of_tendsto_toWeakSpace hz (z - z')).const_mul 2)
    (hlim.comp hφ.tendsto_atTop)
  have e2 := tendsto_nhds_unique ((tendsto_inner_of_tendsto_toWeakSpace hz' (z - z')).const_mul 2)
    (hlim.comp hψ.tendsto_atTop)
  have h0 : ⟪z - z', z - z'⟫_ℝ = 0 := by
    rw [inner_sub_left]
    linarith
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 h0)).symm

end Hilbert

end ConvexAnalysis
