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
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Weak convergence

A sequence `x` in a real Hilbert space `H` converges weakly to `z` if `⟪x k, y⟫ → ⟪z, y⟫` for
every `y`. We express weak convergence with Mathlib's weak topology `WeakSpace ℝ H`, as
`Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z))`, so that the topological
API (closed sets, semicontinuity, uniqueness of limits) applies. A *weak sequential cluster point*
of `x` is a `z` with `x ∘ φ ⇀ z` for some strictly monotone `φ`; statements spell this out.

## Main statements

In a real locally convex space `E`:

* `ConvexAnalysis.tendsto_toWeakSpace_of_tendsto`: convergence implies weak convergence
  (`ConvexAnalysis.tendsto_toWeakSpace_of_tendsto_sub`: `x ⇀ z` and `y k - x k → 0` give `y ⇀ z`),
  and
  `ConvexAnalysis.tendsto_apply_of_tendsto_toWeakSpace`: weak convergence implies convergence of
  `φ (x k)` for every continuous linear functional `φ`, and
  `ConvexAnalysis.tendsto_toWeakSpace_map`: continuous linear maps preserve weak convergence.
* `ConvexAnalysis.summable_of_mul_le_sub`: summability from telescoping bounds
  `c b k ≤ a k - a (k + 1)`, the step behind the summability of squared steps of descent and
  Fejér monotone sequences.
* `ConvexAnalysis.Convex.isClosed_image_toWeakSpace`: closed convex sets are weakly closed, and
  `ConvexAnalysis.Convex.mem_of_tendsto_toWeakSpace`: they contain the weak limits of their
  sequences. `ConvexAnalysis.isClosed_of_isClosed_image_toWeakSpace`: weakly closed sets are
  closed, so `ConvexAnalysis.Convex.isClosed_image_toWeakSpace_iff` for convex sets.
* `ConvexAnalysis.ConvexFun.lowerSemicontinuous_comp_toWeakSpace_symm`: a lower semicontinuous
  convex `f : E → EReal` is weakly lower semicontinuous (from
  `ConvexAnalysis.lowerSemicontinuous_comp_toWeakSpace_symm_of_convex_setOf_le`, for convex
  sublevel sets), and `ConvexAnalysis.ConvexFun.le_liminf_of_tendsto_toWeakSpace`:
  `f z ≤ liminf f (x k)` for `x ⇀ z`.
* `ConvexAnalysis.ConvexFun.isMinOn_of_tendsto_toWeakSpace`: the weak sequential cluster points of
  a minimizing sequence of such an `f` are minimizers.

In a real normed space `E`:

* `ConvexAnalysis.isBounded_range_of_tendsto_toWeakSpace`: weakly convergent sequences are
  bounded (uniform boundedness on the dual space, which is complete), and
  `ConvexAnalysis.norm_le_liminf_of_tendsto_toWeakSpace`: `‖z‖ ≤ liminf ‖x k‖` (Hahn–Banach).
* `ConvexAnalysis.tendsto_toWeakSpace_unique`: weak limits are unique.
* `ConvexAnalysis.tendsto_of_tendsto_toWeakSpace`: in finite dimension, weak convergence implies
  convergence in norm.

In a real inner product space `H`:

* `ConvexAnalysis.tendsto_toWeakSpace_iff_forall_inner_tendsto`: in a Hilbert space, weak
  convergence is convergence of the inner products with every `y` (Riesz).
* `ConvexAnalysis.tendsto_inner_of_tendsto_toWeakSpace_of_tendsto`: if `x ⇀ z` and `u → v` in
  norm, then `⟪x k, u k⟫ → ⟪z, v⟫`.
* `ConvexAnalysis.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm`: the **Radon–Riesz property**,
  `x ⇀ z` and `‖x k‖ → ‖z‖` imply `x → z` in norm.
* `ConvexAnalysis.tendsto_toWeakSpace_subseq_of_isBounded`: **weak sequential compactness**,
  every bounded sequence in a Hilbert space has a weakly convergent subsequence. The proof
  applies the sequential Banach–Alaoglu theorem in the dual of the closed span of the sequence,
  which is separable, and the Riesz representation in that subspace.
* `ConvexAnalysis.isCompact_image_toWeakSpace_closedBall`: **weak compactness** of closed balls
  in a Hilbert space, the Banach–Alaoglu theorem transported from the dual by the Riesz isometry,
  and `ConvexAnalysis.Convex.isCompact_image_toWeakSpace`: bounded closed convex sets are weakly
  compact.
* `ConvexAnalysis.tendsto_toWeakSpace_of_isBounded_of_forall_eq`: a bounded sequence whose weak
  sequential cluster points all equal `z` converges weakly to `z`.
* `ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner`: **Salzo's form of Opial's
  lemma**: a bounded sequence whose weak sequential cluster points lie in `C`, and for which
  `⟪x k, z - z'⟫` converges for all `z, z' ∈ C`, converges weakly to a point of `C`; in a metric
  `⟪P ·, ·⟫`, `ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner_map`.
* `ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_norm_sub`: **Opial's lemma**: if
  `‖x k - z‖` converges for every `z ∈ C` and every weak sequential cluster point of `x` lies in
  `C ≠ ∅`, then `x` converges weakly to a point of `C`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 2, 3, 9 and 11.
* [Z. Opial, *Weak convergence of the sequence of successive approximations for nonexpansive
  mappings*][Opial1967], Bull. Amer. Math. Soc. 73 (1967), 591–597.
* [S. Salzo, *The iterates of FISTA converge even under inexact computations and stochastic
  gradients*][Salzo2025], arXiv:2511.12665 (2025).

## Tags

weak convergence, weak topology, Hilbert space, weak sequential compactness, Banach–Alaoglu
theorem, weak lower semicontinuity, Opial's lemma, Radon–Riesz property
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped InnerProductSpace

namespace ConvexAnalysis

/-- If `‖v k‖² → 0`, then `v k → 0`. -/
theorem tendsto_zero_of_tendsto_norm_sq {E : Type*} [SeminormedAddCommGroup E] {ι : Type*}
    {l : Filter ι} {v : ι → E} (h : Tendsto (fun k ↦ ‖v k‖ ^ 2) l (𝓝 0)) : Tendsto v l (𝓝 0) := by
  have h1 := h.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h1
  exact tendsto_zero_iff_norm_tendsto_zero.2 h1

/-- If `c b k ≤ a k - a (k + 1)` with `c > 0`, `b ≥ 0` and `a ≥ 0`, then `b` is summable: the sums
`c ∑_{k < N} b k` telescope to at most `a 0`. -/
theorem summable_of_mul_le_sub {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ k, 0 ≤ b k)
    (ha : ∀ k, 0 ≤ a k) (hab : ∀ k, c * b k ≤ a k - a (k + 1)) : Summable b := by
  have hsum : ∀ N, c * ∑ k ∈ Finset.range N, b k ≤ a 0 - a N := fun N ↦ by
    rw [Finset.mul_sum, ← Finset.sum_range_sub']
    exact Finset.sum_le_sum fun k _ ↦ hab k
  refine summable_of_sum_range_le hb (c := a 0 / c) fun N ↦ ?_
  rw [le_div_iff₀ hc]
  linarith [hsum N, ha N]

/-- A sequence with summable squared norms tends to `0`. -/
theorem tendsto_zero_of_summable_norm_sq {E : Type*} [SeminormedAddCommGroup E] {v : ℕ → E}
    (h : Summable fun k ↦ ‖v k‖ ^ 2) : Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_norm_sq h.tendsto_atTop_zero

section LocallyConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- Convergence implies weak convergence. -/
theorem tendsto_toWeakSpace_of_tendsto {ι : Type*} {l : Filter ι} {x : ι → E} {z : E}
    (h : Tendsto x l (𝓝 z)) :
    Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z)) :=
  (WeakSpace.continuous_toWeakSpace.tendsto z).comp h

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- If `x ⇀ z` and `y k - x k → 0`, then `y ⇀ z`. -/
theorem tendsto_toWeakSpace_of_tendsto_sub {ι : Type*} {l : Filter ι} {x y : ι → E} {z : E}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z)))
    (hxy : Tendsto (fun k ↦ y k - x k) l (𝓝 0)) :
    Tendsto (fun k ↦ toWeakSpace ℝ E (y k)) l (𝓝 (toWeakSpace ℝ E z)) := by
  have h := hx.add (tendsto_toWeakSpace_of_tendsto hxy)
  simp only [← map_add, add_sub_cancel, map_zero, add_zero] at h
  exact h

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- Weak convergence implies convergence of `φ (x k)` for every continuous linear functional
`φ`. -/
theorem tendsto_apply_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι} {x : ι → E} {z : E}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z))) (φ : StrongDual ℝ E) :
    Tendsto (fun k ↦ φ (x k)) l (𝓝 (φ z)) :=
  ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) φ).tendsto _).comp h

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- Continuous linear maps preserve weak convergence: `x ⇀ z` implies `T (x k) ⇀ T z`
(Mathlib's `WeakSpace.map`). -/
theorem tendsto_toWeakSpace_map {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {ι : Type*} {l : Filter ι} {x : ι → E} {z : E} (T : E →L[ℝ] F)
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z))) :
    Tendsto (fun k ↦ toWeakSpace ℝ F (T (x k))) l (𝓝 (toWeakSpace ℝ F (T z))) :=
  ((WeakSpace.map T).continuous.tendsto _).comp h

/-- A closed convex set is weakly closed [BC, Theorem 3.34][BC]. -/
theorem Convex.isClosed_image_toWeakSpace {s : Set E} (hs : Convex ℝ s) (hsc : IsClosed s) :
    IsClosed (toWeakSpace ℝ E '' s) := by
  have h := hs.toWeakSpace_closure ℝ
  rw [hsc.closure_eq] at h
  rw [h]
  exact isClosed_closure

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- A weakly closed set is closed, since the weak topology is coarser than the topology of
`E`. -/
theorem isClosed_of_isClosed_image_toWeakSpace {s : Set E}
    (hs : IsClosed (toWeakSpace ℝ E '' s)) : IsClosed s := by
  simpa only [(toWeakSpace ℝ E).injective.preimage_image] using
    hs.preimage WeakSpace.continuous_toWeakSpace

/-- A convex set is weakly closed iff it is closed [BC, Theorem 3.34][BC]. -/
theorem Convex.isClosed_image_toWeakSpace_iff {s : Set E} (hs : Convex ℝ s) :
    IsClosed (toWeakSpace ℝ E '' s) ↔ IsClosed s :=
  ⟨isClosed_of_isClosed_image_toWeakSpace, Convex.isClosed_image_toWeakSpace hs⟩

/-- A closed convex set contains the weak limits of its sequences [BC, Corollary 3.35][BC]. -/
theorem Convex.mem_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι} [l.NeBot] {s : Set E}
    (hs : Convex ℝ s) (hsc : IsClosed s) {x : ι → E} {z : E}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z)))
    (hx : ∀ᶠ k in l, x k ∈ s) : z ∈ s := by
  obtain ⟨y, hy, hyz⟩ := (Convex.isClosed_image_toWeakSpace hs hsc).mem_of_tendsto h
    (hx.mono fun k hk ↦ mem_image_of_mem _ hk)
  rwa [(toWeakSpace ℝ E).injective hyz] at hy

/-- **Weak lower semicontinuity** of a lower semicontinuous function whose sublevel sets
`{x | f x ≤ t}`, `t : ℝ`, are convex: they are closed and convex, hence weakly closed. The
convex and the quasiconvex cases are
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_comp_toWeakSpace_symm` and
`ConvexAnalysis.QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm`. -/
theorem lowerSemicontinuous_comp_toWeakSpace_symm_of_convex_setOf_le {f : E → EReal}
    (hf : ∀ t : ℝ, Convex ℝ {x | f x ≤ t}) (hlsc : LowerSemicontinuous f) :
    LowerSemicontinuous (f ∘ (toWeakSpace ℝ E).symm) := by
  intro w y hy
  obtain ⟨t, hyt, htf⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have hS : IsClosed (toWeakSpace ℝ E '' {x | f x ≤ t}) :=
    Convex.isClosed_image_toWeakSpace (hf t) (hlsc.isClosed_preimage t)
  have hw : w ∈ (toWeakSpace ℝ E '' {x | f x ≤ t})ᶜ := by
    rintro ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply] at htf
    exact (not_le.2 htf) hx
  filter_upwards [hS.isOpen_compl.mem_nhds hw] with w' hw'
  refine hyt.trans (not_le.1 fun h ↦ hw' ⟨_, h, ?_⟩)
  simp

/-- **Weak lower semicontinuity** [BC, Theorem 9.1][BC]: a lower semicontinuous convex function is
lower semicontinuous for the weak topology. -/
theorem ConvexFun.lowerSemicontinuous_comp_toWeakSpace_symm {f : E → EReal} (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) : LowerSemicontinuous (f ∘ (toWeakSpace ℝ E).symm) :=
  lowerSemicontinuous_comp_toWeakSpace_symm_of_convex_setOf_le hf.convex_setOf_le_coe hlsc

/-- **Weak lower semicontinuity**, sequential form [BC, Theorem 9.1][BC]: for a lower semicontinuous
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

/-- The weak sequential cluster points of a **minimizing sequence** of a lower semicontinuous
convex function are minimizers (compare [BC, Proposition 11.21][BC], for a weakly convergent
minimizing sequence): if `f (x k) → inf f` and `x ∘ φ ⇀ z`, then `z`
minimizes `f`. -/
theorem ConvexFun.isMinOn_of_tendsto_toWeakSpace {f : E → EReal} (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {x : ℕ → E}
    (hmin : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (⨅ y, f y))) {z : E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ k))) atTop (𝓝 (toWeakSpace ℝ E z))) :
    IsMinOn f univ z := by
  have h := hf.le_liminf_of_tendsto_toWeakSpace hlsc hz
  have hlim : Tendsto (fun k ↦ f (x (φ k))) atTop (𝓝 (⨅ y, f y)) :=
    hmin.comp hφ.tendsto_atTop
  rw [hlim.liminf_eq] at h
  exact isMinOn_univ_iff.2 fun y ↦ h.trans (iInf_le _ y)

end LocallyConvex

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A weakly convergent sequence in a real normed space is bounded [BC, Lemma 2.46][BC], by the
uniform boundedness principle on the dual space, which is complete: the functionals `φ ↦ φ (x k)` on
the dual are pointwise bounded. -/
theorem isBounded_range_of_tendsto_toWeakSpace {x : ℕ → E} {z : E}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E z))) :
    IsBounded (range x) := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k ↦ NormedSpace.inclusionInDoubleDual ℝ E (x k))
    fun φ ↦ by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
        (Metric.isBounded_range_of_tendsto _ (tendsto_apply_of_tendsto_toWeakSpace h φ))
      exact ⟨C, fun k ↦ by simpa using hC _ ⟨k, rfl⟩⟩
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [← (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map (x k)]
  exact hC k

/-- The norm is weakly sequentially lower semicontinuous: `x ⇀ z` implies
`‖z‖ ≤ liminf ‖x k‖` [BC, Lemma 2.42][BC]. The proof evaluates a norming functional of `z`
(Hahn–Banach). -/
theorem norm_le_liminf_of_tendsto_toWeakSpace {x : ℕ → E} {z : E}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E z))) :
    ‖z‖ ≤ liminf (fun k ↦ ‖x k‖) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace h)
  have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖x k‖) :=
    isCoboundedUnder_ge_of_le atTop fun k ↦ hC _ ⟨k, rfl⟩
  obtain ⟨φ, hφ1, hφz⟩ := exists_dual_vector'' ℝ z
  have hlim := tendsto_apply_of_tendsto_toWeakSpace h φ
  simp only [hφz, RCLike.ofReal_real_eq_id, id_eq] at hlim
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le hcob ?_
  filter_upwards [hlim.eventually (lt_mem_nhds hc)] with k hk
  refine hk.le.trans ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact (φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ1)

/-- Weak limits are unique. -/
theorem tendsto_toWeakSpace_unique {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → E} {z z' : E}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z)))
    (h' : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) l (𝓝 (toWeakSpace ℝ E z'))) : z = z' :=
  (toWeakSpace ℝ E).injective (tendsto_nhds_unique h h')

/-- In finite dimension (a proper space), weak convergence implies convergence in norm. -/
theorem tendsto_of_tendsto_toWeakSpace [ProperSpace E] {x : ℕ → E} {z : E}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E z))) :
    Tendsto x atTop (𝓝 z) := by
  have hb := isBounded_range_of_tendsto_toWeakSpace h
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hb (x := fun n ↦ x (ns n))
    fun n ↦ mem_range_self _
  refine ⟨φ, ?_⟩
  have h1 := tendsto_toWeakSpace_of_tendsto ha
  have h2 : Tendsto (fun n ↦ toWeakSpace ℝ E (x (ns (φ n)))) atTop (𝓝 (toWeakSpace ℝ E z)) :=
    (h.comp hns).comp hφ.tendsto_atTop
  rw [tendsto_toWeakSpace_unique h1 h2] at ha
  exact ha

/-- A weakly convergent sequence in a finite-dimensional subspace `W` converges in norm (`E` itself
may be infinite-dimensional). -/
theorem tendsto_of_tendsto_toWeakSpace_of_forall_mem {W : Submodule ℝ E} [FiniteDimensional ℝ W]
    {x : ℕ → E} {z : E} (hW : ∀ k, x k ∈ W)
    (h : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E z))) :
    Tendsto x atTop (𝓝 z) := by
  set u : ℕ → W := fun k ↦ ⟨x k, hW k⟩
  have hb : IsBounded (range u) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace h)
    exact isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨k, rfl⟩; exact hC _ ⟨k, rfl⟩⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hb (x := fun n ↦ u (ns n))
    fun n ↦ mem_range_self _
  refine ⟨φ, ?_⟩
  have ha' : Tendsto (fun n ↦ x (ns (φ n))) atTop (𝓝 (a : E)) :=
    (continuous_subtypeVal.tendsto a).comp ha
  have h1 := tendsto_toWeakSpace_of_tendsto ha'
  have h2 : Tendsto (fun n ↦ toWeakSpace ℝ E (x (ns (φ n)))) atTop (𝓝 (toWeakSpace ℝ E z)) :=
    (h.comp hns).comp hφ.tendsto_atTop
  rw [tendsto_toWeakSpace_unique h1 h2] at ha'
  exact ha'

end Normed

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak convergence implies convergence of the inner products with every `y`. -/
theorem tendsto_inner_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι} {x : ι → H} {z : H}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z))) (y : H) :
    Tendsto (fun k ↦ ⟪x k, y⟫_ℝ) l (𝓝 ⟪z, y⟫_ℝ) := by
  simpa [real_inner_comm y] using tendsto_apply_of_tendsto_toWeakSpace h (innerSL ℝ y)

/-- In a Hilbert space, **weak convergence** `x ⇀ z` means `⟪x k, y⟫ → ⟪z, y⟫` for every `y`
(the definition of weak convergence in [BC, Section 2.4][BC]), since every continuous linear
functional is an inner product (Riesz). -/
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

/-- **Weak–strong convergence of inner products** [BC, Lemma 2.51][BC]: if `x ⇀ z` and `u → v` in
norm, then `⟪x k, u k⟫ → ⟪z, v⟫`. -/
theorem tendsto_inner_of_tendsto_toWeakSpace_of_tendsto {x u : ℕ → H} {z v : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hu : Tendsto u atTop (𝓝 v)) : Tendsto (fun k ↦ ⟪x k, u k⟫_ℝ) atTop (𝓝 ⟪z, v⟫_ℝ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace hx)
  -- `⟪x k, u k⟫ = ⟪x k, v⟫ + ⟪x k, u k - v⟫` and `|⟪x k, u k - v⟫| ≤ C ‖u k - v‖`
  have h1 : Tendsto (fun k ↦ ⟪x k, u k - v⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul C)
    calc ‖⟪x k, u k - v⟫_ℝ‖ ≤ ‖x k‖ * ‖u k - v‖ := norm_inner_le_norm _ _
      _ ≤ C * ‖u k - v‖ := by gcongr; exact hC _ ⟨k, rfl⟩
  have h2 := (tendsto_inner_of_tendsto_toWeakSpace hx v).add h1
  rw [add_zero] at h2
  exact h2.congr fun k ↦ by rw [← inner_add_right, add_sub_cancel]

/-- The **Radon–Riesz property** of Hilbert spaces [BC, Corollary 2.52][BC]: if `x ⇀ z` and
`‖x k‖ → ‖z‖`, then `x → z` in norm. -/
theorem tendsto_of_tendsto_toWeakSpace_of_tendsto_norm {ι : Type*} {l : Filter ι} {x : ι → H}
    {z : H} (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z)))
    (hn : Tendsto (fun k ↦ ‖x k‖) l (𝓝 ‖z‖)) : Tendsto x l (𝓝 z) := by
  -- `‖x k - z‖² = ‖x k‖² - 2 ⟪x k, z⟫ + ‖z‖² → 0`
  have h := ((hn.pow 2).sub ((tendsto_inner_of_tendsto_toWeakSpace hx z).const_mul 2)).add_const
    (‖z‖ ^ 2)
  rw [real_inner_self_eq_norm_sq, show ‖z‖ ^ 2 - 2 * ‖z‖ ^ 2 + ‖z‖ ^ 2 = 0 by ring] at h
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_tendsto_norm_sq (h.congr fun k ↦ ?_))
  rw [norm_sub_sq_real]

/-- **Weak sequential compactness** [BC, Lemma 2.45][BC]: every bounded sequence in a Hilbert space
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
[BC, Lemma 2.46][BC]. -/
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

/-- **Salzo's form of Opial's lemma in a metric `P`** (a variant of [Salzo][Salzo2025], which is
the case `P = id`): if `x` is bounded, every weak sequential cluster point of `x` lies in `C`, and
`⟪x k, P (z - z')⟫` converges for all `z, z' ∈ C`, where `P : H → H` satisfies
`⟪w, P w⟫ = 0 → w = 0` (for example a positive definite operator), then `x` converges weakly to a
point of `C`. Two weak cluster points `z`, `z'` in `C` give the same limit
`⟪z, P (z - z')⟫ = ⟪z', P (z - z')⟫`, so they coincide. With `P = id` this is
`ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner`; a positive definite
self-adjoint `P` gives Opial's lemma in the norm `⟪P ·, ·⟫^(1/2)`, as used for preconditioned
proximal point methods. -/
theorem exists_mem_tendsto_toWeakSpace_of_tendsto_inner_map [CompleteSpace H] {C : Set H}
    {x : ℕ → H} (P : H → H) (hP : ∀ w, ⟪w, P w⟫_ℝ = 0 → w = 0) (hx : IsBounded (range x))
    (hconv : ∀ z ∈ C, ∀ z' ∈ C, ∃ a, Tendsto (fun k ↦ ⟪x k, P (z - z')⟫_ℝ) atTop (𝓝 a))
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, φ, hφ, hz⟩ := tendsto_toWeakSpace_subseq_of_isBounded hx
  have hzC := hclus z φ hφ hz
  refine ⟨z, hzC, tendsto_toWeakSpace_of_isBounded_of_forall_eq hx fun z' ψ hψ hz' ↦ ?_⟩
  obtain ⟨a, ha⟩ := hconv z hzC z' (hclus z' ψ hψ hz')
  have e1 := tendsto_nhds_unique (tendsto_inner_of_tendsto_toWeakSpace hz (P (z - z')))
    (ha.comp hφ.tendsto_atTop)
  have e2 := tendsto_nhds_unique (tendsto_inner_of_tendsto_toWeakSpace hz' (P (z - z')))
    (ha.comp hψ.tendsto_atTop)
  have h0 : ⟪z - z', P (z - z')⟫_ℝ = 0 := by
    rw [inner_sub_left]
    linarith
  exact (sub_eq_zero.1 (hP _ h0)).symm

/-- **Salzo's form of Opial's lemma** [Salzo][Salzo2025]: if `x` is bounded, every weak sequential
cluster point of `x` lies in `C`, and `⟪x k, z - z'⟫` converges for all `z, z' ∈ C`, then `x`
converges weakly to a point of `C`. Two weak cluster points `z`, `z'` in `C` give the same limit
`⟪z, z - z'⟫ = ⟪z', z - z'⟫`, so they coincide. -/
theorem exists_mem_tendsto_toWeakSpace_of_tendsto_inner [CompleteSpace H] {C : Set H}
    {x : ℕ → H} (hx : IsBounded (range x))
    (hconv : ∀ z ∈ C, ∀ z' ∈ C, ∃ a, Tendsto (fun k ↦ ⟪x k, z - z'⟫_ℝ) atTop (𝓝 a))
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  exists_mem_tendsto_toWeakSpace_of_tendsto_inner_map id
    (fun _ h ↦ inner_self_eq_zero.1 h) hx hconv hclus

/-- **Opial's lemma** [BC, Lemma 2.47][BC] ([Opial][Opial1967]): if `‖x k - z‖` converges for every
`z` in a nonempty set `C`, and every weak sequential cluster point of `x` lies in `C`, then `x`
converges weakly to a point of `C`. This is a case of Salzo's form
`exists_mem_tendsto_toWeakSpace_of_tendsto_inner`, since
`2 ⟪x k, z - z'⟫ = ‖x k - z'‖² - ‖x k - z‖² - ‖z'‖² + ‖z‖²`. -/
theorem exists_mem_tendsto_toWeakSpace_of_tendsto_norm_sub [CompleteSpace H] {C : Set H}
    {x : ℕ → H} (hC : C.Nonempty) (hconv : ∀ z ∈ C, ∃ a, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 a))
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨c, hc⟩ := hC
  have hbdd : IsBounded (range x) := by
    obtain ⟨a, ha⟩ := hconv c hc
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ ha)
    refine (Metric.isBounded_iff_subset_closedBall c).2 ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa [dist_eq_norm] using hM _ ⟨k, rfl⟩
  refine exists_mem_tendsto_toWeakSpace_of_tendsto_inner hbdd (fun z hz z' hz' ↦ ?_) hclus
  obtain ⟨a, ha⟩ := hconv z hz
  obtain ⟨b, hb⟩ := hconv z' hz'
  refine ⟨(b ^ 2 - a ^ 2 - ‖z'‖ ^ 2 + ‖z‖ ^ 2) / 2,
    (((((hb.pow 2).sub (ha.pow 2)).sub_const _).add_const _).div_const 2).congr fun k ↦ ?_⟩
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  ring

/-- **Weak compactness of closed balls** [BC, Fact 2.34][BC]: closed balls of a Hilbert space are
compact in the weak topology. The inverse of the Riesz isometry `InnerProductSpace.toDual` is
continuous from the weak-* topology of the dual to the weak topology of `H` and maps closed balls
onto closed balls, so this is the Banach–Alaoglu theorem `WeakDual.isCompact_closedBall`. -/
theorem isCompact_image_toWeakSpace_closedBall [CompleteSpace H] (x : H) (r : ℝ) :
    IsCompact (toWeakSpace ℝ H '' Metric.closedBall x r) := by
  set R := InnerProductSpace.toDual ℝ H
  set ψ : WeakDual ℝ H → WeakSpace ℝ H := fun ℓ ↦
    toWeakSpace ℝ H (R.symm (WeakDual.toStrongDual ℓ))
  have hψ : Continuous ψ := by
    refine WeakSpace.continuous_of_continuous_eval fun φ ↦ ?_
    -- `φ (R.symm ℓ) = ⟪R.symm φ, R.symm ℓ⟫ = ℓ (R.symm φ)`
    have h : ∀ ℓ : WeakDual ℝ H, WeakSpace.pairing ℝ H (ψ ℓ) φ = ℓ (R.symm φ) := fun ℓ ↦ by
      simp only [ψ, WeakSpace.pairing_apply_toWeakSpace_apply]
      rw [← InnerProductSpace.toDual_symm_apply (x := R.symm (WeakDual.toStrongDual ℓ)) (y := φ),
        real_inner_comm, InnerProductSpace.toDual_symm_apply]
      rfl
    simp only [h]
    exact WeakDual.continuous_eval continuous_id _
  have himage : toWeakSpace ℝ H '' Metric.closedBall x r =
      ψ '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall (R x) r) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨StrongDual.toWeakDual (R z), ?_, by simp [ψ]⟩
      simpa [Metric.mem_closedBall, R.dist_map] using hz
    · rintro ⟨ℓ, hℓ, rfl⟩
      refine ⟨R.symm (WeakDual.toStrongDual ℓ), ?_, rfl⟩
      rw [Metric.mem_closedBall, ← R.dist_map, LinearIsometryEquiv.apply_symm_apply]
      exact hℓ
  rw [himage]
  exact (WeakDual.isCompact_closedBall (R x) r).image hψ

/-- Bounded closed convex sets of a Hilbert space are weakly compact [BC, Theorem 3.37][BC]. -/
theorem Convex.isCompact_image_toWeakSpace [CompleteSpace H] {s : Set H} (hs : Convex ℝ s)
    (hsc : IsClosed s) (hsb : IsBounded s) : IsCompact (toWeakSpace ℝ H '' s) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hsb
  exact (isCompact_image_toWeakSpace_closedBall 0 r).of_isClosed_subset
    (Convex.isClosed_image_toWeakSpace hs hsc) (image_mono hr)

end Hilbert

end ConvexAnalysis
