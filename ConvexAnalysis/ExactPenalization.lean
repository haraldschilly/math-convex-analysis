/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.LocalExtr

/-!
# Exact penalization by the distance function

Let `f` be Lipschitz with constant `K` on a set `S`, and let `x ∈ C ⊆ S` minimize `f` over `C`. Then
`x` minimizes `f + k dist (·, C)` over `S` for every `k ≥ K`: the constraint `y ∈ C` is replaced by
a penalty with a finite weight [Clarke, Proposition 2.4.3][Clarke]. For `k > K` no minimizer is
added, up to closure. The statements hold in pseudometric spaces, and also for local minimizers.

## Main statements

* `ConvexAnalysis.IsMinOn.add_mul_infDist`: **exact penalization**; a minimizer of `f` over `C`
  minimizes `f + k dist (·, C)` over `S`, if `K ≤ k`.
* `ConvexAnalysis.isMinOn_add_mul_infDist_iff`: for closed nonempty `C` and `K < k` the two problems
  have the same minimizers; `ConvexAnalysis.mem_closure_of_isMinOn_add_mul_infDist` is the part that
  does not need a closed set.
* `ConvexAnalysis.IsMinOn.add_mul_of_infDist_le`: a residual `r` with `dist (·, C) ≤ m r` on `S` (an
  error bound) gives the exact penalty `k m r`.
  `ConvexAnalysis.exists_isMinOn_add_mul_sum_of_linear` in `HoffmanBound.lean` applies it to linear
  constraints.
* `ConvexAnalysis.IsLocalMinOn.add_mul_infDist`, `ConvexAnalysis.isLocalMin_add_mul_infDist_iff`:
  local minimizers, for `f` Lipschitz near `x`.
* `ConvexAnalysis.mem_closure_of_isLocalMin_add_mul_infDist`: in a real seminormed space, for
  `K < k`, a local minimizer of the penalized function lies in the closure of `C`.

## Implementation notes

The weight does not depend on multipliers, and there is no constraint qualification. The price is
the function `dist (·, C)`, which is rarely known explicitly; an error bound replaces it by a
residual of the constraints. The results on the `ℓ¹` penalty in `PenaltyMethods.lean`
(`ConvexAnalysis.IsLocalMinOn.isLocalMin_l1Penalty`) go another way: they assume linearly
independent constraint gradients and bound the weight by the multipliers. `MeritFunctions.lean`
defines exact merit functions.

The last statement on local minimizers needs segments. In the metric space `{0, 1} ⊆ ℝ` every point
is a local minimizer of every function, also the points outside `C`.

Mathlib has no such result, and no open pull request proposes one (searched on 2026-12-27 for "exact
penalty" and "infDist penalization").

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Section 2.4.

## Tags

exact penalty, distance function, constrained optimization, error bound
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal

namespace ConvexAnalysis

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] {f r : X → ℝ} {C S U : Set X} {K : ℝ≥0} {k : ℝ}
  {x y : X}

/-- The estimate behind exact penalization: if `m ≤ f c` for the points `c ∈ C` at distance less
than `d` from `y`, where `infDist y C < d`, then `m ≤ f y + k * infDist y C`. -/
private theorem le_add_mul_infDist {m d : ℝ} (hC : C.Nonempty) (hk : K ≤ k) (hy : y ∈ S)
    (hf : LipschitzOnWith K f S) (hd : infDist y C < d)
    (h : ∀ c ∈ C, dist y c < d → c ∈ S ∧ m ≤ f c) : m ≤ f y + k * infDist y C := by
  have h1 : ∀ᶠ e in 𝓝[>] infDist y C, m ≤ f y + k * e := by
    filter_upwards [Ioo_mem_nhdsGT hd] with e he
    obtain ⟨c, hc, hyc⟩ := (infDist_lt_iff hC).1 he.1
    obtain ⟨hcS, hmc⟩ := h c hc (hyc.trans he.2)
    have h2 := (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le (hf.dist_le_mul c hcS y hy))
    have h3 : K * dist c y ≤ k * e := by
      rw [dist_comm]
      exact mul_le_mul hk hyc.le dist_nonneg (K.coe_nonneg.trans hk)
    linarith
  have h2 : Tendsto (fun e ↦ f y + k * e) (𝓝[>] infDist y C) (𝓝 (f y + k * infDist y C)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto h2 h1

/-- **Exact penalization**, the first part of [Clarke, Proposition 2.4.3][Clarke]: if `f` is
Lipschitz with constant `K` on `S`, `x ∈ C ⊆ S` minimizes `f` over `C`, and `K ≤ k`, then `x`
minimizes `f + k dist (·, C)` over `S`. The set `C` need not be closed. -/
theorem IsMinOn.add_mul_infDist (h : IsMinOn f C x) (hf : LipschitzOnWith K f S) (hCS : C ⊆ S)
    (hx : x ∈ C) (hk : K ≤ k) : IsMinOn (fun y ↦ f y + k * infDist y C) S x := by
  refine isMinOn_iff.2 fun y hy ↦ ?_
  rw [infDist_zero_of_mem hx, mul_zero, add_zero]
  exact le_add_mul_infDist ⟨x, hx⟩ hk hy hf (lt_add_one _) fun c hc _ ↦ ⟨hCS hc, h hc⟩

/-- No minimizer is added, up to closure, the second part of [Clarke, Proposition 2.4.3][Clarke]: if
`f` is Lipschitz with constant `K < k` on `S ⊇ C`, then every minimizer of `f + k dist (·, C)` over
`S` lies in the closure of `C`. That `f` has a minimizer over `C` is not assumed. -/
theorem mem_closure_of_isMinOn_add_mul_infDist (hf : LipschitzOnWith K f S) (hCS : C ⊆ S)
    (hC : C.Nonempty) (hk : K < k) (hy : y ∈ S)
    (h : IsMinOn (fun y ↦ f y + k * infDist y C) S y) : y ∈ closure C := by
  rw [mem_closure_iff_infDist_zero hC]
  have h1 := le_add_mul_infDist hC le_rfl hy hf (lt_add_one _) fun c hc _ ↦ ⟨hCS hc, by
    simpa [infDist_zero_of_mem hc] using isMinOn_iff.1 h c (hCS hc)⟩
  nlinarith [infDist_nonneg (x := y) (s := C)]

/-- **Exact penalization**, both parts of [Clarke, Proposition 2.4.3][Clarke]: for a closed nonempty
set `C ⊆ S` and `f` Lipschitz with constant `K < k` on `S`, the minimizers of `f + k dist (·, C)`
over `S` are the minimizers of `f` over `C`. -/
theorem isMinOn_add_mul_infDist_iff (hf : LipschitzOnWith K f S) (hCS : C ⊆ S)
    (hC : C.Nonempty) (hcl : IsClosed C) (hk : K < k) (hy : y ∈ S) :
    IsMinOn (fun y ↦ f y + k * infDist y C) S y ↔ y ∈ C ∧ IsMinOn f C y := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsMinOn.add_mul_infDist h.2 hf hCS h.1 hk.le⟩
  have hyC : y ∈ C := hcl.closure_eq ▸ mem_closure_of_isMinOn_add_mul_infDist hf hCS hC hk hy h
  refine ⟨hyC, isMinOn_iff.2 fun c hc ↦ ?_⟩
  simpa [infDist_zero_of_mem hc, infDist_zero_of_mem hyC] using isMinOn_iff.1 h c (hCS hc)

/-- Error bounds give exact penalties, a variant of [Clarke, Proposition 2.4.3][Clarke]: if
`dist (y, C) ≤ m r y` on `S` and `r x = 0`, then a minimizer `x` of `f` over `C` minimizes
`f + k m r` over `S`, for `f` Lipschitz on `S` with constant `K ≤ k`. Here `r` is a computable
residual of the constraints that describe `C`. -/
theorem IsMinOn.add_mul_of_infDist_le (h : IsMinOn f C x) (hf : LipschitzOnWith K f S)
    (hCS : C ⊆ S) (hx : x ∈ C) {m : ℝ} (hr : ∀ y ∈ S, infDist y C ≤ m * r y) (hrx : r x = 0)
    (hk : K ≤ k) : IsMinOn (fun y ↦ f y + k * m * r y) S x := by
  refine isMinOn_iff.2 fun y hy ↦ ?_
  have h1 := isMinOn_iff.1 (IsMinOn.add_mul_infDist h hf hCS hx hk) y hy
  have h2 := mul_le_mul_of_nonneg_left (hr y hy) (K.coe_nonneg.trans hk)
  simp only [infDist_zero_of_mem hx, hrx, mul_zero, add_zero] at h1 ⊢
  linarith

/-- Exact penalization for local minimizers, a variant of [Clarke, Proposition 2.4.3][Clarke]: if
`f` is Lipschitz with constant `K ≤ k` on a neighborhood of `x` in `S`, then a local minimizer
`x ∈ C ⊆ S` of `f` over `C` is a local minimizer of `f + k dist (·, C)` over `S`. -/
theorem IsLocalMinOn.add_mul_infDist (h : IsLocalMinOn f C x) (hU : U ∈ 𝓝[S] x)
    (hf : LipschitzOnWith K f U) (hCS : C ⊆ S) (hx : x ∈ C) (hk : K ≤ k) :
    IsLocalMinOn (fun y ↦ f y + k * infDist y C) S x := by
  obtain ⟨a, ha, haU⟩ := mem_nhdsWithin_iff.1 hU
  obtain ⟨b, hb, hbC⟩ := mem_nhdsWithin_iff.1 h
  have hd : 0 < min a b / 2 := half_pos (lt_min ha hb)
  have hsub : ∀ c ∈ ball x (min a b), c ∈ ball x a ∧ c ∈ ball x b := fun c hc ↦
    ⟨ball_subset_ball (min_le_left _ _) hc, ball_subset_ball (min_le_right _ _) hc⟩
  filter_upwards [inter_mem_nhdsWithin S (ball_mem_nhds x hd)] with y ⟨hyS, hy⟩
  have hy' : dist y x < min a b / 2 := hy
  have hyU : y ∈ U := haU ⟨(hsub y (ball_subset_ball (by linarith) hy)).1, hyS⟩
  rw [infDist_zero_of_mem hx, mul_zero, add_zero]
  -- the points of `C` at distance `< min a b / 2` from `y` stay in the neighborhood
  refine le_add_mul_infDist ⟨x, hx⟩ hk hyU hf ((infDist_le_dist_of_mem hx).trans_lt hy')
    fun c hc hyc ↦ ?_
  have hcx := hsub c (mem_ball.2 (by linarith [dist_triangle_left c x y]))
  exact ⟨haU ⟨hcx.1, hCS hc⟩, hbC ⟨hcx.2, hc⟩⟩

/-- Exact penalization for local minimizers, without a set `S`: for `x ∈ C` and `f` Lipschitz near
`x` with constant `K ≤ k`, the point `x` is a local minimizer of `f + k dist (·, C)` if and only if
it is one of `f` over `C`. -/
theorem isLocalMin_add_mul_infDist_iff (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (hx : x ∈ C)
    (hk : K ≤ k) : IsLocalMin (fun y ↦ f y + k * infDist y C) x ↔ IsLocalMinOn f C x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h.isLocalMinOn C, self_mem_nhdsWithin] with y hy hyC
    simpa [infDist_zero_of_mem hyC, infDist_zero_of_mem hx] using hy
  · have h1 := IsLocalMinOn.add_mul_infDist h (S := univ) (by rwa [nhdsWithin_univ]) hf
      (subset_univ C) hx hk
    rwa [isLocalMinOn_univ_iff] at h1

end PseudoMetricSpace

/-- In a real seminormed space, a local minimizer of `f + k dist (·, C)` lies in the closure of `C`,
if `f` is Lipschitz near it with a constant `K < k`: otherwise a small step towards an almost
nearest point of `C` decreases the function. This fails in metric spaces with isolated points. -/
theorem mem_closure_of_isLocalMin_add_mul_infDist {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {C U : Set E} {K : ℝ≥0} {k : ℝ} {x : E} (hC : C.Nonempty)
    (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (hk : K < k)
    (h : IsLocalMin (fun y ↦ f y + k * infDist y C) x) : x ∈ closure C := by
  rw [mem_closure_iff_infDist_zero hC]
  by_contra hne
  have hpos : 0 < infDist x C := infDist_nonneg.lt_of_ne' hne
  set d := infDist x C with hd
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h)
  -- a step of relative length `s` towards an almost nearest point of `C`
  obtain ⟨s, hs0, hs⟩ : ∃ s, 0 < s ∧ s < min 1 (δ / (d + 1)) :=
    exists_between (lt_min one_pos (by positivity))
  have hs1 : s < 1 := hs.trans_le (min_le_left _ _)
  have hsδ : s * (d + 1) < δ := (lt_div_iff₀ (by positivity)).1 (hs.trans_le (min_le_right _ _))
  have key : ∀ᶠ e in 𝓝[>] d, k * d ≤ K * (s * e) + k * ((1 - s) * e) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_one d)] with e he
    obtain ⟨c, hc, hxc⟩ := (infDist_lt_iff hC).1 he.1
    have hyx : dist (x + s • (c - x)) x = s * dist x c := by
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs0.le, dist_comm, dist_eq_norm]
    have hyc : dist (x + s • (c - x)) c = (1 - s) * dist x c := by
      have : x + s • (c - x) - c = (1 - s) • (x - c) := by module
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith), dist_eq_norm]
    have hy := hδU (mem_ball.2 (hyx.trans_lt
      ((mul_lt_mul_of_pos_left (hxc.trans he.2) hs0).trans hsδ)))
    have h1 : f x + k * d ≤ f (x + s • (c - x)) + k * infDist (x + s • (c - x)) C := hy.2
    have h2 := (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le
      (hf.dist_le_mul _ hy.1 x (mem_of_mem_nhds hU)))
    have h3 := infDist_le_dist_of_mem (x := x + s • (c - x)) hc
    rw [hyx] at h2
    rw [hyc] at h3
    have hk0 : 0 < k := K.coe_nonneg.trans_lt hk
    have h4 : K * (s * dist x c) ≤ K * (s * e) := by gcongr
    have h5 : k * infDist (x + s • (c - x)) C ≤ k * ((1 - s) * e) :=
      mul_le_mul_of_nonneg_left (h3.trans (by nlinarith)) hk0.le
    linarith
  have hlim : Tendsto (fun e ↦ K * (s * e) + k * ((1 - s) * e)) (𝓝[>] d)
      (𝓝 (K * (s * d) + k * ((1 - s) * d))) :=
    (Continuous.tendsto (by fun_prop) d).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim key
  nlinarith [mul_pos (mul_pos hs0 hpos) (sub_pos.2 hk)]

end ConvexAnalysis
