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
a penalty with a finite weight [Clarke, Proposition 2.4.3][Clarke]. For `k > K` and nonempty `C` no
minimizer is added, up to closure. The global statements and exact penalization of local minimizers
hold in pseudometric spaces; that no local minimizer is added outside the closure of `C` needs a
real seminormed space.

## Main statements

* `ConvexAnalysis.IsMinOn.add_mul_infDist`: **exact penalization**; a minimizer of `f` over `C`
  minimizes `f + k dist (·, C)` over `S`, if `K ≤ k`.
* `ConvexAnalysis.isMinOn_add_mul_infDist_iff`: for nonempty `C`, closed relative to `S`, and
  `K < k` the two problems have the same minimizers;
  `ConvexAnalysis.mem_closure_of_isMinOn_add_mul_infDist` is the part that does not need a closed
  set.
* `ConvexAnalysis.IsMinOn.add_mul_of_infDist_le`,
  `ConvexAnalysis.isMinOn_add_mul_iff_of_infDist_le`: a residual `r` with `dist (·, C) ≤ m r` on `S`
  (an error bound) gives the exact penalty `k m r`, for `K ≤ k`, and for `K < k` with the same
  minimizers; `ConvexAnalysis.IsLocalMinOn.add_mul_of_infDist_le` is the local form.
  `ConvexAnalysis.exists_isMinOn_add_mul_sum_of_linear` and
  `ConvexAnalysis.exists_isMinOn_add_mul_sum_iff_of_linear` in `HoffmanBound.lean` apply them to
  linear constraints.
* `ConvexAnalysis.IsLocalMinOn.add_mul_infDist`, `ConvexAnalysis.isLocalMin_add_mul_infDist_iff`:
  local minimizers, for `f` Lipschitz near `x`.
* `ConvexAnalysis.mem_closure_of_isLocalMin_add_mul_infDist`,
  `ConvexAnalysis.isLocalMin_add_mul_infDist_iff_of_lt`: in a real seminormed space, for nonempty
  `C` and `K < k`, a local minimizer of the penalized function lies in the closure of `C`; for
  closed `C` the local minimizers are those of `f` over `C`.
* `ConvexAnalysis.infDist_inter_eventuallyEq`: near a point of `closure C`, the distance to `C` is
  the distance to `C ∩ U`, for a neighborhood `U` of the point.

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
penalty" and "infDist penalization"). PaperLib (`google-deepmind/formal-papers`, commit a83cc06) has
the first part for local minimizers: `IsLocallyLipschitzWithAt.isLocalMin_add_mul_infDist`
(`VariationalAnalysis/DirectionalLipschitz.lean`), in seminormed groups, for any `C` and every
`k ≥ K`; the same argument is a part of its proofs of stationarity in `BanachClarke.lean` and
`HilbertClarke.lean`, and of the one in `ClarkeGeometry.lean` of OptimizationDynamics
(`phierhager/OptimizationDynamics`, commit 2cfec3a), which is adapted from PaperLib. Its file
`VariationalStability/ExactPenalization.lean` treats optimal values: for problems `H (x, y) ∈ D`, a
Lipschitz objective and an error bound make the value of the penalized problem equal to the
constrained one; minimizers do not occur in its statements. `NonlinearProgramming/ExactPenalty.lean`
there, and Chapter 10 of the formalization of Sun and Yuan's book in ReasBook (`optpku/ReasBook`,
branch `book/sun-yuan-optimization-theory-methods-v4.30.0`), have penalties under linearly
independent constraint gradients. In optlib (commit af1328b) nothing on penalties was found. In the
files named here we did not find the global form for minimizers on a set `S`, the second part of the
proposition (`K < k`), or local minimizers with a residual. We read statements and one proof for the
comparison; nothing is taken from these projects.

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

/-- **Exact penalization**, both parts of [Clarke, Proposition 2.4.3][Clarke]: for a nonempty set
`C ⊆ S`, closed relative to `S`, and `f` Lipschitz with constant `K < k` on `S`, the minimizers of
`f + k dist (·, C)` over `S` are the minimizers of `f` over `C`. For a closed set `C` the hypothesis
`hcl` is `inter_subset_right.trans hC.closure_eq.subset`. -/
theorem isMinOn_add_mul_infDist_iff (hf : LipschitzOnWith K f S) (hCS : C ⊆ S)
    (hC : C.Nonempty) (hcl : S ∩ closure C ⊆ C) (hk : K < k) (hy : y ∈ S) :
    IsMinOn (fun y ↦ f y + k * infDist y C) S y ↔ y ∈ C ∧ IsMinOn f C y := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsMinOn.add_mul_infDist h.2 hf hCS h.1 hk.le⟩
  have hyC : y ∈ C := hcl ⟨hy, mem_closure_of_isMinOn_add_mul_infDist hf hCS hC hk hy h⟩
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

/-- A minimizer of an exact penalty satisfies the constraints, a variant of
[Clarke, Proposition 2.4.3][Clarke] with a residual: let `dist (y, C) ≤ m r y` on `S`, with `m > 0`
and `r = 0` on the nonempty set `C ⊆ S`, and let `f` be Lipschitz on `S` with constant `K < k`. Then
`r y = 0` at every minimizer `y` of `f + k m r` over `S`. The set `C` need not be closed. -/
theorem eq_zero_of_isMinOn_add_mul_of_infDist_le (hf : LipschitzOnWith K f S) (hCS : C ⊆ S)
    (hC : C.Nonempty) {m : ℝ} (hm : 0 < m) (hr : ∀ y ∈ S, infDist y C ≤ m * r y)
    (hrC : ∀ y ∈ C, r y = 0) (hk : K < k) (hy : y ∈ S)
    (h : IsMinOn (fun y ↦ f y + k * m * r y) S y) : r y = 0 := by
  have h1 := le_add_mul_infDist hC le_rfl hy hf (lt_add_one _) fun c hc _ ↦ ⟨hCS hc, by
    simpa [hrC c hc] using isMinOn_iff.1 h c (hCS hc)⟩
  have h2 := hr y hy
  have h3 := infDist_nonneg (x := y) (s := C)
  have h4 : m * r y ≤ 0 := by
    by_contra! hpos
    nlinarith [mul_le_mul_of_nonneg_left h2 K.coe_nonneg, mul_pos (sub_pos.2 hk) hpos]
  exact (mul_eq_zero.1 (h4.antisymm (h3.trans h2))).resolve_left hm.ne'

/-- Exact penalization with a residual, a variant of [Clarke, Proposition 2.4.3][Clarke]: if
`dist (y, C) ≤ m r y` on `S` with `m > 0`, the nonempty set `C` consists of the points of `S` with
`r y = 0`, and `f` is Lipschitz on `S` with constant `K < k`, then the minimizers of `f + k m r`
over `S` are the minimizers of `f` over `C`. -/
theorem isMinOn_add_mul_iff_of_infDist_le (hf : LipschitzOnWith K f S) (hCS : C ⊆ S)
    (hC : C.Nonempty) {m : ℝ} (hm : 0 < m) (hr : ∀ y ∈ S, infDist y C ≤ m * r y)
    (hrC : ∀ y ∈ S, r y = 0 ↔ y ∈ C) (hk : K < k) (hy : y ∈ S) :
    IsMinOn (fun y ↦ f y + k * m * r y) S y ↔ y ∈ C ∧ IsMinOn f C y := by
  have hr0 : ∀ c ∈ C, r c = 0 := fun c hc ↦ (hrC c (hCS hc)).2 hc
  refine ⟨fun h ↦ ?_, fun h ↦ IsMinOn.add_mul_of_infDist_le h.2 hf hCS h.1 hr (hr0 y h.1) hk.le⟩
  have hy0 := eq_zero_of_isMinOn_add_mul_of_infDist_le hf hCS hC hm hr hr0 hk hy h
  refine ⟨(hrC y hy).1 hy0, isMinOn_iff.2 fun c hc ↦ ?_⟩
  simpa [hr0 c hc, hy0] using isMinOn_iff.1 h c (hCS hc)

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

/-- Local error bounds give exact penalties for local minimizers, a variant of
[Clarke, Proposition 2.4.3][Clarke]: if `dist (y, C) ≤ m r y` for the `y ∈ S` near `x`, `r x = 0`,
and `f` is Lipschitz with constant `K ≤ k` on a neighborhood of `x` in `S`, then a local minimizer
`x ∈ C ⊆ S` of `f` over `C` is a local minimizer of `f + k m r` over `S`. -/
theorem IsLocalMinOn.add_mul_of_infDist_le (h : IsLocalMinOn f C x) (hU : U ∈ 𝓝[S] x)
    (hf : LipschitzOnWith K f U) (hCS : C ⊆ S) (hx : x ∈ C) {m : ℝ}
    (hr : ∀ᶠ y in 𝓝[S] x, infDist y C ≤ m * r y) (hrx : r x = 0) (hk : K ≤ k) :
    IsLocalMinOn (fun y ↦ f y + k * m * r y) S x := by
  filter_upwards [IsLocalMinOn.add_mul_infDist h hU hf hCS hx hk, hr] with y h1 h2
  have h3 := mul_le_mul_of_nonneg_left h2 (K.coe_nonneg.trans hk)
  simp only [infDist_zero_of_mem hx, hrx, mul_zero, add_zero] at h1 ⊢
  linarith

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

/-- Near a point of the closure of `C`, the distance to `C` is the distance to the part of `C` in a
neighborhood of this point. -/
theorem infDist_inter_eventuallyEq (hx : x ∈ closure C) (hU : U ∈ 𝓝 x) :
    (infDist · (C ∩ U)) =ᶠ[𝓝 x] (infDist · C) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  have hx' : x ∈ closure (C ∩ U) := by
    rw [mem_closure_iff_nhdsWithin_neBot] at hx ⊢
    rwa [← nhdsWithin_restrict' C hU]
  have hne : (C ∩ U).Nonempty := closure_nonempty_iff.1 ⟨x, hx'⟩
  filter_upwards [ball_mem_nhds x (half_pos hε)] with y hy
  have hyx : dist y x < ε / 2 := hy
  have hd : infDist y C < ε / 2 := by
    have := infDist_le_infDist_add_dist (s := C) (x := y) (y := x)
    rw [infDist_zero_of_mem_closure hx] at this
    linarith
  refine le_antisymm (le_of_forall_gt fun e he ↦ ?_) (infDist_le_infDist_of_subset
    inter_subset_left hne)
  -- the points of `C` that nearly attain the distance lie in the neighborhood
  obtain ⟨c, hc, hyc⟩ := (infDist_lt_iff hne.left).1 (lt_min he hd)
  have hcU : c ∈ U := hεU (mem_ball.2 (by
    linarith [dist_triangle_left c x y, hyc.trans_le (min_le_right _ _)]))
  exact (infDist_le_dist_of_mem (mem_inter hc hcU)).trans_lt (hyc.trans_le (min_le_left _ _))

/-- The distance to the cylinder `C ×ˢ univ`, in the maximum metric of the product, is the distance
of the first component to `C`. -/
theorem infDist_prod_univ {Y : Type*} [PseudoMetricSpace Y] (p : X × Y) (C : Set X) :
    infDist p (C ×ˢ (univ : Set Y)) = infDist p.1 C := by
  simp [infDist, infEDist_prod, infEDist_zero_of_mem (mem_univ p.2)]

/-- For `k ≥ 0` the penalty `k dist (·, C)` is Lipschitz with constant `k`. -/
theorem lipschitzWith_const_smul_infDist (C : Set X) (hk : 0 ≤ k) :
    LipschitzWith k.toNNReal (k • (infDist · C)) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  have := (lipschitz_infDist_pt C).dist_le_mul y z
  rw [NNReal.coe_one, one_mul] at this
  rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg hk, Real.coe_toNNReal k hk]
  gcongr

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

/-- Exact penalization for local minimizers in a real seminormed space, a variant of
[Clarke, Proposition 2.4.3][Clarke]: for a closed nonempty set `C` and `f` Lipschitz near `x` with
constant `K < k`, the point `x` is a local minimizer of `f + k dist (·, C)` if and only if it lies
in `C` and is a local minimizer of `f` over `C`. That `x ∈ C` is not assumed. -/
theorem isLocalMin_add_mul_infDist_iff_of_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {C U : Set E} {K : ℝ≥0} {k : ℝ} {x : E} (hC : C.Nonempty)
    (hcl : IsClosed C) (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (hk : K < k) :
    IsLocalMin (fun y ↦ f y + k * infDist y C) x ↔ x ∈ C ∧ IsLocalMinOn f C x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isLocalMin_add_mul_infDist_iff hU hf h.1 hk.le).2 h.2⟩
  have hx : x ∈ C := hcl.closure_eq ▸ mem_closure_of_isLocalMin_add_mul_infDist hC hU hf hk h
  exact ⟨hx, (isLocalMin_add_mul_infDist_iff hU hf hx hk.le).1 h⟩

end ConvexAnalysis
