/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.AbsoluteContinuity
public import ConvexAnalysis.Clarke
public import ConvexAnalysis.FenchelMoreau
public import ConvexAnalysis.MaxRule
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Clarke's generalized gradient as the convex hull of limits of gradients

For `f : H → ℝ` Lipschitz near `x` in a finite-dimensional real inner product space, `f` is
differentiable almost everywhere near `x` (Rademacher's theorem), and Clarke's generalized
gradient is the convex hull of the limits `lim ∇f (x k)` along sequences `x k → x` that avoid a
given null set `S` and the points where `f` is not differentiable [Clarke, Chapter 2][Clarke].

## Main definitions

* `ConvexAnalysis.gradientLimits f x S`: the limits `lim ∇f (x k)` along sequences `x k → x` of
  points outside `S` where `f` is differentiable.

## Main statements

* `ConvexAnalysis.mem_clarkeSubdifferential_of_tendsto_gradient`,
  `ConvexAnalysis.convexHull_gradientLimits_subset`: limits of gradients lie in `∂_C f x`, in every
  complete space and without a Lipschitz hypothesis (closed graph of `∂_C f`);
  `ConvexAnalysis.limsup_inner_gradient_le_clarkeDeriv`: the upper limit of `⟪∇f y, v⟫` as `y → x`
  is at most `f°(x; v)`.
* `ConvexAnalysis.measure_interior_inter_setOf_not_differentiableAt`: Rademacher's theorem near
  `x`, in the form used here (from
  `ConvexAnalysis.LipschitzOnWith.ae_differentiableAt_of_mem_interior`); Fubini along lines is
  `ConvexAnalysis.ae_ae_add_smul_notMem`, both in `AbsoluteContinuity.lean`.
* `ConvexAnalysis.clarkeDeriv_le_of_eventually_inner_gradient_le`: if `⟪v, ∇f y⟫ ≤ c` at the points
  `y` near `x` outside a null set at which `f` is differentiable, then `f°(x; v) ≤ c`.
* `ConvexAnalysis.clarkeDeriv_le_supportFunction_gradientLimits`: `f°(x; v)` is at most the
  largest `⟪w, v⟫` over the limits of gradients `w`.
* `ConvexAnalysis.clarkeSubdifferential_eq_convexHull_gradientLimits`: **Clarke's theorem**
  `∂_C f x = convexHull (gradientLimits f x S)` for every null set `S`;
  `ConvexAnalysis.clarkeDeriv_eq_supportFunction_gradientLimits`: `f°(x; v)` is the support
  function of `gradientLimits f x S` at `v`; `ConvexAnalysis.clarkeDeriv_eq_limsup_inner_gradient`:
  `f°(x; v)` is the upper limit of `⟪∇f y, v⟫` as `y → x` outside `S` through the points where `f`
  is differentiable; `ConvexAnalysis.nonempty_gradientLimits`.
* `ConvexAnalysis.hasStrictFDerivAt_of_clarkeSubdifferential_subset_singleton`: `f` is strictly
  differentiable at `x` if `∂_C f x` has only one element.

## Implementation notes

The proof of `f°(x; v) ≤ c` follows Clarke. For almost every base point `y` the line `s ↦ y + s • v`
meets the null set in a null set of parameters (`ConvexAnalysis.ae_ae_add_smul_notMem`, Tonelli for
`(y, s) ↦ y + s • v` and translation invariance of the Haar measure). Along such a line,
`s ↦ f (y + s • v)` is Lipschitz, hence absolutely continuous, so the fundamental theorem of
calculus for absolutely continuous functions
(`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`) gives
`f (y + t • v) - f y = ∫ s in 0..t, ⟪v, ∇f (y + s • v)⟫ ≤ c t`. Base points with this property are
dense, and `f` is continuous, so the inequality holds for every `y` near `x`.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Chapter 2.
* [R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*][RW], Springer, 1998, Chapter 9 (limits
  of gradients of strictly continuous functions on `ℝⁿ`).

## Tags

Clarke generalized gradient, limits of gradients, Rademacher's theorem, locally Lipschitz function,
nonsmooth analysis
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory Metric
open scoped InnerProductSpace NNReal Gradient

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → ℝ} {x u v : H}
  {K : ℝ≥0} {U S : Set H}

section Complete

variable [CompleteSpace H]

/-- The limits `lim ∇f (x k)` along sequences `x k → x` of points outside `S` at which `f` is
differentiable. -/
def gradientLimits (f : H → ℝ) (x : H) (S : Set H) : Set H :=
  {u | ∃ xs : ℕ → H, Tendsto xs atTop (𝓝 x) ∧ (∀ k, xs k ∉ S ∧ DifferentiableAt ℝ f (xs k)) ∧
    Tendsto (fun k ↦ ∇ f (xs k)) atTop (𝓝 u)}

/-- Membership in `gradientLimits f x S`, unfolded. -/
theorem mem_gradientLimits : u ∈ gradientLimits f x S ↔ ∃ xs : ℕ → H,
    Tendsto xs atTop (𝓝 x) ∧ (∀ k, xs k ∉ S ∧ DifferentiableAt ℝ f (xs k)) ∧
      Tendsto (fun k ↦ ∇ f (xs k)) atTop (𝓝 u) :=
  Iff.rfl

/-- `u` is a limit of gradients iff there are points `y ∉ S`, arbitrarily close to `x`, where `f`
is differentiable with `∇f y` arbitrarily close to `u`. -/
theorem mem_gradientLimits_iff_forall_exists : u ∈ gradientLimits f x S ↔
    ∀ ε > 0, ∃ y, y ∉ S ∧ DifferentiableAt ℝ f y ∧ dist y x < ε ∧ dist (∇ f y) u < ε := by
  constructor
  · rintro ⟨xs, hx, hd, hu⟩ ε hε
    obtain ⟨k, hk1, hk2⟩ :=
      ((hx.eventually (ball_mem_nhds x hε)).and (hu.eventually (ball_mem_nhds u hε))).exists
    exact ⟨xs k, (hd k).1, (hd k).2, hk1, hk2⟩
  · intro h
    choose xs hxs using fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨xs, ?_, fun k ↦ ⟨(hxs k).1, (hxs k).2.1⟩, ?_⟩
    · exact tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hxs n).2.2.1.le) hlim)
    · exact tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hxs n).2.2.2.le) hlim)

/-- The set of limits of gradients is closed. -/
theorem isClosed_gradientLimits (f : H → ℝ) (x : H) (S : Set H) :
    IsClosed (gradientLimits f x S) := by
  refine isClosed_of_closure_subset fun u hu ↦ mem_gradientLimits_iff_forall_exists.2 ?_
  intro ε hε
  obtain ⟨w, hw, hwu⟩ := Metric.mem_closure_iff.1 hu (ε / 2) (half_pos hε)
  obtain ⟨y, hyS, hyd, hyx, hyw⟩ :=
    mem_gradientLimits_iff_forall_exists.1 hw (ε / 2) (half_pos hε)
  refine ⟨y, hyS, hyd, hyx.trans (half_lt_self hε), ?_⟩
  calc dist (∇ f y) u ≤ dist (∇ f y) w + dist w u := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hyw (by rwa [dist_comm])
    _ = ε := add_halves ε

/-- For `f` Lipschitz with constant `K` near `x`, the limits of gradients have norm at most `K`. -/
theorem norm_le_of_mem_gradientLimits (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hu : u ∈ gradientLimits f x S) : ‖u‖ ≤ K := by
  obtain ⟨xs, hx, hd, hlim⟩ := hu
  refine le_of_tendsto (continuous_norm.tendsto u |>.comp hlim) ?_
  filter_upwards [hx.eventually (interior_mem_nhds.2 hU)] with k hk
  exact norm_le_of_mem_clarkeSubdifferential (mem_interior_iff_mem_nhds.1 hk) hf
    (gradient_mem_clarkeSubdifferential (hd k).2)

/-- **Limits of gradients** lie in Clarke's generalized gradient: if `x i → x`, `f` is
differentiable at `x i` and `∇f (x i) → u`, then `u ∈ ∂_C f x` [Clarke, Chapter 2][Clarke]. No
Lipschitz hypothesis is needed; this is the closed graph of `∂_C f`. -/
theorem mem_clarkeSubdifferential_of_tendsto_gradient {ι : Type*} {l : Filter ι} [l.NeBot]
    {xs : ι → H} (hx : Tendsto xs l (𝓝 x)) (hd : ∀ᶠ i in l, DifferentiableAt ℝ f (xs i))
    (hu : Tendsto (fun i ↦ ∇ f (xs i)) l (𝓝 u)) : u ∈ clarkeSubdifferential f x :=
  mem_clarkeSubdifferential_of_tendsto hx
    (fun _ ↦ ((continuous_const.inner continuous_id).tendsto u).comp hu)
    (hd.mono fun _ h ↦ gradient_mem_clarkeSubdifferential h)

/-- The convex hull of the limits of gradients lies in Clarke's generalized gradient, for every
`f` and `S`. -/
theorem convexHull_gradientLimits_subset (f : H → ℝ) (x : H) (S : Set H) :
    convexHull ℝ (gradientLimits f x S) ⊆ clarkeSubdifferential f x :=
  convexHull_min (fun _ ⟨_, hx, hd, hu⟩ ↦ mem_clarkeSubdifferential_of_tendsto_gradient hx
    (Eventually.of_forall fun k ↦ (hd k).2) hu) (convex_clarkeSubdifferential f x)

/-- The upper limit of `⟪∇f y, v⟫` as `y → x` through the points outside `S` at which `f` is
differentiable is at most `f°(x; v)`, for every `f` and `S`: `∇f y ∈ ∂_C f y`, and `y ↦ f°(y; v)`
is upper semicontinuous. -/
theorem limsup_inner_gradient_le_clarkeDeriv (f : H → ℝ) (x : H) (S : Set H) (v : H) :
    limsup (fun y ↦ ((⟪∇ f y, v⟫_ℝ : ℝ) : EReal))
        (𝓝[{y | y ∉ S ∧ DifferentiableAt ℝ f y}] x) ≤ clarkeDeriv f x v := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ limsup_le_of_le (h := ?_)
  filter_upwards [nhdsWithin_le_nhds (upperSemicontinuous_clarkeDeriv f v x c hc),
    self_mem_nhdsWithin] with y hy hyD
  rw [real_inner_comm]
  exact (gradient_mem_clarkeSubdifferential hyD.2 v).trans hy.le

/-- Along a segment on which `f` is Lipschitz and `⟪v, ∇f⟫ ≤ c` almost everywhere,
`f (y + t • v) - f y ≤ c t`: the fundamental theorem of calculus for the absolutely continuous
function `s ↦ f (y + s • v)`. -/
theorem sub_le_of_ae_inner_gradient_le {y : H} {t c : ℝ} (ht : 0 ≤ t) {B : Set H}
    (hfB : LipschitzOnWith K f B) (hseg : ∀ s ∈ Icc 0 t, y + s • v ∈ B)
    (hae : ∀ᵐ s : ℝ, s ∈ Icc 0 t →
      DifferentiableAt ℝ f (y + s • v) ∧ ⟪v, ∇ f (y + s • v)⟫_ℝ ≤ c) :
    f (y + t • v) - f y ≤ c * t := by
  set g : ℝ → ℝ := fun s ↦ f (y + s • v) with hg_def
  have hline : LipschitzWith ‖v‖₊ fun s : ℝ ↦ y + s • v :=
    LipschitzWith.of_dist_le_mul fun s s' ↦ by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, mul_comm]
      rfl
  have hg : LipschitzOnWith (K * ‖v‖₊) g (uIcc 0 t) :=
    hfB.comp hline.lipschitzOnWith fun s hs ↦ hseg s (by rwa [uIcc_of_le ht] at hs)
  have hac := hg.absolutelyContinuousOnInterval
  have hle : ∫ s in (0 : ℝ)..t, deriv g s ≤ ∫ _ in (0 : ℝ)..t, c := by
    refine intervalIntegral.integral_mono_ae_restrict ht hac.intervalIntegrable_deriv
      intervalIntegrable_const ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
    obtain ⟨hd, hc⟩ := hs hsI
    have hgd : HasDerivAt g (fderiv ℝ f (y + s • v) v) s := by
      have := hd.hasFDerivAt.comp_hasDerivAt s (((hasDerivAt_id s).smul_const v).const_add y)
      simpa [hg_def, Function.comp_def] using this
    rw [hgd.deriv, ← inner_gradient_left, real_inner_comm]
    exact hc
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  simpa [hg_def, mul_comm] using hle

end Complete

/-- In finite dimension, the limits of gradients of a function Lipschitz near `x` form a compact
set. -/
theorem isCompact_gradientLimits [FiniteDimensional ℝ H] (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (S : Set H) : IsCompact (gradientLimits f x S) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_gradientLimits f x S)
    (isBounded_iff_forall_norm_le.2 ⟨K, fun _ hu ↦ norm_le_of_mem_gradientLimits hU hf hu⟩)

/-- **A single generalized gradient is a strict derivative**, the converse of the statement that
`∂_C f x` is a singleton for strictly differentiable `f`, part of [Clarke, Proposition
2.2.4][Clarke]: in finite dimension, if `f` is Lipschitz near `x` and `∂_C f x` contains at most
`u`, then `f` is strictly differentiable at `x` with gradient `u`. -/
theorem hasStrictFDerivAt_of_clarkeSubdifferential_subset_singleton [ProperSpace H] (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (h : clarkeSubdifferential f x ⊆ {u}) :
    HasStrictFDerivAt f (innerSL ℝ u) x := by
  -- near `x` all generalized gradients are close to `u`
  have key : ∀ ε > 0, ∀ᶠ z in 𝓝 x, ∀ w ∈ clarkeSubdifferential f z, ‖w - u‖ ≤ ε := by
    intro ε hε
    by_contra hne
    simp only [not_eventually, not_forall, not_le] at hne
    obtain ⟨xs, hxs, hw⟩ := frequently_iff_seq_forall.1 hne
    choose w hw hwε using hw
    have hb : ∀ᶠ n in atTop, w n ∈ closedBall (0 : H) K := by
      filter_upwards [hxs.eventually (eventually_mem_nhds_iff.2 hU)] with n hn
      exact mem_closedBall_zero_iff.2 (norm_le_of_mem_clarkeSubdifferential hn hf (hw n))
    obtain ⟨b, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : H) K).tendsto_subseq' hb.frequently
    have hbu : b = u := h (mem_clarkeSubdifferential_of_tendsto (hxs.comp hφ.tendsto_atTop)
      (fun v ↦ ((continuous_const.inner continuous_id).tendsto b).comp hlim)
      (Eventually.of_forall fun n ↦ hw (φ n)))
    have h1 : Tendsto (fun n ↦ ‖w (φ n) - u‖) atTop (𝓝 ‖b - u‖) := (hlim.sub_const u).norm
    have h2 := ge_of_tendsto' h1 fun n ↦ (hwε (φ n)).le
    rw [hbu, sub_self, norm_zero] at h2
    exact hε.not_ge h2
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (key ε hε))
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hδ) (ball_mem_nhds x hδ)] with p hp
  have hseg := (convex_ball x δ).segment_subset hp.2 hp.1
  obtain ⟨z, hz, w, hw, he⟩ := exists_mem_clarkeSubdifferential_sub_eq_inner (f := f)
    fun z hz ↦ ⟨K, ball x δ, isOpen_ball.mem_nhds (hseg hz), hf.mono fun y hy ↦ (hb hy).1⟩
  have h1 := (hb (hseg (openSegment_subset_segment ℝ _ _ hz))).2 w hw
  rw [he, innerSL_apply_apply, real_inner_comm, ← inner_sub_left, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by gcongr)

section FiniteDimensional

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {μ : Measure H}
  [μ.IsAddHaarMeasure]

/-- **Rademacher's theorem** near `x`: the points of the interior of `U` at which a function
Lipschitz on `U` is not differentiable form a null set. -/
theorem measure_interior_inter_setOf_not_differentiableAt (hf : LipschitzOnWith K f U) :
    μ (interior U ∩ {y | ¬DifferentiableAt ℝ f y}) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [LipschitzOnWith.ae_differentiableAt_of_mem_interior μ hf] with y hy ⟨hyU, hnd⟩
  exact hnd (hy hyU)

/-- The case of `clarkeDeriv_le_of_eventually_inner_gradient_le` in which `f` is assumed to be
differentiable outside `N`. -/
private theorem clarkeDeriv_le_of_eventually_inner_gradient_le_aux (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) {N : Set H} (hN : μ N = 0) {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, y ∉ N → DifferentiableAt ℝ f y ∧ ⟪v, ∇ f y⟫_ℝ ≤ c) :
    clarkeDeriv f x v ≤ c := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hc)
  have hfB : LipschitzOnWith K f (ball x δ) := hf.mono fun y hy ↦ (hδU hy).1
  have hseg : ∀ y, dist y x < δ / 2 → ∀ t, t * ‖v‖ < δ / 2 → ∀ s ∈ Icc 0 t,
      y + s • v ∈ ball x δ := fun y hyx t htv s hs ↦ by
    rw [mem_ball]
    calc dist (y + s • v) x ≤ dist y x + ‖s • v‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
          exact norm_add_le _ _
      _ < δ / 2 + δ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          exact add_lt_add_of_lt_of_le hyx
            ((mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)).trans htv.le)
      _ = δ := add_halves δ
  -- the inequality for almost every base point
  have hgood : ∀ᵐ y ∂μ, ∀ t, 0 ≤ t → dist y x < δ / 2 → t * ‖v‖ < δ / 2 →
      f (y + t • v) - f y ≤ c * t := by
    filter_upwards [ae_ae_add_smul_notMem hN v] with y hy t ht hyx htv
    refine sub_le_of_ae_inner_gradient_le ht hfB (hseg y hyx t htv) ?_
    filter_upwards [hy] with s hs hsI
    exact (hδU (hseg y hyx t htv s hsI)).2 hs
  -- for every base point, by density and continuity
  have hall : ∀ y, dist y x < δ / 2 → ∀ t, 0 ≤ t → t * ‖v‖ < δ / 2 →
      f (y + t • v) - f y ≤ c * t := by
    intro y hyx t ht htv
    by_contra hlt
    push Not at hlt
    have hc1 : ContinuousAt f (y + t • v) :=
      hfB.continuousOn.continuousAt (isOpen_ball.mem_nhds (hseg y hyx t htv t ⟨ht, le_rfl⟩))
    have hc2 : ContinuousAt f y := hfB.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (by simpa using hseg y hyx t htv 0 ⟨le_rfl, ht⟩))
    have hcont : ContinuousAt (fun z ↦ f (z + t • v) - f z) y :=
      (hc1.comp (f := fun z ↦ z + t • v) (by fun_prop)).sub hc2
    have hW : {z | c * t < f (z + t • v) - f z} ∩ ball x (δ / 2) ∈ 𝓝 y :=
      inter_mem (hcont.eventually (lt_mem_nhds hlt)) (isOpen_ball.mem_nhds hyx)
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := mem_closure_iff_nhds.1 ((Measure.dense_of_ae hgood) y) _ hW
    exact (not_le.2 hz1) (hz3 t ht hz2 htv)
  -- the difference quotients
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ < δ / 2 := by
    have h : Tendsto (fun t : ℝ ↦ t * ‖v‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const ‖v‖
    exact (h.eventually (gt_mem_nhds (half_pos hδ))).filter_mono nhdsWithin_le_nhds
  refine limsup_le_of_le (h := ?_)
  filter_upwards [tendsto_fst.eventually (ball_mem_nhds x (half_pos hδ)),
    tendsto_snd.eventually (h2.and self_mem_nhdsWithin)] with p hp ⟨htv, htpos⟩
  have htpos' : 0 < p.2 := htpos
  rw [EReal.coe_le_coe_iff, div_le_iff₀ htpos']
  exact hall p.1 hp p.2 htpos'.le htv

/-- **Clarke's directional derivative is controlled by gradients** [Clarke, Chapter 2][Clarke]: let
`f` be Lipschitz near `x` in finite dimension and `N` a null set. If `⟪v, ∇f y⟫ ≤ c` at every
point `y ∉ N` near `x` at which `f` is differentiable, then `f°(x; v) ≤ c`. By Rademacher's
theorem the points near `x` at which `f` is not differentiable form a null set
(`measure_interior_inter_setOf_not_differentiableAt`), which is added to `N`. -/
theorem clarkeDeriv_le_of_eventually_inner_gradient_le (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) {N : Set H} (hN : μ N = 0) {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, y ∉ N → DifferentiableAt ℝ f y → ⟪v, ∇ f y⟫_ℝ ≤ c) :
    clarkeDeriv f x v ≤ c := by
  refine clarkeDeriv_le_of_eventually_inner_gradient_le_aux (μ := μ)
    (N := N ∪ (interior U ∩ {y | ¬DifferentiableAt ℝ f y})) hU hf
    (measure_union_null hN (measure_interior_inter_setOf_not_differentiableAt hf)) ?_
  filter_upwards [hc, interior_mem_nhds.2 hU] with y hy hyU hyN
  have hd : DifferentiableAt ℝ f y := by
    by_contra h
    exact hyN (Or.inr ⟨hyU, h⟩)
  exact ⟨hd, hy (fun h ↦ hyN (Or.inl h)) hd⟩

/-- `f°(x; v)` is at most the support function of the limits of gradients at `v`: the largest
`⟪w, v⟫` over the limits `w` of `∇f (x k)` with `x k → x` outside a null set `S`
[Clarke, Chapter 2][Clarke]. -/
theorem clarkeDeriv_le_supportFunction_gradientLimits (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hS : μ S = 0) (v : H) :
    clarkeDeriv f x v ≤ supportFunction (gradientLimits f x S) v := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  induction c with
  | bot => exact absurd hc not_lt_bot
  | top => exact le_top
  | coe c =>
    refine clarkeDeriv_le_of_eventually_inner_gradient_le (μ := μ) hU hf hS ?_
    by_contra hne
    rw [not_eventually] at hne
    have hfr : ∃ᶠ y in 𝓝 x, y ∈ interior U ∧ y ∉ S ∧ DifferentiableAt ℝ f y ∧
        c < ⟪v, ∇ f y⟫_ℝ := by
      refine (hne.and_eventually (interior_mem_nhds.2 hU)).mono fun y ⟨h1, h2⟩ ↦ ?_
      push Not at h1
      exact ⟨h2, h1.1, h1.2.1, h1.2.2⟩
    obtain ⟨ys, hys, hP⟩ := exists_seq_forall_of_frequently hfr
    have hbd : ∀ k, ∇ f (ys k) ∈ closedBall (0 : H) K := fun k ↦ by
      rw [mem_closedBall_zero_iff]
      exact norm_le_of_mem_clarkeSubdifferential (mem_interior_iff_mem_nhds.1 (hP k).1) hf
        (gradient_mem_clarkeSubdifferential (hP k).2.2.1)
    obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_closedBall (0 : H) K).tendsto_subseq hbd
    have hwG : w ∈ gradientLimits f x S :=
      ⟨ys ∘ φ, hys.comp hφ.tendsto_atTop, fun k ↦ ⟨(hP (φ k)).2.1, (hP (φ k)).2.2.1⟩, hw⟩
    have hcw : c ≤ ⟪w, v⟫_ℝ := by
      rw [real_inner_comm]
      exact ge_of_tendsto' (((continuous_const.inner continuous_id).tendsto w).comp hw)
        fun k ↦ (hP (φ k)).2.2.2.le
    exact absurd ((inner_le_supportFunction hwG v).trans_lt hc)
      (not_lt.2 (EReal.coe_le_coe_iff.2 hcw))

/-- **Clarke's theorem on limits of gradients** [Clarke, Chapter 2][Clarke]: for `f` Lipschitz near
`x` in a finite-dimensional real inner product space and any null set `S`, Clarke's generalized
gradient is the convex hull of the limits `lim ∇f (x k)` along sequences `x k → x` of points outside
`S` at which `f` is differentiable. By Rademacher's theorem
(`LipschitzOnWith.ae_differentiableWithinAt_of_mem`) the points where `f` is not differentiable form
a null set near `x`. -/
theorem clarkeSubdifferential_eq_convexHull_gradientLimits (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hS : μ S = 0) :
    clarkeSubdifferential f x = convexHull ℝ (gradientLimits f x S) := by
  refine Subset.antisymm (fun u hu ↦ ?_) (convexHull_gradientLimits_subset f x S)
  have hcl : u ∈ closedConvexHull ℝ (gradientLimits f x S) :=
    mem_closedConvexHull_iff_forall_inner_le_supportFunction.2 fun v ↦ by
      rw [real_inner_comm]
      exact (hu v).trans (clarkeDeriv_le_supportFunction_gradientLimits hU hf hS v)
  rw [closedConvexHull_eq_closure_convexHull] at hcl
  exact (isCompact_convexHull (isCompact_gradientLimits hU hf S)).isClosed.closure_subset hcl

/-- **Clarke's formula for `f°` through gradients** [Clarke, Chapter 2][Clarke]: for `f` Lipschitz
near `x` in finite dimension and any null set `S`, `f°(x; v)` is the largest `⟪w, v⟫` over the
limits `w` of `∇f (x k)` with `x k → x` outside `S`. The form as an upper limit of `⟪∇f y, v⟫` is
`clarkeDeriv_eq_limsup_inner_gradient`. -/
theorem clarkeDeriv_eq_supportFunction_gradientLimits (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hS : μ S = 0) (v : H) :
    clarkeDeriv f x v = supportFunction (gradientLimits f x S) v := by
  refine le_antisymm (clarkeDeriv_le_supportFunction_gradientLimits hU hf hS v)
    (iSup₂_le fun w hw ↦ ?_)
  rw [real_inner_comm]
  exact convexHull_gradientLimits_subset f x S (subset_convexHull ℝ _ hw) v

/-- **Clarke's formula for `f°` as an upper limit of gradients** [Clarke, Chapter 2][Clarke]: for
`f` Lipschitz near `x` in finite dimension and any null set `S`, `f°(x; v)` is the upper limit of
`⟪∇f y, v⟫` as `y → x` through the points outside `S` at which `f` is differentiable. -/
theorem clarkeDeriv_eq_limsup_inner_gradient (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hS : μ S = 0) (v : H) :
    clarkeDeriv f x v = limsup (fun y ↦ ((⟪∇ f y, v⟫_ℝ : ℝ) : EReal))
      (𝓝[{y | y ∉ S ∧ DifferentiableAt ℝ f y}] x) := by
  refine le_antisymm ?_ (limsup_inner_gradient_le_clarkeDeriv f x S v)
  rw [clarkeDeriv_eq_supportFunction_gradientLimits hU hf hS v]
  refine iSup₂_le fun w ⟨xs, hx, hd, hw⟩ ↦ ?_
  have hxs : Tendsto xs atTop (𝓝[{y | y ∉ S ∧ DifferentiableAt ℝ f y}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall hd⟩
  have hlim : Tendsto (fun k ↦ ((⟪∇ f (xs k), v⟫_ℝ : ℝ) : EReal)) atTop
      (𝓝 ((⟪w, v⟫_ℝ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      (((continuous_id.inner continuous_const).tendsto w).comp hw)
  calc ((⟪w, v⟫_ℝ : ℝ) : EReal)
      = limsup ((fun y ↦ ((⟪∇ f y, v⟫_ℝ : ℝ) : EReal)) ∘ xs) atTop := hlim.limsup_eq.symm
    _ = limsup (fun y ↦ ((⟪∇ f y, v⟫_ℝ : ℝ) : EReal)) (map xs atTop) := limsup_comp _ _ _
    _ ≤ _ := limsup_le_limsup_of_le hxs

/-- For `f` Lipschitz near `x` in finite dimension, there are limits of gradients at `x` outside
every null set. -/
theorem nonempty_gradientLimits (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (hS : μ S = 0) :
    (gradientLimits f x S).Nonempty := by
  have h := nonempty_clarkeSubdifferential hU hf
  rw [clarkeSubdifferential_eq_convexHull_gradientLimits hU hf hS] at h
  exact convexHull_nonempty_iff.1 h

end FiniteDimensional

end ConvexAnalysis
