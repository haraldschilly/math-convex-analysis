/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Prox
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Brouwer's fixed point theorem

## Main results

* `ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex`: **Brouwer's fixed point theorem**. A
  continuous self-map of a nonempty compact convex set in a finite-dimensional real normed space
  has a fixed point.
* `ConvexAnalysis.exists_isFixedPt_closedBall`, `ConvexAnalysis.exists_isFixedPt_Icc`,
  `ConvexAnalysis.exists_isFixedPt_of_retract`, `ConvexAnalysis.exists_isFixedPt_of_homeomorph`:
  closed balls, boxes, retracts of compact convex sets, and spaces homeomorphic to compact convex
  sets.
* `ConvexAnalysis.not_exists_continuousOn_retraction`: there is no continuous retraction of the
  closed unit ball onto the unit sphere, and `ConvexAnalysis.not_exists_contDiffAt_retraction`,
  its smooth form, from which Brouwer's theorem is derived.

## Implementation notes

The proof is analytic and uses Mathlib's change of variables formula instead of homology or
Sperner's lemma: Milnor's observation that the volume of the image of `x + t v x` is a polynomial
in `t`, applied to the homotopy `f_t x = (1 - t) x + t r x = x + t (r x - x)` between the identity
and a `C¹` retraction `r` of the closed unit ball `B` of a finite-dimensional inner product space
onto the sphere. Let `U` be the open unit ball.

1. For small `t ≥ 0`, `f_t` is injective on `B` (`r - id` is Lipschitz), a local diffeomorphism,
   and maps `U` onto itself (its image is open and closed in `U`, and `U` is connected). By the
   change of variables formula `∫_U det (D f_t) = vol U`.
2. `t ↦ det (D f_t x) = det (1 + t (D r x - 1))` is a polynomial of degree at most `dim E`, so the
   integral is one too (`n + 1` values determine it, by Lagrange interpolation), hence
   `∫_U det (D r) = vol U > 0`.
3. But `‖r‖ = 1` on `B`, so `D r x` maps into `(r x)ᗮ` and `det (D r x) = 0`.

A fixed-point-free `C¹` self-map `g` of `B` gives such a retraction, `r x` on the ray from `g x`
through `x` (with an explicit square root). A fixed-point-free continuous map is approximated by
a `C¹` one with a smooth partition of unity. Compact convex sets are reduced to balls with the
metric projection `prox (convexIndicator K)`, and normed spaces to Euclidean spaces with
`toEuclidean`.

Mathlib has Brouwer's theorem in dimension one only (`exists_mem_Icc_isFixedPt_of_mapsTo`, by the
intermediate value theorem) and no Sperner lemma (PRs #34310 and #31755 were closed unmerged;
#42788 and the one-dimensional parity lemma #38897 are open). The open PR #36770 (invariance of
domain) takes Brouwer's theorem for the ball as a hypothesis, and #45968 (convex bodies are
homeomorphic to balls) is a step towards it. The Lean 3 proof of Brendan Seamas Murphy listed in
Mathlib's `docs/100.yaml` uses singular homology.

## References

* J. Milnor, *Analytic proofs of the "hairy ball theorem" and the Brouwer fixed point theorem*,
  Amer. Math. Monthly 85 (1978), no. 7, 521–524.
* C. A. Rogers, *A less strange version of Milnor's proof of Brouwer's fixed-point theorem*,
  Amer. Math. Monthly 87 (1980), 525–527.
-/

public section

open Set Polynomial Finset Metric

namespace ConvexAnalysis

section Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem eval_det_X_smul_add_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (t : ℝ) :
    eval t (Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix n n ℝ).map C)) = (1 + t • M).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, coe_evalRingHom, eval_X, eval_C, eval_C, add_comm, mul_comm]

/-- `t ↦ det (1 + t • L)` is a polynomial of degree at most `finrank ℝ E`. -/
theorem exists_eval_eq_det_one_add_smul (L : E →L[ℝ] E) :
    ∃ p : ℝ[X], p.natDegree ≤ Module.finrank ℝ E ∧
      ∀ t : ℝ, p.eval t = (1 + t • L).det := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b (L : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin _) (Fin _) ℝ).map C), ?_, ?_⟩
  · simpa using natDegree_det_X_add_C_le M (1 : Matrix (Fin _) (Fin _) ℝ)
  · intro t
    have h1 : ((1 + t • L : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + t • (L : E →ₗ[ℝ] E) := by
      ext; simp
    have h2 : LinearMap.toMatrix b b (1 + t • (L : E →ₗ[ℝ] E)) = 1 + t • M := by
      rw [map_add, map_smul, LinearMap.toMatrix_one]
    rw [eval_det_X_smul_add_one, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, h1, h2]

/-- Values of a polynomial of degree `≤ n` at `1` are fixed linear combinations of its values at
`0, c, ..., n c`. -/
private theorem exists_eval_one_eq_sum (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ∃ w : ℕ → ℝ, ∑ j ∈ range (n + 1), w j = 1 ∧
      ∀ p : ℝ[X], p.natDegree ≤ n → p.eval 1 = ∑ j ∈ range (n + 1), w j * p.eval (j * c) := by
  have hinj : Set.InjOn (fun j : ℕ ↦ (j : ℝ) * c) (Finset.range (n + 1) : Set ℕ) := by
    intro i _ j _ h
    exact_mod_cast mul_right_cancel₀ hc h
  refine ⟨fun j ↦ (Lagrange.basis (range (n + 1)) (fun j : ℕ ↦ (j : ℝ) * c) j).eval 1, ?_, ?_⟩
  · rw [← eval_finsetSum, Lagrange.sum_basis hinj ⟨0, by simp⟩, eval_one]
  · intro p hp
    have hdeg : p.degree < #(range (n + 1)) := by
      rw [card_range]
      exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    simp [Lagrange.interpolate_apply, eval_finsetSum, mul_comm]

end Polynomial

section NoRetraction

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `‖r‖ = 1` near `x`, the derivative of `r` at `x` is singular. -/
private theorem det_eq_zero_of_hasFDerivAt_of_eventually_norm_eq {r : E → E} {x : E}
    {L : E →L[ℝ] E} (hr : HasFDerivAt r L x) (h1 : ∀ᶠ y in 𝓝 x, ‖r y‖ = 1) : L.det = 0 := by
  have h2 := hr.norm_sq
  have h3 : HasFDerivAt (fun y ↦ ‖r y‖ ^ 2) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (h1.mono fun y hy ↦ by simp [hy])
  have h0 := h2.unique h3
  by_contra hdet
  have hinj : Function.Injective (L : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker)
  obtain ⟨h, hh⟩ := LinearMap.injective_iff_surjective.1 hinj (r x)
  have := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ h) h0
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply] at this
  rw [ContinuousLinearMap.coe_coe] at hh
  rw [hh, real_inner_self_eq_norm_sq, h1.self_of_nhds] at this
  norm_num at this

omit [FiniteDimensional ℝ E] in
/-- `1 + s • L` is injective if `|s| ‖L‖ < 1`. -/
private theorem injective_one_add_smul {L : E →L[ℝ] E} {s : ℝ} (h : |s| * ‖L‖ < 1) :
    Function.Injective ((1 + s • L : E →L[ℝ] E) : E → E) := by
  intro a b hab
  have e : a - b = -(s • L (a - b)) := by
    have : (1 + s • L) (a - b) = 0 := by rw [map_sub, hab, sub_self]
    simp only [add_apply, one_apply_eq_self,
      smul_apply] at this
    exact eq_neg_of_add_eq_zero_left this
  have hle : ‖a - b‖ ≤ |s| * ‖L‖ * ‖a - b‖ := by
    calc ‖a - b‖ = ‖s • L (a - b)‖ := by conv_lhs => rw [e, norm_neg]
      _ ≤ |s| * (‖L‖ * ‖a - b‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (L.le_opNorm _) (abs_nonneg s)
      _ = |s| * ‖L‖ * ‖a - b‖ := by ring
  have : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

private theorem det_one_add_smul_ne_zero {L : E →L[ℝ] E} {s : ℝ} (h : |s| * ‖L‖ < 1) :
    (1 + s • L).det ≠ 0 := by
  intro h0
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at h0
  exact h0 (LinearMap.ker_eq_bot.2 (injective_one_add_smul h))

private theorem det_one_add_smul_pos {L : E →L[ℝ] E} {t : ℝ} (ht : 0 ≤ t) (h : t * ‖L‖ < 1) :
    0 < (1 + t • L).det := by
  by_contra hneg
  push Not at hneg
  have hc : ContinuousOn (fun s : ℝ ↦ (1 + s • L).det) (Icc 0 t) :=
    (ContinuousLinearMap.continuous_det.comp (continuous_const.add
      (continuous_id.smul continuous_const))).continuousOn
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hc ⟨hneg, by simp [ContinuousLinearMap.det]⟩
  refine det_one_add_smul_ne_zero ?_ hs0
  rw [abs_of_nonneg hs.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg L)) h

/-- Milnor's step: for small `t ≥ 0`, `x ↦ x + t (r x - x)` maps the open unit ball bijectively
onto itself, so the integral of its Jacobian is the volume of the ball. -/
private theorem integral_det_one_add_smul_eq [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {r : E → E} {r' : E → E →L[ℝ] E}
    (hr' : ∀ x ∈ closedBall (0 : E) 1, HasStrictFDerivAt r (r' x) x)
    (hrS : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (hid : ∀ x, ‖x‖ = 1 → r x = x)
    {C : ℝ} (hC : ∀ x ∈ closedBall (0 : E) 1, ‖r' x - 1‖ ≤ C)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (htC : t * C < 1) :
    ∫ x in ball (0 : E) 1, (1 + t • (r' x - 1)).det ∂μ = μ.real (ball (0 : E) 1) := by
  have hv : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖(r y - y) - (r x - x)‖ ≤ C * ‖y - x‖ := fun x hx y hy ↦
    (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z ↦ r z - z) (f' := fun z ↦ r' z - 1)
      (fun z hz ↦ ((hr' z hz).hasFDerivAt.sub (hasFDerivAt_id z)).hasFDerivWithinAt) hC hx hy
  have hrc : ContinuousOn r (closedBall (0 : E) 1) := fun x hx ↦
    (hr' x hx).continuousAt.continuousWithinAt
  set f : E → E := fun x ↦ x + t • (r x - x)
  have hf' : ∀ x ∈ closedBall (0 : E) 1, HasStrictFDerivAt f (1 + t • (r' x - 1)) x :=
    fun x hx ↦ (hasStrictFDerivAt_id x).add (((hr' x hx).sub (hasStrictFDerivAt_id x)).const_smul t)
  have hfc : ContinuousOn f (closedBall (0 : E) 1) :=
    continuousOn_id.add (continuousOn_const.smul (hrc.sub continuousOn_id))
  have htV : ∀ x ∈ closedBall (0 : E) 1, |t| * ‖r' x - 1‖ < 1 := fun x hx ↦ by
    rw [abs_of_nonneg ht0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) ht0) htC
  have hinj : InjOn f (closedBall (0 : E) 1) := by
    intro x hx y hy hxy
    have h1 : x - y = t • ((r y - y) - (r x - x)) := by
      simp only [f] at hxy
      rw [smul_sub]
      linear_combination (norm := module) hxy
    have h2 : ‖x - y‖ ≤ t * C * ‖x - y‖ := by
      calc ‖x - y‖ = t * ‖(r y - y) - (r x - x)‖ := by
            rw [h1, norm_smul, Real.norm_of_nonneg ht0]
        _ ≤ t * (C * ‖y - x‖) := mul_le_mul_of_nonneg_left (hv x hx y hy) ht0
        _ = t * C * ‖x - y‖ := by rw [norm_sub_rev]; ring
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hball : ∀ x ∈ ball (0 : E) 1, f x ∈ ball (0 : E) 1 := by
    intro x hx
    have hx' : x ∈ closedBall (0 : E) 1 := ball_subset_closedBall hx
    rw [mem_ball_zero_iff] at hx ⊢
    have e : f x = (1 - t) • x + t • r x := by simp only [f]; module
    rw [e]
    calc ‖(1 - t) • x + t • r x‖ ≤ (1 - t) * ‖x‖ + t * ‖r x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ < 1 := by rw [hrS x hx']; nlinarith
  have hmap : ∀ x ∈ ball (0 : E) 1, map f (𝓝 x) = 𝓝 (f x) := by
    intro x hx
    have hx' := ball_subset_closedBall hx
    refine (hf' x hx').map_nhds_eq_of_surj ?_
    rw [LinearMap.range_eq_top]
    exact LinearMap.injective_iff_surjective.1 (injective_one_add_smul (htV x hx'))
  have himage : f '' ball (0 : E) 1 = ball (0 : E) 1 := by
    refine Subset.antisymm (image_subset_iff.2 hball) ?_
    have hopen : IsOpen (f '' ball (0 : E) 1) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← hmap x hx]
      exact image_mem_map (isOpen_ball.mem_nhds hx)
    refine (convex_ball (0 : E) 1).isPreconnected.subset_of_closure_inter_subset hopen
      ⟨f 0, hball 0 (mem_ball_self one_pos), 0, mem_ball_self one_pos, rfl⟩ ?_
    rintro y ⟨hy, hyb⟩
    have hcl : IsClosed (f '' closedBall (0 : E) 1) :=
      ((isCompact_closedBall (0 : E) 1).image_of_continuousOn hfc).isClosed
    obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hcl hy
    refine ⟨x, ?_, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
    · exact mem_ball_zero_iff.2 hlt
    · exfalso
      have : f x = x := by simp only [f, hid x heq, sub_self, smul_zero, add_zero]
      rw [this, mem_ball_zero_iff, heq] at hyb
      exact lt_irrefl _ hyb
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_ball
    (fun x hx ↦ (hf' x (ball_subset_closedBall hx)).hasFDerivAt.hasFDerivWithinAt)
    (hinj.mono ball_subset_closedBall) (fun _ ↦ (1 : ℝ))
  rw [himage, setIntegral_const, smul_eq_mul, mul_one] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  have hx' := ball_subset_closedBall hx
  rw [smul_eq_mul, mul_one, abs_of_pos (det_one_add_smul_pos ht0 _)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx') ht0) htC

/-- Milnor's argument: a map that is `C¹` near the closed unit ball, maps it to the unit sphere and
fixes the sphere gives `0 < vol (ball 0 1) = 0`. -/
private theorem false_of_contDiffAt_retraction {r : E → E}
    (hr : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r x)
    (hrS : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (hid : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  borelize E
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure E, μ.IsAddHaarMeasure := ⟨Measure.addHaar, inferInstance⟩
  set r' := fderiv ℝ r
  have hr' : ∀ x ∈ closedBall (0 : E) 1, HasStrictFDerivAt r (r' x) x := fun x hx ↦
    (hr x hx).hasStrictFDerivAt ((hr x hx).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hr'c : ContinuousOn r' (closedBall (0 : E) 1) := fun x hx ↦
    ((hr x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hVc : ContinuousOn (fun x ↦ r' x - 1) (closedBall (0 : E) 1) :=
    (continuous_id.sub continuous_const).comp_continuousOn hr'c
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hVc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  -- the polynomial identity in `t` moves the value of the integral from small `t` to `t = 1`
  set n := Module.finrank ℝ E
  set c : ℝ := 1 / ((C + 2) * (n + 1))
  have hc0 : 0 < c := by positivity
  obtain ⟨w, hw1, hw⟩ := exists_eval_one_eq_sum n hc0.ne'
  have hnodes : ∀ j ∈ range (n + 1), 0 ≤ (j : ℝ) * c ∧ (j : ℝ) * c < 1 ∧ (j : ℝ) * c * C < 1 := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hjc : (j : ℝ) * c ≤ 1 / (C + 2) := by
      calc (j : ℝ) * c ≤ (n + 1) * c := by gcongr; linarith
        _ = 1 / (C + 2) := by simp only [c]; field_simp
    refine ⟨by positivity, hjc.trans_lt ?_, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · calc (j : ℝ) * c * C ≤ 1 / (C + 2) * C := mul_le_mul_of_nonneg_right hjc hC0
        _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
  have hint : ∀ s : ℝ, IntegrableOn (fun x ↦ (1 + s • (r' x - 1)).det) (ball (0 : E) 1) μ :=
    fun s ↦ (((ContinuousLinearMap.continuous_det.comp
      ((continuous_const_smul s).const_add 1)).comp_continuousOn hVc).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hpt : ∀ x, (1 + (1 : ℝ) • (r' x - 1)).det =
      ∑ j ∈ range (n + 1), w j * (1 + ((j : ℝ) * c) • (r' x - 1)).det := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_eval_eq_det_one_add_smul (r' x - 1)
    rw [← hpe, hw p hp]
    simp only [hpe]
  have h1 : ∫ x in ball (0 : E) 1, (1 + (1 : ℝ) • (r' x - 1)).det ∂μ =
      μ.real (ball (0 : E) 1) := by
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ ↦ (hint _).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [integral_det_one_add_smul_eq μ hr' hrS hid hC (hnodes j hj).1 (hnodes j hj).2.1
        (hnodes j hj).2.2], ← Finset.sum_mul, hw1, one_mul]
  have h0 : ∫ x in ball (0 : E) 1, (1 + (1 : ℝ) • (r' x - 1)).det ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [one_smul, add_sub_cancel]
    refine det_eq_zero_of_hasFDerivAt_of_eventually_norm_eq
      (hr' x (ball_subset_closedBall hx)).hasFDerivAt ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hrS y (ball_subset_closedBall hy)
  have hpos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  linarith

/-- **No-retraction theorem**, smooth form: no map that is `C¹` near the closed unit ball of a
finite-dimensional real inner product space maps the ball to the unit sphere and fixes the
sphere. This is the step of the proof of Brouwer's theorem; `not_exists_continuousOn_retraction`
is the stronger continuous form, which follows from Brouwer's theorem. -/
theorem not_exists_contDiffAt_retraction :
    ¬∃ r : E → E, (∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r x) ∧
      MapsTo r (closedBall (0 : E) 1) (sphere (0 : E) 1) ∧ EqOn r id (sphere (0 : E) 1) := by
  rintro ⟨r, hr, hrS, hid⟩
  exact false_of_contDiffAt_retraction hr (fun x hx ↦ mem_sphere_zero_iff_norm.1 (hrS hx))
    fun x hx ↦ hid (mem_sphere_zero_iff_norm.2 hx)

/-- Brouwer's fixed point theorem for `C¹` maps of the closed unit ball: a fixed-point-free map
would give a `C¹` retraction onto the sphere, along the ray from `g x` through `x`. -/
private theorem exists_isFixedPt_unitBall_of_contDiffAt {g : E → E}
    (hg : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 g x)
    (hgK : MapsTo g (closedBall (0 : E) 1) (closedBall (0 : E) 1)) :
    ∃ x ∈ closedBall (0 : E) 1, Function.IsFixedPt g x := by
  by_contra hfix
  push Not at hfix
  -- the ray from `g x` through `x` meets the sphere at `x + s x • (x - g x)`, `s x ≥ 0`
  set a : E → ℝ := fun y ↦ ‖y - g y‖ ^ 2
  set b : E → ℝ := fun y ↦ ⟪y, y - g y⟫_ℝ
  set c : E → ℝ := fun y ↦ 1 - ‖y‖ ^ 2
  set D : E → ℝ := fun y ↦ b y ^ 2 + a y * c y
  set s : E → ℝ := fun y ↦ (-b y + √(D y)) / a y
  set r : E → E := fun y ↦ y + s y • (y - g y)
  have ha : ∀ y ∈ closedBall (0 : E) 1, 0 < a y := fun y hy ↦ by
    have : y - g y ≠ 0 := sub_ne_zero.2 fun h ↦ hfix y hy h.symm
    simp only [a]
    positivity
  have hc : ∀ y ∈ closedBall (0 : E) 1, 0 ≤ c y := fun y hy ↦ by
    have : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    simp only [c]
    nlinarith [norm_nonneg y]
  have hb : ∀ y ∈ closedBall (0 : E) 1, a y - c y ≤ 2 * b y := fun y hy ↦ by
    have hg1 : ‖g y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hgK hy)
    have e : ‖y - g y‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, g y⟫_ℝ + ‖g y‖ ^ 2 := norm_sub_sq_real y (g y)
    simp only [a, b, c, inner_sub_right, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (g y)]
  have hD : ∀ y ∈ closedBall (0 : E) 1, 0 < D y := fun y hy ↦ by
    have := ha y hy; have := hc y hy; have := hb y hy
    simp only [D]
    rcases (hc y hy).lt_or_eq with hcp | hc0
    · nlinarith [sq_nonneg (b y), mul_pos (ha y hy) hcp]
    · rw [← hc0] at this ⊢
      nlinarith
  have hrS : ∀ y ∈ closedBall (0 : E) 1, ‖r y‖ = 1 := by
    intro y hy
    have hay := ha y hy
    have hS : √(D y) ^ 2 = D y := Real.sq_sqrt (hD y hy).le
    have hsa : s y * a y = -b y + √(D y) := by simp only [s]; field_simp
    have e : ‖r y‖ ^ 2 = ‖y‖ ^ 2 + 2 * s y * b y + s y ^ 2 * a y := by
      simp only [r, a, b]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have e2 : 2 * s y * b y + s y ^ 2 * a y = c y := by
      have h1 : (2 * s y * b y + s y ^ 2 * a y) * a y = c y * a y := by
        have : (s y * a y) ^ 2 + 2 * b y * (s y * a y) = c y * a y := by
          rw [hsa]; nlinarith [hS]
        nlinarith [this]
      exact mul_right_cancel₀ hay.ne' h1
    have : ‖r y‖ ^ 2 = 1 := by rw [e, add_assoc, e2]; simp only [c]; ring
    have h0 : 0 ≤ ‖r y‖ := norm_nonneg _
    nlinarith
  have hid : ∀ y, ‖y‖ = 1 → r y = y := by
    intro y hy
    have hy' : y ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2 hy.le
    have hc0 : c y = 0 := by simp only [c, hy]; norm_num
    have hbpos : 0 < b y := by have := hb y hy'; have := ha y hy'; linarith
    have hs0 : s y = 0 := by
      simp only [s, D, hc0, mul_zero, add_zero, Real.sqrt_sq hbpos.le, neg_add_cancel, zero_div]
    simp only [r, hs0, zero_smul, add_zero]
  have hr : ∀ y ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r y := by
    intro y hy
    have hw : ContDiffAt ℝ 1 (fun z ↦ z - g z) y := contDiffAt_id.sub (hg y hy)
    have ha' : ContDiffAt ℝ 1 a y := hw.norm_sq ℝ
    have hb' : ContDiffAt ℝ 1 b y := contDiffAt_id.inner ℝ hw
    have hc' : ContDiffAt ℝ 1 c y := contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
    have hD' : ContDiffAt ℝ 1 D y := (hb'.pow 2).add (ha'.mul hc')
    have hs' : ContDiffAt ℝ 1 s y :=
      (hb'.neg.add (hD'.sqrt (hD y hy).ne')).div ha' (ha y hy).ne'
    exact contDiffAt_id.add (hs'.smul hw)
  exact false_of_contDiffAt_retraction hr hrS hid

/-- **Brouwer's fixed point theorem** for the closed unit ball of a finite-dimensional real inner
product space. A fixed-point-free map is approximated, via a smooth partition of unity, by a `C¹`
map that has no fixed point either. -/
private theorem exists_isFixedPt_unitBall {f : E → E}
    (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hfK : MapsTo f (closedBall (0 : E) 1) (closedBall (0 : E) 1)) :
    ∃ x ∈ closedBall (0 : E) 1, Function.IsFixedPt f x := by
  by_contra hfix
  push Not at hfix
  have hBc : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  obtain ⟨x₀, hx₀, hmin⟩ := hBc.exists_isMinOn ⟨0, mem_closedBall_self zero_le_one⟩
    (hf.sub continuousOn_id).norm
  set δ := ‖f x₀ - x₀‖
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hfix x₀ hx₀))
  obtain ⟨η, hη, hfη⟩ := Metric.uniformContinuousOn_iff.1
    (hBc.uniformContinuousOn_of_continuous hf) (δ / 2) (by positivity)
  obtain ⟨t, htB, htf, hcov⟩ := finite_cover_balls_of_compact hBc (half_pos hη)
  set T := htf.toFinset
  -- a smooth partition of unity subordinate to the balls `ball z η`, `z ∈ T`
  let φ : ∀ z : E, ContDiffBump z := fun _ ↦ ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  set S : E → ℝ := fun x ↦ ∑ z ∈ T, φ z x
  set g : E → E := fun x ↦ (S x)⁻¹ • ∑ z ∈ T, φ z x • f z
  have hS : ∀ x ∈ closedBall (0 : E) 1, 1 ≤ S x := by
    intro x hx
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov hx)
    have h1 : φ z x = 1 := (φ z).one_of_mem_closedBall (ball_subset_closedBall hxz)
    calc 1 = φ z x := h1.symm
      _ ≤ S x := Finset.single_le_sum (f := fun z ↦ φ z x) (fun z _ ↦ (φ z).nonneg)
          (htf.mem_toFinset.2 hzt)
  have hg : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 g x := by
    intro x hx
    have hS' : ContDiff ℝ 1 S := ContDiff.sum fun z _ ↦ (φ z).contDiff
    have hN : ContDiff ℝ 1 (fun x ↦ ∑ z ∈ T, φ z x • f z) :=
      ContDiff.sum fun z _ ↦ (φ z).contDiff.smul contDiff_const
    exact (hS'.contDiffAt.inv (by linarith [hS x hx])).smul hN.contDiffAt
  have hgw : ∀ x, g x = ∑ z ∈ T, ((S x)⁻¹ * φ z x) • f z := fun x ↦ by
    simp only [g, Finset.smul_sum, smul_smul]
  have hw1 : ∀ x ∈ closedBall (0 : E) 1, ∑ z ∈ T, (S x)⁻¹ * φ z x = 1 := fun x hx ↦ by
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ (by linarith [hS x hx])
  have hw0 : ∀ x ∈ closedBall (0 : E) 1, ∀ z ∈ T, 0 ≤ (S x)⁻¹ * φ z x := fun x hx z _ ↦
    mul_nonneg (inv_nonneg.2 (by linarith [hS x hx])) (φ z).nonneg
  have hgK : MapsTo g (closedBall (0 : E) 1) (closedBall (0 : E) 1) := fun x hx ↦ by
    rw [hgw]
    exact (convex_closedBall 0 1).sum_mem (hw0 x hx) (hw1 x hx) fun z hz ↦
      hfK (htB (htf.mem_toFinset.1 hz))
  have hclose : ∀ x ∈ closedBall (0 : E) 1, ‖g x - f x‖ ≤ δ / 2 := by
    intro x hx
    have e : g x - f x = ∑ z ∈ T, ((S x)⁻¹ * φ z x) • (f z - f x) := by
      rw [hgw]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1 x hx, one_smul]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z ∈ T, ‖((S x)⁻¹ * φ z x) • (f z - f x)‖
        ≤ ∑ z ∈ T, ((S x)⁻¹ * φ z x) * (δ / 2) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw0 x hx z hz)]
          rcases eq_or_ne (φ z x) 0 with h0 | h0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_ (hw0 x hx z hz)
            have hxz : x ∈ ball z η := by
              have : x ∈ Function.support (φ z) := h0
              rwa [(φ z).support_eq] at this
            rw [← dist_eq_norm]
            exact (hfη z (htB (htf.mem_toFinset.1 hz)) x hx (mem_ball'.1 hxz)).le
      _ = δ / 2 := by rw [← Finset.sum_mul, hw1 x hx, one_mul]
  obtain ⟨x, hx, hgx⟩ := exists_isFixedPt_unitBall_of_contDiffAt hg hgK
  have h1 : δ ≤ ‖f x - x‖ := hmin hx
  have h2 := hclose x hx
  rw [Function.IsFixedPt.eq hgx, norm_sub_rev] at h2
  linarith

/-- Brouwer's fixed point theorem for compact convex sets in a finite-dimensional real inner product
space: reduce to a ball with the metric projection `prox (convexIndicator K)`. -/
private theorem exists_isFixedPt_of_isCompact_of_convex_of_inner {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K)
    (hfK : MapsTo f K K) : ∃ x ∈ K, Function.IsFixedPt f x := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  -- the metric projection onto `K`
  have hι : ConvexFun (convexIndicator K) := convexFun_convexIndicator_iff.2 hKc
  have hιl : LowerSemicontinuous (convexIndicator K) :=
    lowerSemicontinuous_convexIndicator_iff.2 hK.isClosed
  have hιp : IsProper (convexIndicator K) := isProper_convexIndicator_iff.2 hne
  set P := prox (convexIndicator K)
  have hPK : ∀ y, P y ∈ K := fun y ↦
    ((isProxAt_convexIndicator_iff hne).1 (hι.isProxAt_prox hιl y)).1
  have hPid : ∀ y ∈ K, P y = y := fun y hy ↦ (hι.prox_eq_self_iff hιl hιp).2 fun z _ ↦ by
    simp only [convexIndicator_of_mem hy]
    by_cases hz : z ∈ K <;> simp [convexIndicator, hz]
  have hPc : Continuous P := hι.continuous_prox hιl hιp
  -- a self-map of the closed unit ball
  set F : E → E := fun y ↦ R'⁻¹ • f (P (R' • y))
  have hFc : ContinuousOn F (closedBall (0 : E) 1) := by
    have h1 : ContinuousOn (f ∘ P) univ := hf.comp hPc.continuousOn fun y _ ↦ hPK y
    have h2 : ContinuousOn (fun y : E ↦ f (P (R' • y))) univ :=
      h1.comp (continuous_const_smul R').continuousOn (mapsTo_univ _ _)
    exact (h2.const_smul R'⁻¹).mono (subset_univ _)
  have hFK : MapsTo F (closedBall (0 : E) 1) (closedBall (0 : E) 1) := by
    intro y _
    have h := mem_closedBall_zero_iff.1 (hR (hfK (hPK (R' • y))))
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR'.le),
      inv_mul_le_iff₀ hR', mul_one]
    exact h.trans (le_max_left R 1)
  obtain ⟨y, -, hy⟩ := exists_isFixedPt_unitBall hFc hFK
  have hy' : f (P (R' • y)) = R' • y := by
    have := congrArg (fun z ↦ R' • z) hy.eq
    simpa [F, smul_smul, mul_inv_cancel₀ hR'.ne'] using this
  have hxK : R' • y ∈ K := hy' ▸ hfK (hPK _)
  refine ⟨R' • y, hxK, ?_⟩
  rw [Function.IsFixedPt, ← hPid _ hxK, hy', hPid _ hxK]

end NoRetraction

/-- **Brouwer's fixed point theorem**: a continuous self-map of a nonempty compact convex set in a
finite-dimensional real normed space has a fixed point. -/
theorem exists_isFixedPt_of_isCompact_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K) (hfK : Set.MapsTo f K K) :
    ∃ x ∈ K, Function.IsFixedPt f x := by
  set e := toEuclidean (E := E)
  have hKe : Convex ℝ (e '' K) := hKc.linear_image e.toLinearEquiv.toLinearMap
  have hfe : ContinuousOn (e ∘ f ∘ e.symm) (e '' K) := by
    refine e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hfKe : MapsTo (e ∘ f ∘ e.symm) (e '' K) (e '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hfK hx, by simp⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hfix⟩ := exists_isFixedPt_of_isCompact_of_convex_of_inner
    (hK.image e.continuous) hKe (hne.image e) hfe hfKe
  refine ⟨x, hx, e.injective ?_⟩
  simpa using hfix.eq

/-- **No-retraction theorem**: there is no continuous retraction of the closed unit ball of a
finite-dimensional real normed space onto the unit sphere. -/
theorem not_exists_continuousOn_retraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ¬∃ r : E → E, ContinuousOn r (closedBall (0 : E) 1) ∧
      MapsTo r (closedBall (0 : E) 1) (sphere (0 : E) 1) ∧ EqOn r id (sphere (0 : E) 1) := by
  rintro ⟨r, hr, hrS, hid⟩
  -- `-r` has no fixed point
  obtain ⟨x, hx, hfix⟩ := exists_isFixedPt_of_isCompact_of_convex (isCompact_closedBall 0 1)
    (convex_closedBall 0 1) ⟨0, mem_closedBall_self zero_le_one⟩ (f := fun y ↦ -r y) hr.neg
    fun y hy ↦ sphere_subset_closedBall (by simpa using hrS hy)
  have hx1 : x ∈ sphere (0 : E) 1 := by
    rw [← hfix.eq]
    simpa using hrS hx
  have h : x = -x := by
    conv_lhs => rw [← hfix.eq]
    rw [hid hx1, id]
  have h0 : x = 0 := by
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel x
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hx1
  exact zero_ne_one hx1

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Brouwer's fixed point theorem for closed balls. -/
theorem exists_isFixedPt_closedBall {x : E} {r : ℝ} (hr : 0 ≤ r) {f : E → E}
    (hf : ContinuousOn f (closedBall x r)) (hfK : MapsTo f (closedBall x r) (closedBall x r)) :
    ∃ y ∈ closedBall x r, Function.IsFixedPt f y :=
  exists_isFixedPt_of_isCompact_of_convex (isCompact_closedBall x r)
    (convex_closedBall x r) (nonempty_closedBall.2 hr) hf hfK

/-- Brouwer's fixed point theorem for boxes in `ι → ℝ`. -/
theorem exists_isFixedPt_Icc {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : a ≤ b)
    {f : (ι → ℝ) → ι → ℝ} (hf : ContinuousOn f (Icc a b)) (hfK : MapsTo f (Icc a b) (Icc a b)) :
    ∃ x ∈ Icc a b, Function.IsFixedPt f x :=
  exists_isFixedPt_of_isCompact_of_convex isCompact_Icc (convex_Icc a b)
    (nonempty_Icc.2 hab) hf hfK

/-- Brouwer's fixed point theorem for a space homeomorphic to a nonempty compact convex set: the
fixed point property is topological. -/
theorem exists_isFixedPt_of_homeomorph {X : Type*} [TopologicalSpace X] {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) (e : X ≃ₜ K) {f : X → X}
    (hf : Continuous f) : ∃ x, Function.IsFixedPt f x := by
  classical
  set g : E → E := fun y ↦ if h : y ∈ K then (e (f (e.symm ⟨y, h⟩)) : E) else y
  have hg : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict g = fun y : K ↦ (e (f (e.symm y)) : E) := by
      ext y
      simp [g, Set.domRestrict, y.2]
    rw [this]
    fun_prop
  have hgK : MapsTo g K K := fun y hy ↦ by simp [g, hy]
  obtain ⟨y, hy, hfix⟩ :=
    exists_isFixedPt_of_isCompact_of_convex hK hKc hne hg hgK
  refine ⟨e.symm ⟨y, hy⟩, ?_⟩
  have h : e (f (e.symm ⟨y, hy⟩)) = ⟨y, hy⟩ := Subtype.ext (by simpa [g, hy] using hfix.eq)
  exact (e.symm_apply_apply _).symm.trans (congrArg e.symm h)

/-- Brouwer's fixed point theorem for a retract `K` of a compact convex set `C`. -/
theorem exists_isFixedPt_of_retract {K C : Set E} (hC : IsCompact C) (hCc : Convex ℝ C)
    (hne : K.Nonempty) (hKC : K ⊆ C) {r : E → E} (hr : ContinuousOn r C) (hrK : MapsTo r C K)
    (hrid : EqOn r id K) {f : E → E} (hf : ContinuousOn f K) (hfK : MapsTo f K K) :
    ∃ x ∈ K, Function.IsFixedPt f x := by
  obtain ⟨x, hx, hfix⟩ := exists_isFixedPt_of_isCompact_of_convex hC hCc
    (hne.mono hKC) (hf.comp hr hrK) (fun y hy ↦ hKC (hfK (hrK hy)))
  have hxK : x ∈ K := hfix.eq ▸ hfK (hrK hx)
  refine ⟨x, hxK, ?_⟩
  have := hfix.eq
  simp only [Function.comp_apply, hrid hxK, id] at this
  exact this

end Corollaries

end ConvexAnalysis
