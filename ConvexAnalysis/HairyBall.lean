/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Brouwer
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The hairy ball theorem

## Main results

* `ConvexAnalysis.exists_mem_sphere_eq_zero_of_odd_finrank`: the **hairy ball theorem**. On the
  unit sphere of a real inner product space of odd dimension (an even-dimensional sphere), every
  continuous tangent vector field vanishes somewhere.
* `ConvexAnalysis.exists_mem_sphere_eq_zero_euclideanSpace`: the case of the sphere `S²ᵐ` of
  `ℝ²ᵐ⁺¹`.
* `ConvexAnalysis.exists_mem_sphere_eq_or_eq_neg_of_odd_finrank`: a continuous self-map of an
  even-dimensional sphere has a fixed point or sends some point to its antipode.

## Implementation notes

The proof is Milnor's analytic one, the same idea as in `ConvexAnalysis.Brouwer`. Let `n` be the
dimension, odd, and suppose that `v` has no zero on the unit sphere.

1. A smooth approximation of `v` (from a smooth partition of unity), projected to the tangent
   spaces, normalized and extended homogeneously, gives a `C¹` map `V` with `⟪x, V x⟫ = 0` and
   `‖V x‖ = ‖x‖` on the closed annulus `1 ≤ ‖x‖ ≤ 2`. A cutoff near `0` makes `V` globally `C¹`.
2. For small `t ≥ 0` the map `f_t x = x + t V x` is injective on the closed ball of radius `2`,
   a local diffeomorphism, and `‖f_t x‖ = √(1 + t²) ‖x‖` on the annulus. Hence it maps the open
   annulus `U = {1 < ‖x‖ < 2}` onto `√(1 + t²) • U`: the image is open and closed in this scaled
   annulus, which is connected as `n ≥ 2`. By the change of variables formula,
   `∫_U det (D f_t) = (1 + t²) ^ (n / 2) vol U`.
3. The left side is a polynomial in `t` (Lagrange interpolation, as in `ConvexAnalysis.Brouwer`),
   but `(1 + t²) ^ (n / 2)` is not one for odd `n`: if `Q ^ 2 = c (1 + X²) ^ n`, the root `i` of
   `1 + X²` would have even multiplicity in `Q ^ 2` and odd multiplicity `n` on the right.

In dimension one the tangent vectors are zero, and the theorem is trivial. Three private lemmas
on `det (1 + t • L)` are copied from `ConvexAnalysis.Brouwer`, where they are private.

Mathlib has no hairy ball theorem (it is listed without a proof in `docs/1000.yaml`), and on
2026-11-30 no open pull request mentioned it.

## References

* J. Milnor, *Analytic proofs of the "hairy ball theorem" and the Brouwer fixed point theorem*,
  Amer. Math. Monthly 85 (1978), no. 7, 521–524.
* H. Poincaré, *Sur les courbes définies par les équations différentielles*, J. Math. Pures Appl.
  (4) 1 (1885), 167–244 (the case of the two-sphere).
* L. E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Math. Ann. 71 (1912), 97–115.
-/

public section

open Set Polynomial Finset Metric MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal Manifold Pointwise

namespace ConvexAnalysis

section Polynomial

/-- If `n` is odd, `c (1 + X²) ^ n` with `c ≠ 0` is not the square of a real polynomial: the root
`i` of `1 + X²` has multiplicity `n` in it. -/
private theorem sq_ne_C_mul_one_add_X_sq_pow {n : ℕ} (hn : Odd n) {c : ℝ} (hc : c ≠ 0)
    (Q : ℝ[X]) : Q ^ 2 ≠ C c * (1 + X ^ 2) ^ n := by
  intro h
  set Qc := Q.map (algebraMap ℝ ℂ)
  have hfac : (1 + X ^ 2 : ℂ[X]) = (X - C Complex.I) * (X - C (-Complex.I)) := by
    have : (1 : ℂ[X]) = -C (Complex.I ^ 2) := by rw [Complex.I_sq, C_neg, C_1, neg_neg]
    rw [this, C_pow, C_neg]
    ring
  have hc' : Qc * Qc = C (algebraMap ℝ ℂ c) * (X - C Complex.I) ^ n *
      (X - C (-Complex.I)) ^ n := by
    have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) h
    simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X] at this
    rw [← sq, this, hfac, mul_pow, mul_assoc]
  have hne : C (algebraMap ℝ ℂ c) * (X - C Complex.I) ^ n * (X - C (-Complex.I)) ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.2 (by simpa using hc)) (pow_ne_zero _ (X_sub_C_ne_zero _)))
      (pow_ne_zero _ (X_sub_C_ne_zero _))
  have hroot : ¬ IsRoot ((X - C (-Complex.I)) ^ n) Complex.I := by
    rw [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C, sub_neg_eq_add]
    exact pow_ne_zero _ (by simp [Complex.ext_iff])
  have h1 := congrArg (rootMultiplicity Complex.I) hc'
  rw [rootMultiplicity_mul (hc' ▸ hne), rootMultiplicity_mul hne,
    rootMultiplicity_mul (left_ne_zero_of_mul hne), rootMultiplicity_C,
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hroot] at h1
  obtain ⟨k, rfl⟩ := hn
  omega

/-- If `n` is odd, `t ↦ c (1 + t²) ^ (n / 2)` with `c ≠ 0` agrees with no polynomial on an
interval `[0, ε)`. -/
private theorem false_of_eval_eq_sqrt_pow {n : ℕ} (hn : Odd n) {c ε : ℝ} (hc : c ≠ 0)
    (hε : 0 < ε) (Q : ℝ[X]) (hQ : ∀ t ∈ Ico 0 ε, Q.eval t = √(1 + t ^ 2) ^ n * c) : False := by
  refine sq_ne_C_mul_one_add_X_sq_pow hn (pow_ne_zero 2 hc) Q (sub_eq_zero.1 ?_)
  refine eq_zero_of_infinite_isRoot _ ((Set.Ico_infinite hε).mono fun t ht ↦ ?_)
  simp only [mem_ofPred_eq, IsRoot.def, eval_sub, eval_pow, eval_mul, eval_C, eval_add, eval_one,
    eval_X, hQ t ht]
  rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `t ↦ det (1 + t • L x)` is integrable for every `t`, its integral is a polynomial in `t`:
each integrand is a polynomial of degree at most `finrank ℝ E`, so Lagrange interpolation at
`0, 1, ..., finrank ℝ E` commutes with the integral. -/
private theorem exists_eval_eq_integral_det [MeasurableSpace E] (μ : Measure E)
    {L : E → E →L[ℝ] E} (hint : ∀ t : ℝ, Integrable (fun x ↦ (1 + t • L x).det) μ) :
    ∃ Q : ℝ[X], ∀ t, Q.eval t = ∫ x, (1 + t • L x).det ∂μ := by
  set n := Module.finrank ℝ E
  have hinj : Set.InjOn (fun j : ℕ ↦ (j : ℝ)) (Finset.range (n + 1) : Set ℕ) :=
    fun i _ j _ h ↦ Nat.cast_injective h
  refine ⟨Lagrange.interpolate (range (n + 1)) (fun j : ℕ ↦ (j : ℝ))
    (fun j ↦ ∫ x, (1 + (j : ℝ) • L x).det ∂μ), fun t ↦ ?_⟩
  have hpt : ∀ x, (1 + t • L x).det = ∑ j ∈ range (n + 1), (1 + (j : ℝ) • L x).det *
      (Lagrange.basis (range (n + 1)) (fun j : ℕ ↦ (j : ℝ)) j).eval t := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_eval_eq_det_one_add_smul (L x)
    have hdeg : p.degree < #(range (n + 1)) := by
      rw [card_range]
      exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
    rw [← hpe]
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    simp [Lagrange.interpolate_apply, eval_finsetSum, hpe]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦ (hint _).mul_const _]
  simp [Lagrange.interpolate_apply, eval_finsetSum, integral_mul_const]

end Polynomial

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- `1 + s • L` is injective if `|s| ‖L‖ < 1`. Copied from `ConvexAnalysis.Brouwer`, where it is
private. -/
private theorem injective_one_add_smul {L : E →L[ℝ] E} {s : ℝ} (h : |s| * ‖L‖ < 1) :
    Function.Injective ((1 + s • L : E →L[ℝ] E) : E → E) := by
  have hK : ‖s • L‖₊ < (1 : ℝ≥0)⁻¹ := by
    rw [inv_one, ← NNReal.coe_lt_coe, coe_nnNorm, norm_smul, Real.norm_eq_abs]
    simpa using h
  exact (AntilipschitzWith.id.add_lipschitzWith (s • L).lipschitzWith hK).injective

/-- `det (1 + s • L) ≠ 0` if `|s| ‖L‖ < 1`. Copied from `ConvexAnalysis.Brouwer`, where it is
private. -/
private theorem det_one_add_smul_ne_zero {L : E →L[ℝ] E} {s : ℝ} (h : |s| * ‖L‖ < 1) :
    (1 + s • L).det ≠ 0 := by
  intro h0
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at h0
  exact h0 (LinearMap.ker_eq_bot.2 (injective_one_add_smul h))

/-- `det (1 + t • L) > 0` if `0 ≤ t` and `t ‖L‖ < 1`. Copied from `ConvexAnalysis.Brouwer`, where
it is private. -/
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

omit [FiniteDimensional ℝ E] in
/-- An open annulus is preconnected in dimension at least two. -/
private theorem isPreconnected_annulus (h : 1 < Module.rank ℝ E) {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {x : E | a < ‖x‖ ∧ ‖x‖ < b} := by
  have e : {x : E | a < ‖x‖ ∧ ‖x‖ < b} =
      (fun p : E × ℝ ↦ p.2 • p.1) '' (sphere (0 : E) 1 ×ˢ Ioo a b) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h1
        linarith
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, h1, h2⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      · simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx)]
    · rintro ⟨⟨y, s⟩, ⟨hy, hs1, hs2⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hy
      simp only [mem_ofPred_eq, norm_smul, hy, mul_one, Real.norm_of_nonneg (ha.trans hs1.le)]
      exact ⟨hs1, hs2⟩
  rw [e]
  exact ((isPreconnected_sphere h 0 1).prod isPreconnected_Ioo).image _
    (by fun_prop : Continuous fun p : E × ℝ ↦ p.2 • p.1).continuousOn

/-- Milnor's argument: in odd dimension at least three there is no `C¹` map `v` with
`⟪x, v x⟫ = 0` and `‖v x‖ = ‖x‖` on the annulus `1 ≤ ‖x‖ ≤ 2`. -/
private theorem false_of_contDiff_of_inner_eq_zero (hrank : 1 < Module.finrank ℝ E)
    (hodd : Odd (Module.finrank ℝ E)) {v : E → E} (hv : ContDiff ℝ 1 v)
    (horth : ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → ⟪x, v x⟫_ℝ = 0)
    (hnorm : ∀ x : E, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → ‖v x‖ = ‖x‖) : False := by
  borelize E
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure E, μ.IsAddHaarMeasure := ⟨Measure.addHaar, inferInstance⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hrank)
  set n := Module.finrank ℝ E
  set v' := fderiv ℝ v
  have hv' : ∀ x, HasStrictFDerivAt v (v' x) x := fun x ↦
    hv.contDiffAt.hasStrictFDerivAt (hv.differentiable one_ne_zero x).hasFDerivAt one_ne_zero
  have hv'c : Continuous v' := hv.continuous_fderiv one_ne_zero
  set B := closedBall (0 : E) 2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    hv'c.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num)))
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖v y - v x‖ ≤ C * ‖y - x‖ := fun x hx y hy ↦
    (convex_closedBall (0 : E) 2).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hv' z).hasFDerivAt.hasFDerivWithinAt) hC hx hy
  -- the open annulus `U` and the closed annulus `A`
  set U : Set E := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
  set A : Set E := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUA : U ⊆ A := fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hAB : A ⊆ B := fun x hx ↦ mem_closedBall_zero_iff.2 hx.2
  have hAc : IsCompact A := (isCompact_closedBall (0 : E) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) hAB
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hx₀U : x₀ ∈ U := by simp only [U, mem_ofPred_eq, hx₀]; norm_num
  -- for small `t`, `x ↦ x + t • v x` maps `U` onto `√(1 + t²) • U`
  have key : ∀ t, 0 ≤ t → t * C < 1 →
      ∫ x in U, (1 + t • v' x).det ∂μ = √(1 + t ^ 2) ^ n * μ.real U := by
    intro t ht0 htC
    set f : E → E := fun x ↦ x + t • v x
    set s := √(1 + t ^ 2)
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hf' : ∀ x, HasStrictFDerivAt f (1 + t • v' x) x := fun x ↦
      (hasStrictFDerivAt_id x).add ((hv' x).const_smul t)
    have hfc : Continuous f := continuous_id.add (continuous_const.smul (hv.continuous))
    have hnf : ∀ x ∈ A, ‖f x‖ = s * ‖x‖ := by
      intro x hx
      have h1 := horth x hx.1 hx.2
      have h2 := hnorm x hx.1 hx.2
      have e : ‖f x‖ ^ 2 = (s * ‖x‖) ^ 2 := by
        simp only [f]
        rw [norm_add_sq_real, inner_smul_right, h1, norm_smul, Real.norm_of_nonneg ht0, h2,
          mul_pow, mul_pow, hs2]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 e
    have hmem : ∀ x ∈ A, f x ∈ s • U ↔ x ∈ U := by
      intro x hx
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs0.ne']
      simp only [U, mem_ofPred_eq, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, hnf x hx,
        inv_mul_cancel_left₀ hs0.ne']
    have hinj : InjOn f B := by
      intro x hx y hy hxy
      have h1 : x - y = t • (v y - v x) := by
        simp only [f] at hxy
        rw [smul_sub]
        linear_combination (norm := module) hxy
      have h2 : ‖x - y‖ ≤ t * C * ‖x - y‖ := by
        calc ‖x - y‖ = t * ‖v y - v x‖ := by rw [h1, norm_smul, Real.norm_of_nonneg ht0]
          _ ≤ t * (C * ‖y - x‖) := mul_le_mul_of_nonneg_left (hlip x hx y hy) ht0
          _ = t * C * ‖x - y‖ := by rw [norm_sub_rev]; ring
      have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    have htV : ∀ x ∈ B, |t| * ‖v' x‖ < 1 := fun x hx ↦ by
      rw [abs_of_nonneg ht0]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) ht0) htC
    have himage : f '' U = s • U := by
      refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ (hmem x (hUA hx)).2 hx) ?_
      have hopen : IsOpen (f '' U) := by
        refine isOpen_iff_mem_nhds.2 ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx' := hAB (hUA hx)
        rw [← (hf' x).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
          (LinearMap.injective_iff_surjective.1 (injective_one_add_smul (htV x hx'))))]
        exact image_mem_map (hUo.mem_nhds hx)
      have hconn : IsPreconnected (s • U) := by
        rw [← Set.image_smul]
        exact (isPreconnected_annulus (by rw [← Module.finrank_eq_rank]; exact_mod_cast hrank)
          zero_le_one).image _ (continuous_const_smul s).continuousOn
      refine hconn.subset_of_closure_inter_subset hopen
        ⟨f x₀, (hmem x₀ (hUA hx₀U)).2 hx₀U, x₀, hx₀U, rfl⟩ ?_
      rintro y ⟨hy, hyU⟩
      have hcl : IsClosed (f '' A) := (hAc.image hfc).isClosed
      obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono hUA) hcl hy
      exact ⟨x, (hmem x hx).1 hyU, rfl⟩
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ hUo.measurableSet
      (fun x _ ↦ (hf' x).hasFDerivAt.hasFDerivWithinAt) (hinj.mono (hUA.trans hAB))
      (fun _ ↦ (1 : ℝ))
    rw [himage, setIntegral_const, smul_eq_mul, mul_one] at hcv
    have hvol : μ.real (s • U) = s ^ n * μ.real U := by
      rw [measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity), measureReal_def]
    rw [← hvol, hcv]
    refine setIntegral_congr_fun hUo.measurableSet fun x hx ↦ ?_
    rw [smul_eq_mul, mul_one, abs_of_pos (det_one_add_smul_pos ht0 _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x (hAB (hUA hx))) ht0) htC
  -- the integral is a polynomial in `t`, `(1 + t²) ^ (n / 2)` is not
  have hdc : ∀ t : ℝ, Continuous fun x ↦ (1 + t • v' x).det := fun t ↦
    ContinuousLinearMap.continuous_det.comp (continuous_const.add (hv'c.const_smul t))
  have hint : ∀ t : ℝ, IntegrableOn (fun x ↦ (1 + t • v' x).det) U μ := fun t ↦
    ((hdc t).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 2)).mono_set
      (hUA.trans hAB)
  obtain ⟨Q, hQ⟩ := exists_eval_eq_integral_det (μ.restrict U) hint
  have hpos : 0 < μ.real U :=
    ENNReal.toReal_pos (hUo.measure_pos μ ⟨x₀, hx₀U⟩).ne'
      ((measure_mono (hUA.trans hAB)).trans_lt measure_closedBall_lt_top).ne
  refine false_of_eval_eq_sqrt_pow hodd hpos.ne' (ε := 1 / (C + 1)) (by positivity) Q
    fun t ht ↦ ?_
  rw [hQ, key t ht.1]
  have := ht.2
  rw [lt_div_iff₀ (by positivity)] at this
  nlinarith [ht.1]

/-- **Hairy ball theorem**: on the unit sphere of a finite-dimensional real inner product space of
odd dimension, that is, on an even-dimensional sphere, every continuous tangent vector field
vanishes somewhere: if `v` is continuous on the sphere and `⟪x, v x⟫ = 0` there, then `v x = 0`
for some `x` with `‖x‖ = 1`. Milnor's analytic proof, see the module docstring. -/
theorem exists_mem_sphere_eq_zero_of_odd_finrank (hE : Odd (Module.finrank ℝ E)) {v : E → E}
    (hv : ContinuousOn v (sphere (0 : E) 1)) (hvt : ∀ x ∈ sphere (0 : E) 1, ⟪x, v x⟫_ℝ = 0) :
    ∃ x ∈ sphere (0 : E) 1, v x = 0 := by
  classical
  have hpos : 0 < Module.finrank ℝ E := hE.pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq E zero_le_one
  have hx₀S : x₀ ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hx₀
  rcases (Nat.one_le_iff_ne_zero.2 hpos.ne').eq_or_lt with h1 | h1
  · -- in dimension one, tangent vectors are zero
    refine ⟨x₀, hx₀S, ?_⟩
    have hx0 : x₀ ≠ 0 := ne_zero_of_norm_ne_zero (by rw [hx₀]; exact one_ne_zero)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' x₀ hx0).1 h1.symm (v x₀)
    have h := hvt x₀ hx₀S
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hx₀, one_pow, mul_one] at h
    rw [← hc, h, zero_smul]
  by_contra hne
  push Not at hne
  -- a lower bound `m` for `‖v‖` on the sphere
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn ⟨x₀, hx₀S⟩ hv.norm
  set m := ‖v y₀‖
  have hm : 0 < m := norm_pos_iff.2 (hne y₀ hy₀)
  -- a smooth map `w` with `‖w - v‖ < m / 2` on the sphere, from a smooth partition of unity
  have hloc : ∀ x : E, ∃ c : E, ∀ᶠ y in 𝓝 x,
      c ∈ (if y ∈ sphere (0 : E) 1 then ball (v y) (m / 2) else univ) := by
    intro x
    by_cases hx : x ∈ sphere (0 : E) 1
    · refine ⟨v x, ?_⟩
      have h := eventually_nhdsWithin_iff.1
        (Filter.Tendsto.eventually (hv x hx) (ball_mem_nhds (v x) (half_pos hm)))
      filter_upwards [h] with y hy
      split_ifs with hyS
      · exact mem_ball_comm.1 (hy hyS)
      · exact mem_univ _
    · refine ⟨0, ?_⟩
      filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hx] with y hy
      rw [ite_eq_right hy]
      exact mem_univ _
  obtain ⟨w, hw⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, E) (n := 1)
    (t := fun y ↦ if y ∈ sphere (0 : E) 1 then ball (v y) (m / 2) else univ)
    (fun y ↦ by split_ifs; exacts [convex_ball _ _, convex_univ]) hloc
  have hwc : ContDiff ℝ 1 w := contMDiff_iff_contDiff.1 w.contMDiff
  have hwv : ∀ y ∈ sphere (0 : E) 1, ‖w y - v y‖ < m / 2 := fun y hy ↦ by
    have h := hw y
    rw [ite_eq_left hy, mem_ball, dist_eq_norm] at h
    exact h
  -- its tangential part `P` has no zero on the sphere
  set P : E → E := fun y ↦ w y - ⟪y, w y⟫_ℝ • y
  have hP : ∀ y ∈ sphere (0 : E) 1, P y ≠ 0 := by
    intro y hy hPy
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    set d := w y - v y
    have hin : ⟪y, w y⟫_ℝ = ⟪y, d⟫_ℝ := by simp [d, inner_sub_right, hvt y hy]
    have hw' : w y = ⟪y, w y⟫_ℝ • y := sub_eq_zero.1 hPy
    have e : v y = ⟪y, d⟫_ℝ • y - d := by
      rw [← hin, ← hw']
      simp only [d]
      abel
    have h1 : ‖v y‖ ≤ 2 * ‖d‖ := by
      rw [e]
      calc ‖⟪y, d⟫_ℝ • y - d‖ ≤ ‖⟪y, d⟫_ℝ • y‖ + ‖d‖ := norm_sub_le _ _
        _ ≤ ‖d‖ + ‖d‖ := by
          gcongr
          rw [norm_smul, hy1, mul_one, Real.norm_eq_abs]
          simpa [hy1] using abs_real_inner_le_norm y d
        _ = 2 * ‖d‖ := by ring
    have h2 : m ≤ ‖v y‖ := hmin hy
    linarith [hwv y hy]
  -- the normalized tangential part, extended homogeneously, and cut off near `0`
  set N : E → E := fun x ↦ P (‖x‖⁻¹ • x)
  set G : E → E := fun x ↦ ‖x‖ • ‖N x‖⁻¹ • N x
  have hu : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hN : ∀ x : E, x ≠ 0 → N x ≠ 0 := fun x hx ↦ hP _ (hu x hx)
  have hGorth : ∀ x : E, x ≠ 0 → ⟪x, G x⟫_ℝ = 0 := by
    intro x hx
    have hu1 : ‖‖x‖⁻¹ • x‖ = 1 := mem_sphere_zero_iff_norm.1 (hu x hx)
    have h1 : ⟪‖x‖⁻¹ • x, N x⟫_ℝ = 0 := by
      simp only [N, P]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1]
      ring
    rw [real_inner_smul_left, mul_eq_zero] at h1
    have h2 : ⟪x, N x⟫_ℝ = 0 := h1.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hx))
    simp only [G, real_inner_smul_right, h2, mul_zero]
  have hGnorm : ∀ x : E, x ≠ 0 → ‖G x‖ = ‖x‖ := by
    intro x hx
    simp only [G, norm_smul, norm_norm, norm_inv,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hN x hx)), mul_one]
  let φ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set V : E → E := fun x ↦ (1 - φ x) • G x
  have hVG : ∀ x : E, 1 / 2 ≤ ‖x‖ → V x = G x := fun x hx ↦ by
    have : φ x = 0 := φ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
    simp only [V, this, sub_zero, one_smul]
  have hV : ContDiff ℝ 1 V := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : ‖x‖ < 1 / 4
    · have h1 : φ =ᶠ[𝓝 x] 1 := φ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 hx)
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [h1] with y hy
      simp [V, hy]
    · have hx0 : x ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hx
        norm_num at hx
      have hnx : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
      have hux : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖⁻¹ • y) x :=
        (hnx.inv (norm_ne_zero_iff.2 hx0)).smul contDiffAt_id
      have hwu : ContDiffAt ℝ 1 (fun y : E ↦ w (‖y‖⁻¹ • y)) x := hwc.contDiffAt.comp x hux
      have hNx : ContDiffAt ℝ 1 N x := hwu.sub ((hux.inner ℝ hwu).smul hux)
      have hG : ContDiffAt ℝ 1 G x :=
        hnx.smul (((hNx.norm ℝ (hN x hx0)).inv (norm_ne_zero_iff.2 (hN x hx0))).smul hNx)
      exact (contDiffAt_const.sub φ.contDiff.contDiffAt).smul hG
  refine false_of_contDiff_of_inner_eq_zero h1 hE hV (fun x hx _ ↦ ?_) (fun x hx _ ↦ ?_)
  · have hx0 : x ≠ 0 := ne_zero_of_norm_ne_zero (by linarith)
    rw [hVG x (by linarith)]
    exact hGorth x hx0
  · have hx0 : x ≠ 0 := ne_zero_of_norm_ne_zero (by linarith)
    rw [hVG x (by linarith)]
    exact hGnorm x hx0

/-- The hairy ball theorem for the sphere `S²ᵐ` of `ℝ²ᵐ⁺¹`. -/
theorem exists_mem_sphere_eq_zero_euclideanSpace {m : ℕ}
    {v : EuclideanSpace ℝ (Fin (2 * m + 1)) → EuclideanSpace ℝ (Fin (2 * m + 1))}
    (hv : ContinuousOn v (sphere 0 1))
    (hvt : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1, ⟪x, v x⟫_ℝ = 0) :
    ∃ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1, v x = 0 :=
  exists_mem_sphere_eq_zero_of_odd_finrank
    (by rw [finrank_euclideanSpace_fin]; exact odd_two_mul_add_one m) hv hvt

/-- A continuous self-map of an even-dimensional sphere has a fixed point or maps some point to its
antipode: otherwise the tangential part of `g`, `x ↦ g x - ⟪x, g x⟫ x`, has no zero. -/
theorem exists_mem_sphere_eq_or_eq_neg_of_odd_finrank (hE : Odd (Module.finrank ℝ E))
    {g : E → E} (hg : ContinuousOn g (sphere (0 : E) 1))
    (hgS : MapsTo g (sphere (0 : E) 1) (sphere (0 : E) 1)) :
    ∃ x ∈ sphere (0 : E) 1, g x = x ∨ g x = -x := by
  obtain ⟨x, hx, h0⟩ := exists_mem_sphere_eq_zero_of_odd_finrank hE
    (v := fun y ↦ g y - ⟪y, g y⟫_ℝ • y)
    (hg.sub ((continuousOn_id.inner hg).smul continuousOn_id)) fun y hy ↦ by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.1 hy]
      ring
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hg1 : ‖g x‖ = 1 := mem_sphere_zero_iff_norm.1 (hgS hx)
  have e : g x = ⟪x, g x⟫_ℝ • x := sub_eq_zero.1 h0
  have hc : |⟪x, g x⟫_ℝ| = 1 := by
    have h := congrArg norm e
    rwa [norm_smul, hx1, mul_one, hg1, Real.norm_eq_abs, eq_comm] at h
  refine ⟨x, hx, ?_⟩
  rcases (abs_eq zero_le_one).1 hc with h | h
  · left
    rw [e, h, one_smul]
  · right
    rw [e, h, neg_one_smul]

end Sphere

end ConvexAnalysis
