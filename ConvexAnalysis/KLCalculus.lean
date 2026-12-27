/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.KLExponent
public import ConvexAnalysis.LimitingCalculus

/-!
# Calculus of Kurdyka–Łojasiewicz exponents

Rules that give the Kurdyka–Łojasiewicz (KL) exponent of a function built from functions with known
exponents, after [LiPong2018]: minima of finitely many functions, separable sums, and compositions
with a `C¹` map whose derivative is surjective. The rules keep track of the constant, since the
convergence rates of `KLRates.lean` depend on it. For convex functions, an error bound
`dist (x, argmin f) ≤ φ (f x - min f)` gives the KL inequality
[Bolte et al., Theorem 5][BolteNguyenPeypouquetSuter2017].

## Main statements

* `ConvexAnalysis.HasKLExponentAtWith.iInf`, `ConvexAnalysis.HasKLExponentAt.iInf`,
  `ConvexAnalysis.HasKLExponent.iInf`: **minima of finitely many functions**
  [Li–Pong, Theorem 3.1, Corollary 3.1][LiPong2018]; in finite dimension, for `θ ≥ 0`,
  `ConvexAnalysis.HasKLExponent.iInf_of_nonneg` needs no subgradients of the functions.
* `ConvexAnalysis.HasKLExponentAt.sum_piLp`: **separable sums**
  [Li–Pong, Theorem 3.3][LiPong2018]; the constant is unchanged for `θ ≤ 1 / 2`
  (`ConvexAnalysis.HasKLExponentAtWith.sum_piLp_of_le_half`) and grows by the factor
  `m ^ (θ - 1 / 2)` for `m` terms and `θ ≥ 1 / 2`
  (`ConvexAnalysis.HasKLExponentAtWith.sum_piLp_of_half_le`). For two blocks on `WithLp 2 (H × K)`
  see `ConvexAnalysis.HasKLExponentAt.add_prod`.
* `ConvexAnalysis.HasKLExponentAt.comp`: **compositions** with a map whose derivative is surjective
  [Li–Pong, Theorem 3.2][LiPong2018]; for affine maps with the exact constant
  `ConvexAnalysis.HasKLExponentAtWith.comp_add_const`.
* `ConvexAnalysis.ConvexFun.hasKLPropertyAt_of_errorBound`: **a convex function with an error bound
  has the KL property** [Bolte et al., Theorem 5 (ii)][BolteNguyenPeypouquetSuter2017]. The form for
  exponents is `ConvexAnalysis.ConvexFun.hasKLExponentAtWith_of_errorBound`, the global form
  `ConvexAnalysis.HasSubgradientAt.le_deriv_mul_norm_of_errorBound`.
* `ConvexAnalysis.exists_errorBound_moderate_near_zero_and_deriv_mul_norm_lt`: in the global form of
  that result the condition on `φ` is needed for all values of `f`, not only for small ones.

## Implementation notes

The proofs use Fréchet subgradients only (`ConvexAnalysis.hasKLExponentAtWith_iff_frechet`): for
them the rules hold without lower semicontinuity (`LimitingCalculus.lean`), which is then needed
only at the point `z`, to keep the inactive functions of a minimum, and the terms of a sum, from
falling below their values at `z`. [LiPong2018] assumes for minima and sums also that functions are
continuous on the domain of their subdifferential. That hypothesis is not needed; for minima this is
already so in PaperLib (`google-deepmind/formal-papers`), `hasSubdiffLojasiewiczAt_erealFinsetInf`
in `PolyhedralQuadraticKL.lean`. Nothing is adapted from it.

The moderate behaviour of `φ`, `c φ s ≤ s φ' s`, is required on the interval `(0, η)` of the error
bound. [BolteNguyenPeypouquetSuter2017] states the local result in this way (Theorem 5) and in the
global result (Corollary 6 (ii)) requires it on `(0, r₀)` without introducing `r₀`. The converse
direction of both, from the KL inequality to an error bound, is not formalized: it uses the
subgradient flow.

Not formalized: the exponents of Moreau envelopes [Li–Pong, Theorem 3.4][LiPong2018], from a
Lagrangian relaxation [Li–Pong, Theorem 3.5][LiPong2018], of the potential functions with a
quadratic coupling [Li–Pong, Theorem 3.6][LiPong2018], of partly smooth functions
[Li–Pong, Theorem 3.7][LiPong2018], and of functions with a Luo–Tseng error bound
[Li–Pong, Theorem 4.1][LiPong2018]. PaperLib has the first and the third (`MoreauKL.lean`,
`PointwiseMinKL.lean`). For separable sums it has only the case of an added power `|w| ^ q` of a
real variable (`SeparableKL.lean`). optlib, ReasBook and Mathlib have no calculus of exponents.

## References

* [G. Li, T. K. Pong, *Calculus of the exponent of Kurdyka–Łojasiewicz inequality and its
  applications to linear convergence of first-order methods*][LiPong2018], Found. Comput. Math. 18
  (2018), 1199–1232; results are cited with the numbers of arXiv:1602.02915v6.
* [J. Bolte, T. P. Nguyen, J. Peypouquet, B. W. Suter, *From error bounds to the complexity of
  first-order descent methods for convex functions*][BolteNguyenPeypouquetSuter2017], Math. Program.
  165 (2017), 471–507; results are cited with the numbers of arXiv:1510.08234v3.

## Tags

Kurdyka–Łojasiewicz exponent, KL calculus, error bound, moderate behaviour, separable sum, pointwise
minimum
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {z : H}
  {θ c c' : ℝ}

/-! ### Error bounds -/

/-- **From an error bound to the KL inequality at one point**: let `f ≤ m` on `S`, `f x > m` and
`dist (x, S) ≤ p`. If `c p ≤ (f x - m) d`, then `d ‖u‖ ≥ c` for every subgradient `u` of `f` at `x`.
With `p = φ (f x - m)` and `d = φ' (f x - m)` the condition is `c φ s ≤ s φ' s` at `s = f x - m`: it
is needed only at the values that occur. The global statement for functions `φ` is
`ConvexAnalysis.HasSubgradientAt.le_deriv_mul_norm_of_errorBound`. -/
theorem HasSubgradientAt.le_mul_norm_of_infDist_le {S : Set H} {m c d p : ℝ} {x u : H}
    (hu : HasSubgradientAt f u x) (hS : S.Nonempty) (hm : ∀ y ∈ S, f y ≤ m)
    (hx : (m : EReal) < f x) (hc : 0 ≤ c) (hp : infDist x S ≤ p)
    (hd : c * p ≤ ((f x).toReal - m) * d) : c ≤ d * ‖u‖ := by
  have h1 := hu.sub_le_infDist_mul_norm hS hm
  obtain ⟨t, ht⟩ := hu.exists_coe
  have hs : 0 < (f x).toReal - m := by
    rw [ht, EReal.coe_lt_coe_iff] at hx
    rw [ht, EReal.toReal_coe]
    linarith
  refine le_of_mul_le_mul_left ?_ hs
  calc ((f x).toReal - m) * c ≤ (p * ‖u‖) * c := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg u))
    _ = c * p * ‖u‖ := by ring
    _ ≤ ((f x).toReal - m) * d * ‖u‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg u)
    _ = _ := by ring

/-- **A global error bound with a moderate function gives a global KL inequality**, corrected form
of [Bolte et al., Corollary 6 (ii)][BolteNguyenPeypouquetSuter2017]: let `[f ≤ m]` be nonempty, for
example `m = min f`, and `dist (x, [f ≤ m]) ≤ φ (f x - m)` for all `x` with `m < f x < ⊤`. If
`c φ s ≤ s φ' s` for **all** `s > 0`, then `φ' (f x - m) ‖u‖ ≥ c` for all `x` with `f x > m` and all
subgradients `u` of `f` at `x`. The reference has `m = 0`, a proper, convex, lower semicontinuous
`f` and a desingularizing function `φ`, none of which is needed, and asks for the condition on `φ`
only for `s` in an interval `(0, r₀)` with an unspecified `r₀`; that is not enough for a fixed `r₀`
(`ConvexAnalysis.exists_errorBound_moderate_near_zero_and_deriv_mul_norm_lt`). -/
theorem HasSubgradientAt.le_deriv_mul_norm_of_errorBound {φ : ℝ → ℝ} {m c : ℝ} (hc : 0 ≤ c)
    (hm : ∃ y, f y ≤ m) (hφ : ∀ s > 0, c * φ s ≤ s * deriv φ s)
    (h : ∀ x, (m : EReal) < f x → f x < ⊤ → infDist x {y | f y ≤ m} ≤ φ ((f x).toReal - m))
    {x u : H} (hx : (m : EReal) < f x) (hu : HasSubgradientAt f u x) :
    c ≤ deriv φ ((f x).toReal - m) * ‖u‖ := by
  obtain ⟨t, ht⟩ := hu.exists_coe
  refine hu.le_mul_norm_of_infDist_le (S := {y | f y ≤ m}) hm (fun y hy ↦ hy) hx hc
    (h x hx (ht ▸ EReal.coe_lt_top t)) (hφ _ ?_)
  rw [ht, EReal.coe_lt_coe_iff] at hx
  rw [ht, EReal.toReal_coe]
  linarith

/-- **An error bound with a moderate function gives the KL property**
[Bolte et al., Theorem 5 (ii)][BolteNguyenPeypouquetSuter2017]: if `f` is convex and
`dist (x, [f ≤ f z]) ≤ φ (f x - f z)` near `z` where `f z < f x < f z + η`, for a desingularizing
function `φ` on `[0, η)` with `c φ s ≤ s φ' s` for some `c > 0`, then `f` has the KL property at
`z`, with the desingularizing function `φ / c`. The reference has `z` a minimizer and `f` proper and
lower semicontinuous; here `z ∈ dom ∂f` suffices. -/
theorem ConvexFun.hasKLPropertyAt_of_errorBound (hf : ConvexFun f)
    (hz : (limitingSubdifferential f z).Nonempty) {η : ℝ} {φ : ℝ → ℝ} (hη : 0 < η)
    (hφ : IsDesingularizing η φ) (hc : 0 < c) (hmod : ∀ s ∈ Ioo 0 η, c * φ s ≤ s * deriv φ s)
    (h : ∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) →
      infDist x {y | f y ≤ f z} ≤ φ ((f x).toReal - (f z).toReal)) :
    HasKLPropertyAt f z := by
  have hφc : IsDesingularizing η fun s ↦ c⁻¹ * φ s := by
    have h0 : ∀ s, deriv (fun s ↦ c⁻¹ * φ s) s = c⁻¹ * deriv φ s := fun s ↦
      deriv_const_mul_field _
    exact ⟨by simp [hφ.map_zero], hφ.continuousOn.const_mul _,
      by simpa only [smul_eq_mul] using hφ.concaveOn.smul (inv_nonneg.2 hc.le),
      hφ.contDiffOn.const_smul c⁻¹, fun s hs ↦ by
        rw [h0]; exact mul_pos (inv_pos.2 hc) (hφ.deriv_pos s hs)⟩
  refine ⟨hz, η, hη, _, hφc, ?_⟩
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
  filter_upwards [h] with x hx h1 h2 u hu
  rw [hf.limitingSubdifferential_eq, mem_subdifferential] at hu
  obtain ⟨t, ht, hrt, htη⟩ := exists_coe_of_lt_of_lt (hr ▸ h1) (by rw [hr] at h2; exact_mod_cast h2)
  have hs : (f x).toReal - r ∈ Ioo 0 η := by rw [ht, EReal.toReal_coe]; constructor <;> linarith
  have h3 := hu.le_mul_norm_of_infDist_le (S := {y | f y ≤ f z}) (m := r) ⟨z, le_refl (f z)⟩
    (fun y hy ↦ hr ▸ hy) (hr ▸ h1) hc.le (hx h1 h2) (d := deriv φ ((f x).toReal - r))
    (by rw [hr, EReal.toReal_coe]; exact hmod _ hs)
  rw [hr, EReal.toReal_coe, deriv_const_mul_field, mul_assoc, ← div_eq_inv_mul, one_le_div hc]
  exact h3

/-- **Moderate behaviour near `0` is not enough for a global KL inequality**, compare
[Bolte et al., Corollary 6 (ii)][BolteNguyenPeypouquetSuter2017]. There are a convex
`f : ℝ → ℝ` with minimum `f 0 = 0` and a `φ` that is desingularizing on every `[0, η)`, with
`s φ' s ≥ φ s / 2` for `0 < s < 1` and `dist (x, argmin f) ≤ φ (f x)` for all `x`, such that
`φ' (f x) ‖u‖ < 1 / 2` for some `x` with `f x > 0` and a subgradient `u` of `f` at `x`. Here
`f x = max (10 |x|) (100 |x| - 90)`, `φ s = s / 100 + 2 (1 - exp (-s))` and `x = 9 / 10`. So in the
reference, where the range `(0, r₀)` of the condition `s φ' s ≥ c φ s` is not specified, it has to
be `(0, ∞)`, or at least contain the values of `f`; with that reading the statement is
`ConvexAnalysis.HasSubgradientAt.le_deriv_mul_norm_of_errorBound`. -/
theorem exists_errorBound_moderate_near_zero_and_deriv_mul_norm_lt :
    ∃ (f : ℝ → ℝ) (φ : ℝ → ℝ), ConvexOn ℝ univ f ∧ IsMinOn f univ 0 ∧ f 0 = 0 ∧
      (∀ η, IsDesingularizing η φ) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, 1 / 2 * φ s ≤ s * deriv φ s) ∧
      (∀ x, infDist x {y | f y ≤ 0} ≤ φ (f x)) ∧
      ∃ x u, 0 < f x ∧ HasSubgradientAt (fun y ↦ (f y : EReal)) u x ∧
        deriv φ (f x) * ‖u‖ < 1 / 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s / 100 + 2 * (1 - Real.exp (-s)))
      (1 / 100 + 2 * Real.exp (-s)) s := fun s ↦ by
    have h1 := ((hasDerivAt_neg s).exp.const_sub 1).const_mul 2
    exact (((hasDerivAt_id s).div_const 100).add h1).congr_deriv (by ring)
  have hderiv : deriv (fun s : ℝ ↦ s / 100 + 2 * (1 - Real.exp (-s))) =
      fun s ↦ 1 / 100 + 2 * Real.exp (-s) := funext fun s ↦ (hd s).deriv
  have hcd : ContDiff ℝ 1 fun s : ℝ ↦ s / 100 + 2 * (1 - Real.exp (-s)) := by fun_prop
  refine ⟨fun x ↦ max (10 * |x|) (100 * |x| - 90),
    fun s ↦ s / 100 + 2 * (1 - Real.exp (-s)), ?_, ?_, by simp, fun η ↦ ?_, ?_, fun x ↦ ?_,
    9 / 10, 10, ?_, ?_, ?_⟩
  · have h1 : ConvexOn ℝ univ fun x : ℝ ↦ |x| :=
      (convexOn_norm convex_univ).congr fun x _ ↦ Real.norm_eq_abs x
    exact (h1.smul (by norm_num : (0 : ℝ) ≤ 10)).sup
      ((h1.smul (by norm_num : (0 : ℝ) ≤ 100)).add_const (-90))
  · intro x _
    simp
  · refine ⟨by simp, hcd.continuous.continuousOn, ?_, hcd.contDiffOn, fun s _ ↦ ?_⟩
    · refine (AntitoneOn.concaveOn_of_deriv convex_univ hcd.continuous.continuousOn
        (hcd.differentiable one_ne_zero).differentiableOn ?_).subset (subset_univ _)
        (convex_Ico 0 η)
      rw [hderiv]
      intro a _ b _ hab
      have := Real.exp_le_exp.2 (neg_le_neg hab)
      simp only
      linarith
    · rw [hderiv]
      positivity
  · rintro s ⟨h0, h1⟩
    rw [hderiv]
    have h2 := Real.exp_bound' h0.le h1.le (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ] at h2
    have h3 : 1 - Real.exp (-s) ≤ 2 * s * Real.exp (-s) := by
      have h4 : Real.exp s ≤ 1 + 2 * s := by nlinarith
      have h5 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-s)]
    simp only
    linarith
  · have h1 : infDist x {y : ℝ | max (10 * |y|) (100 * |y| - 90) ≤ 0} ≤ |x| := by
      simpa using infDist_le_dist_of_mem (x := x)
        (show (0 : ℝ) ∈ {y : ℝ | max (10 * |y|) (100 * |y| - 90) ≤ 0} by simp)
    refine h1.trans ?_
    set s := max (10 * |x|) (100 * |x| - 90)
    have h2 : 10 * |x| ≤ s := le_max_left _ _
    have h3 : 100 * |x| - 90 ≤ s := le_max_right _ _
    have hs : 0 ≤ s := le_trans (by positivity) h2
    have h4 : (1 + s) * Real.exp (-s) ≤ 1 := by
      have h5 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-s), Real.add_one_le_exp s]
    simp only
    rcases le_total s 1 with h5 | h5
    · nlinarith [Real.exp_pos (-s)]
    · nlinarith [Real.exp_pos (-s)]
  · norm_num [abs_of_pos]
  · rw [hasSubgradientAt_coe_iff]
    intro y
    have h1 : 10 * |y| ≤ max (10 * |y|) (100 * |y| - 90) := le_max_left _ _
    have h2 := le_abs_self y
    have h3 : max (10 * |(9 / 10 : ℝ)|) (100 * |(9 / 10 : ℝ)| - 90) = 9 := by
      norm_num [abs_of_pos]
    simp only [h3, RCLike.inner_apply, conj_trivial]
    linarith
  · have h3 : max (10 * |(9 / 10 : ℝ)|) (100 * |(9 / 10 : ℝ)| - 90) = 9 := by
      norm_num [abs_of_pos]
    simp only [h3, hderiv]
    have h4 : (50 : ℝ) < Real.exp 9 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 9) (by norm_num)
      linarith
    have h5 : Real.exp (-9) < 1 / 50 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h4
    norm_num
    linarith
/-! ### Minima of finitely many functions -/

section Min

variable {ι : Type*} [Finite ι] {F : ι → H → EReal}

/-- The rule for minima in terms of the inequality for Fréchet subgradients of the functions that
attain the minimum. These need not be subdifferentiable at `z`. -/
private theorem HasKLExponentAtWith.iInf_aux
    (hz : (limitingSubdifferential (fun x ↦ ⨅ i, F i x) z).Nonempty) (hc : 0 < c)
    (hlsc : ∀ i, LowerSemicontinuousAt (F i) z)
    (h : ∀ i, F i z = ⨅ j, F j z → ∃ η : ℝ, 0 < η ∧ ∀ᶠ x in 𝓝 z, F i z < F i x →
      F i x < F i z + (η : ℝ) → ∀ u, HasFrechetSubgradientAt (F i) u x →
        ((F i x).toReal - (F i z).toReal) ^ θ ≤ c * ‖u‖) :
    HasKLExponentAtWith c (fun x ↦ ⨅ i, F i x) z θ := by
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
  -- one `η i` for every index: the inequality for the active ones, a gap for the others
  have key : ∀ i, ∃ η > 0, ∀ᶠ x in 𝓝 z, ((r : ℝ) : EReal) < F i x → F i x < (r : EReal) + (η : ℝ) →
      ∀ u, HasFrechetSubgradientAt (F i) u x → ((F i x).toReal - r) ^ θ ≤ c * ‖u‖ := fun i ↦ by
    by_cases hi : F i z = ⨅ j, F j z
    · obtain ⟨η, hη, h1⟩ := h i hi
      rw [hi, hr, EReal.toReal_coe] at h1
      exact ⟨η, hη, h1⟩
    · have h1 : ((r : ℝ) : EReal) < F i z := hr ▸ lt_of_le_of_ne (iInf_le _ i) (Ne.symm hi)
      obtain ⟨m, h2, h3⟩ := EReal.lt_iff_exists_real_btwn.1 h1
      rw [EReal.coe_lt_coe_iff] at h2
      refine ⟨m - r, by linarith, (hlsc i m h3).mono fun x hx _ h4 ↦ ?_⟩
      rw [← EReal.coe_add, add_sub_cancel] at h4
      exact absurd h4 hx.not_gt
  choose η hη hev using key
  obtain ⟨i₀, -⟩ := exists_eq_iInf_of_lt_top (F := F) (x := z) (hr ▸ EReal.coe_lt_top r)
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i₁, hi₁⟩ := Finite.exists_min η
  refine hasKLExponentAtWith_iff_frechet.2 ⟨hz, hc, η i₁, hη i₁, ?_⟩
  filter_upwards [eventually_all.2 hev] with x hx h1 h2 u hu
  obtain ⟨i, hi⟩ := exists_eq_iInf_of_lt_top hu.mem_effectiveDomain
  rw [hr, EReal.toReal_coe]
  rw [hr, ← hi] at h1
  rw [hr, ← hi] at h2
  rw [← hi]
  exact hx i h1 (h2.trans_le (by gcongr; exact_mod_cast hi₁ i)) u (hu.of_iInf hi)

/-- **The KL exponent of a minimum of finitely many functions** [Li–Pong, Theorem 3.1][LiPong2018]:
if the functions that attain the minimum at `z` have the exponent `θ` there with the constant `c`,
so has the minimum, if it is subdifferentiable at `z`. The functions have to be lower semicontinuous
at `z` only; the reference assumes in addition that the minimum is continuous on the domain of its
subdifferential. -/
theorem HasKLExponentAtWith.iInf (hz : (limitingSubdifferential (fun x ↦ ⨅ i, F i x) z).Nonempty)
    (hlsc : ∀ i, LowerSemicontinuousAt (F i) z)
    (h : ∀ i, F i z = ⨅ j, F j z → HasKLExponentAtWith c (F i) z θ) :
    HasKLExponentAtWith c (fun x ↦ ⨅ i, F i x) z θ := by
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
  obtain ⟨i, hi⟩ := exists_eq_iInf_of_lt_top (F := F) (x := z) (hr ▸ EReal.coe_lt_top r)
  exact .iInf_aux hz (h i hi).pos hlsc fun i hi ↦ (hasKLExponentAtWith_iff_frechet.1 (h i hi)).2.2

/-- **The KL exponent of a minimum of finitely many functions**
[Li–Pong, Theorem 3.1][LiPong2018], without the constant:
`ConvexAnalysis.HasKLExponentAtWith.iInf`. -/
theorem HasKLExponentAt.iInf (hz : (limitingSubdifferential (fun x ↦ ⨅ i, F i x) z).Nonempty)
    (hlsc : ∀ i, LowerSemicontinuousAt (F i) z)
    (h : ∀ i, F i z = ⨅ j, F j z → HasKLExponentAt (F i) z θ) :
    HasKLExponentAt (fun x ↦ ⨅ i, F i x) z θ := by
  have : ∀ i, ∃ c, F i z = ⨅ j, F j z → HasKLExponentAtWith c (F i) z θ := fun i ↦ by
    by_cases hi : F i z = ⨅ j, F j z
    · obtain ⟨c, hc⟩ := h i hi
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose c hc using this
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨max C 1, HasKLExponentAtWith.iInf hz hlsc fun i hi ↦
    (hc i hi).mono_const ((hC (mem_range_self i)).trans (le_max_left _ _))⟩

/-- **A minimum of finitely many lower semicontinuous functions with the KL exponent `θ` has the
exponent `θ`** [Li–Pong, Corollary 3.1][LiPong2018], if every `f i` is subdifferentiable where it is
finite, as in the reference. -/
theorem HasKLExponent.iInf (hlsc : ∀ i, LowerSemicontinuous (F i))
    (hdom : ∀ i, ∀ x, ⊥ < F i x → F i x < ⊤ → (limitingSubdifferential (F i) x).Nonempty)
    (h : ∀ i, HasKLExponent (F i) θ) : HasKLExponent (fun x ↦ ⨅ i, F i x) θ := by
  intro x hx
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hx.choose_spec
  refine HasKLExponentAt.iInf hx (fun i ↦ hlsc i x) fun i hi ↦ h i x (hdom i x ?_ ?_)
  · rw [hi, hr]; exact EReal.bot_lt_coe r
  · rw [hi, hr]; exact EReal.coe_lt_top r

/-- At a point `z` where `f` is finite but has no limiting subgradient, the KL inequality with an
exponent `θ ≥ 0` and any constant `c > 0` holds for Fréchet subgradients near `z`, in finite
dimension: a bounded sequence of subgradients at points `x k → z` with `f (x k) → f z` would have a
cluster point in `∂_L f z`. -/
theorem exists_eventually_rpow_le_of_limitingSubdifferential_eq_empty [ProperSpace H] {r : ℝ}
    (hr : f z = r) (hz : limitingSubdifferential f z = ∅) (hc : 0 < c) (hθ : 0 ≤ θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) →
      ∀ u, HasFrechetSubgradientAt f u x → ((f x).toReal - (f z).toReal) ^ θ ≤ c * ‖u‖ := by
  by_contra! h0
  have h1 : ∀ k : ℕ, ∃ x u, dist x z < 1 / (k + 1) ∧ f z < f x ∧
      f x < f z + ((1 / (k + 1) : ℝ) : EReal) ∧ HasFrechetSubgradientAt f u x ∧
      c * ‖u‖ < ((f x).toReal - (f z).toReal) ^ θ := fun k ↦ by
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    have := h0 _ hk
    obtain ⟨x, ⟨h2, h3, u, hu, h4⟩, h5⟩ := (this.and_eventually (ball_mem_nhds z hk)).exists
    exact ⟨x, u, h5, h2, h3, hu, h4⟩
  choose x u hxz hlt hlt' hu hle using h1
  choose a ha using fun k ↦ (hu k).exists_coe
  simp only [ha, hr, EReal.toReal_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt hlt' hle
  have hub : ∀ k, u k ∈ closedBall (0 : H) c⁻¹ := fun k ↦ by
    have hk : (1 : ℝ) / (k + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
      (by positivity)
    have h2 : (a k - r) ^ θ ≤ 1 := Real.rpow_le_one (sub_pos.2 (hlt k)).le
      (by linarith [hlt' k]) hθ
    rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀ hc, mul_comm]
    exact (hle k).le.trans h2
  obtain ⟨v, -, σ, hσ, hv⟩ := (isCompact_closedBall (0 : H) c⁻¹).tendsto_subseq hub
  have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hx : Tendsto x atTop (𝓝 z) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hxz k).le) h2)
  have hfa : Tendsto a atTop (𝓝 r) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using h2.const_add r) (fun k ↦ (hlt k).le) fun k ↦ (hlt' k).le
  have : v ∈ limitingSubdifferential f z := mem_limitingSubdifferential_of_tendsto_of_eq_coe hr
    (hx.comp hσ.tendsto_atTop) (by
      simpa only [Function.comp_def, ha] using
        EReal.tendsto_coe.2 (hfa.comp hσ.tendsto_atTop)) hv
    (Eventually.of_forall fun k ↦ (hu (σ k)).mem_limitingSubdifferential)
  rw [hz] at this
  exact this

/-- **A minimum of finitely many lower semicontinuous functions with the KL exponent `θ ≥ 0` has the
exponent `θ`**, in finite dimension, variant of [Li–Pong, Corollary 3.1][LiPong2018]: here the
functions need not be subdifferentiable where they are finite. Compare
`ConvexAnalysis.HasKLExponent.iInf`, which has no condition on the dimension or on `θ`. -/
theorem HasKLExponent.iInf_of_nonneg [ProperSpace H] (hlsc : ∀ i, LowerSemicontinuous (F i))
    (hθ : 0 ≤ θ) (h : ∀ i, HasKLExponent (F i) θ) :
    HasKLExponent (fun x ↦ ⨅ i, F i x) θ := by
  intro x hx
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hx.choose_spec
  have : ∀ i, ∃ c, (limitingSubdifferential (F i) x).Nonempty →
      HasKLExponentAtWith c (F i) x θ := fun i ↦ by
    by_cases hi : (limitingSubdifferential (F i) x).Nonempty
    · obtain ⟨c, hc⟩ := h i x hi
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose c hc using this
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max C 1, .iInf_aux hx (by positivity) (fun i ↦ hlsc i x) fun i hi ↦ ?_⟩
  by_cases hne : (limitingSubdifferential (F i) x).Nonempty
  · exact (hasKLExponentAtWith_iff_frechet.1 ((hc i hne).mono_const
      ((hC (mem_range_self i)).trans (le_max_left _ _)))).2.2
  · exact exists_eventually_rpow_le_of_limitingSubdifferential_eq_empty (hi.trans hr)
      (not_nonempty_iff_eq_empty.1 hne) (by positivity) hθ

end Min

/-! ### Separable sums -/

section Sum

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {f : ∀ i, E i → EReal} {z : PiLp 2 E}

/-- If `s ≤ ∑ i, s i` with `s > 0` and `s i ^ θ ≤ c a i` for the positive `s i`, then
`s ^ θ ≤ C c √(∑ i, a i ^ 2)` for a constant `C` with `(∑ i, t i) ^ (2 θ) ≤ C² ∑ i, t i ^ (2 θ)` for
positive terms. -/
private theorem rpow_le_of_le_sum {s C : ℝ} {t a : ι → ℝ} (hs : 0 < s) (hst : s ≤ ∑ i, t i)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (ht : ∀ i, 0 < t i → t i ^ θ ≤ c * a i)
    (hsum : ∀ S : Finset ι, S.Nonempty → (∀ i ∈ S, 0 < t i) →
      (∑ i ∈ S, t i) ^ (2 * θ) ≤ C ^ 2 * ∑ i ∈ S, t i ^ (2 * θ)) :
    s ^ θ ≤ C * c * √(∑ i, a i ^ 2) := by
  classical
  set S := Finset.univ.filter fun i ↦ 0 < t i
  have h1 : s ≤ ∑ i ∈ S, t i := by
    refine hst.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not _ fun i ↦ 0 < t i]
    have : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬0 < t i), t i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ not_lt.1 (Finset.mem_filter.1 hi).2
    linarith
  have hpos : ∀ i ∈ S, 0 < t i := fun i hi ↦ (Finset.mem_filter.1 hi).2
  have hne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at h1
    linarith
  have e : ∀ {b : ℝ}, 0 ≤ b → b ^ (2 * θ) = (b ^ θ) ^ 2 := fun hb ↦ by
    rw [mul_comm, Real.rpow_mul hb, Real.rpow_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (s ^ θ) ^ 2 = s ^ (2 * θ) := (e hs.le).symm
    _ ≤ (∑ i ∈ S, t i) ^ (2 * θ) := Real.rpow_le_rpow hs.le h1 (by positivity)
    _ ≤ C ^ 2 * ∑ i ∈ S, t i ^ (2 * θ) := hsum S hne hpos
    _ ≤ C ^ 2 * ∑ i ∈ S, (c * a i) ^ 2 := by
        gcongr with i hi
        rw [e (hpos i hi).le]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (hpos i hi).le _) (ht i (hpos i hi)) 2
    _ ≤ C ^ 2 * ∑ i, (c * a i) ^ 2 := by
        gcongr
        exact Finset.subset_univ S
    _ = (C * c * √(∑ i, a i ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), mul_pow]
        simp only [mul_pow, ← Finset.mul_sum]
        ring

/-- The rule for separable sums, with the constant `C` of the power inequality as a parameter. -/
private theorem HasKLExponentAtWith.sum_piLp_aux {C : ℝ}
    (hlsc : ∀ i, LowerSemicontinuousAt (f i) (z i)) (hc : 0 < c) (hC : 0 < C) (hθ : 0 ≤ θ)
    (h : ∀ i, HasKLExponentAtWith c (f i) (z i) θ)
    (hsum : ∀ t : ι → ℝ, ∀ S : Finset ι, S.Nonempty → (∀ i ∈ S, 0 < t i) →
      (∑ i ∈ S, t i) ^ (2 * θ) ≤ C ^ 2 * ∑ i ∈ S, t i ^ (2 * θ)) :
    HasKLExponentAtWith (C * c) (fun x : PiLp 2 E ↦ ∑ i, f i (x i)) z θ := by
  classical
  choose u₀ hu₀ using fun i ↦ (h i).nonempty
  choose r hr using fun i ↦ exists_coe_of_mem_limitingSubdifferential (hu₀ i)
  choose η hη hev using fun i ↦ (hasKLExponentAtWith_iff_frechet.1 (h i)).2.2
  have hsumz : ∑ i, f i (z i) = ((∑ i, r i : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    simp only [hr]
  -- a common `δ`, small enough that every term stays below `r i + η i`
  obtain ⟨δ₀, hδ₀, hδη⟩ : ∃ δ > 0, ∀ i, δ ≤ η i := by
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min η
      exact ⟨η i, hη i, hi⟩
  set δ := δ₀ / (Fintype.card ι + 1) with hδdef
  have hN : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have hδ : 0 < δ := div_pos hδ₀ hN
  have hδN : δ * (Fintype.card ι + 1) = δ₀ := div_mul_cancel₀ _ hN.ne'
  refine hasKLExponentAtWith_iff_frechet.2 ⟨⟨WithLp.toLp 2 u₀,
    mem_limitingSubdifferential_sum_piLp fun i ↦ hu₀ i⟩, mul_pos hC hc, δ, hδ, ?_⟩
  have hproj : ∀ i, Tendsto (fun x : PiLp 2 E ↦ x i) (𝓝 z) (𝓝 (z i)) := fun i ↦
    (PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.tendsto z
  have h1 : ∀ i, ∀ᶠ x : PiLp 2 E in 𝓝 z, ((r i - δ : ℝ) : EReal) < f i (x i) := fun i ↦
    (hproj i).eventually (hlsc i _ (show ((r i - δ : ℝ) : EReal) < f i (z i) by
      rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith)))
  filter_upwards [eventually_all.2 fun i ↦ (hproj i).eventually (hev i), eventually_all.2 h1]
    with x hx hxl h2 h3 u hu
  rw [hasFrechetSubgradientAt_sum_piLp_iff] at hu
  choose a ha using fun i ↦ (hu i).exists_coe
  have hsumx : ∑ i, f i (x i) = ((∑ i, a i : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    simp only [ha]
  simp only [ha, EReal.coe_lt_coe_iff] at hxl
  rw [hsumx, hsumz] at h2 h3 ⊢
  rw [EReal.coe_lt_coe_iff] at h2
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h3
  rw [EReal.toReal_coe, EReal.toReal_coe, PiLp.norm_eq_of_L2]
  have hlt : ∀ i, a i < r i + η i := fun i ↦ by
    have h4 : ∑ j ∈ Finset.univ.erase i, (r j - δ) ≤ ∑ j ∈ Finset.univ.erase i, a j :=
      Finset.sum_le_sum fun j _ ↦ (hxl j).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h4
    have h5 : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Finset.card_le_univ _
    rw [← Finset.add_sum_erase _ a (Finset.mem_univ i),
      ← Finset.add_sum_erase _ r (Finset.mem_univ i)] at h3
    nlinarith [hδη i]
  refine rpow_le_of_le_sum (t := fun i ↦ a i - r i) (sub_pos.2 h2)
    (by rw [Finset.sum_sub_distrib]) hc.le hC.le hθ (fun i hi ↦ ?_) (hsum _)
  have := hx i (by rw [ha, hr]; exact EReal.coe_lt_coe_iff.2 (by linarith))
    (by rw [ha, hr, ← EReal.coe_add]; exact EReal.coe_lt_coe_iff.2 (hlt i)) (u i) (hu i)
  rwa [ha, hr, EReal.toReal_coe, EReal.toReal_coe] at this

/-- **The KL exponent of a separable sum** `x ↦ ∑ i, f i (x i)` for `0 ≤ θ ≤ 1 / 2`, with the same
constant, variant of [Li–Pong, Theorem 3.3][LiPong2018]: if every `f i` has the exponent `θ` with
the constant `c` at `z i`, so has the sum at `z`. The reference has no constant and `θ > 0`; the
terms have to be lower semicontinuous at `z i` only. -/
theorem HasKLExponentAtWith.sum_piLp_of_le_half
    (hlsc : ∀ i, LowerSemicontinuousAt (f i) (z i)) (hc : 0 < c) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 2)
    (h : ∀ i, HasKLExponentAtWith c (f i) (z i) θ) :
    HasKLExponentAtWith c (fun x : PiLp 2 E ↦ ∑ i, f i (x i)) z θ := by
  have := HasKLExponentAtWith.sum_piLp_aux hlsc hc one_pos hθ h fun t S hS ht ↦ by
    rcases hθ.eq_or_lt with rfl | h0
    · have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      simpa using this
    · rw [one_pow, one_mul]
      exact Real.rpow_sum_le_sum_rpow S (fun i hi ↦ (ht i hi).le) (by positivity) (by linarith)
  rwa [one_mul] at this

/-- **The KL exponent of a separable sum** of `m` terms for `θ ≥ 1 / 2`, with a constant that grows
by the factor `m ^ (θ - 1 / 2)`, variant of [Li–Pong, Theorem 3.3][LiPong2018]. Compare
`ConvexAnalysis.HasKLExponentAtWith.sum_piLp_of_le_half`. -/
theorem HasKLExponentAtWith.sum_piLp_of_half_le [Nonempty ι]
    (hlsc : ∀ i, LowerSemicontinuousAt (f i) (z i)) (hθ : 1 / 2 ≤ θ)
    (h : ∀ i, HasKLExponentAtWith c (f i) (z i) θ) :
    HasKLExponentAtWith ((Fintype.card ι : ℝ) ^ (θ - 1 / 2) * c)
      (fun x : PiLp 2 E ↦ ∑ i, f i (x i)) z θ := by
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine HasKLExponentAtWith.sum_piLp_aux hlsc (h (Classical.arbitrary ι)).pos
    (Real.rpow_pos_of_pos hι _) (by linarith) h fun t S hS ht ↦ ?_
  refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S (by linarith)
    fun i hi ↦ (ht i hi).le).trans ?_
  have e : ((Fintype.card ι : ℝ) ^ (θ - 1 / 2)) ^ 2 = (Fintype.card ι : ℝ) ^ (2 * θ - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hι.le]
    congr 1
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
    (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ht i hi).le _)
  exact_mod_cast Finset.card_le_univ S

/-- **The KL exponent of a separable sum** `x ↦ ∑ i, f i (x i)` [Li–Pong, Theorem 3.3][LiPong2018]:
if every `f i` has the exponent `θ ≥ 0` at `z i`, so has the sum at `z`. If `f i` has the exponent
`θ i`, take the largest one (`ConvexAnalysis.HasKLExponentAt.mono`), as in the reference. There the
terms are lower semicontinuous and continuous on the domain of their subdifferential, with
`θ i ∈ (0, 1)`; here lower semicontinuity at `z i` suffices. -/
theorem HasKLExponentAt.sum_piLp (hlsc : ∀ i, LowerSemicontinuousAt (f i) (z i)) (hθ : 0 ≤ θ)
    (h : ∀ i, HasKLExponentAt (f i) (z i) θ) :
    HasKLExponentAt (fun x : PiLp 2 E ↦ ∑ i, f i (x i)) z θ := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  have h' : ∀ i, HasKLExponentAtWith (max C 1) (f i) (z i) θ := fun i ↦
    (hc i).mono_const ((hC (mem_range_self i)).trans (le_max_left _ _))
  rcases le_total θ (1 / 2) with h1 | h1
  · exact ⟨_, .sum_piLp_of_le_half hlsc (by positivity) hθ h1 h'⟩
  · cases isEmpty_or_nonempty ι
    · exact ⟨_, .sum_piLp_aux (C := 1) hlsc one_pos one_pos hθ (fun i ↦ isEmptyElim i)
        fun _ S hS ↦ isEmptyElim hS.choose⟩
    · exact ⟨_, .sum_piLp_of_half_le hlsc h1 h'⟩

/-- **A separable sum of lower semicontinuous functions with the KL exponent `θ ≥ 0` has the
exponent `θ`** [Li–Pong, Theorem 3.3][LiPong2018]. -/
theorem HasKLExponent.sum_piLp (hlsc : ∀ i, LowerSemicontinuous (f i)) (hθ : 0 ≤ θ)
    (h : ∀ i, HasKLExponent (f i) θ) :
    HasKLExponent (fun x : PiLp 2 E ↦ ∑ i, f i (x i)) θ := fun x ⟨u, hu⟩ ↦
  .sum_piLp (fun i ↦ hlsc i (x i)) hθ fun i ↦
    h i (x i) ⟨u i, (mem_limitingSubdifferential_sum_piLp_iff fun i ↦ hlsc i (x i)).1 hu i⟩

/-- **The KL exponent of a separable sum of two functions** `(x, y) ↦ f x + g y` on the Hilbert
product `WithLp 2 (H × K)`, on which `PALM.lean` works, special case of
[Li–Pong, Theorem 3.3][LiPong2018] (two blocks). For the constants see the sums over `PiLp 2 E`,
`ConvexAnalysis.HasKLExponentAtWith.sum_piLp_of_le_half`. -/
theorem HasKLExponentAt.add_prod {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {g : K → EReal} {f : H → EReal} {z : WithLp 2 (H × K)} (hf : LowerSemicontinuousAt f z.fst)
    (hg : LowerSemicontinuousAt g z.snd) (hθ : 0 ≤ θ) (h₁ : HasKLExponentAt f z.fst θ)
    (h₂ : HasKLExponentAt g z.snd θ) :
    HasKLExponentAt (fun w : WithLp 2 (H × K) ↦ f w.fst + g w.snd) z θ := by
  obtain ⟨c₁, h₁⟩ := h₁
  obtain ⟨c₂, h₂⟩ := h₂
  have hc := h₁.pos.trans_le (le_max_left c₁ c₂)
  obtain ⟨⟨u₁, hu₁⟩, -, η₁, hη₁, hev₁⟩ :=
    hasKLExponentAtWith_iff_frechet.1 (h₁.mono_const (le_max_left c₁ c₂))
  obtain ⟨⟨u₂, hu₂⟩, -, η₂, hη₂, hev₂⟩ :=
    hasKLExponentAtWith_iff_frechet.1 (h₂.mono_const (le_max_right c₁ c₂))
  obtain ⟨r₁, hr₁⟩ := exists_coe_of_mem_limitingSubdifferential hu₁
  obtain ⟨r₂, hr₂⟩ := exists_coe_of_mem_limitingSubdifferential hu₂
  set δ := min η₁ η₂ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ₁ : 2 * δ ≤ η₁ := by rw [hδ]; linarith [min_le_left η₁ η₂]
  have hδ₂ : 2 * δ ≤ η₂ := by rw [hδ]; linarith [min_le_right η₁ η₂]
  have hfst : Tendsto (fun w : WithLp 2 (H × K) ↦ w.fst) (𝓝 z) (𝓝 z.fst) :=
    (WithLp.fstL 2 ℝ H K).continuous.tendsto z
  have hsnd : Tendsto (fun w : WithLp 2 (H × K) ↦ w.snd) (𝓝 z) (𝓝 z.snd) :=
    (WithLp.sndL 2 ℝ H K).continuous.tendsto z
  refine ⟨2 ^ θ * max c₁ c₂, hasKLExponentAtWith_iff_frechet.2 ⟨⟨WithLp.toLp 2 (u₁, u₂),
    mem_limitingSubdifferential_prod hu₁ hu₂⟩, by positivity, δ, hδ0, ?_⟩⟩
  filter_upwards [hfst.eventually hev₁, hsnd.eventually hev₂,
    hfst.eventually (hf _ (show ((r₁ - δ : ℝ) : EReal) < f z.fst by
      rw [hr₁]; exact EReal.coe_lt_coe_iff.2 (by linarith))),
    hsnd.eventually (hg _ (show ((r₂ - δ : ℝ) : EReal) < g z.snd by
      rw [hr₂]; exact EReal.coe_lt_coe_iff.2 (by linarith)))]
    with w hw₁ hw₂ hl₁ hl₂ h3 h4 u hu
  rw [hasFrechetSubgradientAt_prod_iff] at hu
  obtain ⟨a₁, ha₁⟩ := hu.1.exists_coe
  obtain ⟨a₂, ha₂⟩ := hu.2.exists_coe
  rw [ha₁, gt_iff_lt, EReal.coe_lt_coe_iff] at hl₁
  rw [ha₂, gt_iff_lt, EReal.coe_lt_coe_iff] at hl₂
  simp only [ha₁, ha₂, hr₁, hr₂, ← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.toReal_coe]
    at h3 h4 hw₁ hw₂ ⊢
  have key := rpow_le_of_le_sum (θ := θ) (c := max c₁ c₂) (C := 2 ^ θ) (s := a₁ + a₂ - (r₁ + r₂))
    (t := ![a₁ - r₁, a₂ - r₂]) (a := ![‖u.fst‖, ‖u.snd‖]) (by linarith)
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
    hc.le (by positivity) hθ (by
      intro i
      fin_cases i
      · exact fun h ↦ hw₁ (sub_pos.1 h) (by linarith) _ hu.1
      · exact fun h ↦ hw₂ (sub_pos.1 h) (by linarith) _ hu.2) fun S hS ht ↦ ?_
  · rwa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← WithLp.prod_norm_eq_of_L2] at key
  · obtain ⟨i, hi, hmax⟩ := S.exists_max_image (![a₁ - r₁, a₂ - r₂] : Fin 2 → ℝ) hS
    have h5 : ∑ j ∈ S, ![a₁ - r₁, a₂ - r₂] j ≤ 2 * ![a₁ - r₁, a₂ - r₂] i := by
      refine (Finset.sum_le_card_nsmul S _ _ hmax).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      · exact (ht i hi).le
      · exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin 2)
    calc (∑ j ∈ S, ![a₁ - r₁, a₂ - r₂] j) ^ (2 * θ)
        ≤ (2 * ![a₁ - r₁, a₂ - r₂] i) ^ (2 * θ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun j hj ↦ (ht j hj).le) h5 (by positivity)
      _ = (2 ^ θ) ^ 2 * ![a₁ - r₁, a₂ - r₂] i ^ (2 * θ) := by
          rw [Real.mul_rpow two_pos.le (ht i hi).le, mul_comm 2 θ, Real.rpow_mul two_pos.le,
            Real.rpow_two]
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun j ↦ ![a₁ - r₁, a₂ - r₂] j ^ (2 * θ))
            (fun j hj ↦ Real.rpow_nonneg (ht j hj).le _) hi

end Sum

/-! ### Compositions -/

section Comp

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace H]
  [CompleteSpace K] {g : K → EReal} {F : H → K}

/-- The rule for compositions, with the condition on the constant `c'` that the proof uses. -/
private theorem HasKLExponentAtWith.comp_aux (h : HasKLExponentAtWith c g (F z) θ)
    (hF : ContDiffAt ℝ 1 F z)
    {R : K →L[ℝ] H} (hR : fderiv ℝ F z ∘L R = ContinuousLinearMap.id ℝ K) (hc0 : 0 < c')
    (h1 : ∀ᶠ x in 𝓝 z, 0 < 1 - ‖R‖ * ‖fderiv ℝ F x - fderiv ℝ F z‖ ∧
      c * ‖R‖ ≤ c' * (1 - ‖R‖ * ‖fderiv ℝ F x - fderiv ℝ F z‖)) :
    HasKLExponentAtWith c' (g ∘ F) z θ := by
  have hs : Function.Surjective (fderiv ℝ F z) := fun k ↦ ⟨R k, congr($hR k)⟩
  obtain ⟨hz, hcpos, η, hη, hev⟩ := hasKLExponentAtWith_iff_frechet.1 h
  have hD : ContinuousAt (fderiv ℝ F) z := hF.continuousAt_fderiv one_ne_zero
  refine hasKLExponentAtWith_iff_frechet.2 ⟨?_, hc0, η, hη, ?_⟩
  · rw [limitingSubdifferential_comp_of_surjective hF hs]
    exact hz.image _
  filter_upwards [hF.continuousAt.eventually hev, h1, hF.eventually (by simp),
    eventually_surjective_of_continuousAt hD hs] with x hx ⟨ht0, h2⟩ h3 h4 h5 h6 u hu
  have hu' : u ∈ frechetSubdifferential (g ∘ F) x := hu
  rw [frechetSubdifferential_comp_of_surjective (h3.hasStrictFDerivAt_fderiv one_ne_zero) h4] at hu'
  obtain ⟨v, hv, rfl⟩ := hu'
  refine (hx h5 h6 v hv).trans ?_
  set D := fderiv ℝ F x
  set t := 1 - ‖R‖ * ‖D - fderiv ℝ F z‖ with ht
  replace ht0 : 0 < t := ht0
  -- `v = R† D† v - R† (D - F' z)† v`
  have e : v = (R†) ((D†) v) - (R†) (((D - fderiv ℝ F z)†) v) := by
    have : (R†) (((fderiv ℝ F z)†) v) = v := by
      have := congrArg (fun A : K →L[ℝ] K ↦ (A†) v) hR
      simpa [ContinuousLinearMap.adjoint_comp] using this
    rw [← map_sub, map_sub (ContinuousLinearMap.adjoint)]
    simp [this]
  have h7 : ‖v‖ ≤ ‖R‖ * ‖(D†) v‖ + ‖R‖ * (‖D - fderiv ℝ F z‖ * ‖v‖) := by
    calc ‖v‖ = ‖(R†) ((D†) v) - (R†) (((D - fderiv ℝ F z)†) v)‖ := by rw [← e]
      _ ≤ ‖(R†) ((D†) v)‖ + ‖(R†) (((D - fderiv ℝ F z)†) v)‖ := norm_sub_le _ _
      _ ≤ _ := by
        have h8 : ∀ w, ‖(R†) w‖ ≤ ‖R‖ * ‖w‖ := fun w ↦ by
          simpa using (R†).le_opNorm w
        refine add_le_add (h8 _) ((h8 _).trans ?_)
        gcongr
        simpa only [LinearIsometryEquiv.norm_map] using ((D - fderiv ℝ F z)†).le_opNorm v
  have h9 : t * ‖v‖ ≤ ‖R‖ * ‖(D†) v‖ := by rw [ht]; linarith
  refine le_of_mul_le_mul_left ?_ ht0
  calc t * (c * ‖v‖) = c * (t * ‖v‖) := by ring
    _ ≤ c * (‖R‖ * ‖(D†) v‖) := by gcongr
    _ = c * ‖R‖ * ‖(D†) v‖ := by ring
    _ ≤ c' * t * ‖(D†) v‖ := by gcongr
    _ = _ := by ring

/-- **The KL exponent of a composition** `g ∘ F` with a constant: if `g` has the exponent `θ` with
the constant `c` at `F z`, `F` is `C¹` at `z` and `R` is a bounded right inverse of `F' z`, then
`g ∘ F` has the exponent `θ` at `z` with every constant larger than `c ‖R‖`. The smallest `‖R‖` is
`1 / σ` for the smallest singular value `σ` of `F' z`. See `ConvexAnalysis.HasKLExponentAt.comp`. -/
theorem HasKLExponentAtWith.comp (h : HasKLExponentAtWith c g (F z) θ) (hF : ContDiffAt ℝ 1 F z)
    {R : K →L[ℝ] H} (hR : fderiv ℝ F z ∘L R = ContinuousLinearMap.id ℝ K) (hc : c * ‖R‖ < c') :
    HasKLExponentAtWith c' (g ∘ F) z θ := by
  have hD : ContinuousAt (fderiv ℝ F) z := hF.continuousAt_fderiv one_ne_zero
  have h0 : ContinuousAt (fun x ↦ 1 - ‖R‖ * ‖fderiv ℝ F x - fderiv ℝ F z‖) z :=
    continuousAt_const.sub (continuousAt_const.mul (hD.sub continuousAt_const).norm)
  refine h.comp_aux hF hR ((mul_nonneg h.pos.le (norm_nonneg R)).trans_lt hc)
    ((h0.eventually (lt_mem_nhds (by simp))).and
      (((continuousAt_const (y := c')).mul h0).eventually (lt_mem_nhds (by simpa using hc)) |>.mono
        fun _ h ↦ le_of_lt h))

/-- **The KL exponent of a composition with an affine map** `x ↦ A x + v`, with the exact constant,
variant of [Li–Pong, Theorem 3.2][LiPong2018]: if `g` has the exponent `θ` with the constant `c` at
`A z + v` and `R ≠ 0` is a bounded right inverse of `A`, then `x ↦ g (A x + v)` has the exponent `θ`
at `z` with the constant `c ‖R‖`. For a translation or a surjective isometry this is `c`. Only for
`K = 0` is `R = 0`. -/
theorem HasKLExponentAtWith.comp_add_const {A : H →L[ℝ] K} {v : K}
    (h : HasKLExponentAtWith c g (A z + v) θ) {R : K →L[ℝ] H}
    (hR : A ∘L R = ContinuousLinearMap.id ℝ K) (hR0 : R ≠ 0) :
    HasKLExponentAtWith (c * ‖R‖) (fun x ↦ g (A x + v)) z θ := by
  have hd : ∀ x, fderiv ℝ (fun x ↦ A x + v) x = A := fun x ↦
    (A.hasFDerivAt.add_const v).fderiv
  refine HasKLExponentAtWith.comp_aux (F := fun x ↦ A x + v) h (by fun_prop) (by rwa [hd])
    (mul_pos h.pos (norm_pos_iff.2 hR0)) (Eventually.of_forall fun x ↦ ?_)
  simp [hd]

/-- **The KL exponent of a composition** [Li–Pong, Theorem 3.2][LiPong2018]: if `g` has the exponent
`θ` at `F z`, `F` is `C¹` at `z` and `F' z` is surjective, then `g ∘ F` has the exponent `θ` at `z`.
The spaces may be infinite-dimensional Hilbert spaces, and `g` need not be lower semicontinuous. -/
theorem HasKLExponentAt.comp (h : HasKLExponentAt g (F z) θ) (hF : ContDiffAt ℝ 1 F z)
    (hs : Function.Surjective (fderiv ℝ F z)) : HasKLExponentAt (g ∘ F) z θ := by
  obtain ⟨c, h⟩ := h
  obtain ⟨R, hR⟩ := exists_rightInverse_of_surjective hs
  exact ⟨_, h.comp hF hR (lt_add_one _)⟩

/-- **The KL exponent of a composition** `g ∘ F` on the whole space, for `C¹` maps `F` with a
surjective derivative everywhere [Li–Pong, Theorem 3.2][LiPong2018]; for example, `F` affine and
surjective. -/
theorem HasKLExponent.comp (h : HasKLExponent g θ) (hF : ContDiff ℝ 1 F)
    (hs : ∀ x, Function.Surjective (fderiv ℝ F x)) : HasKLExponent (g ∘ F) θ := fun x hx ↦ by
  rw [limitingSubdifferential_comp_of_surjective hF.contDiffAt (hs x)] at hx
  exact (h _ hx.of_image).comp hF.contDiffAt (hs x)

end Comp

end ConvexAnalysis
