/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Subgradient
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Cutting plane schemes

A subgradient `g` of a convex function `f` at a test point `x` cuts off the half-space
`{z | ⟪g, x - z⟫ < 0}`, on which `f` is larger than at `x`. Cutting plane schemes for the
minimization of `f` on a bounded convex set `Q ⊆ ℝⁿ` keep a set that contains the remaining part of
`Q`, and their rate follows from the volumes of these sets. This file has the general theory of
[Nesterov, Section 3.2.8][Nesterov]; the ellipsoid method is in `ConvexAnalysis.EllipsoidMethod`.

## Main definitions

* `ConvexAnalysis.cutDistance g x c`: Nesterov's `v_f(c; x) = ⟪g, x - c⟫ / ‖g‖`.
* `ConvexAnalysis.growthModulus f c t`: Nesterov's `ω_f(c; t)`, the supremum of `f y - f c` over the
  ball of radius `t` around `c`.
* `ConvexAnalysis.localizationSet Q X G J`: the points of `Q` that the cuts `i ∈ J` keep.
* `ConvexAnalysis.IsCuttingPlaneRun f Q A y g`: runs of the general cutting plane scheme (3.2.52).

## Main statements

* `ConvexAnalysis.sub_le_growthModulus`, `ConvexAnalysis.sub_le_mul_max_cutDistance`:
  **[Nesterov, Lemma 3.2.1][Nesterov]**, `f x - f c ≤ ω_f(c; v_f(c; x))`, and its form for Lipschitz
  functions; `ConvexAnalysis.closedBall_subset_iff_le_cutDistance`: the geometric meaning of `v_f`.
* `ConvexAnalysis.exists_cutDistance_le`: **[Nesterov, Theorem 3.2.9][Nesterov]**,
  `min v_f(c; X i) ≤ D (vol S / vol Q)^(1/n)` for a set `S` that contains the localization set.
* `ConvexAnalysis.exists_sub_le_of_localizationSet_subset`: **the accuracy of the best test point**,
  `min f (X i) - f c ≤ V (vol S / vol Q)^(1/n)` for convex `f` with `f w - f c ≤ V` on `Q`;
  `ConvexAnalysis.exists_sub_le_of_forall_mem_closedBall`: with `V = M D`, for `f` that satisfies a
  Lipschitz condition only near `c`.
* `ConvexAnalysis.exists_sub_le_mul_rpow_of_measure_le`: the rate `V θ^(k/n)` of the best of `k`
  test points, if every cut keeps at most the fraction `θ` of the volume; with `θ = 1 - 1/e` this is
  [Nesterov, Theorem 3.2.10][Nesterov] on the method of centers of gravity, up to Grünbaum's
  theorem.
* `ConvexAnalysis.IsCuttingPlaneRun.localizationSet_subset`: **[Nesterov, Lemma 3.2.5][Nesterov]**;
  `ConvexAnalysis.IsCuttingPlaneRun.exists_cutDistance_le`,
  `ConvexAnalysis.IsCuttingPlaneRun.exists_mem_of_measure_lt`:
  **[Nesterov, Corollary 3.2.4][Nesterov]**; `ConvexAnalysis.IsCuttingPlaneRun.exists_sub_le`: the
  resulting rate `V (vol (A k) / vol Q)^(1/n)` for the best feasible test point.

## Implementation notes

* The comparison point `c` is any point of `Q`; no minimizer needs to exist. The main bounds use the
  variation `V` of `f` on `Q` and no Lipschitz condition. For `f` that is `M`-Lipschitz on
  `Q ⊆ B(c, D)` one may take `V = M D`, the constant of the book, which assumes the Lipschitz
  condition on `B(c, D)`. The proof (a cut removes a point of the copy of `Q` shrunken towards `c`)
  is well known; it is not the one of the book, whose proof through `v_f` gives the bound with a
  Lipschitz condition near `c` only.
* `Q` need not be closed, and the sets `A k` need not be convex or measurable; the bounds on `A k`
  ask for finite volume.
* The localization set is indexed by a finite set of indices, so that the feasible test points of a
  run need not be renumbered as a subsequence. Nesterov's `i(k)` is the number of
  `ConvexAnalysis.feasibleIndices Q y k`, the feasible indices below `k`.
* Nesterov's `S_k` and `E_k` are determined by the first `k` test points, but his `v_k*` and `f*_k`
  are minima over `k + 1` points. Our bounds are for the first `k` test points, for which one has to
  assume that there is one (in `Q`).
* Grünbaum's theorem [Nesterov, Lemma 3.2.6][Nesterov], which the book cites without proof, is left
  out: its proof uses the Brunn–Minkowski inequality, which Mathlib does not have yet (December
  2026; open pull request #44928). The fraction `θ` is a parameter instead. ReasBook proves the
  theorem (`centerOfGravityCut_volumeRatio_le_one_sub_inv_e`, branch `book/optimization-lean432`)
  and with it the rate of the method of centers of gravity [Nesterov, Theorem 3.2.10][Nesterov].
* Mathlib has nothing on cutting plane schemes, centers of gravity of convex bodies or localization
  sets, in master or in open pull requests (December 2026). The cuts of
  `ConvexAnalysis.ConcaveCuttingPlanes` are of another kind (concavity cuts for concave
  minimization).

## References

* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Sections
  3.2.2 and 3.2.8.
* [S. Bubeck, *Convex Optimization: Algorithms and Complexity*][Bubeck2015], Foundations and Trends
  in Machine Learning 8, 2015, Section 2.1.
* [A. Nemirovski, *Information-Based Complexity of Convex Programming*][Nemirovski1995], lecture
  notes, Section 2.2.

## Tags

cutting plane, localization set, center of gravity, separation oracle, volume, nonsmooth
optimization
-/

@[expose] public section

open Set Metric Finset MeasureTheory
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {Q : Set E}
  {c g x : E} {M D : ℝ}

/-! ### The quality of a test point -/

/-- Nesterov's `v_f(c; x) = ⟪g, x - c⟫ / ‖g‖` [Nesterov, (3.2.10)][Nesterov] for a subgradient `g`
at the test point `x`: if it is nonnegative and `g ≠ 0`, the distance from `c` to the cutting
hyperplane `{z | ⟪g, x - z⟫ = 0}`. It is `0` for `g = 0`, as in the book. -/
noncomputable def cutDistance (g x c : E) : ℝ := ⟪g, x - c⟫_ℝ / ‖g‖

/-- `v_f(c; x) = 0` for a vanishing subgradient. -/
@[simp]
theorem cutDistance_zero (x c : E) : cutDistance 0 x c = 0 := by simp [cutDistance]

/-- `v_f(c; x) ≤ ‖x - c‖`, by the Cauchy–Schwarz inequality. -/
theorem cutDistance_le_norm_sub (g x c : E) : cutDistance g x c ≤ ‖x - c‖ :=
  div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _)
    ((real_inner_le_norm _ _).trans_eq (mul_comm _ _))

/-- The ball of radius `r ≤ v_f(c; x)` around `c` lies in the half-space
`{z | 0 ≤ ⟪g, x - z⟫}` that the cut at `x` keeps. -/
theorem closedBall_subset_of_le_cutDistance {r : ℝ} (hr : r ≤ cutDistance g x c) :
    closedBall c r ⊆ {z | 0 ≤ ⟪g, x - z⟫_ℝ} := fun z hz ↦ by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have h1 := (le_div_iff₀ (norm_pos_iff.2 hg)).1 hr
  have h2 : ⟪g, z - c⟫_ℝ ≤ ‖g‖ * r :=
    (real_inner_le_norm _ _).trans (by gcongr; exact mem_closedBall_iff_norm.1 hz)
  have h3 : ⟪g, x - z⟫_ℝ = ⟪g, x - c⟫_ℝ - ⟪g, z - c⟫_ℝ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  rw [mem_ofPred_eq, h3]
  linarith

/-- **`v_f(c; x)` is the radius of the largest ball around `c` in the kept half-space**, if
`g ≠ 0` (the remark after [Nesterov, Definition 3.2.1][Nesterov], for one cut). -/
theorem closedBall_subset_iff_le_cutDistance (hg : g ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    closedBall c r ⊆ {z | 0 ≤ ⟪g, x - z⟫_ℝ} ↔ r ≤ cutDistance g x c := by
  refine ⟨fun h ↦ ?_, closedBall_subset_of_le_cutDistance⟩
  have hg' := norm_pos_iff.2 hg
  have h1 := @h (c + (r / ‖g‖) • g) (by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hg'.ne'])
  rw [mem_ofPred_eq, ← sub_sub, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h1
  rw [cutDistance, le_div_iff₀ hg']
  have : r / ‖g‖ * ‖g‖ ^ 2 = r * ‖g‖ := by field_simp
  linarith

/-- The geometric core of [Nesterov, Lemma 3.2.1][Nesterov]: at distance `max (v_f(c; x)) 0` from
`c` there is a point `y` with `f x ≤ f y`, the projection of `c` onto the cutting hyperplane if
`v_f(c; x) ≥ 0` and `c` itself otherwise. -/
theorem exists_norm_sub_eq_and_le (hg : HasSubgradientAt (fun z ↦ (f z : EReal)) g x) (c : E) :
    ∃ y, ‖y - c‖ = max (cutDistance g x c) 0 ∧ f x ≤ f y := by
  rw [hasSubgradientAt_coe_iff] at hg
  rcases le_or_gt (cutDistance g x c) 0 with hv | hv
  · refine ⟨c, by simp [hv], ?_⟩
    have h1 := hg c
    have h2 : ⟪g, x - c⟫_ℝ ≤ 0 := by
      rcases eq_or_ne g 0 with rfl | h0
      · simp
      · simpa using (div_le_iff₀ (norm_pos_iff.2 h0)).1 hv
    have h3 : ⟪c - x, g⟫_ℝ = -⟪g, x - c⟫_ℝ := by rw [real_inner_comm, ← inner_neg_right, neg_sub]
    linarith
  · have h0 : g ≠ 0 := by rintro rfl; simp at hv
    have hg' := norm_pos_iff.2 h0
    refine ⟨c + (cutDistance g x c / ‖g‖) • g, ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hg'.ne', max_eq_left hv.le]
    · have h1 := hg (c + (cutDistance g x c / ‖g‖) • g)
      have h2 : ⟪c + (cutDistance g x c / ‖g‖) • g - x, g⟫_ℝ = 0 := by
        rw [real_inner_comm, add_sub_right_comm, inner_add_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, ← neg_sub x c, inner_neg_right, cutDistance]
        field_simp
        ring
      linarith

/-- Nesterov's `ω_f(c; t)`, the largest growth of `f` on the ball of radius `t` around `c`
[Nesterov, Section 3.2.2][Nesterov], with value `0` for `t ≤ 0`. The supremum is taken in `EReal`,
so that no boundedness is needed; for `t ≥ 0` in finite dimension and continuous `f` it is the
book's maximum. -/
noncomputable def growthModulus (f : E → ℝ) (c : E) (t : ℝ) : EReal :=
  ⨆ y ∈ closedBall c (max t 0), ((f y - f c : ℝ) : EReal)

omit [InnerProductSpace ℝ E] in
/-- `ω_f(c; ·)` is nondecreasing. -/
theorem growthModulus_mono (f : E → ℝ) (c : E) : Monotone (growthModulus f c) := fun _ _ h ↦
  biSup_mono fun _ hy ↦ closedBall_subset_closedBall (max_le_max_right 0 h) hy

omit [InnerProductSpace ℝ E] in
/-- `ω_f(c; t) = 0` for `t ≤ 0`. -/
theorem growthModulus_of_nonpos (f : E → ℝ) (c : E) {t : ℝ} (ht : t ≤ 0) :
    growthModulus f c t = 0 := by
  simp [growthModulus, ht]

/-- **[Nesterov, Lemma 3.2.1][Nesterov]**: `f x - f c ≤ ω_f(c; v_f(c; x))`; with `t` in place of
`v_f(c; x) ≤ t`, it gives also [Nesterov, Lemma 3.2.2][Nesterov], where `t` is the smallest of the
values `v_f(c; x i)`. Convexity of `f` enters only through the subgradient at `x`. -/
theorem sub_le_growthModulus (hg : HasSubgradientAt (fun z ↦ (f z : EReal)) g x) {t : ℝ}
    (ht : cutDistance g x c ≤ t) : ((f x - f c : ℝ) : EReal) ≤ growthModulus f c t := by
  obtain ⟨y, hy, hxy⟩ := exists_norm_sub_eq_and_le hg c
  exact (EReal.coe_le_coe_iff.2 (sub_le_sub_right hxy _)).trans
    (le_biSup (fun y ↦ ((f y - f c : ℝ) : EReal))
      (mem_closedBall_iff_norm.2 (hy.trans_le (max_le_max_right 0 ht))))

/-- **[Nesterov, Lemma 3.2.1][Nesterov]** for Lipschitz functions:
`f x - f c ≤ M (v_f(c; x))₊` if `v_f(c; x) ≤ D` and `f y - f c ≤ M ‖y - c‖` on the ball of radius
`D` around `c`. The point `x` itself need not lie in the ball. -/
theorem sub_le_mul_max_cutDistance (hg : HasSubgradientAt (fun z ↦ (f z : EReal)) g x)
    (hD : 0 ≤ D) (hM : ∀ y ∈ closedBall c D, f y - f c ≤ M * ‖y - c‖)
    (hv : cutDistance g x c ≤ D) : f x - f c ≤ M * max (cutDistance g x c) 0 := by
  obtain ⟨y, hy, hxy⟩ := exists_norm_sub_eq_and_le hg c
  rw [← hy]
  exact (sub_le_sub_right hxy _).trans
    (hM y (mem_closedBall_iff_norm.2 (hy.trans_le (max_le hv hD))))

/-! ### Localization sets -/

section Localization

variable {ι : Type*} {X G : ι → E} {J : Finset ι}

/-- The **localization set** of the test points `X i`, `i ∈ J`, with subgradients `G i`: the points
of `Q` that no cut removes. The set `S_k` of [Nesterov, Definition 3.2.1][Nesterov] is the one for
the indices `0, …, k`, the set `S_k(X)` of [Nesterov, Section 3.2.8][Nesterov] the one for
`0, …, k - 1`. -/
def localizationSet (Q : Set E) (X G : ι → E) (J : Finset ι) : Set E :=
  {z ∈ Q | ∀ i ∈ J, 0 ≤ ⟪G i, X i - z⟫_ℝ}

/-- The localization set is a part of `Q`. -/
theorem localizationSet_subset : localizationSet Q X G J ⊆ Q := fun _ h ↦ h.1

/-- The localization set of no test points is `Q`. -/
@[simp]
theorem localizationSet_empty : localizationSet Q X G ∅ = Q := by
  simp [localizationSet]

/-- A point of `Q` at which `f` is at most as large as at all test points, for example a minimizer
of `f` on `Q`, lies in the localization set (after [Nesterov, (3.2.9)][Nesterov]). -/
theorem mem_localizationSet (hg : ∀ i ∈ J, HasSubgradientAt (fun z ↦ (f z : EReal)) (G i) (X i))
    (hc : c ∈ Q) (hle : ∀ i ∈ J, f c ≤ f (X i)) : c ∈ localizationSet Q X G J := by
  refine ⟨hc, fun i hi ↦ ?_⟩
  have h := hasSubgradientAt_coe_iff.1 (hg i hi) c
  have h3 : ⟪c - X i, G i⟫_ℝ = -⟪G i, X i - c⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  linarith [hle i hi]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- The volume argument: if `S` contains the image of `Q` under the homothety with center `c` and
ratio `a ∈ [0, 1]`, then `a ≤ (vol S / vol Q)^(1/n)`. No measurability is needed. -/
theorem le_rpow_measureReal_div (hμ : μ Q ≠ 0) (hμ' : μ Q ≠ ⊤) {S : Set E} (hSμ : μ S ≠ ⊤) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hS : ∀ w ∈ Q, c + a • (w - c) ∈ S) :
    a ≤ (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  have hQ0 : 0 < μ.real Q := ENNReal.toReal_pos hμ hμ'
  have h1 : AffineMap.homothety c a '' Q ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    simpa [AffineMap.homothety_apply, add_comm] using hS w hw
  have h2 := ENNReal.toReal_mono hSμ (measure_mono (μ := μ) h1)
  rw [Measure.addHaar_image_homothety, abs_of_nonneg (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h2
  have h3 : a ^ Module.finrank ℝ E ≤ μ.real S / μ.real Q := (le_div_iff₀ hQ0).2 h2
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn | hn
  · simpa [hn] using ha1
  · rw [one_div]
    calc a = (a ^ Module.finrank ℝ E) ^ ((Module.finrank ℝ E : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast ha0 hn.ne').symm
      _ ≤ _ := by gcongr

/-- If `a ∈ [0, 1]` is larger than `(vol S / vol Q)^(1/n)`, where `S` contains the localization set
of the test points `X i`, then a cut removes a point `c + a (w - c)`, `w ∈ Q`, of the shrunken copy
of `Q`, so that `f (X i) < f (c + a (w - c))` for some `i ∈ J`. Convexity of `f` is not needed. -/
theorem exists_lt_of_rpow_measureReal_div_lt (hQ : Convex ℝ Q) (hc : c ∈ Q) (hμ : μ Q ≠ 0)
    (hμ' : μ Q ≠ ⊤) (hG : ∀ i ∈ J, HasSubgradientAt (fun z ↦ (f z : EReal)) (G i) (X i))
    {S : Set E} (hS : localizationSet Q X G J ⊆ S) (hSμ : μ S ≠ ⊤) {a : ℝ} (ha1 : a ≤ 1)
    (ha : (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) < a) :
    ∃ i ∈ J, ∃ w ∈ Q, f (X i) < f (c + a • (w - c)) := by
  have ha0 : 0 ≤ a :=
    (Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _).trans ha.le
  by_contra! hne
  refine ha.not_ge (le_rpow_measureReal_div μ hμ hμ' hSμ ha0 ha1 fun w hw ↦ hS
    ⟨hQ.add_smul_sub_mem hc hw ⟨ha0, ha1⟩, fun i hi ↦ ?_⟩)
  have h1 := hasSubgradientAt_coe_iff.1 (hG i hi) (c + a • (w - c))
  rw [real_inner_comm, ← neg_sub (X i), inner_neg_right] at h1
  linarith [hne i hi w hw]

/-- **The accuracy of the best test point in terms of volumes**: let `Q` be convex with positive
finite volume, `f` convex on `Q`, `c ∈ Q` and `f w - f c ≤ V` on `Q`. If the test points `X i ∈ Q`,
`i ∈ J`, are at least one and `S` contains their localization set, then
`f (X i) - f c ≤ V (vol S / vol Q)^(1/n)` for some `i ∈ J`. Nothing is assumed about `f` outside `Q`
apart from the subgradients. The argument is well known ([Nemirovski, Lemma 2.2.1][Nemirovski1995],
[Bubeck, Theorem 2.1][Bubeck2015]); [Nesterov, Section 3.2][Nesterov] argues with `v_f` and a
Lipschitz constant instead (`ConvexAnalysis.exists_sub_le_of_forall_mem_closedBall`). -/
theorem exists_sub_le_of_localizationSet_subset {V : ℝ} (hQ : Convex ℝ Q) (hc : c ∈ Q)
    (hμ : μ Q ≠ 0) (hμ' : μ Q ≠ ⊤) (hf : ConvexOn ℝ Q f) (hV : ∀ w ∈ Q, f w - f c ≤ V)
    (hJ : J.Nonempty) (hX : ∀ i ∈ J, X i ∈ Q)
    (hG : ∀ i ∈ J, HasSubgradientAt (fun z ↦ (f z : EReal)) (G i) (X i))
    {S : Set E} (hS : localizationSet Q X G J ⊆ S) (hSμ : μ S ≠ ⊤) :
    ∃ i ∈ J, f (X i) - f c ≤ V * (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨i, hi, hmin⟩ := J.exists_min_image (fun i ↦ f (X i)) hJ
  refine ⟨i, hi, ?_⟩
  by_contra! hlt
  have hr : 0 ≤ (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) :=
    Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _
  have hV0 : 0 ≤ V := by simpa using hV c hc
  have hδ := hV _ (hX i hi)
  have hV1 : 0 < V := (mul_nonneg hV0 hr).trans_lt hlt |>.trans_le hδ
  -- the ratio at which the bound for the points of the shrunken copy equals the error
  obtain ⟨j, hj, w, hw, h1⟩ := exists_lt_of_rpow_measureReal_div_lt μ hQ hc hμ hμ' hG hS hSμ
    ((div_le_one hV1).2 hδ) ((lt_div_iff₀' hV1).2 hlt)
  set a := (f (X i) - f c) / V with ha
  have ha0 : 0 ≤ a := div_nonneg ((mul_nonneg hV0 hr).trans hlt.le) hV0
  have ha1 : a ≤ 1 := (div_le_one hV1).2 hδ
  have h2 := hf.2 hc hw (sub_nonneg.2 ha1) ha0 (sub_add_cancel 1 a)
  have e : (1 - a) • c + a • w = c + a • (w - c) := by module
  have h3 := mul_le_mul_of_nonneg_left (hV w hw) ha0
  have h4 : a * V = f (X i) - f c := div_mul_cancel₀ _ hV1.ne'
  rw [e, smul_eq_mul, smul_eq_mul] at h2
  linarith [hmin j hj]

/-- **[Nesterov, Theorem 3.2.9][Nesterov]**: if `Q` is convex with positive volume,
`c ∈ Q ⊆ B(c, D)` and the test points `X i ∈ Q`, `i ∈ J`, are at least one, then
`v_f(c; X i) ≤ D (vol S / vol Q)^(1/n)` for some `i ∈ J` and every set `S` of finite volume that
contains the localization set. `c` may be any point of `Q`, and the `G i` any vectors. -/
theorem exists_cutDistance_le (hQ : Convex ℝ Q) (hc : c ∈ Q) (hD : 0 < D)
    (hQD : Q ⊆ closedBall c D) (hμ : μ Q ≠ 0) (hJ : J.Nonempty) (hX : ∀ i ∈ J, X i ∈ Q)
    {S : Set E} (hS : localizationSet Q X G J ⊆ S) (hSμ : μ S ≠ ⊤) :
    ∃ i ∈ J, cutDistance (G i) (X i) c ≤
      D * (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨i, hi, hmin⟩ := J.exists_min_image (fun i ↦ cutDistance (G i) (X i) c) hJ
  refine ⟨i, hi, ?_⟩
  have hvD : cutDistance (G i) (X i) c ≤ D :=
    (cutDistance_le_norm_sub _ _ _).trans (mem_closedBall_iff_norm.1 (hQD (hX i hi)))
  rcases lt_or_ge (cutDistance (G i) (X i) c) 0 with hv0 | hv0
  · exact hv0.le.trans (mul_nonneg hD.le
      (Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _))
  have ha0 := div_nonneg hv0 hD.le
  have ha1 := (div_le_one hD).2 hvD
  -- the shrunken copy of `Q` lies in the ball of radius `v_f` around `c`, which no cut meets
  refine (div_le_iff₀' hD).1 (le_rpow_measureReal_div μ hμ
    ((measure_mono hQD).trans_lt measure_closedBall_lt_top).ne hSμ ha0 ha1 fun w hw ↦ hS
    ⟨hQ.add_smul_sub_mem hc hw ⟨ha0, ha1⟩, fun k hk ↦
      closedBall_subset_of_le_cutDistance (hmin k hk) ?_⟩)
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha0]
  calc cutDistance (G i) (X i) c / D * ‖w - c‖ ≤ cutDistance (G i) (X i) c / D * D := by
        gcongr; exact mem_closedBall_iff_norm.1 (hQD hw)
    _ = _ := div_mul_cancel₀ _ hD.ne'

/-- The best test point under a local Lipschitz condition ([Nesterov, Lemma 3.2.2][Nesterov] with
[Nesterov, Theorem 3.2.9][Nesterov]): under the hypotheses of
`ConvexAnalysis.exists_cutDistance_le`, with subgradients `G i` of `f`, let
`r = (vol S / vol Q)^(1/n)`. If `f y - f c ≤ M ‖y - c‖` on the ball `B(c, D r)`, then some test
point satisfies `f (X i) - f c ≤ M D r`. The ball shrinks with `r`; the test points and `Q` need not
lie in it. -/
theorem exists_sub_le_of_forall_mem_closedBall (hQ : Convex ℝ Q) (hc : c ∈ Q) (hD : 0 < D)
    (hQD : Q ⊆ closedBall c D) (hμ : μ Q ≠ 0) (hJ : J.Nonempty) (hX : ∀ i ∈ J, X i ∈ Q)
    (hG : ∀ i ∈ J, HasSubgradientAt (fun z ↦ (f z : EReal)) (G i) (X i)) (hM0 : 0 ≤ M)
    {S : Set E} (hS : localizationSet Q X G J ⊆ S) (hSμ : μ S ≠ ⊤)
    (hM : ∀ y ∈ closedBall c (D * (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))),
      f y - f c ≤ M * ‖y - c‖) :
    ∃ i ∈ J, f (X i) - f c ≤
      M * (D * (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨i, hi, h⟩ := exists_cutDistance_le μ hQ hc hD hQD hμ hJ hX hS hSμ
  have hr : 0 ≤ D * (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) :=
    mul_nonneg hD.le (Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _)
  exact ⟨i, hi, (sub_le_mul_max_cutDistance (hG i hi) hr hM h).trans
    (mul_le_mul_of_nonneg_left (max_le h hr) hM0)⟩

/-- **Convergence for cuts that keep a fixed fraction of the volume**, the abstract form of
[Nesterov, Theorem 3.2.10][Nesterov]: let `Q` be convex with positive finite volume, `f` convex on
`Q`, `c ∈ Q`, `f w - f c ≤ V` on `Q`, and let the test points `X 0, …, X (k - 1) ∈ Q`, `k ≥ 1`, with
subgradients `G i` be such that each cut keeps at most the fraction `θ` of the volume of the current
localization set. Then the best of these `k` points satisfies `f (X i) - f c ≤ V θ^(k/n)`. The book
has `V = M D` for `f` that is `M`-Lipschitz on `B(c, D) ⊇ Q`. For the method of centers of gravity,
`X i` is the center of gravity of the current localization set, and `θ = 1 - 1/e` by Grünbaum's
theorem ([Nesterov, Lemma 3.2.6][Nesterov], stated there without proof), which is not proved here:
the bound on the volumes is a hypothesis. -/
theorem exists_sub_le_mul_rpow_of_measure_le {X G : ℕ → E} {θ V : ℝ} {k : ℕ} (hθ : 0 ≤ θ)
    (hQ : Convex ℝ Q) (hc : c ∈ Q) (hμ : μ Q ≠ 0) (hμ' : μ Q ≠ ⊤) (hf : ConvexOn ℝ Q f)
    (hV : ∀ w ∈ Q, f w - f c ≤ V) (hk : 0 < k) (hX : ∀ i < k, X i ∈ Q)
    (hG : ∀ i < k, HasSubgradientAt (fun z ↦ (f z : EReal)) (G i) (X i))
    (hcut : ∀ i < k, μ.real (localizationSet Q X G (range (i + 1))) ≤
      θ * μ.real (localizationSet Q X G (range i))) :
    ∃ i < k, f (X i) - f c ≤ V * θ ^ ((k : ℝ) / Module.finrank ℝ E) := by
  have hV0 : 0 ≤ V := by simpa using hV c hc
  have h1 : ∀ i ≤ k, μ.real (localizationSet Q X G (range i)) ≤ θ ^ i * μ.real Q := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      calc _ ≤ θ * μ.real (localizationSet Q X G (range i)) := hcut i hi
        _ ≤ θ * (θ ^ i * μ.real Q) := by gcongr; exact ih (by omega)
        _ = θ ^ (i + 1) * μ.real Q := by ring
  obtain ⟨i, hi, h⟩ := exists_sub_le_of_localizationSet_subset μ (J := range k) hQ hc hμ hμ' hf hV
    (nonempty_range_iff.2 hk.ne') (fun i hi ↦ hX i (mem_range.1 hi))
    (fun i hi ↦ hG i (mem_range.1 hi)) subset_rfl
    ((measure_mono localizationSet_subset).trans_lt hμ'.lt_top).ne
  refine ⟨i, mem_range.1 hi, h.trans (mul_le_mul_of_nonneg_left ?_ hV0)⟩
  have h2 : (θ : ℝ) ^ ((k : ℝ) / Module.finrank ℝ E) =
      (θ ^ k) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_natCast θ k, ← Real.rpow_mul hθ, mul_one_div]
  rw [h2]
  exact Real.rpow_le_rpow (div_nonneg measureReal_nonneg measureReal_nonneg)
    ((div_le_iff₀ (ENNReal.toReal_pos hμ hμ')).2 (h1 k le_rfl)) (by positivity)

end Localization

/-! ### The general cutting plane scheme -/

/-- A run of the **general cutting plane scheme** [Nesterov, (3.2.52)][Nesterov] for the
minimization of `f` on `Q`: sets `A k ⊇ {x ∈ A (k - 1) | 0 ≤ ⟪g, y - x⟫}` with `A 0 ⊇ Q`, test
points `y k ∈ A k`, and vectors `g k` that are subgradients of `f` at `y k ∈ Q` and separate `y k`
from `Q` otherwise (the book's `E_k` is `A k` here). The vector `g k` may be `0` at an infeasible
test point: this is a cut that removes nothing, and the general theorems allow it. The ellipsoid
method excludes it (`ConvexAnalysis.IsEllipsoidRun`). -/
structure IsCuttingPlaneRun (f : E → ℝ) (Q : Set E) (A : ℕ → Set E) (y g : ℕ → E) : Prop where
  /-- The first set contains `Q`. -/
  subset_zero : Q ⊆ A 0
  /-- The test points lie in the current set. -/
  mem : ∀ k, y k ∈ A k
  /-- At feasible test points, `g k` is a subgradient. -/
  subgradient : ∀ k, y k ∈ Q → HasSubgradientAt (fun z ↦ (f z : EReal)) (g k) (y k)
  /-- At infeasible test points, `g k` separates `y k` from `Q`. -/
  separates : ∀ k, y k ∉ Q → ∀ x ∈ Q, 0 ≤ ⟪g k, y k - x⟫_ℝ
  /-- The next set contains the kept part of the current set. -/
  cut : ∀ k, {x ∈ A k | 0 ≤ ⟪g k, y k - x⟫_ℝ} ⊆ A (k + 1)

open scoped Classical in
/-- The indices `j < k` of the feasible test points; Nesterov's counter `i(k)` is their number. -/
noncomputable def feasibleIndices {α : Type*} (Q : Set α) (y : ℕ → α) (k : ℕ) : Finset ℕ :=
  {j ∈ range k | y j ∈ Q}

/-- Membership in the set of feasible indices. -/
@[simp]
theorem mem_feasibleIndices {α : Type*} {Q : Set α} {y : ℕ → α} {j k : ℕ} :
    j ∈ feasibleIndices Q y k ↔ j < k ∧ y j ∈ Q := by
  simp [feasibleIndices]

namespace IsCuttingPlaneRun

variable {A : ℕ → Set E} {y g : ℕ → E}

/-- **[Nesterov, Lemma 3.2.5][Nesterov]**: the localization set of the feasible test points before
step `k` lies in `A k`. -/
theorem localizationSet_subset (h : IsCuttingPlaneRun f Q A y g) (k : ℕ) :
    localizationSet Q y g (feasibleIndices Q y k) ⊆ A k := by
  induction k with
  | zero => exact ConvexAnalysis.localizationSet_subset.trans h.subset_zero
  | succ k ih =>
    refine fun z hz ↦ h.cut k ⟨ih ⟨hz.1, fun j hj ↦ hz.2 j ?_⟩, ?_⟩
    · rw [mem_feasibleIndices] at hj ⊢
      exact ⟨hj.1.trans k.lt_succ_self, hj.2⟩
    · by_cases hk : y k ∈ Q
      · exact hz.2 k (mem_feasibleIndices.2 ⟨k.lt_succ_self, hk⟩)
      · exact h.separates k hk z hz.1

/-- [Nesterov, Corollary 3.2.4, part 2][Nesterov]: if `vol (A k) < vol Q`, one of the first `k`
test points is feasible. Any measure will do. -/
theorem exists_mem_of_measure_lt [MeasurableSpace E] {μ : Measure E}
    (h : IsCuttingPlaneRun f Q A y g) {k : ℕ} (hk : μ (A k) < μ Q) : ∃ j < k, y j ∈ Q := by
  by_contra! hne
  have h1 := h.localizationSet_subset k
  have h2 : feasibleIndices Q y k = ∅ := by
    ext j
    simpa using hne j
  rw [h2, localizationSet_empty] at h1
  exact (measure_mono h1).not_gt hk

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- [Nesterov, Corollary 3.2.4, part 1][Nesterov]: if one of the first `k` test points is feasible,
then `v_f(c; y j) ≤ D (vol (A k) / vol Q)^(1/n)` for one of the feasible ones. -/
theorem exists_cutDistance_le (h : IsCuttingPlaneRun f Q A y g) (hQ : Convex ℝ Q) (hc : c ∈ Q)
    (hD : 0 < D) (hQD : Q ⊆ closedBall c D) (hμ : μ Q ≠ 0) {k : ℕ} (hk : ∃ j < k, y j ∈ Q)
    (hA : μ (A k) ≠ ⊤) :
    ∃ j < k, y j ∈ Q ∧ cutDistance (g j) (y j) c ≤
      D * (μ.real (A k) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨j₀, h₀⟩ := hk
  obtain ⟨j, hj, hle⟩ := ConvexAnalysis.exists_cutDistance_le μ hQ hc hD hQD hμ
    ⟨j₀, mem_feasibleIndices.2 h₀⟩ (fun i hi ↦ (mem_feasibleIndices.1 hi).2)
    (h.localizationSet_subset k) hA
  exact ⟨j, (mem_feasibleIndices.1 hj).1, (mem_feasibleIndices.1 hj).2, hle⟩

/-- **The rate of a cutting plane scheme in terms of volumes**: let `Q` be convex with positive
finite volume, `f` convex on `Q`, `c ∈ Q` and `f w - f c ≤ V` on `Q`. If one of the first `k` test
points is feasible, then the best of the feasible ones satisfies
`f (y j) - f c ≤ V (vol (A k) / vol Q)^(1/n)`. -/
theorem exists_sub_le {V : ℝ} (h : IsCuttingPlaneRun f Q A y g) (hQ : Convex ℝ Q) (hc : c ∈ Q)
    (hμ : μ Q ≠ 0) (hμ' : μ Q ≠ ⊤) (hf : ConvexOn ℝ Q f) (hV : ∀ w ∈ Q, f w - f c ≤ V) {k : ℕ}
    (hk : ∃ j < k, y j ∈ Q) (hA : μ (A k) ≠ ⊤) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤
      V * (μ.real (A k) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨j₀, h₀⟩ := hk
  obtain ⟨j, hj, hle⟩ := exists_sub_le_of_localizationSet_subset μ hQ hc hμ hμ' hf hV
    ⟨j₀, mem_feasibleIndices.2 h₀⟩ (fun i hi ↦ (mem_feasibleIndices.1 hi).2)
    (fun i hi ↦ h.subgradient i (mem_feasibleIndices.1 hi).2) (h.localizationSet_subset k) hA
  exact ⟨j, (mem_feasibleIndices.1 hj).1, (mem_feasibleIndices.1 hj).2, hle⟩

/-- The rate under a local Lipschitz condition (the conclusion drawn from
[Nesterov, Corollary 3.2.4][Nesterov]): with `c ∈ Q ⊆ B(c, D)` and `r = (vol (A k) / vol Q)^(1/n)`,
if `f x - f c ≤ M ‖x - c‖` on `B(c, D r)` and one of the first `k` test points is feasible, then the
best of the feasible ones satisfies `f (y j) - f c ≤ M D r`. -/
theorem exists_sub_le_of_forall_mem_closedBall (h : IsCuttingPlaneRun f Q A y g)
    (hQ : Convex ℝ Q) (hc : c ∈ Q) (hD : 0 < D) (hQD : Q ⊆ closedBall c D) (hμ : μ Q ≠ 0)
    (hM0 : 0 ≤ M) {k : ℕ}
    (hM : ∀ x ∈ closedBall c (D * (μ.real (A k) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))),
      f x - f c ≤ M * ‖x - c‖) (hk : ∃ j < k, y j ∈ Q) (hA : μ (A k) ≠ ⊤) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤
      M * (D * (μ.real (A k) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨j₀, h₀⟩ := hk
  obtain ⟨j, hj, hle⟩ := ConvexAnalysis.exists_sub_le_of_forall_mem_closedBall μ hQ hc hD hQD hμ
    ⟨j₀, mem_feasibleIndices.2 h₀⟩ (fun i hi ↦ (mem_feasibleIndices.1 hi).2)
    (fun i hi ↦ h.subgradient i (mem_feasibleIndices.1 hi).2) hM0 (h.localizationSet_subset k) hA hM
  exact ⟨j, (mem_feasibleIndices.1 hj).1, (mem_feasibleIndices.1 hj).2, hle⟩

end IsCuttingPlaneRun

end ConvexAnalysis
