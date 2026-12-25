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
* `ConvexAnalysis.exists_sub_le_mul_rpow_of_measure_le`: the rate `M D θ^(k/n)` of the best of `k`
  test points, if every cut keeps at most the fraction `θ` of the volume; with `θ = 1 - 1/e` this is
  [Nesterov, Theorem 3.2.10][Nesterov] on the method of centers of gravity, up to Grünbaum's
  theorem.
* `ConvexAnalysis.IsCuttingPlaneRun.localizationSet_subset`: **[Nesterov, Lemma 3.2.5][Nesterov]**;
  `ConvexAnalysis.IsCuttingPlaneRun.exists_cutDistance_le`,
  `ConvexAnalysis.IsCuttingPlaneRun.exists_mem_of_measure_lt`:
  **[Nesterov, Corollary 3.2.4][Nesterov]**; `ConvexAnalysis.IsCuttingPlaneRun.exists_sub_le`: the
  resulting rate `M D (vol (A k) / vol Q)^(1/n)` for the best feasible test point.

## Implementation notes

* The comparison point `c` is any point of `Q`; no minimizer needs to exist. The Lipschitz condition
  is used only in the form `f y - f c ≤ M ‖y - c‖` on the ball `B(c, D)`, where `Q ⊆ B(c, D)`. The
  test points `y k ∉ Q` and `Q` itself need no further assumptions: `Q` need not be closed, and the
  sets `A k` need not be convex or measurable; the bounds on `A k` ask for finite volume.
* The localization set is indexed by a finite set of indices, so that the feasible test points of a
  run need not be renumbered as a subsequence. Nesterov's `i(k)` is the number of
  `ConvexAnalysis.feasibleIndices Q y k`, the feasible indices below `k`.
* Nesterov's `S_k` and `E_k` are determined by the first `k` test points, but his `v_k*` and `f*_k`
  are minima over `k + 1` points. Our bounds are for the first `k` test points, for which one has to
  assume that there is one (in `Q`).
* Grünbaum's theorem [Nesterov, Lemma 3.2.6][Nesterov], which the book cites without proof, is left
  out: its proof uses the Brunn–Minkowski inequality, which Mathlib does not have yet (December
  2026; open pull request #44928). The fraction `θ` is a parameter instead.
* Mathlib has nothing on cutting plane schemes, centers of gravity of convex bodies or localization
  sets, in master or in open pull requests (December 2026). The cuts of
  `ConvexAnalysis.ConcaveCuttingPlanes` are of another kind (concavity cuts for concave
  minimization).

## References

* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Sections
  3.2.2 and 3.2.8.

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

/-- The **localization set** of the test points `X i`, `i ∈ J`, with subgradients `G i`
[Nesterov, Definition 3.2.1][Nesterov]: the points of `Q` that no cut removes. -/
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

/-- The volume argument of [Nesterov, Theorem 3.2.9][Nesterov]: if `Q` is convex, `c ∈ Q`,
`Q ⊆ B(c, D)` and `S` contains the points of `Q` at distance at most `v ≤ D` from `c`, then
`vⁿ vol Q ≤ Dⁿ vol S`, since `S` contains the image of `Q` under the homothety with center `c` and
ratio `v / D`. No measurability is needed. -/
theorem ofReal_pow_mul_measure_le (hQ : Convex ℝ Q) (hc : c ∈ Q) (hD : 0 < D)
    (hQD : Q ⊆ closedBall c D) {v : ℝ} (hv0 : 0 ≤ v) (hvD : v ≤ D) {S : Set E}
    (hS : Q ∩ closedBall c v ⊆ S) :
    ENNReal.ofReal ((v / D) ^ Module.finrank ℝ E) * μ Q ≤ μ S := by
  have h : AffineMap.homothety c (v / D) '' Q ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    have e : AffineMap.homothety c (v / D) z = c + (v / D) • (z - c) := by
      simp [AffineMap.homothety_apply, add_comm]
    refine hS ⟨?_, ?_⟩
    · rw [e]
      exact hQ.add_smul_sub_mem hc hz ⟨by positivity, (div_le_one hD).2 hvD⟩
    · rw [e, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      calc v / D * ‖z - c‖ ≤ v / D * D := by gcongr; exact mem_closedBall_iff_norm.1 (hQD hz)
        _ = v := div_mul_cancel₀ _ hD.ne'
  have h2 := measure_mono (μ := μ) h
  rwa [Measure.addHaar_image_homothety, abs_of_nonneg (by positivity)] at h2

/-- The volume argument in the form of a bound on the radius: `v ≤ D (vol S / vol Q)^(1/n)`. -/
theorem le_mul_rpow_measureReal_div (hQ : Convex ℝ Q) (hc : c ∈ Q) (hD : 0 < D)
    (hQD : Q ⊆ closedBall c D) (hμ : μ Q ≠ 0) {v : ℝ} (hvD : v ≤ D) {S : Set E}
    (hS : Q ∩ closedBall c v ⊆ S) (hSμ : μ S ≠ ⊤) :
    v ≤ D * (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  have hQt : μ Q ≠ ⊤ := ((measure_mono hQD).trans_lt measure_closedBall_lt_top).ne
  have hQ0 : 0 < μ.real Q := ENNReal.toReal_pos hμ hQt
  have hr : 0 ≤ μ.real S / μ.real Q := div_nonneg measureReal_nonneg measureReal_nonneg
  rcases lt_or_ge v 0 with hv0 | hv0
  · exact hv0.le.trans (by positivity)
  have h := ENNReal.toReal_mono hSμ (ofReal_pow_mul_measure_le μ hQ hc hD hQD hv0 hvD hS)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 : (v / D) ^ Module.finrank ℝ E ≤ μ.real S / μ.real Q := (le_div_iff₀ hQ0).2 h
  rw [← div_le_iff₀' hD]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hn | hn
  · simpa [hn] using (div_le_one hD).2 hvD
  · rw [one_div]
    calc v / D = ((v / D) ^ Module.finrank ℝ E) ^ ((Module.finrank ℝ E : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) hn.ne').symm
      _ ≤ _ := by gcongr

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
  refine ⟨i, hi, le_mul_rpow_measureReal_div μ hQ hc hD hQD hμ
    ((cutDistance_le_norm_sub _ _ _).trans (mem_closedBall_iff_norm.1 (hQD (hX i hi))))
    (fun z hz ↦ hS ⟨hz.1, fun j hj ↦ ?_⟩) hSμ⟩
  exact closedBall_subset_of_le_cutDistance (hmin j hj) hz.2

/-- The best test point in terms of volumes ([Nesterov, Lemma 3.2.2][Nesterov] with
[Nesterov, Theorem 3.2.9][Nesterov]): under the hypotheses of
`ConvexAnalysis.exists_cutDistance_le`, with subgradients `G i` of `f` and
`f y - f c ≤ M ‖y - c‖` on `B(c, D)`, some test point satisfies
`f (X i) - f c ≤ M D (vol S / vol Q)^(1/n)`. -/
theorem exists_sub_le_of_localizationSet_subset (hQ : Convex ℝ Q) (hc : c ∈ Q) (hD : 0 < D)
    (hQD : Q ⊆ closedBall c D) (hμ : μ Q ≠ 0) (hJ : J.Nonempty) (hX : ∀ i ∈ J, X i ∈ Q)
    (hG : ∀ i ∈ J, HasSubgradientAt (fun z ↦ (f z : EReal)) (G i) (X i)) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ closedBall c D, f y - f c ≤ M * ‖y - c‖)
    {S : Set E} (hS : localizationSet Q X G J ⊆ S) (hSμ : μ S ≠ ⊤) :
    ∃ i ∈ J, f (X i) - f c ≤
      M * D * (μ.real S / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨i, hi, h⟩ := exists_cutDistance_le μ hQ hc hD hQD hμ hJ hX hS hSμ
  refine ⟨i, hi, (sub_le_mul_max_cutDistance (hG i hi) hD.le hM
    ((cutDistance_le_norm_sub _ _ _).trans (mem_closedBall_iff_norm.1 (hQD (hX i hi))))).trans ?_⟩
  have hr : 0 ≤ μ.real S / μ.real Q := div_nonneg measureReal_nonneg measureReal_nonneg
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (max_le h (by positivity)) hM0

/-- **Convergence for cuts that keep a fixed fraction of the volume**, the abstract form of
[Nesterov, Theorem 3.2.10][Nesterov]: let `Q` be convex and bounded with positive volume,
`c ∈ Q ⊆ B(c, D)`, `f y - f c ≤ M ‖y - c‖` on `B(c, D)`, and let the test points
`X 0, …, X (k - 1) ∈ Q`, `k ≥ 1`, with subgradients `G i` be such that each cut keeps at most the
fraction `θ` of the volume of the current localization set. Then the best of these `k` points
satisfies `f (X i) - f c ≤ M D θ^(k/n)`. For the method of centers of gravity, `X i` is the center
of gravity of the current localization set, and `θ = 1 - 1/e` by Grünbaum's theorem
([Nesterov, Lemma 3.2.6][Nesterov], stated there without proof), which is not proved here: the
bound on the volumes is a hypothesis. -/
theorem exists_sub_le_mul_rpow_of_measure_le {X G : ℕ → E} {θ : ℝ} {k : ℕ} (hθ : 0 ≤ θ)
    (hQ : Convex ℝ Q) (hc : c ∈ Q) (hD : 0 < D) (hQD : Q ⊆ closedBall c D) (hμ : μ Q ≠ 0)
    (hk : 0 < k) (hX : ∀ i < k, X i ∈ Q)
    (hG : ∀ i < k, HasSubgradientAt (fun z ↦ (f z : EReal)) (G i) (X i)) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ closedBall c D, f y - f c ≤ M * ‖y - c‖)
    (hcut : ∀ i < k, μ.real (localizationSet Q X G (range (i + 1))) ≤
      θ * μ.real (localizationSet Q X G (range i))) :
    ∃ i < k, f (X i) - f c ≤ M * D * θ ^ ((k : ℝ) / Module.finrank ℝ E) := by
  have hQt : μ Q ≠ ⊤ := ((measure_mono hQD).trans_lt measure_closedBall_lt_top).ne
  have hQ0 : 0 < μ.real Q := ENNReal.toReal_pos hμ hQt
  have h1 : ∀ i ≤ k, μ.real (localizationSet Q X G (range i)) ≤ θ ^ i * μ.real Q := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      calc _ ≤ θ * μ.real (localizationSet Q X G (range i)) := hcut i hi
        _ ≤ θ * (θ ^ i * μ.real Q) := by gcongr; exact ih (by omega)
        _ = θ ^ (i + 1) * μ.real Q := by ring
  obtain ⟨i, hi, h⟩ := exists_sub_le_of_localizationSet_subset μ (J := range k) hQ hc hD hQD hμ
    (nonempty_range_iff.2 hk.ne') (fun i hi ↦ hX i (mem_range.1 hi))
    (fun i hi ↦ hG i (mem_range.1 hi)) hM0 hM subset_rfl
    ((measure_mono localizationSet_subset).trans_lt hQt.lt_top).ne
  refine ⟨i, mem_range.1 hi, h.trans ?_⟩
  have h2 : (θ : ℝ) ^ ((k : ℝ) / Module.finrank ℝ E) =
      (θ ^ k) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_natCast θ k, ← Real.rpow_mul hθ, mul_one_div]
  rw [h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (div_nonneg measureReal_nonneg measureReal_nonneg) ((div_le_iff₀ hQ0).2 (h1 k le_rfl))
    (by positivity)) (by positivity)

end Localization

/-! ### The general cutting plane scheme -/

/-- A run of the **general cutting plane scheme** [Nesterov, (3.2.52)][Nesterov] for the
minimization of `f` on `Q`: sets `A k ⊇ {x ∈ A (k - 1) | 0 ≤ ⟪g, y - x⟫}` with `A 0 ⊇ Q`, test
points `y k ∈ A k`, and vectors `g k` that are subgradients of `f` at `y k ∈ Q` and separate `y k`
from `Q` otherwise (the book's `E_k` is `A k` here). -/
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

/-- **The rate of a cutting plane scheme in terms of volumes** (the conclusion drawn from
[Nesterov, Corollary 3.2.4][Nesterov]): if one of the first `k` test points is feasible, then the
best of the feasible ones satisfies `f (y j) - f c ≤ M D (vol (A k) / vol Q)^(1/n)` for every
`c ∈ Q` with `Q ⊆ B(c, D)` and `f x - f c ≤ M ‖x - c‖` on `B(c, D)`. -/
theorem exists_sub_le (h : IsCuttingPlaneRun f Q A y g) (hQ : Convex ℝ Q) (hc : c ∈ Q)
    (hD : 0 < D) (hQD : Q ⊆ closedBall c D) (hμ : μ Q ≠ 0) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ closedBall c D, f x - f c ≤ M * ‖x - c‖) {k : ℕ} (hk : ∃ j < k, y j ∈ Q)
    (hA : μ (A k) ≠ ⊤) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤
      M * D * (μ.real (A k) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨j₀, h₀⟩ := hk
  obtain ⟨j, hj, hle⟩ := exists_sub_le_of_localizationSet_subset μ hQ hc hD hQD hμ
    ⟨j₀, mem_feasibleIndices.2 h₀⟩ (fun i hi ↦ (mem_feasibleIndices.1 hi).2)
    (fun i hi ↦ h.subgradient i (mem_feasibleIndices.1 hi).2) hM0 hM
    (h.localizationSet_subset k) hA
  exact ⟨j, (mem_feasibleIndices.1 hj).1, (mem_feasibleIndices.1 hj).2, hle⟩

end IsCuttingPlaneRun

end ConvexAnalysis
