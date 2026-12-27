/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5, Claude Opus 5.6
-/
module

public import ConvexAnalysis.MinkowskiWeyl
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Order.Interval.Set.Pi
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Concave minimization and convex envelopes

A concave function attains its minimum over a compact convex set at an extreme point, and its
minimum over a polytope at a vertex. Lower bounds for the minimum of a nonconvex function come
from convex minorants, the best of which is the convex envelope. For a concave function on a
simplex the convex envelope is the affine function that interpolates the values at the vertices,
and for a separable function on a box it is the sum of the envelopes of the summands. These are
the tools of the simplicial branch and bound method for concave minimization of Horst
(`ConvexAnalysis.SimplicialBranchAndBound`).

## Main definitions

* `ConvexAnalysis.convexMinorants D f`: the convex functions on `D` that do not exceed `f` on `D`,
  the convex subfunctionals of [HT, Section IV.4.3][HT].
* `ConvexAnalysis.convexEnvelope D f`: the **convex envelope** of `f` on `D`, the pointwise
  supremum of the convex minorants [HT, Definition IV.11][HT].

## Main statements

* `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn`: a lower semicontinuous concave
  function on a nonempty compact convex set of a Hausdorff locally convex space attains its minimum
  at an extreme point ([HT, Theorem I.1][HT]; **Bauer's minimum principle**), for continuous linear
  functionals `ConvexAnalysis.exists_mem_extremePoints_isMinOn_of_isCompact`;
  `ConvexAnalysis.exists_concaveOn_closedBall_forall_not_isMinOn`: without semicontinuity, as [HT]
  state it, this fails on the closed unit disk. In finite dimension the infimum is still the one
  over the extreme points (`ConvexAnalysis.ConcaveOn.isGLB_image_extremePoints_iff` in
  `ConvexAnalysis.MinkowskiTheorem`).
* `ConvexAnalysis.ConcaveOn.exists_mem_isMinOn_convexHull`: a concave function on the convex hull
  of a finite nonempty set `s` attains its minimum at a point of `s`, so the minimum over a
  polytope is the least vertex value ([HT, Section IV.4.2][HT], (15)).
* `ConvexAnalysis.convexOn_convexEnvelope`, `ConvexAnalysis.convexEnvelope_le`,
  `ConvexAnalysis.le_convexEnvelope`: the convex envelope is a convex minorant and the greatest one
  (with `_of_nonempty` forms for `f` with a convex minorant);
  `ConvexAnalysis.eqOn_convexEnvelope` characterizes it; it is `f` for convex `f`
  (`ConvexAnalysis.ConvexOn.eqOn_convexEnvelope`), monotone in `f` and idempotent.
* `ConvexAnalysis.isGLB_image_convexEnvelope`, `ConvexAnalysis.convexEnvelope_eq_of_isMinOn`,
  `ConvexAnalysis.isMinOn_convexEnvelope_of_isMinOn`: `f` and its envelope have the same infimum,
  and every minimizer of `f` minimizes the envelope ([HT, Theorem IV.4][HT]).
* `ConvexAnalysis.convexEnvelope_eq_of_mem_extremePoints`: the envelope agrees with `f` at the
  extreme points ([HT, Corollary IV.4][HT]).
* `ConvexAnalysis.convexEnvelope_le_convexEnvelope_of_subset`: the envelope on a smaller set is
  larger; `ConvexAnalysis.add_convexEnvelope_le`: the envelope of a sum is at least the sum of the
  envelopes; `ConvexAnalysis.convexEnvelope_add_affineMap`: adding an affine function commutes
  with the envelope ([HT, Theorem IV.9][HT]); `ConvexAnalysis.convexEnvelope_const_mul`: the
  envelope of `c f`, `c ≥ 0`, is `c` times the envelope of `f`, and
  `ConvexAnalysis.convexEnvelope_const_mul_of_nonpos`: for `c ≤ 0` it is `-c` times the envelope
  of `-f`.
* `ConvexAnalysis.isGLB_convexEnvelope_convexHull`: for a concave function on the convex hull of
  finitely many points `v i`, the envelope at `x` is the infimum of `∑ i, w i * f (v i)` over
  the weights `w` that represent `x` ([HT, Theorem IV.6][HT], **Falk–Hoffman**).
* `ConvexAnalysis.exists_convexEnvelope_convexHull_eq_sum_mul`: the infimum is attained, as in the
  minimum (29) of [HT, Theorem IV.6][HT].
* `ConvexAnalysis.convexEnvelope_convexHull_sum_smul`,
  `ConvexAnalysis.concaveOn_convexEnvelope_convexHull`: on a simplex (affinely independent
  vertices) the envelope of a concave function is the affine interpolation
  `∑ i, w i * f (v i)` in barycentric coordinates ([HT, Theorem IV.7][HT]).
* `ConvexAnalysis.convexEnvelope_Icc`: on an interval, the envelope of a concave function is the
  secant.
* `ConvexAnalysis.convexEnvelope_pi_sum`, `ConvexAnalysis.convexEnvelope_pi_Icc_sum`: the envelope
  of a separable function on a product of convex sets is the sum of the envelopes of the summands
  ([HT, Theorem IV.8][HT], **Falk**); for concave summands on a box, the sum of the secants.

## Implementation notes

* Functions are real valued, `f : E → ℝ`, and convexity on `D` is Mathlib's `ConvexOn ℝ D`, as in
  [HT]; outside `D` the functions are arbitrary. In the language of [R, Section 5][R], for convex
  `D` and `f` with a convex minorant on `D`, the envelope on `D` is the convex hull
  `conv (f + ι_D)` restricted to `D`; the real valued form avoids the `EReal` conventions, and it
  is the form the branch and bound bounds need. The envelope is the
  supremum in `ℝ` of the values of the convex minorants. It is meaningful on `D` when `D` is
  convex and `f` is bounded below on `D` (then the constants below `f` are convex minorants);
  outside `D`, or without a convex minorant, it is a junk value. [HT, Definition IV.11][HT] asks
  `D` to be compact and `f` lower semicontinuous; most statements here need neither.
* [HT] proves Theorem IV.8 with conjugate functions (Theorem IV.5). The proof here is elementary:
  a convex minorant of the separable function, with all coordinates but one fixed, is a convex
  minorant of the summand in that coordinate, and induction over the coordinates gives the bound.
  It needs no lower semicontinuity and no compactness.
* [HT, Corollary IV.4][HT] is proved from Carathéodory's theorem; here the function that equals
  `f` at the extreme point and a lower bound of `f` elsewhere is a convex minorant.
* The minimum principle for concave functions is Mathlib's
  `ConcaveOn.exists_le_of_mem_convexHull`; the extreme point version uses the Krein–Milman lemma
  `IsCompact.extremePoints_nonempty` on the extreme subset of minimizers. [HT, Theorem I.1][HT]
  states it for concave `f : D → ℝ`; its proof uses concavity on `ℝⁿ`, hence continuity, and
  without semicontinuity the statement fails (an example is in the docstring of
  `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn`).
* Mathlib has no convex envelope, no concave minimization and no branch and bound; no open
  Mathlib pull request covers them (searched for "convex envelope", "concave minimization",
  "extreme point minimum", "Bauer maximum principle", "convex hull function" on 2026-12-03). The
  pull request #42647, merged after this file was written, defines polytopes (`IsPolytope`) in
  abstract convex spaces, with no extreme points or minimization yet. optlib has no convex envelope
  (code search on 2026-12-03). ReasBook formalizes Rockafellar's convex hull of an `EReal`-valued
  function on `Fin n → ℝ` (`convexHullFunction`, with the greatest-minorant property and the formula
  with convex combinations, [R, Section 5][R]); the envelope here is real valued on a set `D` of any
  real vector space, so it is proved anew. ReasBook also has maxima of convex functions at extreme
  points ([R, Section 32][R]); a text search of its version branches (2026-12-26) found no algorithm
  for concave minimization.

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996.
  Section I.2.1 (Theorem I.1), Sections IV.4.2 and IV.4.3 (Definition IV.11, Theorems IV.4, IV.6,
  IV.7, IV.8, IV.9, Corollary IV.4).
* [J. E. Falk, *Lagrange multipliers and nonconvex programs*][Falk1969], SIAM J. Control 7
  (1969), 534–545.
* [J. E. Falk, K. R. Hoffman, *A successive underestimation method for concave minimization
  problems*][FalkHoffman1976], Math. Oper. Res. 1 (1976), 251–259.
* [R. Horst, *An algorithm for nonconvex programming problems*][Horst1976], Math. Programming 10
  (1976), 312–321.
* [H. Bauer, *Minimalstellen von Funktionen und Extremalpunkte*][Bauer1958], Arch. Math. 9
  (1958), 389–393.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 5 (the
  convex hull of a function).

## Tags

concave minimization, convex envelope, convex underestimator, extreme point, Krein–Milman,
Bauer minimum principle, separable function, simplex, global optimization
-/

@[expose] public section

open Set Function Finset

namespace ConvexAnalysis

/-! ### Minima of concave functions at extreme points -/

section ExtremePoints

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {f : E → ℝ}

/-- A function that is concave on a set containing the half-line `y + s d`, `s ≥ 0`, and bounded
below on this half-line does not fall below its value at the end point `y` there. For a function
that is concave on the whole space, `ConvexAnalysis.ConcaveOn.le_apply_add_of_forall_le` gives this
for the direction `d` from every point. -/
theorem ConcaveOn.le_apply_add_smul_of_forall_le {C : Set E} (hf : ConcaveOn ℝ C f) {y d : E}
    (hray : ∀ s : ℝ, 0 ≤ s → y + s • d ∈ C) {m : ℝ} (hm : ∀ s : ℝ, 0 ≤ s → m ≤ f (y + s • d))
    {t : ℝ} (ht : 0 ≤ t) : f y ≤ f (y + t • d) := by
  by_contra! hlt
  have hy : y ∈ C := by simpa using hray 0 le_rfl
  have ht0 : 0 < t := by
    rcases ht.eq_or_lt with rfl | h
    · simp at hlt
    · exact h
  -- the point `y + t d` divides the segment from `y` to `y + s d` in the ratio `t : s - t`
  have key : ∀ s : ℝ, t ≤ s → (s - t) * (f y - f (y + t • d)) ≤ t * (f (y + t • d) - m) := by
    intro s hs
    have hs0 : 0 < s := ht0.trans_le hs
    have h := hf.2 hy (hray s hs0.le) (div_nonneg (sub_nonneg.2 hs) hs0.le)
      (div_nonneg ht0.le hs0.le) (by field_simp; ring)
    have he : ((s - t) / s) • y + (t / s) • (y + s • d) = y + t • d := by
      rw [smul_add, ← add_assoc, ← add_smul, smul_smul,
        show (s - t) / s + t / s = 1 by field_simp; ring, one_smul,
        div_mul_cancel₀ _ hs0.ne']
    rw [he] at h
    have hms := hm s hs0.le
    have h' : (s - t) * f y + t * f (y + s • d) ≤ s * f (y + t • d) := by
      have := mul_le_mul_of_nonneg_left h hs0.le
      simp only [smul_eq_mul] at this
      calc _ = s * ((s - t) / s * f y + t / s * f (y + s • d)) := by field_simp
        _ ≤ _ := this
    nlinarith [mul_le_mul_of_nonneg_left hms ht0.le]
  have hδ : 0 < f y - f (y + t • d) := sub_pos.2 hlt
  have h := key (t + (t * (f (y + t • d) - m) / (f y - f (y + t • d)) + 1))
    (by
      have := div_nonneg (mul_nonneg ht0.le
        (sub_nonneg.2 (hm t ht0.le))) hδ.le
      linarith)
  rw [add_sub_cancel_left, add_mul, div_mul_cancel₀ _ hδ.ne'] at h
  linarith

/-- The minimizers of a concave function on `K` form an extreme subset of `K`. -/
theorem ConcaveOn.isExtreme_setOf_isMinOn (hf : ConcaveOn ℝ K f) :
    IsExtreme ℝ K {x | x ∈ K ∧ IsMinOn f K x} := by
  refine ⟨fun x hx ↦ hx.1, fun x hx y hy z hz hzxy ↦ ⟨hx, ?_⟩⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzxy
  have hconc := hf.2 hx hy ha.le hb.le hab
  have hzx : f (a • x + b • y) ≤ f x := isMinOn_iff.1 hz.2 x hx
  have hzy : f (a • x + b • y) ≤ f y := isMinOn_iff.1 hz.2 y hy
  have hxz : f x ≤ f (a • x + b • y) := by
    simp only [smul_eq_mul] at hconc
    by_contra! hlt
    have h1 := mul_lt_mul_of_pos_left hlt ha
    have h2 := mul_le_mul_of_nonneg_left hzy hb.le
    have h3 : (a + b) * f (a • x + b • y) = f (a • x + b • y) := by rw [hab, one_mul]
    linarith
  exact isMinOn_iff.2 fun w hw ↦ hxz.trans (isMinOn_iff.1 hz.2 w hw)

variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]

/-- **Minimum of a concave function at an extreme point** ([HT, Theorem I.1][HT];
[Bauer's minimum principle][Bauer1958]): a lower semicontinuous concave function on a nonempty
compact convex set `K` of a Hausdorff locally convex space attains its minimum over `K` at an
extreme point of `K`. [HT] states it for concave `f : D → ℝ` on a compact convex `D ⊆ ℝⁿ`, and
its proof uses that a concave function on `ℝⁿ` is continuous. Some semicontinuity is needed: on
the closed unit disk there is a concave function without a minimum
(`ConvexAnalysis.exists_concaveOn_closedBall_forall_not_isMinOn`). -/
theorem ConcaveOn.exists_mem_extremePoints_isMinOn (hf : ConcaveOn ℝ K f)
    (hlsc : LowerSemicontinuousOn f K) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ x ∈ K.extremePoints ℝ, IsMinOn f K x := by
  obtain ⟨z, hz, hmin⟩ := hlsc.exists_isMinOn hne hK
  have hF : {x | x ∈ K ∧ IsMinOn f K x} = K ∩ f ⁻¹' Iic (f z) := by
    ext x
    refine ⟨fun hx ↦ ⟨hx.1, isMinOn_iff.1 hx.2 z hz⟩, fun hx ↦ ⟨hx.1, isMinOn_iff.2 fun w hw ↦
      (mem_Iic.1 hx.2).trans (isMinOn_iff.1 hmin w hw)⟩⟩
  have hFc : IsCompact {x | x ∈ K ∧ IsMinOn f K x} := hF ▸ hlsc.isCompact_inter_preimage_Iic hK _
  obtain ⟨x, hx⟩ := hFc.extremePoints_nonempty ⟨z, hz, hmin⟩
  exact ⟨x, (ConcaveOn.isExtreme_setOf_isMinOn hf).extremePoints_subset_extremePoints hx,
    (extremePoints_subset hx).2⟩

/-- **A continuous linear functional attains its minimum over a compact convex set at an extreme
point**, special case of [Bauer's minimum principle][Bauer1958]: the set is nonempty and lies in a
Hausdorff locally convex space. For the maximum of `ℓ` take `-ℓ`. -/
theorem exists_mem_extremePoints_isMinOn_of_isCompact (ℓ : E →L[ℝ] ℝ) (hKc : Convex ℝ K)
    (hK : IsCompact K) (hne : K.Nonempty) : ∃ x ∈ K.extremePoints ℝ, IsMinOn ℓ K x :=
  ConcaveOn.exists_mem_extremePoints_isMinOn ((ℓ : E →ₗ[ℝ] ℝ).concaveOn hKc)
    (ℓ.continuous.lowerSemicontinuous.lowerSemicontinuousOn K) hK hne

end ExtremePoints

section NoMinimum

open Metric

/-- On a strictly convex set, a function that is zero in the interior and has any nonpositive values
on the rest of the set is concave: no segment passes through a boundary point. -/
theorem concaveOn_ite_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    [DecidablePred (· ∈ interior s)] (hs : StrictConvex ℝ s) {g : E → ℝ} (hg : ∀ x ∈ s, g x ≤ 0) :
    ConcaveOn ℝ s fun x ↦ if x ∈ interior s then 0 else g x := by
  refine ⟨hs.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have key : ∀ z ∈ s, (if z ∈ interior s then 0 else g z) ≤ 0 := fun z hz ↦ by
    split_ifs
    exacts [le_rfl, hg z hz]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : a = 1 := by linarith
    simp
  rcases eq_or_ne x y with rfl | hxy
  · simp only [← add_smul, hab, one_smul, le_refl]
  · dsimp only
    rw [ite_eq_left (hs hx hy hxy ha hb hab)]
    simp only [smul_eq_mul]
    nlinarith [key x hx, key y hy]

/-- **[HT, Theorem I.1][HT] fails as stated**, for a concave function on a compact convex
set without any semicontinuity: on the closed unit disk, the function that is `0` in the open disk
and at `1`, and `-(re z + 1)` at the other points of the circle, is concave, but its infimum `-2` is
not attained. -/
theorem exists_concaveOn_closedBall_forall_not_isMinOn :
    ∃ f : ℂ → ℝ, ConcaveOn ℝ (closedBall 0 1) f ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ¬ IsMinOn f (closedBall 0 1) z := by
  classical
  let g : ℂ → ℝ := fun z ↦ if z = 1 then 0 else -(z.re + 1)
  have hre : ∀ z ∈ closedBall (0 : ℂ) 1, -1 ≤ z.re ∧ z.re ≤ 1 := fun z hz ↦
    abs_le.1 ((Complex.abs_re_le_norm z).trans (by simpa using hz))
  refine ⟨fun z ↦ if z ∈ interior (closedBall (0 : ℂ) 1) then 0 else g z,
    concaveOn_ite_mem_interior (strictConvex_closedBall ℝ 0 1) fun z hz ↦ ?_, fun z hz h ↦ ?_⟩
  · dsimp only [g]
    split_ifs
    exacts [le_rfl, by linarith [(hre z hz).1]]
  -- a point of the circle with a smaller value
  have key : ∀ t : ℝ, -1 ≤ t → t < 1 →
      (if z ∈ interior (closedBall (0 : ℂ) 1) then 0 else g z) ≤ -(t + 1) := by
    intro t ht ht1
    have hsq : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    have hn : ‖(⟨t, √(1 - t ^ 2)⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      nlinarith
    have := isMinOn_iff.1 h ⟨t, √(1 - t ^ 2)⟩ (by simp [hn])
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff (a := (⟨t, _⟩ : ℂ)), hn] at this
    have h1 : (⟨t, √(1 - t ^ 2)⟩ : ℂ) ≠ 1 := fun e ↦ ht1.ne (by simpa using congrArg Complex.re e)
    simpa [g, h1, interior_closedBall] using this
  have h0 := key 0 (by norm_num) one_pos
  by_cases hzi : z ∈ interior (closedBall (0 : ℂ) 1)
  · rw [ite_eq_left hzi] at h0
    linarith
  simp only [ite_eq_right hzi, g] at key h0
  split_ifs at key h0 with hz1
  · linarith
  have hlt : z.re < 1 := by
    refine (hre z hz).2.lt_of_ne fun e ↦ hz1 (Complex.ext e ?_)
    have h2 : ‖z‖ ≤ 1 := by simpa using hz
    have h3 := Complex.sq_norm z
    rw [Complex.normSq_apply, e] at h3
    have : z.im ^ 2 ≤ 0 := by nlinarith [norm_nonneg z]
    simpa using pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  linarith [key ((z.re + 1) / 2) (by linarith [(hre z hz).1]) (by linarith)]

end NoMinimum

section Polytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f : E → ℝ}

/-- **Minimum of a concave function on a polytope** ([HT, Section IV.4.2][HT], (15)): a concave
function on the convex hull of a finite nonempty set `s` attains its minimum over the hull at a
point of `s`. No continuity is needed. -/
theorem ConcaveOn.exists_mem_isMinOn_convexHull (hf : ConcaveOn ℝ (convexHull ℝ s) f)
    (hs : s.Finite) (hne : s.Nonempty) : ∃ v ∈ s, IsMinOn f (convexHull ℝ s) v := by
  obtain ⟨v, hv, hvmin⟩ := s.exists_min_image f hs hne
  refine ⟨v, hv, isMinOn_iff.2 fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := hf.exists_le_of_mem_convexHull (subset_convexHull ℝ s) hx
  exact (hvmin y hy).trans hyx

end Polytope

/-! ### Convex envelopes -/

section Envelope

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D D' : Set E} {f f' g φ : E → ℝ} {x z : E}

/-- The **convex minorants** of `f` on `D`: the functions that are convex on `D` and do not exceed
`f` on `D` (the convex subfunctionals of [HT, Section IV.4.3][HT]). -/
def convexMinorants (D : Set E) (f : E → ℝ) : Set (E → ℝ) :=
  {g | ConvexOn ℝ D g ∧ ∀ y ∈ D, g y ≤ f y}

/-- The **convex envelope** of `f` on `D` [HT, Definition IV.11][HT]: the pointwise supremum of
the convex minorants of `f` on `D`. It is the greatest convex minorant when `D` is convex and `f`
is bounded below on `D` (`ConvexAnalysis.convexOn_convexEnvelope`,
`ConvexAnalysis.convexEnvelope_le`, `ConvexAnalysis.le_convexEnvelope`); outside `D` its values
carry no meaning. -/
noncomputable def convexEnvelope (D : Set E) (f : E → ℝ) (x : E) : ℝ :=
  ⨆ g : convexMinorants D f, (g : E → ℝ) x

/-- A constant below `f` on a convex set is a convex minorant. -/
theorem const_mem_convexMinorants (hD : Convex ℝ D) {m : ℝ} (hm : ∀ y ∈ D, m ≤ f y) :
    (fun _ ↦ m) ∈ convexMinorants D f :=
  ⟨convexOn_const m hD, hm⟩

/-- A function bounded below on a convex set has a convex minorant. -/
theorem nonempty_convexMinorants (hD : Convex ℝ D) (hf : BddBelow (f '' D)) :
    (convexMinorants D f).Nonempty := by
  obtain ⟨m, hm⟩ := hf
  exact ⟨_, const_mem_convexMinorants hD fun y hy ↦ hm ⟨y, hy, rfl⟩⟩

/-- At a point of `D`, the values of the convex minorants are bounded by `f x`. -/
private theorem bddAbove_range_apply (hx : x ∈ D) :
    BddAbove (range fun g : convexMinorants D f ↦ (g : E → ℝ) x) :=
  ⟨f x, by rintro _ ⟨g, rfl⟩; exact g.2.2 x hx⟩

/-- Every convex minorant lies below the convex envelope on `D`. -/
theorem le_convexEnvelope (hg : g ∈ convexMinorants D f) (hx : x ∈ D) :
    g x ≤ convexEnvelope D f x :=
  le_ciSup (f := fun g : convexMinorants D f ↦ (g : E → ℝ) x) (bddAbove_range_apply hx) ⟨g, hg⟩

/-- The convex envelope does not exceed `f` on `D`, if `f` has a convex minorant on `D`. -/
theorem convexEnvelope_le_of_nonempty (hne : (convexMinorants D f).Nonempty)
    (hx : x ∈ D) : convexEnvelope D f x ≤ f x := by
  have := hne.to_subtype
  exact ciSup_le fun g ↦ g.2.2 x hx

/-- The convex envelope does not exceed `f` on `D`. -/
theorem convexEnvelope_le (hD : Convex ℝ D) (hf : BddBelow (f '' D)) (hx : x ∈ D) :
    convexEnvelope D f x ≤ f x :=
  convexEnvelope_le_of_nonempty (nonempty_convexMinorants hD hf) hx

/-- The convex envelope is convex on `D`, if `f` has a convex minorant on `D`. -/
theorem convexOn_convexEnvelope_of_nonempty (hne : (convexMinorants D f).Nonempty) :
    ConvexOn ℝ D (convexEnvelope D f) := by
  have := hne.to_subtype
  obtain ⟨g₀, hg₀⟩ := hne
  refine ⟨hg₀.1.1, fun x hx y hy a b ha hb hab ↦ ciSup_le fun g ↦ ?_⟩
  calc (g : E → ℝ) (a • x + b • y) ≤ a • (g : E → ℝ) x + b • (g : E → ℝ) y :=
        g.2.1.2 hx hy ha hb hab
    _ ≤ a • convexEnvelope D f x + b • convexEnvelope D f y := by
      simp only [smul_eq_mul]
      gcongr
      exacts [le_convexEnvelope g.2 hx, le_convexEnvelope g.2 hy]

/-- The convex envelope is convex on `D`. -/
theorem convexOn_convexEnvelope (hD : Convex ℝ D) (hf : BddBelow (f '' D)) :
    ConvexOn ℝ D (convexEnvelope D f) :=
  convexOn_convexEnvelope_of_nonempty (nonempty_convexMinorants hD hf)

/-- If `f` has a convex minorant on `D`, then the convex envelope is a convex minorant, so it is
the greatest one (`ConvexAnalysis.le_convexEnvelope`). -/
theorem convexEnvelope_mem_convexMinorants_of_nonempty (hne : (convexMinorants D f).Nonempty) :
    convexEnvelope D f ∈ convexMinorants D f :=
  ⟨convexOn_convexEnvelope_of_nonempty hne, fun _ hx ↦ convexEnvelope_le_of_nonempty hne hx⟩

/-- The convex envelope is a convex minorant, so it is the greatest one
(`ConvexAnalysis.le_convexEnvelope`). -/
theorem convexEnvelope_mem_convexMinorants (hD : Convex ℝ D) (hf : BddBelow (f '' D)) :
    convexEnvelope D f ∈ convexMinorants D f :=
  convexEnvelope_mem_convexMinorants_of_nonempty (nonempty_convexMinorants hD hf)

/-- **Characterization of the convex envelope**: a convex minorant `φ` of `f` on `D` that lies
above every convex minorant on `D` is the convex envelope on `D`. -/
theorem eqOn_convexEnvelope (hφ : φ ∈ convexMinorants D f)
    (hmax : ∀ g ∈ convexMinorants D f, ∀ x ∈ D, g x ≤ φ x) : EqOn φ (convexEnvelope D f) D :=
  fun x hx ↦ le_antisymm (le_convexEnvelope hφ hx)
    (hmax _ (convexEnvelope_mem_convexMinorants_of_nonempty ⟨φ, hφ⟩) x hx)

/-- The convex envelope of a function that is convex on `D` is the function itself on `D`. -/
theorem ConvexOn.eqOn_convexEnvelope (hf : ConvexOn ℝ D f) :
    EqOn f (convexEnvelope D f) D :=
  have hmem : f ∈ convexMinorants D f := ⟨hf, fun _ _ ↦ le_rfl⟩
  fun _ hx ↦ le_antisymm (le_convexEnvelope hmem hx) (convexEnvelope_le_of_nonempty ⟨f, hmem⟩ hx)

/-- The convex envelope is monotone in the function: if `f ≤ f'` on `D` and `f` has a convex
minorant on `D`, then `convexEnvelope D f ≤ convexEnvelope D f'` on `D`. -/
theorem convexEnvelope_mono (hne : (convexMinorants D f).Nonempty) (hff' : ∀ y ∈ D, f y ≤ f' y)
    (hx : x ∈ D) : convexEnvelope D f x ≤ convexEnvelope D f' x :=
  le_convexEnvelope ⟨convexOn_convexEnvelope_of_nonempty hne,
    fun y hy ↦ (convexEnvelope_le_of_nonempty hne hy).trans (hff' y hy)⟩ hx

/-- The convex envelope is idempotent: the envelope of the envelope is the envelope on `D`. -/
theorem convexEnvelope_convexEnvelope (hne : (convexMinorants D f).Nonempty) (hx : x ∈ D) :
    convexEnvelope D (convexEnvelope D f) x = convexEnvelope D f x :=
  ((ConvexOn.eqOn_convexEnvelope (convexOn_convexEnvelope_of_nonempty hne)) hx).symm

/-- The convex envelope of `f` on a convex set `D` has the same infimum on `D` as `f`
([HT, Theorem IV.4 a)][HT], with the infimum in place of the minimum). -/
theorem isGLB_image_convexEnvelope (hD : Convex ℝ D) {m : ℝ} (hm : IsGLB (f '' D) m) :
    IsGLB (convexEnvelope D f '' D) m := by
  have hmin : ∀ y ∈ D, m ≤ f y := fun y hy ↦ hm.1 ⟨y, hy, rfl⟩
  refine ⟨?_, fun c hc ↦ hm.2 ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact le_convexEnvelope (const_mem_convexMinorants hD hmin) hy
  · rintro _ ⟨y, hy, rfl⟩
    exact (hc ⟨y, hy, rfl⟩).trans (convexEnvelope_le hD ⟨m, hm.1⟩ hy)

/-- At a minimizer `z` of `f` on a convex set `D`, the convex envelope equals `f`
([HT, Theorem IV.4][HT]). -/
theorem convexEnvelope_eq_of_isMinOn (hD : Convex ℝ D) (hz : z ∈ D) (hmin : IsMinOn f D z) :
    convexEnvelope D f z = f z :=
  le_antisymm (convexEnvelope_le hD ⟨f z, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩ hz)
    (le_convexEnvelope (g := fun _ ↦ f z) (const_mem_convexMinorants hD fun _ hy ↦ hmin hy) hz)

/-- Every minimizer of `f` on a convex set `D` minimizes the convex envelope on `D`, with the
same value ([HT, Theorem IV.4][HT]: `min φ(D) = min f(D)` and `argmin φ(D) ⊇ argmin f(D)`). -/
theorem isMinOn_convexEnvelope_of_isMinOn (hD : Convex ℝ D) (hz : z ∈ D)
    (hmin : IsMinOn f D z) : IsMinOn (convexEnvelope D f) D z := by
  refine isMinOn_iff.2 fun y hy ↦ ?_
  rw [convexEnvelope_eq_of_isMinOn hD hz hmin]
  exact le_convexEnvelope (g := fun _ ↦ f z) (const_mem_convexMinorants hD fun _ hy ↦ hmin hy) hy

open Classical in
/-- The convex envelope agrees with `f` at the extreme points of `D`, if `f` is bounded below on
the convex set `D` ([HT, Corollary IV.4][HT], there for lower semicontinuous `f` on a compact
`D`). -/
theorem convexEnvelope_eq_of_mem_extremePoints (hD : Convex ℝ D) (hf : BddBelow (f '' D))
    (hx : x ∈ D.extremePoints ℝ) : convexEnvelope D f x = f x := by
  obtain ⟨m, hm⟩ := hf
  have hmf : ∀ y ∈ D, m ≤ f y := fun y hy ↦ hm ⟨y, hy, rfl⟩
  have hmx : m ≤ f x := hmf x hx.1
  set g : E → ℝ := fun y ↦ if y = x then f x else m with hg_def
  have hgm : ∀ y, m ≤ g y := fun y ↦ by
    simp only [hg_def]
    split_ifs
    exacts [hmx, le_rfl]
  have hg : g ∈ convexMinorants D f := by
    refine ⟨⟨hD, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩, fun y hy ↦ ?_⟩
    · simp only [smul_eq_mul]
      by_cases hxe : a • y₁ + b • y₂ = x
      · rcases ha.eq_or_lt with rfl | ha'
        · rw [zero_add] at hab
          subst hab
          rw [zero_smul, zero_add, one_smul] at hxe
          simp [hxe]
        rcases hb.eq_or_lt with rfl | hb'
        · rw [add_zero] at hab
          subst hab
          rw [zero_smul, add_zero, one_smul] at hxe
          simp [hxe]
        have hmem : x ∈ openSegment ℝ y₁ y₂ := ⟨a, b, ha', hb', hab, hxe⟩
        have h₁ : y₁ = x := hx.2 hy₁ hy₂ hmem
        have h₂ : y₂ = x := hx.2 hy₂ hy₁ (openSegment_symm ℝ y₁ y₂ ▸ hmem)
        rw [show g (a • y₁ + b • y₂) = f x by simp [hg_def, hxe]]
        simp only [hg_def, h₁, h₂, ite_true]
        rw [← add_mul, hab, one_mul]
      · calc g (a • y₁ + b • y₂) = m := by simp [hg_def, hxe]
          _ = a * m + b * m := by rw [← add_mul, hab, one_mul]
          _ ≤ a * g y₁ + b * g y₂ := by gcongr <;> exact hgm _
    · simp only [hg_def]
      split_ifs with hyx
      exacts [hyx ▸ le_rfl, hmf y hy]
  refine le_antisymm (convexEnvelope_le hD ⟨m, hm⟩ hx.1) ?_
  simpa [hg_def] using le_convexEnvelope hg hx.1

/-- The convex envelope on a smaller convex set is larger: if `D' ⊆ D` and `x ∈ D'`, then
`convexEnvelope D f x ≤ convexEnvelope D' f x`. -/
theorem convexEnvelope_le_convexEnvelope_of_subset (hD : Convex ℝ D) (hf : BddBelow (f '' D))
    (hD' : Convex ℝ D') (h : D' ⊆ D) (hx : x ∈ D') :
    convexEnvelope D f x ≤ convexEnvelope D' f x :=
  le_convexEnvelope ⟨(convexOn_convexEnvelope hD hf).subset h hD',
    fun _ hy ↦ convexEnvelope_le hD hf (h hy)⟩ hx

/-- The convex envelope of a sum is at least the sum of the convex envelopes. -/
theorem add_convexEnvelope_le (hD : Convex ℝ D) (hf : BddBelow (f '' D))
    (hf' : BddBelow (f' '' D)) (hx : x ∈ D) :
    convexEnvelope D f x + convexEnvelope D f' x ≤ convexEnvelope D (f + f') x :=
  le_convexEnvelope (g := convexEnvelope D f + convexEnvelope D f')
    ⟨(convexOn_convexEnvelope hD hf).add (convexOn_convexEnvelope hD hf'), fun _ hy ↦
      add_le_add (convexEnvelope_le hD hf hy) (convexEnvelope_le hD hf' hy)⟩ hx

/-- **The convex envelope of a nonnegative multiple**: for `c ≥ 0`, the envelope of `c f` on `D`
is `c` times the envelope of `f`, if `f` has a convex minorant on `D` (then `D` is convex). -/
theorem convexEnvelope_const_mul (hne : (convexMinorants D f).Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ D) : convexEnvelope D (fun y ↦ c * f y) x = c * convexEnvelope D f x := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_mul]
    obtain ⟨g, hg, -⟩ := hne
    exact ((ConvexOn.eqOn_convexEnvelope (convexOn_const 0 hg.1)) hx).symm
  have hmem : (fun y ↦ c * convexEnvelope D f y) ∈ convexMinorants D fun y ↦ c * f y :=
    ⟨(convexOn_convexEnvelope_of_nonempty hne).smul hc.le, fun y hy ↦
      mul_le_mul_of_nonneg_left (convexEnvelope_le_of_nonempty hne hy) hc.le⟩
  refine le_antisymm ?_ (le_convexEnvelope hmem hx)
  have hsub : (fun y ↦ c⁻¹ * convexEnvelope D (fun y ↦ c * f y) y) ∈ convexMinorants D f :=
    ⟨(convexOn_convexEnvelope_of_nonempty ⟨_, hmem⟩).smul (inv_nonneg.2 hc.le), fun y hy ↦ by
      have := convexEnvelope_le_of_nonempty ⟨_, hmem⟩ hy
      rw [inv_mul_le_iff₀ hc]
      exact this⟩
  have := le_convexEnvelope hsub hx
  rwa [inv_mul_le_iff₀ hc] at this

/-- **The convex envelope of a nonpositive multiple**: for `c ≤ 0`, the envelope of `c f` on `D`
is `-c` times the envelope of `-f`, if `-f` has a convex minorant on `D`. -/
theorem convexEnvelope_const_mul_of_nonpos (hne : (convexMinorants D fun y ↦ -f y).Nonempty)
    {c : ℝ} (hc : c ≤ 0) (hx : x ∈ D) :
    convexEnvelope D (fun y ↦ c * f y) x = -c * convexEnvelope D (fun y ↦ -f y) x := by
  rw [← convexEnvelope_const_mul hne (neg_nonneg.2 hc) hx]
  simp only [neg_mul_neg]

/-- An affine function is convex on every convex set. -/
private theorem convexOn_affineMap (h : E →ᵃ[ℝ] ℝ) (hD : Convex ℝ D) : ConvexOn ℝ D h :=
  ⟨hD, fun _ _ _ _ _ _ _ _ hab ↦ (Convex.combo_affine_apply hab).le⟩

/-- An affine function is concave on every convex set. -/
private theorem concaveOn_affineMap (h : E →ᵃ[ℝ] ℝ) (hD : Convex ℝ D) : ConcaveOn ℝ D h :=
  ⟨hD, fun _ _ _ _ _ _ _ _ hab ↦ (Convex.combo_affine_apply hab).ge⟩

/-- Adding an affine function `h` commutes with the convex envelope ([HT, Theorem IV.9][HT], there
for lower semicontinuous `f` on a compact `D`). -/
theorem convexEnvelope_add_affineMap (hD : Convex ℝ D) (hf : BddBelow (f '' D))
    (h : E →ᵃ[ℝ] ℝ) (hx : x ∈ D) :
    convexEnvelope D (fun y ↦ f y + h y) x = convexEnvelope D f x + h x := by
  have hmem : (fun y ↦ convexEnvelope D f y + h y) ∈ convexMinorants D fun y ↦ f y + h y :=
    ⟨(convexOn_convexEnvelope hD hf).add (convexOn_affineMap h hD),
      fun y hy ↦ add_le_add_left (convexEnvelope_le hD hf hy) _⟩
  have hne : (convexMinorants D fun y ↦ f y + h y).Nonempty := ⟨_, hmem⟩
  refine le_antisymm ?_ (le_convexEnvelope hmem hx |>.trans_eq' ?_)
  · have hsub : (fun y ↦ convexEnvelope D (fun y ↦ f y + h y) y - h y) ∈ convexMinorants D f :=
      ⟨(convexOn_convexEnvelope_of_nonempty hne).sub (concaveOn_affineMap h hD), fun y hy ↦ by
        have := convexEnvelope_le_of_nonempty hne hy
        linarith⟩
    have := le_convexEnvelope hsub hx
    linarith
  · rfl

end Envelope

/-! ### Convex envelopes on polytopes and simplices -/

section Simplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] {v : ι → E}
  {f : E → ℝ} {x : E}

/-- A concave function on the convex hull of finitely many points is bounded below there. -/
theorem ConcaveOn.bddBelow_image_convexHull_range (hf : ConcaveOn ℝ (convexHull ℝ (range v)) f) :
    BddBelow (f '' convexHull ℝ (range v)) :=
  hf.bddBelow_convexHull (subset_convexHull ℝ _) ((finite_range v).image f).bddBelow

/-- **The convex envelope of a concave function on a polytope** ([HT, Theorem IV.6][HT],
[Falk–Hoffman][FalkHoffman1976]): if `f` is concave on the convex hull of finitely many points
`v i`, then the convex envelope at a point `x` of the hull is the infimum of the values
`∑ i, w i * f (v i)` over all weights `w ≥ 0`, `∑ i, w i = 1`, with `∑ i, w i • v i = x`. The
points `v i` need not be the vertices; [HT] takes the vertices and writes a minimum. -/
theorem isGLB_convexEnvelope_convexHull (hf : ConcaveOn ℝ (convexHull ℝ (range v)) f)
    (hx : x ∈ convexHull ℝ (range v)) :
    IsGLB ((fun w : ι → ℝ ↦ ∑ i, w i * f (v i)) ''
      {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x})
      (convexEnvelope (convexHull ℝ (range v)) f x) := by
  set H := convexHull ℝ (range v)
  have hH : Convex ℝ H := convex_convexHull ℝ _
  have hb := ConcaveOn.bddBelow_image_convexHull_range hf
  set φ := convexEnvelope H f
  -- the value set at a point `y`
  set T : E → Set ℝ := fun y ↦ (fun w : ι → ℝ ↦ ∑ i, w i * f (v i)) ''
    {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y} with hT
  obtain ⟨m, hm⟩ := hb
  have hvH : ∀ i, v i ∈ H := fun i ↦ subset_convexHull ℝ _ (mem_range_self i)
  have hTne : ∀ y ∈ H, (T y).Nonempty := fun y hy ↦ by
    obtain ⟨w, hw⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hy
    exact ⟨_, w, hw, rfl⟩
  have hTb : ∀ y, BddBelow (T y) := fun y ↦ ⟨m, by
    rintro _ ⟨w, ⟨hw0, hw1, -⟩, rfl⟩
    calc m = ∑ i, w i * m := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, w i * f (v i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hm ⟨v i, hvH i, rfl⟩) (hw0 i)⟩
  -- the infimum `ψ` is a convex minorant
  set ψ : E → ℝ := fun y ↦ sInf (T y)
  have hψf : ∀ y ∈ H, ψ y ≤ f y := fun y hy ↦ by
    obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hy
    refine (csInf_le (hTb _) ⟨w, ⟨hw0, hw1, rfl⟩, rfl⟩).trans ?_
    have := hf.le_map_sum (t := Finset.univ) (w := w) (p := v) (fun i _ ↦ hw0 i) hw1
      fun i _ ↦ hvH i
    simpa [smul_eq_mul] using this
  have hψ : ψ ∈ convexMinorants H f := by
    refine ⟨⟨hH, fun y hy z hz a b ha hb hab ↦ ?_⟩, hψf⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨w, ⟨hw0, hw1, hwy⟩, rfl⟩, hwε⟩ :=
      exists_lt_of_csInf_lt (hTne y hy) (lt_add_of_pos_right (ψ y) hε)
    obtain ⟨_, ⟨u, ⟨hu0, hu1, huz⟩, rfl⟩, huε⟩ :=
      exists_lt_of_csInf_lt (hTne z hz) (lt_add_of_pos_right (ψ z) hε)
    have hmem : ∑ i, (a * w i + b * u i) * f (v i) ∈ T (a • y + b • z) := by
      refine ⟨fun i ↦ a * w i + b * u i,
        ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw0 i)) (mul_nonneg hb (hu0 i)), ?_, ?_⟩, rfl⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hu1]
        linarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hwy, huz]
    calc ψ (a • y + b • z) ≤ ∑ i, (a * w i + b * u i) * f (v i) := csInf_le (hTb _) hmem
      _ = a * ∑ i, w i * f (v i) + b * ∑ i, u i * f (v i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ a * (ψ y + ε) + b * (ψ z + ε) := by gcongr
      _ = a • ψ y + b • ψ z + ε := by
        simp only [smul_eq_mul]
        linear_combination ε * hab
  refine ⟨?_, fun c hc ↦ (le_csInf (hTne x hx) hc).trans (le_convexEnvelope hψ hx)⟩
  -- Jensen's inequality for the envelope
  rintro _ ⟨w, ⟨hw0, hw1, rfl⟩, rfl⟩
  have hφ := convexOn_convexEnvelope hH ⟨m, hm⟩
  calc φ (∑ i, w i • v i) ≤ ∑ i, w i • φ (v i) :=
        hφ.map_sum_le (t := Finset.univ) (fun i _ ↦ hw0 i) hw1 fun i _ ↦ hvH i
    _ ≤ ∑ i, w i * f (v i) := Finset.sum_le_sum fun i _ ↦ by
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (convexEnvelope_le hH ⟨m, hm⟩ (hvH i)) (hw0 i)

/-- **The convex envelope of a concave function on a polytope** ([HT, Theorem IV.6][HT],
(29)), with the minimum attained: if `f` is concave on the convex hull of finitely many points
`v i` and `x` lies in the hull, then there are weights `w ≥ 0`, `∑ i, w i = 1`, representing `x` as
`∑ i, w i • v i`, at which the convex envelope at `x` equals `∑ i, w i * f (v i)`; by
`ConvexAnalysis.isGLB_convexEnvelope_convexHull` this is the least such value. -/
theorem exists_convexEnvelope_convexHull_eq_sum_mul
    (hf : ConcaveOn ℝ (convexHull ℝ (range v)) f) (hx : x ∈ convexHull ℝ (range v)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x ∧
      convexEnvelope (convexHull ℝ (range v)) f x = ∑ i, w i * f (v i) := by
  set A := {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x}
  obtain ⟨w₀, hw₀⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hx
  set L := Fintype.linearCombination ℝ v
  have hL : ∀ w, L w = ∑ i, w i • v i := fun w ↦ Fintype.linearCombination_apply ℝ v w
  -- the weights representing `x` form a compact set
  have hAc : IsCompact A := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {w : ι → ℝ | ∀ i, 0 ≤ w i} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : ι → ℝ | ∑ i, w i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
      have h3 : IsClosed {w : ι → ℝ | ∑ i, w i • v i = x} := by
        have : {w : ι → ℝ | ∑ i, w i • v i = x} = (fun w ↦ w - w₀) ⁻¹' (LinearMap.ker L) := by
          ext w
          simp [hL, sub_smul, Finset.sum_sub_distrib, hw₀.2.2, sub_eq_zero]
        rw [this]
        exact (LinearMap.ker L).isClosed_of_finiteDimensional.preimage
          (continuous_id.sub continuous_const)
      exact h1.inter (h2.inter h3)
    · rintro w ⟨hw0, hw1, -⟩
      refine ⟨hw0, fun i ↦ ?_⟩
      calc w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ i)
        _ = 1 := hw1
  obtain ⟨w, hwA, hmin⟩ := hAc.exists_isMinOn ⟨w₀, hw₀⟩
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const).continuousOn
  have hleast : IsLeast ((fun w : ι → ℝ ↦ ∑ i, w i * f (v i)) '' A) (∑ i, w i * f (v i)) :=
    ⟨⟨w, hwA, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact isMinOn_iff.1 hmin u hu⟩
  exact ⟨w, hwA.1, hwA.2.1, hwA.2.2,
    (isGLB_convexEnvelope_convexHull hf hx).unique hleast.isGLB⟩

/-- **The convex envelope of a concave function on a simplex** ([HT, Theorem IV.7][HT], after
[Falk–Hoffman][FalkHoffman1976] and [Horst][Horst1976]): if the
points `v i` are affinely independent and `f` is concave on their convex hull, then the convex
envelope is the affine interpolation of the vertex values in barycentric coordinates,
`convexEnvelope (convexHull ℝ (range v)) f (∑ i, w i • v i) = ∑ i, w i * f (v i)` for all
weights `w ≥ 0` with `∑ i, w i = 1` ((30'') in [HT]). -/
theorem convexEnvelope_convexHull_sum_smul (hv : AffineIndependent ℝ v)
    (hf : ConcaveOn ℝ (convexHull ℝ (range v)) f) {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    convexEnvelope (convexHull ℝ (range v)) f (∑ i, w i • v i) = ∑ i, w i * f (v i) := by
  have hx : ∑ i, w i • v i ∈ convexHull ℝ (range v) :=
    mem_convexHull_range_iff_exists_sum_smul.2 ⟨w, hw0, hw1, rfl⟩
  have hglb := isGLB_convexEnvelope_convexHull hf hx
  have hset : ((fun u : ι → ℝ ↦ ∑ i, u i * f (v i)) ''
      {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ ∑ i, u i • v i = ∑ i, w i • v i}) =
        {∑ i, w i * f (v i)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨w, ⟨hw0, hw1, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨u, ⟨-, hu1, hu⟩, rfl⟩
    have := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).1 hv u w hu1 hw1 (by
      rw [Finset.univ.affineCombination_eq_linear_combination v u hu1,
        Finset.univ.affineCombination_eq_linear_combination v w hw1, hu])
    rw [this]
  rw [hset] at hglb
  exact hglb.unique isGLB_singleton

/-- On a simplex, the convex envelope of a concave function is affine: it is concave as well as
convex (`ConvexAnalysis.convexOn_convexEnvelope`) on the simplex ([HT, Theorem IV.7][HT]). -/
theorem concaveOn_convexEnvelope_convexHull (hv : AffineIndependent ℝ v)
    (hf : ConcaveOn ℝ (convexHull ℝ (range v)) f) :
    ConcaveOn ℝ (convexHull ℝ (range v)) (convexEnvelope (convexHull ℝ (range v)) f) := by
  refine ⟨convex_convexHull ℝ _, fun y hy z hz a b ha hb hab ↦ le_of_eq ?_⟩
  obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hy
  obtain ⟨u, hu0, hu1, rfl⟩ := mem_convexHull_range_iff_exists_sum_smul.1 hz
  have hcomb : a • ∑ i, w i • v i + b • ∑ i, u i • v i = ∑ i, (a * w i + b * u i) • v i := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hsum : ∑ i, (a * w i + b * u i) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hu1]
    linarith
  rw [hcomb, convexEnvelope_convexHull_sum_smul hv hf hw0 hw1,
    convexEnvelope_convexHull_sum_smul hv hf hu0 hu1,
    convexEnvelope_convexHull_sum_smul hv hf
      (fun i ↦ add_nonneg (mul_nonneg ha (hw0 i)) (mul_nonneg hb (hu0 i))) hsum,
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Simplex

/-! ### Intervals and boxes -/

section Box

/-- **The convex envelope of a concave function on an interval** is the secant through the
endpoints ([HT, Section IV.4.3][HT], after Theorem IV.7). -/
theorem convexEnvelope_Icc {a b t : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f)
    (ht : t ∈ Icc a b) :
    convexEnvelope (Icc a b) f t = ((b - t) * f a + (t - a) * f b) / (b - a) := by
  have hrange : convexHull ℝ (range ![a, b]) = Icc a b := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
      convexHull_pair, segment_eq_Icc hab.le]
  have hba : 0 < b - a := sub_pos.2 hab
  have hv : AffineIndependent ℝ ![a, b] := affineIndependent_of_ne ℝ hab.ne
  set w : Fin 2 → ℝ := ![(b - t) / (b - a), (t - a) / (b - a)]
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i
    · exact div_nonneg (sub_nonneg.2 ht.2) hba.le
    · exact div_nonneg (sub_nonneg.2 ht.1) hba.le
  have hw1 : ∑ i, w i = 1 := by
    simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have hwt : ∑ i, w i • ![a, b] i = t := by
    simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp
    ring
  have := convexEnvelope_convexHull_sum_smul hv (hrange ▸ hf) hw0 hw1
  rw [hwt, hrange] at this
  rw [this]
  simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, AddCommGroup (F i)]
  [∀ i, Module ℝ (F i)]

/-- **The convex envelope of a separable function on a product** ([HT, Theorem IV.8][HT],
[Falk][Falk1969]): on a product `univ.pi I` of convex sets on which the summands `f i` are bounded
below, the convex envelope of `y ↦ ∑ i, f i (y i)` is the sum of the convex envelopes of the
summands. [HT] states it for lower semicontinuous summands on rectangles. -/
theorem convexEnvelope_pi_sum {I : ∀ i, Set (F i)} {f : ∀ i, F i → ℝ} (hI : ∀ i, Convex ℝ (I i))
    (hf : ∀ i, BddBelow (f i '' I i)) {x : ∀ i, F i} (hx : x ∈ univ.pi I) :
    convexEnvelope (univ.pi I) (fun y ↦ ∑ i, f i (y i)) x =
      ∑ i, convexEnvelope (I i) (f i) (x i) := by
  classical
  have hpi : Convex ℝ (univ.pi I) := convex_pi fun i _ ↦ hI i
  set φ : ∀ i, F i → ℝ := fun i ↦ convexEnvelope (I i) (f i)
  -- the sum of the envelopes is a convex minorant
  have hsum : (fun y : ∀ i, F i ↦ ∑ i, φ i (y i)) ∈
      convexMinorants (univ.pi I) (fun y ↦ ∑ i, f i (y i)) := by
    refine ⟨⟨hpi, fun y hy z hz a b ha hb hab ↦ ?_⟩, fun y hy ↦
      Finset.sum_le_sum fun i _ ↦ convexEnvelope_le (hI i) (hf i) (hy i (mem_univ i))⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (convexOn_convexEnvelope (hI i) (hf i)).2 (hy i (mem_univ i)) (hz i (mem_univ i)) ha
      hb hab
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
  refine le_antisymm ?_ (le_convexEnvelope hsum hx)
  -- every convex minorant lies below the sum of the envelopes
  have hle : ∀ g ∈ convexMinorants (univ.pi I) (fun y ↦ ∑ i, f i (y i)), ∀ y ∈ univ.pi I,
      g y ≤ ∑ i, φ i (y i) := by
    intro g hg
    suffices ∀ s : Finset ι, ∀ y ∈ univ.pi I,
        g y ≤ ∑ i, if i ∈ s then φ i (y i) else f i (y i) by
      intro y hy
      simpa using this Finset.univ y hy
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hg.2
    | insert j s hj ih =>
      intro y hy
      -- the terms with index `≠ j`
      set R : (∀ i, F i) → ℝ := fun y ↦
        ∑ i ∈ Finset.univ.erase j, if i ∈ s then φ i (y i) else f i (y i)
      have hRupd : ∀ t, R (update y j t) = R y := fun t ↦
        Finset.sum_congr rfl fun i hi ↦ by
          rw [update_of_ne (Finset.ne_of_mem_erase hi)]
      have hupd_mem : ∀ t ∈ I j, update y j t ∈ univ.pi I := fun t ht i _ ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simpa using ht
        · rw [update_of_ne hij]
          exact hy i (mem_univ i)
      -- the section `t ↦ g (update y j t) - R y` is a convex minorant of `f j`
      have hsec : (fun t ↦ g (update y j t) - R y) ∈ convexMinorants (I j) (f j) := by
        refine ⟨⟨hI j, fun t ht r hr a b ha hb hab ↦ ?_⟩, fun t ht ↦ ?_⟩
        · have hupd : update y j (a • t + b • r) = a • update y j t + b • update y j r := by
            ext i
            rcases eq_or_ne i j with rfl | hij
            · simp
            · simp [update_of_ne hij, ← add_smul, hab]
          have := hg.1.2 (hupd_mem t ht) (hupd_mem r hr) ha hb hab
          simp only [smul_eq_mul] at this ⊢
          rw [hupd]
          linear_combination this + R y * hab
        · have := ih _ (hupd_mem t ht)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self] at this
          simp only [hj, ↓reduceIte] at this
          have hR : (∑ i ∈ Finset.univ.erase j,
              if i ∈ s then φ i (update y j t i) else f i (update y j t i)) = R y :=
            hRupd t
          rw [hR] at this
          linarith
      have h₁ := le_convexEnvelope hsec (hy j (mem_univ j))
      simp only [update_eq_self] at h₁
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      have hR' : (∑ i ∈ Finset.univ.erase j,
          if i ∈ insert j s then φ i (y i) else f i (y i)) = R y :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.ne_of_mem_erase hi, false_or]
      rw [hR']
      linarith
  exact hle _ (convexEnvelope_mem_convexMinorants_of_nonempty ⟨_, hsum⟩) x hx

/-- **The convex envelope of a separable concave function on a box** is the sum of the secants
of the summands ([HT, Theorem IV.8][HT] with [HT, Theorem IV.7][HT]). -/
theorem convexEnvelope_pi_Icc_sum {a b : ι → ℝ} {f : ι → ℝ → ℝ} (hab : ∀ i, a i < b i)
    (hf : ∀ i, ConcaveOn ℝ (Icc (a i) (b i)) (f i)) {x : ι → ℝ} (hx : x ∈ Icc a b) :
    convexEnvelope (Icc a b) (fun y ↦ ∑ i, f i (y i)) x =
      ∑ i, ((b i - x i) * f i (a i) + (x i - a i) * f i (b i)) / (b i - a i) := by
  have hb : ∀ i, BddBelow (f i '' Icc (a i) (b i)) := fun i ↦
    ⟨min (f i (a i)) (f i (b i)), by
      rintro _ ⟨t, ht, rfl⟩
      exact (hf i).min_le_of_mem_Icc (left_mem_Icc.2 (hab i).le) (right_mem_Icc.2 (hab i).le) ht⟩
  rw [← pi_univ_Icc] at hx ⊢
  rw [convexEnvelope_pi_sum (fun i ↦ convex_Icc _ _) hb hx]
  exact Finset.sum_congr rfl fun i _ ↦ convexEnvelope_Icc (hab i) (hf i) (hx i (mem_univ i))

end Box

end ConvexAnalysis
