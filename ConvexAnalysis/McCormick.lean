/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BranchAndBound
public import ConvexAnalysis.ConcaveMinimization
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Data.Matrix.Mul

/-!
# McCormick relaxations of bilinear functions

The product `x y` on a rectangle `[l₁, u₁] × [l₂, u₂]` has the convex envelope
`max (l₂ x + l₁ y - l₁ l₂) (u₂ x + u₁ y - u₁ u₂)` and the concave envelope
`min (u₂ x + l₁ y - l₁ u₂) (l₂ x + u₁ y - u₁ l₂)`, the **McCormick envelopes**. Both differ from
`x y` by at most a quarter of the area of the rectangle, with equality at its center. Replacing
each product `x i * x j` of a function `g x + ∑ i, ∑ j, A i j * (x i * x j)` on a box by its
McCormick envelope (the convex one for `A i j ≥ 0`, the concave one otherwise) gives a convex
underestimator, the **McCormick relaxation**, whose gap is at most
`∑ i, ∑ j, |A i j| (u i - l i) (u j - l j) / 4`. As the boxes shrink, the gap vanishes like the
square of their diameter: the relaxation is a box relaxation in the sense of
`ConvexAnalysis.BranchAndBound.IsBoxRelaxation`, so spatial branch and bound with these bounds
converges by the theory of `ConvexAnalysis.BranchAndBound`. Finally, a function concave in each
variable, in particular a bilinear one, attains its minimum over a product of polytopes at a pair
of vertices.

## Main definitions

* `ConvexAnalysis.mcCormickLower l₁ u₁ l₂ u₂ x y`, `ConvexAnalysis.mcCormickUpper l₁ u₁ l₂ u₂ x y`:
  the **McCormick under- and overestimators** of `x y` on `[l₁, u₁] × [l₂, u₂]`.
* `ConvexAnalysis.mcCormickTerm a l₁ u₁ l₂ u₂ x y`: the convex envelope of `a x y` built from
  them, `a` times the lower one for `a ≥ 0` and `a` times the upper one for `a < 0`.
* `ConvexAnalysis.mcCormickRelaxation g A l u`: the **McCormick relaxation** of
  `g x + ∑ i, ∑ j, A i j * (x i * x j)` on the box `Icc l u`, term by term.
* `ConvexAnalysis.BranchAndBound.mcCormickBound D g A a b`: the lower bound of **spatial branch and
  bound** on the longest-edge bisection tree of `Icc a b`, the infimum of the McCormick relaxation
  of the box of the node over its feasible part
  (`ConvexAnalysis.BranchAndBound.relaxationBoxBound`).

## Main statements

* `ConvexAnalysis.convexEnvelope_fst_mul_snd`, `ConvexAnalysis.convexEnvelope_neg_fst_mul_snd`:
  on `[l₁, u₁] × [l₂, u₂]`, the convex envelope of `x y` is `mcCormickLower`, and the concave
  envelope (the negative of the convex envelope of `-x y`) is `mcCormickUpper`
  ([HT, Proposition X.17][HT]; McCormick [McCormick1976], Al-Khayyal–Falk [AlKhayyalFalk1983]).
* `ConvexAnalysis.convexEnvelope_apply_mul_apply`,
  `ConvexAnalysis.convexEnvelope_neg_apply_mul_apply`: the same for `x i * x j` on a box in
  `ι → ℝ` (`i ≠ j`; for the concave envelope also `i = j`, the secant of `x i ^ 2`);
  `ConvexAnalysis.convexEnvelope_mul_fst_mul_snd`,
  `ConvexAnalysis.convexEnvelope_mul_apply_mul_apply`: the convex envelope of `a x y` is the
  McCormick term, for every sign of `a` (with `ConvexAnalysis.convexEnvelope_const_mul` and
  `ConvexAnalysis.convexEnvelope_const_mul_of_nonpos`).
* `ConvexAnalysis.mul_sub_convexEnvelope_le`, `ConvexAnalysis.isMaxOn_mul_sub_convexEnvelope`,
  `ConvexAnalysis.mul_sub_convexEnvelope_center`, and
  `ConvexAnalysis.neg_convexEnvelope_neg_sub_mul_le`,
  `ConvexAnalysis.isMaxOn_neg_convexEnvelope_neg_sub_mul`,
  `ConvexAnalysis.neg_convexEnvelope_neg_sub_mul_center`: the **maximal gap** between `x y` and
  either envelope is `(u₁ - l₁) (u₂ - l₂) / 4`, attained at the center.
* `ConvexAnalysis.convexOn_mcCormickRelaxation`, `ConvexAnalysis.mcCormickRelaxation_le`,
  `ConvexAnalysis.sub_mcCormickRelaxation_le`: the McCormick relaxation is convex on the box (for
  `g` convex there), lies below the function, and its gap is at most
  `∑ i, ∑ j, |A i j| (u i - l i) (u j - l j) / 4`;
  `ConvexAnalysis.mcCormickRelaxation_le_convexEnvelope`,
  `ConvexAnalysis.sub_convexEnvelope_le_of_bilinear`: it lies below the convex envelope, which
  therefore has the same gap bound.
* `ConvexAnalysis.exists_mcCormickRelaxation_lt_convexEnvelope`,
  `ConvexAnalysis.exists_convexOn_mcCormickRelaxation_lt_convexEnvelope`: the relaxation is not the
  convex envelope in general, not even of a convex function such as `(x₀ - x₁)²`, and the gap
  bound is sharp.
* `ConvexAnalysis.sum_sum_mul_mul_eq_dotProduct_mulVec`: the objective
  `∑ i, ∑ j, A i j * (x i * x j)` is the quadratic form `x ⬝ᵥ A *ᵥ x`.
* `ConvexAnalysis.BranchAndBound.isBoxRelaxation_mcCormick`: the McCormick relaxation is a box
  relaxation with the gap `(∑ i, ∑ j, |A i j|) / 4 · diam²`.
* `ConvexAnalysis.BranchAndBound.isLowerBound_mcCormickBound`,
  `ConvexAnalysis.BranchAndBound.isConsistent_mcCormickBound`: for `g` continuous on the box, the
  McCormick bounds are valid and consistent;
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_mcCormick`,
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_mcCormick`,
  `ConvexAnalysis.BranchAndBound.exists_incumbent_sub_bound_le_mcCormick`: **convergence of
  spatial branch and bound** with McCormick bounds over a closed subset of the box: the bounds and
  the incumbent values tend to the minimum, every cluster point of the evaluated points is a
  global minimizer, and the stopping test holds after finitely many steps (compare
  [HT, Proposition X.18][HT]); `ConvexAnalysis.BranchAndBound.isRun_mcCormick`: such runs exist;
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_of_le_incumbent_mcCormick`: the
  incumbent points have cluster points, and all of them are global minimizers, the form of the
  statement of [HT, Proposition X.18][HT].
* `ConvexAnalysis.exists_isMinOn_convexHull_prod_of_concaveOn`: a function concave in each
  variable attains its minimum over a product of polytopes `conv s × conv t` at a point of
  `s × t`; `ConvexAnalysis.exists_mem_extremePoints_isMinOn_convexHull_prod`: at a pair of
  extreme points; `ConvexAnalysis.exists_isMinOn_convexHull_prod`: the case of a bilinear
  function plus linear terms ([HT, Proposition IX.1][HT], for bounded polyhedra).

## Implementation notes

* Functions are real valued and the convex envelope is the library's
  `ConvexAnalysis.convexEnvelope`, as in `ConvexAnalysis.ConcaveMinimization`. The library has no
  concave envelope; it is written as `-convexEnvelope D (fun z ↦ -f z)`.
* The envelope is proved directly. The McCormick functions are convex minorants (from
  `(x - l₁) (y - l₂) ≥ 0` and `(u₁ - x) (u₂ - y) ≥ 0`). Conversely, every point of the rectangle
  is a convex combination of the three corners of one of the two triangles cut off by the diagonal
  from `(l₁, u₂)` to `(u₁, l₂)`, at which `mcCormickLower` agrees with `x y`; so every convex
  minorant lies below it, as in the proof of [HT, Proposition X.17][HT]. The argument is carried
  out once for points `p + (c₁ - x) • e₁ + (c₂ - y) • e₂` of any convex set and specialized to
  `ℝ × ℝ` and to two coordinates of `ι → ℝ`; the concave envelope is the case `e₂ ↦ -e₂`.
  Degenerate rectangles (`l₁ = u₁` or `l₂ = u₂`) are allowed.
* The relaxation is the sum of the term relaxations; for a pairing structure such as the problem
  (SBC) of [HT, Section X.4.3][HT], `f (x) + ∑ i, x i y i + g (y)`, its terms are the convex
  envelopes of the products (`ConvexAnalysis.convexEnvelope_apply_mul_apply`), and their sum is
  the convex envelope of the sum for linear `f`, `g` ([HT, Proposition X.16][HT]: part (i) from
  Falk's theorem [HT, Theorem IV.8][HT], `ConvexAnalysis.convexEnvelope_pi_sum`, part (ii) from
  [HT, Theorem IV.9][HT], `ConvexAnalysis.convexEnvelope_add_affineMap`); this is not formalized
  here. In general the sum of the envelopes of the terms is only a convex minorant of the sum
  (`ConvexAnalysis.add_convexEnvelope_le`), and it depends on the representation: the function
  `x₀ x₁ - x₁ x₀ = 0` has the relaxation `-1/2` at the center of the unit square
  (`ConvexAnalysis.exists_mcCormickRelaxation_lt_convexEnvelope`), and the convex function
  `(x₀ - x₁)²`, written as `x₀² - 2 x₀ x₁ + x₁²`, has the relaxation `-1` there, the full gap
  bound (`ConvexAnalysis.exists_convexOn_mcCormickRelaxation_lt_convexEnvelope`). Convex parts,
  in particular terms `A i i * x i ^ 2` with `A i i > 0`, are better put into `g`. Diagonal terms
  `x i * x i` are allowed; for `A i i > 0` their McCormick underestimator
  `max (2 l x - l²) (2 u x - u²)` is valid, but not the envelope `x²`; for `A i i < 0` it is the
  secant, the envelope (`ConvexAnalysis.convexEnvelope_mul_apply_mul_apply`).
* The objective is written `∑ i, ∑ j, A i j * (x i * x j)` with `A : Matrix ι ι ℝ`;
  `ConvexAnalysis.sum_sum_mul_mul_eq_dotProduct_mulVec` turns it into the notation
  `x ⬝ᵥ A *ᵥ x` of the quadratic programming files.
* Branch and bound. The bound of a node is the infimum of its relaxation over the feasible part,
  `ConvexAnalysis.BranchAndBound.relaxationBoxBound` (`sInf`, the junk value `0` for nodes without
  a feasible point; no theorem depends on it, and the runs delete such nodes); it is the optimal
  value of a convex program when `g` is convex and the feasible set `D` is convex. Its gap is at
  most `(∑ i, ∑ j, |A i j|) / 4` times the squared diameter of the box in the sup norm
  (`ConvexAnalysis.BranchAndBound.isBoxRelaxation_mcCormick`), and the convergence theorems are
  instances of those for box relaxations in `ConvexAnalysis.BranchAndBound`, which hold on every
  tree of boxes and serve other relaxations (αBB) as well. Compared with
  [HT, Algorithm X.6][HT] and [HT, Proposition X.18][HT] (problem (SBC)): `g` need only be
  continuous on the box, not convex on an open set containing it; the feasible set is any closed
  subset of the box, not the intersection of the box with a closed convex set; and the products
  are arbitrary, `∑ i, ∑ j, A i j * (x i * x j)`. Convexity of `g` and of `D` is what makes the
  subproblems convex, but it plays no role in the convergence. The selection is best-first and the
  subdivision longest-edge bisection, a special case of [HT]'s bound improving selection and
  exhaustive subdivision; the splitting rule of Al-Khayyal and Falk through the iteration point
  is not covered.
* [HT, Proposition X.18][HT] states that the incumbent points have accumulation points, all of
  them optimal; `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_of_le_incumbent_mcCormick`
  is this form, from `ConvexAnalysis.BranchAndBound.IsRun.isMinOn_of_mapClusterPt_of_le_incumbent`.
* In [HT, Section X.4.3][HT], Algorithm X.6 refers to "Proposition X.19 (i) and Proposition X.20"
  for the envelope (meaning Propositions X.16 (i) and X.17), Proposition X.18 to "Algorithm X.5"
  and "problem (91)" (meaning Algorithm X.6 and problem (94)), its proof calls itself
  "Proposition X.21", and the remark after it (p. 600) again names "Algorithm X.5"; these are
  slips in the cross-references, recorded here for readers of [HT].
* Literature. The envelope of `x y` on a rectangle is due to McCormick [McCormick1976], whose
  paper builds convex underestimators of factorable functions, and was shown to be the convex
  envelope by Al-Khayyal and Falk [AlKhayyalFalk1983]. Both papers are not freely accessible;
  they are cited for the results without theorem numbers, and the numbered citations refer to
  [HT], where the statements were checked.
* The vertex property, `ConvexAnalysis.exists_isMinOn_convexHull_prod_of_concaveOn`, is stated
  for polytopes given as convex hulls of finite sets `s`, `t` in any real vector spaces and a
  function concave in each variable; the proof applies the minimum principle for concave
  functions, `ConcaveOn.exists_le_of_mem_convexHull`, in each variable. For a bilinear map
  `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` plus linear terms (`ConvexAnalysis.exists_isMinOn_convexHull_prod`) it
  is [HT, Proposition IX.1][HT] for bounded polyhedra; the extreme points of `conv s` are a subset
  of `s` with the same convex hull (`ConvexAnalysis.convexHull_extremePoints_convexHull`, from the
  Krein–Milman theorem, in Hausdorff locally convex spaces), which gives the pair of vertices
  (`ConvexAnalysis.exists_mem_extremePoints_isMinOn_convexHull_prod`). [HT] states
  Proposition IX.1 for polyhedra with a finite optimal value; for unbounded ones it is
  `ConvexAnalysis.exists_mem_extremePoints_isMinOn_polyhedron_prod`. For biconcave functions on a
  compact convex set that need not be a product (jointly constrained problems),
  [HT, Proposition X.15][HT] gives only a minimizer on the boundary.
* Mathlib (master, searched 2026-12-15 for "McCormick", "bilinear program", "convex envelope",
  "convex underestimator", "bilinear relaxation") has no McCormick relaxation and no convex
  envelope, and no open pull request covers them. optlib has nothing on them. ReasBook has the lower
  semicontinuous convex envelope as a biconjugate ([BC, Proposition 13.45][BC]) and the convex hull
  of a function ([R, Section 5][R]); a text search of its version branches (2026-12-26) for
  "McCormick" and "bilinear program" found nothing.

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996.
  Section IX.1.1 (Proposition IX.1), Section X.4.3 (Propositions X.15–X.18, Algorithm X.6).
* [G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems*][McCormick1976], Math. Programming 10 (1976), 147–175.
* [F. A. Al-Khayyal, J. E. Falk, *Jointly constrained biconvex programming*][AlKhayyalFalk1983],
  Math. Oper. Res. 8 (1983), 273–286.

## Tags

McCormick relaxation, McCormick envelope, bilinear term, convex envelope, concave envelope,
convex underestimator, spatial branch and bound, factorable programming, bilinear programming,
global optimization
-/

@[expose] public section

open Set Function Filter Topology Metric

namespace ConvexAnalysis

/-! ### The McCormick estimators of a product -/

section Estimators

variable {l₁ u₁ l₂ u₂ x y : ℝ}

/-- The **McCormick underestimator** of `x y` on `[l₁, u₁] × [l₂, u₂]`:
`max (l₂ x + l₁ y - l₁ l₂) (u₂ x + u₁ y - u₁ u₂)`. It is the convex envelope of `x y` on the
rectangle (`ConvexAnalysis.convexEnvelope_fst_mul_snd`). -/
def mcCormickLower (l₁ u₁ l₂ u₂ x y : ℝ) : ℝ :=
  max (l₂ * x + l₁ * y - l₁ * l₂) (u₂ * x + u₁ * y - u₁ * u₂)

/-- The **McCormick overestimator** of `x y` on `[l₁, u₁] × [l₂, u₂]`:
`min (u₂ x + l₁ y - l₁ u₂) (l₂ x + u₁ y - u₁ l₂)`. It is the concave envelope of `x y` on the
rectangle (`ConvexAnalysis.convexEnvelope_neg_fst_mul_snd`). -/
def mcCormickUpper (l₁ u₁ l₂ u₂ x y : ℝ) : ℝ :=
  min (u₂ * x + l₁ * y - l₁ * u₂) (l₂ * x + u₁ * y - u₁ * l₂)

/-- The overestimator of `x y` is the negative of the underestimator of `x (-y)` on
`[l₁, u₁] × [-u₂, -l₂]`. -/
theorem mcCormickUpper_eq_neg_mcCormickLower (l₁ u₁ l₂ u₂ x y : ℝ) :
    mcCormickUpper l₁ u₁ l₂ u₂ x y = -mcCormickLower l₁ u₁ (-u₂) (-l₂) x (-y) := by
  rw [mcCormickUpper, mcCormickLower, ← min_neg_neg]
  congr 1 <;> ring

/-- The McCormick underestimator lies below `x y` on the rectangle. -/
theorem mcCormickLower_le_mul (hx : x ∈ Icc l₁ u₁) (hy : y ∈ Icc l₂ u₂) :
    mcCormickLower l₁ u₁ l₂ u₂ x y ≤ x * y :=
  max_le (by nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.1)])
    (by nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.2)])

/-- The McCormick overestimator lies above `x y` on the rectangle. -/
theorem mul_le_mcCormickUpper (hx : x ∈ Icc l₁ u₁) (hy : y ∈ Icc l₂ u₂) :
    x * y ≤ mcCormickUpper l₁ u₁ l₂ u₂ x y :=
  le_min (by nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.2)])
    (by nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.1)])

/-- For `0 ≤ a ≤ A` and `0 ≤ b ≤ B`, the smaller of `a b` and `(A - a) (B - b)` is at most
`A B / 4`. -/
private theorem min_mul_le {a A b B : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (hb : 0 ≤ b) (hbB : b ≤ B) :
    min (a * b) ((A - a) * (B - b)) ≤ A * B / 4 := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 h
  have hAB : 0 ≤ A * B / 4 := by have := ha.trans haA; have := hb.trans hbB; positivity
  have p₁ : a * (A - a) ≤ A ^ 2 / 4 := by nlinarith [sq_nonneg (A - 2 * a)]
  have p₂ : b * (B - b) ≤ B ^ 2 / 4 := by nlinarith [sq_nonneg (B - 2 * b)]
  have q₂ : 0 ≤ b * (B - b) := mul_nonneg hb (sub_nonneg.2 hbB)
  have hle : (a * b) * ((A - a) * (B - b)) ≤ (A * B / 4) * (A * B / 4) :=
    calc (a * b) * ((A - a) * (B - b)) = (a * (A - a)) * (b * (B - b)) := by ring
      _ ≤ (A ^ 2 / 4) * (B ^ 2 / 4) := mul_le_mul p₁ p₂ q₂ (by positivity)
      _ = (A * B / 4) * (A * B / 4) := by ring
  have hlt : (A * B / 4) * (A * B / 4) < (a * b) * ((A - a) * (B - b)) :=
    mul_lt_mul'' h₁ h₂ hAB hAB
  linarith

/-- The **gap of the McCormick underestimator** is at most a quarter of the area of the
rectangle. -/
theorem mul_sub_mcCormickLower_le (hx : x ∈ Icc l₁ u₁) (hy : y ∈ Icc l₂ u₂) :
    x * y - mcCormickLower l₁ u₁ l₂ u₂ x y ≤ (u₁ - l₁) * (u₂ - l₂) / 4 := by
  have h := min_mul_le (sub_nonneg.2 hx.1) (sub_le_sub_right hx.2 l₁) (sub_nonneg.2 hy.1)
    (sub_le_sub_right hy.2 l₂)
  have h₁ := le_max_left (l₂ * x + l₁ * y - l₁ * l₂) (u₂ * x + u₁ * y - u₁ * u₂)
  have h₂ := le_max_right (l₂ * x + l₁ * y - l₁ * l₂) (u₂ * x + u₁ * y - u₁ * u₂)
  rw [mcCormickLower]
  rcases min_choice ((x - l₁) * (y - l₂)) ((u₁ - l₁ - (x - l₁)) * (u₂ - l₂ - (y - l₂))) with
    hm | hm <;> rw [hm] at h <;> nlinarith

/-- The **gap of the McCormick overestimator** is at most a quarter of the area of the
rectangle. -/
theorem mcCormickUpper_sub_mul_le (hx : x ∈ Icc l₁ u₁) (hy : y ∈ Icc l₂ u₂) :
    mcCormickUpper l₁ u₁ l₂ u₂ x y - x * y ≤ (u₁ - l₁) * (u₂ - l₂) / 4 := by
  have hy' : -y ∈ Icc (-u₂) (-l₂) := ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
  have := mul_sub_mcCormickLower_le hx hy'
  rw [mcCormickUpper_eq_neg_mcCormickLower]
  linarith

/-- At the center of the rectangle, the McCormick underestimator is `x y` minus a quarter of the
area. -/
theorem mcCormickLower_center (l₁ u₁ l₂ u₂ : ℝ) :
    mcCormickLower l₁ u₁ l₂ u₂ ((l₁ + u₁) / 2) ((l₂ + u₂) / 2) =
      (l₁ + u₁) / 2 * ((l₂ + u₂) / 2) - (u₁ - l₁) * (u₂ - l₂) / 4 := by
  rw [mcCormickLower, show u₂ * ((l₁ + u₁) / 2) + u₁ * ((l₂ + u₂) / 2) - u₁ * u₂ =
    l₂ * ((l₁ + u₁) / 2) + l₁ * ((l₂ + u₂) / 2) - l₁ * l₂ by ring, max_self]
  ring

/-- At the center of the rectangle, the McCormick overestimator is `x y` plus a quarter of the
area. -/
theorem mcCormickUpper_center (l₁ u₁ l₂ u₂ : ℝ) :
    mcCormickUpper l₁ u₁ l₂ u₂ ((l₁ + u₁) / 2) ((l₂ + u₂) / 2) =
      (l₁ + u₁) / 2 * ((l₂ + u₂) / 2) + (u₁ - l₁) * (u₂ - l₂) / 4 := by
  rw [mcCormickUpper, show l₂ * ((l₁ + u₁) / 2) + u₁ * ((l₂ + u₂) / 2) - u₁ * l₂ =
    u₂ * ((l₁ + u₁) / 2) + l₁ * ((l₂ + u₂) / 2) - l₁ * u₂ by ring, min_self]
  ring

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}

/-- The McCormick underestimator of two linear functionals is convex. -/
theorem convexOn_mcCormickLower (hs : Convex ℝ s) (φ ψ : E →ₗ[ℝ] ℝ) (l₁ u₁ l₂ u₂ : ℝ) :
    ConvexOn ℝ s fun z ↦ mcCormickLower l₁ u₁ l₂ u₂ (φ z) (ψ z) := by
  have h₁ : ConvexOn ℝ s fun z ↦ l₂ * φ z + l₁ * ψ z - l₁ * l₂ := by
    convert ((l₂ • φ + l₁ • ψ).convexOn hs).add_const (-(l₁ * l₂)) using 1
  have h₂ : ConvexOn ℝ s fun z ↦ u₂ * φ z + u₁ * ψ z - u₁ * u₂ := by
    convert ((u₂ • φ + u₁ • ψ).convexOn hs).add_const (-(u₁ * u₂)) using 1
  exact h₁.sup h₂

/-- The McCormick overestimator of two linear functionals is concave. -/
theorem concaveOn_mcCormickUpper (hs : Convex ℝ s) (φ ψ : E →ₗ[ℝ] ℝ) (l₁ u₁ l₂ u₂ : ℝ) :
    ConcaveOn ℝ s fun z ↦ mcCormickUpper l₁ u₁ l₂ u₂ (φ z) (ψ z) := by
  have h₁ : ConcaveOn ℝ s fun z ↦ u₂ * φ z + l₁ * ψ z - l₁ * u₂ := by
    convert ((u₂ • φ + l₁ • ψ).concaveOn hs).add_const (-(l₁ * u₂)) using 1
  have h₂ : ConcaveOn ℝ s fun z ↦ l₂ * φ z + u₁ * ψ z - u₁ * l₂ := by
    convert ((l₂ • φ + u₁ • ψ).concaveOn hs).add_const (-(u₁ * l₂)) using 1
  exact h₁.inf h₂

end Estimators

/-! ### The convex and concave envelopes of a product -/

section Envelope

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Jensen's inequality for three points. -/
private theorem ConvexOn.le_three {D : Set E} {g : E → ℝ} (hg : ConvexOn ℝ D g) {a b c : ℝ}
    {u v w : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) (hu : u ∈ D)
    (hv : v ∈ D) (hw : w ∈ D) : g (a • u + b • v + c • w) ≤ a * g u + b * g v + c * g w := by
  have := hg.map_sum_le (t := Finset.univ) (w := ![a, b, c]) (p := ![u, v, w])
    (by simp [Fin.forall_fin_succ, ha, hb, hc]) (by simp [Fin.sum_univ_three, habc])
    (by simp [Fin.forall_fin_succ, hu, hv, hw])
  simpa [Fin.sum_univ_three] using this

/-- A point of an interval is `l + s (u - l)` with `s ∈ [0, 1]`, also when `l = u`. -/
private theorem exists_eq_add_mul_sub {l u x : ℝ} (hx : x ∈ Icc l u) :
    ∃ s ∈ Icc (0 : ℝ) 1, x = l + s * (u - l) := by
  rcases (hx.1.trans hx.2).eq_or_lt with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by subst h; simp [le_antisymm hx.2 hx.1]⟩
  · refine ⟨(x - l) / (u - l), ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 h).le,
      (div_le_one (sub_pos.2 h)).2 (sub_le_sub_right hx.2 l)⟩, ?_⟩
    field_simp
    ring

/-- **Maximality of the McCormick underestimator**: a convex function `g` on `D` that is at most
`c₁ c₂` at the four points `p + (c₁ - x) • e₁ + (c₂ - y) • e₂` of `D`, `c₁ ∈ {l₁, u₁}`,
`c₂ ∈ {l₂, u₂}`, is at most `mcCormickLower l₁ u₁ l₂ u₂ x y` at `p`. The point `p` is a convex
combination of three of the four corners, those of a triangle on which the underestimator is the
affine interpolation of the corner values. -/
private theorem le_mcCormickLower_of_convexOn {D : Set E} {g : E → ℝ} (hg : ConvexOn ℝ D g)
    {p e₁ e₂ : E} {l₁ u₁ l₂ u₂ x y : ℝ} (hx : x ∈ Icc l₁ u₁) (hy : y ∈ Icc l₂ u₂)
    (hD : ∀ c₁ ∈ ({l₁, u₁} : Set ℝ), ∀ c₂ ∈ ({l₂, u₂} : Set ℝ),
      p + (c₁ - x) • e₁ + (c₂ - y) • e₂ ∈ D)
    (hle : ∀ c₁ ∈ ({l₁, u₁} : Set ℝ), ∀ c₂ ∈ ({l₂, u₂} : Set ℝ),
      g (p + (c₁ - x) • e₁ + (c₂ - y) • e₂) ≤ c₁ * c₂) :
    g p ≤ mcCormickLower l₁ u₁ l₂ u₂ x y := by
  obtain ⟨s, ⟨hs₀, hs₁⟩, rfl⟩ := exists_eq_add_mul_sub hx
  obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := exists_eq_add_mul_sub hy
  set q : ℝ → ℝ → E := fun c₁ c₂ ↦
    p + (c₁ - (l₁ + s * (u₁ - l₁))) • e₁ + (c₂ - (l₂ + t * (u₂ - l₂))) • e₂ with hq
  have hl₁ : l₁ ∈ ({l₁, u₁} : Set ℝ) := Or.inl rfl
  have hu₁ : u₁ ∈ ({l₁, u₁} : Set ℝ) := Or.inr rfl
  have hl₂ : l₂ ∈ ({l₂, u₂} : Set ℝ) := Or.inl rfl
  have hu₂ : u₂ ∈ ({l₂, u₂} : Set ℝ) := Or.inr rfl
  rw [mcCormickLower]
  have g₁₁ : g (q l₁ l₂) ≤ l₁ * l₂ := hle _ hl₁ _ hl₂
  have g₂₁ : g (q u₁ l₂) ≤ u₁ * l₂ := hle _ hu₁ _ hl₂
  have g₁₂ : g (q l₁ u₂) ≤ l₁ * u₂ := hle _ hl₁ _ hu₂
  have g₂₂ : g (q u₁ u₂) ≤ u₁ * u₂ := hle _ hu₁ _ hu₂
  rcases le_total (s + t) 1 with hst | hst
  · have hp : p = (1 - s - t) • q l₁ l₂ + s • q u₁ l₂ + t • q l₁ u₂ := by
      simp only [hq]
      module
    have hJ : g ((1 - s - t) • q l₁ l₂ + s • q u₁ l₂ + t • q l₁ u₂) ≤
        (1 - s - t) * g (q l₁ l₂) + s * g (q u₁ l₂) + t * g (q l₁ u₂) :=
      ConvexOn.le_three hg (by linarith) hs₀ ht₀ (by ring) (hD _ hl₁ _ hl₂) (hD _ hu₁ _ hl₂)
        (hD _ hl₁ _ hu₂)
    rw [← hp] at hJ
    refine le_max_of_le_left (hJ.trans ?_)
    have h₁ := mul_le_mul_of_nonneg_left g₁₁ (by linarith : 0 ≤ 1 - s - t)
    have h₂ := mul_le_mul_of_nonneg_left g₂₁ hs₀
    have h₃ := mul_le_mul_of_nonneg_left g₁₂ ht₀
    nlinarith
  · have hp : p = (s + t - 1) • q u₁ u₂ + (1 - t) • q u₁ l₂ + (1 - s) • q l₁ u₂ := by
      simp only [hq]
      module
    have hJ : g ((s + t - 1) • q u₁ u₂ + (1 - t) • q u₁ l₂ + (1 - s) • q l₁ u₂) ≤
        (s + t - 1) * g (q u₁ u₂) + (1 - t) * g (q u₁ l₂) + (1 - s) * g (q l₁ u₂) :=
      ConvexOn.le_three hg (by linarith) (by linarith) (by linarith) (by ring)
        (hD _ hu₁ _ hu₂) (hD _ hu₁ _ hl₂) (hD _ hl₁ _ hu₂)
    rw [← hp] at hJ
    refine le_max_of_le_right (hJ.trans ?_)
    have h₁ := mul_le_mul_of_nonneg_left g₂₂ (by linarith : 0 ≤ s + t - 1)
    have h₂ := mul_le_mul_of_nonneg_left g₂₁ (by linarith : 0 ≤ 1 - t)
    have h₃ := mul_le_mul_of_nonneg_left g₁₂ (by linarith : 0 ≤ 1 - s)
    nlinarith

/-- An endpoint of a nonempty interval lies in the interval. -/
private theorem mem_Icc_of_mem_pair {l u c : ℝ} (h : l ≤ u) (hc : c ∈ ({l, u} : Set ℝ)) :
    c ∈ Icc l u := by
  rcases hc with rfl | rfl
  exacts [left_mem_Icc.2 h, right_mem_Icc.2 h]

variable {l₁ u₁ l₂ u₂ : ℝ} {z : ℝ × ℝ}

/-- **The convex envelope of `x y` on a rectangle** is the McCormick underestimator
`max (l₂ x + l₁ y - l₁ l₂) (u₂ x + u₁ y - u₁ u₂)` ([HT, Proposition X.17][HT]; McCormick
[McCormick1976], Al-Khayyal–Falk [AlKhayyalFalk1983]). -/
theorem convexEnvelope_fst_mul_snd (hz : z ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂) :
    convexEnvelope (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (fun w ↦ w.1 * w.2) z =
      mcCormickLower l₁ u₁ l₂ u₂ z.1 z.2 := by
  refine (eqOn_convexEnvelope (φ := fun w : ℝ × ℝ ↦ mcCormickLower l₁ u₁ l₂ u₂ w.1 w.2)
    ⟨convexOn_mcCormickLower ((convex_Icc _ _).prod (convex_Icc _ _)) (LinearMap.fst ℝ ℝ ℝ)
      (LinearMap.snd ℝ ℝ ℝ) _ _ _ _,
      fun w (hw : w ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂) ↦ mcCormickLower_le_mul hw.1 hw.2⟩ ?_ hz).symm
  rintro g ⟨hg, hgf⟩ w ⟨hw₁, hw₂⟩
  have key : ∀ c₁ c₂ : ℝ, w + (c₁ - w.1) • ((1 : ℝ), (0 : ℝ)) + (c₂ - w.2) • ((0 : ℝ), (1 : ℝ)) =
      (c₁, c₂) := fun c₁ c₂ ↦ by ext <;> simp
  have hmem : ∀ c₁ ∈ ({l₁, u₁} : Set ℝ), ∀ c₂ ∈ ({l₂, u₂} : Set ℝ),
      (c₁, c₂) ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂ := fun c₁ h₁ c₂ h₂ ↦
    ⟨mem_Icc_of_mem_pair (hw₁.1.trans hw₁.2) h₁, mem_Icc_of_mem_pair (hw₂.1.trans hw₂.2) h₂⟩
  exact le_mcCormickLower_of_convexOn hg hw₁ hw₂
    (fun c₁ h₁ c₂ h₂ ↦ by rw [key]; exact hmem c₁ h₁ c₂ h₂)
    (fun c₁ h₁ c₂ h₂ ↦ by rw [key]; exact hgf _ (hmem c₁ h₁ c₂ h₂))

/-- **The concave envelope of `x y` on a rectangle** is the McCormick overestimator
`min (u₂ x + l₁ y - l₁ u₂) (l₂ x + u₁ y - u₁ l₂)`: the convex envelope of `-x y` is its negative
([HT, Proposition X.17][HT] applied to `x (-y)`; the same argument). -/
theorem convexEnvelope_neg_fst_mul_snd (hz : z ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂) :
    convexEnvelope (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (fun w ↦ -(w.1 * w.2)) z =
      -mcCormickUpper l₁ u₁ l₂ u₂ z.1 z.2 := by
  simp_rw [mcCormickUpper_eq_neg_mcCormickLower, neg_neg]
  refine (eqOn_convexEnvelope
    (φ := fun w : ℝ × ℝ ↦ mcCormickLower l₁ u₁ (-u₂) (-l₂) w.1 (-w.2))
    ⟨convexOn_mcCormickLower ((convex_Icc _ _).prod (convex_Icc _ _)) (LinearMap.fst ℝ ℝ ℝ)
      (-LinearMap.snd ℝ ℝ ℝ) _ _ _ _, fun w (hw : w ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂) ↦ ?_⟩ ?_ hz).symm
  · have := mcCormickLower_le_mul hw.1 (⟨neg_le_neg hw.2.2, neg_le_neg hw.2.1⟩ :
      -w.2 ∈ Icc (-u₂) (-l₂))
    linarith
  rintro g ⟨hg, hgf⟩ w ⟨hw₁, hw₂⟩
  have key : ∀ c₁ c₂ : ℝ,
      w + (c₁ - w.1) • ((1 : ℝ), (0 : ℝ)) + (c₂ - -w.2) • ((0 : ℝ), (-1 : ℝ)) = (c₁, -c₂) :=
    fun c₁ c₂ ↦ by ext <;> simp
  have hl₂u₂ := hw₂.1.trans hw₂.2
  have hmem : ∀ c₁ ∈ ({l₁, u₁} : Set ℝ), ∀ c₂ ∈ ({-u₂, -l₂} : Set ℝ),
      (c₁, -c₂) ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂ := by
    refine fun c₁ h₁ c₂ h₂ ↦ ⟨mem_Icc_of_mem_pair (hw₁.1.trans hw₁.2) h₁, ?_⟩
    rcases h₂ with rfl | rfl
    exacts [⟨by simpa using hl₂u₂, by simp⟩, ⟨by simp, by simpa using hl₂u₂⟩]
  exact le_mcCormickLower_of_convexOn hg hw₁ ⟨neg_le_neg hw₂.2, neg_le_neg hw₂.1⟩
    (fun c₁ h₁ c₂ h₂ ↦ by rw [key]; exact hmem c₁ h₁ c₂ h₂)
    (fun c₁ h₁ c₂ h₂ ↦ by rw [key]; simpa using hgf _ (hmem c₁ h₁ c₂ h₂))

/-- The **gap of the convex envelope** of `x y` on a rectangle is at most a quarter of its
area. -/
theorem mul_sub_convexEnvelope_le (hz : z ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂) :
    z.1 * z.2 - convexEnvelope (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (fun w ↦ w.1 * w.2) z ≤
      (u₁ - l₁) * (u₂ - l₂) / 4 := by
  rw [convexEnvelope_fst_mul_snd hz]
  exact mul_sub_mcCormickLower_le hz.1 hz.2

/-- At the center of the rectangle, the gap of the convex envelope of `x y` is a quarter of the
area. -/
theorem mul_sub_convexEnvelope_center (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    (l₁ + u₁) / 2 * ((l₂ + u₂) / 2) - convexEnvelope (Icc l₁ u₁ ×ˢ Icc l₂ u₂)
      (fun w ↦ w.1 * w.2) ((l₁ + u₁) / 2, (l₂ + u₂) / 2) = (u₁ - l₁) * (u₂ - l₂) / 4 := by
  rw [convexEnvelope_fst_mul_snd ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    mcCormickLower_center]
  ring

/-- **The maximal gap of the convex envelope** of `x y` on a rectangle is attained at the center
(where it is `(u₁ - l₁) (u₂ - l₂) / 4`, `ConvexAnalysis.mul_sub_convexEnvelope_center`). -/
theorem isMaxOn_mul_sub_convexEnvelope (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    IsMaxOn (fun w ↦ w.1 * w.2 - convexEnvelope (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (fun v ↦ v.1 * v.2) w)
      (Icc l₁ u₁ ×ˢ Icc l₂ u₂) ((l₁ + u₁) / 2, (l₂ + u₂) / 2) :=
  isMaxOn_iff.2 fun _ hw ↦ (mul_sub_convexEnvelope_le hw).trans_eq
    (mul_sub_convexEnvelope_center h₁ h₂).symm

/-- The **gap of the concave envelope** of `x y` on a rectangle is at most a quarter of its
area. -/
theorem neg_convexEnvelope_neg_sub_mul_le (hz : z ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂) :
    -convexEnvelope (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (fun w ↦ -(w.1 * w.2)) z - z.1 * z.2 ≤
      (u₁ - l₁) * (u₂ - l₂) / 4 := by
  rw [convexEnvelope_neg_fst_mul_snd hz, neg_neg]
  exact mcCormickUpper_sub_mul_le hz.1 hz.2

/-- At the center of the rectangle, the gap of the concave envelope of `x y` is a quarter of the
area. -/
theorem neg_convexEnvelope_neg_sub_mul_center (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    -convexEnvelope (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (fun w ↦ -(w.1 * w.2))
      ((l₁ + u₁) / 2, (l₂ + u₂) / 2) - (l₁ + u₁) / 2 * ((l₂ + u₂) / 2) =
      (u₁ - l₁) * (u₂ - l₂) / 4 := by
  rw [convexEnvelope_neg_fst_mul_snd ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    neg_neg, mcCormickUpper_center]
  ring

/-- **The maximal gap of the concave envelope** of `x y` on a rectangle is attained at the center
(where it is `(u₁ - l₁) (u₂ - l₂) / 4`, `ConvexAnalysis.neg_convexEnvelope_neg_sub_mul_center`). -/
theorem isMaxOn_neg_convexEnvelope_neg_sub_mul (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    IsMaxOn (fun w ↦ -convexEnvelope (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (fun v ↦ -(v.1 * v.2)) w - w.1 * w.2)
      (Icc l₁ u₁ ×ˢ Icc l₂ u₂) ((l₁ + u₁) / 2, (l₂ + u₂) / 2) :=
  isMaxOn_iff.2 fun _ hw ↦ (neg_convexEnvelope_neg_sub_mul_le hw).trans_eq
    (neg_convexEnvelope_neg_sub_mul_center h₁ h₂).symm

variable {ι : Type*} {l u x : ι → ℝ} {i j : ι}

/-- The point `x` with the coordinates `i ≠ j` set to `c₁` and `c₂`, written with
`Pi.single`. -/
private theorem add_smul_single_apply [DecidableEq ι] (hij : i ≠ j) (c₁ c₂ : ℝ) (k : ι) :
    (x + (c₁ - x i) • Pi.single i (1 : ℝ) + (c₂ - x j) • Pi.single j (1 : ℝ) : ι → ℝ) k =
      if k = i then c₁ else if k = j then c₂ else x k := by
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

/-- The points of a box with two coordinates moved to endpoints lie in the box. -/
private theorem update_mem_Icc [DecidableEq ι] (hij : i ≠ j) (hx : x ∈ Icc l u) {c₁ c₂ : ℝ}
    (h₁ : c₁ ∈ Icc (l i) (u i)) (h₂ : c₂ ∈ Icc (l j) (u j)) :
    x + (c₁ - x i) • Pi.single i (1 : ℝ) + (c₂ - x j) • Pi.single j (1 : ℝ) ∈ Icc l u := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> rw [add_smul_single_apply hij] <;>
    split_ifs with hki hkj
  exacts [hki ▸ h₁.1, hkj ▸ h₂.1, hx.1 k, hki ▸ h₁.2, hkj ▸ h₂.2, hx.2 k]

/-- **The convex envelope of `x i * x j`**, `i ≠ j`, on a box in `ι → ℝ` is the McCormick
underestimator in the two coordinates ([HT, Proposition X.17][HT], there in the variables of a
rectangle). -/
theorem convexEnvelope_apply_mul_apply (hij : i ≠ j) (hx : x ∈ Icc l u) :
    convexEnvelope (Icc l u) (fun y ↦ y i * y j) x =
      mcCormickLower (l i) (u i) (l j) (u j) (x i) (x j) := by
  classical
  refine (eqOn_convexEnvelope (φ := fun y ↦ mcCormickLower (l i) (u i) (l j) (u j) (y i) (y j))
    ⟨convexOn_mcCormickLower (convex_Icc l u) (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      (LinearMap.proj j) (l i) (u i) (l j) (u j),
      fun y (hy : y ∈ Icc l u) ↦ mcCormickLower_le_mul ⟨hy.1 i, hy.2 i⟩ ⟨hy.1 j, hy.2 j⟩⟩ ?_
      hx).symm
  rintro g ⟨hg, hgf⟩ y hy
  have hyi : y i ∈ Icc (l i) (u i) := ⟨hy.1 i, hy.2 i⟩
  have hyj : y j ∈ Icc (l j) (u j) := ⟨hy.1 j, hy.2 j⟩
  have hmem : ∀ c₁ ∈ ({l i, u i} : Set ℝ), ∀ c₂ ∈ ({l j, u j} : Set ℝ),
      y + (c₁ - y i) • Pi.single i (1 : ℝ) + (c₂ - y j) • Pi.single j (1 : ℝ) ∈ Icc l u :=
    fun c₁ h₁ c₂ h₂ ↦ update_mem_Icc hij hy (mem_Icc_of_mem_pair (hyi.1.trans hyi.2) h₁)
      (mem_Icc_of_mem_pair (hyj.1.trans hyj.2) h₂)
  refine le_mcCormickLower_of_convexOn hg hyi hyj hmem fun c₁ h₁ c₂ h₂ ↦ ?_
  refine (hgf _ (hmem c₁ h₁ c₂ h₂)).trans_eq ?_
  simp [add_smul_single_apply hij, hij.symm]

/-- The case `i ≠ j` of `ConvexAnalysis.convexEnvelope_neg_apply_mul_apply`. -/
private theorem convexEnvelope_neg_apply_mul_apply_of_ne (hij : i ≠ j) (hx : x ∈ Icc l u) :
    convexEnvelope (Icc l u) (fun y ↦ -(y i * y j)) x =
      -mcCormickUpper (l i) (u i) (l j) (u j) (x i) (x j) := by
  classical
  simp_rw [mcCormickUpper_eq_neg_mcCormickLower, neg_neg]
  refine (eqOn_convexEnvelope
    (φ := fun y ↦ mcCormickLower (l i) (u i) (-u j) (-l j) (y i) (-y j))
    ⟨convexOn_mcCormickLower (convex_Icc l u) (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      (-LinearMap.proj j) (l i) (u i) (-u j) (-l j),
      fun y (hy : y ∈ Icc l u) ↦ ?_⟩ ?_ hx).symm
  · have := mcCormickLower_le_mul (⟨hy.1 i, hy.2 i⟩ : y i ∈ Icc (l i) (u i))
      (⟨neg_le_neg (hy.2 j), neg_le_neg (hy.1 j)⟩ : -y j ∈ Icc (-u j) (-l j))
    simp only
    linarith
  rintro g ⟨hg, hgf⟩ y hy
  have hyi : y i ∈ Icc (l i) (u i) := ⟨hy.1 i, hy.2 i⟩
  have hyj : -y j ∈ Icc (-u j) (-l j) := ⟨neg_le_neg (hy.2 j), neg_le_neg (hy.1 j)⟩
  have key : ∀ c₁ c₂ : ℝ, y + (c₁ - y i) • Pi.single i (1 : ℝ) + (c₂ - -y j) • -Pi.single j 1 =
      y + (c₁ - y i) • Pi.single i (1 : ℝ) + (-c₂ - y j) • Pi.single j (1 : ℝ) := by
    intro c₁ c₂
    module
  have hmem : ∀ c₁ ∈ ({l i, u i} : Set ℝ), ∀ c₂ ∈ ({-u j, -l j} : Set ℝ),
      y + (c₁ - y i) • Pi.single i (1 : ℝ) + (-c₂ - y j) • Pi.single j (1 : ℝ) ∈ Icc l u := by
    refine fun c₁ h₁ c₂ h₂ ↦ update_mem_Icc hij hy
      (mem_Icc_of_mem_pair ((hy.1 i).trans (hy.2 i)) h₁) ?_
    rcases h₂ with rfl | rfl
    exacts [by simpa using right_mem_Icc.2 ((hy.1 j).trans (hy.2 j)),
      by simpa using left_mem_Icc.2 ((hy.1 j).trans (hy.2 j))]
  refine le_mcCormickLower_of_convexOn hg hyi hyj (fun c₁ h₁ c₂ h₂ ↦ by
    rw [key]; exact hmem c₁ h₁ c₂ h₂) fun c₁ h₁ c₂ h₂ ↦ ?_
  rw [key]
  refine (hgf _ (hmem c₁ h₁ c₂ h₂)).trans_eq ?_
  simp [add_smul_single_apply hij, hij.symm]

/-- The case `i = j` of `ConvexAnalysis.convexEnvelope_neg_apply_mul_apply`: the convex envelope
of the concave `-(x i)²` is the negative of its secant. -/
private theorem convexEnvelope_neg_apply_mul_self (i : ι) (hx : x ∈ Icc l u) :
    convexEnvelope (Icc l u) (fun y ↦ -(y i * y i)) x =
      -mcCormickUpper (l i) (u i) (l i) (u i) (x i) (x i) := by
  classical
  refine (eqOn_convexEnvelope
    (φ := fun y ↦ -mcCormickUpper (l i) (u i) (l i) (u i) (y i) (y i))
    ⟨(concaveOn_mcCormickUpper (convex_Icc l u) (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      (LinearMap.proj i) (l i) (u i) (l i) (u i)).neg, fun y (hy : y ∈ Icc l u) ↦
        neg_le_neg (mul_le_mcCormickUpper ⟨hy.1 i, hy.2 i⟩ ⟨hy.1 i, hy.2 i⟩)⟩ ?_ hx).symm
  rintro g ⟨hg, hgf⟩ y hy
  have hU : mcCormickUpper (l i) (u i) (l i) (u i) (y i) (y i) =
      (l i + u i) * y i - l i * u i := by
    rw [mcCormickUpper, min_eq_left (le_of_eq (by ring))]
    ring
  obtain ⟨t, ht, hyi⟩ := exists_eq_add_mul_sub (⟨hy.1 i, hy.2 i⟩ : y i ∈ Icc (l i) (u i))
  have hmem : ∀ c ∈ Icc (l i) (u i), Function.update y i c ∈ Icc l u := fun c hc ↦
    ⟨fun k ↦ by rcases eq_or_ne k i with rfl | hk <;> simp [*, hy.1 k, hc.1],
      fun k ↦ by rcases eq_or_ne k i with rfl | hk <;> simp [*, hy.2 k, hc.2]⟩
  have hlu : l i ≤ u i := (hy.1 i).trans (hy.2 i)
  have hp := hmem (l i) (left_mem_Icc.2 hlu)
  have hq := hmem (u i) (right_mem_Icc.2 hlu)
  have hcomb : (1 - t) • Function.update y i (l i) + t • Function.update y i (u i) = y := by
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul, hyi]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hk, smul_eq_mul]
      ring
  have hconv := hg.2 hp hq (sub_nonneg.2 ht.2) ht.1 (by ring)
  rw [hcomb] at hconv
  have h1 := mul_le_mul_of_nonneg_left (hgf _ hp) (sub_nonneg.2 ht.2)
  have h2 := mul_le_mul_of_nonneg_left (hgf _ hq) ht.1
  simp only [Function.update_self, smul_eq_mul] at hconv h1 h2
  show g y ≤ -mcCormickUpper (l i) (u i) (l i) (u i) (y i) (y i)
  rw [hU, hyi]
  nlinarith [h1, h2, hconv]

/-- **The concave envelope of `x i * x j`** on a box in `ι → ℝ` is the McCormick overestimator in
the two coordinates: the convex envelope of `-x i * x j` is its negative
([HT, Proposition X.17][HT] applied to `x i (-x j)`, for `i ≠ j`). For `i = j` the overestimator
is the secant of `x i ^ 2`, and the convex envelope of the concave `-x i ^ 2` is its negative. -/
theorem convexEnvelope_neg_apply_mul_apply (i j : ι) (hx : x ∈ Icc l u) :
    convexEnvelope (Icc l u) (fun y ↦ -(y i * y j)) x =
      -mcCormickUpper (l i) (u i) (l j) (u j) (x i) (x j) := by
  rcases eq_or_ne i j with rfl | hij
  exacts [convexEnvelope_neg_apply_mul_self i hx, convexEnvelope_neg_apply_mul_apply_of_ne hij hx]

end Envelope

/-! ### The McCormick relaxation of a sum of products -/

section Relaxation

/-- The **McCormick term** for `a x y` on `[l₁, u₁] × [l₂, u₂]`: `a` times the underestimator
for `a ≥ 0`, and `a` times the overestimator for `a < 0`. It is the convex envelope of `a x y` on
the rectangle (`ConvexAnalysis.convexEnvelope_mul_fst_mul_snd`,
`ConvexAnalysis.convexEnvelope_mul_apply_mul_apply`). -/
noncomputable def mcCormickTerm (a l₁ u₁ l₂ u₂ x y : ℝ) : ℝ :=
  if 0 ≤ a then a * mcCormickLower l₁ u₁ l₂ u₂ x y else a * mcCormickUpper l₁ u₁ l₂ u₂ x y

variable {a l₁ u₁ l₂ u₂ x y : ℝ}

/-- The McCormick term lies below `a x y` on the rectangle. -/
theorem mcCormickTerm_le (hx : x ∈ Icc l₁ u₁) (hy : y ∈ Icc l₂ u₂) :
    mcCormickTerm a l₁ u₁ l₂ u₂ x y ≤ a * (x * y) := by
  rw [mcCormickTerm]
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left (mcCormickLower_le_mul hx hy) ha
  · exact mul_le_mul_of_nonpos_left (mul_le_mcCormickUpper hx hy) (not_le.1 ha).le

/-- The gap of the McCormick term is at most `|a| (u₁ - l₁) (u₂ - l₂) / 4`. -/
theorem mul_sub_mcCormickTerm_le (hx : x ∈ Icc l₁ u₁) (hy : y ∈ Icc l₂ u₂) :
    a * (x * y) - mcCormickTerm a l₁ u₁ l₂ u₂ x y ≤ |a| * ((u₁ - l₁) * (u₂ - l₂)) / 4 := by
  rw [mcCormickTerm]
  split_ifs with ha
  · have := mul_le_mul_of_nonneg_left (mul_sub_mcCormickLower_le hx hy) ha
    rw [abs_of_nonneg ha]
    linarith
  · have := mul_le_mul_of_nonneg_left (mcCormickUpper_sub_mul_le hx hy) (neg_nonneg.2
      (not_le.1 ha).le)
    rw [abs_of_neg (not_le.1 ha)]
    linarith

/-- **The convex envelope of `a x y` on a rectangle** is the McCormick term, for every sign of `a`
(from `ConvexAnalysis.convexEnvelope_fst_mul_snd`, `ConvexAnalysis.convexEnvelope_neg_fst_mul_snd`
and `ConvexAnalysis.convexEnvelope_const_mul`). -/
theorem convexEnvelope_mul_fst_mul_snd (a : ℝ) {z : ℝ × ℝ} (hz : z ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂) :
    convexEnvelope (Icc l₁ u₁ ×ˢ Icc l₂ u₂) (fun w ↦ a * (w.1 * w.2)) z =
      mcCormickTerm a l₁ u₁ l₂ u₂ z.1 z.2 := by
  have hD : Convex ℝ (Icc l₁ u₁ ×ˢ Icc l₂ u₂) := (convex_Icc _ _).prod (convex_Icc _ _)
  by_cases ha : 0 ≤ a
  · simp only [mcCormickTerm, ha, ↓reduceIte]
    rw [convexEnvelope_const_mul (f := fun w : ℝ × ℝ ↦ w.1 * w.2)
      ⟨_, convexOn_mcCormickLower hD (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) l₁ u₁ l₂ u₂,
        fun w (hw : w ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂) ↦ mcCormickLower_le_mul hw.1 hw.2⟩ ha hz,
      convexEnvelope_fst_mul_snd hz]
  · simp only [mcCormickTerm, ha, ↓reduceIte]
    rw [convexEnvelope_const_mul_of_nonpos (f := fun w : ℝ × ℝ ↦ w.1 * w.2)
      ⟨_, (concaveOn_mcCormickUpper hD (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) l₁ u₁ l₂
        u₂).neg, fun w (hw : w ∈ Icc l₁ u₁ ×ˢ Icc l₂ u₂) ↦
          neg_le_neg (mul_le_mcCormickUpper hw.1 hw.2)⟩ (not_le.1 ha).le hz,
      convexEnvelope_neg_fst_mul_snd hz]
    ring

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}

/-- The McCormick term of two linear functionals is convex. -/
theorem convexOn_mcCormickTerm (hs : Convex ℝ s) (φ ψ : E →ₗ[ℝ] ℝ) (a l₁ u₁ l₂ u₂ : ℝ) :
    ConvexOn ℝ s fun z ↦ mcCormickTerm a l₁ u₁ l₂ u₂ (φ z) (ψ z) := by
  by_cases ha : 0 ≤ a
  · simp only [mcCormickTerm, ha, ↓reduceIte]
    exact (convexOn_mcCormickLower hs φ ψ l₁ u₁ l₂ u₂).smul ha
  · simp only [mcCormickTerm, ha, ↓reduceIte]
    convert ((concaveOn_mcCormickUpper hs φ ψ l₁ u₁ l₂ u₂).neg).smul
      (neg_nonneg.2 (not_le.1 ha).le) using 1
    funext z
    simp

variable {ι : Type*} [Fintype ι] {g : (ι → ℝ) → ℝ} {A : Matrix ι ι ℝ} {l u x : ι → ℝ}

open Matrix in
/-- The double sum `∑ i, ∑ j, A i j * (x i * x j)` of the library's bilinear objectives is the
quadratic form `x ⬝ᵥ A *ᵥ x` of Mathlib's matrix notation, used in
`ConvexAnalysis.QuadraticProgramming`. -/
theorem sum_sum_mul_mul_eq_dotProduct_mulVec (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, ∑ j, A i j * (x i * x j) = x ⬝ᵥ A *ᵥ x := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [Fintype ι] in
/-- **The convex envelope of `a * x i * x j`** on a box in `ι → ℝ` is the McCormick term in the
two coordinates, for `i ≠ j` and every sign of `a`, and for `i = j` if `a ≤ 0` (then the term is
`a` times the secant of `x i ^ 2`; for `a > 0` the envelope of `a x i ^ 2` is itself). -/
theorem convexEnvelope_mul_apply_mul_apply (a : ℝ) {i j : ι} (hij : 0 < a → i ≠ j)
    (hx : x ∈ Icc l u) :
    convexEnvelope (Icc l u) (fun y ↦ a * (y i * y j)) x =
      mcCormickTerm a (l i) (u i) (l j) (u j) (x i) (x j) := by
  have hD : Convex ℝ (Icc l u) := convex_Icc l u
  by_cases ha : 0 ≤ a
  · simp only [mcCormickTerm, ha, ↓reduceIte]
    rw [convexEnvelope_const_mul (f := fun y : ι → ℝ ↦ y i * y j) ⟨_, convexOn_mcCormickLower hD
      (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) (LinearMap.proj j) (l i) (u i) (l j) (u j),
      fun y (hy : y ∈ Icc l u) ↦ mcCormickLower_le_mul ⟨hy.1 i, hy.2 i⟩ ⟨hy.1 j, hy.2 j⟩⟩ ha hx]
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · rw [convexEnvelope_apply_mul_apply (hij ha) hx]
  · simp only [mcCormickTerm, ha, ↓reduceIte]
    rw [convexEnvelope_const_mul_of_nonpos (f := fun y : ι → ℝ ↦ y i * y j)
      ⟨_, (concaveOn_mcCormickUpper hD (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
        (LinearMap.proj j) (l i) (u i) (l j) (u j)).neg, fun y (hy : y ∈ Icc l u) ↦
          neg_le_neg (mul_le_mcCormickUpper ⟨hy.1 i, hy.2 i⟩ ⟨hy.1 j, hy.2 j⟩)⟩
      (not_le.1 ha).le hx, convexEnvelope_neg_apply_mul_apply i j hx]
    ring

/-- The **McCormick relaxation** of `g x + ∑ i, ∑ j, A i j * (x i * x j)` on the box `Icc l u`:
`g` plus the McCormick terms of the products. It is convex for convex `g`
(`ConvexAnalysis.convexOn_mcCormickRelaxation`), lies below the function on the box
(`ConvexAnalysis.mcCormickRelaxation_le`), and its gap is at most
`∑ i, ∑ j, |A i j| (u i - l i) (u j - l j) / 4` (`ConvexAnalysis.sub_mcCormickRelaxation_le`).
The relaxation depends on how the function is split into `g` and the products, and it is not the
convex envelope in general, not even of a convex function
(`ConvexAnalysis.exists_convexOn_mcCormickRelaxation_lt_convexEnvelope`); convex parts, in
particular terms `A i i * x i ^ 2` with `A i i > 0`, are better put into `g`. -/
noncomputable def mcCormickRelaxation (g : (ι → ℝ) → ℝ) (A : Matrix ι ι ℝ) (l u x : ι → ℝ) : ℝ :=
  g x + ∑ i, ∑ j, mcCormickTerm (A i j) (l i) (u i) (l j) (u j) (x i) (x j)

/-- The McCormick relaxation is convex on the box if `g` is. -/
theorem convexOn_mcCormickRelaxation (hg : ConvexOn ℝ (Icc l u) g) :
    ConvexOn ℝ (Icc l u) (mcCormickRelaxation g A l u) := by
  have hs : Convex ℝ (Icc l u) := convex_Icc l u
  have h : mcCormickRelaxation g A l u = g + ∑ i, ∑ j, fun y : ι → ℝ ↦
      mcCormickTerm (A i j) (l i) (u i) (l j) (u j) (y i) (y j) := by
    funext y
    simp [mcCormickRelaxation, Finset.sum_apply]
  rw [h]
  exact hg.add (Finset.sum_induction _ (ConvexOn ℝ (Icc l u)) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    (convexOn_const 0 hs) fun i _ ↦ Finset.sum_induction _ _ (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      (convexOn_const 0 hs) fun j _ ↦ convexOn_mcCormickTerm hs (LinearMap.proj i)
        (LinearMap.proj j) _ _ _ _ _)

/-- The McCormick relaxation lies below the function on the box. -/
theorem mcCormickRelaxation_le (hx : x ∈ Icc l u) :
    mcCormickRelaxation g A l u x ≤ g x + ∑ i, ∑ j, A i j * (x i * x j) :=
  add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mcCormickTerm_le ⟨hx.1 i, hx.2 i⟩ ⟨hx.1 j, hx.2 j⟩)

/-- **The gap of the McCormick relaxation** on the box is at most
`∑ i, ∑ j, |A i j| (u i - l i) (u j - l j) / 4`. -/
theorem sub_mcCormickRelaxation_le (hx : x ∈ Icc l u) :
    g x + ∑ i, ∑ j, A i j * (x i * x j) - mcCormickRelaxation g A l u x ≤
      ∑ i, ∑ j, |A i j| * ((u i - l i) * (u j - l j)) / 4 := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_le_sum
    fun j (_ : j ∈ Finset.univ) ↦ mul_sub_mcCormickTerm_le (a := A i j)
      (⟨hx.1 i, hx.2 i⟩ : x i ∈ Icc (l i) (u i)) (⟨hx.1 j, hx.2 j⟩ : x j ∈ Icc (l j) (u j))
  simp only [Finset.sum_sub_distrib] at h
  rw [mcCormickRelaxation]
  linarith

/-- The McCormick relaxation lies below the convex envelope of the function on the box, if `g` is
convex there. -/
theorem mcCormickRelaxation_le_convexEnvelope (hg : ConvexOn ℝ (Icc l u) g) (hx : x ∈ Icc l u) :
    mcCormickRelaxation g A l u x ≤
      convexEnvelope (Icc l u) (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) x :=
  le_convexEnvelope ⟨convexOn_mcCormickRelaxation hg, fun _ hy ↦ mcCormickRelaxation_le hy⟩ hx

/-- The gap of the convex envelope of `g x + ∑ i, ∑ j, A i j * (x i * x j)` on a box, `g` convex,
is at most `∑ i, ∑ j, |A i j| (u i - l i) (u j - l j) / 4`. -/
theorem sub_convexEnvelope_le_of_bilinear (hg : ConvexOn ℝ (Icc l u) g) (hx : x ∈ Icc l u) :
    g x + ∑ i, ∑ j, A i j * (x i * x j) -
        convexEnvelope (Icc l u) (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) x ≤
      ∑ i, ∑ j, |A i j| * ((u i - l i) * (u j - l j)) / 4 := by
  have := mcCormickRelaxation_le_convexEnvelope (A := A) hg hx
  have := sub_mcCormickRelaxation_le (g := g) (A := A) hx
  linarith

/-- **The McCormick relaxation is not the convex envelope** in general: the zero function, written
as `x₀ x₁ - x₁ x₀` (the coefficients `A 0 1 = 1`, `A 1 0 = -1`), has the relaxation `-1/2` at the
center of the unit square, while its convex envelope is `0`. -/
theorem exists_mcCormickRelaxation_lt_convexEnvelope :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ), x ∈ Icc 0 1 ∧
      (∀ y : Fin 2 → ℝ, ∑ i, ∑ j, A i j * (y i * y j) = 0) ∧
      mcCormickRelaxation (fun _ ↦ 0) A 0 1 x = -1 / 2 ∧
      convexEnvelope (Icc 0 1) (fun y ↦ 0 + ∑ i, ∑ j, A i j * (y i * y j)) x = 0 := by
  have hf : ∀ y : Fin 2 → ℝ,
      ∑ i, ∑ j, (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j * (y i * y j) = 0 := by
    intro y
    simp [Fin.sum_univ_two]
    ring
  refine ⟨!![0, 1; -1, 0], fun _ ↦ 1 / 2, ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, hf, ?_, ?_⟩
  · norm_num [mcCormickRelaxation, mcCormickTerm, mcCormickLower, mcCormickUpper,
      Fin.sum_univ_two]
  · simp_rw [hf, add_zero]
    exact (ConvexOn.eqOn_convexEnvelope (convexOn_const 0 (convex_Icc _ _))
      ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩).symm

/-- **The McCormick relaxation is not the convex envelope even of a convex function**, and the gap
bound `ConvexAnalysis.sub_mcCormickRelaxation_le` is sharp: `(x₀ - x₁)²`, written as
`x₀² - 2 x₀ x₁ + x₁²` (`A = !![1, -2; 0, 1]`, `g = 0`), is convex, so it is its own convex
envelope on the unit square and `0` at the center, where its McCormick relaxation is `-1`; the
gap `1` equals the bound `∑ i, ∑ j, |A i j| / 4`. -/
theorem exists_convexOn_mcCormickRelaxation_lt_convexEnvelope :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ), x ∈ Icc 0 1 ∧
      ConvexOn ℝ univ (fun y : Fin 2 → ℝ ↦ ∑ i, ∑ j, A i j * (y i * y j)) ∧
      mcCormickRelaxation (fun _ ↦ 0) A 0 1 x = -1 ∧
      convexEnvelope (Icc 0 1) (fun y ↦ 0 + ∑ i, ∑ j, A i j * (y i * y j)) x = 0 ∧
      0 + ∑ i, ∑ j, A i j * (x i * x j) - mcCormickRelaxation (fun _ ↦ 0) A 0 1 x =
        ∑ i, ∑ j, |A i j| * (((1 : Fin 2 → ℝ) i - (0 : Fin 2 → ℝ) i) *
          ((1 : Fin 2 → ℝ) j - (0 : Fin 2 → ℝ) j)) / 4 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -2; 0, 1]
  let π : Fin 2 → (Fin 2 → ℝ) →ₗ[ℝ] ℝ := fun i ↦ LinearMap.proj i
  have hf : (fun y : Fin 2 → ℝ ↦ ∑ i, ∑ j, A i j * (y i * y j)) =
      (fun t : ℝ ↦ t ^ 2) ∘ (π 0 - π 1) := by
    funext y
    simp [A, π, Fin.sum_univ_two]
    ring
  have hconv : ConvexOn ℝ univ (fun y : Fin 2 → ℝ ↦ ∑ i, ∑ j, A i j * (y i * y j)) := by
    rw [hf]
    have := (Even.convexOn_pow (𝕜 := ℝ) even_two).comp_linearMap (π 0 - π 1)
    rwa [preimage_univ] at this
  have hx : (fun _ ↦ 1 / 2 : Fin 2 → ℝ) ∈ Icc 0 1 := ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hrel : mcCormickRelaxation (fun _ ↦ 0) A 0 1 (fun _ ↦ 1 / 2) = -1 := by
    norm_num [A, mcCormickRelaxation, mcCormickTerm, mcCormickLower, mcCormickUpper,
      Fin.sum_univ_two]
  refine ⟨A, fun _ ↦ 1 / 2, hx, hconv, hrel, ?_, ?_⟩
  · simp_rw [zero_add]
    rw [← ConvexOn.eqOn_convexEnvelope (hconv.subset (subset_univ _) (convex_Icc _ _)) hx]
    norm_num [A, Fin.sum_univ_two]
  · rw [hrel]
    norm_num [A, Fin.sum_univ_two]

end Relaxation

/-! ### Spatial branch and bound with McCormick bounds -/

namespace BranchAndBound

open Box

section McCormick

variable {ι : Type*} [Fintype ι] {g : (ι → ℝ) → ℝ} {A : Matrix ι ι ℝ} {a b : ι → ℝ}
  {D : Set (ι → ℝ)}

/-- The objective `g x + ∑ i, ∑ j, A i j * (x i * x j)` is continuous on the box if `g` is. -/
theorem continuousOn_add_bilinear (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (Icc a b) :=
  hg.add (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply i).mul (continuous_apply j))).continuousOn

/-- On a box `Icc l u`, the gap of the McCormick relaxation is at most `(∑ i, ∑ j, |A i j|) / 4`
times the squared diameter `‖u - l‖` of the box in the sup norm. -/
theorem sub_mcCormickRelaxation_le_norm {l u y : ι → ℝ} (hy : y ∈ Icc l u) :
    g y + ∑ i, ∑ j, A i j * (y i * y j) - mcCormickRelaxation g A l u y ≤
      (∑ i, ∑ j, |A i j|) / 4 * ‖u - l‖ ^ 2 := by
  have hlu : l ≤ u := fun k ↦ (hy.1 k).trans (hy.2 k)
  have he : ∀ i, u i - l i ≤ ‖u - l‖ := fun i ↦
    (le_abs_self _).trans (norm_le_pi_norm (u - l) i)
  refine (sub_mcCormickRelaxation_le hy).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : (u i - l i) * (u j - l j) ≤ ‖u - l‖ ^ 2 := by
    rw [sq]
    exact mul_le_mul (he i) (he j) (sub_nonneg.2 (hlu j)) (norm_nonneg _)
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (A i j))
  linarith

/-- The McCormick relaxation is a **box relaxation** of `g x + ∑ i, ∑ j, A i j * (x i * x j)` with
the gap `(∑ i, ∑ j, |A i j|) / 4 · t²`, quadratic in the diameter `t` of the box; so the theory
of relaxation bounds (`ConvexAnalysis.BranchAndBound.IsBoxRelaxation`) applies. -/
theorem isBoxRelaxation_mcCormick (g : (ι → ℝ) → ℝ) (A : Matrix ι ι ℝ) (a b : ι → ℝ) :
    IsBoxRelaxation (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) a b
      (fun B ↦ mcCormickRelaxation g A B.1 B.2) fun t ↦ (∑ i, ∑ j, |A i j|) / 4 * t ^ 2 where
  le _ _ _ _ hy := mcCormickRelaxation_le hy
  sub_le _ _ _ _ hy := sub_mcCormickRelaxation_le_norm hy

/-- The gap `c · t²` of the McCormick relaxation tends to `0` with the diameter `t`. -/
theorem tendsto_mcCormickGap (A : Matrix ι ι ℝ) :
    Tendsto (fun t : ℝ ↦ (∑ i, ∑ j, |A i j|) / 4 * t ^ 2) (𝓝 0) (𝓝 0) := by
  simpa using ((continuous_pow 2).tendsto 0).const_mul ((∑ i, ∑ j, |A i j|) / 4)

variable [Nonempty ι] [DecidableEq ι]

/-- The **McCormick bound** of the node `p` of the bisection tree of `Icc a b`: the infimum, over
the feasible part of the box of `p`, of the McCormick relaxation of
`g x + ∑ i, ∑ j, A i j * (x i * x j)` on that box, the relaxation bound
`ConvexAnalysis.BranchAndBound.relaxationBoxBound` of the McCormick relaxation. For `g` convex and
`D` convex it is the optimal value of a convex program. On a node without a feasible point it is
the junk value `sInf ∅ = 0`. No theorem depends on it, since lower bounds and consistency concern
feasible points only; runs delete such nodes
(`ConvexAnalysis.BranchAndBound.bestFirstPrunedPartition` does, as Step k.3 of
[HT, Algorithm X.6][HT]), and a run that kept one would have to respect its bound `0` in the
best-first selection. -/
noncomputable def mcCormickBound (D : Set (ι → ℝ)) (g : (ι → ℝ) → ℝ) (A : Matrix ι ι ℝ)
    (a b : ι → ℝ) (p : List Bool) : ℝ :=
  relaxationBoxBound D (fun B ↦ mcCormickRelaxation g A B.1 B.2) (bisectionTree a b p)

/-- On a box of the tree, the gap of the McCormick relaxation is at most
`(∑ i, ∑ j, |A i j|) / 4` times the squared diameter of the box. -/
theorem sub_mcCormickRelaxation_le_diam (hab : a ≤ b) {p : List Bool} {y : ι → ℝ}
    (hy : y ∈ bisectionSet a b p) :
    g y + ∑ i, ∑ j, A i j * (y i * y j) -
        mcCormickRelaxation g A (bisectionTree a b p).1 (bisectionTree a b p).2 y ≤
      (∑ i, ∑ j, |A i j|) / 4 * diam (bisectionSet a b p) ^ 2 := by
  rw [bisectionSet, diam_Icc_eq_norm_sub (bisectionTree_fst_le_snd hab p)]
  exact sub_mcCormickRelaxation_le_norm hy

/-- The McCormick bounds are **lower bounds** of `g x + ∑ i, ∑ j, A i j * (x i * x j)` on the
feasible part of every node, for `g` continuous on the box. -/
theorem isLowerBound_mcCormickBound (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    IsLowerBound D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (bisectionSet a b)
      (mcCormickBound D g A a b) :=
  isLowerBound_relaxationBoxBound (isBoxRelaxation_mcCormick g A a b)
    (continuousOn_add_bilinear hg) (bisectionTree_fst_le_snd hab) (bisectionSet_subset hab)

/-- **Consistency of the McCormick bounds**: for `g` continuous on the box, the gap between the
objective and the McCormick bound tends to `0` along every sequence of nodes whose boxes shrink
(compare the proof of [HT, Proposition X.18][HT]). The bound is within
`(∑ i, ∑ j, |A i j|) / 4 · diam²` of the infimum of the objective on the node. -/
theorem isConsistent_mcCormickBound (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    IsConsistent D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (bisectionSet a b)
      (mcCormickBound D g A a b) :=
  isConsistent_relaxationBoxBound (isBoxRelaxation_mcCormick g A a b) (tendsto_mcCormickGap A)
    (continuousOn_add_bilinear hg) (bisectionTree_fst_le_snd hab) (bisectionSet_subset hab)

/-- **Spatial branch and bound with McCormick bounds** is a branch and bound run: the best-first
run that deletes by bound and by infeasibility, for a nonempty `D` in the box, `g` continuous on
the box, and any choice `pt p` of a feasible point of every node that has one. -/
theorem isRun_mcCormick (hab : a ≤ b) (hD : D ⊆ Icc a b) (hne : D.Nonempty)
    (hg : ContinuousOn g (Icc a b)) {pt : List Bool → ι → ℝ}
    (hpt : ∀ p, (bisectionSet a b p ∩ D).Nonempty → pt p ∈ bisectionSet a b p ∩ D) :
    IsRun D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (bisectionSet a b)
      (mcCormickBound D g A a b)
      (bestFirstPrunedPartition D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (bisectionSet a b)
        (mcCormickBound D g A a b) pt)
      (bestFirstPrunedNode D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (bisectionSet a b)
        (mcCormickBound D g A a b) pt)
      fun k ↦ pt (bestFirstPrunedNode D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j))
        (bisectionSet a b) (mcCormickBound D g A a b) pt k) :=
  isRun_relaxationBoxBound (isBoxRelaxation_mcCormick g A a b) hab hD hne
    (continuousOn_add_bilinear hg) hpt

variable {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool} {x : ℕ → ι → ℝ}

/-- **Convergence of spatial branch and bound with McCormick bounds** ([HT, Proposition X.18][HT],
for the objective `g x + ∑ i, ∑ j, A i j * (x i * x j)` with `g` continuous on the box): on every
run over a closed subset `D` of the box `Icc a b`, the objective has a minimizer `z` on `D`, and
the McCormick bounds of the selected boxes and the incumbent values tend to its value. -/
theorem exists_isMinOn_and_tendsto_mcCormick
    (h : IsRun D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (bisectionSet a b)
      (mcCormickBound D g A a b) P sel x)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hg : ContinuousOn g (Icc a b)) :
    ∃ z ∈ D, IsMinOn (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) D z ∧
      Tendsto (fun k ↦ mcCormickBound D g A a b (sel k)) atTop
        (𝓝 (g z + ∑ i, ∑ j, A i j * (z i * z j))) ∧
      Tendsto (bestValue (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) x) atTop
        (𝓝 (g z + ∑ i, ∑ j, A i j * (z i * z j))) :=
  exists_isMinOn_and_tendsto_relaxationBoxBound h (isBoxRelaxation_mcCormick g A a b)
    (tendsto_mcCormickGap A) hab hD hDc (continuousOn_add_bilinear hg)

/-- Every cluster point of the points evaluated by spatial branch and bound with McCormick bounds
minimizes the objective on the closed set `D` ([HT, Proposition X.18][HT]). -/
theorem isMinOn_of_mapClusterPt_mcCormick
    (h : IsRun D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (bisectionSet a b)
      (mcCormickBound D g A a b) P sel x)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hg : ContinuousOn g (Icc a b))
    {z : ι → ℝ} (hz : MapClusterPt z atTop x) :
    z ∈ D ∧ IsMinOn (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) D z :=
  isMinOn_of_mapClusterPt_relaxationBoxBound h (isBoxRelaxation_mcCormick g A a b)
    (tendsto_mcCormickGap A) hab hD hDc (continuousOn_add_bilinear hg) hz

/-- **[HT, Proposition X.18][HT] for the incumbent points**: for feasible points `y k` at least as
good as the incumbent value after step `k`, for example the best points found so far, cluster
points exist, and every one of them minimizes the objective on the closed set `D`, for spatial
branch and bound with McCormick bounds. -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent_mcCormick
    (h : IsRun D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (bisectionSet a b)
      (mcCormickBound D g A a b) P sel x)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hg : ContinuousOn g (Icc a b))
    {y : ℕ → ι → ℝ} (hyD : ∀ k, y k ∈ D)
    (hy : ∀ k, g (y k) + ∑ i, ∑ j, A i j * (y k i * y k j) ≤
      bestValue (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) x k) :
    (∃ z, MapClusterPt z atTop y) ∧ ∀ z, MapClusterPt z atTop y →
      z ∈ D ∧ IsMinOn (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) D z :=
  isMinOn_of_mapClusterPt_of_le_incumbent_relaxationBoxBound h
    (isBoxRelaxation_mcCormick g A a b) (tendsto_mcCormickGap A) hab hD hDc
    (continuousOn_add_bilinear hg) hyD hy

/-- **Finite termination of spatial branch and bound with McCormick bounds**: for every `ε > 0`,
the stopping test `incumbent - bound ≤ ε` holds at some step, and then one of the evaluated points
is `ε`-optimal. -/
theorem exists_incumbent_sub_bound_le_mcCormick
    (h : IsRun D (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) (bisectionSet a b)
      (mcCormickBound D g A a b) P sel x)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hg : ContinuousOn g (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, bestValue (fun y ↦ g y + ∑ i, ∑ j, A i j * (y i * y j)) x k -
        mcCormickBound D g A a b (sel k) ≤ ε ∧ ∃ j ≤ k, ∀ y ∈ D,
      g (x j) + ∑ i, ∑ i', A i i' * (x j i * x j i') ≤ g y + ∑ i, ∑ i', A i i' * (y i * y i') + ε :=
  exists_incumbent_sub_bound_le_relaxationBoxBound h (isBoxRelaxation_mcCormick g A a b)
    (tendsto_mcCormickGap A) hab hD (continuousOn_add_bilinear hg) hε

end McCormick

end BranchAndBound

/-! ### Bilinear programs over polytopes -/

section BilinearProgram

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **A function concave in each variable attains its minimum over `conv s × conv t` at a point
of `s × t`**, for finite nonempty `s` and `t`: it suffices that `φ (·, y)` is concave on `conv s`
for every `y ∈ conv t` and `φ (v, ·)` is concave on `conv t` for every `v ∈ s`. On a compact
convex set that is not a product, [HT, Proposition X.15][HT] gives for biconcave functions only a
minimizer on the boundary. -/
theorem exists_isMinOn_convexHull_prod_of_concaveOn {φ : E × F → ℝ} {s : Set E} {t : Set F}
    (hs : s.Finite) (ht : t.Finite) (hs' : s.Nonempty) (ht' : t.Nonempty)
    (h₁ : ∀ y ∈ convexHull ℝ t, ConcaveOn ℝ (convexHull ℝ s) fun x ↦ φ (x, y))
    (h₂ : ∀ v ∈ s, ConcaveOn ℝ (convexHull ℝ t) fun y ↦ φ (v, y)) :
    ∃ v ∈ s, ∃ w ∈ t, IsMinOn φ (convexHull ℝ s ×ˢ convexHull ℝ t) (v, w) := by
  obtain ⟨⟨v, w⟩, ⟨hv, hw⟩, hmin⟩ := exists_min_image (s ×ˢ t) φ (hs.prod ht) (hs'.prod ht')
  refine ⟨v, hv, w, hw, isMinOn_iff.2 ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  -- minimize in `x` for fixed `y`, then in `y` for the point of `s` found
  obtain ⟨v', hv', hv'le⟩ := (h₁ y hy).exists_le_of_mem_convexHull (subset_convexHull ℝ s) hx
  obtain ⟨w', hw', hw'le⟩ := (h₂ v' hv').exists_le_of_mem_convexHull (subset_convexHull ℝ t) hy
  exact (hmin (v', w') ⟨hv', hw'⟩).trans (hw'le.trans hv'le)

/-- **A bilinear program attains its minimum at a pair of vertices** ([HT, Proposition IX.1][HT],
for bounded polyhedra): the function `c x + B x y + d y`, with `B` bilinear and `c`, `d` linear,
attains its minimum over `conv s × conv t`, `s` and `t` finite and nonempty, at a point of
`s × t`. For polytopes given by their vertex sets, the minimum is attained at a pair of vertices;
`ConvexAnalysis.exists_mem_extremePoints_isMinOn_convexHull_prod` states this for any finite
generating sets. -/
theorem exists_isMinOn_convexHull_prod (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (c : E →ₗ[ℝ] ℝ) (d : F →ₗ[ℝ] ℝ)
    {s : Set E} {t : Set F} (hs : s.Finite) (ht : t.Finite) (hs' : s.Nonempty)
    (ht' : t.Nonempty) :
    ∃ v ∈ s, ∃ w ∈ t, IsMinOn (fun z : E × F ↦ c z.1 + B z.1 z.2 + d z.2)
      (convexHull ℝ s ×ˢ convexHull ℝ t) (v, w) := by
  refine exists_isMinOn_convexHull_prod_of_concaveOn hs ht hs' ht' (fun y _ ↦ ?_) fun v _ ↦ ?_
  · convert ((c + B.flip y).concaveOn (convex_convexHull ℝ s)).add_const (d y) using 1
    funext x
    simp [add_assoc]
  · convert ((B v + d).concaveOn (convex_convexHull ℝ t)).add_const (c v) using 1
    funext y
    simp only [Pi.add_apply, LinearMap.add_apply]
    ring

variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]

/-- The convex hull of a finite set `s` is the convex hull of its extreme points, in a Hausdorff
locally convex space (from the Krein–Milman theorem `closure_convexHull_extremePoints`). -/
theorem convexHull_extremePoints_convexHull {s : Set E} (hs : s.Finite) :
    convexHull ℝ ((convexHull ℝ s).extremePoints ℝ) = convexHull ℝ s := by
  have hfin : ((convexHull ℝ s).extremePoints ℝ).Finite :=
    hs.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  rw [← (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq]
  exact closure_convexHull_extremePoints (hs.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ s)

variable [TopologicalSpace F] [T2Space F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  [LocallyConvexSpace ℝ F]

/-- **A function concave in each variable attains its minimum over a product of polytopes at a
pair of vertices**: `conv s × conv t`, for finite nonempty `s`, `t` in Hausdorff locally convex
spaces (for example finite-dimensional ones), and `φ` as in
`ConvexAnalysis.exists_isMinOn_convexHull_prod_of_concaveOn`. With `φ` bilinear plus linear terms
this is [HT, Proposition IX.1][HT] for bounded polyhedra, in its "pair of vertices" form. -/
theorem exists_mem_extremePoints_isMinOn_convexHull_prod {φ : E × F → ℝ} {s : Set E} {t : Set F}
    (hs : s.Finite) (ht : t.Finite) (hs' : s.Nonempty) (ht' : t.Nonempty)
    (h₁ : ∀ y ∈ convexHull ℝ t, ConcaveOn ℝ (convexHull ℝ s) fun x ↦ φ (x, y))
    (h₂ : ∀ v ∈ (convexHull ℝ s).extremePoints ℝ, ConcaveOn ℝ (convexHull ℝ t) fun y ↦ φ (v, y)) :
    ∃ v ∈ (convexHull ℝ s).extremePoints ℝ, ∃ w ∈ (convexHull ℝ t).extremePoints ℝ,
      IsMinOn φ (convexHull ℝ s ×ˢ convexHull ℝ t) (v, w) := by
  have hs₁ := convexHull_extremePoints_convexHull hs
  have ht₁ := convexHull_extremePoints_convexHull ht
  have := exists_isMinOn_convexHull_prod_of_concaveOn (φ := φ)
    (hs.subset (extremePoints_convexHull_subset (𝕜 := ℝ)))
    (ht.subset (extremePoints_convexHull_subset (𝕜 := ℝ)))
    ((hs.isCompact_convexHull (𝕜 := ℝ)).extremePoints_nonempty (hs'.mono (subset_convexHull ℝ s)))
    ((ht.isCompact_convexHull (𝕜 := ℝ)).extremePoints_nonempty (ht'.mono (subset_convexHull ℝ t)))
    (by rw [hs₁, ht₁]; exact h₁) (by rw [ht₁]; exact h₂)
  rwa [hs₁, ht₁] at this

end BilinearProgram

end ConvexAnalysis
