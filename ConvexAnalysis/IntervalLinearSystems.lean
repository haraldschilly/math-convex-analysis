/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalArithmetic
public import ConvexAnalysis.IntervalNewton

/-!
# Linear interval equations

An interval matrix `M : Matrix m n (NonemptyInterval ℝ)` stands for the set `matrixBox M` of the
real matrices `A` with `Aᵢₖ ∈ Mᵢₖ`. This file sets up interval matrices, their products with
vectors and matrices, and the solution set
`Σ(M, b) = {x | A x = b' for some A ∈ M, b' ∈ b}` of a linear interval equation, following
[Neumaier, Sections 3.1 and 3.4][Neumaier1990]: Beeck's and Oettli–Prager's descriptions of the
solution set, its convex polyhedral pieces in the orthants, an example of a nonconvex solution set,
regular interval matrices, and the interval hull of the solution set. M- and H-matrices are in
`ConvexAnalysis.MMatrices`.

## Main definitions

* `ConvexAnalysis.IntervalArith.mid`, `ConvexAnalysis.IntervalArith.rad`: midpoint `X̌` and radius
  of an interval.
* `ConvexAnalysis.IntervalArith.matrixBox M`: the real matrices in the interval matrix `M`.
* `ConvexAnalysis.IntervalArith.mulVec M X`: the product of an interval matrix with an interval
  vector, `(M X)ᵢ = ∑ₖ Mᵢₖ Xₖ` in interval arithmetic; `ConvexAnalysis.IntervalArith.matMul`:
  the product of interval matrices.
* `ConvexAnalysis.IntervalArith.solutionSet M b`: the solution set `Σ(M, b)`, for rectangular `M`.
* `ConvexAnalysis.IntervalArith.IsRegular M`: every `A ∈ M` has trivial kernel (for square `M`:
  every `A ∈ M` is invertible).
* `ConvexAnalysis.IntervalArith.boxHull S`: the smallest box containing a bounded nonempty set `S`;
  `ConvexAnalysis.IntervalArith.hull M b h`: the hull `Mᴴ b` of `Σ(M, b)` for regular square `M`
  ([Neumaier, Section 3.4][Neumaier1990]).

## Main statements

* `ConvexAnalysis.IntervalArith.box_mulVec_pure`: **exactness for real vectors**: the box of
  `M x` is `{A x | A ∈ M}` (each `Mᵢₖ` occurs once in `(M x)ᵢ`), with
  `ConvexAnalysis.IntervalArith.mid_mulVec_pure` (`mid (M x) = M̌ x`) and
  `ConvexAnalysis.IntervalArith.rad_mulVec_pure` (`rad (M x) = rad M |x|`)
  ([Neumaier, Proposition 3.1.4][Neumaier1990], (10) there, and
  [Neumaier, Proposition 3.1.12][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.mem_solutionSet_iff_inter_nonempty`,
  `ConvexAnalysis.IntervalArith.mem_solutionSet_iff_zero_mem`: **Beeck's theorem**
  ([Neumaier, Theorem 3.4.3][Neumaier1990]): `x ∈ Σ(M, b)` iff `M x ∩ b ≠ ∅` iff `0 ∈ M x - b`.
* `ConvexAnalysis.IntervalArith.mem_solutionSet_iff_abs_sub_le`: the **Oettli–Prager theorem**
  ([Neumaier, Corollary 3.4.4][Neumaier1990]): `x ∈ Σ(M, b)` iff
  `|M̌ x - b̌| ≤ rad M |x| + rad b`.
* `ConvexAnalysis.IntervalArith.solutionSet_inter_orthant`,
  `ConvexAnalysis.IntervalArith.convex_solutionSet_inter_orthant`: in each closed orthant the
  solution set is a convex polyhedron, given by explicit linear inequalities.
* `ConvexAnalysis.IntervalArith.not_convex_solutionSet_butterfly`: the solution set need not be
  convex ([Neumaier, Example 3.4.1][Neumaier1990]);
  `ConvexAnalysis.IntervalArith.solutionSet_butterfly` computes it.
* `ConvexAnalysis.IntervalArith.isRegular_iff_zero_mem_mulVec`,
  `ConvexAnalysis.IntervalArith.isRegular_iff_abs_mulVec_le`: **characterizations of regularity**
  ([Neumaier, Corollary 3.4.5][Neumaier1990]).
* `ConvexAnalysis.IntervalArith.solutionSet_subset_solutionSet_matMul`,
  `ConvexAnalysis.IntervalArith.IsRegular.of_matMul_map_pure`: preconditioning with a real matrix
  `C` keeps all solutions, and regularity of `C M` implies that of `M`.
* `ConvexAnalysis.IntervalArith.IsRegular.isCompact_solutionSet`: the solution set of a regular
  (possibly rectangular) interval matrix is compact; for square `M` it is the continuous image
  `{A⁻¹ b' | A ∈ M, b' ∈ b}` (`ConvexAnalysis.IntervalArith.IsRegular.solutionSet_eq_image`).
* `ConvexAnalysis.IntervalArith.exists_mem_solutionSet_eq_fst_hull`,
  `ConvexAnalysis.IntervalArith.exists_mem_solutionSet_eq_snd_hull`: the endpoints of the hull are
  attained by solutions; `ConvexAnalysis.IntervalArith.hull_le_iff`: the hull is the smallest box
  containing `Σ(M, b)`; `ConvexAnalysis.IntervalArith.hull_mono`: it is monotone in `M` and `b`.

## Implementation notes

* Interval matrices are Mathlib's `Matrix m n (NonemptyInterval ℝ)`, definitionally the functions
  `ι → ι → NonemptyInterval ℝ` of `ConvexAnalysis.HansenSengupta`. Mathlib has no entrywise order
  on matrices, so matrix inequalities are written `∀ i k`; vectors carry the `Pi` order and the
  `Pi` absolute value. Neumaier's `u > 0` (all entries positive) is `∀ i, 0 < u i`.
* Order conventions: on `NonemptyInterval ℝ`, Mathlib's `≤` is inclusion (`X ≤ Y` iff `X ⊆ Y`),
  not Neumaier's order `X ≤ Y` (`sup X ≤ inf Y`); it extends to interval vectors by the `Pi`
  order (`hull M b h ≤ X` means `Mᴴ b ⊆ X`). Real vectors and matrices are ordered entrywise.
* `ConvexAnalysis.IntervalArith.IsRegular` is `protected`, since Mathlib has a root `IsRegular`
  (cancellative elements); write `IntervalArith.IsRegular` (DESIGN, section 5).
* Real matrices enter interval formulas as thin matrices `A.map .pure`, and interval vectors with
  real entries as `fun k ↦ .pure (x k)`. The endpoint matrices `inf M`, `sup M` are
  `M.map (·.fst)` and `M.map (·.snd)`, the midpoint and radius matrices `M.map mid` and `M.map rad`.
* Neumaier's sublinear mappings (Section 3.5) and the distance `q` with Schröder's fixed point
  theorem (Section 3.3) are not formalized; the results of Chapter 4 can be stated for the concrete
  maps (hull, Krawczyk inverse, Gauss elimination) without the abstract notion.
* Least squares solutions and Neumaier's (3.4.1a), (3.4.5a), Example 3.4.2 (that the hull inverse
  is not linear) and the regularity criterion of Example 3.4.6 are not formalized; Example 3.4.2
  appears in `verify/NonVacuity.lean` as an example of an M-matrix with its hull.
* The polyhedral description in the orthants is not stated in Neumaier's Chapter 3; here it is a
  corollary of the Oettli–Prager theorem.
* Mathlib search (December 2026): Mathlib has no interval matrices, and no open pull request on
  them, on the Oettli–Prager theorem or on solution sets of interval systems (search terms
  "interval matrix", "Oettli", "Prager"). optlib has nothing on the topic, and a text search of the
  version branches of ReasBook (2026-12-26) found none.

## References

* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Sections 3.1 and 3.4.
* [W. Oettli, W. Prager, *Compatibility of approximate solution of linear equations with given
  error bounds for coefficients and right-hand sides*][OettliPrager1964], Numer. Math. 6, 1964.

## Tags

interval matrix, linear interval equation, solution set, Oettli–Prager theorem, Beeck's theorem,
regular interval matrix, interval hull
-/

@[expose] public section

open Set Matrix

namespace ConvexAnalysis

namespace IntervalArith

/-! ### Midpoint and radius -/

section MidRad

variable {ι : Type*} {X Y : NonemptyInterval ℝ} {x : ℝ}

/-- The **midpoint** `X̌ = (a + b) / 2` of `X = [a, b]`. -/
noncomputable def mid (X : NonemptyInterval ℝ) : ℝ := (X.fst + X.snd) / 2

/-- The **radius** `rad X = (b - a) / 2` of `X = [a, b]`. -/
noncomputable def rad (X : NonemptyInterval ℝ) : ℝ := (X.snd - X.fst) / 2

/-- The radius is monotone. -/
theorem rad_le_rad {X Y : NonemptyInterval ℝ} (h : X ≤ Y) : rad X ≤ rad Y := by
  have := NonemptyInterval.le_def.1 h
  unfold rad
  linarith

/-- The radius is nonnegative. -/
theorem rad_nonneg (X : NonemptyInterval ℝ) : 0 ≤ rad X := by
  have := X.fst_le_snd
  unfold rad
  linarith

/-- The lower endpoint is `mid X - rad X`. -/
theorem mid_sub_rad (X : NonemptyInterval ℝ) : mid X - rad X = X.fst := by
  unfold mid rad
  ring

/-- The upper endpoint is `mid X + rad X`. -/
theorem mid_add_rad (X : NonemptyInterval ℝ) : mid X + rad X = X.snd := by
  unfold mid rad
  ring

/-- `x ∈ X` iff `|x - X̌| ≤ rad X` ([Neumaier, Proposition 1.6.3][Neumaier1990], (13) there). -/
theorem mem_iff_abs_sub_mid_le : x ∈ X ↔ |x - mid X| ≤ rad X := by
  rw [NonemptyInterval.mem_def, abs_sub_le_iff]
  unfold mid rad
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The midpoint lies in the interval. -/
theorem mid_mem (X : NonemptyInterval ℝ) : mid X ∈ X :=
  mem_iff_abs_sub_mid_le.2 (by simpa using rad_nonneg X)

/-- The midpoint of a thin interval. -/
@[simp]
theorem mid_pure (c : ℝ) : mid (.pure c) = c := by
  change (c + c) / 2 = c
  ring

/-- A thin interval has radius `0`. -/
@[simp]
theorem rad_pure (c : ℝ) : rad (.pure c) = 0 := by
  change (c - c) / 2 = 0
  ring

/-- The midpoint of `0`. -/
@[simp]
theorem mid_zero : mid 0 = 0 := mid_pure 0

/-- The radius of `0`. -/
@[simp]
theorem rad_zero : rad 0 = 0 := rad_pure 0

/-- The midpoint of a sum is the sum of the midpoints. -/
theorem mid_add (X Y : NonemptyInterval ℝ) : mid (X + Y) = mid X + mid Y := by
  simp only [mid, NonemptyInterval.fst_add, NonemptyInterval.snd_add]
  ring

/-- The radius of a sum is the sum of the radii. -/
theorem rad_add (X Y : NonemptyInterval ℝ) : rad (X + Y) = rad X + rad Y := by
  simp only [rad, NonemptyInterval.fst_add, NonemptyInterval.snd_add]
  ring

/-- The midpoint of a difference is the difference of the midpoints. -/
theorem mid_sub (X Y : NonemptyInterval ℝ) : mid (X - Y) = mid X - mid Y := by
  simp only [mid, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub]
  ring

/-- The radius of a difference is the sum of the radii. -/
theorem rad_sub (X Y : NonemptyInterval ℝ) : rad (X - Y) = rad X + rad Y := by
  simp only [rad, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub]
  ring

/-- The midpoint of a finite sum of intervals is the sum of the midpoints. -/
theorem mid_sum (s : Finset ι) (F : ι → NonemptyInterval ℝ) :
    mid (∑ i ∈ s, F i) = ∑ i ∈ s, mid (F i) := by
  simp only [mid, fst_sum, snd_sum, ← Finset.sum_add_distrib, Finset.sum_div]

/-- The radius of a finite sum of intervals is the sum of the radii. -/
theorem rad_sum (s : Finset ι) (F : ι → NonemptyInterval ℝ) :
    rad (∑ i ∈ s, F i) = ∑ i ∈ s, rad (F i) := by
  simp only [rad, fst_sum, snd_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

/-- The midpoint of the product with a thin interval. -/
theorem mid_mul_pure (X : NonemptyInterval ℝ) (c : ℝ) : mid (mul X (.pure c)) = mid X * c := by
  change (min (min (X.fst * c) (X.fst * c)) (min (X.snd * c) (X.snd * c)) +
    max (max (X.fst * c) (X.fst * c)) (max (X.snd * c) (X.snd * c))) / 2 = (X.fst + X.snd) / 2 * c
  rw [min_self, min_self, max_self, max_self, min_add_max]
  ring

/-- The radius of the product with a thin interval. -/
theorem rad_mul_pure (X : NonemptyInterval ℝ) (c : ℝ) : rad (mul X (.pure c)) = rad X * |c| := by
  change (max (max (X.fst * c) (X.fst * c)) (max (X.snd * c) (X.snd * c)) -
    min (min (X.fst * c) (X.fst * c)) (min (X.snd * c) (X.snd * c))) / 2 =
      (X.snd - X.fst) / 2 * |c|
  rw [min_self, min_self, max_self, max_self, max_sub_min_eq_abs, ← sub_mul, abs_mul,
    abs_of_nonneg (sub_nonneg.2 X.fst_le_snd)]
  ring

/-- The midpoint of the product of a thin interval with an interval. -/
theorem mid_pure_mul (c : ℝ) (X : NonemptyInterval ℝ) : mid (mul (.pure c) X) = c * mid X := by
  change (min (min (c * X.fst) (c * X.snd)) (min (c * X.fst) (c * X.snd)) +
    max (max (c * X.fst) (c * X.snd)) (max (c * X.fst) (c * X.snd))) / 2 = c * ((X.fst + X.snd) / 2)
  rw [min_self, max_self, min_add_max]
  ring

/-- The radius of the product of a thin interval with an interval. -/
theorem rad_pure_mul (c : ℝ) (X : NonemptyInterval ℝ) : rad (mul (.pure c) X) = |c| * rad X := by
  change (max (max (c * X.fst) (c * X.snd)) (max (c * X.fst) (c * X.snd)) -
    min (min (c * X.fst) (c * X.snd)) (min (c * X.fst) (c * X.snd))) / 2 =
      |c| * ((X.snd - X.fst) / 2)
  rw [min_self, max_self, max_sub_min_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg (sub_nonneg.2 X.fst_le_snd)]
  ring

/-- The lower endpoint of the product with a nonnegative thin interval. -/
theorem fst_mul_pure_of_nonneg (X : NonemptyInterval ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (mul X (.pure c)).fst = X.fst * c := by
  change min (min (X.fst * c) (X.fst * c)) (min (X.snd * c) (X.snd * c)) = X.fst * c
  rw [min_self, min_self, min_eq_left (mul_le_mul_of_nonneg_right X.fst_le_snd hc)]

/-- The upper endpoint of the product with a nonnegative thin interval. -/
theorem snd_mul_pure_of_nonneg (X : NonemptyInterval ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (mul X (.pure c)).snd = X.snd * c := by
  change max (max (X.fst * c) (X.fst * c)) (max (X.snd * c) (X.snd * c)) = X.snd * c
  rw [max_self, max_self, max_eq_right (mul_le_mul_of_nonneg_right X.fst_le_snd hc)]

/-- The lower endpoint of `c X` for `c ≥ 0`. -/
theorem fst_pure_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (X : NonemptyInterval ℝ) :
    (mul (.pure c) X).fst = c * X.fst := by
  change min (min (c * X.fst) (c * X.snd)) (min (c * X.fst) (c * X.snd)) = c * X.fst
  rw [min_self, min_eq_left (mul_le_mul_of_nonneg_left X.fst_le_snd hc)]

/-- The upper endpoint of `c X` for `c ≥ 0`. -/
theorem snd_pure_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (X : NonemptyInterval ℝ) :
    (mul (.pure c) X).snd = c * X.snd := by
  change max (max (c * X.fst) (c * X.snd)) (max (c * X.fst) (c * X.snd)) = c * X.snd
  rw [max_self, max_eq_right (mul_le_mul_of_nonneg_left X.fst_le_snd hc)]

/-- For `X ⊆ Y`, `|Y̌ - X̌| ≤ rad Y - rad X`. -/
theorem abs_mid_sub_mid_le {X Y : NonemptyInterval ℝ} (h : X ≤ Y) :
    |mid Y - mid X| ≤ rad Y - rad X := by
  have := NonemptyInterval.le_def.1 h
  unfold mid rad
  rw [abs_le]
  constructor <;> linarith

/-- Two intervals meet iff the distance of their midpoints is at most the sum of their radii
([Neumaier, Proposition 1.6.3][Neumaier1990], (17) there). -/
theorem exists_mem_and_mem_iff : (∃ x, x ∈ X ∧ x ∈ Y) ↔ |mid X - mid Y| ≤ rad X + rad Y := by
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [mem_iff_abs_sub_mid_le] at hx hy
    calc |mid X - mid Y| = |(x - mid Y) - (x - mid X)| := by ring_nf
      _ ≤ |x - mid Y| + |x - mid X| := abs_sub _ _
      _ ≤ rad X + rad Y := by linarith
  · intro h
    rw [abs_le] at h
    have hX := X.fst_le_snd
    have hY := Y.fst_le_snd
    refine ⟨max X.fst Y.fst, ?_, ?_⟩ <;> rw [NonemptyInterval.mem_def] <;>
      refine ⟨by simp, max_le ?_ ?_⟩ <;> unfold mid rad at h <;> linarith [h.1, h.2]

/-- `0 ∈ X - Y` iff `X` and `Y` meet. -/
theorem zero_mem_sub_iff : (0 : ℝ) ∈ X - Y ↔ ∃ x, x ∈ X ∧ x ∈ Y := by
  rw [NonemptyInterval.mem_def, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub, sub_nonpos,
    sub_nonneg]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨max X.fst Y.fst, ?_, ?_⟩ <;> rw [NonemptyInterval.mem_def] <;>
      exact ⟨by simp, max_le (by linarith [X.fst_le_snd, Y.fst_le_snd])
        (by linarith [X.fst_le_snd, Y.fst_le_snd])⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨hx.1.trans hy.2, hy.1.trans hx.2⟩

/-- The magnitude is `|X̌| + rad X` ([Neumaier, Proposition 1.6.2][Neumaier1990], (9) there). -/
theorem mag_eq_abs_mid_add_rad (X : NonemptyInterval ℝ) : mag X = |mid X| + rad X := by
  have h := X.fst_le_snd
  unfold mag mid rad
  rcases le_total 0 (X.fst + X.snd) with hs | hs
  · have hb : |X.snd| = X.snd := abs_of_nonneg (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ (X.fst + X.snd) / 2),
      max_eq_right (by rw [hb]; exact abs_le.2 ⟨by linarith, h⟩), hb]
    ring
  · have ha : |X.fst| = -X.fst := abs_of_nonpos (by linarith)
    rw [abs_of_nonpos (by linarith : (X.fst + X.snd) / 2 ≤ 0),
      max_eq_left (by rw [ha]; exact abs_le.2 ⟨by linarith, by linarith⟩), ha]
    ring

/-- The mignitude is `max 0 (|X̌| - rad X)`; this is [Neumaier, Proposition 1.6.2][Neumaier1990],
(10) there (`mig X ≥ |X̌| - rad X`, with equality iff `0` is not in the open interior of `X`), in
exact form. -/
theorem mig_eq_max_abs_mid_sub_rad (X : NonemptyInterval ℝ) :
    mig X = max 0 (|mid X| - rad X) := by
  rw [abs_eq_max_neg, ← max_sub_sub_right, mid_sub_rad]
  unfold mig mid rad
  congr 2
  ring

/-- The magnitude of a thin interval. -/
@[simp]
theorem mag_pure (c : ℝ) : mag (.pure c) = |c| := max_self _

/-- The mignitude of a thin interval. -/
@[simp]
theorem mig_pure (c : ℝ) : mig (.pure c) = |c| := by
  rw [mig_eq_max_abs_mid_sub_rad, mid_pure, rad_pure, sub_zero, max_eq_right (abs_nonneg c)]

/-- Some point of `X` has absolute value `mig X`. -/
theorem exists_mem_abs_eq_mig (X : NonemptyInterval ℝ) : ∃ x ∈ X, |x| = mig X := by
  have : mig X ∈ abs '' (X : Set ℝ) := by
    rw [image_abs]
    exact ⟨le_rfl, mig_le_mag X⟩
  obtain ⟨x, hx, h⟩ := this
  exact ⟨x, hx, h⟩

/-- The mignitude is at least `c` if every point has absolute value at least `c`. -/
theorem le_mig_of_forall {Z : NonemptyInterval ℝ} {c : ℝ} (h : ∀ z ∈ Z, c ≤ |z|) :
    c ≤ mig Z := by
  obtain ⟨z, hz, hzZ⟩ := exists_mem_abs_eq_mig Z
  exact hzZ ▸ h z hz

/-- `⟨X - Y⟩ ≥ ⟨X⟩ - |Y|`. -/
theorem mig_sub_mag_le (X Y : NonemptyInterval ℝ) : mig X - mag Y ≤ mig (X - Y) := by
  refine le_mig_of_forall fun z hz ↦ ?_
  rw [NonemptyInterval.mem_def, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub] at hz
  have h3 := abs_le.1 (abs_le_mag (fst_mem Y))
  have h4 := abs_le.1 (abs_le_mag (snd_mem Y))
  rw [sub_le_iff_le_add, mig]
  refine max_le (add_nonneg (abs_nonneg _) (mag_nonneg _)) (max_le ?_ ?_)
  · linarith [le_abs_self z]
  · linarith [neg_abs_le z]

/-- Some point of `X` has absolute value `mag X`. -/
theorem exists_mem_abs_eq_mag (X : NonemptyInterval ℝ) : ∃ x ∈ X, |x| = mag X := by
  have : mag X ∈ abs '' (X : Set ℝ) := by
    rw [image_abs]
    exact ⟨mig_le_mag X, le_rfl⟩
  obtain ⟨x, hx, h⟩ := this
  exact ⟨x, hx, h⟩

/-- `|Y / a| = |Y| / ⟨a⟩` for `0 ∉ a`. -/
theorem mag_div_eq {Y a : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ a) :
    mag (div Y a) = mag Y / mig a := by
  refine le_antisymm (mag_div_le h0) ?_
  obtain ⟨y, hy, hym⟩ := exists_mem_abs_eq_mag Y
  obtain ⟨α, hα, hαm⟩ := exists_mem_abs_eq_mig a
  have := abs_le_mag (div_mem_div h0 hy hα)
  rwa [abs_div, hym, hαm] at this

/-- `rad Z ≤ |Z - m|` for every `m`. -/
theorem rad_le_mag_sub_pure (Z' : NonemptyInterval ℝ) (m : ℝ) :
    rad Z' ≤ mag (Z' - .pure m) := by
  have h1 : Z'.snd - m ≤ mag (Z' - .pure m) :=
    (le_abs_self _).trans (abs_le_mag (NonemptyInterval.sub_mem_sub _ _ (snd_mem Z')
      (NonemptyInterval.mem_pure_self m)))
  have h2 : m - Z'.fst ≤ mag (Z' - .pure m) :=
    (neg_le_abs _).trans' (by linarith) |>.trans (abs_le_mag (NonemptyInterval.sub_mem_sub _ _
      (fst_mem Z') (NonemptyInterval.mem_pure_self m)))
  unfold rad
  linarith

end MidRad

/-! ### Interval matrices -/

section Matrix

variable {m n p : Type*}

/-- The set of real matrices of an **interval matrix** `M`: the matrices `A` with `A i k ∈ M i k`
for all entries. [Neumaier, Section 3.1][Neumaier1990] identifies `M` with this set. -/
def matrixBox (M : Matrix m n (NonemptyInterval ℝ)) : Set (Matrix m n ℝ) :=
  {A | ∀ i k, A i k ∈ M i k}

variable {M N : Matrix m n (NonemptyInterval ℝ)} {A : Matrix m n ℝ}

/-- Membership in an interval matrix is entrywise. -/
theorem mem_matrixBox : A ∈ matrixBox M ↔ ∀ i k, A i k ∈ M i k := Iff.rfl

/-- The set of an interval matrix is the matrix interval `[inf M, sup M]`. -/
theorem matrixBox_eq_matrixIcc (M : Matrix m n (NonemptyInterval ℝ)) :
    matrixBox M = matrixIcc (M.map (·.fst)) (M.map (·.snd)) := by
  ext A
  simp only [mem_matrixBox, mem_matrixIcc, Matrix.map_apply, NonemptyInterval.mem_def, mem_Icc]

/-- The set of an interval matrix is compact. -/
theorem isCompact_matrixBox (M : Matrix m n (NonemptyInterval ℝ)) :
    IsCompact (matrixBox M) := by
  rw [matrixBox_eq_matrixIcc]
  exact isCompact_matrixIcc _ _

/-- The set of an interval matrix is convex. -/
theorem convex_matrixBox (M : Matrix m n (NonemptyInterval ℝ)) : Convex ℝ (matrixBox M) := by
  rw [matrixBox_eq_matrixIcc]
  exact convex_matrixIcc _ _

/-- The lower endpoint matrix `inf M` belongs to `M`. -/
theorem map_fst_mem_matrixBox (M : Matrix m n (NonemptyInterval ℝ)) :
    M.map (·.fst) ∈ matrixBox M := fun _ _ ↦ fst_mem _

/-- The upper endpoint matrix `sup M` belongs to `M`. -/
theorem map_snd_mem_matrixBox (M : Matrix m n (NonemptyInterval ℝ)) :
    M.map (·.snd) ∈ matrixBox M := fun _ _ ↦ snd_mem _

/-- The midpoint matrix `Ǎ = mid M` belongs to `M`. -/
theorem map_mid_mem_matrixBox (M : Matrix m n (NonemptyInterval ℝ)) :
    M.map mid ∈ matrixBox M := fun _ _ ↦ mid_mem _

/-- A real matrix belongs to its thin interval matrix. -/
theorem mem_matrixBox_map_pure (A : Matrix m n ℝ) : A ∈ matrixBox (A.map .pure) :=
  fun _ _ ↦ NonemptyInterval.mem_pure_self _

/-- The thin interval matrix of `A` contains only `A`. -/
theorem matrixBox_map_pure (A : Matrix m n ℝ) : matrixBox (A.map .pure) = {A} := by
  ext B
  simp only [mem_matrixBox, Matrix.map_apply, NonemptyInterval.mem_def, mem_singleton_iff]
  exact ⟨fun h ↦ Matrix.ext fun i k ↦ le_antisymm (h i k).2 (h i k).1,
    fun h ↦ h ▸ fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- The lower endpoint matrix of a thin interval matrix. -/
@[simp]
theorem map_fst_map_pure (A : Matrix m n ℝ) : (A.map NonemptyInterval.pure).map (·.fst) = A := by
  ext
  simp

/-- The upper endpoint matrix of a thin interval matrix. -/
@[simp]
theorem map_snd_map_pure (A : Matrix m n ℝ) : (A.map NonemptyInterval.pure).map (·.snd) = A := by
  ext
  simp

/-- The midpoint matrix of a thin interval matrix. -/
@[simp]
theorem map_mid_map_pure (A : Matrix m n ℝ) : (A.map NonemptyInterval.pure).map mid = A := by
  ext
  simp

/-- The radius matrix of a thin interval matrix is `0`. -/
@[simp]
theorem map_rad_map_pure (A : Matrix m n ℝ) : (A.map NonemptyInterval.pure).map rad = 0 := by
  ext
  simp

/-- **Inclusion** of interval matrices gives inclusion of their sets. -/
theorem matrixBox_mono (h : ∀ i k, N i k ≤ M i k) : matrixBox N ⊆ matrixBox M :=
  fun _ hA i k ↦ IntervalArith.mem_of_le_of_mem (h i k) (hA i k)

variable [Fintype n]

/-- The **product of an interval matrix and an interval vector**: the interval vector
`(M X)ᵢ = ∑ₖ Mᵢₖ Xₖ` computed in interval arithmetic ([Neumaier, Section 3.1][Neumaier1990]). A
real vector `x` enters as the thin interval vector `fun k ↦ .pure (x k)`. -/
noncomputable def mulVec (M : Matrix m n (NonemptyInterval ℝ)) (X : n → NonemptyInterval ℝ) :
    m → NonemptyInterval ℝ :=
  fun i ↦ ∑ k, mul (M i k) (X k)

/-- The **inclusion property** of the interval matrix-vector product. -/
theorem mulVec_mem_box {X : n → NonemptyInterval ℝ} {x : n → ℝ} (hA : A ∈ matrixBox M)
    (hx : x ∈ box X) : A *ᵥ x ∈ box (mulVec M X) :=
  mem_box.2 fun i ↦ sum_mem_sum fun k _ ↦ mul_mem_mul (hA i k) (mem_box.1 hx k)

/-- `|E z| ≤ |E| |z|` for an interval matrix `E` and an interval vector `z`. -/
theorem mag_mulVec_le (E : Matrix m n (NonemptyInterval ℝ)) (z : n → NonemptyInterval ℝ)
    (i : m) : mag (mulVec E z i) ≤ (E.map mag *ᵥ (mag ∘ z)) i := by
  classical
  refine mag_le_of_forall fun y hy ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_eq_sum_of_mem_sum hy
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have := hf k (Finset.mem_univ k)
  rw [← SetLike.mem_coe, coe_mul] at this
  obtain ⟨e, he, w, hw, hew⟩ := this
  rw [← hew]
  simp only [abs_mul, Matrix.map_apply, Function.comp_apply]
  exact mul_le_mul (abs_le_mag he) (abs_le_mag hw) (abs_nonneg _) (mag_nonneg _)

/-- **Inclusion isotonicity** of the interval matrix-vector product. -/
theorem mulVec_mono {X Y : n → NonemptyInterval ℝ} (hM : ∀ i k, N i k ≤ M i k) (hX : Y ≤ X) :
    mulVec N Y ≤ mulVec M X := by
  intro i
  have h := fun k ↦ NonemptyInterval.le_def.1 (mul_mono (hM i k) (hX k))
  rw [NonemptyInterval.le_def]
  simp only [mulVec, fst_sum, snd_sum]
  exact ⟨Finset.sum_le_sum fun k _ ↦ (h k).1, Finset.sum_le_sum fun k _ ↦ (h k).2⟩

/-- The midpoint of `M x` for a real vector `x` is `Ǎ x`
([Neumaier, Proposition 3.1.12][Neumaier1990], (36) there). -/
theorem mid_mulVec_pure (M : Matrix m n (NonemptyInterval ℝ)) (x : n → ℝ) (i : m) :
    mid (mulVec M (fun k ↦ .pure (x k)) i) = (M.map mid *ᵥ x) i := by
  simp only [mulVec, mid_sum, mid_mul_pure, Matrix.mulVec, dotProduct, Matrix.map_apply]

/-- The radius of `M x` for a real vector `x` is `rad M |x|`
([Neumaier, Proposition 3.1.12][Neumaier1990], (39) there with a thin second factor). -/
theorem rad_mulVec_pure (M : Matrix m n (NonemptyInterval ℝ)) (x : n → ℝ) (i : m) :
    rad (mulVec M (fun k ↦ .pure (x k)) i) = (M.map rad *ᵥ |x|) i := by
  simp only [mulVec, rad_sum, rad_mul_pure, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Pi.abs_apply]

/-- The midpoint of `C X` for a real matrix `C` and an interval vector `X` is `C X̌`
([Neumaier, Proposition 3.1.12][Neumaier1990], (36) there). -/
theorem mid_mulVec_map_pure (C : Matrix m n ℝ) (X : n → NonemptyInterval ℝ) (i : m) :
    mid (mulVec (C.map .pure) X i) = (C *ᵥ (mid ∘ X)) i := by
  simp [mulVec, mid_sum, mid_pure_mul, Matrix.mulVec, dotProduct]

/-- The radius of `C X` for a real matrix `C` and an interval vector `X` is `|C| rad X`
([Neumaier, Proposition 3.1.12][Neumaier1990], (41) there). -/
theorem rad_mulVec_map_pure (C : Matrix m n ℝ) (X : n → NonemptyInterval ℝ) (i : m) :
    rad (mulVec (C.map .pure) X i) = (C.map abs *ᵥ (rad ∘ X)) i := by
  simp [mulVec, rad_sum, rad_pure_mul, Matrix.mulVec, dotProduct]

/-- For a nonnegative real vector `x`, the lower endpoint of `M x` is `(inf M) x`
([Neumaier, Section 3.1][Neumaier1990], (16) there). -/
theorem fst_mulVec_pure_of_nonneg (M : Matrix m n (NonemptyInterval ℝ)) {x : n → ℝ}
    (hx : 0 ≤ x) (i : m) :
    (mulVec M (fun k ↦ .pure (x k)) i).fst = (M.map (·.fst) *ᵥ x) i := by
  simp only [mulVec, fst_sum, fst_mul_pure_of_nonneg _ (hx _), Matrix.mulVec, dotProduct,
    Matrix.map_apply]

/-- For a nonnegative real vector `x`, the upper endpoint of `M x` is `(sup M) x`
([Neumaier, Section 3.1][Neumaier1990], (16) there). -/
theorem snd_mulVec_pure_of_nonneg (M : Matrix m n (NonemptyInterval ℝ)) {x : n → ℝ}
    (hx : 0 ≤ x) (i : m) :
    (mulVec M (fun k ↦ .pure (x k)) i).snd = (M.map (·.snd) *ᵥ x) i := by
  simp only [mulVec, snd_sum, snd_mul_pure_of_nonneg _ (hx _), Matrix.mulVec, dotProduct,
    Matrix.map_apply]

/-- **The product with a real vector is exact**: `M x = {A x | A ∈ M}` for `x ∈ ℝⁿ`
([Neumaier, Proposition 3.1.4][Neumaier1990], (10) there): each entry of `M` occurs once in
`∑ₖ Mᵢₖ xₖ`, and different rows use different entries. -/
theorem box_mulVec_pure (M : Matrix m n (NonemptyInterval ℝ)) (x : n → ℝ) :
    box (mulVec M fun k ↦ .pure (x k)) = (· *ᵥ x) '' matrixBox M := by
  ext y
  constructor
  · intro hy
    have hrow : ∀ i, ∃ a : n → ℝ, (∀ k, a k ∈ M i k) ∧ ∑ k, a k * x k = y i := by
      intro i
      choose l hl l' hl' hll using fun k ↦ exists_mul_eq_fst (M i k) (.pure (x k))
      choose r hr r' hr' hrr using fun k ↦ exists_mul_eq_snd (M i k) (.pure (x k))
      have hl'' : ∀ k, l' k = x k := fun k ↦ le_antisymm (hl' k).2 (hl' k).1
      have hr'' : ∀ k, r' k = x k := fun k ↦ le_antisymm (hr' k).2 (hr' k).1
      have hyi := mem_box.1 hy i
      rw [NonemptyInterval.mem_def] at hyi
      simp only [mulVec, fst_sum, snd_sum] at hyi
      have hle : ∑ k, (mul (M i k) (.pure (x k))).fst ≤ ∑ k, (mul (M i k) (.pure (x k))).snd :=
        hyi.1.trans hyi.2
      have hseg : y i ∈ segment ℝ (∑ k, (mul (M i k) (.pure (x k))).fst)
          (∑ k, (mul (M i k) (.pure (x k))).snd) := by
        rw [segment_eq_Icc hle]
        exact hyi
      obtain ⟨a, b, ha, hb, hab, hy'⟩ := hseg
      refine ⟨fun k ↦ a * l k + b * r k, fun k ↦ ?_, ?_⟩
      · have hc : Convex ℝ ((M i k : NonemptyInterval ℝ) : Set ℝ) := by
          change Convex ℝ (Icc _ _)
          exact convex_Icc _ _
        exact hc (hl k) (hr k) ha hb hab
      · rw [← hy']
        simp only [smul_eq_mul, Finset.mul_sum, ← hll, ← hrr, hl'', hr'', ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    choose a ha hsum using hrow
    exact ⟨Matrix.of a, fun i k ↦ ha i k,
      funext fun i ↦ by simp [Matrix.mulVec, dotProduct, hsum]⟩
  · rintro ⟨A, hA, rfl⟩
    exact mulVec_mem_box hA (mem_box.2 fun k ↦ NonemptyInterval.mem_pure_self _)

end Matrix

/-! ### Products of interval matrices -/

section MatMul

variable {m n p : Type*} [Fintype n]

/-- The **product of interval matrices** `(M N)ᵢₖ = ∑ⱼ Mᵢⱼ Nⱼₖ` in interval arithmetic
([Neumaier, Section 3.1][Neumaier1990]); real matrices enter as thin interval matrices
`C.map .pure`, as in the preconditioned matrix `C M`. -/
noncomputable def matMul (M : Matrix m n (NonemptyInterval ℝ))
    (N : Matrix n p (NonemptyInterval ℝ)) :
    Matrix m p (NonemptyInterval ℝ) :=
  Matrix.of fun i k ↦ ∑ j, mul (M i j) (N j k)

/-- The **inclusion property** of the interval matrix product. -/
theorem mul_mem_matrixBox_matMul {M : Matrix m n (NonemptyInterval ℝ)}
    {N : Matrix n p (NonemptyInterval ℝ)} {A : Matrix m n ℝ} {B : Matrix n p ℝ}
    (hA : A ∈ matrixBox M) (hB : B ∈ matrixBox N) : A * B ∈ matrixBox (matMul M N) :=
  fun i k ↦ by
    rw [Matrix.mul_apply]
    exact sum_mem_sum fun j _ ↦ mul_mem_mul (hA i j) (hB j k)

/-- **Inclusion isotonicity** of the interval matrix product
([Neumaier, Proposition 3.1.2][Neumaier1990], (7) there). -/
theorem matMul_mono {M M' : Matrix m n (NonemptyInterval ℝ)}
    {N N' : Matrix n p (NonemptyInterval ℝ)}
    (hM : ∀ i j, M' i j ≤ M i j) (hN : ∀ j k, N' j k ≤ N j k) (i : m) (k : p) :
    matMul M' N' i k ≤ matMul M N i k := by
  have h := fun j ↦ NonemptyInterval.le_def.1 (mul_mono (hM i j) (hN j k))
  rw [NonemptyInterval.le_def]
  simp only [matMul, Matrix.of_apply, fst_sum, snd_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ (h j).1, Finset.sum_le_sum fun j _ ↦ (h j).2⟩

/-- The midpoint of `C N` for a real matrix `C` is `C Ň`
([Neumaier, Proposition 3.1.12][Neumaier1990], (36) there). -/
theorem map_mid_matMul_map_pure_left (C : Matrix m n ℝ) (N : Matrix n p (NonemptyInterval ℝ)) :
    (matMul (C.map .pure) N).map mid = C * N.map mid := by
  ext i k
  simp [matMul, mid_sum, mid_pure_mul, Matrix.mul_apply]

/-- The radius of `C N` for a real matrix `C` is `|C| rad N`
([Neumaier, Proposition 3.1.12][Neumaier1990], (41) there). -/
theorem map_rad_matMul_map_pure_left (C : Matrix m n ℝ) (N : Matrix n p (NonemptyInterval ℝ)) :
    (matMul (C.map .pure) N).map rad = C.map abs * N.map rad := by
  ext i k
  simp [matMul, rad_sum, rad_pure_mul, Matrix.mul_apply]

/-- The midpoint of `M C` for a real matrix `C` is `M̌ C`
([Neumaier, Proposition 3.1.12][Neumaier1990], (36) there). -/
theorem map_mid_matMul_map_pure_right (M : Matrix m n (NonemptyInterval ℝ)) (C : Matrix n p ℝ) :
    (matMul M (C.map .pure)).map mid = M.map mid * C := by
  ext i k
  simp [matMul, mid_sum, mid_mul_pure, Matrix.mul_apply]

/-- The radius of `M C` for a real matrix `C` is `rad M |C|`
([Neumaier, Proposition 3.1.12][Neumaier1990], (39) there with a thin second factor). -/
theorem map_rad_matMul_map_pure_right (M : Matrix m n (NonemptyInterval ℝ)) (C : Matrix n p ℝ) :
    (matMul M (C.map .pure)).map rad = M.map rad * C.map abs := by
  ext i k
  simp [matMul, rad_sum, rad_mul_pure, Matrix.mul_apply]

/-- A point of `(C A)ᵢₖ` for a thin `C` is `∑ⱼ Cᵢⱼ Ãⱼₖ` with `Ãⱼₖ ∈ Aⱼₖ`. -/
theorem exists_eq_sum_of_mem_matMul_map_pure [DecidableEq n] {C : Matrix m n ℝ}
    {A : Matrix n p (NonemptyInterval ℝ)} {i : m} {k : p} {β : ℝ}
    (h : β ∈ matMul (C.map .pure) A i k) :
    ∃ g : n → ℝ, (∀ j, g j ∈ A j k) ∧ β = ∑ j, C i j * g j := by
  simp only [matMul, Matrix.of_apply, Matrix.map_apply] at h
  obtain ⟨f, g, hfg, rfl⟩ := exists_eq_sum_mul_of_mem h
  refine ⟨g, fun j ↦ (hfg j).2, Finset.sum_congr rfl fun j _ ↦ ?_⟩
  rw [show f j = C i j by simpa using (hfg j).1]

/-- A point of `(C b)ᵢ` for a thin `C` is `∑ⱼ Cᵢⱼ b̃ⱼ` with `b̃ⱼ ∈ bⱼ`. -/
theorem exists_eq_sum_of_mem_mulVec_map_pure [DecidableEq n] {C : Matrix m n ℝ}
    {b : n → NonemptyInterval ℝ} {i : m} {α : ℝ} (h : α ∈ mulVec (C.map .pure) b i) :
    ∃ t : n → ℝ, (∀ j, t j ∈ b j) ∧ α = ∑ j, C i j * t j := by
  simp only [mulVec, Matrix.map_apply] at h
  obtain ⟨f, g, hfg, rfl⟩ := exists_eq_sum_mul_of_mem h
  refine ⟨g, fun j ↦ (hfg j).2, Finset.sum_congr rfl fun j _ ↦ ?_⟩
  rw [show f j = C i j by simpa using (hfg j).1]

end MatMul

/-! ### The solution set -/

section SolutionSet

variable {ι m n : Type*}

/-- Two boxes meet iff all their sides meet. -/
theorem box_inter_nonempty_iff {X Y : ι → NonemptyInterval ℝ} :
    (box X ∩ box Y).Nonempty ↔ ∀ i, ∃ y, y ∈ X i ∧ y ∈ Y i := by
  constructor
  · rintro ⟨y, hX, hY⟩ i
    exact ⟨y i, mem_box.1 hX i, mem_box.1 hY i⟩
  · intro h
    choose y hX hY using h
    exact ⟨y, mem_box.2 hX, mem_box.2 hY⟩

variable [Fintype n] {M N : Matrix m n (NonemptyInterval ℝ)} {b c : m → NonemptyInterval ℝ}
  {x : n → ℝ}

/-- The **solution set** `Σ(M, b) = {x | A x = b' for some A ∈ M, b' ∈ b}` of the linear interval
equation with coefficients `M` and right-hand side `b` ([Neumaier, Section 3.4][Neumaier1990]). -/
def solutionSet (M : Matrix m n (NonemptyInterval ℝ)) (b : m → NonemptyInterval ℝ) :
    Set (n → ℝ) :=
  {x | ∃ A ∈ matrixBox M, A *ᵥ x ∈ box b}

/-- Membership in the solution set. -/
theorem mem_solutionSet : x ∈ solutionSet M b ↔ ∃ A ∈ matrixBox M, A *ᵥ x ∈ box b := Iff.rfl

/-- The solution set grows with the data ([Neumaier, Section 3.4][Neumaier1990], (4) there). -/
theorem solutionSet_mono (hNM : ∀ i k, N i k ≤ M i k) (hcb : c ≤ b) :
    solutionSet N c ⊆ solutionSet M b := fun _ ⟨A, hA, hx⟩ ↦
  ⟨A, matrixBox_mono hNM hA, box_mono hcb hx⟩

/-- **Beeck's theorem** ([Neumaier, Theorem 3.4.3][Neumaier1990]): `x ∈ Σ(M, b)` iff the
interval vector `M x` meets `b`. -/
theorem mem_solutionSet_iff_inter_nonempty :
    x ∈ solutionSet M b ↔ (box (mulVec M fun k ↦ .pure (x k)) ∩ box b).Nonempty := by
  rw [box_mulVec_pure]
  constructor
  · rintro ⟨A, hA, hb⟩
    exact ⟨A *ᵥ x, ⟨A, hA, rfl⟩, hb⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, hb⟩
    exact ⟨A, hA, hb⟩

/-- **Beeck's theorem**, second form ([Neumaier, Theorem 3.4.3][Neumaier1990]):
`x ∈ Σ(M, b)` iff `0 ∈ M x - b`. -/
theorem mem_solutionSet_iff_zero_mem :
    x ∈ solutionSet M b ↔ (0 : m → ℝ) ∈ box ((mulVec M fun k ↦ .pure (x k)) - b) := by
  rw [mem_solutionSet_iff_inter_nonempty, box_inter_nonempty_iff, mem_box]
  simp only [Pi.sub_apply, Pi.zero_apply, zero_mem_sub_iff]

/-- The **Oettli–Prager theorem** ([Neumaier, Corollary 3.4.4][Neumaier1990]; by Neumaier's
remarks to Section 3.4 due to [Oettli–Prager][OettliPrager1964]): `x ∈ Σ(M, b)` iff
`|Ǎ x - b̌| ≤ rad M |x| + rad b`. -/
theorem mem_solutionSet_iff_abs_sub_le :
    x ∈ solutionSet M b ↔ |M.map mid *ᵥ x - mid ∘ b| ≤ M.map rad *ᵥ |x| + rad ∘ b := by
  rw [mem_solutionSet_iff_inter_nonempty, box_inter_nonempty_iff, Pi.le_def]
  refine forall_congr' fun i ↦ ?_
  rw [exists_mem_and_mem_iff, mid_mulVec_pure, rad_mulVec_pure]
  simp

/-- The solution set is closed: by the Oettli–Prager theorem it is defined by continuous
inequalities. -/
theorem isClosed_solutionSet (M : Matrix m n (NonemptyInterval ℝ)) (b : m → NonemptyInterval ℝ) :
    IsClosed (solutionSet M b) := by
  have : solutionSet M b =
      {x | |M.map mid *ᵥ x - mid ∘ b| ≤ M.map rad *ᵥ |x| + rad ∘ b} := by
    ext x
    exact mem_solutionSet_iff_abs_sub_le
  rw [this]
  have habs : Continuous fun x : n → ℝ ↦ |x| := continuous_pi fun k ↦ (continuous_apply k).abs
  exact isClosed_le (continuous_pi fun i ↦ (continuous_apply i |>.comp
    ((continuous_const.matrix_mulVec continuous_id).sub continuous_const)).abs)
    ((continuous_const.matrix_mulVec habs).add continuous_const)

/-- **The solution set in a closed orthant** is a convex polyhedron: on the orthant
`{x | 0 ≤ sₖ xₖ}` of a sign vector `s` (`|sₖ| = 1`), the Oettli–Prager inequality is the system
of linear inequalities `(Ǎ - rad M D) x ≤ sup b`, `inf b ≤ (Ǎ + rad M D) x` with `D = diag s`.
Neumaier does not state this in Chapter 3; it follows from
`ConvexAnalysis.IntervalArith.mem_solutionSet_iff_abs_sub_le`. -/
theorem solutionSet_inter_orthant [DecidableEq n] {s : n → ℝ} (hs : ∀ k, |s k| = 1) :
    solutionSet M b ∩ {x | ∀ k, 0 ≤ s k * x k} =
      {x | (∀ k, 0 ≤ s k * x k) ∧ (M.map mid - M.map rad * Matrix.diagonal s) *ᵥ x ≤ (·.snd) ∘ b ∧
        (·.fst) ∘ b ≤ (M.map mid + M.map rad * Matrix.diagonal s) *ᵥ x} := by
  have habs : ∀ x : n → ℝ, (∀ k, 0 ≤ s k * x k) → |x| = Matrix.diagonal s *ᵥ x := by
    intro x ho
    ext k
    rw [mulVec_diagonal, Pi.abs_apply, ← abs_of_nonneg (ho k), abs_mul, hs k, one_mul]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  rw [mem_solutionSet_iff_abs_sub_le, sub_mulVec, add_mulVec, ← mulVec_mulVec, Pi.le_def,
    Pi.le_def, Pi.le_def]
  constructor
  · rintro ⟨hx, ho⟩
    rw [habs x ho] at hx
    refine ⟨ho, fun i ↦ ?_, fun i ↦ ?_⟩ <;> have := abs_le.1 (hx i) <;>
      simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply] at this ⊢
    · linarith [mid_add_rad (b i)]
    · linarith [mid_sub_rad (b i)]
  · rintro ⟨ho, h₁, h₂⟩
    rw [habs x ho]
    refine ⟨fun i ↦ abs_le.2 ⟨?_, ?_⟩, ho⟩ <;> have := h₁ i <;> have := h₂ i <;>
      simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply] at * <;>
      linarith [mid_add_rad (b i), mid_sub_rad (b i)]

/-- The solution set is **convex in every closed orthant**. -/
theorem convex_solutionSet_inter_orthant [DecidableEq n] {s : n → ℝ} (hs : ∀ k, |s k| = 1) :
    Convex ℝ (solutionSet M b ∩ {x | ∀ k, 0 ≤ s k * x k}) := by
  rw [solutionSet_inter_orthant hs]
  have ho : Convex ℝ {x : n → ℝ | ∀ k, 0 ≤ s k * x k} := by
    have : {x : n → ℝ | ∀ k, 0 ≤ s k * x k} = Matrix.mulVecLin (Matrix.diagonal s) ⁻¹' Ici 0 := by
      ext x
      simp [Pi.le_def, mulVec_diagonal]
    rw [this]
    exact (convex_Ici 0).linear_preimage _
  exact ho.inter (((convex_Iic _).linear_preimage (Matrix.mulVecLin _)).inter
    ((convex_Ici _).linear_preimage (Matrix.mulVecLin _)))

/-- **Preconditioning** ([Neumaier, Section 4.1][Neumaier1990]): for a real matrix `C`, the
solutions of `M x = b` solve the preconditioned system `(C M) x = C b`. -/
theorem solutionSet_subset_solutionSet_matMul {l : Type*} [Fintype m] (C : Matrix l m ℝ) :
    solutionSet M b ⊆ solutionSet (matMul (C.map .pure) M) (mulVec (C.map .pure) b) := by
  rintro x ⟨A, hA, hx⟩
  refine ⟨C * A, mul_mem_matrixBox_matMul (mem_matrixBox_map_pure C) hA, ?_⟩
  rw [← mulVec_mulVec]
  exact mulVec_mem_box (mem_matrixBox_map_pure C) hx

end SolutionSet

/-! ### Regularity -/

section Regular

variable {m n : Type*} [Fintype n] {M N : Matrix m n (NonemptyInterval ℝ)}

/-- An interval matrix `M` is **regular** if every `A ∈ M` has rank `n`, that is, `A x = 0` only
for `x = 0` ([Neumaier, Section 3.4][Neumaier1990]). For square matrices this means that every
`A ∈ M` is invertible (`ConvexAnalysis.IntervalArith.isRegular_iff_forall_isUnit`). -/
protected def IsRegular (M : Matrix m n (NonemptyInterval ℝ)) : Prop :=
  ∀ A ∈ matrixBox M, ∀ x : n → ℝ, A *ᵥ x = 0 → x = 0

/-- A square interval matrix is regular iff all its matrices are invertible. -/
theorem isRegular_iff_forall_isUnit [DecidableEq n] {M : Matrix n n (NonemptyInterval ℝ)} :
    IntervalArith.IsRegular M ↔ ∀ A ∈ matrixBox M, IsUnit A := by
  refine forall₂_congr fun A _ ↦ ?_
  rw [← mulVec_injective_iff_isUnit]
  constructor
  · intro h x y hxy
    exact sub_eq_zero.1 (h _ (by rw [mulVec_sub, hxy, sub_self]))
  · intro h x hx
    exact h (by rw [hx, mulVec_zero])

/-- A matrix of a regular square interval matrix is invertible. -/
theorem IsRegular.isUnit [DecidableEq n] {M : Matrix n n (NonemptyInterval ℝ)}
    (h : IntervalArith.IsRegular M)
    {A : Matrix n n ℝ} (hA : A ∈ matrixBox M) : IsUnit A :=
  isRegular_iff_forall_isUnit.1 h A hA

/-- Interval matrices contained in a regular one are regular. -/
theorem IsRegular.mono (h : IntervalArith.IsRegular M) (hNM : ∀ i k, N i k ≤ M i k) :
    IntervalArith.IsRegular N :=
  fun A hA ↦ h A (matrixBox_mono hNM hA)

/-- **Characterization of regularity** ([Neumaier, Corollary 3.4.5][Neumaier1990], (i) ⇔ (ii)):
`M` is regular iff `0 ∈ M x` only for `x = 0`. -/
theorem isRegular_iff_zero_mem_mulVec :
    IntervalArith.IsRegular M ↔
      ∀ x : n → ℝ, (0 : m → ℝ) ∈ box (mulVec M fun k ↦ .pure (x k)) → x = 0 := by
  simp only [box_mulVec_pure, mem_image]
  exact ⟨fun h x ⟨A, hA, hAx⟩ ↦ h A hA x hAx, fun h A hA x hAx ↦ h x ⟨A, hA, hAx⟩⟩

/-- **Characterization of regularity** ([Neumaier, Corollary 3.4.5][Neumaier1990], (i) ⇔ (iii)):
`M` is regular iff `|Ǎ x| ≤ rad M |x|` only for `x = 0`; by the Oettli–Prager theorem
`|Ǎ x| ≤ rad M |x|` means `x ∈ Σ(M, 0)`. -/
theorem isRegular_iff_abs_mulVec_le :
    IntervalArith.IsRegular M ↔ ∀ x : n → ℝ, |M.map mid *ᵥ x| ≤ M.map rad *ᵥ |x| → x = 0 := by
  have h : ∀ x : n → ℝ, x ∈ solutionSet M 0 ↔ |M.map mid *ᵥ x| ≤ M.map rad *ᵥ |x| := by
    intro x
    rw [mem_solutionSet_iff_abs_sub_le]
    have h₁ : (mid ∘ (0 : m → NonemptyInterval ℝ)) = 0 := funext fun _ ↦ mid_zero
    have h₂ : (rad ∘ (0 : m → NonemptyInterval ℝ)) = 0 := funext fun _ ↦ rad_zero
    rw [h₁, h₂, sub_zero, add_zero]
  have hb : box (0 : m → NonemptyInterval ℝ) = {0} := by
    ext y
    simp only [mem_box, Pi.zero_apply, mem_singleton_iff, funext_iff]
    exact forall_congr' fun i ↦ ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
  simp only [← h, mem_solutionSet, hb, mem_singleton_iff]
  exact ⟨fun h x ⟨A, hA, hAx⟩ ↦ h A hA x hAx, fun h A hA x hAx ↦ h x ⟨A, hA, hAx⟩⟩

/-- If the preconditioned matrix `C M` is regular for a real matrix `C`, so is `M`
([Neumaier, Section 4.1][Neumaier1990]). -/
theorem IsRegular.of_matMul_map_pure {l : Type*} [Fintype m] {C : Matrix l m ℝ}
    (h : IntervalArith.IsRegular (matMul (C.map .pure) M)) : IntervalArith.IsRegular M :=
  fun A hA x hx ↦ h (C * A) (mul_mem_matrixBox_matMul (mem_matrixBox_map_pure C) hA) x
    (by rw [← mulVec_mulVec, hx, mulVec_zero])

end Regular

/-! ### The hull of a bounded set -/

section Hull

variable {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}

/-- The coordinates of a bounded set of vectors are bounded. -/
theorem exists_abs_le_of_isBounded (hb : Bornology.IsBounded S) :
    ∃ C, ∀ x ∈ S, ∀ i, |x i| ≤ C := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  exact ⟨C, fun x hx i ↦ (norm_le_pi_norm x i).trans (hC x hx)⟩

/-- The coordinates of a bounded set are bounded below. -/
theorem bddBelow_image_apply (hb : Bornology.IsBounded S) (i : ι) :
    BddBelow ((fun x ↦ x i) '' S) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_isBounded hb
  exact ⟨-C, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.1 (hC x hx i)).1⟩

/-- The coordinates of a bounded set are bounded above. -/
theorem bddAbove_image_apply (hb : Bornology.IsBounded S) (i : ι) :
    BddAbove ((fun x ↦ x i) '' S) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_isBounded hb
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.1 (hC x hx i)).2⟩

/-- The **hull** `□S` of a nonempty bounded set `S` of vectors: the least interval vector whose box
contains `S` ([Neumaier, Section 3.1][Neumaier1990]). -/
noncomputable def boxHull (S : Set (ι → ℝ)) (hS : S.Nonempty) (hb : Bornology.IsBounded S) :
    ι → NonemptyInterval ℝ :=
  fun i ↦ ⟨(sInf ((fun x ↦ x i) '' S), sSup ((fun x ↦ x i) '' S)), by
    obtain ⟨x, hx⟩ := hS
    exact (csInf_le (bddBelow_image_apply hb i) ⟨x, hx, rfl⟩).trans
      (le_csSup (bddAbove_image_apply hb i) ⟨x, hx, rfl⟩)⟩

variable {hS : S.Nonempty} {hb : Bornology.IsBounded S}

/-- The lower endpoints of the box hull are the coordinatewise infima. -/
theorem fst_boxHull (i : ι) : (boxHull S hS hb i).fst = sInf ((fun x ↦ x i) '' S) := rfl

/-- The upper endpoints of the box hull are the coordinatewise suprema. -/
theorem snd_boxHull (i : ι) : (boxHull S hS hb i).snd = sSup ((fun x ↦ x i) '' S) := rfl

/-- A set lies in the box of its hull. -/
theorem subset_box_boxHull : S ⊆ box (boxHull S hS hb) := fun x hx ↦
  mem_box.2 fun i ↦ ⟨csInf_le (bddBelow_image_apply hb i) ⟨x, hx, rfl⟩,
    le_csSup (bddAbove_image_apply hb i) ⟨x, hx, rfl⟩⟩

/-- The hull is the least interval vector whose box contains the set. -/
theorem boxHull_le_iff {X : ι → NonemptyInterval ℝ} : boxHull S hS hb ≤ X ↔ S ⊆ box X := by
  refine ⟨fun h ↦ subset_box_boxHull.trans (box_mono h), fun h i ↦ ?_⟩
  rw [NonemptyInterval.le_def]
  refine ⟨le_csInf (hS.image _) ?_, csSup_le (hS.image _) ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_box.1 (h hx) i).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_box.1 (h hx) i).2

/-- The hull of a compact set: its lower endpoints are attained. -/
theorem exists_mem_eq_fst_boxHull (hc : IsCompact S) (i : ι) :
    ∃ x ∈ S, x i = (boxHull S hS hb i).fst := by
  obtain ⟨x, hx, h⟩ := (hc.image (continuous_apply i)).sInf_mem (hS.image fun x ↦ x i)
  exact ⟨x, hx, h⟩

/-- The hull of a compact set: its upper endpoints are attained. -/
theorem exists_mem_eq_snd_boxHull (hc : IsCompact S) (i : ι) :
    ∃ x ∈ S, x i = (boxHull S hS hb i).snd := by
  obtain ⟨x, hx, h⟩ := (hc.image (continuous_apply i)).sSup_mem (hS.image fun x ↦ x i)
  exact ⟨x, hx, h⟩

/-- If the set has a least element, it is the vector of lower endpoints of the hull. -/
theorem fst_boxHull_of_isLeast {x : ι → ℝ} (h : IsLeast S x) (i : ι) :
    (boxHull S hS hb i).fst = x i :=
  IsLeast.csInf_eq ⟨⟨x, h.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact h.2 hy i⟩

/-- If the set has a greatest element, it is the vector of upper endpoints of the hull. -/
theorem snd_boxHull_of_isGreatest {x : ι → ℝ} (h : IsGreatest S x) (i : ι) :
    (boxHull S hS hb i).snd = x i :=
  IsGreatest.csSup_eq ⟨⟨x, h.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact h.2 hy i⟩

/-- A bound on the absolute values of the points bounds the magnitude of the hull. -/
theorem mag_boxHull_le {i : ι} {C : ℝ} (h : ∀ x ∈ S, |x i| ≤ C) : mag (boxHull S hS hb i) ≤ C := by
  obtain ⟨y, hy⟩ := hS
  have hl := bddBelow_image_apply hb i
  have hu := bddAbove_image_apply hb i
  refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)
  · exact le_csInf ⟨y i, y, hy, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.1 (h x hx)).1)
  · exact (csInf_le hl ⟨y, hy, rfl⟩).trans (abs_le.1 (h y hy)).2
  · exact (abs_le.1 (h y hy)).1.trans (le_csSup hu ⟨y, hy, rfl⟩)
  · exact csSup_le ⟨y i, y, hy, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.1 (h x hx)).2)

end Hull

/-! ### The hull of the solution set -/

section SolutionHull

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {M N : Matrix m n (NonemptyInterval ℝ)} {b c : m → NonemptyInterval ℝ}

/-- A real matrix of rank `n` has an invertible Gram matrix `Aᵀ A`. -/
theorem isUnit_transpose_mul_self {A : Matrix m n ℝ} (h : ∀ x, A *ᵥ x = 0 → x = 0) :
    IsUnit (Aᵀ * A) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  rw [← sub_eq_zero]
  refine h _ (dotProduct_self_eq_zero.1 ?_)
  have : (Aᵀ * A) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  rw [← mulVec_mulVec, mulVec_transpose] at this
  rw [dotProduct_mulVec, this, zero_dotProduct]

/-- **The solution set of a regular interval matrix is bounded**
([Neumaier, Section 3.4][Neumaier1990]):
each solution is `(Aᵀ A)⁻¹ Aᵀ b'` with `A ∈ M`, `b' ∈ b`, a continuous function on the compact set
`M × b`. -/
theorem IsRegular.isBounded_solutionSet (h : IntervalArith.IsRegular M)
    (b : m → NonemptyInterval ℝ) :
    Bornology.IsBounded (solutionSet M b) := by
  set f : Matrix m n ℝ × (m → ℝ) → n → ℝ := fun p ↦ (p.1ᵀ * p.1)⁻¹ *ᵥ (p.1ᵀ *ᵥ p.2)
  have hK : IsCompact (matrixBox M ×ˢ box b) := (isCompact_matrixBox M).prod isCompact_Icc
  have hf : ContinuousOn f (matrixBox M ×ˢ box b) := by
    intro p hp
    have hu := isUnit_transpose_mul_self (h p.1 hp.1)
    have hdet : (p.1ᵀ * p.1).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    have hinv : ContinuousAt (fun q : Matrix m n ℝ × (m → ℝ) ↦ (q.1ᵀ * q.1)⁻¹) p := by
      refine ContinuousAt.comp (g := Inv.inv) ?_ ?_
      · refine continuousAt_matrix_inv _ ?_
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hdet
      · exact ((continuous_fst.matrix_transpose).matrix_mul continuous_fst).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuous_fst.matrix_mulVec continuous_snd).continuousAt).comp
      (hinv.prodMk (continuous_fst.matrix_transpose.matrix_mulVec continuous_snd).continuousAt)
  refine ((hK.image_of_continuousOn hf).isBounded).subset ?_
  rintro x ⟨A, hA, hx⟩
  refine ⟨(A, A *ᵥ x), ⟨hA, hx⟩, ?_⟩
  have hu := isUnit_transpose_mul_self (h A hA)
  change (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ x)) = x
  rw [mulVec_mulVec (M := Aᵀ), mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 hu), one_mulVec]

/-- The solution set of a regular interval matrix is compact. -/
theorem IsRegular.isCompact_solutionSet (h : IntervalArith.IsRegular M)
    (b : m → NonemptyInterval ℝ) :
    IsCompact (solutionSet M b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_solutionSet M b) (h.isBounded_solutionSet b)

/-- For a regular square interval matrix, `Σ(M, b) = {A⁻¹ b' | A ∈ M, b' ∈ b}`
([Neumaier, Section 3.4][Neumaier1990], (5) there). -/
theorem IsRegular.solutionSet_eq_image {M : Matrix n n (NonemptyInterval ℝ)}
    (h : IntervalArith.IsRegular M)
    (b : n → NonemptyInterval ℝ) :
    solutionSet M b =
      (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1⁻¹ *ᵥ p.2) '' (matrixBox M ×ˢ box b) := by
  ext x
  constructor
  · rintro ⟨A, hA, hx⟩
    refine ⟨(A, A *ᵥ x), ⟨hA, hx⟩, ?_⟩
    simp only [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
      (h.isUnit hA)), one_mulVec]
  · rintro ⟨⟨A, c⟩, ⟨hA, hc⟩, rfl⟩
    refine ⟨A, hA, ?_⟩
    simpa only [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      (h.isUnit hA)), one_mulVec] using hc

/-- The solution set of a regular square interval matrix is nonempty. -/
theorem IsRegular.solutionSet_nonempty {M : Matrix n n (NonemptyInterval ℝ)}
    (h : IntervalArith.IsRegular M)
    (b : n → NonemptyInterval ℝ) : (solutionSet M b).Nonempty := by
  rw [h.solutionSet_eq_image]
  exact ((nonempty_of_mem (map_mid_mem_matrixBox M)).prod (box_nonempty b)).image _

/-- The **hull** `Mᴴ b = □Σ(M, b)` of the solution set of a regular square interval matrix `M`
([Neumaier, Section 3.4][Neumaier1990], (3) there); `b ↦ Mᴴ b` is Neumaier's *hull inverse*. -/
noncomputable def hull (M : Matrix n n (NonemptyInterval ℝ)) (b : n → NonemptyInterval ℝ)
    (h : IntervalArith.IsRegular M) : n → NonemptyInterval ℝ :=
  boxHull (solutionSet M b) (h.solutionSet_nonempty b) (h.isBounded_solutionSet b)

variable {M N : Matrix n n (NonemptyInterval ℝ)} {b c : n → NonemptyInterval ℝ}

/-- The solution set lies in the box of its hull. -/
theorem solutionSet_subset_box_hull (h : IntervalArith.IsRegular M) :
    solutionSet M b ⊆ box (hull M b h) :=
  subset_box_boxHull

/-- The hull is the least interval vector that encloses the solution set. -/
theorem hull_le_iff (h : IntervalArith.IsRegular M) {X : n → NonemptyInterval ℝ} :
    hull M b h ≤ X ↔ solutionSet M b ⊆ box X :=
  boxHull_le_iff

/-- The lower endpoints of the hull are attained by solutions. -/
theorem exists_mem_solutionSet_eq_fst_hull (h : IntervalArith.IsRegular M) (i : n) :
    ∃ x ∈ solutionSet M b, x i = (hull M b h i).fst :=
  exists_mem_eq_fst_boxHull (h.isCompact_solutionSet b) i

/-- The upper endpoints of the hull are attained by solutions. -/
theorem exists_mem_solutionSet_eq_snd_hull (h : IntervalArith.IsRegular M) (i : n) :
    ∃ x ∈ solutionSet M b, x i = (hull M b h i).snd :=
  exists_mem_eq_snd_boxHull (h.isCompact_solutionSet b) i

/-- **Monotonicity of the hull** ([Neumaier, Section 3.4][Neumaier1990], (4) there). -/
theorem hull_mono (hM : IntervalArith.IsRegular M) (hN : IntervalArith.IsRegular N)
    (hNM : ∀ i k, N i k ≤ M i k) (hcb : c ≤ b) : hull N c hN ≤ hull M b hM :=
  (hull_le_iff hN).2 ((solutionSet_mono hNM hcb).trans (solutionSet_subset_box_hull hM))

end SolutionHull

/-! ### Example: a nonconvex solution set -/

section Butterfly

/-- **The butterfly** ([Neumaier, Example 3.4.1][Neumaier1990]): for
`M = ([2, 4], [-1, 1]; [-1, 1], [2, 4])` and `b = ([-3, 3], 0)`, the solution set is
`{x | 2 |x₂| ≤ |x₁|, 2 |x₁| ≤ 3 + |x₂|}`. -/
theorem solutionSet_butterfly :
    solutionSet !![(⟨(2, 4), by norm_num⟩ : NonemptyInterval ℝ), ⟨(-1, 1), by norm_num⟩;
      ⟨(-1, 1), by norm_num⟩, ⟨(2, 4), by norm_num⟩] ![⟨(-3, 3), by norm_num⟩, 0] =
      {x | 2 * |x 1| ≤ |x 0| ∧ 2 * |x 0| ≤ 3 + |x 1|} := by
  ext x
  rw [mem_solutionSet_iff_abs_sub_le]
  simp only [Pi.le_def, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Pi.abs_apply, Pi.sub_apply, Pi.add_apply,
    Function.comp_apply, mid, rad, NonemptyInterval.fst_zero, NonemptyInterval.snd_zero,
    mem_ofPred_eq]
  norm_num [abs_mul]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **The solution set of a linear interval equation need not be convex**
([Neumaier, Example 3.4.1][Neumaier1990]): the butterfly contains `(2, 1)` and `(2, -1)` but not
their midpoint `(2, 0)`. -/
theorem not_convex_solutionSet_butterfly :
    ¬ Convex ℝ (solutionSet !![(⟨(2, 4), by norm_num⟩ : NonemptyInterval ℝ),
      ⟨(-1, 1), by norm_num⟩; ⟨(-1, 1), by norm_num⟩, ⟨(2, 4), by norm_num⟩]
      ![⟨(-3, 3), by norm_num⟩, 0]) := by
  rw [solutionSet_butterfly]
  intro hc
  have h := hc (x := ![2, 1]) (y := ![2, -1]) (by norm_num) (by norm_num) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h

end Butterfly

end IntervalArith

end ConvexAnalysis
