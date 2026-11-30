/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalNewton
public import ConvexAnalysis.Kantorovich
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The radii polynomial theorem

Computer-assisted proofs in rigorous numerics show that an equation `F x = 0` on a Banach space
has a unique solution near a numerical approximation `x₀`. One picks an approximate inverse `A`
of `F'(x₀)` and bounds, with ball or interval arithmetic,
* the defect `‖A (F x₀)‖ ≤ Y`, and
* the deviation of `A F'(x)` from the identity, `‖1 - A F'(x)‖ ≤ Z` for `x ∈ closedBall x₀ r`.

If the **radii polynomial** `p(r) = Y + Z r - r` is `≤ 0` and `Z < 1`, the Newton-like map
`T x = x - A (F x)` maps `closedBall x₀ r` into itself and is a contraction there (mean value
theorem), so by Banach's fixed point theorem `T` has a unique fixed point in the ball, which is
the unique zero of `F` in the ball if `A` is injective [Day, Lessard, Mischaikow][DLM2007],
[van den Berg, Lessard][vandenBergLessard2015]. The bound `Z = Z(r)` may depend on `r`; in the
common case `Z(r) = Z₀ + Z₁ r` the polynomial `p(r) = Z₁ r² - (1 - Z₀) r + Y` is quadratic, and
it is negative exactly between its two zeros.

## Main definitions

* `ConvexAnalysis.newtonLikeMap A F`: the map `x ↦ x - A (F x)`.
* `ConvexAnalysis.radiiPolynomialRoot a b Y`: the smaller zero `2 Y / (b + √(b² - 4 a Y))` of
  `a r² - b r + Y`.

## Main statements

* `ConvexAnalysis.exists_apply_eq_zero_of_mapsTo`: the core statement. If `T` maps the closed ball
  into itself and `‖1 - A F'(x)‖ ≤ Z < 1` on it, then `A (F x) = 0` has a unique solution in the
  ball, and the iterates of `T` from `x₀` (the **simplified Newton method**) converge to it.
* `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial`: the **radii polynomial theorem**.
  If `A` is injective, `‖A (F x₀)‖ ≤ Y`, `‖1 - A F'(x)‖ ≤ Z < 1` on `closedBall x₀ r` and
  `Y + Z r ≤ r`, then `F` has a unique zero in `closedBall x₀ r`; it lies in
  `closedBall x₀ (Y / (1 - Z))` (`ConvexAnalysis.norm_sub_le_div_of_apply_eq_zero`).
  `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_neg` is the form `p(r) < 0`, `r ≥ 0`
  of the literature, where `Z < 1` follows.
* `ConvexAnalysis.exists_eq_zero_of_radii_polynomial_affine`: the case `Z(r) = Z₀ + Z₁ r`. A zero
  exists in the ball of radius `r₋`, the smaller zero of `p`, and it is the only zero `y` in
  `closedBall x₀ r₀` with `‖y - x₀‖ ≤ r₋` or `‖y - x₀‖ < r₊`, the larger zero
  (`ConvexAnalysis.radiiPolynomial_eq_mul`: `p(r) = (r - r₋)(2 Z₁ r - (b + √Δ)) / 2`, and
  `ConvexAnalysis.radiiPolynomial_neg_iff`: `p(r) < 0` exactly for `r₋ < r < r₊`).
* `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_lipschitz` and
  `ConvexAnalysis.exists_eq_zero_of_radii_polynomial_lipschitz`: the sharper form for a
  Lipschitz bound `‖A (F'(x) - F'(x₀))‖ ≤ Z₂ ‖x - x₀‖`, with the polynomial
  `Y + Z₀ r + Z₂ / 2 r² - r` (Taylor's formula instead of the mean value theorem).
* `ConvexAnalysis.existsUnique_eq_zero_of_kantorovich`: for `A = F'(x₀)⁻¹`, the sharper
  polynomial is Kantorovich's majorant, and for `h = ω η < 1 / 2` the radii polynomial theorem
  gives the unique zero in `closedBall x₀ t⋆` of `ConvexAnalysis.newton_kantorovich_affine`,
  with the simplified Newton method instead of Newton's method.
* `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_of_finiteDimensional`: in finite
  dimension `A` is injective as soon as `‖1 - A F'(x₀)‖ < 1`.
* `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_real`: the scalar form for
  `f : ℝ → ℝ`, with a number `a` as approximate inverse.
* `ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_ball`: the **Krawczyk test on a ball** of
  `ι → ℝ` with the sup norm: if `𝒜` encloses the slopes of `f` on the ball,
  `‖(1 - Y A) u‖ ≤ Z ‖u‖` for `A ∈ 𝒜`, and `‖Y f x₀‖ + Z r < r`, then `f` has a unique zero in
  the ball.

## Implementation notes

* **Three existence theorems.** The radii polynomial theorem is a contraction argument in a ball:
  it needs a derivative and a bound on `1 - A F'` over the whole ball, and it proves that the
  simplified Newton method `x ↦ x - A (F x)` converges. The Krawczyk test
  (`ConvexAnalysis.IntervalNewton`) is Brouwer's fixed point theorem on a box: it needs only
  slopes, no contraction, and its strict form proves uniqueness by a separate argument. The
  Kantorovich theorem (`ConvexAnalysis.Kantorovich`) follows Newton's iterates with a majorant
  sequence and allows `h = 1 / 2`, where the Lipschitz bound `ω t⋆` of `T` on `closedBall x₀ t⋆`
  reaches `1`; it gives uniqueness in the bigger ball of radius `t⋆⋆`. On a ball of `ι → ℝ`
  with the sup norm, the Krawczyk condition `K(X) ⊆ interior X` follows from the radii
  polynomial condition `‖Y f x₀‖ + Z r < r`
  (`ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_ball`); this file derives the ball form of
  Krawczyk from the box form, which needs no derivatives.
* `F'` is a derivative within the closed ball (`HasFDerivWithinAt F (F' x) (closedBall x₀ r) x`),
  so `F` need only be defined near the ball; a derivative on a bigger set restricts with
  `HasFDerivWithinAt.mono`.
* `F : E → G` and `A : G →L[ℝ] E` may have different spaces, as for maps between sequence spaces
  in rigorous numerics. Only `E` needs to be complete. Injectivity of `A` is needed only for
  existence: every zero of `F` in the ball is a fixed point of `T`, so uniqueness holds for any
  `A`. It is assumed separately, as in the literature; in finite dimension with `G = E` it
  follows from `‖1 - A F'(x₀)‖ < 1`.
* The radius-dependent bound `Z(r)` of the literature, `sup_{x ∈ closedBall x₀ r} ‖1 - A F'(x)‖`,
  enters the single-radius theorems as the number `Z`. The affine theorems take the pointwise
  bound `‖1 - A F'(x)‖ ≤ Z₀ + Z₁ ‖x - x₀‖` on a ball of radius `r₀`, which gives
  `Z(r) ≤ Z₀ + Z₁ r` for every `r ≤ r₀`.
* The zeros of `a r² - b r + Y` are written without division by `a`, as
  `r₋ = 2 Y / (b + √Δ)` and `2 a r₊ = b + √Δ` with `Δ = b² - 4 a Y`, so that `a = 0` is allowed
  (then `r₋ = Y / b` and `r₊ = ∞`), as in `ConvexAnalysis.kantorovichRadius`, which is
  `radiiPolynomialRoot (ω / 2) 1 η` (`ConvexAnalysis.kantorovichRadius_eq_radiiPolynomialRoot`).
* With the crude bound `Z(r) = Z₀ + Z₁ r` from `‖A (F' x - F' x₀)‖ ≤ Z₁ ‖x - x₀‖`, the mean value
  theorem gives the polynomial `Z₁ r² - (1 - Z₀) r + Y`; Taylor's formula with the same Lipschitz
  bound halves the quadratic term. For `A = F'(x₀)⁻¹`, `Z₀ = 0`, `Z₁ = ω` and `Y = η` the crude
  form needs `4 ω η ≤ 1`, the sharp one `2 ω η < 1`, close to Kantorovich's `2 ω η ≤ 1`.
* Mathlib has Banach's fixed point theorem (`ContractingWith.exists_fixedPoint'`), the mean value
  inequality (`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`) and no radii polynomial
  or Krawczyk theorem; on 2026-11-30 no Mathlib pull request mentioned "radii polynomial",
  "Krawczyk", "rigorous numerics" or "computer-assisted proof".

## References

* [S. Day, J.-P. Lessard, K. Mischaikow, *Validated continuation for equilibria of
  PDEs*][DLM2007], SIAM J. Numer. Anal. 45 (2007), 1398–1424.
* [J. B. van den Berg, J.-P. Lessard, *Rigorous numerics in dynamics*][vandenBergLessard2015],
  Notices Amer. Math. Soc. 62 (2015), 1057–1061.
* [S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*][Rump2010],
  Acta Numerica 19 (2010), 287–449.
* [L. V. Kantorovich, G. P. Akilov, *Functional Analysis*][KantorovichAkilov1982], 2nd ed.,
  Pergamon 1982, Chapter XVIII.
* [R. Krawczyk, *Newton-Algorithmen zur Bestimmung von Nullstellen mit
  Fehlerschranken*][Krawczyk1969], Computing 4 (1969), 187–201.

## Tags

radii polynomial, computer-assisted proof, rigorous numerics, Newton–Kantorovich, simplified
Newton method, contraction mapping, Krawczyk operator, a posteriori existence
-/

@[expose] public section

open Set Filter Topology Metric Function

namespace ConvexAnalysis

/-! ### The quadratic radii polynomial -/

section Scalar

/-- The smaller zero `r₋ = 2 Y / (b + √(b² - 4 a Y))` of the quadratic `a r² - b r + Y`, written
without division by `a`; for `a = 0` it is the zero `Y / b` of `-b r + Y`. -/
noncomputable def radiiPolynomialRoot (a b Y : ℝ) : ℝ := 2 * Y / (b + √(b ^ 2 - 4 * a * Y))

variable {a b Y : ℝ}

/-- `r₋ ≥ 0` for `b > 0` and `Y ≥ 0`. -/
theorem radiiPolynomialRoot_nonneg (hb : 0 < b) (hY : 0 ≤ Y) : 0 ≤ radiiPolynomialRoot a b Y := by
  unfold radiiPolynomialRoot
  positivity

/-- `2 a r₋ = b - √Δ`. -/
theorem two_mul_mul_radiiPolynomialRoot (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) :
    2 * a * radiiPolynomialRoot a b Y = b - √(b ^ 2 - 4 * a * Y) := by
  have hs := Real.sq_sqrt (sub_nonneg.2 hΔ)
  have hpos : 0 < b + √(b ^ 2 - 4 * a * Y) := by positivity
  rw [radiiPolynomialRoot, mul_div_assoc', div_eq_iff hpos.ne']
  linear_combination hs

/-- The **factorization** `a r² - b r + Y = (r - r₋) (2 a r - (b + √Δ)) / 2` of the radii
polynomial, with `r₋ = radiiPolynomialRoot a b Y`; the second factor vanishes at the larger
zero `r₊`. -/
theorem radiiPolynomial_eq_mul (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) (r : ℝ) :
    a * r ^ 2 - b * r + Y = (r - radiiPolynomialRoot a b Y) *
      (2 * a * r - (b + √(b ^ 2 - 4 * a * Y))) / 2 := by
  have h2 := two_mul_mul_radiiPolynomialRoot hb hΔ
  have hpos : 0 < b + √(b ^ 2 - 4 * a * Y) := by positivity
  have hY : Y = radiiPolynomialRoot a b Y * (b + √(b ^ 2 - 4 * a * Y)) / 2 := by
    rw [radiiPolynomialRoot, div_mul_cancel₀ _ hpos.ne']
    ring
  linear_combination (r / 2) * h2 + hY

/-- `r₋` is a zero of `a r² - b r + Y`. -/
theorem radiiPolynomial_radiiPolynomialRoot (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) :
    a * radiiPolynomialRoot a b Y ^ 2 - b * radiiPolynomialRoot a b Y + Y = 0 := by
  rw [radiiPolynomial_eq_mul hb hΔ]
  ring

/-- The radii polynomial is `≤ 0` between its zeros: for `r₋ ≤ r` and `2 a r ≤ b + √Δ`. -/
theorem radiiPolynomial_nonpos (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) {r : ℝ}
    (h₁ : radiiPolynomialRoot a b Y ≤ r) (h₂ : 2 * a * r ≤ b + √(b ^ 2 - 4 * a * Y)) :
    a * r ^ 2 - b * r + Y ≤ 0 := by
  rw [radiiPolynomial_eq_mul hb hΔ]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) (sub_nonpos.2 h₂)) zero_le_two

/-- The radii polynomial is `< 0` strictly between its zeros: for `r₋ < r` and
`2 a r < b + √Δ`. -/
theorem radiiPolynomial_neg (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) {r : ℝ}
    (h₁ : radiiPolynomialRoot a b Y < r) (h₂ : 2 * a * r < b + √(b ^ 2 - 4 * a * Y)) :
    a * r ^ 2 - b * r + Y < 0 := by
  rw [radiiPolynomial_eq_mul hb hΔ]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 h₁) (sub_neg.2 h₂)) two_pos

/-- For `a ≥ 0`, the radii polynomial is negative **exactly between its zeros**:
`a r² - b r + Y < 0` iff `r₋ < r` and `2 a r < b + √Δ` (that is `r < r₊` for `a > 0`). -/
theorem radiiPolynomial_neg_iff (ha : 0 ≤ a) (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) {r : ℝ} :
    a * r ^ 2 - b * r + Y < 0 ↔
      radiiPolynomialRoot a b Y < r ∧ 2 * a * r < b + √(b ^ 2 - 4 * a * Y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ radiiPolynomial_neg hb hΔ h.1 h.2⟩
  rw [radiiPolynomial_eq_mul hb hΔ, div_neg_iff] at h
  have h2ρ := two_mul_mul_radiiPolynomialRoot hb hΔ
  have hs := Real.sqrt_nonneg (b ^ 2 - 4 * a * Y)
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · linarith
  · rcases mul_neg_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨sub_pos.1 h₁, sub_neg.1 h₂⟩
    · have : 2 * a * r ≤ 2 * a * radiiPolynomialRoot a b Y :=
        mul_le_mul_of_nonneg_left (sub_neg.1 h₁).le (by positivity)
      linarith

/-- Kantorovich's radius `t⋆` is the smaller zero of the majorant `ω / 2 t² - t + η`. -/
theorem kantorovichRadius_eq_radiiPolynomialRoot (ω η : ℝ) :
    kantorovichRadius ω η = radiiPolynomialRoot (ω / 2) 1 η := by
  rw [kantorovichRadius, radiiPolynomialRoot]
  congr 3
  ring

end Scalar

/-! ### The radii polynomial theorem -/

section RadiiPolynomial

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {F : E → G} {F' : E → E →L[ℝ] G} {A : G →L[ℝ] E} {x₀ x y : E}
  {r Y Z : ℝ}

/-- The **Newton-like map** `x ↦ x - A (F x)` of an approximate inverse `A` of `F'(x₀)`. For
`A = F'(x₀)⁻¹` it is the simplified Newton map. -/
def newtonLikeMap (A : G →L[ℝ] E) (F : E → G) (x : E) : E := x - A (F x)

/-- The fixed points of the Newton-like map are the solutions of `A (F x) = 0`. -/
theorem isFixedPt_newtonLikeMap_iff : IsFixedPt (newtonLikeMap A F) x ↔ A (F x) = 0 := by
  rw [IsFixedPt, newtonLikeMap, sub_eq_self]

/-- The derivative of the Newton-like map is `1 - A ∘L F' x`. -/
theorem hasFDerivWithinAt_newtonLikeMap {s : Set E} (hF : HasFDerivWithinAt F (F' x) s x) :
    HasFDerivWithinAt (newtonLikeMap A F) (1 - A ∘L F' x) s x :=
  (hasFDerivWithinAt_id x s).sub (A.hasFDerivAt.comp_hasFDerivWithinAt x hF)

/-- If `‖1 - A F'(x)‖ ≤ Z` on the ball, the Newton-like map is `Z`-Lipschitz on the ball (mean
value theorem). -/
theorem norm_newtonLikeMap_sub_le
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hZ : ∀ x ∈ closedBall x₀ r, ‖1 - A ∘L F' x‖ ≤ Z) (hx : x ∈ closedBall x₀ r)
    (hy : y ∈ closedBall x₀ r) :
    ‖newtonLikeMap A F x - newtonLikeMap A F y‖ ≤ Z * ‖x - y‖ :=
  (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ hasFDerivWithinAt_newtonLikeMap (hF z hz)) hZ hy hx

/-- The **a priori bound**: a solution of `A (F x) = 0` in a ball where `‖1 - A F'‖ ≤ Z < 1`
satisfies `‖x - x₀‖ ≤ ‖A (F x₀)‖ / (1 - Z)`, so `‖x - x₀‖ ≤ Y / (1 - Z)`. -/
theorem norm_sub_le_div_of_apply_eq_zero
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hY : ‖A (F x₀)‖ ≤ Y) (hZ : ∀ x ∈ closedBall x₀ r, ‖1 - A ∘L F' x‖ ≤ Z) (hZ1 : Z < 1)
    (hx : x ∈ closedBall x₀ r) (hFx : A (F x) = 0) : ‖x - x₀‖ ≤ Y / (1 - Z) := by
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self (dist_nonneg.trans hx)
  have hT := norm_newtonLikeMap_sub_le hF hZ hx hx₀
  have heq : x - x₀ = (newtonLikeMap A F x - newtonLikeMap A F x₀) - A (F x₀) := by
    simp only [newtonLikeMap, hFx, sub_zero]
    abel
  rw [le_div_iff₀ (by linarith)]
  have : ‖x - x₀‖ ≤ Z * ‖x - x₀‖ + Y := by
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [← heq]
    exact add_le_add hT hY
  linarith

/-- The **contraction principle for the Newton-like map**. If `T x = x - A (F x)` maps
`closedBall x₀ r` (`r ≥ 0`) into itself and `‖1 - A F'(x)‖ ≤ Z < 1` on the ball, then
`A (F x) = 0` has exactly one solution `x` in the ball, and the iterates of `T` from `x₀` (the
simplified Newton method) converge to it. -/
theorem exists_apply_eq_zero_of_mapsTo [CompleteSpace E]
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hZ : ∀ x ∈ closedBall x₀ r, ‖1 - A ∘L F' x‖ ≤ Z) (hZ1 : Z < 1) (hr : 0 ≤ r)
    (hT : MapsTo (newtonLikeMap A F) (closedBall x₀ r) (closedBall x₀ r)) :
    ∃ x ∈ closedBall x₀ r, A (F x) = 0 ∧
      Tendsto (fun n ↦ (newtonLikeMap A F)^[n] x₀) atTop (𝓝 x) ∧
      ∀ y ∈ closedBall x₀ r, A (F y) = 0 → y = x := by
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ x₀ hx₀)
  set K : NNReal := ⟨Z, hZ0⟩
  have hK : ContractingWith K (hT.restrict _ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; exact hZ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, MapsTo.val_restrict_apply,
      MapsTo.val_restrict_apply]
    exact norm_newtonLikeMap_sub_le hF hZ u.2 v.2
  obtain ⟨x, hx, hfix, hlim, -⟩ :=
    hK.exists_fixedPoint' isClosed_closedBall.isComplete hT hx₀ (edist_ne_top _ _)
  refine ⟨x, hx, isFixedPt_newtonLikeMap_iff.1 hfix, hlim, fun y hy hFy ↦ ?_⟩
  have hfy : IsFixedPt (newtonLikeMap A F) y := isFixedPt_newtonLikeMap_iff.2 hFy
  have h := norm_newtonLikeMap_sub_le hF hZ hy hx
  rw [hfy.eq, hfix.eq] at h
  have : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- Under the radii polynomial condition `Y + Z r ≤ r`, the Newton-like map sends
`closedBall x₀ r` into itself: `‖T x - x₀‖ ≤ ‖T x - T x₀‖ + ‖A (F x₀)‖ ≤ Z r + Y`. -/
theorem mapsTo_newtonLikeMap
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hY : ‖A (F x₀)‖ ≤ Y) (hZ : ∀ x ∈ closedBall x₀ r, ‖1 - A ∘L F' x‖ ≤ Z) (hr0 : 0 ≤ r)
    (hr : Y + Z * r ≤ r) :
    MapsTo (newtonLikeMap A F) (closedBall x₀ r) (closedBall x₀ r) := by
  intro x hx
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr0
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ x₀ hx₀)
  have hT := norm_newtonLikeMap_sub_le hF hZ hx hx₀
  rw [mem_closedBall_iff_norm] at hx ⊢
  have heq : newtonLikeMap A F x - x₀ =
      (newtonLikeMap A F x - newtonLikeMap A F x₀) - A (F x₀) := by
    simp only [newtonLikeMap]
    abel
  rw [heq]
  calc _ ≤ ‖newtonLikeMap A F x - newtonLikeMap A F x₀‖ + ‖A (F x₀)‖ := norm_sub_le _ _
    _ ≤ Z * r + Y := add_le_add (hT.trans (mul_le_mul_of_nonneg_left hx hZ0)) hY
    _ ≤ r := by linarith

/-- The **radii polynomial theorem** [Day, Lessard, Mischaikow][DLM2007], [van den Berg,
Lessard][vandenBergLessard2015]. Let `F : E → G` have the derivative `F'` on `closedBall x₀ r`,
with `E` complete, and let `A : G →L[ℝ] E` be injective. If `‖A (F x₀)‖ ≤ Y`,
`‖1 - A F'(x)‖ ≤ Z` for all `x` in the ball, `Z < 1`, and the radii polynomial satisfies
`Y + Z r - r ≤ 0`, then `F` has exactly one zero in `closedBall x₀ r`. -/
theorem existsUnique_eq_zero_of_radii_polynomial [CompleteSpace E]
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hA : Injective A) (hY : ‖A (F x₀)‖ ≤ Y) (hZ : ∀ x ∈ closedBall x₀ r, ‖1 - A ∘L F' x‖ ≤ Z)
    (hZ1 : Z < 1) (hr : Y + Z * r ≤ r) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  have hr0 : 0 ≤ r := by nlinarith [norm_nonneg (A (F x₀))]
  obtain ⟨x, hx, hAx, -, huniq⟩ := exists_apply_eq_zero_of_mapsTo hF hZ hZ1 hr0
    (mapsTo_newtonLikeMap hF hY hZ hr0 hr)
  refine ⟨x, ⟨hx, hA (by rw [hAx, map_zero])⟩, fun y hy ↦ huniq y hy.1 (by rw [hy.2, map_zero])⟩

/-- The **radii polynomial theorem** with `p(r) = Y + Z r - r < 0` and `r ≥ 0`, the form of the
literature; `Z < 1` follows. The zero lies in `closedBall x₀ (Y / (1 - Z))`, inside the open ball
`ball x₀ r` (`ConvexAnalysis.norm_sub_le_div_of_apply_eq_zero`). -/
theorem existsUnique_eq_zero_of_radii_polynomial_neg [CompleteSpace E]
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hA : Injective A) (hY : ‖A (F x₀)‖ ≤ Y) (hZ : ∀ x ∈ closedBall x₀ r, ‖1 - A ∘L F' x‖ ≤ Z)
    (hr0 : 0 ≤ r) (hr : Y + Z * r < r) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  have hrpos : 0 < r := by
    rcases hr0.eq_or_lt with h | h
    · subst h
      linarith
    · exact h
  have hZ1 : Z < 1 := by
    by_contra! h
    nlinarith
  exact existsUnique_eq_zero_of_radii_polynomial hF hA hY hZ hZ1 hr.le

/-- The **radii polynomial theorem for an affine bound** `Z(r) = Z₀ + Z₁ r`. Let
`‖1 - A F'(x)‖ ≤ Z₀ + Z₁ ‖x - x₀‖` on `closedBall x₀ r₀`, with `Z₀ < 1`, `Z₁ ≥ 0`, and let the
radii polynomial `p(r) = Z₁ r² - (1 - Z₀) r + Y` have real zeros, `4 Z₁ Y ≤ (1 - Z₀)²`, the smaller
one `r₋ ≤ r₀`. Then `F` has a zero `x` with `‖x - x₀‖ ≤ r₋`, and `x` is the only zero `y` in
`closedBall x₀ r₀` with `‖y - x₀‖ ≤ r₋` or `‖y - x₀‖ < r₊`, the larger zero of `p`
(`2 Z₁ r₊ = 1 - Z₀ + √Δ`, no bound for `Z₁ = 0`). -/
theorem exists_eq_zero_of_radii_polynomial_affine [CompleteSpace E] {r₀ Z₀ Z₁ : ℝ}
    (hF : ∀ x ∈ closedBall x₀ r₀, HasFDerivWithinAt F (F' x) (closedBall x₀ r₀) x)
    (hA : Injective A) (hY : ‖A (F x₀)‖ ≤ Y)
    (hZ : ∀ x ∈ closedBall x₀ r₀, ‖1 - A ∘L F' x‖ ≤ Z₀ + Z₁ * ‖x - x₀‖)
    (hZ₀ : Z₀ < 1) (hZ₁ : 0 ≤ Z₁) (hΔ : 4 * Z₁ * Y ≤ (1 - Z₀) ^ 2)
    (hr₀ : radiiPolynomialRoot Z₁ (1 - Z₀) Y ≤ r₀) :
    ∃ x, F x = 0 ∧ ‖x - x₀‖ ≤ radiiPolynomialRoot Z₁ (1 - Z₀) Y ∧
      ∀ y ∈ closedBall x₀ r₀, F y = 0 →
        (‖y - x₀‖ ≤ radiiPolynomialRoot Z₁ (1 - Z₀) Y ∨
          2 * Z₁ * ‖y - x₀‖ < 1 - Z₀ + √((1 - Z₀) ^ 2 - 4 * Z₁ * Y)) → y = x := by
  set ρ := radiiPolynomialRoot Z₁ (1 - Z₀) Y
  set s := √((1 - Z₀) ^ 2 - 4 * Z₁ * Y)
  have hb : 0 < 1 - Z₀ := by linarith
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hρ0 : 0 ≤ ρ := radiiPolynomialRoot_nonneg hb hY0
  have h2ρ := two_mul_mul_radiiPolynomialRoot hb hΔ
  have hpρ := radiiPolynomial_radiiPolynomialRoot hb hΔ
  -- the radii polynomial theorem on the ball of radius `r ≤ r₀` with `Z = Z₀ + Z₁ r`
  have key : ∀ r, r ≤ r₀ → Z₀ + Z₁ * r < 1 → Y + (Z₀ + Z₁ * r) * r ≤ r →
      ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := fun r hrr₀ hZr hpr ↦
    existsUnique_eq_zero_of_radii_polynomial
      (fun x hx ↦ (hF x (closedBall_subset_closedBall hrr₀ hx)).mono
        (closedBall_subset_closedBall hrr₀)) hA hY
      (fun x hx ↦ (hZ x (closedBall_subset_closedBall hrr₀ hx)).trans
        (by gcongr; exact mem_closedBall_iff_norm.1 hx)) hZr hpr
  obtain ⟨x, ⟨hx, hFx⟩, hxu⟩ := key ρ hr₀ (by nlinarith) (by nlinarith)
  refine ⟨x, hFx, mem_closedBall_iff_norm.1 hx, fun y hy hFy hy' ↦ ?_⟩
  rcases le_or_gt ‖y - x₀‖ ρ with h | h
  · exact hxu y ⟨mem_closedBall_iff_norm.2 h, hFy⟩
  · have hlt : 2 * Z₁ * ‖y - x₀‖ < 1 - Z₀ + s := hy'.resolve_left (not_le.2 h)
    have hneg := radiiPolynomial_neg hb hΔ h hlt
    have hpos : 0 < ‖y - x₀‖ := hρ0.trans_lt h
    obtain ⟨z, -, hzu⟩ := key ‖y - x₀‖ (mem_closedBall_iff_norm.1 hy) (by nlinarith)
      (by nlinarith)
    rw [hzu y ⟨mem_closedBall_iff_norm.2 le_rfl, hFy⟩,
      hzu x ⟨closedBall_subset_closedBall h.le hx, hFx⟩]

/-- The sharper self-map estimate for a Lipschitz bound at `x₀`: with `‖1 - A F'(x₀)‖ ≤ Z₀` and
`‖A (F'(x) - F'(x₀))‖ ≤ Z₂ ‖x - x₀‖` on the ball, Taylor's formula gives
`‖T x - x₀‖ ≤ Y + Z₀ ‖x - x₀‖ + Z₂ / 2 ‖x - x₀‖²`. -/
theorem norm_newtonLikeMap_sub_le_of_lipschitz {Z₀ Z₂ : ℝ}
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hY : ‖A (F x₀)‖ ≤ Y) (hZ₀ : ‖1 - A ∘L F' x₀‖ ≤ Z₀)
    (hZ₂ : ∀ x ∈ closedBall x₀ r, ‖A ∘L (F' x - F' x₀)‖ ≤ Z₂ * ‖x - x₀‖)
    (hx : x ∈ closedBall x₀ r) :
    ‖newtonLikeMap A F x - x₀‖ ≤ Y + Z₀ * ‖x - x₀‖ + Z₂ / 2 * ‖x - x₀‖ ^ 2 := by
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self (dist_nonneg.trans hx)
  have hseg : segment ℝ x₀ x ⊆ closedBall x₀ r := (convex_closedBall x₀ r).segment_subset hx₀ hx
  have hlin := norm_sub_sub_apply_le_of_segment_subset (F := fun z ↦ A (F z))
    (F' := fun z ↦ A ∘L F' z) hseg
    (fun z hz ↦ A.hasFDerivAt.comp_hasFDerivWithinAt z (hF z hz))
    (fun z hz ↦ by
      rw [← ContinuousLinearMap.comp_sub]
      exact hZ₂ z (hseg hz))
  have heq : newtonLikeMap A F x - x₀ = -A (F x₀) -
      (A (F x) - A (F x₀) - (A ∘L F' x₀) (x - x₀)) + (1 - A ∘L F' x₀) (x - x₀) := by
    simp only [newtonLikeMap, sub_apply, one_apply_eq_self]
    abel
  rw [heq]
  calc _ ≤ ‖-A (F x₀) - (A (F x) - A (F x₀) - (A ∘L F' x₀) (x - x₀))‖ +
        ‖(1 - A ∘L F' x₀) (x - x₀)‖ := norm_add_le _ _
    _ ≤ (‖A (F x₀)‖ + ‖A (F x) - A (F x₀) - (A ∘L F' x₀) (x - x₀)‖) +
        ‖1 - A ∘L F' x₀‖ * ‖x - x₀‖ := by
        gcongr
        · exact (norm_sub_le _ _).trans (by rw [norm_neg])
        · exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Y + Z₂ / 2 * ‖x - x₀‖ ^ 2) + Z₀ * ‖x - x₀‖ := by
        gcongr
    _ = _ := by ring

/-- The **radii polynomial theorem with a Lipschitz bound**: the bound `Z₂` of
[van den Berg, Lessard][vandenBergLessard2015] taken pointwise, `‖A (F'(x) - F'(x₀))‖ ≤
Z₂ ‖x - x₀‖`, and Taylor's formula instead of the mean value theorem, which halves the quadratic
term of the radii polynomial. Let `‖A (F x₀)‖ ≤ Y`,
`‖1 - A F'(x₀)‖ ≤ Z₀` and `‖A (F'(x) - F'(x₀))‖ ≤ Z₂ ‖x - x₀‖` on `closedBall x₀ r`, `r ≥ 0`,
`Z₂ ≥ 0`. If `Y + Z₀ r + Z₂ / 2 r² ≤ r` and `Z₀ + Z₂ r < 1`, and `A` is injective, then `F` has
exactly one zero in `closedBall x₀ r`. -/
theorem existsUnique_eq_zero_of_radii_polynomial_lipschitz [CompleteSpace E] {Z₀ Z₂ : ℝ}
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hA : Injective A) (hY : ‖A (F x₀)‖ ≤ Y) (hZ₀ : ‖1 - A ∘L F' x₀‖ ≤ Z₀)
    (hZ₂ : ∀ x ∈ closedBall x₀ r, ‖A ∘L (F' x - F' x₀)‖ ≤ Z₂ * ‖x - x₀‖) (hZ₂0 : 0 ≤ Z₂)
    (hr0 : 0 ≤ r) (hr : Y + Z₀ * r + Z₂ / 2 * r ^ 2 ≤ r) (hZ : Z₀ + Z₂ * r < 1) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  have hZ₀0 : 0 ≤ Z₀ := (norm_nonneg _).trans hZ₀
  have hZx : ∀ x ∈ closedBall x₀ r, ‖1 - A ∘L F' x‖ ≤ Z₀ + Z₂ * r := fun x hx ↦ by
    have h1 : 1 - A ∘L F' x = (1 - A ∘L F' x₀) - A ∘L (F' x - F' x₀) := by
      rw [ContinuousLinearMap.comp_sub]
      abel
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add hZ₀ ((hZ₂ x hx).trans ?_))
    exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) hZ₂0
  have hT : MapsTo (newtonLikeMap A F) (closedBall x₀ r) (closedBall x₀ r) := fun x hx ↦ by
    have h := norm_newtonLikeMap_sub_le_of_lipschitz hF hY hZ₀ hZ₂ hx
    have hxr := mem_closedBall_iff_norm.1 hx
    rw [mem_closedBall_iff_norm]
    refine h.trans (le_trans ?_ hr)
    have : ‖x - x₀‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxr 2
    gcongr
  obtain ⟨x, hx, hAx, -, huniq⟩ := exists_apply_eq_zero_of_mapsTo hF hZx hZ hr0 hT
  refine ⟨x, ⟨hx, hA (by rw [hAx, map_zero])⟩, fun y hy ↦ huniq y hy.1 (by rw [hy.2, map_zero])⟩

/-- The **radii polynomial theorem with a Lipschitz bound**, explicit radii. With the
hypotheses of `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_lipschitz` on
`closedBall x₀ r₀`, `Z₀ < 1` and `2 Z₂ Y < (1 - Z₀)²`, let `r₋ ≤ r₀` be the smaller zero of
`Z₂ / 2 r² - (1 - Z₀) r + Y`. Then `F` has a zero `x` with `‖x - x₀‖ ≤ r₋`, and it is the only
zero `y` in `closedBall x₀ r₀` with `Z₂ ‖y - x₀‖ < 1 - Z₀`. -/
theorem exists_eq_zero_of_radii_polynomial_lipschitz [CompleteSpace E] {r₀ Z₀ Z₂ : ℝ}
    (hF : ∀ x ∈ closedBall x₀ r₀, HasFDerivWithinAt F (F' x) (closedBall x₀ r₀) x)
    (hA : Injective A) (hY : ‖A (F x₀)‖ ≤ Y) (hZ₀ : ‖1 - A ∘L F' x₀‖ ≤ Z₀)
    (hZ₂ : ∀ x ∈ closedBall x₀ r₀, ‖A ∘L (F' x - F' x₀)‖ ≤ Z₂ * ‖x - x₀‖) (hZ₂0 : 0 ≤ Z₂)
    (hZ₀1 : Z₀ < 1) (hΔ : 2 * Z₂ * Y < (1 - Z₀) ^ 2)
    (hr₀ : radiiPolynomialRoot (Z₂ / 2) (1 - Z₀) Y ≤ r₀) :
    ∃ x, F x = 0 ∧ ‖x - x₀‖ ≤ radiiPolynomialRoot (Z₂ / 2) (1 - Z₀) Y ∧
      ∀ y ∈ closedBall x₀ r₀, F y = 0 → Z₂ * ‖y - x₀‖ < 1 - Z₀ → y = x := by
  set ρ := radiiPolynomialRoot (Z₂ / 2) (1 - Z₀) Y
  have hb : 0 < 1 - Z₀ := by linarith
  have hΔ' : 4 * (Z₂ / 2) * Y ≤ (1 - Z₀) ^ 2 := by linarith
  set s := √((1 - Z₀) ^ 2 - 4 * (Z₂ / 2) * Y)
  have hspos : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  have hρ0 : 0 ≤ ρ := radiiPolynomialRoot_nonneg hb hY0
  have h2ρ := two_mul_mul_radiiPolynomialRoot hb hΔ'
  have key : ∀ r, r ≤ r₀ → ρ ≤ r → Z₂ * r < 1 - Z₀ → ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 :=
    fun r hrr₀ hρr hZr ↦ by
      have hp := radiiPolynomial_nonpos hb hΔ' hρr (by linarith)
      exact existsUnique_eq_zero_of_radii_polynomial_lipschitz
        (fun x hx ↦ (hF x (closedBall_subset_closedBall hrr₀ hx)).mono
          (closedBall_subset_closedBall hrr₀)) hA hY hZ₀
        (fun x hx ↦ hZ₂ x (closedBall_subset_closedBall hrr₀ hx)) hZ₂0 (hρ0.trans hρr)
        (by linarith) (by linarith)
  obtain ⟨x, ⟨hx, hFx⟩, hxu⟩ := key ρ hr₀ le_rfl (by linarith)
  refine ⟨x, hFx, mem_closedBall_iff_norm.1 hx, fun y hy hFy hy' ↦ ?_⟩
  rcases le_or_gt ‖y - x₀‖ ρ with h | h
  · exact hxu y ⟨mem_closedBall_iff_norm.2 h, hFy⟩
  · obtain ⟨z, -, hzu⟩ := key ‖y - x₀‖ (mem_closedBall_iff_norm.1 hy) h.le hy'
    rw [hzu y ⟨mem_closedBall_iff_norm.2 le_rfl, hFy⟩,
      hzu x ⟨closedBall_subset_closedBall h.le hx, hFx⟩]

/-- **Kantorovich's theorem for the simplified Newton method**, from the radii polynomial
theorem. In the setting of `ConvexAnalysis.newton_kantorovich_affine` with `h = ω η < 1 / 2`, take
`A = F'(x₀)⁻¹`: then `Z₀ = 0`, `Z₂ = ω`, `Y = η`, the sharper radii polynomial is Kantorovich's
majorant `ω / 2 r² - r + η`, its smaller zero is `t⋆`, and `ω t⋆ < 1`. So `F` has exactly one
zero in `closedBall x₀ t⋆`, and the simplified Newton iterates `x ↦ x - F'(x₀)⁻¹ F(x)` from
`x₀` converge to it. For `h = 1 / 2` the Lipschitz bound `ω t⋆` of the map on the ball is `1`,
the contraction argument fails, and only Newton's method is covered (by
`ConvexAnalysis.newton_kantorovich_affine`). -/
theorem existsUnique_eq_zero_of_kantorovich [CompleteSpace E] {D : Set E} {ω η : ℝ}
    (hA : (F' x₀).IsInvertible) (hη : ‖(F' x₀).inverse (F x₀)‖ ≤ η) (hω : 0 ≤ ω)
    (hh : ω * η < 1 / 2) (hD : closedBall x₀ (kantorovichRadius ω η) ⊆ D)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖(F' x₀).inverse ∘L (F' x - F' y)‖ ≤ ω * ‖x - y‖) :
    (∃! x, x ∈ closedBall x₀ (kantorovichRadius ω η) ∧ F x = 0) ∧
      ∃ x, F x = 0 ∧ Tendsto (fun n ↦ (newtonLikeMap (F' x₀).inverse F)^[n] x₀) atTop (𝓝 x) := by
  set t := kantorovichRadius ω η
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have ht0 : 0 ≤ t := kantorovichRadius_nonneg hη0
  have hx₀D : x₀ ∈ D := hD (mem_closedBall_self ht0)
  have hφ := majorant_kantorovichRadius hh.le
  have hωt : ω * t < 1 := by
    have hpos : 0 < 1 + √(1 - 2 * (ω * η)) := by positivity
    have : ω * t = 2 * (ω * η) / (1 + √(1 - 2 * (ω * η))) := by
      simp only [t, kantorovichRadius]
      ring
    rw [this, div_lt_one hpos]
    linarith [Real.sqrt_nonneg (1 - 2 * (ω * η))]
  have hF' : ∀ x ∈ closedBall x₀ t, HasFDerivWithinAt F (F' x) (closedBall x₀ t) x :=
    fun x hx ↦ (hF x (hD hx)).mono hD
  have hZ₀ : ‖1 - (F' x₀).inverse ∘L F' x₀‖ ≤ 0 := by
    rw [hA.inverse_comp_self, ContinuousLinearMap.one_def, sub_self, norm_zero]
  have hZ₂ : ∀ x ∈ closedBall x₀ t, ‖(F' x₀).inverse ∘L (F' x - F' x₀)‖ ≤ ω * ‖x - x₀‖ :=
    fun x hx ↦ hL x (hD hx) x₀ hx₀D
  have hZx : ∀ x ∈ closedBall x₀ t, ‖1 - (F' x₀).inverse ∘L F' x‖ ≤ 0 + ω * t := fun x hx ↦ by
    have h1 : 1 - (F' x₀).inverse ∘L F' x =
        (1 - (F' x₀).inverse ∘L F' x₀) - (F' x₀).inverse ∘L (F' x - F' x₀) := by
      rw [ContinuousLinearMap.comp_sub]
      abel
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add hZ₀ ((hZ₂ x hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) hω)))
  have hT : MapsTo (newtonLikeMap (F' x₀).inverse F) (closedBall x₀ t) (closedBall x₀ t) :=
    fun x hx ↦ by
      have h := norm_newtonLikeMap_sub_le_of_lipschitz hF' hη hZ₀ hZ₂ hx
      have hxr := mem_closedBall_iff_norm.1 hx
      rw [mem_closedBall_iff_norm]
      refine h.trans ?_
      have : ‖x - x₀‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxr 2
      have : ω / 2 * ‖x - x₀‖ ^ 2 ≤ ω / 2 * t ^ 2 := by gcongr
      nlinarith
  obtain ⟨x, hx, hAx, hlim, huniq⟩ :=
    exists_apply_eq_zero_of_mapsTo hF' hZx (by linarith) ht0 hT
  have hinj := hA.inverse.injective
  have hFx : F x = 0 := hinj (by rw [hAx, map_zero])
  exact ⟨⟨x, ⟨hx, hFx⟩, fun y hy ↦ huniq y hy.1 (by rw [hy.2, map_zero])⟩, x, hFx, hlim⟩

/-- In finite dimension, an approximate inverse `A` with `‖1 - A T‖ < 1` is injective: `A T` is
invertible (Neumann series), so `A` is surjective, hence injective. -/
theorem injective_of_norm_one_sub_comp_lt [FiniteDimensional ℝ E] {A T : E →L[ℝ] E}
    (h : ‖1 - A ∘L T‖ < 1) : Injective A := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hsurj : Surjective A :=
    Surjective.of_comp (g := T) (isInvertible_of_norm_one_sub_lt h).surjective
  exact LinearMap.injective_iff_surjective.2 hsurj

/-- The **radii polynomial theorem in finite dimension**: for `F : E → E` on a finite-dimensional
space, no injectivity of `A` is assumed, since it follows from `‖1 - A F'(x₀)‖ ≤ Z < 1`. -/
theorem existsUnique_eq_zero_of_radii_polynomial_of_finiteDimensional [FiniteDimensional ℝ E]
    {F : E → E} {F' : E → E →L[ℝ] E} {A : E →L[ℝ] E}
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hY : ‖A (F x₀)‖ ≤ Y) (hZ : ∀ x ∈ closedBall x₀ r, ‖1 - A ∘L F' x‖ ≤ Z)
    (hZ1 : Z < 1) (hr : Y + Z * r ≤ r) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hr0 : 0 ≤ r := by nlinarith [norm_nonneg (A (F x₀))]
  have hA := injective_of_norm_one_sub_comp_lt ((hZ x₀ (mem_closedBall_self hr0)).trans_lt hZ1)
  exact existsUnique_eq_zero_of_radii_polynomial hF hA hY hZ hZ1 hr

end RadiiPolynomial

/-! ### The scalar case -/

section Real

/-- The **radii polynomial theorem for `f : ℝ → ℝ`**: with an approximate inverse `a` of
`f'(x₀)`, if `|a f(x₀)| ≤ Y`, `|1 - a f'(x)| ≤ Z < 1` on `[x₀ - r, x₀ + r]` and `Y + Z r ≤ r`, then
`f` has exactly one zero in `[x₀ - r, x₀ + r]`. (`a ≠ 0` follows from `|1 - a f'(x₀)| < 1`.) -/
theorem existsUnique_eq_zero_of_radii_polynomial_real {f f' : ℝ → ℝ} {x₀ r a Y Z : ℝ}
    (hf : ∀ x ∈ Icc (x₀ - r) (x₀ + r), HasDerivWithinAt f (f' x) (Icc (x₀ - r) (x₀ + r)) x)
    (hY : |a * f x₀| ≤ Y) (hZ : ∀ x ∈ Icc (x₀ - r) (x₀ + r), |1 - a * f' x| ≤ Z)
    (hZ1 : Z < 1) (hr : Y + Z * r ≤ r) :
    ∃! x, x ∈ Icc (x₀ - r) (x₀ + r) ∧ f x = 0 := by
  have hr0 : 0 ≤ r := by nlinarith [abs_nonneg (a * f x₀)]
  have ha : a ≠ 0 := by
    rintro rfl
    have := hZ x₀ ⟨by linarith, by linarith⟩
    norm_num at this
    linarith
  set A : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
  have hA : Injective A := fun u v huv ↦ by
    simpa [A, ha] using huv
  have hcomp : ∀ x, 1 - A ∘L (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)) =
      (1 - a * f' x) • ContinuousLinearMap.id ℝ ℝ := fun x ↦ by
    ext
    simp [A]
  rw [← Real.closedBall_eq_Icc] at hf hZ ⊢
  exact existsUnique_eq_zero_of_radii_polynomial (F' := fun x ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)) (A := A) (fun x hx ↦ hf x hx)
    hA (by simpa [A] using hY)
    (fun x hx ↦ by
      rw [hcomp, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      exact hZ x hx) hZ1 hr

end Real

/-! ### The Krawczyk test on a ball -/

section Krawczyk

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ}
  {𝒜 : Set (Matrix ι ι ℝ)} {Y : Matrix ι ι ℝ} {x₀ : ι → ℝ} {r Z : ℝ}

omit [DecidableEq ι] in
/-- A closed ball of `ι → ℝ` with the sup norm is the box `Icc (x₀ - r) (x₀ + r)`. -/
theorem closedBall_eq_Icc_pi (x₀ : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    closedBall x₀ r = Icc (x₀ - fun _ ↦ r) (x₀ + fun _ ↦ r) := by
  rw [closedBall_pi _ hr, ← pi_univ_Icc]
  simp [Real.closedBall_eq_Icc]

/-- If `‖(1 - Y A) u‖ ≤ Z ‖u‖` for `A ∈ 𝒜` and `‖Y f x₀‖ + Z r < r`, the Krawczyk operator of the
ball `closedBall x₀ r` lies in the open ball `ball x₀ r`. -/
theorem krawczyk_closedBall_subset_ball (hZ0 : 0 ≤ Z)
    (hZ : ∀ A ∈ 𝒜, ∀ u, ‖(1 - Y * A) *ᵥ u‖ ≤ Z * ‖u‖) (hr : ‖Y *ᵥ f x₀‖ + Z * r < r) :
    krawczyk f 𝒜 Y x₀ (closedBall x₀ r) ⊆ ball x₀ r := by
  intro z hz
  obtain ⟨A, hA, x, hx, rfl⟩ := mem_krawczyk.1 hz
  rw [mem_ball_iff_norm]
  have hxr := mem_closedBall_iff_norm.1 hx
  calc ‖x₀ - Y *ᵥ f x₀ + (1 - Y * A) *ᵥ (x - x₀) - x₀‖
      = ‖-(Y *ᵥ f x₀) + (1 - Y * A) *ᵥ (x - x₀)‖ := by congr 1; abel
    _ ≤ ‖Y *ᵥ f x₀‖ + Z * ‖x - x₀‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        exact add_le_add le_rfl (hZ A hA _)
    _ ≤ ‖Y *ᵥ f x₀‖ + Z * r := by gcongr
    _ < r := hr

/-- The **Krawczyk test on a ball** of `ι → ℝ` with the sup norm, the ball form of
`ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_subset_interior`. Let `𝒜` enclose the slopes of
the continuous map `f` on `closedBall x₀ r` (`r ≥ 0`), and let `‖(1 - Y A) u‖ ≤ Z ‖u‖` for all
`A ∈ 𝒜` and all `u`, with `Z ≥ 0`. If the radii polynomial condition `‖Y f x₀‖ + Z r < r` holds,
then `f` has exactly one zero in `closedBall x₀ r`. No derivative is needed, only slopes. -/
theorem existsUnique_eq_zero_of_krawczyk_ball (hr0 : 0 ≤ r) (hf : ContinuousOn f (closedBall x₀ r))
    (h𝒜 : IsSlopeEnclosure 𝒜 f (closedBall x₀ r)) (hZ0 : 0 ≤ Z)
    (hZ : ∀ A ∈ 𝒜, ∀ u, ‖(1 - Y * A) *ᵥ u‖ ≤ Z * ‖u‖) (hr : ‖Y *ᵥ f x₀‖ + Z * r < r) :
    ∃! x, x ∈ closedBall x₀ r ∧ f x = 0 := by
  have hK := (krawczyk_closedBall_subset_ball hZ0 hZ hr).trans ball_subset_interior_closedBall
  rw [closedBall_eq_Icc_pi x₀ hr0] at hf h𝒜 hK ⊢
  refine existsUnique_eq_zero_of_krawczyk_subset_interior (fun i ↦ ?_) hf h𝒜 ?_ hK
  · simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  · rw [← closedBall_eq_Icc_pi x₀ hr0]
    exact mem_closedBall_self hr0

end Krawczyk

end ConvexAnalysis
