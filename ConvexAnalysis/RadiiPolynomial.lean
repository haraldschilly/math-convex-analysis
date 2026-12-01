/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalArithmetic
public import ConvexAnalysis.IntervalNewton
public import ConvexAnalysis.Kantorovich
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The radii polynomial theorem

Computer-assisted proofs in rigorous numerics show that an equation `F x = 0` on a Banach space
has a unique solution near a numerical approximation `x₀`. One picks an approximate inverse `A`
of `F'(x₀)` and bounds, with ball or interval arithmetic,
* the defect `‖A (F x₀)‖ ≤ Y`, and
* the deviation of `A F'(x)` from the identity, `‖1 - A F'(x)‖ ≤ Z` for all `x ∈ closedBall x₀ r`
  (a bound over the whole ball, not only at its center).

If the **radii polynomial** `p(r) = Y + Z r - r` is `≤ 0` and `Z < 1`, the Newton-like map
`T x = x - A (F x)` maps `closedBall x₀ r` into itself and is a contraction there (mean value
theorem), so by Banach's fixed point theorem `T` has a unique fixed point in the ball, which is
the unique zero of `F` in the ball if `A` is injective. This single-norm form is the one of the
later literature ([van den Berg, Lessard][vandenBergLessard2015]); it is a norm form of
[Day–Lessard–Mischaikow, Theorem 2.1][DLM2007], which is stated componentwise in a weighted sup
norm (see `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial`). The bound `Z = Z(r)` may
depend on `r`; in the common case `Z(r) = Z₀ + Z₁ r` the polynomial
`p(r) = Z₁ r² - (1 - Z₀) r + Y` is quadratic, and it is negative exactly between its two zeros.

## Main definitions

* `ConvexAnalysis.newtonLikeMap A F`: the map `x ↦ x - A (F x)`.
* `ConvexAnalysis.radiiPolynomial a b Y r`: the quadratic radii polynomial `a r² - b r + Y`.
* `ConvexAnalysis.radiiPolynomialRoot a b Y`: its zero `2 Y / (b + √(b² - 4 a Y))`, the smaller
  zero for `a > 0`.
* `ConvexAnalysis.intervalKrawczyk Fx₀ M Y x₀ X`: the Krawczyk operator evaluated in interval
  arithmetic, for an enclosure `Fx₀` of `f(x₀)`, an interval matrix `M` and a box `X`.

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
* `ConvexAnalysis.exists_eq_zero_of_radii_polynomial_lipschitz_of_le`: the Lipschitz form with
  two radii, a zero in `closedBall x₀ r` that is the only zero in `closedBall x₀ R`, for
  `Y + Z₀ r + Z₂ / 2 r² ≤ r` and `Z₀ + Z₂ R < 1`.
* `ConvexAnalysis.existsUnique_eq_zero_of_kantorovich`: for `A = F'(x₀)⁻¹`, the sharper
  polynomial is Kantorovich's majorant, and for `h = ω η < 1 / 2` the radii polynomial theorem
  gives a zero in `closedBall x₀ t⋆`, the only one there, from a Lipschitz bound of `F'` at `x₀`
  only, with the simplified Newton method instead of Newton's method;
  `ConvexAnalysis.existsUnique_eq_zero_of_kantorovich_of_subset` is the corollary in the setting
  of `ConvexAnalysis.newton_kantorovich_affine`.
* `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_of_finiteDimensional`: in finite
  dimension `A` is injective as soon as `‖1 - A F'(x₀)‖ < 1`.
* `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_deriv` and
  `ConvexAnalysis.exists_eq_zero_of_radii_polynomial_lipschitz_of_le_deriv`: the scalar forms for
  `f : 𝕜 → 𝕜` (`𝕜 = ℝ` or `ℂ`), with a number `a` as approximate inverse; for `𝕜 = ℂ` the balls
  are discs (used for polynomials in `ConvexAnalysis.ComplexRoots`).
  `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_real` is the case `𝕜 = ℝ` with an
  interval.
* `ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_ball`: the **Krawczyk test on a ball** of
  `ι → ℝ` with the sup norm: if `𝒜` encloses the slopes of `f` on the ball,
  `‖(1 - Y A) u‖ ≤ Z ‖u‖` for `A ∈ 𝒜`, and `‖Y f x₀‖ + Z r < r`, then `f` has a unique zero in
  the ball.
* `ConvexAnalysis.krawczyk_subset_box_intervalKrawczyk`: the interval Krawczyk operator encloses
  the Krawczyk operator `ConvexAnalysis.krawczyk` of `ConvexAnalysis.IntervalNewton`, and
  `ConvexAnalysis.existsUnique_eq_zero_of_intervalKrawczyk` is the Krawczyk test with the operator
  computed in interval arithmetic, from an enclosure of `f(x₀)`.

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
* **Relation to Day–Lessard–Mischaikow.** [DLM2007, Theorem 2.1] is a componentwise
  (Yamamoto-type) contraction theorem: in the weighted sup norm `‖u‖_W = sup_n |u_n| / |w̃_n|` of
  a box `ū + W`, for `T u = u - J f(u)` with `J` invertible, it asks for one bound `Y_n + K_n <
  |w̃_n|` per component; the radii polynomials are their Definitions 3.1–3.3, used in their
  Theorem 3.4. The theorem here has a single norm and one bound `Y + Z r ≤ r`, as in the later
  literature; in a weighted sup norm and with `Y + Z r < r` it is a special case of
  [DLM2007, Theorem 2.1], and on general Banach spaces, with `A` only injective and `F : E → G`
  between different spaces, a generalization.
* **Scalars.** The theorems are stated over `𝕜` with `[RCLike 𝕜]`, for real and complex Banach
  spaces (rigorous numerics often works in complex sequence spaces), as Mathlib's mean value
  inequality: `E` also carries a real normed space structure, for convexity of balls. The forms
  with a Lipschitz bound use the Taylor estimate of `ConvexAnalysis.Kantorovich`, which is stated
  over `ℝ`, and assume `[IsScalarTower ℝ 𝕜 E]` to restrict scalars. The scalar forms are over
  `𝕜` too (`f : ℂ → ℂ` on a disc); the Krawczyk test is over `ℝ`.
* `F'` is a derivative within the closed ball (`HasFDerivWithinAt F (F' x) (closedBall x₀ r) x`),
  so `F` need only be defined near the ball; a derivative on a bigger set restricts with
  `HasFDerivWithinAt.mono`.
* `F : E → G` and `A : G →L[𝕜] E` may have different spaces, as for maps between sequence spaces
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
  PDEs*][DLM2007], SIAM J. Numer. Anal. 45 (2007), 1398–1424, Theorem 2.1 and Section 3.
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

/-- The **quadratic radii polynomial** `p(r) = a r² - b r + Y`. For a bound
`‖1 - A F'(x)‖ ≤ Z₀ + Z₁ ‖x - x₀‖` it is `radiiPolynomial Z₁ (1 - Z₀) Y`, the polynomial
`Y + (Z₀ + Z₁ r) r - r` of the radii polynomial theorem. -/
def radiiPolynomial (a b Y r : ℝ) : ℝ := a * r ^ 2 - b * r + Y

/-- The zero `r₋ = 2 Y / (b + √(b² - 4 a Y))` of the radii polynomial `a r² - b r + Y` (for
`b > 0` and `4 a Y ≤ b²`), written without division by `a`. For `a > 0` it is the smaller of the
two zeros, for `a = 0` the only zero `Y / b`, and for `a < 0` and `Y ≥ 0` the nonnegative zero. -/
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
polynomial, with `r₋ = radiiPolynomialRoot a b Y`; the second factor vanishes at the other zero
`r₊ = (b + √Δ) / (2 a)` (for `a ≠ 0`). -/
theorem radiiPolynomial_eq_mul (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) (r : ℝ) :
    radiiPolynomial a b Y r = (r - radiiPolynomialRoot a b Y) *
      (2 * a * r - (b + √(b ^ 2 - 4 * a * Y))) / 2 := by
  have h2 := two_mul_mul_radiiPolynomialRoot hb hΔ
  have hpos : 0 < b + √(b ^ 2 - 4 * a * Y) := by positivity
  have hY : Y = radiiPolynomialRoot a b Y * (b + √(b ^ 2 - 4 * a * Y)) / 2 := by
    rw [radiiPolynomialRoot, div_mul_cancel₀ _ hpos.ne']
    ring
  rw [radiiPolynomial]
  linear_combination (r / 2) * h2 + hY

/-- `r₋` is a zero of the radii polynomial. -/
theorem radiiPolynomial_radiiPolynomialRoot (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) :
    radiiPolynomial a b Y (radiiPolynomialRoot a b Y) = 0 := by
  rw [radiiPolynomial_eq_mul hb hΔ]
  ring

/-- The radii polynomial is `≤ 0` between its zeros: for `r₋ ≤ r` and `2 a r ≤ b + √Δ`. -/
theorem radiiPolynomial_nonpos (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) {r : ℝ}
    (h₁ : radiiPolynomialRoot a b Y ≤ r) (h₂ : 2 * a * r ≤ b + √(b ^ 2 - 4 * a * Y)) :
    radiiPolynomial a b Y r ≤ 0 := by
  rw [radiiPolynomial_eq_mul hb hΔ]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) (sub_nonpos.2 h₂)) zero_le_two

/-- The radii polynomial is `< 0` strictly between its zeros: for `r₋ < r` and
`2 a r < b + √Δ`. -/
theorem radiiPolynomial_neg (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) {r : ℝ}
    (h₁ : radiiPolynomialRoot a b Y < r) (h₂ : 2 * a * r < b + √(b ^ 2 - 4 * a * Y)) :
    radiiPolynomial a b Y r < 0 := by
  rw [radiiPolynomial_eq_mul hb hΔ]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 h₁) (sub_neg.2 h₂)) two_pos

/-- For `a ≥ 0`, the radii polynomial is negative **exactly between its zeros**:
`a r² - b r + Y < 0` iff `r₋ < r` and `2 a r < b + √Δ` (that is `r < r₊` for `a > 0`). -/
theorem radiiPolynomial_neg_iff (ha : 0 ≤ a) (hb : 0 < b) (hΔ : 4 * a * Y ≤ b ^ 2) {r : ℝ} :
    radiiPolynomial a b Y r < 0 ↔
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

variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {F : E → G} {F' : E → E →L[𝕜] G} {A : G →L[𝕜] E}
  {x₀ x y : E} {r Y Z : ℝ}

/-- The **Newton-like map** `x ↦ x - A (F x)` of an approximate inverse `A` of `F'(x₀)`. For
`A = F'(x₀)⁻¹` it is the simplified Newton map. -/
def newtonLikeMap (A : G →L[𝕜] E) (F : E → G) (x : E) : E := x - A (F x)

omit [NormedSpace ℝ E] in
/-- The fixed points of the Newton-like map are the solutions of `A (F x) = 0`. -/
theorem isFixedPt_newtonLikeMap_iff : IsFixedPt (newtonLikeMap A F) x ↔ A (F x) = 0 := by
  rw [IsFixedPt, newtonLikeMap, sub_eq_self]

omit [NormedSpace ℝ E] in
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

/-- The **radii polynomial theorem**, the single-norm form of later literature
([van den Berg, Lessard][vandenBergLessard2015]) of the contraction theorem
[Day–Lessard–Mischaikow, Theorem 2.1][DLM2007]. Let `F : E → G` have the derivative `F'` on
`closedBall x₀ r`, with `E` complete, and let `A : G →L[𝕜] E` be injective. If `‖A (F x₀)‖ ≤ Y`,
`‖1 - A F'(x)‖ ≤ Z` for all `x` in the ball, `Z < 1`, and `Y + Z r - r ≤ 0`, then `F` has exactly
one zero in `closedBall x₀ r`.

Day, Lessard and Mischaikow state their theorem componentwise (a Yamamoto-type theorem), in a
weighted sup norm, for the fixed point map `u - J f(u)` with an invertible `J`, and with one bound
`Y n + K n < |w̃ n|` per component; their radii polynomials are [DLM2007, Definitions 3.1–3.3]
and [DLM2007, Theorem 3.4]. In a weighted sup norm and with `Y + Z r < r`, the theorem here is a
special case of [DLM2007, Theorem 2.1] (one bound for all components); with `Y + Z r ≤ r`, on a
general Banach space, with `A` only injective and `F` between different spaces, it generalizes
it. -/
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
radii polynomial `p(r) = Z₁ r² - (1 - Z₀) r + Y` (`ConvexAnalysis.radiiPolynomial`) have real
zeros, `4 Z₁ Y ≤ (1 - Z₀)²`, the smaller one `r₋ ≤ r₀`. Then `F` has a zero `x` with
`‖x - x₀‖ ≤ r₋`, and `x` is the only zero `y` in `closedBall x₀ r₀` with `‖y - x₀‖ ≤ r₋` or
`‖y - x₀‖ < r₊`, the larger zero of `p` (`2 Z₁ r₊ = 1 - Z₀ + √Δ`, no bound for `Z₁ = 0`). -/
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
  rw [radiiPolynomial] at hpρ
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
    rw [radiiPolynomial] at hneg
    have hpos : 0 < ‖y - x₀‖ := hρ0.trans_lt h
    obtain ⟨z, -, hzu⟩ := key ‖y - x₀‖ (mem_closedBall_iff_norm.1 hy) (by nlinarith)
      (by nlinarith)
    rw [hzu y ⟨mem_closedBall_iff_norm.2 le_rfl, hFy⟩,
      hzu x ⟨closedBall_subset_closedBall h.le hx, hFx⟩]

/-- The sharper self-map estimate for a Lipschitz bound at `x₀`: with `‖1 - A F'(x₀)‖ ≤ Z₀` and
`‖A (F'(x) - F'(x₀))‖ ≤ Z₂ ‖x - x₀‖` on the ball, Taylor's formula gives
`‖T x - x₀‖ ≤ Y + Z₀ ‖x - x₀‖ + Z₂ / 2 ‖x - x₀‖²`. -/
theorem norm_newtonLikeMap_sub_le_of_lipschitz [IsScalarTower ℝ 𝕜 E] {Z₀ Z₂ : ℝ}
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hY : ‖A (F x₀)‖ ≤ Y) (hZ₀ : ‖1 - A ∘L F' x₀‖ ≤ Z₀)
    (hZ₂ : ∀ x ∈ closedBall x₀ r, ‖A ∘L (F' x - F' x₀)‖ ≤ Z₂ * ‖x - x₀‖)
    (hx : x ∈ closedBall x₀ r) :
    ‖newtonLikeMap A F x - x₀‖ ≤ Y + Z₀ * ‖x - x₀‖ + Z₂ / 2 * ‖x - x₀‖ ^ 2 := by
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self (dist_nonneg.trans hx)
  have hseg : segment ℝ x₀ x ⊆ closedBall x₀ r := (convex_closedBall x₀ r).segment_subset hx₀ hx
  have hlin := norm_sub_sub_apply_le_of_segment_subset (F := fun z ↦ A (F z))
    (F' := fun z ↦ (A ∘L F' z).restrictScalars ℝ) hseg
    (fun z hz ↦ (A.hasFDerivAt.comp_hasFDerivWithinAt z (hF z hz)).restrictScalars ℝ)
    (fun z hz ↦ by
      rw [← ContinuousLinearMap.restrictScalars_sub, ContinuousLinearMap.norm_restrictScalars,
        ← ContinuousLinearMap.comp_sub]
      exact hZ₂ z (hseg hz))
  rw [ContinuousLinearMap.coe_restrictScalars'] at hlin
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
theorem existsUnique_eq_zero_of_radii_polynomial_lipschitz [CompleteSpace E]
    [IsScalarTower ℝ 𝕜 E] {Z₀ Z₂ : ℝ}
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hA : Injective A) (hY : ‖A (F x₀)‖ ≤ Y) (hZ₀ : ‖1 - A ∘L F' x₀‖ ≤ Z₀)
    (hZ₂ : ∀ x ∈ closedBall x₀ r, ‖A ∘L (F' x - F' x₀)‖ ≤ Z₂ * ‖x - x₀‖) (hZ₂0 : 0 ≤ Z₂)
    (hr0 : 0 ≤ r) (hr : Y + Z₀ * r + Z₂ / 2 * r ^ 2 ≤ r) (hZ : Z₀ + Z₂ * r < 1) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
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
    have hZ₀0 : 0 ≤ Z₀ := (norm_nonneg _).trans hZ₀
    rw [mem_closedBall_iff_norm]
    refine h.trans (le_trans ?_ hr)
    have : ‖x - x₀‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxr 2
    gcongr
  obtain ⟨x, hx, hAx, -, huniq⟩ := exists_apply_eq_zero_of_mapsTo hF hZx hZ hr0 hT
  refine ⟨x, ⟨hx, hA (by rw [hAx, map_zero])⟩, fun y hy ↦ huniq y hy.1 (by rw [hy.2, map_zero])⟩

/-- The **radii polynomial theorem with a Lipschitz bound**, explicit radii. With the
hypotheses of `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_lipschitz` on
`closedBall x₀ r₀`, `Z₀ < 1` and `2 Z₂ Y < (1 - Z₀)²`, let `r₋ ≤ r₀` be the smaller zero of
`radiiPolynomial (Z₂ / 2) (1 - Z₀) Y`. Then `F` has a zero `x` with `‖x - x₀‖ ≤ r₋`, and it is the
only zero `y` in `closedBall x₀ r₀` with `Z₂ ‖y - x₀‖ < 1 - Z₀`. -/
theorem exists_eq_zero_of_radii_polynomial_lipschitz [CompleteSpace E] [IsScalarTower ℝ 𝕜 E]
    {r₀ Z₀ Z₂ : ℝ}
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
      rw [radiiPolynomial] at hp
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

/-- The **radii polynomial theorem with a Lipschitz bound and two radii**: existence in a small
ball, uniqueness in a big one. Let the hypotheses of
`ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_lipschitz` hold on `closedBall x₀ R`,
let `0 ≤ r ≤ R`, `Y + Z₀ r + Z₂ / 2 r² ≤ r` and `Z₀ + Z₂ R < 1`. Then `F` has a zero `x` in
`closedBall x₀ r`, and it is the only zero in `closedBall x₀ R`. The radius `r` may be as small
as the defect allows, about `Y / (1 - Z₀)`, while `R` is bounded only by `Z₀ + Z₂ R < 1`: an
existence radius and a uniqueness radius. The radii polynomial decreases on `[r, R]`, so the
theorem on one ball applies on every ball of radius between `r` and `R`. -/
theorem exists_eq_zero_of_radii_polynomial_lipschitz_of_le [CompleteSpace E]
    [IsScalarTower ℝ 𝕜 E] {R Z₀ Z₂ : ℝ}
    (hF : ∀ x ∈ closedBall x₀ R, HasFDerivWithinAt F (F' x) (closedBall x₀ R) x)
    (hA : Injective A) (hY : ‖A (F x₀)‖ ≤ Y) (hZ₀ : ‖1 - A ∘L F' x₀‖ ≤ Z₀)
    (hZ₂ : ∀ x ∈ closedBall x₀ R, ‖A ∘L (F' x - F' x₀)‖ ≤ Z₂ * ‖x - x₀‖) (hZ₂0 : 0 ≤ Z₂)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) (hr : Y + Z₀ * r + Z₂ / 2 * r ^ 2 ≤ r)
    (hZ : Z₀ + Z₂ * R < 1) :
    ∃ x ∈ closedBall x₀ r, F x = 0 ∧ ∀ y ∈ closedBall x₀ R, F y = 0 → y = x := by
  -- the theorem on every ball of radius `s ∈ [r, R]`: the radii polynomial decreases on `[r, R]`
  have key : ∀ s, r ≤ s → s ≤ R → ∃! x, x ∈ closedBall x₀ s ∧ F x = 0 := fun s hrs hsR ↦ by
    have hsub := closedBall_subset_closedBall (x := x₀) hsR
    refine existsUnique_eq_zero_of_radii_polynomial_lipschitz
      (fun x hx ↦ (hF x (hsub hx)).mono hsub) hA hY hZ₀ (fun x hx ↦ hZ₂ x (hsub hx)) hZ₂0
      (hr0.trans hrs) ?_ (by nlinarith)
    have h₁ : 0 ≤ 1 - Z₀ - Z₂ / 2 * (s + r) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hrs) h₁]
  obtain ⟨x, ⟨hx, hFx⟩, -⟩ := key r le_rfl hrR
  refine ⟨x, hx, hFx, fun y hy hFy ↦ ?_⟩
  obtain ⟨z, -, hzu⟩ := key (max r ‖y - x₀‖) (le_max_left _ _)
    (max_le hrR (mem_closedBall_iff_norm.1 hy))
  rw [hzu y ⟨mem_closedBall_iff_norm.2 (le_max_right _ _), hFy⟩,
    hzu x ⟨closedBall_subset_closedBall (le_max_left _ _) hx, hFx⟩]

/-- **Kantorovich's theorem for the simplified Newton method**, from the radii polynomial
theorem. Let `F'(x₀)` be invertible, `‖F'(x₀)⁻¹ F(x₀)‖ ≤ η`, `h = ω η < 1 / 2`, and let `F'` be
the derivative of `F` on the ball `closedBall x₀ t⋆` of Kantorovich's radius `t⋆`, with the
center-Lipschitz bound `‖F'(x₀)⁻¹ (F'(x) - F'(x₀))‖ ≤ ω ‖x - x₀‖` there (only this bound, not the
Lipschitz bound between all pairs of points, is needed). Take `A = F'(x₀)⁻¹`: then `Z₀ = 0`,
`Z₂ = ω`, `Y = η`, the sharper radii polynomial is Kantorovich's majorant `ω / 2 r² - r + η`, its
smaller zero is `t⋆`, and `ω t⋆ < 1`. So `F` has a zero `x` in `closedBall x₀ t⋆`, the only one
there, and the simplified Newton iterates `x ↦ x - F'(x₀)⁻¹ F(x)` from `x₀` converge to it. For
`h = 1 / 2` the Lipschitz bound `ω t⋆` of the map on the ball is `1`, the contraction argument
fails, and only Newton's method is covered (by `ConvexAnalysis.newton_kantorovich_affine`). -/
theorem existsUnique_eq_zero_of_kantorovich [CompleteSpace E] [IsScalarTower ℝ 𝕜 E]
    {F : E → E} {F' : E → E →L[𝕜] E} {ω η : ℝ}
    (hA : (F' x₀).IsInvertible) (hη : ‖(F' x₀).inverse (F x₀)‖ ≤ η) (hω : 0 ≤ ω)
    (hh : ω * η < 1 / 2)
    (hF : ∀ x ∈ closedBall x₀ (kantorovichRadius ω η),
      HasFDerivWithinAt F (F' x) (closedBall x₀ (kantorovichRadius ω η)) x)
    (hL : ∀ x ∈ closedBall x₀ (kantorovichRadius ω η),
      ‖(F' x₀).inverse ∘L (F' x - F' x₀)‖ ≤ ω * ‖x - x₀‖) :
    ∃ x ∈ closedBall x₀ (kantorovichRadius ω η), F x = 0 ∧
      Tendsto (fun n ↦ (newtonLikeMap (F' x₀).inverse F)^[n] x₀) atTop (𝓝 x) ∧
      ∀ y ∈ closedBall x₀ (kantorovichRadius ω η), F y = 0 → y = x := by
  set t := kantorovichRadius ω η
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have ht0 : 0 ≤ t := kantorovichRadius_nonneg hη0
  have hφ := majorant_kantorovichRadius hh.le
  have hωt : ω * t < 1 := by
    have hpos : 0 < 1 + √(1 - 2 * (ω * η)) := by positivity
    have : ω * t = 2 * (ω * η) / (1 + √(1 - 2 * (ω * η))) := by
      simp only [t, kantorovichRadius]
      ring
    rw [this, div_lt_one hpos]
    linarith [Real.sqrt_nonneg (1 - 2 * (ω * η))]
  have hZ₀ : ‖1 - (F' x₀).inverse ∘L F' x₀‖ ≤ 0 := by
    rw [hA.inverse_comp_self, ContinuousLinearMap.one_def, sub_self, norm_zero]
  have hZx : ∀ x ∈ closedBall x₀ t, ‖1 - (F' x₀).inverse ∘L F' x‖ ≤ 0 + ω * t := fun x hx ↦ by
    have h1 : 1 - (F' x₀).inverse ∘L F' x =
        (1 - (F' x₀).inverse ∘L F' x₀) - (F' x₀).inverse ∘L (F' x - F' x₀) := by
      rw [ContinuousLinearMap.comp_sub]
      abel
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add hZ₀ ((hL x hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) hω)))
  have hT : MapsTo (newtonLikeMap (F' x₀).inverse F) (closedBall x₀ t) (closedBall x₀ t) :=
    fun x hx ↦ by
      have h := norm_newtonLikeMap_sub_le_of_lipschitz hF hη hZ₀ hL hx
      have hxr := mem_closedBall_iff_norm.1 hx
      rw [mem_closedBall_iff_norm]
      refine h.trans ?_
      have : ‖x - x₀‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxr 2
      have : ω / 2 * ‖x - x₀‖ ^ 2 ≤ ω / 2 * t ^ 2 := by gcongr
      nlinarith
  obtain ⟨x, hx, hAx, hlim, huniq⟩ :=
    exists_apply_eq_zero_of_mapsTo hF hZx (by linarith) ht0 hT
  have hinj := hA.inverse.injective
  exact ⟨x, hx, hinj (by rw [hAx, map_zero]), hlim,
    fun y hy hFy ↦ huniq y hy (by rw [hFy, map_zero])⟩

/-- **Kantorovich's theorem for the simplified Newton method** in the setting of
`ConvexAnalysis.newton_kantorovich_affine`: `F` differentiable on a set `D` that contains
`closedBall x₀ t⋆`, with `‖F'(x₀)⁻¹ (F'(x) - F'(y))‖ ≤ ω ‖x - y‖` on `D`, and `h = ω η < 1 / 2`.
A corollary of `ConvexAnalysis.existsUnique_eq_zero_of_kantorovich`. -/
theorem existsUnique_eq_zero_of_kantorovich_of_subset [CompleteSpace E] [IsScalarTower ℝ 𝕜 E]
    {F : E → E} {F' : E → E →L[𝕜] E} {D : Set E} {ω η : ℝ}
    (hA : (F' x₀).IsInvertible) (hη : ‖(F' x₀).inverse (F x₀)‖ ≤ η) (hω : 0 ≤ ω)
    (hh : ω * η < 1 / 2) (hD : closedBall x₀ (kantorovichRadius ω η) ⊆ D)
    (hF : ∀ x ∈ D, HasFDerivWithinAt F (F' x) D x)
    (hL : ∀ x ∈ D, ∀ y ∈ D, ‖(F' x₀).inverse ∘L (F' x - F' y)‖ ≤ ω * ‖x - y‖) :
    ∃ x ∈ closedBall x₀ (kantorovichRadius ω η), F x = 0 ∧
      Tendsto (fun n ↦ (newtonLikeMap (F' x₀).inverse F)^[n] x₀) atTop (𝓝 x) ∧
      ∀ y ∈ closedBall x₀ (kantorovichRadius ω η), F y = 0 → y = x := by
  have hx₀D : x₀ ∈ D :=
    hD (mem_closedBall_self (kantorovichRadius_nonneg ((norm_nonneg _).trans hη)))
  exact existsUnique_eq_zero_of_kantorovich hA hη hω hh (fun x hx ↦ (hF x (hD hx)).mono hD)
    fun x hx ↦ hL x (hD hx) x₀ hx₀D

omit [NormedSpace ℝ E] in
/-- In finite dimension, an approximate inverse `A` with `‖1 - A T‖ < 1` is injective: `A T` is
invertible (Neumann series), so `A` is surjective, hence injective. -/
theorem injective_of_norm_one_sub_comp_lt [FiniteDimensional 𝕜 E] {A T : E →L[𝕜] E}
    (h : ‖1 - A ∘L T‖ < 1) : Injective A := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hsurj : Surjective A :=
    Surjective.of_comp (g := T) (isInvertible_of_norm_one_sub_lt h).surjective
  exact LinearMap.injective_iff_surjective.2 hsurj

/-- The **radii polynomial theorem in finite dimension**: for `F : E → E` on a finite-dimensional
space, no injectivity of `A` is assumed, since it follows from `‖1 - A F'(x₀)‖ ≤ Z < 1`. -/
theorem existsUnique_eq_zero_of_radii_polynomial_of_finiteDimensional [FiniteDimensional 𝕜 E]
    {F : E → E} {F' : E → E →L[𝕜] E} {A : E →L[𝕜] E}
    (hF : ∀ x ∈ closedBall x₀ r, HasFDerivWithinAt F (F' x) (closedBall x₀ r) x)
    (hY : ‖A (F x₀)‖ ≤ Y) (hZ : ∀ x ∈ closedBall x₀ r, ‖1 - A ∘L F' x‖ ≤ Z)
    (hZ1 : Z < 1) (hr : Y + Z * r ≤ r) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hr0 : 0 ≤ r := by nlinarith [norm_nonneg (A (F x₀))]
  have hA := injective_of_norm_one_sub_comp_lt ((hZ x₀ (mem_closedBall_self hr0)).trans_lt hZ1)
  exact existsUnique_eq_zero_of_radii_polynomial hF hA hY hZ hZ1 hr

end RadiiPolynomial

/-! ### Scalar functions -/

section Deriv

variable {𝕜 : Type*} [RCLike 𝕜] {f f' : 𝕜 → 𝕜} {x₀ a : 𝕜} {r R Y Z Z₀ Z₂ : ℝ}

/-- `‖smulRight 1 c‖ = ‖c‖`: multiplication by `c` on `𝕜` has norm `‖c‖`. -/
private theorem norm_smulRight_one (c : 𝕜) :
    ‖ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) c‖ = ‖c‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul]

private theorem smulRight_one_comp_smulRight_one (a c : 𝕜) :
    (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) a) ∘L
      ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) c =
      ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (a * c) := by
  ext
  simp [mul_comm]

private theorem one_sub_smulRight_one (c : 𝕜) :
    1 - ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) c =
      ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (1 - c) := by
  ext
  simp

private theorem injective_smulRight_one (ha : a ≠ 0) :
    Injective (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) a) := fun u v huv ↦ by
  simpa [ha] using huv

/-- The **radii polynomial theorem for `f : 𝕜 → 𝕜`** (`𝕜 = ℝ` or `ℂ`): with an approximate
inverse `a` of `f'(x₀)`, if `‖a f(x₀)‖ ≤ Y`, `‖1 - a f'(x)‖ ≤ Z < 1` on `closedBall x₀ r` and
`Y + Z r ≤ r`, then `f` has exactly one zero in `closedBall x₀ r`. (`a ≠ 0` follows from
`‖1 - a f'(x₀)‖ < 1`.) For `𝕜 = ℂ` the ball is a closed disc. -/
theorem existsUnique_eq_zero_of_radii_polynomial_deriv
    (hf : ∀ x ∈ closedBall x₀ r, HasDerivWithinAt f (f' x) (closedBall x₀ r) x)
    (hY : ‖a * f x₀‖ ≤ Y) (hZ : ∀ x ∈ closedBall x₀ r, ‖1 - a * f' x‖ ≤ Z)
    (hZ1 : Z < 1) (hr : Y + Z * r ≤ r) :
    ∃! x, x ∈ closedBall x₀ r ∧ f x = 0 := by
  have hr0 : 0 ≤ r := by nlinarith [norm_nonneg (a * f x₀)]
  have ha : a ≠ 0 := by
    rintro rfl
    have := hZ x₀ (mem_closedBall_self hr0)
    simp at this
    linarith
  refine existsUnique_eq_zero_of_radii_polynomial
    (F' := fun x ↦ ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (f' x))
    (A := ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) a) hf (injective_smulRight_one ha)
    (by simpa [mul_comm] using hY) (fun x hx ↦ ?_) hZ1 hr
  rw [smulRight_one_comp_smulRight_one, one_sub_smulRight_one, norm_smulRight_one]
  exact hZ x hx

/-- The **radii polynomial theorem with a Lipschitz bound and two radii for `f : 𝕜 → 𝕜`**, the
scalar form of `ConvexAnalysis.exists_eq_zero_of_radii_polynomial_lipschitz_of_le`: let `f` have
the derivative `f'` on `closedBall x₀ R`, `‖a f(x₀)‖ ≤ Y`, `‖1 - a f'(x₀)‖ ≤ Z₀` and
`‖a (f'(x) - f'(x₀))‖ ≤ Z₂ ‖x - x₀‖` on `closedBall x₀ R`, `Z₂ ≥ 0`. If `0 ≤ r ≤ R`,
`Y + Z₀ r + Z₂ / 2 r² ≤ r` and `Z₀ + Z₂ R < 1`, then `f` has a zero in `closedBall x₀ r`, and it
is the only zero in `closedBall x₀ R`. For `𝕜 = ℂ` the balls are closed discs. -/
theorem exists_eq_zero_of_radii_polynomial_lipschitz_of_le_deriv
    (hf : ∀ x ∈ closedBall x₀ R, HasDerivWithinAt f (f' x) (closedBall x₀ R) x)
    (hY : ‖a * f x₀‖ ≤ Y) (hZ₀ : ‖1 - a * f' x₀‖ ≤ Z₀)
    (hZ₂ : ∀ x ∈ closedBall x₀ R, ‖a * (f' x - f' x₀)‖ ≤ Z₂ * ‖x - x₀‖) (hZ₂0 : 0 ≤ Z₂)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) (hr : Y + Z₀ * r + Z₂ / 2 * r ^ 2 ≤ r)
    (hZ : Z₀ + Z₂ * R < 1) :
    ∃ x ∈ closedBall x₀ r, f x = 0 ∧ ∀ y ∈ closedBall x₀ R, f y = 0 → y = x := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hZ₀
    nlinarith
  refine exists_eq_zero_of_radii_polynomial_lipschitz_of_le
    (F' := fun x ↦ ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (f' x))
    (A := ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) a) hf (injective_smulRight_one ha)
    (by simpa [mul_comm] using hY) ?_ (fun x hx ↦ ?_) hZ₂0 hr0 hrR hr hZ
  · rw [smulRight_one_comp_smulRight_one, one_sub_smulRight_one, norm_smulRight_one]
    exact hZ₀
  · have h : ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) a ∘L
        (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (f' x) -
          ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (f' x₀)) =
        ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) (a * (f' x - f' x₀)) := by
      ext
      simp [mul_comm, mul_sub]
    rw [h, norm_smulRight_one]
    exact hZ₂ x hx

end Deriv

/-- The **radii polynomial theorem for `f : ℝ → ℝ`**: with an approximate inverse `a` of
`f'(x₀)`, if `|a f(x₀)| ≤ Y`, `|1 - a f'(x)| ≤ Z < 1` on `[x₀ - r, x₀ + r]` and `Y + Z r ≤ r`, then
`f` has exactly one zero in `[x₀ - r, x₀ + r]`. (`a ≠ 0` follows from `|1 - a f'(x₀)| < 1`.) The
case `𝕜 = ℝ` of `ConvexAnalysis.existsUnique_eq_zero_of_radii_polynomial_deriv`, with an
interval for the ball. -/
theorem existsUnique_eq_zero_of_radii_polynomial_real {f f' : ℝ → ℝ} {x₀ r a Y Z : ℝ}
    (hf : ∀ x ∈ Icc (x₀ - r) (x₀ + r), HasDerivWithinAt f (f' x) (Icc (x₀ - r) (x₀ + r)) x)
    (hY : |a * f x₀| ≤ Y) (hZ : ∀ x ∈ Icc (x₀ - r) (x₀ + r), |1 - a * f' x| ≤ Z)
    (hZ1 : Z < 1) (hr : Y + Z * r ≤ r) :
    ∃! x, x ∈ Icc (x₀ - r) (x₀ + r) ∧ f x = 0 := by
  rw [← Real.closedBall_eq_Icc] at hf hZ ⊢
  exact existsUnique_eq_zero_of_radii_polynomial_deriv hf hY hZ hZ1 hr

/-! ### The Krawczyk test on a ball -/

section Krawczyk

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ}
  {𝒜 : Set (Matrix ι ι ℝ)} {Y : Matrix ι ι ℝ} {x₀ : ι → ℝ} {r Z : ℝ}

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

/-- The **interval Krawczyk operator** `x₀ - Y 𝐅 + (1 - Y 𝐌) (X - x₀)` evaluated in interval
arithmetic, for an interval vector `Fx₀` enclosing the value `f(x₀)` (`Fx₀ k ∋ f(x₀) k`), an
interval matrix `M` (the entries `M k j` enclose the entries of the slope matrices), a box `X`, a
point `x₀` and a matrix `Y`: the `i`-th side is
`x₀ i - ∑ k, Y i k · Fx₀ k + ∑ j, (δ i j - ∑ k, Y i k · M k j) · (X j - x₀ j)`. With the point
intervals `Fx₀ k = [f(x₀) k, f(x₀) k]` it is the operator with the exact value `f(x₀)`; in a
verified computation `Fx₀` is an interval evaluation of `f` at `x₀`, since `f(x₀)` itself is not
computable. -/
noncomputable def intervalKrawczyk (Fx₀ : ι → NonemptyInterval ℝ)
    (M : ι → ι → NonemptyInterval ℝ) (Y : Matrix ι ι ℝ) (x₀ : ι → ℝ)
    (X : ι → NonemptyInterval ℝ) : ι → NonemptyInterval ℝ :=
  fun i ↦ NonemptyInterval.pure (x₀ i) -
      ∑ k, IntervalArith.mul (NonemptyInterval.pure (Y i k)) (Fx₀ k) +
    ∑ j, IntervalArith.mul (NonemptyInterval.pure ((1 : Matrix ι ι ℝ) i j) -
      ∑ k, IntervalArith.mul (NonemptyInterval.pure (Y i k)) (M k j))
      (X j - NonemptyInterval.pure (x₀ j))

/-- The **interval Krawczyk operator encloses the Krawczyk operator**: if `Fx₀` encloses `f(x₀)`
and every matrix of `𝒜` has its entries in the interval matrix `M`, then
`krawczyk f 𝒜 Y x₀ (box X)` lies in the box of `ConvexAnalysis.intervalKrawczyk Fx₀ M Y x₀ X`, by
the inclusion property of the interval operations. -/
theorem krawczyk_subset_box_intervalKrawczyk {Fx₀ : ι → NonemptyInterval ℝ}
    {M : ι → ι → NonemptyInterval ℝ} {X : ι → NonemptyInterval ℝ} (hFx₀ : ∀ k, f x₀ k ∈ Fx₀ k)
    (hM : ∀ A ∈ 𝒜, ∀ k j, A k j ∈ M k j) :
    krawczyk f 𝒜 Y x₀ (IntervalArith.box X) ⊆
      IntervalArith.box (intervalKrawczyk Fx₀ M Y x₀ X) := by
  intro z hz
  obtain ⟨A, hA, x, hx, rfl⟩ := mem_krawczyk.1 hz
  refine IntervalArith.mem_box.2 fun i ↦ ?_
  have e : (x₀ - Y *ᵥ f x₀ + (1 - Y * A) *ᵥ (x - x₀) : ι → ℝ) i =
      (x₀ i - ∑ k, Y i k * f x₀ k) + ∑ j, (1 - Y * A) i j * (x j - x₀ j) := by
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  refine IntervalArith.add_mem_add (NonemptyInterval.sub_mem_sub _ _
    (NonemptyInterval.mem_pure_self _) (IntervalArith.sum_mem_sum fun k _ ↦
      IntervalArith.mul_mem_mul (NonemptyInterval.mem_pure_self _) (hFx₀ k)))
    (IntervalArith.sum_mem_sum fun j _ ↦ IntervalArith.mul_mem_mul ?_ ?_)
  · rw [Matrix.sub_apply, Matrix.mul_apply]
    exact NonemptyInterval.sub_mem_sub _ _ (NonemptyInterval.mem_pure_self _)
      (IntervalArith.sum_mem_sum fun k _ ↦
        IntervalArith.mul_mem_mul (NonemptyInterval.mem_pure_self _) (hM A hA k j))
  · exact NonemptyInterval.sub_mem_sub _ _ (IntervalArith.mem_box.1 hx j)
      (NonemptyInterval.mem_pure_self _)

omit [Fintype ι] [DecidableEq ι] in
/-- An interval matrix `M` of `NonemptyInterval`s, as a set of matrices, is the interval matrix
`ConvexAnalysis.matrixIcc` of its lower and upper endpoints. -/
theorem setOf_forall_mem_eq_matrixIcc (M : ι → ι → NonemptyInterval ℝ) :
    {A : Matrix ι ι ℝ | ∀ k j, A k j ∈ M k j} =
      matrixIcc (fun k j ↦ (M k j).fst) (fun k j ↦ (M k j).snd) := by
  ext A
  exact ⟨fun h ↦ mem_matrixIcc.2 fun k j ↦ NonemptyInterval.mem_def.1 (h k j),
    fun h k j ↦ NonemptyInterval.mem_def.2 (mem_matrixIcc.1 h k j)⟩

omit [DecidableEq ι] in
/-- An interval matrix `M` of `NonemptyInterval`s, as a set of matrices, is compact. -/
theorem isCompact_setOf_forall_mem (M : ι → ι → NonemptyInterval ℝ) :
    IsCompact {A : Matrix ι ι ℝ | ∀ k j, A k j ∈ M k j} := by
  rw [setOf_forall_mem_eq_matrixIcc]
  exact isCompact_matrixIcc _ _

omit [Fintype ι] [DecidableEq ι] in
/-- An interval matrix `M` of `NonemptyInterval`s, as a set of matrices, is convex. -/
theorem convex_setOf_forall_mem (M : ι → ι → NonemptyInterval ℝ) :
    Convex ℝ {A : Matrix ι ι ℝ | ∀ k j, A k j ∈ M k j} := by
  rw [setOf_forall_mem_eq_matrixIcc]
  exact convex_matrixIcc _ _

/-- The **Krawczyk test in interval arithmetic**: let the interval matrix `M` enclose the slopes
of `f` on the box `X` (every slope matrix has its entries in `M`), let `x₀ ∈ X`, and let the
interval vector `Fx₀` enclose `f(x₀)` (for the exact value take the point intervals
`NonemptyInterval.pure (f x₀ k)`). If the interval Krawczyk operator lies in the interior of `X`,
side by side, then `f` has exactly one zero in `X`. This is
`ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_subset_interior` with the operator computed in
interval arithmetic (`ConvexAnalysis.krawczyk_subset_box_intervalKrawczyk`); `f` is continuous
on `X` since its slopes are bounded (`ConvexAnalysis.IsSlopeEnclosure.continuousOn`). -/
theorem existsUnique_eq_zero_of_intervalKrawczyk {Fx₀ : ι → NonemptyInterval ℝ}
    {M : ι → ι → NonemptyInterval ℝ} {X : ι → NonemptyInterval ℝ}
    (h𝒜 : IsSlopeEnclosure {A | ∀ k j, A k j ∈ M k j} f (IntervalArith.box X))
    (hx₀ : x₀ ∈ IntervalArith.box X) (hFx₀ : ∀ k, f x₀ k ∈ Fx₀ k)
    (hK : ∀ i, (X i).fst < (intervalKrawczyk Fx₀ M Y x₀ X i).fst ∧
      (intervalKrawczyk Fx₀ M Y x₀ X i).snd < (X i).snd) :
    ∃! x, x ∈ IntervalArith.box X ∧ f x = 0 := by
  have hsub : krawczyk f {A | ∀ k j, A k j ∈ M k j} Y x₀ (IntervalArith.box X) ⊆
      interior (IntervalArith.box X) := fun z hz ↦ by
    have hz' := krawczyk_subset_box_intervalKrawczyk hFx₀ (fun A hA ↦ hA) hz
    rw [IntervalArith.box, interior_Icc_pi]
    exact fun i _ ↦ ⟨(hK i).1.trans_le (IntervalArith.mem_box.1 hz' i).1,
      (IntervalArith.mem_box.1 hz' i).2.trans_lt (hK i).2⟩
  exact existsUnique_eq_zero_of_krawczyk_subset_interior (fun i ↦ (X i).fst_le_snd)
    (h𝒜.continuousOn (isCompact_setOf_forall_mem M)) h𝒜 hx₀ hsub

end Krawczyk

end ConvexAnalysis
