/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.CuttingPlaneSchemes
public import ConvexAnalysis.LineSearchRates
public import ConvexAnalysis.QuasiNewton
public import ConvexAnalysis.SubgradientExistence

/-!
# The ellipsoid method

The ellipsoid method minimizes a convex function `f` on a convex set `Q ⊆ ℝⁿ`, `n ≥ 2`, given by a
separation oracle. It keeps an ellipsoid that contains the part of `Q` not yet cut off, cuts it
through its center and passes to the ellipsoid of [Nesterov, Lemma 3.2.7][Nesterov] around the
remaining half. The volumes decrease by a fixed factor in each step, and the theory of cutting plane
schemes (`ConvexAnalysis.CuttingPlaneSchemes`) turns this into a rate and a complexity bound that is
polynomial in `n` and in the logarithms of the data.

## Main definitions

* `ConvexAnalysis.ellipsoid H c`: the ellipsoid `{x | ⟪H⁻¹ (x - c), x - c⟫ ≤ 1}`.
* `ConvexAnalysis.ellipsoidCenter`, `ConvexAnalysis.ellipsoidShape`: center and shape of the next
  ellipsoid.
* `ConvexAnalysis.IsEllipsoidRun f Q y g H`: runs of the ellipsoid method (3.2.53).

## Main statements

* `ConvexAnalysis.ellipsoid_inter_subset`, `ConvexAnalysis.measure_ellipsoid_ellipsoidShape`,
  `ConvexAnalysis.ellipsoidRatio_le`: **[Nesterov, Lemma 3.2.7][Nesterov]**, the half ellipsoid lies
  in the next one, whose volume is smaller by a factor of at most `(1 - 1 / (n + 1)²)^(n/2)`.
* `ConvexAnalysis.measure_ellipsoid`: the volume of an ellipsoid, `√(det H) vol B(0, 1)`.
* `ConvexAnalysis.exists_isEllipsoidRun`: runs exist, and every finite beginning can be continued.
* `ConvexAnalysis.IsEllipsoidRun.isCuttingPlaneRun`: the method is a cutting plane scheme.
* `ConvexAnalysis.IsEllipsoidRun.exists_sub_le`: **the rate**
  `V (1 - 1 / (n + 1)²)^(k/2) (vol E_0 / vol Q)^(1/n)` for convex `f` with `f w - f c ≤ V` on `Q`
  and any first ellipsoid; `ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_subset_closedBall`: for
  the first ellipsoid `B(y 0, R)` and `f` that is `M`-Lipschitz on `Q`, with `V = 2 M R`, a
  **corrected form of [Nesterov, Theorem 3.2.11][Nesterov]**.
* `ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_two_pow_mul_le`,
  `ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_two_mul_le_one`,
  `ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_two_pow_mul_le_of_le_one`: **conditions under
  which the constant or the Lipschitz condition of the book, or both, suffice**.
* `ConvexAnalysis.IsEllipsoidRun.exists_mem_of_log_lt`,
  `ConvexAnalysis.IsEllipsoidRun.exists_sub_le_exp`, `ConvexAnalysis.IsEllipsoidRun.exists_le_add`:
  if `Q` contains a ball of radius `ρ`, there is a feasible test point after more than
  `2 (n + 1)² ln (R / ρ)` steps, the error is then at most `(2 M R² / ρ) exp (-k / (2 (n + 1)²))`,
  and at most `ε` if also `k ≥ 2 (n + 1)² ln (2 M R² / (ρ ε))` (which is the stronger condition for
  `ε < 2 M R`).

## Implementation notes

* **The constant in [Nesterov, Theorem 3.2.11][Nesterov].** The book states the rate with `M R` for
  `f` that is `M`-Lipschitz on `B(x*, R)`, where `Q ⊆ B(y 0, R)`. Its proof cites results for a ball
  around `x*` that contains `Q`; `B(x*, R)` need not contain `Q`, while `B(x*, 2 R)` does. With
  `D = diam Q` in place of `R` in both places, as in [Nesterov, Theorem 3.2.10][Nesterov], the
  statement is right.
  * *When it fails.* `ConvexAnalysis.EllipsoidMethodCounterexample` has a run in the plane for which
    the Lipschitz condition on `B(x*, R)` gives no bound for `3 ≤ k ≤ 7`, and shows that `M R` is
    too small for the best of the first `k` test points for `k = 1`, even for linear `f`, in every
    dimension.
  * *When it holds.* With `2 M R`, the condition on `B(x*, R)` suffices once twice the volume term
    `(1 - 1 / (n + 1)²)^(k/2) (vol B(y 0, R) / vol Q)^(1/n)` is at most `1`. The constant `M R` is
    right for `f` Lipschitz on `Q` if `2ⁿ ellipsoidRatio nᵏ ≤ (1 - 1 / (n + 1)²)^(n k / 2)`, since
    the exact volume factor is smaller than the one in the bound. This is proved for `n = 2`,
    `k ≥ 10`; numerical evaluation gives `k ≥ 29, 63, 115, 807` for `n = 3, 4, 5, 10`. For such `k`
    the printed statement holds whenever the volume term is at most `1`.
  * *Open.* The book's `f*_{i(k)}` is a minimum over `i(k) + 1` feasible points, so it includes the
    next one after the first `k` test points. Whether `M R` is right for this larger set of points,
    `f` Lipschitz on `Q` and smaller `k` is not decided here.
* The dimension is at least `2`: the formulas divide by `n² - 1`. The inclusion
  `ConvexAnalysis.ellipsoid_inter_subset` holds for every real number `n > 1` in every real inner
  product space.
* If `g k = 0` at a feasible test point, `y k` minimizes `f`, and the method would stop. The
  formulas divide by `0` there; by Lean's convention the run stays at `y k`, and the theorems on the
  rate hold for such runs as well. At infeasible test points `g k ≠ 0` is required.
* The ellipsoid is defined without `H⁻¹`; `ConvexAnalysis.mem_ellipsoid_iff_symm` is the book's
  form.
* Not proved: that the next ellipsoid is the one of least volume around the half ellipsoid (a remark
  in the book), and the exercise on problems with functional constraints. The methods of inscribed
  ellipsoids and of analytic centers are not treated.
* Mathlib and optlib have nothing on the ellipsoid method (December 2026, including open pull
  requests of Mathlib). ReasBook (branch `v4.30.0`) proves [Nesterov, Lemma 3.2.7][Nesterov] and the
  inclusion of the localization sets in the ellipsoids; its form of
  [Nesterov, Theorem 3.2.11][Nesterov] has the distance bound for the selected test point as a
  hypothesis. Nothing is adapted.

## References

* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Section
  3.2.8.

## Tags

ellipsoid method, cutting plane, separation oracle, volume, complexity, nonsmooth optimization
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped InnerProductSpace
open InnerProductSpace (rankOne)

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E →L[ℝ] E}
  {c g x : E} {n : ℝ}

/-! ### Ellipsoids -/

/-- The **ellipsoid** `E(H, c) = {x | ⟪H⁻¹ (x - c), x - c⟫ ≤ 1}` [Nesterov, Section 3.2.8][Nesterov]
with center `c` for a symmetric positive definite `H`, written without the inverse: `z` stands for
`H⁻¹ (x - c)` (`ConvexAnalysis.mem_ellipsoid_iff_symm`). -/
def ellipsoid (H : E →L[ℝ] E) (c : E) : Set E := {x | ∃ z, H z = x - c ∧ ⟪z, H z⟫_ℝ ≤ 1}

/-- Membership in the ellipsoid. -/
theorem mem_ellipsoid : x ∈ ellipsoid H c ↔ ∃ z, H z = x - c ∧ ⟪z, H z⟫_ℝ ≤ 1 := Iff.rfl

/-- For invertible `H`, the ellipsoid is `{x | ⟪H⁻¹ (x - c), x - c⟫ ≤ 1}`. -/
theorem mem_ellipsoid_iff_symm (H : E ≃L[ℝ] E) :
    x ∈ ellipsoid (H : E →L[ℝ] E) c ↔ ⟪H.symm (x - c), x - c⟫_ℝ ≤ 1 := by
  constructor
  · rintro ⟨z, hz, h⟩
    rw [ContinuousLinearEquiv.coe_coe] at hz h
    rwa [← hz, H.symm_apply_apply]
  · intro h
    exact ⟨H.symm (x - c), by simp, by simpa using h⟩

/-- The center lies in the ellipsoid. -/
theorem center_mem_ellipsoid (H : E →L[ℝ] E) (c : E) : c ∈ ellipsoid H c := ⟨0, by simp, by simp⟩

/-- For `H = R² I`, `R > 0`, the ellipsoid is the ball of radius `R`. -/
theorem ellipsoid_sq_smul_one {R : ℝ} (hR : 0 < R) (c : E) :
    ellipsoid (R ^ 2 • (1 : E →L[ℝ] E)) c = closedBall c R := by
  ext x
  rw [mem_closedBall_iff_norm, mem_ellipsoid]
  simp only [smul_apply, one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq]
  constructor
  · rintro ⟨z, hz, h⟩
    rw [← hz, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : R * ‖z‖ ≤ 1 := by
      rw [← mul_pow] at h
      exact (sq_le_one_iff₀ (by positivity)).1 h
    nlinarith
  · intro h
    refine ⟨(R ^ 2)⁻¹ • (x - c), by rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul], ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have h1 : ‖x - c‖ ^ 2 ≤ R ^ 2 := by gcongr
    have e : R ^ 2 * (((R ^ 2)⁻¹) ^ 2 * ‖x - c‖ ^ 2) = ‖x - c‖ ^ 2 / R ^ 2 := by field_simp
    rw [e]
    exact (div_le_one (by positivity)).2 h1

/-! ### One step of the method -/

/-- The center `c₊ = c - H g / ((n + 1) √⟪H g, g⟫)` of the next ellipsoid
[Nesterov, Lemma 3.2.7][Nesterov]. For `g = 0` it is `c` (Lean's `x / 0 = 0`). -/
noncomputable def ellipsoidCenter (n : ℝ) (H : E →L[ℝ] E) (g c : E) : E :=
  c - ((n + 1)⁻¹ * (√⟪H g, g⟫_ℝ)⁻¹) • H g

/-- The shape `H₊ = n² / (n² - 1) (H - 2 / (n + 1) (H g) (H g)ᵀ / ⟪H g, g⟫)` of the next ellipsoid
[Nesterov, Lemma 3.2.7][Nesterov]. For `g = 0` it is `n² / (n² - 1) H` (Lean's `x / 0 = 0`). -/
noncomputable def ellipsoidShape (n : ℝ) (H : E →L[ℝ] E) (g : E) : E →L[ℝ] E :=
  (n ^ 2 / (n ^ 2 - 1)) • (H - (2 / (n + 1) * (⟪H g, g⟫_ℝ)⁻¹) • rankOne ℝ (H g) (H g))

/-- The next center does not change if `g` is multiplied by a positive number. -/
theorem ellipsoidCenter_smul (n : ℝ) (H : E →L[ℝ] E) (g c : E) {t : ℝ} (ht : 0 < t) :
    ellipsoidCenter n H (t • g) c = ellipsoidCenter n H g c := by
  have e : ⟪H (t • g), t • g⟫_ℝ = t ^ 2 * ⟪H g, g⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [ellipsoidCenter, ellipsoidCenter, e, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le,
    map_smul, smul_smul, mul_inv]
  congr 2
  field_simp

/-- The next shape applied to a vector. -/
theorem ellipsoidShape_apply (n : ℝ) (H : E →L[ℝ] E) (g z : E) :
    ellipsoidShape n H g z = (n ^ 2 / (n ^ 2 - 1)) •
      (H z - (2 / (n + 1) * (⟪H g, g⟫_ℝ)⁻¹ * ⟪H g, z⟫_ℝ) • H g) := by
  simp [ellipsoidShape, smul_smul]

/-- The next shape does not change if `g` is multiplied by a nonzero number. -/
theorem ellipsoidShape_smul (n : ℝ) (H : E →L[ℝ] E) (g : E) {t : ℝ} (ht : t ≠ 0) :
    ellipsoidShape n H (t • g) = ellipsoidShape n H g := by
  have e : ⟪H (t • g), t • g⟫_ℝ = t ^ 2 * ⟪H g, g⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  ext z
  rw [ellipsoidShape_apply, ellipsoidShape_apply, e, map_smul, real_inner_smul_left, smul_smul,
    mul_inv]
  congr 3
  field_simp

/-- `n² / (n² - 1) > 0` for `n > 1`. -/
theorem sq_div_sq_sub_one_pos (hn : 1 < n) : 0 < n ^ 2 / (n ^ 2 - 1) :=
  div_pos (by positivity) (by nlinarith)

/-- The next shape is symmetric. -/
theorem isSymmetric_ellipsoidShape (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (n : ℝ) (g : E) :
    (ellipsoidShape n H g : E →ₗ[ℝ] E).IsSymmetric := fun u v ↦ by
  have h : ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ := hH u v
  rw [ContinuousLinearMap.coe_coe, ellipsoidShape_apply, ellipsoidShape_apply,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, h, real_inner_comm (H g) u]
  ring

/-- **The next shape is positive definite** if `H` is symmetric positive definite and `n > 1`. -/
theorem inner_ellipsoidShape_pos (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z ≠ 0, 0 < ⟪H z, z⟫_ℝ) (hn : 1 < n) (g : E) {z : E} (hz : z ≠ 0) :
    0 < ⟪ellipsoidShape n H g z, z⟫_ℝ := by
  have h0 : ∀ z, 0 ≤ ⟪H z, z⟫_ℝ := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | h
    · simp
    · exact (hpd z h).le
  rw [ellipsoidShape_apply, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  refine mul_pos (sq_div_sq_sub_one_pos hn) ?_
  have hq := hpd z hz
  rcases (h0 g).eq_or_lt with hσ | hσ
  · rw [← hσ]
    simpa using hq
  · have hcs : ⟪H g, z⟫_ℝ ^ 2 ≤ ⟪H g, g⟫_ℝ * ⟪H z, z⟫_ℝ := inner_map_sq_le_mul hH h0 g z
    have e : 2 / (n + 1) * (⟪H g, g⟫_ℝ)⁻¹ * ⟪H g, z⟫_ℝ * ⟪H g, z⟫_ℝ =
        2 / (n + 1) * (⟪H g, z⟫_ℝ ^ 2 / ⟪H g, g⟫_ℝ) := by ring
    have h1 : ⟪H g, z⟫_ℝ ^ 2 / ⟪H g, g⟫_ℝ ≤ ⟪H z, z⟫_ℝ := (div_le_iff₀' hσ).2 hcs
    have h2 : 2 / (n + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have h3 : 0 < 2 / (n + 1) := by positivity
    rw [e]
    nlinarith

/-- **The half ellipsoid lies in the next ellipsoid** (the first part of
[Nesterov, Lemma 3.2.7][Nesterov]): `E(H, c) ∩ {x | 0 ≤ ⟪g, c - x⟫} ⊆ E(H₊, c₊)` for symmetric
positive semidefinite `H`, every real `n > 1` and `⟪H g, g⟫ > 0`. The dimension of the space does
not matter here. -/
theorem ellipsoid_inter_subset (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (h0 : ∀ z, 0 ≤ ⟪H z, z⟫_ℝ)
    (hn : 1 < n) (hg : 0 < ⟪H g, g⟫_ℝ) :
    {x ∈ ellipsoid H c | 0 ≤ ⟪g, c - x⟫_ℝ} ⊆
      ellipsoid (ellipsoidShape n H g) (ellipsoidCenter n H g c) := by
  rintro x ⟨⟨z, hz, hq⟩, hx⟩
  have hsym : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ := fun u v ↦ hH u v
  set σ := ⟪H g, g⟫_ℝ with hσ
  set r := √σ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hg
  have hr2 : σ = r ^ 2 := (Real.sq_sqrt hg.le).symm
  set κ := n ^ 2 / (n ^ 2 - 1) with hκ
  have hκ0 : 0 < κ := sq_div_sq_sub_one_pos hn
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n + 1 ≠ 0 := by linarith
  have hn3 : n ^ 2 - 1 ≠ 0 := by nlinarith
  -- `a = ⟪g, x - c⟫ ∈ [-r, 0]`
  set a := ⟪H g, z⟫_ℝ with ha
  have ha0 : a ≤ 0 := by
    have : ⟪g, c - x⟫_ℝ = -a := by rw [ha, hsym, hz, ← inner_neg_right, neg_sub]
    linarith
  have ha1 : a ^ 2 ≤ r ^ 2 := by
    have h1 : a ^ 2 ≤ σ * ⟪H z, z⟫_ℝ := inner_map_sq_le_mul hH h0 g z
    rw [hsym z z, hr2] at h1
    nlinarith [sq_nonneg r]
  have ha2 : -r ≤ a := by nlinarith
  -- `x - c₊ = H w` and `H₊ z' = H w`
  set w := z + ((n + 1)⁻¹ * r⁻¹) • g with hw
  have hHw : x - ellipsoidCenter n H g c = H w := by
    rw [ellipsoidCenter, hw, map_add, map_smul, hz]
    abel
  set b := ⟪H g, w⟫_ℝ with hb
  have hb' : b = a + r / (n + 1) := by
    rw [hb, hw, inner_add_right, real_inner_smul_right, ← hσ, ← ha, hr2]
    field_simp
  have hHz' : ellipsoidShape n H g (κ⁻¹ • (w + (2 / (n - 1) * σ⁻¹ * b) • g)) = H w := by
    rw [ellipsoidShape_apply, ← hκ, ← hσ, map_smul, real_inner_smul_right, inner_add_right,
      real_inner_smul_right, ← hσ, ← hb, map_add, map_smul, smul_sub, smul_smul, smul_smul,
      mul_inv_cancel₀ hκ0.ne', one_smul, add_sub_assoc, ← sub_smul]
    have : 2 / (n - 1) * σ⁻¹ * b -
        κ * (2 / (n + 1) * σ⁻¹ * (κ⁻¹ * (b + 2 / (n - 1) * σ⁻¹ * b * σ))) = 0 := by
      field_simp
      ring
    rw [this, zero_smul, add_zero]
  refine ⟨_, hHz'.trans hHw.symm, ?_⟩
  have hww : ⟪w, H w⟫_ℝ = ⟪z, H z⟫_ℝ + 2 * ((n + 1)⁻¹ * r⁻¹) * a + ((n + 1)⁻¹ * r⁻¹) ^ 2 * σ := by
    rw [hw, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      ← hsym z g, ← hsym g z, ← ha, ← hsym g g, ← hσ, hsym z g, real_inner_comm (H g) z, ← ha]
    ring
  rw [hHz', real_inner_smul_left, inner_add_left, real_inner_smul_left, ← hsym g w, ← hb, hww,
    hb', hr2]
  have key : κ⁻¹ * (⟪z, H z⟫_ℝ + 2 * ((n + 1)⁻¹ * r⁻¹) * a + ((n + 1)⁻¹ * r⁻¹) ^ 2 * r ^ 2 +
      2 / (n - 1) * (r ^ 2)⁻¹ * (a + r / (n + 1)) * (a + r / (n + 1))) =
      1 + κ⁻¹ * (⟪z, H z⟫_ℝ - 1) + κ⁻¹ * (2 / (n - 1)) * (a * (a + r) / r ^ 2) := by
    rw [hκ]
    field_simp
    ring
  rw [key]
  have h1 : κ⁻¹ * (⟪z, H z⟫_ℝ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h2 : a * (a + r) / r ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha0 (by linarith))
      (by positivity)
  have h3 : 0 ≤ κ⁻¹ * (2 / (n - 1)) :=
    mul_nonneg (by positivity) (div_nonneg two_pos.le (by linarith))
  linarith [mul_nonpos_of_nonneg_of_nonpos h3 h2]

/-- For `g = 0` the next ellipsoid contains the current one. -/
theorem ellipsoid_subset_of_eq_zero (hn : 1 < n) (h0 : ∀ z, 0 ≤ ⟪H z, z⟫_ℝ) :
    ellipsoid H c ⊆ ellipsoid (ellipsoidShape n H 0) (ellipsoidCenter n H 0 c) := by
  rintro x ⟨z, hz, hq⟩
  have hκ := sq_div_sq_sub_one_pos hn
  have h1 : 1 ≤ n ^ 2 / (n ^ 2 - 1) := (one_le_div (by nlinarith)).2 (by linarith)
  have h2 : ellipsoidShape n H 0 ((n ^ 2 / (n ^ 2 - 1))⁻¹ • z) = H z := by
    rw [ellipsoidShape_apply, map_zero, smul_zero, sub_zero, map_smul, smul_smul,
      mul_inv_cancel₀ hκ.ne', one_smul]
  refine ⟨(n ^ 2 / (n ^ 2 - 1))⁻¹ • z, by rw [h2, hz]; simp [ellipsoidCenter], ?_⟩
  rw [h2, real_inner_smul_left]
  have h3 := h0 z
  rw [real_inner_comm] at h3
  exact (mul_le_of_le_one_left h3 (inv_le_one_of_one_le₀ h1)).trans hq

section Volume

variable [FiniteDimensional ℝ E]

/-- The determinant of the next shape,
`det H₊ = (n² / (n² - 1))^d (n - 1) / (n + 1) det H` in dimension `d`. -/
theorem det_ellipsoidShape (hn : 1 < n) (hg : ⟪H g, g⟫_ℝ ≠ 0) :
    LinearMap.det (ellipsoidShape n H g : E →ₗ[ℝ] E) =
      (n ^ 2 / (n ^ 2 - 1)) ^ Module.finrank ℝ E * ((n - 1) / (n + 1)) *
        LinearMap.det (H : E →ₗ[ℝ] E) := by
  have h : (ellipsoidShape n H g : E →ₗ[ℝ] E) = (n ^ 2 / (n ^ 2 - 1)) • ((H : E →ₗ[ℝ] E) ∘ₗ
      ((1 + rankOne ℝ (-(2 / (n + 1) * (⟪H g, g⟫_ℝ)⁻¹) • g) (H g) + rankOne ℝ 0 0 :
        E →L[ℝ] E) : E →ₗ[ℝ] E)) := by
    ext z
    simp [ellipsoidShape_apply, smul_smul, sub_eq_add_neg, mul_comm]
  have hn2 : n + 1 ≠ 0 := by linarith
  rw [h, LinearMap.det_smul, LinearMap.det_comp, det_one_add_rankOne_add_rankOne,
    real_inner_smul_right]
  simp only [inner_zero_left, add_zero, mul_one, mul_zero, sub_zero]
  field_simp
  ring

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The volume of an ellipsoid**: `vol E(H, c) = √(det H) vol B(0, 1)` for symmetric positive
definite `H`. -/
theorem measure_ellipsoid (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hpd : ∀ z ≠ 0, 0 < ⟪H z, z⟫_ℝ)
    (c : E) : μ (ellipsoid H c) =
      ENNReal.ofReal √(LinearMap.det (H : E →ₗ[ℝ] E)) * μ (closedBall 0 1) := by
  have h0 : ∀ z, 0 ≤ ⟪H z, z⟫_ℝ := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | h
    · simp
    · exact (hpd z h).le
  obtain ⟨S, hS, hSH⟩ := exists_isPositive_comp_self_eq
    ((ContinuousLinearMap.isPositive_iff H).2 ⟨hH, h0⟩)
  have hSS : ∀ z, S (S z) = H z := fun z ↦ by rw [← hSH, ContinuousLinearMap.comp_apply]
  have hinner : ∀ z, ⟪z, H z⟫_ℝ = ‖S z‖ ^ 2 := fun z ↦ by
    rw [← hSS, ← real_inner_self_eq_norm_sq]
    exact (hS.isSymmetric z (S z)).symm
  have hsurj : Function.Surjective S := by
    refine (LinearMap.injective_iff_surjective (f := (S : E →ₗ[ℝ] E))).1
      ((injective_iff_map_eq_zero _).2 fun z hz ↦ ?_)
    rw [ContinuousLinearMap.coe_coe] at hz
    by_contra hne
    have := hpd z hne
    rw [real_inner_comm, hinner, hz] at this
    simp at this
  have himage : ellipsoid H c = (c + ·) '' (S '' closedBall 0 1) := by
    ext x
    simp only [mem_ellipsoid, Set.mem_image, mem_closedBall_zero_iff, exists_exists_and_eq_and]
    constructor
    · rintro ⟨z, hz, h⟩
      rw [hinner] at h
      exact ⟨S z, (sq_le_one_iff₀ (norm_nonneg _)).1 h, by rw [hSS, hz, add_sub_cancel]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj w
      exact ⟨z, by rw [hSS, add_sub_cancel_left], by
        rw [hinner]; exact (sq_le_one_iff₀ (norm_nonneg _)).2 hw⟩
  have hdet : LinearMap.det (H : E →ₗ[ℝ] E) = LinearMap.det (S : E →ₗ[ℝ] E) ^ 2 := by
    rw [← hSH, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, sq]
  rw [himage, image_add_left, measure_preimage_add, Measure.addHaar_image_continuousLinearMap, hdet,
    Real.sqrt_sq_eq_abs]

/-- The factor by which the volume of the ellipsoids decreases in dimension `d ≥ 2`,
`((d² / (d² - 1))^d (d - 1) / (d + 1))^(1/2)`. -/
noncomputable def ellipsoidRatio (d : ℕ) : ℝ :=
  √(((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) ^ d * (((d : ℝ) - 1) / (d + 1)))

/-- The factor is nonnegative. -/
theorem ellipsoidRatio_nonneg (d : ℕ) : 0 ≤ ellipsoidRatio d := Real.sqrt_nonneg _

/-- `1 - 1 / (d + 1)² ≥ 0`. -/
theorem one_sub_one_div_sq_nonneg (d : ℕ) : 0 ≤ 1 - 1 / ((d : ℝ) + 1) ^ 2 := by
  rw [sub_nonneg, div_le_one (by positivity)]
  nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- **The bound on the volume factor**, `((d² / (d² - 1))^d (d - 1) / (d + 1))^(1/2) ≤ (1 - 1 / (d +
1)²)^(d/2)` for `d ≥ 2` (the last computation in the proof of [Nesterov, Lemma 3.2.7][Nesterov], by
Bernoulli's inequality). -/
theorem ellipsoidRatio_le {d : ℕ} (hd : 2 ≤ d) :
    ellipsoidRatio d ≤ (1 - 1 / ((d : ℝ) + 1) ^ 2) ^ ((d : ℝ) / 2) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hq := one_sub_one_div_sq_nonneg d
  have hκ := sq_div_sq_sub_one_pos (n := d) (by linarith)
  have hB : ((d : ℝ) - 1) / (d + 1) ≤ (1 + -(2 / (d * (d + 1)))) ^ d := by
    have h3 : 2 / ((d : ℝ) * (d + 1)) ≤ 2 := (div_le_self two_pos.le (by nlinarith))
    refine (le_of_eq ?_).trans (one_add_mul_le_pow (by linarith) d)
    field_simp
    ring
  have h4 : ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) ^ d * (((d : ℝ) - 1) / (d + 1)) ≤
      (1 - 1 / ((d : ℝ) + 1) ^ 2) ^ d := by
    calc _ ≤ ((d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) ^ d * (1 + -(2 / ((d : ℝ) * (d + 1)))) ^ d := by
          gcongr
      _ = (1 - 1 / ((d : ℝ) + 1) ^ 2) ^ d := by
          rw [← mul_pow]
          congr 1
          field_simp
          ring
  calc ellipsoidRatio d ≤ √((1 - 1 / ((d : ℝ) + 1) ^ 2) ^ d) := Real.sqrt_le_sqrt h4
    _ = (1 - 1 / ((d : ℝ) + 1) ^ 2) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq, mul_one_div]

/-- Taking `d`-th roots in a bound on the volume factor: if
`Cᵈ ellipsoidRatio dᵏ ≤ (1 - 1 / (d + 1)²)^(d k / 2)`, then
`C (ellipsoidRatio dᵏ x)^(1/d) ≤ (1 - 1 / (d + 1)²)^(k/2) x^(1/d)`. For `C = 1` the hypothesis is
`ConvexAnalysis.ellipsoidRatio_pow_le`. -/
theorem mul_rpow_ellipsoidRatio_pow_mul_le {d k : ℕ} (hd : 0 < d) {C x : ℝ} (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hk : C ^ d * ellipsoidRatio d ^ k ≤
      ((1 - 1 / ((d : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2)) ^ d) :
    C * (ellipsoidRatio d ^ k * x) ^ (1 / (d : ℝ)) ≤
      (1 - 1 / ((d : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) * x ^ (1 / (d : ℝ)) := by
  have hq := Real.rpow_nonneg (one_sub_one_div_sq_nonneg d) ((k : ℝ) / 2)
  have hρ := pow_nonneg (ellipsoidRatio_nonneg d) k
  rw [one_div]
  calc C * (ellipsoidRatio d ^ k * x) ^ (d : ℝ)⁻¹
      = (C ^ d * ellipsoidRatio d ^ k * x) ^ (d : ℝ)⁻¹ := by
        rw [mul_assoc (C ^ d), Real.mul_rpow (pow_nonneg hC d) (by positivity),
          Real.pow_rpow_inv_natCast hC hd.ne']
    _ ≤ (((1 - 1 / ((d : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2)) ^ d * x) ^ (d : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) hx, Real.pow_rpow_inv_natCast hq hd.ne']

/-- The powers of the volume factor, `ellipsoidRatio dᵏ ≤ (1 - 1 / (d + 1)²)^(d k / 2)`. -/
theorem ellipsoidRatio_pow_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ellipsoidRatio d ^ k ≤ ((1 - 1 / ((d : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2)) ^ d := by
  have hq := one_sub_one_div_sq_nonneg d
  calc _ ≤ ((1 - 1 / ((d : ℝ) + 1) ^ 2) ^ ((d : ℝ) / 2)) ^ k :=
        pow_le_pow_left₀ (ellipsoidRatio_nonneg _) (ellipsoidRatio_le hd) k
    _ = _ := by
        rw [← Real.rpow_mul_natCast hq, ← Real.rpow_mul_natCast hq]
        congr 1
        ring

/-- In the plane, `2² ellipsoidRatio 2ᵏ ≤ (1 - 1 / 9)ᵏ` for `k ≥ 10`, the hypothesis of
`ConvexAnalysis.mul_rpow_ellipsoidRatio_pow_mul_le` with `C = 2`. -/
theorem two_sq_mul_ellipsoidRatio_two_pow_le {k : ℕ} (hk : 10 ≤ k) :
    2 ^ 2 * ellipsoidRatio 2 ^ k ≤
      ((1 - 1 / (((2 : ℕ) : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2)) ^ 2 := by
  have h1 : ellipsoidRatio 2 ^ 2 = 16 / 27 := by
    rw [ellipsoidRatio, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : ((1 - 1 / (((2 : ℕ) : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2)) ^ 2 = (8 / 9 : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    norm_num
  have h3 : (16 : ℝ) ≤ (4 / 3) ^ k :=
    (by norm_num : (16 : ℝ) ≤ (4 / 3) ^ 10).trans (pow_le_pow_right₀ (by norm_num) hk)
  rw [h2]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc (2 ^ 2 * ellipsoidRatio 2 ^ k) ^ 2 = 16 * (16 / 27) ^ k := by
        rw [mul_pow, ← pow_mul (ellipsoidRatio 2), mul_comm k 2, pow_mul (ellipsoidRatio 2), h1]
        norm_num
    _ ≤ (4 / 3) ^ k * (16 / 27) ^ k := by gcongr
    _ = ((8 / 9 : ℝ) ^ k) ^ 2 := by
        rw [← mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num

/-- **The volume of the next ellipsoid** (the second part of [Nesterov, Lemma 3.2.7][Nesterov], as
an equality): in dimension `d ≥ 2`, `vol E(H₊, c₊) = ellipsoidRatio d · vol E(H, c)`; with
`ConvexAnalysis.ellipsoidRatio_le` this is the bound of the book. -/
theorem measure_ellipsoid_ellipsoidShape (hd : 2 ≤ Module.finrank ℝ E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hpd : ∀ z ≠ 0, 0 < ⟪H z, z⟫_ℝ) (hg : g ≠ 0) (c c' : E) :
    μ (ellipsoid (ellipsoidShape (Module.finrank ℝ E) H g) c') =
      ENNReal.ofReal (ellipsoidRatio (Module.finrank ℝ E)) * μ (ellipsoid H c) := by
  have hd' : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
  rw [measure_ellipsoid μ (isSymmetric_ellipsoidShape hH _ g)
    (fun z hz ↦ inner_ellipsoidShape_pos hH hpd hd' g hz), measure_ellipsoid μ hH hpd,
    det_ellipsoidShape hd' (hpd g hg).ne', ← mul_assoc,
    ← ENNReal.ofReal_mul (ellipsoidRatio_nonneg _), ellipsoidRatio, ← Real.sqrt_mul]
  have := sq_div_sq_sub_one_pos hd'
  exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))

/-- `1 - 1 / (n + 1)² ≤ exp (-1 / (n + 1)²)`, to the power `k / 2`. -/
theorem one_sub_one_div_sq_rpow_le_exp (d k : ℕ) :
    (1 - 1 / ((d : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) ≤
      Real.exp (-(k / (2 * ((d : ℝ) + 1) ^ 2))) := by
  have h1 := Real.add_one_le_exp (-(1 / ((d : ℝ) + 1) ^ 2))
  calc _ ≤ Real.exp (-(1 / ((d : ℝ) + 1) ^ 2)) ^ ((k : ℝ) / 2) :=
        Real.rpow_le_rpow (one_sub_one_div_sq_nonneg d) (by linarith) (by positivity)
    _ = _ := by
        rw [← Real.exp_mul]
        congr 1
        field_simp

/-- The volume ratio for `B(xb, ρ) ⊆ Q`: `(vol B(y, R) / vol Q)^(1/n) ≤ R / ρ`. -/
theorem rpow_measureReal_closedBall_div_le {Q : Set E} {R ρ : ℝ}
    (hd : 0 < Module.finrank ℝ E) (hR : 0 ≤ R) (hρ : 0 < ρ) {xb : E} (hρQ : closedBall xb ρ ⊆ Q)
    (hμ' : μ Q ≠ ⊤) (z : E) :
    (μ.real (closedBall z R) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) ≤ R / ρ := by
  have hB : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
  have h1 : ∀ (w : E) {r : ℝ}, 0 ≤ r → μ.real (closedBall w r) =
      r ^ Module.finrank ℝ E * μ.real (closedBall (0 : E) 1) := fun w r hr ↦ by
    rw [measureReal_def, Measure.addHaar_closedBall' μ w hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have h2 : ρ ^ Module.finrank ℝ E * μ.real (closedBall (0 : E) 1) ≤ μ.real Q := by
    rw [← h1 xb hρ.le]
    exact ENNReal.toReal_mono hμ' (measure_mono hρQ)
  have h3 : μ.real (closedBall z R) / μ.real Q ≤ (R / ρ) ^ Module.finrank ℝ E := by
    rw [h1 z hR, div_pow]
    calc _ ≤ R ^ Module.finrank ℝ E * μ.real (closedBall (0 : E) 1) /
          (ρ ^ Module.finrank ℝ E * μ.real (closedBall (0 : E) 1)) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ ((R / ρ) ^ Module.finrank ℝ E) ^ (1 / (Module.finrank ℝ E : ℝ)) :=
        Real.rpow_le_rpow (div_nonneg measureReal_nonneg measureReal_nonneg) h3 (by positivity)
    _ = R / ρ := by rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hd.ne']

end Volume

/-! ### The ellipsoid method -/

/-- A run of the **ellipsoid method** [Nesterov, (3.2.53)][Nesterov] for the minimization of `f` on
`Q ⊆ E` in dimension `n = dim E`: `g k` is a subgradient of `f` at `y k` if `y k ∈ Q` and a nonzero
vector that separates `y k` from `Q` otherwise, and `y (k + 1)`, `H (k + 1)` are the center and the
shape of the next ellipsoid. The method starts from any ellipsoid `E(H 0, y 0)`; the book takes
`H 0 = R² I`. If `g k = 0`, then `y k` minimizes `f`; the formulas divide by `0`, and the run goes
on with `y (k + 1) = y k` by Lean's convention `x / 0 = 0`. -/
structure IsEllipsoidRun (f : E → ℝ) (Q : Set E) (y g : ℕ → E) (H : ℕ → E →L[ℝ] E) : Prop where
  /-- At feasible test points, `g k` is a subgradient. -/
  subgradient : ∀ k, y k ∈ Q → HasSubgradientAt (fun z ↦ (f z : EReal)) (g k) (y k)
  /-- At infeasible test points, `g k ≠ 0`. -/
  ne_zero : ∀ k, y k ∉ Q → g k ≠ 0
  /-- At infeasible test points, `g k` separates `y k` from `Q`. -/
  separates : ∀ k, y k ∉ Q → ∀ x ∈ Q, 0 ≤ ⟪g k, y k - x⟫_ℝ
  /-- The next center. -/
  center : ∀ k, y (k + 1) = ellipsoidCenter (Module.finrank ℝ E) (H k) (g k) (y k)
  /-- The next shape. -/
  shape : ∀ k, H (k + 1) = ellipsoidShape (Module.finrank ℝ E) (H k) (g k)

section Existence

variable [FiniteDimensional ℝ E] {f : E → ℝ} {Q : Set E}

/-- **Runs of the ellipsoid method exist** for convex `f` and nonempty closed convex `Q`, and every
finite beginning of a run (`K` steps with data `y'`, `g'`, `H'`) can be continued; for `K = 0` this
is a run from the arbitrary starting data `y' 0`, `H' 0`. -/
theorem exists_isEllipsoidRun (hf : ConvexOn ℝ univ f) (hQ : Convex ℝ Q) (hQc : IsClosed Q)
    (hQn : Q.Nonempty) {K : ℕ} {y' g' : ℕ → E} {H' : ℕ → E →L[ℝ] E}
    (hsub : ∀ k < K, y' k ∈ Q → HasSubgradientAt (fun z ↦ (f z : EReal)) (g' k) (y' k))
    (hne : ∀ k < K, y' k ∉ Q → g' k ≠ 0)
    (hsep : ∀ k < K, y' k ∉ Q → ∀ x ∈ Q, 0 ≤ ⟪g' k, y' k - x⟫_ℝ)
    (hy' : ∀ k < K, y' (k + 1) = ellipsoidCenter (Module.finrank ℝ E) (H' k) (g' k) (y' k))
    (hH' : ∀ k < K, H' (k + 1) = ellipsoidShape (Module.finrank ℝ E) (H' k) (g' k)) :
    ∃ y g H, IsEllipsoidRun f Q y g H ∧ (∀ k ≤ K, y k = y' k ∧ H k = H' k) ∧
      ∀ k < K, g k = g' k := by
  classical
  have hor : ∀ y, ∃ g : E, (y ∈ Q → HasSubgradientAt (fun z ↦ (f z : EReal)) g y) ∧
      (y ∉ Q → g ≠ 0 ∧ ∀ x ∈ Q, 0 ≤ ⟪g, y - x⟫_ℝ) := fun y ↦ by
    by_cases hy : y ∈ Q
    · obtain ⟨g, hg⟩ := nonempty_subdifferential_of_continuous hf
        (continuousOn_univ.1 (hf.continuousOn isOpen_univ)) y
      exact ⟨g, fun _ ↦ hg, fun h ↦ absurd hy h⟩
    · obtain ⟨g, hg⟩ := exists_ne_zero_forall_inner_sub_nonneg hQn hQc.isComplete hQ hy
      exact ⟨g, fun h ↦ absurd h hy, fun _ ↦ hg⟩
  choose G hG1 hG2 using hor
  set o : ℕ → E → E := fun k y ↦ if k < K then g' k else G y with ho
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  let s : ℕ → E × (E →L[ℝ] E) := fun k ↦ k.rec (y' 0, H' 0)
    fun k p ↦ (ellipsoidCenter d p.2 (o k p.1) p.1, ellipsoidShape d p.2 (o k p.1))
  have hs : ∀ k ≤ K, (s k).1 = y' k ∧ (s k).2 = H' k := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 : o k (s k).1 = g' k := ite_eq_left (by omega)
      refine ⟨?_, ?_⟩
      · change ellipsoidCenter d (s k).2 (o k (s k).1) (s k).1 = _
        rw [h3, h1, h2, hy' k (by omega)]
      · change ellipsoidShape d (s k).2 (o k (s k).1) = _
        rw [h3, h2, hH' k (by omega)]
  refine ⟨fun k ↦ (s k).1, fun k ↦ o k (s k).1, fun k ↦ (s k).2,
    ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k ↦ rfl, fun k ↦ rfl⟩, hs,
    fun k hk ↦ ite_eq_left hk⟩ <;> by_cases hkK : k < K
  · rw [show o k (s k).1 = g' k from ite_eq_left hkK, (hs k hkK.le).1]
    exact hsub k hkK ((hs k hkK.le).1 ▸ hk)
  · rw [show o k (s k).1 = G (s k).1 from ite_eq_right hkK]
    exact hG1 _ hk
  · rw [show o k (s k).1 = g' k from ite_eq_left hkK]
    exact hne k hkK ((hs k hkK.le).1 ▸ hk)
  · rw [show o k (s k).1 = G (s k).1 from ite_eq_right hkK]
    exact (hG2 _ hk).1
  · rw [show o k (s k).1 = g' k from ite_eq_left hkK, (hs k hkK.le).1]
    exact hsep k hkK ((hs k hkK.le).1 ▸ hk)
  · rw [show o k (s k).1 = G (s k).1 from ite_eq_right hkK]
    exact (hG2 _ hk).2

end Existence

namespace IsEllipsoidRun

variable {f : E → ℝ} {Q : Set E} {y g : ℕ → E} {H : ℕ → E →L[ℝ] E} {M D R ρ : ℝ}

/-- **All shapes `H k` are symmetric positive definite** if `H 0` is and the dimension is at least
`2`. -/
theorem isSymmetric_and_pos (h : IsEllipsoidRun f Q y g H) (hd : 2 ≤ Module.finrank ℝ E)
    (hH : (H 0 : E →ₗ[ℝ] E).IsSymmetric) (hpd : ∀ z ≠ 0, 0 < ⟪H 0 z, z⟫_ℝ) (k : ℕ) :
    (H k : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ z ≠ 0, 0 < ⟪H k z, z⟫_ℝ := by
  have hd' : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
  induction k with
  | zero => exact ⟨hH, hpd⟩
  | succ k ih =>
    rw [h.shape k]
    exact ⟨isSymmetric_ellipsoidShape ih.1 _ _,
      fun z hz ↦ inner_ellipsoidShape_pos ih.1 ih.2 hd' _ hz⟩

/-- **The ellipsoid method is a cutting plane scheme** with the sets `A k = E(H k, y k)`
[Nesterov, Section 3.2.8][Nesterov], if the first ellipsoid contains `Q`. -/
theorem isCuttingPlaneRun (h : IsEllipsoidRun f Q y g H) (hd : 2 ≤ Module.finrank ℝ E)
    (hH : (H 0 : E →ₗ[ℝ] E).IsSymmetric) (hpd : ∀ z ≠ 0, 0 < ⟪H 0 z, z⟫_ℝ)
    (hQ : Q ⊆ ellipsoid (H 0) (y 0)) :
    IsCuttingPlaneRun f Q (fun k ↦ ellipsoid (H k) (y k)) y g where
  subset_zero := hQ
  mem k := center_mem_ellipsoid _ _
  subgradient := h.subgradient
  separates := h.separates
  cut k := by
    have hd' : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
    obtain ⟨h1, h2⟩ := h.isSymmetric_and_pos hd hH hpd k
    have h0 : ∀ z, 0 ≤ ⟪H k z, z⟫_ℝ := fun z ↦ by
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · exact (h2 z hz).le
    rw [h.center k, h.shape k]
    rcases eq_or_ne (g k) 0 with hg | hg
    · rw [hg]
      exact (sep_subset _ _).trans (ellipsoid_subset_of_eq_zero hd' h0)
    · exact ellipsoid_inter_subset h1 h0 hd' (h2 _ hg)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- The volume of the `k`-th ellipsoid, as long as no subgradient vanishes. -/
theorem measureReal_ellipsoid (h : IsEllipsoidRun f Q y g H) (hd : 2 ≤ Module.finrank ℝ E)
    (hH : (H 0 : E →ₗ[ℝ] E).IsSymmetric) (hpd : ∀ z ≠ 0, 0 < ⟪H 0 z, z⟫_ℝ) {k : ℕ}
    (hg : ∀ j < k, g j ≠ 0) : μ.real (ellipsoid (H k) (y k)) =
      ellipsoidRatio (Module.finrank ℝ E) ^ k * μ.real (ellipsoid (H 0) (y 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := h.isSymmetric_and_pos hd hH hpd k
    rw [h.shape k, measureReal_def, measure_ellipsoid_ellipsoidShape μ hd h1 h2
      (hg k k.lt_succ_self) (y k), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (ellipsoidRatio_nonneg _), ← measureReal_def,
      ih fun j hj ↦ hg j (hj.trans k.lt_succ_self)]
    ring

/-- The volume ratio in the form in which it enters the rates:
`(vol E_k / vol Q)^(1/n) ≤ (1 - 1 / (n + 1)²)^(k/2) (vol E_0 / vol Q)^(1/n)`. -/
theorem rpow_measureReal_div_le (h : IsEllipsoidRun f Q y g H) (hd : 2 ≤ Module.finrank ℝ E)
    (hH : (H 0 : E →ₗ[ℝ] E).IsSymmetric) (hpd : ∀ z ≠ 0, 0 < ⟪H 0 z, z⟫_ℝ) {k : ℕ}
    (hg : ∀ j < k, g j ≠ 0) :
    (μ.real (ellipsoid (H k) (y k)) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      (1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) *
        (μ.real (ellipsoid (H 0) (y 0)) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  rw [h.measureReal_ellipsoid μ hd hH hpd hg, mul_div_assoc]
  simpa using mul_rpow_ellipsoidRatio_pow_mul_le (d := Module.finrank ℝ E) (k := k)
    (by omega) zero_le_one
    (div_nonneg measureReal_nonneg measureReal_nonneg)
    (by simpa using ellipsoidRatio_pow_le hd k)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A test point with a vanishing subgradient is feasible and minimizes `f`. -/
theorem mem_and_le_of_eq_zero (h : IsEllipsoidRun f Q y g H) {j : ℕ} (hj : g j = 0) (c : E) :
    y j ∈ Q ∧ f (y j) ≤ f c := by
  have hjQ : y j ∈ Q := by
    by_contra hjQ
    exact h.ne_zero j hjQ hj
  have h1 := hasSubgradientAt_coe_iff.1 (h.subgradient j hjQ) c
  rw [hj, inner_zero_right, add_zero] at h1
  exact ⟨hjQ, h1⟩

/-- **The rate of the ellipsoid method** with the exact volume factor: let `Q` be convex with
positive volume, contained in the first ellipsoid `E_0 = E(H 0, y 0)`, `f` convex on `Q`, `c ∈ Q`
and `f w - f c ≤ V` on `Q`. If one of the first `k` test points is feasible, then the best of the
feasible ones satisfies `f (y j) - f c ≤ V (ellipsoidRatio nᵏ vol E_0 / vol Q)^(1/n)`. -/
theorem exists_sub_le_mul_ellipsoidRatio {V : ℝ} (h : IsEllipsoidRun f Q y g H)
    (hd : 2 ≤ Module.finrank ℝ E) (hH : (H 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z ≠ 0, 0 < ⟪H 0 z, z⟫_ℝ) (hQE : Q ⊆ ellipsoid (H 0) (y 0)) (hQ : Convex ℝ Q)
    (hc : c ∈ Q) (hμ : μ Q ≠ 0) (hf : ConvexOn ℝ Q f) (hV : ∀ w ∈ Q, f w - f c ≤ V) {k : ℕ}
    (hk : ∃ j < k, y j ∈ Q) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤ V * (ellipsoidRatio (Module.finrank ℝ E) ^ k *
      (μ.real (ellipsoid (H 0) (y 0)) / μ.real Q)) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  have hr : 0 ≤ μ.real (ellipsoid (H 0) (y 0)) / μ.real Q :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  have hρ := pow_nonneg (ellipsoidRatio_nonneg (Module.finrank ℝ E)) k
  have hV0 : 0 ≤ V := by simpa using hV c hc
  by_cases hg : ∃ j < k, g j = 0
  · obtain ⟨j, hj, hgj⟩ := hg
    obtain ⟨hjQ, h1⟩ := h.mem_and_le_of_eq_zero hgj c
    exact ⟨j, hj, hjQ, (sub_nonpos.2 h1).trans (by positivity)⟩
  push Not at hg
  have hfin : ∀ k, μ (ellipsoid (H k) (y k)) ≠ ⊤ := fun k ↦ by
    obtain ⟨h1, h2⟩ := h.isSymmetric_and_pos hd hH hpd k
    rw [measure_ellipsoid μ h1 h2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  rw [← mul_div_assoc, ← h.measureReal_ellipsoid μ hd hH hpd hg]
  exact (h.isCuttingPlaneRun hd hH hpd hQE).exists_sub_le μ hQ hc hμ
    ((measure_mono hQE).trans_lt (hfin 0).lt_top).ne hf hV hk (hfin k)

/-- The rate under a local Lipschitz condition, with the exact volume factor: under the hypotheses
of `exists_sub_le_mul_ellipsoidRatio` on `Q`, `c` and the test points, let `Q ⊆ B(c, D)` and
`r = (ellipsoidRatio nᵏ vol E_0 / vol Q)^(1/n)`. If `f x - f c ≤ M ‖x - c‖` on `B(c, D r)`, then the
best of the feasible points satisfies `f (y j) - f c ≤ M D r`. -/
theorem exists_sub_le_of_forall_mem_closedBall (h : IsEllipsoidRun f Q y g H)
    (hd : 2 ≤ Module.finrank ℝ E) (hH : (H 0 : E →ₗ[ℝ] E).IsSymmetric)
    (hpd : ∀ z ≠ 0, 0 < ⟪H 0 z, z⟫_ℝ) (hQE : Q ⊆ ellipsoid (H 0) (y 0)) (hQ : Convex ℝ Q)
    (hc : c ∈ Q) (hD : 0 < D) (hQD : Q ⊆ closedBall c D) (hμ : μ Q ≠ 0) (hM0 : 0 ≤ M) {k : ℕ}
    (hM : ∀ x ∈ closedBall c (D * (ellipsoidRatio (Module.finrank ℝ E) ^ k *
      (μ.real (ellipsoid (H 0) (y 0)) / μ.real Q)) ^ (1 / (Module.finrank ℝ E : ℝ))),
      f x - f c ≤ M * ‖x - c‖) (hk : ∃ j < k, y j ∈ Q) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤ M * (D * (ellipsoidRatio (Module.finrank ℝ E) ^ k *
      (μ.real (ellipsoid (H 0) (y 0)) / μ.real Q)) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  have hr : 0 ≤ μ.real (ellipsoid (H 0) (y 0)) / μ.real Q :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  have hρ := pow_nonneg (ellipsoidRatio_nonneg (Module.finrank ℝ E)) k
  by_cases hg : ∃ j < k, g j = 0
  · obtain ⟨j, hj, hgj⟩ := hg
    obtain ⟨hjQ, h1⟩ := h.mem_and_le_of_eq_zero hgj c
    exact ⟨j, hj, hjQ, (sub_nonpos.2 h1).trans (by positivity)⟩
  push Not at hg
  obtain ⟨h1, h2⟩ := h.isSymmetric_and_pos hd hH hpd k
  rw [← mul_div_assoc, ← h.measureReal_ellipsoid μ hd hH hpd hg] at hM ⊢
  exact (h.isCuttingPlaneRun hd hH hpd hQE).exists_sub_le_of_forall_mem_closedBall μ hQ hc hD hQD
    hμ hM0 hM hk (by
      rw [measure_ellipsoid μ h1 h2]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)

/-- **The rate of the ellipsoid method**: under the hypotheses of
`exists_sub_le_mul_ellipsoidRatio`, the best of the feasible points among the first `k` test points,
if there is one, satisfies
`f (y j) - f c ≤ V (1 - 1 / (n + 1)²)^(k/2) (vol E_0 / vol Q)^(1/n)`, where `f w - f c ≤ V` on
`Q`. -/
theorem exists_sub_le {V : ℝ} (h : IsEllipsoidRun f Q y g H) (hd : 2 ≤ Module.finrank ℝ E)
    (hH : (H 0 : E →ₗ[ℝ] E).IsSymmetric) (hpd : ∀ z ≠ 0, 0 < ⟪H 0 z, z⟫_ℝ)
    (hQE : Q ⊆ ellipsoid (H 0) (y 0)) (hQ : Convex ℝ Q) (hc : c ∈ Q) (hμ : μ Q ≠ 0)
    (hf : ConvexOn ℝ Q f) (hV : ∀ w ∈ Q, f w - f c ≤ V) {k : ℕ} (hk : ∃ j < k, y j ∈ Q) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤
      V * ((1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) *
        (μ.real (ellipsoid (H 0) (y 0)) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨j, hj, hjQ, hle⟩ := h.exists_sub_le_mul_ellipsoidRatio μ hd hH hpd hQE hQ hc hμ hf hV hk
  refine ⟨j, hj, hjQ, hle.trans (mul_le_mul_of_nonneg_left ?_ (by simpa using hV c hc))⟩
  simpa using mul_rpow_ellipsoidRatio_pow_mul_le (d := Module.finrank ℝ E) (k := k)
    (by omega) zero_le_one
    (div_nonneg measureReal_nonneg measureReal_nonneg) (by simpa using ellipsoidRatio_pow_le hd k)

/-- If the bound on the volume ratio is below `1`, one of the first `k` test points is feasible. -/
theorem exists_mem_of_rpow_lt_one (h : IsEllipsoidRun f Q y g H) (hd : 2 ≤ Module.finrank ℝ E)
    (hH : (H 0 : E →ₗ[ℝ] E).IsSymmetric) (hpd : ∀ z ≠ 0, 0 < ⟪H 0 z, z⟫_ℝ)
    (hQE : Q ⊆ ellipsoid (H 0) (y 0)) (hμ : μ Q ≠ 0) (hμ' : μ Q ≠ ⊤) {k : ℕ}
    (hk : (1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) *
        (μ.real (ellipsoid (H 0) (y 0)) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) < 1) :
    ∃ j < k, y j ∈ Q := by
  by_contra! hne
  have h1 := h.rpow_measureReal_div_le (k := k) μ hd hH hpd fun j hj ↦ h.ne_zero j (hne j hj)
  have hQ0 : 0 < μ.real Q := ENNReal.toReal_pos hμ hμ'
  have hd' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega)
  have h2 : μ.real (ellipsoid (H k) (y k)) / μ.real Q < 1 := by
    by_contra! h3
    exact (h1.trans_lt hk).not_ge (Real.one_le_rpow h3 (by positivity))
  rw [div_lt_one hQ0] at h2
  obtain ⟨h3, h4⟩ := h.isSymmetric_and_pos hd hH hpd k
  have h5 : μ (ellipsoid (H k) (y k)) < μ Q := (ENNReal.toReal_lt_toReal (by
      rw [measure_ellipsoid μ h3 h4]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) hμ').1 h2
  obtain ⟨j, hj, hjQ⟩ := (h.isCuttingPlaneRun hd hH hpd hQE).exists_mem_of_measure_lt h5
  exact hne j hj hjQ

/-! ### Starting from a ball -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `R² I` is symmetric positive definite for `R > 0`. -/
theorem isSymmetric_and_pos_sq_smul_one (hR : 0 < R) :
    ((R ^ 2 • (1 : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric ∧
      ∀ z ≠ 0, 0 < ⟪(R ^ 2 • (1 : E →L[ℝ] E)) z, z⟫_ℝ := by
  refine ⟨fun u v ↦ by simp [real_inner_smul_left, real_inner_smul_right], fun z hz ↦ ?_⟩
  have := norm_pos_iff.2 hz
  simp only [smul_apply, one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The starting data `H 0 = R² I`, `Q ⊆ B(y 0, R)` of [Nesterov, (3.2.53)][Nesterov] in terms of
the first ellipsoid, and `Q ⊆ B(c, 2 R)` for `c ∈ Q`. -/
theorem of_subset_closedBall (hR : 0 < R) (hH : H 0 = R ^ 2 • 1) (hQR : Q ⊆ closedBall (y 0) R)
    (hc : c ∈ Q) : (H 0 : E →ₗ[ℝ] E).IsSymmetric ∧ (∀ z ≠ 0, 0 < ⟪H 0 z, z⟫_ℝ) ∧
      ellipsoid (H 0) (y 0) = closedBall (y 0) R ∧ Q ⊆ closedBall c (2 * R) := by
  obtain ⟨h1, h2⟩ := isSymmetric_and_pos_sq_smul_one (E := E) hR
  refine ⟨hH ▸ h1, hH ▸ h2, by rw [hH, ellipsoid_sq_smul_one hR], fun x hx ↦ ?_⟩
  calc dist x c ≤ dist x (y 0) + dist c (y 0) := dist_triangle_right _ _ _
    _ ≤ 2 * R := by linarith [mem_closedBall.1 (hQR hx), mem_closedBall.1 (hQR hc)]

/-- **[Nesterov, Theorem 3.2.11][Nesterov], corrected**: let `H 0 = R² I`, let `Q ⊆ B(y 0, R)` be
convex with positive volume, `f` convex on `Q`, `c ∈ Q` (for example a minimizer of `f` on `Q`), and
`f x - f c ≤ M ‖x - c‖` on `Q`, for example `f` `M`-Lipschitz on `Q`. If one of the first `k` test
points is feasible, then the best of the feasible ones satisfies `f (y j) - f c ≤ 2 M R (1 - 1 / (n
+ 1)²)^(k/2) (vol B(y 0, R) / vol Q)^(1/n)`. The book has `M R` in place of `2 M R` and assumes the
Lipschitz condition on `B(c, R)`, which need not contain `Q`; see the module docstring. -/
theorem exists_sub_le_of_subset_closedBall (h : IsEllipsoidRun f Q y g H)
    (hd : 2 ≤ Module.finrank ℝ E) (hR : 0 < R) (hH : H 0 = R ^ 2 • 1)
    (hQR : Q ⊆ closedBall (y 0) R) (hQ : Convex ℝ Q) (hc : c ∈ Q) (hμ : μ Q ≠ 0)
    (hf : ConvexOn ℝ Q f) (hM0 : 0 ≤ M) (hM : ∀ x ∈ Q, f x - f c ≤ M * ‖x - c‖) {k : ℕ}
    (hk : ∃ j < k, y j ∈ Q) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤
      M * (2 * R) * ((1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) *
        (μ.real (closedBall (y 0) R) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨h1, h2, he, hD⟩ := of_subset_closedBall hR hH hQR hc
  rw [← he] at hQR ⊢
  exact h.exists_sub_le μ hd h1 h2 hQR hQ hc hμ hf (fun w hw ↦ (hM w hw).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 (hD hw)) hM0)) hk

/-- **The constant `M R` of [Nesterov, Theorem 3.2.11][Nesterov] is right for large `k`**: under the
hypotheses of `exists_sub_le_of_subset_closedBall`, if
`2ⁿ ellipsoidRatio nᵏ ≤ (1 - 1 / (n + 1)²)^(n k / 2)`, then the best of the feasible points among
the first `k` test points, if there is one, satisfies the bound with `M R` in place of `2 M R`. In
the plane the condition holds for `k ≥ 10` (`ConvexAnalysis.two_sq_mul_ellipsoidRatio_two_pow_le`).
-/
theorem exists_sub_le_of_two_pow_mul_le (h : IsEllipsoidRun f Q y g H)
    (hd : 2 ≤ Module.finrank ℝ E) (hR : 0 < R) (hH : H 0 = R ^ 2 • 1)
    (hQR : Q ⊆ closedBall (y 0) R) (hQ : Convex ℝ Q) (hc : c ∈ Q) (hμ : μ Q ≠ 0)
    (hf : ConvexOn ℝ Q f) (hM0 : 0 ≤ M) (hM : ∀ x ∈ Q, f x - f c ≤ M * ‖x - c‖) {k : ℕ}
    (hk2 : 2 ^ Module.finrank ℝ E * ellipsoidRatio (Module.finrank ℝ E) ^ k ≤
      ((1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2)) ^ Module.finrank ℝ E)
    (hk : ∃ j < k, y j ∈ Q) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤
      M * R * ((1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) *
        (μ.real (closedBall (y 0) R) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨h1, h2, he, hD⟩ := of_subset_closedBall hR hH hQR hc
  rw [← he] at hQR ⊢
  obtain ⟨j, hj, hjQ, hle⟩ := h.exists_sub_le_mul_ellipsoidRatio μ hd h1 h2 hQR hQ hc hμ hf
    (V := M * (2 * R)) (fun w hw ↦ (hM w hw).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 (hD hw)) hM0)) hk
  have h3 := mul_rpow_ellipsoidRatio_pow_mul_le (d := Module.finrank ℝ E) (k := k)
    (by omega) zero_le_two
    (div_nonneg measureReal_nonneg measureReal_nonneg :
      0 ≤ μ.real (ellipsoid (H 0) (y 0)) / μ.real Q) hk2
  refine ⟨j, hj, hjQ, hle.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hM0 hR.le)]

/-- **The Lipschitz condition of [Nesterov, Theorem 3.2.11][Nesterov] suffices once the bound is
small**: let `H 0 = R² I`, let `Q ⊆ B(y 0, R)` be convex with positive volume, `c ∈ Q` and
`f x - f c ≤ M ‖x - c‖` on `B(c, R)`, as in the book. If
`2 (1 - 1 / (n + 1)²)^(k/2) (vol B(y 0, R) / vol Q)^(1/n) ≤ 1` and one of the first `k` test points
is feasible, then the best of the feasible ones satisfies the bound with the constant `2 M R`. -/
theorem exists_sub_le_of_two_mul_le_one (h : IsEllipsoidRun f Q y g H)
    (hd : 2 ≤ Module.finrank ℝ E) (hR : 0 < R) (hH : H 0 = R ^ 2 • 1)
    (hQR : Q ⊆ closedBall (y 0) R) (hQ : Convex ℝ Q) (hc : c ∈ Q) (hμ : μ Q ≠ 0) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ closedBall c R, f x - f c ≤ M * ‖x - c‖) {k : ℕ}
    (hk2 : 2 * ((1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) *
      (μ.real (closedBall (y 0) R) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))) ≤ 1)
    (hk : ∃ j < k, y j ∈ Q) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤
      M * (2 * R) * ((1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) *
        (μ.real (closedBall (y 0) R) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨h1, h2, he, hD⟩ := of_subset_closedBall hR hH hQR hc
  rw [← he] at hQR hk2 ⊢
  have h3 := mul_rpow_ellipsoidRatio_pow_mul_le (d := Module.finrank ℝ E) (k := k) (C := 1)
    (by omega) zero_le_one
    (div_nonneg measureReal_nonneg measureReal_nonneg :
      0 ≤ μ.real (ellipsoid (H 0) (y 0)) / μ.real Q) (by simpa using ellipsoidRatio_pow_le hd k)
  rw [one_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * R)
  obtain ⟨j, hj, hjQ, hle⟩ := h.exists_sub_le_of_forall_mem_closedBall μ hd h1 h2 hQR hQ hc
    (by positivity) hD hμ hM0 (fun x hx ↦ hM x (closedBall_subset_closedBall (h4.trans
      (by nlinarith)) hx)) hk
  exact ⟨j, hj, hjQ, hle.trans (by
    rw [mul_assoc M (2 * R)]; exact mul_le_mul_of_nonneg_left h4 hM0)⟩

/-- **A special case of [Nesterov, Theorem 3.2.11][Nesterov] as printed, for large `k`**: with the
Lipschitz condition on `B(c, R)` and the constant `M R`, the bound holds if `k` satisfies the
condition of `exists_sub_le_of_two_pow_mul_le` and the right-hand side is at most `M R`, that is,
`(1 - 1 / (n + 1)²)^(k/2) (vol B(y 0, R) / vol Q)^(1/n) ≤ 1`. -/
theorem exists_sub_le_of_two_pow_mul_le_of_le_one (h : IsEllipsoidRun f Q y g H)
    (hd : 2 ≤ Module.finrank ℝ E) (hR : 0 < R) (hH : H 0 = R ^ 2 • 1)
    (hQR : Q ⊆ closedBall (y 0) R) (hQ : Convex ℝ Q) (hc : c ∈ Q) (hμ : μ Q ≠ 0) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ closedBall c R, f x - f c ≤ M * ‖x - c‖) {k : ℕ}
    (hk2 : 2 ^ Module.finrank ℝ E * ellipsoidRatio (Module.finrank ℝ E) ^ k ≤
      ((1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2)) ^ Module.finrank ℝ E)
    (hk1 : (1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) *
      (μ.real (closedBall (y 0) R) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ)) ≤ 1)
    (hk : ∃ j < k, y j ∈ Q) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤
      M * R * ((1 - 1 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) ^ ((k : ℝ) / 2) *
        (μ.real (closedBall (y 0) R) / μ.real Q) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨h1, h2, he, hD⟩ := of_subset_closedBall hR hH hQR hc
  rw [← he] at hQR hk1 ⊢
  have h3 := mul_rpow_ellipsoidRatio_pow_mul_le (d := Module.finrank ℝ E) (k := k)
    (by omega) zero_le_two
    (div_nonneg measureReal_nonneg measureReal_nonneg :
      0 ≤ μ.real (ellipsoid (H 0) (y 0)) / μ.real Q) hk2
  have h4 := mul_le_mul_of_nonneg_left h3 hR.le
  rw [← mul_assoc, mul_comm R 2] at h4
  obtain ⟨j, hj, hjQ, hle⟩ := h.exists_sub_le_of_forall_mem_closedBall μ hd h1 h2 hQR hQ hc
    (by positivity) hD hμ hM0 (fun x hx ↦ hM x (closedBall_subset_closedBall (h4.trans
      (mul_le_of_le_one_right hR.le hk1)) hx)) hk
  exact ⟨j, hj, hjQ, hle.trans (by
    rw [mul_assoc M R]; exact mul_le_mul_of_nonneg_left h4 hM0)⟩

/-- **The number of steps to a feasible test point** [Nesterov, Section 3.2.8][Nesterov]: if
`B(xb, ρ) ⊆ Q ⊆ B(y 0, R)`, `H 0 = R² I` and `k > 2 (n + 1)² ln (R / ρ)`, then one of the first `k`
test points lies in `Q` (Nesterov's `i(k) > 0`). -/
theorem exists_mem_of_log_lt (h : IsEllipsoidRun f Q y g H) (hd : 2 ≤ Module.finrank ℝ E)
    (hR : 0 < R) (hH : H 0 = R ^ 2 • 1) (hQR : Q ⊆ closedBall (y 0) R) (hρ : 0 < ρ) {xb : E}
    (hρQ : closedBall xb ρ ⊆ Q) {k : ℕ}
    (hk : 2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2 * Real.log (R / ρ) < k) : ∃ j < k, y j ∈ Q := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨h1, h2⟩ := isSymmetric_and_pos_sq_smul_one (E := E) hR
  have he : ellipsoid (H 0) (y 0) = closedBall (y 0) R := by rw [hH, ellipsoid_sq_smul_one hR]
  have hμ' : μ Q ≠ ⊤ := ((measure_mono hQR).trans_lt measure_closedBall_lt_top).ne
  refine h.exists_mem_of_rpow_lt_one μ hd (hH ▸ h1) (hH ▸ h2) (he ▸ hQR)
    ((measure_closedBall_pos μ xb hρ).trans_le (measure_mono hρQ)).ne' hμ' ?_
  rw [he]
  calc _ ≤ Real.exp (-(k / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2))) * (R / ρ) :=
        mul_le_mul (one_sub_one_div_sq_rpow_le_exp _ k)
          (rpow_measureReal_closedBall_div_le μ (by omega) hR.le hρ hρQ hμ' _)
          (Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _)
          (Real.exp_pos _).le
    _ < 1 := by
        have h3 : Real.log (R / ρ) < k / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        rw [← Real.exp_log (div_pos hR hρ), ← Real.exp_add, Real.exp_lt_one_iff]
        linarith

/-- **The final estimate for the ellipsoid method** [Nesterov, Section 3.2.8][Nesterov], with the
corrected constant: if `B(xb, ρ) ⊆ Q ⊆ B(y 0, R)`, `Q` is convex, `f` convex on `Q`, `H 0 = R² I`,
`c ∈ Q`, `f x - f c ≤ M ‖x - c‖` on `Q` and `k > 2 (n + 1)² ln (R / ρ)`, then some feasible test
point among the first `k` has `f (y j) - f c ≤ (2 M R² / ρ) exp (-k / (2 (n + 1)²))`. -/
theorem exists_sub_le_exp (h : IsEllipsoidRun f Q y g H) (hd : 2 ≤ Module.finrank ℝ E)
    (hR : 0 < R) (hH : H 0 = R ^ 2 • 1) (hQR : Q ⊆ closedBall (y 0) R) (hQ : Convex ℝ Q)
    (hf : ConvexOn ℝ Q f) (hc : c ∈ Q) (hρ : 0 < ρ) {xb : E} (hρQ : closedBall xb ρ ⊆ Q)
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ Q, f x - f c ≤ M * ‖x - c‖) {k : ℕ}
    (hk : 2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2 * Real.log (R / ρ) < k) :
    ∃ j < k, y j ∈ Q ∧ f (y j) - f c ≤
      2 * M * R ^ 2 / ρ * Real.exp (-(k / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2))) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hμ' : μ Q ≠ ⊤ := ((measure_mono hQR).trans_lt measure_closedBall_lt_top).ne
  obtain ⟨j, hj, hjQ, hle⟩ := h.exists_sub_le_of_subset_closedBall μ hd hR hH hQR hQ hc
    ((measure_closedBall_pos μ xb hρ).trans_le (measure_mono hρQ)).ne' hf hM0 hM
    (h.exists_mem_of_log_lt hd hR hH hQR hρ hρQ hk)
  refine ⟨j, hj, hjQ, hle.trans ?_⟩
  calc _ ≤ M * (2 * R) * (Real.exp (-(k / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2))) * (R / ρ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (one_sub_one_div_sq_rpow_le_exp _ k)
          (rpow_measureReal_closedBall_div_le μ (by omega) hR.le hρ hρQ hμ' _)
          (Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _)
          (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

/-- **The complexity of the ellipsoid method** [Nesterov, Section 3.2.8][Nesterov]: under the
hypotheses of `exists_sub_le_exp`, `k > 2 (n + 1)² ln (R / ρ)` steps with
`k ≥ 2 (n + 1)² ln (2 M R² / (ρ ε))` give a feasible test point with `f (y j) ≤ f c + ε`. The second
condition implies the first if `ε < 2 M R`. -/
theorem exists_le_add (h : IsEllipsoidRun f Q y g H) (hd : 2 ≤ Module.finrank ℝ E)
    (hR : 0 < R) (hH : H 0 = R ^ 2 • 1) (hQR : Q ⊆ closedBall (y 0) R) (hQ : Convex ℝ Q)
    (hf : ConvexOn ℝ Q f) (hc : c ∈ Q) (hρ : 0 < ρ) {xb : E} (hρQ : closedBall xb ρ ⊆ Q)
    (hM0 : 0 < M) (hM : ∀ x ∈ Q, f x - f c ≤ M * ‖x - c‖) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2 * Real.log (R / ρ) < k)
    (hkε : 2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2 * Real.log (2 * M * R ^ 2 / (ρ * ε)) ≤ k) :
    ∃ j < k, y j ∈ Q ∧ f (y j) ≤ f c + ε := by
  obtain ⟨j, hj, hjQ, hle⟩ := h.exists_sub_le_exp hd hR hH hQR hQ hf hc hρ hρQ hM0.le hM hk
  refine ⟨j, hj, hjQ, ?_⟩
  have h1 : Real.log (2 * M * R ^ 2 / (ρ * ε)) ≤
      k / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : Real.exp (-(k / (2 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2))) ≤
      (2 * M * R ^ 2 / (ρ * ε))⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 (by positivity : 0 < 2 * M * R ^ 2 / (ρ * ε))), Real.log_inv]
    exact Real.exp_le_exp.2 (neg_le_neg h1)
  have h3 : 2 * M * R ^ 2 / ρ * (2 * M * R ^ 2 / (ρ * ε))⁻¹ = ε := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * M * R ^ 2 / ρ)
  linarith

end IsEllipsoidRun

end ConvexAnalysis
