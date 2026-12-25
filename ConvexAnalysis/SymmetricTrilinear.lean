/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Symmetric trilinear forms are bounded by their values on the diagonal

If a symmetric trilinear form `T` on a real vector space and a symmetric positive semidefinite
bilinear form `B`, with seminorm `‖u‖_B = √(B u u)`, satisfy `|T u u u| ≤ K ‖u‖_B³` for all `u`,
then `|T u v w| ≤ K ‖u‖_B ‖v‖_B ‖w‖_B` for all `u`, `v`, `w`, with the **same constant** `K`. This
is Banach's theorem on symmetric multilinear forms for the degree three. For self-concordant
functions it is [Nesterov, Lemma 5.1.2][Nesterov], stated there without proof; see
`ConvexAnalysis.IsSelfConcordantOn` in `SelfConcordant.lean`.

## Main statements

* `ConvexAnalysis.abs_apply_le_of_abs_apply_self_le`: the case of bilinear forms:
  `|S v v| ≤ K ‖v‖_B²` for all `v` gives `|S v w| ≤ K ‖v‖_B ‖w‖_B`.
* `ConvexAnalysis.abs_trilinear_apply_apply_le`: `|T u v v| ≤ K ‖u‖_B ‖v‖_B²`.
* `ConvexAnalysis.abs_trilinear_le`: **the bound for three arguments**.

## Implementation notes

The core is a statement on binary cubic forms, `ConvexAnalysis.abs_cubic_coeff_le`. For linearly
independent unit vectors `u`, `v` of an inner product plane with angle `3 s`, let `x₀, x₁, x₂` be
the three unit vectors at mutual angles `2π/3` with `x₀` at the angle `2 s` from `u` and `s` from
`v`. Then `T u v v = ∑ wⱼ T xⱼ xⱼ xⱼ` with the weights `wⱼ = (1 + 2 cos (2 s - 2πj/3))² / 9`, which
are nonnegative with sum `1`, so `T u v v` is a convex combination of values on the diagonal. The
degenerate case is reached by adding `ε (x² + y²)` to the quadratic form. A formalization of
Lemma 5.1.2 in ReasBook (`Lemma_5_1_2.lean` in its formalization of Nesterov's book, by C. Li,
S. Shao, Y. Wang, F. Wang, W. Shi, Y. Jiang, Z. Liu and W. Long) also evaluates `T` at three points
of a plane; the interpolation formula with nonnegative weights and the reduction to real numbers
here are different, and no code is taken over.

Mathlib has the polarization identities for linear maps
(`LinearMap.IsSymmetric.inner_map_polarization`) but no bound of a symmetric multilinear form by its
diagonal with constant `1`.

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Lemma 5.1.2.

## Tags

symmetric trilinear form, polarization, Banach's theorem, self-concordant function
-/

@[expose] public section

open Real Filter Topology

namespace ConvexAnalysis

/-! ### Binary cubic forms -/

/-- The interpolation formula behind `ConvexAnalysis.abs_cubic_coeff_le`, for the angle `3 s` with
`C = cos s`, `S = sin s`, `r = √3`. -/
private theorem cubic_interpolation {C S r a b c d : ℝ} (hr : r ^ 2 = 3) :
    (3 * S * C ^ 2 - S ^ 3) ^ 3 * c =
      (3 * C ^ 2 - S ^ 2) ^ 2 / 9 * (S ^ 3 * a + 3 * S ^ 2 * (2 * S * C) * b +
        3 * S * (2 * S * C) ^ 2 * c + (2 * S * C) ^ 3 * d) +
      4 * S ^ 2 * (S + r * C) ^ 2 / 9 * (((r * C - S) / 2) ^ 3 * a +
        3 * ((r * C - S) / 2) ^ 2 * (-(S * C) - r / 2 * (C ^ 2 - S ^ 2)) * b +
        3 * ((r * C - S) / 2) * (-(S * C) - r / 2 * (C ^ 2 - S ^ 2)) ^ 2 * c +
        (-(S * C) - r / 2 * (C ^ 2 - S ^ 2)) ^ 3 * d) +
      4 * S ^ 2 * (S - r * C) ^ 2 / 9 * (((-(r * C) - S) / 2) ^ 3 * a +
        3 * ((-(r * C) - S) / 2) ^ 2 * (-(S * C) + r / 2 * (C ^ 2 - S ^ 2)) * b +
        3 * ((-(r * C) - S) / 2) * (-(S * C) + r / 2 * (C ^ 2 - S ^ 2)) ^ 2 * c +
        (-(S * C) + r / 2 * (C ^ 2 - S ^ 2)) ^ 3 * d) := by
  have h4 : r ^ 4 = 9 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr]; norm_num
  ring_nf
  simp only [hr, h4]
  ring

/-- The three points of `ConvexAnalysis.cubic_interpolation` have length `sin (3 s)`: a form that is
homogeneous of degree six in `(C, S)`. -/
private theorem interpolation_point_sq {C S r : ℝ} (hr : r ^ 2 = 3) (hCS : S ^ 2 + C ^ 2 = 1) :
    ((r * C - S) / 2) ^ 2 + 2 * ((r * C - S) / 2) * (-(S * C) - r / 2 * (C ^ 2 - S ^ 2)) *
      (C ^ 3 - 3 * S ^ 2 * C) + (-(S * C) - r / 2 * (C ^ 2 - S ^ 2)) ^ 2 =
      (3 * S * C ^ 2 - S ^ 3) ^ 2 := by
  have h : ((r * C - S) / 2) ^ 2 * (S ^ 2 + C ^ 2) ^ 2 +
      2 * ((r * C - S) / 2) * (-(S * C) - r / 2 * (C ^ 2 - S ^ 2)) * (C ^ 3 - 3 * S ^ 2 * C) +
      (-(S * C) - r / 2 * (C ^ 2 - S ^ 2)) ^ 2 * (S ^ 2 + C ^ 2) = (3 * S * C ^ 2 - S ^ 3) ^ 2 := by
    ring_nf
    simp only [hr]
    ring
  simpa only [hCS, one_pow, mul_one] using h

/-- **Bound for a binary cubic form**: if `|a x³ + 3 b x² y + 3 c x y² + d y³| ≤ K q³ᐟ²` with the
positive semidefinite form `q = U x² + 2 R x y + V y²`, then `|c| ≤ K √U V`. -/
theorem abs_cubic_coeff_le {U R V K a b c d : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hR : R ^ 2 ≤ U * V)
    (hK : 0 ≤ K) (h : ∀ x y : ℝ, |x ^ 3 * a + 3 * x ^ 2 * y * b + 3 * x * y ^ 2 * c + y ^ 3 * d| ≤
      K * √(x ^ 2 * U + 2 * x * y * R + y ^ 2 * V) ^ 3) :
    |c| ≤ K * √U * V := by
  -- the positive definite case
  have key : ∀ {U V : ℝ}, 0 < U → 0 < V → R ^ 2 < U * V →
      (∀ x y : ℝ, |x ^ 3 * a + 3 * x ^ 2 * y * b + 3 * x * y ^ 2 * c + y ^ 3 * d| ≤
        K * √(x ^ 2 * U + 2 * x * y * R + y ^ 2 * V) ^ 3) → |c| ≤ K * √U * V := by
    intro U V hU hV hR h
    set α := √U with hα
    set β := √V with hβ
    have hα0 : 0 < α := sqrt_pos.2 hU
    have hβ0 : 0 < β := sqrt_pos.2 hV
    have hα2 : α ^ 2 = U := sq_sqrt hU.le
    have hβ2 : β ^ 2 = V := sq_sqrt hV.le
    have hαβ : (R / (α * β)) ^ 2 < 1 := by
      rw [div_pow, mul_pow, hα2, hβ2, div_lt_one (by positivity)]
      exact hR
    obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hαβ)
    set s := arccos (R / (α * β)) / 3 with hs
    have h3s : cos (3 * s) = R / (α * β) := by
      rw [hs, mul_div_cancel₀ _ (by norm_num), cos_arccos h1.le h2.le]
    have hRe : R = α * β * cos (3 * s) := by rw [h3s]; field_simp
    have hsin : 0 < sin (3 * s) := by
      rw [hs, mul_div_cancel₀ _ (by norm_num), sin_arccos]
      exact sqrt_pos.2 (by linarith)
    have hr : √3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
    set C := cos s
    set S := sin s
    have hCS : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq s
    have hsin3 : sin (3 * s) = 3 * S * C ^ 2 - S ^ 3 := by
      rw [sin_three_mul]; linear_combination (-3 * S) * hCS
    have hcos3 : cos (3 * s) = C ^ 3 - 3 * S ^ 2 * C := by
      rw [cos_three_mul]; linear_combination (3 * C) * hCS
    -- the bound at a point with `q (A, B) = sin² (3 s)`
    have hpt : ∀ A B : ℝ, A ^ 2 + 2 * A * B * cos (3 * s) + B ^ 2 = sin (3 * s) ^ 2 →
        |A ^ 3 * (a / α ^ 3) + 3 * A ^ 2 * B * (b / (α ^ 2 * β)) +
          3 * A * B ^ 2 * (c / (α * β ^ 2)) + B ^ 3 * (d / β ^ 3)| ≤ K * sin (3 * s) ^ 3 := by
      intro A B hAB
      have := h (A / α) (B / β)
      rw [show (A / α) ^ 2 * U + 2 * (A / α) * (B / β) * R + (B / β) ^ 2 * V = sin (3 * s) ^ 2 by
        rw [← hAB, hRe, ← hα2, ← hβ2]; field_simp, sqrt_sq hsin.le] at this
      convert this using 2
      field_simp
    have hcoef := cubic_interpolation (C := C) (S := S) (a := a / α ^ 3) (b := b / (α ^ 2 * β))
      (c := c / (α * β ^ 2)) (d := d / β ^ 3) hr
    have p0 := hpt S (2 * S * C) (by
      rw [hcos3, hsin3]
      linear_combination (-(S ^ 2 * (S ^ 2 + 5 * C ^ 2)) - S ^ 2) * hCS)
    have p1 := hpt ((√3 * C - S) / 2) (-(S * C) - √3 / 2 * (C ^ 2 - S ^ 2)) (by
      rw [hcos3, hsin3]
      exact interpolation_point_sq hr hCS)
    have p2 := hpt ((-(√3 * C) - S) / 2) (-(S * C) + √3 / 2 * (C ^ 2 - S ^ 2)) (by
      rw [hcos3, hsin3]
      have := interpolation_point_sq (C := C) (S := S) (r := -√3) (by rw [neg_sq, hr]) hCS
      convert this using 2 <;> ring)
    have hw : (3 * C ^ 2 - S ^ 2) ^ 2 / 9 + 4 * S ^ 2 * (S + √3 * C) ^ 2 / 9 +
        4 * S ^ 2 * (S - √3 * C) ^ 2 / 9 = 1 := by
      have : (3 * C ^ 2 - S ^ 2) ^ 2 / 9 + 4 * S ^ 2 * (S + √3 * C) ^ 2 / 9 +
          4 * S ^ 2 * (S - √3 * C) ^ 2 / 9 = (S ^ 2 + C ^ 2) ^ 2 := by
        linear_combination (8 * S ^ 2 * C ^ 2 / 9) * hr
      rw [this, hCS, one_pow]
    rw [← hsin3] at hcoef
    have hsum : |sin (3 * s) ^ 3 * (c / (α * β ^ 2))| ≤ K * sin (3 * s) ^ 3 := by
      rw [hcoef]
      calc _ ≤ (3 * C ^ 2 - S ^ 2) ^ 2 / 9 * (K * sin (3 * s) ^ 3) +
            4 * S ^ 2 * (S + √3 * C) ^ 2 / 9 * (K * sin (3 * s) ^ 3) +
            4 * S ^ 2 * (S - √3 * C) ^ 2 / 9 * (K * sin (3 * s) ^ 3) := by
            refine (abs_add_three _ _ _).trans ?_
            have hle : ∀ {w z : ℝ}, 0 ≤ w → |z| ≤ K * sin (3 * s) ^ 3 →
                |w * z| ≤ w * (K * sin (3 * s) ^ 3) := fun hw hz ↦ by
              rw [abs_mul, abs_of_nonneg hw]
              exact mul_le_mul_of_nonneg_left hz hw
            exact add_le_add (add_le_add (hle (by positivity) p0) (hle (by positivity) p1))
              (hle (by positivity) p2)
        _ = K * sin (3 * s) ^ 3 := by rw [← add_mul, ← add_mul, hw, one_mul]
    rw [abs_mul, abs_of_pos (by positivity), mul_comm K, mul_le_mul_iff_right₀ (by positivity),
      abs_div, abs_of_pos (by positivity : 0 < α * β ^ 2), div_le_iff₀ (by positivity), hβ2] at hsum
    linarith
  -- the general case, adding `ε (x² + y²)` to the quadratic form
  have hlim : Tendsto (fun ε : ℝ ↦ K * √(U + ε) * (V + ε)) (𝓝[>] 0) (𝓝 (K * √U * V)) := by
    have : Continuous fun ε : ℝ ↦ K * √(U + ε) * (V + ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hUV : R ^ 2 < (U + ε) * (V + ε) := by
    have := mul_nonneg hU hε.le
    have := mul_nonneg hV hε.le
    nlinarith
  refine key (add_pos_of_nonneg_of_pos hU hε) (add_pos_of_nonneg_of_pos hV hε) hUV
    fun x y ↦ (h x y).trans ?_
  gcongr <;> linarith

/-! ### Bilinear and trilinear forms -/

section Forms

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : ℝ}

/-- The Cauchy–Schwarz inequality for a symmetric positive semidefinite bilinear form. -/
theorem sq_apply_le_of_nonneg (hB : ∀ u v, B u v = B v u) (hB0 : ∀ u, 0 ≤ B u u) (u v : E) :
    B u v ^ 2 ≤ B u u * B v v := by
  have h : ∀ x : ℝ, 0 ≤ B v v * (x * x) + 2 * B u v * x + B u u := fun x ↦ by
    have := hB0 (u + x • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB v u] at this
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- **Bound of a symmetric bilinear form by its diagonal**: if `|S v v| ≤ K B v v` for all `v`, with
`S` symmetric and `B` symmetric positive semidefinite, then `|S v w| ≤ K √(B v v) √(B w w)`. -/
theorem abs_apply_le_of_abs_apply_self_le {S : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hS : ∀ u v, S u v = S v u)
    (hB : ∀ u v, B u v = B v u) (hB0 : ∀ u, 0 ≤ B u u) (hK : 0 ≤ K)
    (h : ∀ v, |S v v| ≤ K * B v v) (v w : E) : |S v w| ≤ K * √(B v v) * √(B w w) := by
  -- the bound by the sum of squares, for all multiples of `v`
  have h1 : ∀ v w, |S v w| ≤ K * ((B v v + B w w) / 2) := fun v w ↦ by
    have e1 := abs_le.1 (h (v + w))
    have e2 := abs_le.1 (h (v - w))
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hS w v, hB w v]
      at e1 e2
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have h2 : ∀ ε : ℝ, 0 < ε → |S v w| ≤ K * (√(B v v + ε) * √(B w w + ε)) := fun ε hε ↦ by
    have a0 : 0 < √(B v v + ε) := sqrt_pos.2 (add_pos_of_nonneg_of_pos (hB0 v) hε)
    have b0 : 0 < √(B w w + ε) := sqrt_pos.2 (add_pos_of_nonneg_of_pos (hB0 w) hε)
    have a2 : √(B v v + ε) ^ 2 = B v v + ε := sq_sqrt (add_nonneg (hB0 v) hε.le)
    have b2 : √(B w w + ε) ^ 2 = B w w + ε := sq_sqrt (add_nonneg (hB0 w) hε.le)
    set a := √(B v v + ε)
    set b := √(B w w + ε)
    have := h1 (a⁻¹ • v) (b⁻¹ • w)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos a0,
      abs_of_pos b0] at this
    have h3 : (a⁻¹ * (a⁻¹ * B v v) + b⁻¹ * (b⁻¹ * B w w)) / 2 ≤ 1 := by
      have e1 : a⁻¹ * (a⁻¹ * B v v) ≤ 1 := by
        rw [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity)]; nlinarith
      have e2 : b⁻¹ * (b⁻¹ * B w w) ≤ 1 := by
        rw [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity)]; nlinarith
      linarith
    have h4 := this.trans (mul_le_mul_of_nonneg_left h3 hK)
    rw [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity)] at h4
    linarith
  have hlim : Tendsto (fun ε : ℝ ↦ K * (√(B v v + ε) * √(B w w + ε))) (𝓝[>] 0)
      (𝓝 (K * (√(B v v) * √(B w w)))) := by
    have : Continuous fun ε : ℝ ↦ K * (√(B v v + ε) * √(B w w + ε)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_assoc]
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono h2)

variable {T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- **Bound of a symmetric trilinear form by its diagonal, two equal arguments**: if
`|T u u u| ≤ K (B u u)^(3/2)` for all `u`, with `T` symmetric and `B` symmetric positive
semidefinite, then `|T u v v| ≤ K √(B u u) B v v`. -/
theorem abs_trilinear_apply_apply_le (hT : ∀ u v w, T u v w = T v u w)
    (hT' : ∀ u v w, T u v w = T u w v) (hB : ∀ u v, B u v = B v u) (hB0 : ∀ u, 0 ≤ B u u)
    (hK : 0 ≤ K) (h : ∀ u, |T u u u| ≤ K * √(B u u) ^ 3) (u v : E) :
    |T u v v| ≤ K * √(B u u) * B v v := by
  refine abs_cubic_coeff_le (R := B u v) (a := T u u u) (b := T u u v) (d := T v v v) (hB0 u)
    (hB0 v) (sq_apply_le_of_nonneg hB hB0 u v) hK fun x y ↦ ?_
  have := h (x • u + y • v)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB v u,
    hT v u, hT' u v u, hT' v v u] at this
  convert this using 2
  · ring
  · congr 2; ring

/-- **Bound of a symmetric trilinear form by its diagonal** (Banach's theorem in degree three;
[Nesterov, Lemma 5.1.2][Nesterov] for the third derivative of a self-concordant function): if
`|T u u u| ≤ K (B u u)^(3/2)` for all `u`, with `T` symmetric and `B` symmetric positive
semidefinite, then `|T u v w| ≤ K √(B u u) √(B v v) √(B w w)`. -/
theorem abs_trilinear_le (hT : ∀ u v w, T u v w = T v u w)
    (hT' : ∀ u v w, T u v w = T u w v) (hB : ∀ u v, B u v = B v u) (hB0 : ∀ u, 0 ≤ B u u)
    (hK : 0 ≤ K) (h : ∀ u, |T u u u| ≤ K * √(B u u) ^ 3) (u v w : E) :
    |T u v w| ≤ K * √(B u u) * √(B v v) * √(B w w) :=
  abs_apply_le_of_abs_apply_self_le (hT' u) hB hB0 (by positivity)
    (abs_trilinear_apply_apply_le hT hT' hB hB0 hK h u) v w

end Forms

end ConvexAnalysis
