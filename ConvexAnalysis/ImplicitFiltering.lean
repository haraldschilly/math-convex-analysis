/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.CubicNewton
public import ConvexAnalysis.SimplexGradient

/-!
# Finite differences with noise and implicit filtering

Functions `f = h + φ` with a smooth `h` and a noise `φ` of which only a bound is known [NW,
Sections 9.1 and 9.6][NW]: the error of central and forward differences of `f` as approximations of
`∇h`, and the convergence of implicit filtering.

## Main definitions

* `ConvexAnalysis.centralDiffGradient b f ε x`: the central difference gradient for an orthonormal
  basis.

## Main statements

* `ConvexAnalysis.abs_inner_centralDiffGradient_sub_le`,
  `ConvexAnalysis.norm_centralDiffGradient_sub_le`: **the error of central differences with noise**
  ([NW, Lemma 9.1][NW]): `L ε² / 6 + η / ε` in each coordinate, for a Hessian of `h` with the
  Lipschitz constant `L` and `|φ| ≤ η` at the points used.
* `ConvexAnalysis.abs_inner_forwardDiffGradient_sub_le`,
  `ConvexAnalysis.exists_noise_inner_forwardDiffGradient_eq`: for forward differences the bound is
  `L ε / 2 + 2 η / ε`, and the noise term `2 η / ε` is attained.
* `ConvexAnalysis.not_forall_abs_inner_forwardDiffGradient_sub_le`: **the bound `L ε + η / ε` of
  [NW, Exercise 9.13][NW] is false**.
* `ConvexAnalysis.implicitFiltering_tendsto_gradient`,
  `ConvexAnalysis.implicitFiltering_gradient_eq_zero`: **convergence of implicit filtering**
  ([NW, Theorem 9.2][NW]): if `ε k → 0`, the noise is `o(ε k)` and the difference gradients at `x k`
  are at most `ε k` in norm for all large `k`, with an `L`-Lipschitz Hessian of `h` on a set that
  contains the segments used, then `∇h (x k) → 0`, and cluster points of `x k` are
  stationary for `h`.

## Implementation notes

NW define the noise level `η (x; ε)` as the supremum of `|φ|` on the box `‖z - x‖∞ ≤ ε`. Here `η`
is any bound at the points at which `f` is evaluated, so no supremum (which is `0` in Lean for an
unbounded `φ`) is needed; NW's `η` is such a bound if `φ` is bounded on the box. NW assume a
Lipschitz Hessian near the box; the error bound here uses the Hessian only on the segments
`[x - ε eᵢ, x + ε eᵢ]`, and the Lipschitz condition only relative to `x`. NW's constant `L` in
Lemma 9.1 is improved to `L / 6`.

Theorem 9.2 is a statement on every sequence with the stated properties; the proof does not use how
Algorithm 9.6 computes the `x k`. It assumes that the inner loops end with the test on the gradient
for all large `k`; that they do is not proved, here or in NW.

NW's own estimate (8.5) for forward differences with rounding errors has the factor `2` that is
missing in Exercise 9.13.

Mathlib has no finite difference gradients and no implicit filtering, and no open Mathlib PR
proposes them (searched on 2026-12-26 for finite difference gradient, implicit filtering,
derivative-free).

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections 9.1
  ((9.2)–(9.5), Lemma 9.1) and 9.6 (Algorithm 9.6, Theorem 9.2), Exercise 9.13.

## Tags

finite differences, central difference, forward difference, noise, implicit filtering,
derivative-free optimization
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]

/-! ### Central differences -/

/-- The **central difference gradient** `∑ᵢ (f (x + ε eᵢ) - f (x - ε eᵢ)) / (2 ε) • eᵢ` for an
orthonormal basis `e` and `ε ≠ 0` [NW, (9.3)][NW]; for `ε = 0` it is `0` in Lean. -/
noncomputable def centralDiffGradient (b : OrthonormalBasis ι ℝ H) (f : H → ℝ) (ε : ℝ) (x : H) :
    H :=
  ∑ i, ((f (x + ε • b i) - f (x - ε • b i)) / (2 * ε)) • b i

/-- The coordinates of the central difference gradient are the difference quotients. -/
theorem inner_centralDiffGradient (b : OrthonormalBasis ι ℝ H) (f : H → ℝ) (ε : ℝ) (x : H)
    (i : ι) :
    ⟪b i, centralDiffGradient b f ε x⟫_ℝ = (f (x + ε • b i) - f (x - ε • b i)) / (2 * ε) := by
  classical
  simp [centralDiffGradient, inner_sum, inner_smul_right, b.inner_eq_ite]

/-- A vector whose coordinates in an orthonormal basis are at most `C` in absolute value has norm at
most `√n C`. -/
private theorem norm_le_sqrt_card_mul (b : OrthonormalBasis ι ℝ H) {v : H} {C : ℝ}
    (h : ∀ i, |⟪b i, v⟫_ℝ| ≤ C) : ‖v‖ ≤ √(Fintype.card ι) * C := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : ‖v‖ ^ 2 = 0 := by simpa using (b.sum_sq_inner_right v).symm
    simp [pow_eq_zero_iff two_ne_zero |>.1 this]
  have hC : 0 ≤ C := (abs_nonneg _).trans (h i₀)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← b.sum_sq_inner_right v]
  calc ∑ i, ⟪b i, v⟫_ℝ ^ 2 ≤ ∑ _i : ι, C ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2
    _ = _ := by simp

variable [CompleteSpace H] {f h φ : H → ℝ} {g : H → H} {A : H → H →L[ℝ] H} {L : ℝ}

/-- **The error of a central difference** along a unit vector `e`: for `h` with gradient `g` and
Hessian `A` on the segment `[x - ε e, x + ε e]`, `ε > 0`, and `‖A z - A x‖ ≤ L ‖z - x‖` there,
`|(h (x + ε e) - h (x - ε e)) / (2 ε) - ⟪g x, e⟫| ≤ L ε² / 6`. -/
theorem abs_centralDiff_sub_inner_le {x e : H} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ z ∈ segment ℝ (x - ε • e) (x + ε • e), HasGradientAt h (g z) z)
    (hA : ∀ z ∈ segment ℝ (x - ε • e) (x + ε • e), HasFDerivAt g (A z) z)
    (hL : ∀ z ∈ segment ℝ (x - ε • e) (x + ε • e), ‖A z - A x‖ ≤ L * ‖z - x‖) :
    |(h (x + ε • e) - h (x - ε • e)) / (2 * ε) - ⟪g x, e⟫_ℝ| ≤ L / 6 * ε ^ 2 := by
  have hx : x ∈ segment ℝ (x - ε • e) (x + ε • e) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hs1 : segment ℝ x (x + ε • e) ⊆ segment ℝ (x - ε • e) (x + ε • e) :=
    (convex_segment _ _).segment_subset hx (right_mem_segment ℝ _ _)
  have hs2 : segment ℝ x (x + -(ε • e)) ⊆ segment ℝ (x - ε • e) (x + ε • e) := by
    rw [← sub_eq_add_neg]
    exact (convex_segment _ _).segment_subset hx (left_mem_segment ℝ _ _)
  have h1 := abs_sub_sub_le_of_lipschitz_hessian (fun z hz ↦ hg z (hs1 hz))
    (fun z hz ↦ hA z (hs1 hz)) fun z hz ↦ hL z (hs1 hz)
  have h2 := abs_sub_sub_le_of_lipschitz_hessian (fun z hz ↦ hg z (hs2 hz))
    (fun z hz ↦ hA z (hs2 hz)) fun z hz ↦ hL z (hs2 hz)
  rw [map_neg, inner_neg_neg, inner_neg_right, norm_neg, ← sub_eq_add_neg] at h2
  rw [real_inner_smul_right] at h1 h2
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg hε.le] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  have e1 : (h (x + ε • e) - h (x - ε • e)) / (2 * ε) - ⟪g x, e⟫_ℝ =
      (h (x + ε • e) - h (x - ε • e) - 2 * (ε * ⟪g x, e⟫_ℝ)) / (2 * ε) := by
    field_simp
  rw [e1, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- **Central differences of a noisy function**, a sharper form of [NW, Lemma 9.1][NW]: let
`f = h + φ`, where `h` has the gradient `g` and the Hessian `A` on the segment
`[x - ε eᵢ, x + ε eᵢ]`, `ε > 0`. If the Hessian satisfies `‖A z - A x‖ ≤ L ‖z - x‖` on the segment
and the noise satisfies `|φ| ≤ η` at the two points `x ± ε eᵢ`, then the `i`-th coordinate of the
error is at most `L ε² / 6 + η / ε`. NW state the bound `L ε² + η / ε` in the maximum norm, for a
Hessian that is `L`-Lipschitz near the box `‖z - x‖∞ ≤ ε` and `η` the supremum of `|φ|` on this
box. -/
theorem abs_inner_centralDiffGradient_sub_le (b : OrthonormalBasis ι ℝ H)
    (hf : ∀ z, f z = h z + φ z) {x : H} {ε η : ℝ} (hε : 0 < ε) (i : ι)
    (hg : ∀ z ∈ segment ℝ (x - ε • b i) (x + ε • b i), HasGradientAt h (g z) z)
    (hA : ∀ z ∈ segment ℝ (x - ε • b i) (x + ε • b i), HasFDerivAt g (A z) z)
    (hL : ∀ z ∈ segment ℝ (x - ε • b i) (x + ε • b i), ‖A z - A x‖ ≤ L * ‖z - x‖)
    (hφ : |φ (x + ε • b i)| ≤ η) (hφ' : |φ (x - ε • b i)| ≤ η) :
    |⟪b i, centralDiffGradient b f ε x - g x⟫_ℝ| ≤ L / 6 * ε ^ 2 + η / ε := by
  have h1 := abs_centralDiff_sub_inner_le (b.norm_eq_one i) hε hg hA hL
  have h2 : |(φ (x + ε • b i) - φ (x - ε • b i)) / (2 * ε)| ≤ η / ε := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ε), div_le_div_iff₀ (by positivity) hε]
    have := (abs_sub _ _).trans (add_le_add hφ hφ')
    nlinarith
  rw [inner_sub_right, inner_centralDiffGradient, real_inner_comm, hf, hf]
  have e1 : (h (x + ε • b i) + φ (x + ε • b i) - (h (x - ε • b i) + φ (x - ε • b i))) / (2 * ε) -
      ⟪g x, b i⟫_ℝ = ((h (x + ε • b i) - h (x - ε • b i)) / (2 * ε) - ⟪g x, b i⟫_ℝ) +
        (φ (x + ε • b i) - φ (x - ε • b i)) / (2 * ε) := by ring
  rw [e1]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Central differences of a noisy function in the Euclidean norm**: under the hypotheses of
`ConvexAnalysis.abs_inner_centralDiffGradient_sub_le` for all `i`,
`‖centralDiffGradient b f ε x - g x‖ ≤ √n (L ε² / 6 + η / ε)`. -/
theorem norm_centralDiffGradient_sub_le (b : OrthonormalBasis ι ℝ H)
    (hf : ∀ z, f z = h z + φ z) {x : H} {ε η : ℝ} (hε : 0 < ε)
    (hg : ∀ i, ∀ z ∈ segment ℝ (x - ε • b i) (x + ε • b i), HasGradientAt h (g z) z)
    (hA : ∀ i, ∀ z ∈ segment ℝ (x - ε • b i) (x + ε • b i), HasFDerivAt g (A z) z)
    (hL : ∀ i, ∀ z ∈ segment ℝ (x - ε • b i) (x + ε • b i), ‖A z - A x‖ ≤ L * ‖z - x‖)
    (hφ : ∀ i, |φ (x + ε • b i)| ≤ η ∧ |φ (x - ε • b i)| ≤ η) :
    ‖centralDiffGradient b f ε x - g x‖ ≤ √(Fintype.card ι) * (L / 6 * ε ^ 2 + η / ε) :=
  norm_le_sqrt_card_mul b fun i ↦
    abs_inner_centralDiffGradient_sub_le b hf hε i (hg i) (hA i) (hL i) (hφ i).1 (hφ i).2

/-! ### Forward differences -/

/-- **Forward differences of a noisy function**: let `f = h + φ`, where `h` has a gradient `g` on
the segment `[x, x + ε eᵢ]`, `ε > 0`, with `‖g z - g x‖ ≤ L ‖z - x‖` there, and `|φ| ≤ η` at `x`
and at `x + ε eᵢ`. Then the `i`-th coordinate of the error of the forward difference gradient is at
most `L ε / 2 + 2 η / ε`. The segment lies in the box `z ≥ x`, `‖z - x‖∞ ≤ ε` of [NW, Exercise
9.13][NW]. The exercise asks for the bound `L ε + η / ε`, which is false: the noise at both points
counts (`ConvexAnalysis.not_forall_abs_inner_forwardDiffGradient_sub_le`). -/
theorem abs_inner_forwardDiffGradient_sub_le (b : OrthonormalBasis ι ℝ H)
    (hf : ∀ z, f z = h z + φ z) {x : H} {ε η : ℝ} (hε : 0 < ε) (i : ι)
    (hg : ∀ z ∈ segment ℝ x (x + ε • b i),
      HasGradientWithinAt h (g z) (segment ℝ x (x + ε • b i)) z)
    (hL : ∀ z ∈ segment ℝ x (x + ε • b i), ‖g z - g x‖ ≤ L * ‖z - x‖)
    (hφ : |φ (x + ε • b i)| ≤ η) (hφ' : |φ x| ≤ η) :
    |⟪b i, forwardDiffGradient b f ε x - g x⟫_ℝ| ≤ L / 2 * ε + 2 * η / ε := by
  have h1 := abs_sub_sub_inner_le_of_lipschitz (convex_segment _ _) hg hL
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, b.norm_eq_one, mul_one,
    Real.norm_of_nonneg hε.le] at h1
  rw [inner_sub_right, inner_forwardDiffGradient, real_inner_comm, hf, hf]
  have e1 : (h (x + ε • b i) + φ (x + ε • b i) - (h x + φ x)) / ε - ⟪g x, b i⟫_ℝ =
      ((h (x + ε • b i) - h x - ε * ⟪g x, b i⟫_ℝ) + (φ (x + ε • b i) - φ x)) / ε := by
    field_simp
    ring
  rw [e1, abs_div, abs_of_pos hε, div_le_iff₀ hε]
  have e2 : (L / 2 * ε + 2 * η / ε) * ε = L / 2 * ε ^ 2 + (η + η) := by
    field_simp
    ring
  rw [e2]
  exact (abs_add_le _ _).trans (add_le_add h1 ((abs_sub _ _).trans (add_le_add hφ hφ')))

omit [CompleteSpace H] in
/-- **The noise term `2 η / ε` of forward differences is attained**: for every `x` and `ε > 0` there
is a noise `φ` with `|φ z| = 1` for all `z` such that every coordinate of its forward difference
gradient at `x` is `2 / ε`. The noise is `-1` at `x` and `1` elsewhere. -/
theorem exists_noise_inner_forwardDiffGradient_eq (b : OrthonormalBasis ι ℝ H) (x : H) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ : H → ℝ, (∀ z, |φ z| = 1) ∧
      ∀ i, ⟪b i, forwardDiffGradient b φ ε x⟫_ℝ = 2 / ε := by
  classical
  refine ⟨fun z ↦ if z = x then -1 else 1, fun z ↦ ?_, fun i ↦ ?_⟩
  · beta_reduce
    split_ifs <;> simp
  have hne : x + ε • b i ≠ x := by
    simp [hε.ne', b.orthonormal.ne_zero i]
  rw [inner_forwardDiffGradient]
  simp only [hne, ite_true, ite_false]
  norm_num

/-- **The bound of [NW, Exercise 9.13][NW] is false**: in dimension at least `1`, for every point
`x` and every increment `ε > 0`, it is not true that `|(∇_ε f x - ∇h x)ᵢ| ≤ L ε + η / ε` for all
`f = h + φ` with an `L`-Lipschitz gradient of `h`, `|φ| ≤ η`, and all `i`. It fails for `h = 0`,
`L = 0`, `η = 1` and the noise of `ConvexAnalysis.exists_noise_inner_forwardDiffGradient_eq`. Here
the hypotheses hold on the whole space; the exercise asks for them only near a box. -/
theorem not_forall_abs_inner_forwardDiffGradient_sub_le [Nonempty ι] (b : OrthonormalBasis ι ℝ H)
    (x : H) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ (h φ : H → ℝ) (g : H → H) (L η : ℝ), (∀ z, HasGradientAt h (g z) z) →
      (∀ y z, ‖g y - g z‖ ≤ L * ‖y - z‖) → (∀ z, |φ z| ≤ η) →
      ∀ i, |⟪b i, forwardDiffGradient b (fun z ↦ h z + φ z) ε x - g x⟫_ℝ| ≤ L * ε + η / ε := by
  intro H'
  obtain ⟨φ, hφ, hφε⟩ := exists_noise_inner_forwardDiffGradient_eq b x hε
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := H' (fun _ ↦ 0) φ (fun _ ↦ 0) 0 1 (fun z ↦ hasGradientAt_const z 0) (by simp)
    (fun z ↦ (hφ z).le) i
  simp only [zero_add, sub_zero, zero_mul, hφε i] at h1
  rw [abs_of_pos (by positivity), div_le_div_iff_of_pos_right hε] at h1
  norm_num at h1

/-! ### Implicit filtering -/

/-- **Vanishing central differences give vanishing gradients**: let `f = h + φ`, where `h` has the
gradient `g` and an `L`-Lipschitz Hessian `A` on a set `s`. If along a filter the segments
`[x k - ε k eᵢ, x k + ε k eᵢ]` lie in `s`, `ε k → 0` with `ε k > 0`, the noise at the points
`x k ± ε k eᵢ` is at most `η k` in absolute value with `η k / ε k → 0`, and the central difference
gradients of `f` at `x k` with the increments `ε k` tend to `0`, then `g (x k) → 0`. -/
theorem tendsto_gradient_of_tendsto_centralDiffGradient {α : Type*} {l : Filter α}
    (b : OrthonormalBasis ι ℝ H) (hf : ∀ z, f z = h z + φ z) {s : Set H}
    (hg : ∀ z ∈ s, HasGradientAt h (g z) z) (hA : ∀ z ∈ s, HasFDerivAt g (A z) z)
    (hL : ∀ y ∈ s, ∀ z ∈ s, ‖A y - A z‖ ≤ L * ‖y - z‖) {x : α → H} {ε η : α → ℝ}
    (hs : ∀ᶠ k in l, ∀ i, segment ℝ (x k - ε k • b i) (x k + ε k • b i) ⊆ s)
    (hε : ∀ᶠ k in l, 0 < ε k)
    (hε0 : Tendsto ε l (𝓝 0))
    (hφ : ∀ᶠ k in l, ∀ i, |φ (x k + ε k • b i)| ≤ η k ∧ |φ (x k - ε k • b i)| ≤ η k)
    (hη : Tendsto (fun k ↦ η k / ε k) l (𝓝 0))
    (hD : Tendsto (fun k ↦ centralDiffGradient b f (ε k) (x k)) l (𝓝 0)) :
    Tendsto (fun k ↦ g (x k)) l (𝓝 0) := by
  have herr : Tendsto (fun k ↦ centralDiffGradient b f (ε k) (x k) - g (x k)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k ↦
      √(Fintype.card ι) * (L / 6 * ε k ^ 2 + η k / ε k)) ?_ ?_
    · filter_upwards [hs, hε, hφ] with k hsk hk hφk
      refine norm_centralDiffGradient_sub_le b hf hk (fun i z hz ↦ hg z (hsk i hz))
        (fun i z hz ↦ hA z (hsk i hz)) (fun i z hz ↦ hL z (hsk i hz) _ (hsk i ?_)) hφk
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    · simpa using (((hε0.pow 2).const_mul (L / 6)).add hη).const_mul √(Fintype.card ι)
  simpa using hD.sub herr

/-- **Convergence of implicit filtering**, [NW, Theorem 9.2][NW] in the form that its proof gives:
let `f = h + φ`, where `h` has the gradient `g` and an `L`-Lipschitz Hessian `A` on a set `s` that
contains the segments `[x k - ε k eᵢ, x k + ε k eᵢ]` for all large `k`, let `ε k` be positive for
large `k` and tend to `0`, let the noise at the points `x k ± ε k eᵢ` be at most `η k` in absolute
value with `η k / ε k → 0`, and let `‖centralDiffGradient b f (ε k) (x k)‖ ≤ ε k` for all large
`k`, the test that ends the inner loops of [NW, Algorithm 9.6][NW]. Then `g (x k) → 0`. How the
`x k` are computed does not matter. -/
theorem implicitFiltering_tendsto_gradient (b : OrthonormalBasis ι ℝ H)
    (hf : ∀ z, f z = h z + φ z) {s : Set H} (hg : ∀ z ∈ s, HasGradientAt h (g z) z)
    (hA : ∀ z ∈ s, HasFDerivAt g (A z) z) (hL : ∀ y ∈ s, ∀ z ∈ s, ‖A y - A z‖ ≤ L * ‖y - z‖)
    {x : ℕ → H} {ε η : ℕ → ℝ}
    (hs : ∀ᶠ k in atTop, ∀ i, segment ℝ (x k - ε k • b i) (x k + ε k • b i) ⊆ s)
    (hε : ∀ᶠ k in atTop, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ᶠ k in atTop, ∀ i, |φ (x k + ε k • b i)| ≤ η k ∧ |φ (x k - ε k • b i)| ≤ η k)
    (hη : Tendsto (fun k ↦ η k / ε k) atTop (𝓝 0))
    (hD : ∀ᶠ k in atTop, ‖centralDiffGradient b f (ε k) (x k)‖ ≤ ε k) :
    Tendsto (fun k ↦ g (x k)) atTop (𝓝 0) :=
  tendsto_gradient_of_tendsto_centralDiffGradient b hf hg hA hL hs hε hε0 hφ hη
    (squeeze_zero_norm' hD hε0)

/-- **Limit points of implicit filtering are stationary**, the conclusion of [NW, Theorem 9.2][NW]:
under the hypotheses of `ConvexAnalysis.implicitFiltering_tendsto_gradient`, `g z = 0` at every
cluster point `z` of the `x k` at which `g` is continuous, for example at every cluster point in
`s`. -/
theorem implicitFiltering_gradient_eq_zero (b : OrthonormalBasis ι ℝ H)
    (hf : ∀ z, f z = h z + φ z) {s : Set H} (hg : ∀ z ∈ s, HasGradientAt h (g z) z)
    (hA : ∀ z ∈ s, HasFDerivAt g (A z) z) (hL : ∀ y ∈ s, ∀ z ∈ s, ‖A y - A z‖ ≤ L * ‖y - z‖)
    {x : ℕ → H} {ε η : ℕ → ℝ}
    (hs : ∀ᶠ k in atTop, ∀ i, segment ℝ (x k - ε k • b i) (x k + ε k • b i) ⊆ s)
    (hε : ∀ᶠ k in atTop, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ᶠ k in atTop, ∀ i, |φ (x k + ε k • b i)| ≤ η k ∧ |φ (x k - ε k • b i)| ≤ η k)
    (hη : Tendsto (fun k ↦ η k / ε k) atTop (𝓝 0))
    (hD : ∀ᶠ k in atTop, ‖centralDiffGradient b f (ε k) (x k)‖ ≤ ε k) {z : H}
    (hz : MapClusterPt z atTop x) (hgz : ContinuousAt g z) : g z = 0 := by
  have h1 : MapClusterPt (g z) atTop fun k ↦ g (x k) :=
    hz.continuousAt_comp (f := g) hgz
  exact eq_of_nhds_neBot (h1.neBot.mono (inf_le_inf_left _
    (implicitFiltering_tendsto_gradient b hf hg hA hL hs hε hε0 hφ hη hD)))

end ConvexAnalysis
