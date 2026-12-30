/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Sonnet 5.6
-/
import ConvexAnalysis

/-!
# A strongly convex problem: the elastic net

We minimize `F x = ‖A x - b‖² / 2 + ‖x‖² / 2 + 2 (|x₀| + |x₁|)` over `x ∈ ℝ²` with

`A = [1 0; 1 1; 1 2]`, `b = (0, 1, 3)`.

This is least squares with a squared norm penalty (ridge) and an `ℓ¹` penalty (lasso) at once. We
split `F = f + g`: the smooth part `f` is the least squares term plus the ridge term, and `g` is the
`ℓ¹` penalty. The ridge term makes `f` strongly convex, and then the proximal gradient method and
its accelerated form converge linearly, to the values and to the minimizer `(0, 5/6)`.

Norms and inner products are Euclidean, so points live in `EuclideanSpace ℝ (Fin n)`, written
`!₂[a, b]`.
-/

open Set ConvexAnalysis
open scoped InnerProductSpace

namespace Examples.ElasticNet

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### 1. The problem -/

/-- The matrix. -/
def M : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2]

/-- The matrix as a bounded linear map between Euclidean spaces. -/
noncomputable def A : Plane →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

/-- The right-hand side. -/
def b : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 3]

/-- The smooth part: least squares with the ridge term. -/
noncomputable def f (x : Plane) : ℝ := ‖A x - b‖ ^ 2 / 2 + ‖x‖ ^ 2 / 2

/-- The gradient of the smooth part. -/
noncomputable def f' (x : Plane) : Plane := A.adjoint (A x - b) + x

/-- The other part, with values in `EReal`, as the library has it for nonsmooth terms. -/
noncomputable def g (x : Plane) : EReal := ((2 * ∑ i, |x i| : ℝ) : EReal)

/-- The objective. -/
noncomputable def F (x : Plane) : ℝ := f x + 2 * ∑ i, |x i|

/-- The solution. -/
noncomputable def xs : Plane := !₂[0, 5 / 6]

/-! ### 2. The hypotheses

The theorems on the proximal gradient method ask for these facts, one by one:

* `f` is `μ`-strongly convex, here with `μ = 1`;
* `f'` is the gradient of `f`;
* `f'` is `L`-Lipschitz, here with `L = 9`;
* `g` is convex, lower semicontinuous and proper. -/

/-- **`f` is `1`-strongly convex.** Mathlib's `strongConvexOn_iff_convex` says that this means that
`f - ‖·‖² / 2` is convex, and this difference is the least squares term. So the modulus comes from
the ridge term alone, and `A` may be anything. -/
theorem strongConvexOn_f : StrongConvexOn univ 1 f := by
  refine strongConvexOn_iff_convex.2 ?_
  have h : (fun x ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun x ↦ ‖A x - b‖ ^ 2 / 2 := by
    funext x
    rw [f]
    ring
  rw [h]
  exact convexOn_norm_sub_sq_div_two A b

/-- **`f'` is the gradient of `f`.** The library knows the gradient of `‖A x - b‖² / 2`; the ridge
term is the same function for the identity and `b = 0`. -/
theorem hasGradientAt_f (x : Plane) : HasGradientAt f (f' x) x := by
  have h := hasGradientAt_norm_sub_sq_div_two (ContinuousLinearMap.id ℝ Plane) 0 x
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', id_eq, sub_zero] at h
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_norm_sub_sq_div_two A b x)).add h
  rw [f', map_add]
  exact h1

/-- `‖A‖² ≤ 8`: the sum of the squares of the entries bounds it. -/
theorem norm_A_sq_le : ‖A‖ ^ 2 ≤ 8 := by
  refine (norm_toEuclideanLin_sq_le M).trans_eq ?_
  norm_num [M, Fin.sum_univ_succ]

/-- **The gradient is `9`-Lipschitz**: `‖A‖² ≤ 8` from the least squares term and `1` from the
ridge term. -/
theorem lipschitz_f' (x y : Plane) : ‖f' x - f' y‖ ≤ 9 * ‖x - y‖ := by
  have h : f' x - f' y = A.adjoint (A x - b) - A.adjoint (A y - b) + (x - y) := by
    simp only [f']
    abel
  have h1 := (norm_adjoint_apply_sub_sub_le A b x y).trans
    (mul_le_mul_of_nonneg_right norm_A_sq_le (norm_nonneg _))
  rw [h]
  linarith [norm_add_le (A.adjoint (A x - b) - A.adjoint (A y - b)) (x - y)]

/-- `g` is convex. -/
theorem convexFun_g : ConvexFun g := convexFun_coe_iff.2 (convexOn_mul_sum_abs zero_le_two)

/-- `g` is lower semicontinuous, since it is continuous. -/
theorem lowerSemicontinuous_g : LowerSemicontinuous g :=
  (continuous_mul_sum_abs 2).lowerSemicontinuous_coe

/-- `g` is proper: it is finite everywhere. -/
theorem isProper_g : IsProper g := isProper_coe _

/-! ### 3. The minimizer

`x` minimizes `f + g` if and only if `-f' x` is a subgradient of `g` at `x`
(`hasSubgradientAt_neg_iff_isMinOn`). At `(0, 5/6)` the vector `-f'` is `(3/2, 2)`: the entry at the
zero coordinate is at most the weight `2`, and the other one equals it. -/

/-- `-f' xs = (3/2, 2)`. -/
theorem neg_gradient_xs : -f' xs = !₂[3 / 2, 2] := by
  rw [f', A, adjoint_toEuclideanLin_apply]
  ext i
  fin_cases i <;>
    norm_num [M, b, xs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail]

/-- **`(0, 5/6)` minimizes `f + g`.** -/
theorem isMinOn_xs : IsMinOn (fun x ↦ (f x : EReal) + g x) univ xs := by
  have hf : ConvexOn ℝ univ f :=
    strongConvexOn_zero.1 (strongConvexOn_f.mono zero_le_one)
  refine (hasSubgradientAt_neg_iff_isMinOn hf (hasGradientAt_f xs) convexFun_g isProper_g).1 ?_
  rw [neg_gradient_xs]
  refine hasSubgradientAt_mul_sum_abs_iff.2 fun i ↦ ?_
  fin_cases i <;> norm_num [xs]

/-! ### 4. The proximal gradient method

One step is a gradient step for `f` followed by the proximal map of `g`, which is soft
thresholding. With the step size `1 / L = 1 / 9` the threshold is `2 / 9`. -/

/-- One proximal gradient step, in the form of the library. -/
noncomputable def step (z : Plane) : Plane := proxGradStep f' g (1 / 9) z

/-- The step computed: soft thresholding in each coordinate. -/
theorem step_eq (z : Plane) :
    step z = WithLp.toLp 2 fun i ↦ softThreshold (1 / 9 * 2) ((z - (1 / 9 : ℝ) • f' z) i) :=
  proxGradStep_mul_sum_abs (by norm_num) zero_le_two f' z

/-- The iterates of the proximal gradient method, started at `0`. -/
noncomputable def x : ℕ → Plane
  | 0 => 0
  | k + 1 => step (x k)

/-- The start has the value `5` and the solution the value `35 / 12`. -/
theorem values : F 0 = 5 ∧ F xs = 35 / 12 := by
  constructor <;>
    norm_num [F, f, A, b, M, xs, EuclideanSpace.real_norm_sq_eq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.toLpLin_apply]

/-- The squared distance from the start to the solution. -/
theorem norm_sq_xs : ‖(0 : Plane) - xs‖ ^ 2 = 25 / 36 := by
  norm_num [xs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- **The values converge linearly**: each step improves the bound by the factor `1 - μ / L = 8/9`.
The theorem `ista_sub_le_pow_of_strongConvexOn` states the bound for `f` and `g`; the value of `g`
at the iterate is finite, `r`. -/
theorem value_bound (N : ℕ) : F (x (N + 1)) - F xs ≤ 25 / 8 * (8 / 9) ^ (N + 1) := by
  obtain ⟨r, hr, h⟩ := ista_sub_le_pow_of_strongConvexOn (f := f) (f' := f') (L := 9) (g := g)
    (γ := 1 / 9) (μ := 1) strongConvexOn_f zero_le_one hasGradientAt_f lipschitz_f' convexFun_g
    lowerSemicontinuous_g isProper_g (by norm_num) (by norm_num) (x := x) (fun _ ↦ rfl) (xs := xs)
    (s := 2 * ∑ i, |xs i|) rfl isMinOn_xs N
  have h0 : ‖x 0 - xs‖ ^ 2 = 25 / 36 := norm_sq_xs
  rw [h0, show r = 2 * ∑ i, |x (N + 1) i| from (EReal.coe_injective hr).symm] at h
  norm_num only [F] at h ⊢
  linarith

/-- **The iterates converge linearly** to the solution, with the same factor. -/
theorem distance_bound (N : ℕ) : ‖x N - xs‖ ^ 2 ≤ 25 / 36 * (8 / 9) ^ N := by
  have h := ista_norm_sub_sq_le_of_strongConvexOn (f := f) (f' := f') (L := 9) (g := g)
    (γ := 1 / 9) (μ := 1) strongConvexOn_f hasGradientAt_f lipschitz_f' convexFun_g
    lowerSemicontinuous_g isProper_g (by norm_num) (by norm_num) (x := x) (fun _ ↦ rfl)
    isMinOn_xs N
  have h0 : ‖x 0 - xs‖ ^ 2 = 25 / 36 := norm_sq_xs
  rw [h0] at h
  norm_num at h ⊢
  linarith

/-! ### 5. With momentum: V-FISTA

The step starts at a point `y k` beyond `x k`, with the constant momentum
`(1 - √(μ / L)) / (1 + √(μ / L))`, here `1 / 2`. The factor is then `1 - √(μ / L) = 2/3` instead
of `8/9`. -/

/-- The pairs `(x k, y k)` of V-FISTA, started at `0`. -/
noncomputable def vfista : ℕ → Plane × Plane
  | 0 => (0, 0)
  | k + 1 =>
    let z := step (vfista k).2
    (z, z + (1 / 2 : ℝ) • (z - (vfista k).1))

/-- `√(μ / L) = 1 / 3`. -/
theorem sqrt_ratio : √((1 : ℝ) / 9) = 1 / 3 := by
  rw [show (1 : ℝ) / 9 = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The pairs follow the rule of V-FISTA: the step, then the momentum with the factor that the
theorem asks for. -/
theorem vfista_snd (k : ℕ) : (vfista (k + 1)).2 = (vfista (k + 1)).1 +
    ((1 - √((1 : ℝ) / 9)) / (1 + √((1 : ℝ) / 9))) •
      ((vfista (k + 1)).1 - (vfista k).1) := by
  rw [sqrt_ratio, show ((1 : ℝ) - 1 / 3) / (1 + 1 / 3) = 1 / 2 by norm_num]
  rfl

/-- **V-FISTA: the values converge with the factor `2/3`.** -/
theorem vfista_value_bound (k : ℕ) : F (vfista k).1 - F xs ≤ 175 / 72 * (2 / 3) ^ k := by
  obtain ⟨r, hr, h⟩ := vfista_sub_le (f := f) (f' := f') (L := 9) (g := g) (μ := 1)
    (x := fun k ↦ (vfista k).1) (y := fun k ↦ (vfista k).2) strongConvexOn_f hasGradientAt_f
    lipschitz_f' convexFun_g lowerSemicontinuous_g isProper_g one_pos (by norm_num) rfl
    (fun k ↦ by rw [inv_eq_one_div]; rfl) vfista_snd (r₀ := 2 * ∑ i, |(0 : Plane) i|) rfl
    (z := xs) (s := 2 * ∑ i, |xs i|) rfl k
  rw [show r = 2 * ∑ i, |(vfista k).1 i| from (EReal.coe_injective hr).symm, sqrt_ratio] at h
  have h0 : f (vfista 0).1 + 2 * ∑ i, |(0 : Plane) i| = 5 := values.1
  have h1 : f xs + 2 * ∑ i, |xs i| = 35 / 12 := values.2
  have h2 : ‖(vfista 0).1 - xs‖ ^ 2 = 25 / 36 := norm_sq_xs
  rw [h0, h1, h2] at h
  norm_num only [F] at h ⊢
  rw [h1]
  linarith

/-- **V-FISTA: the iterates converge to the solution.** -/
theorem vfista_distance_bound (k : ℕ) : ‖(vfista k).1 - xs‖ ^ 2 ≤ 175 / 36 * (2 / 3) ^ k := by
  have h := vfista_norm_sq_le (f := f) (f' := f') (L := 9) (g := g) (μ := 1)
    (x := fun k ↦ (vfista k).1) (y := fun k ↦ (vfista k).2) strongConvexOn_f hasGradientAt_f
    lipschitz_f' convexFun_g lowerSemicontinuous_g isProper_g one_pos (by norm_num) rfl
    (fun k ↦ by rw [inv_eq_one_div]; rfl) vfista_snd (r₀ := 2 * ∑ i, |(0 : Plane) i|) rfl
    (xs := xs) (s := 2 * ∑ i, |xs i|) rfl isMinOn_xs k
  have h0 : f (vfista 0).1 + 2 * ∑ i, |(0 : Plane) i| = 5 := values.1
  have h1 : f xs + 2 * ∑ i, |xs i| = 35 / 12 := values.2
  have h2 : ‖(vfista 0).1 - xs‖ ^ 2 = 25 / 36 := norm_sq_xs
  rw [h0, h1, h2, sqrt_ratio] at h
  norm_num at h
  linarith

end Examples.ElasticNet
