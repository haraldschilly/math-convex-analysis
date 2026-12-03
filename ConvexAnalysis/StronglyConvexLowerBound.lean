/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ConjugateGradient
public import ConvexAnalysis.EstimateSequences
public import ConvexAnalysis.SmoothLowerBound
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The lower complexity bound for strongly convex optimization

No first-order method whose test points lie in the span of the gradients seen so far can
minimize every `μ`-strongly convex function with an `L`-Lipschitz gradient faster than at the
linear rate `q²ᵏ`, `q = (√Q - 1) / (√Q + 1)`, `Q = L / μ` ([Nesterov, Section 2.1.4][Nesterov]).
Nesterov's bad function lives on `ℝ^∞ = ℓ²`:
`f_{μ,Q} x = μ (Q - 1) / 8 ((x⁽¹⁾)² + ∑ (x⁽ⁱ⁾ - x⁽ⁱ⁺¹⁾)² - 2 x⁽¹⁾) + μ / 2 ‖x‖²`. Its gradient
at a point supported on the first `j` coordinates is supported on the first `j + 1`, so after
`k` gradients a method has reached only `k` coordinates, while the minimizer `(x*)⁽ⁱ⁾ = qⁱ` has
the tail `∑_{i > k} q²ⁱ = q²ᵏ ‖x*‖²`. Here the construction is done in any real Hilbert space
with a linear isometry `R` and a unit vector `e ⊥ range R` (a unilateral shift; on `ℓ²` the right
shift and the first unit vector): coordinates become the Krylov subspaces
`𝒦ₖ(R, e) = span {e, R e, …, Rᵏ⁻¹ e}`, and `f x = (L - μ) / 8 (‖x - R x‖² - 2 ⟪e, x⟫) + μ / 2 ‖x‖²`.
Together with the rate `(1 - √(μ / L))ᵏ` of Nesterov's constant step scheme III
(`ConvexAnalysis.constantStep_sub_le_of_isMinOn`) this shows that the scheme is optimal up to a
constant factor in the number of iterations.

## Main definitions

* `ConvexAnalysis.LowerBound.strongWorstFunction R e μ L`: the function `f` above, and
  `ConvexAnalysis.LowerBound.strongWorstGradient R e μ L` its gradient
  `(L - μ) / 4 (2 x - R x - R† x - e) + μ x`.
* `ConvexAnalysis.LowerBound.strongWorstPoint R e q`: its minimizer `x* = ∑ qⁱ⁺¹ Rⁱ e`.
* `ConvexAnalysis.LowerBound.lpRightShift`: the right shift of `ℓ²(ℕ, ℝ)` as a linear isometry.

## Main statements

* `ConvexAnalysis.LowerBound.strongConvexOn_strongWorstFunction`,
  `ConvexAnalysis.LowerBound.hasGradientAt_strongWorstFunction`,
  `ConvexAnalysis.LowerBound.norm_strongWorstGradient_sub_le`: `f` is `μ`-strongly convex with an
  `L`-Lipschitz gradient for `0 ≤ μ ≤ L` (`μ I ⪯ ∇² f ⪯ L I` in Nesterov).
* `ConvexAnalysis.LowerBound.strongWorstGradient_mem_krylovSubspace`: the gradient maps
  `𝒦ₖ(R, e)` into `𝒦ₖ₊₁(R, e)`; with `ConvexAnalysis.LowerBound.span_le_of_forall_mem` this is
  the Krylov argument of [Nesterov, Lemma 2.1.5][Nesterov].
* `ConvexAnalysis.LowerBound.strongWorstGradient_strongWorstPoint`,
  `ConvexAnalysis.LowerBound.le_norm_sub_strongWorstPoint_sq`: `x*` is a critical point, and
  every `y ∈ 𝒦ₖ(R, e)` has `‖y - x*‖² ≥ q²ᵏ ‖x*‖²`.
* `ConvexAnalysis.LowerBound.exists_le_sub_of_mem_span_of_isometry` and, on `ℓ²`,
  `ConvexAnalysis.LowerBound.exists_le_sub_of_mem_span_lp`: **the lower complexity bound**
  [Nesterov, Theorem 2.1.13][Nesterov]: for `0 < μ < L` and every `x0` there is an infinitely
  differentiable `μ`-strongly convex `f` with an `L`-Lipschitz gradient and a unique minimizer
  `x* ≠ x0` such that every point `y` of `x0 + span {f' (x 0), …, f' (x (k - 1))}`, for test points
  with Assumption 2.1.4, has `‖y - x*‖² ≥ q²ᵏ ‖x0 - x*‖²` (2.1.34) and
  `f y - f* ≥ μ / 2 q²ᵏ ‖x0 - x*‖²` (2.1.35).
* `ConvexAnalysis.LowerBound.exists_le_sub_le_of_constantStep`: on this function the constant step
  scheme III has `μ / 2 q²ᵏ ‖x0 - x*‖² ≤ f (x k) - f* ≤ (1 - √(μ / L))ᵏ (L + μ) / 2 ‖x0 - x*‖²`.

## Implementation notes

* The span condition is that of `SmoothLowerBound.lean`, Assumption 2.1.4 in the form
  `x j - x 0 ∈ span {f' (x 0), …, f' (x (j - 1))}` for `j < k`; the bounds hold for every point of
  `x 0 + span {f' (x 0), …, f' (x (k - 1))}`, not only for `x k`, which covers methods such as the
  accelerated ones whose gradients are taken at auxiliary points
  (`ConvexAnalysis.sub_mem_span_of_accelerated`).
* Nesterov's theorem is stated for `μ > 0`, `Q > 1`, so `μ < L` here; it fixes `x0 = 0` in the
  proof, and here the function is translated to `x0`. Nesterov's `(x*)⁽ᵏ⁾ = qᵏ` solves the
  infinite system (2.1.33); that it is the unique minimizer follows from strong convexity.
* The abstract setting replaces Nesterov's coordinates by an isometry: `R† R = I` and `R† e = 0`
  give the tridiagonal operator `A = (I - R)† (I - R)`, and `x* = q e + q R x*`, `R† x* = q x*`
  make the gradient vanish at `x*` from `(L - μ) / 4 (1 - q)² = μ q`. A linear isometry of a
  finite-dimensional space is surjective, so the abstract theorem needs infinite dimension; a
  finite-dimensional version, which Nesterov calls possible but more complicated, is not
  formalized.
* Mathlib has no lower complexity bounds and no shift operator on `lp` (searched on 2026-12-03
  for lower complexity bound, oracle complexity, unilateral shift, Nesterov, worst function: no
  pull request on these topics). optlib has no lower bounds. ReasBook (tag `v4.30.0`)
  proves the theorem on `ℓ²` (its Theorem 2.14, the first edition's numbering) with an explicit
  operator on `ℓ²`; nothing is adapted from it.

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 2.1.4.

## Tags

lower complexity bound, oracle complexity, first-order method, strongly convex, condition number,
Nesterov, Krylov subspace, unilateral shift, optimal method
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace InnerProduct RealInnerProductSpace ContDiff

namespace ConvexAnalysis

namespace LowerBound

/-! ### Spans that grow by one step per gradient -/

section Span

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The Krylov argument of [Nesterov, Lemma 2.1.5][Nesterov] in general form: if `g` maps
`V j` into `V (j + 1)` for every `j`, `V` is monotone, and the points satisfy
`z j ∈ span {g (z 0), …, g (z (j - 1))}` for `j < k`, then
`span {g (z 0), …, g (z (k - 1))} ⊆ V k`. -/
theorem span_le_of_forall_mem {V : ℕ → Submodule ℝ H} (hV : Monotone V) {g : H → H}
    (hg : ∀ j u, u ∈ V j → g u ∈ V (j + 1)) {z : ℕ → H} :
    ∀ {k : ℕ}, (∀ j < k, z j ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ g (z i))) →
      Submodule.span ℝ (Set.range fun i : Fin k ↦ g (z i)) ≤ V k
  | 0, _ => by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact i.elim0
  | k + 1, hz => by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have ih := span_le_of_forall_mem hV hg (k := k) fun j hj ↦ hz j (by omega)
    have hi : z i ∈ V k := ih (Submodule.span_mono
      (by rintro _ ⟨j, rfl⟩; exact ⟨⟨j, by omega⟩, rfl⟩) (hz i i.isLt))
    exact hg k _ hi

end Span

/-! ### The worst function for a shift -/

section Shift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (R : H →ₗᵢ[ℝ] H) {e : H}

/-- The adjoint of a linear isometry `R` is a left inverse: `R† (R x) = x`. -/
theorem adjoint_isometry_apply (x : H) : ((R.toContinuousLinearMap)†) (R x) = x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact R.inner_map_map x y

/-- `R† e = 0` for `e` orthogonal to the range of `R`. -/
theorem adjoint_isometry_apply_eq_zero (he : ∀ y, ⟪e, R y⟫ = 0) :
    ((R.toContinuousLinearMap)†) e = 0 := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  exact he y

omit [CompleteSpace H] in
/-- The powers of a linear isometry are isometries. -/
theorem norm_isometry_pow_apply (i : ℕ) (w : H) : ‖(R.toLinearMap ^ i) w‖ = ‖w‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (R.norm_map _).trans ih

omit [CompleteSpace H] in
/-- The powers of a linear isometry preserve the inner product. -/
theorem inner_isometry_pow_apply (i : ℕ) (a b : H) :
    ⟪(R.toLinearMap ^ i) a, (R.toLinearMap ^ i) b⟫ = ⟪a, b⟫ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact (R.inner_map_map _ _).trans ih

/-- **Nesterov's worst strongly convex function** ([Nesterov, Section 2.1.4][Nesterov]) for a
linear isometry `R` (the right shift of `ℓ²`) and a vector `e` (the first unit vector):
`f x = (L - μ) / 8 (‖x - R x‖² - 2 ⟪e, x⟫) + μ / 2 ‖x‖²`. On `ℓ²` with the right shift,
`‖x - R x‖² = (x⁽¹⁾)² + ∑ (x⁽ⁱ⁾ - x⁽ⁱ⁺¹⁾)²`, and this is Nesterov's `f_{μ,Q_f}` with
`L = μ Q_f`. -/
noncomputable def strongWorstFunction (e : H) (μ L : ℝ) (x : H) : ℝ :=
  (L - μ) / 8 * (‖x - R x‖ ^ 2 - 2 * ⟪e, x⟫) + μ / 2 * ‖x‖ ^ 2

/-- The gradient of `ConvexAnalysis.LowerBound.strongWorstFunction`:
`(L - μ) / 4 (2 x - R x - R† x - e) + μ x`, Nesterov's `((L - μ) / 4 A + μ I) x - (L - μ) / 4 e₁`
with the tridiagonal `A = (I - R)† (I - R) = 2 I - R - R†`. -/
noncomputable def strongWorstGradient (e : H) (μ L : ℝ) (x : H) : H :=
  ((L - μ) / 4) • ((2 : ℝ) • x - R x - ((R.toContinuousLinearMap)†) x - e) + μ • x

/-- `ConvexAnalysis.LowerBound.strongWorstGradient` is the gradient of
`ConvexAnalysis.LowerBound.strongWorstFunction`. -/
theorem hasGradientAt_strongWorstFunction (e : H) (μ L : ℝ) (x : H) :
    HasGradientAt (strongWorstFunction R e μ L) (strongWorstGradient R e μ L x) x := by
  set T : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - R.toContinuousLinearMap
  have hf : strongWorstFunction R e μ L =
      fun x ↦ (L - μ) / 8 * (‖T x‖ ^ 2 - 2 * innerSL ℝ e x) + μ / 2 * ‖x‖ ^ 2 := by
    ext x
    simp [strongWorstFunction, T]
  rw [hf, hasGradientAt_iff_hasFDerivAt]
  have h := (((T.hasFDerivAt (x := x)).norm_sq.sub
    (((innerSL ℝ e).hasFDerivAt (x := x)).const_mul 2)).const_mul ((L - μ) / 8)).add
    ((hasFDerivAt_id x).norm_sq.const_mul (μ / 2))
  refine h.congr_fderiv ?_
  ext v
  simp only [strongWorstGradient, T, add_apply, smul_apply,
    sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, id, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    LinearIsometry.coe_toContinuousLinearMap, inner_add_left, inner_sub_left, inner_sub_right,
    inner_smul_left, ContinuousLinearMap.adjoint_inner_left, RCLike.conj_to_real, nsmul_eq_mul]
  rw [LinearIsometry.inner_map_map]
  push_cast
  ring

omit [CompleteSpace H] in
/-- `ConvexAnalysis.LowerBound.strongWorstFunction` is infinitely differentiable (a quadratic). -/
theorem contDiff_strongWorstFunction (e : H) (μ L : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (strongWorstFunction R e μ L) := by
  set T : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - R.toContinuousLinearMap
  have hf : strongWorstFunction R e μ L =
      fun x ↦ (L - μ) / 8 * (‖T x‖ ^ 2 - 2 * innerSL ℝ e x) + μ / 2 * ‖x‖ ^ 2 := by
    ext x
    simp [strongWorstFunction, T]
  rw [hf]
  exact (contDiff_const.mul ((T.contDiff.norm_sq ℝ).sub (contDiff_const.mul
    (innerSL ℝ e).contDiff))).add (contDiff_const.mul (contDiff_id.norm_sq ℝ))

omit [CompleteSpace H] in
/-- `ConvexAnalysis.LowerBound.strongWorstFunction` is `μ`-strongly convex for `μ ≤ L`
(`μ I ⪯ ∇² f` in [Nesterov, Section 2.1.4][Nesterov]). -/
theorem strongConvexOn_strongWorstFunction (e : H) {μ L : ℝ} (hμL : μ ≤ L) :
    StrongConvexOn univ μ (strongWorstFunction R e μ L) := by
  rw [strongConvexOn_iff_convex]
  set T : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - R.toContinuousLinearMap
  have hf : (fun x ↦ strongWorstFunction R e μ L x - μ / 2 * ‖x‖ ^ 2) =
      fun x ↦ (L - μ) / 8 * (‖T x‖ ^ 2 + (-2 : ℝ) * innerSL ℝ e x) := by
    ext x
    simp only [strongWorstFunction, T, sub_apply, ContinuousLinearMap.id_apply,
      LinearIsometry.coe_toContinuousLinearMap, innerSL_apply_apply]
    ring
  rw [hf]
  have h1 := ((convexOn_norm (convex_univ (𝕜 := ℝ) (E := H))).pow
    (fun _ _ ↦ norm_nonneg _) 2).comp_linearMap T.toLinearMap
  have h2 : ConvexOn ℝ univ fun x ↦ (-2 : ℝ) * innerSL ℝ e x :=
    (((-2 : ℝ) • (innerSL ℝ e)).toLinearMap).convexOn convex_univ
  have h3 := (h1.add h2).smul (by linarith : 0 ≤ (L - μ) / 8)
  simpa [Function.comp_def] using h3

/-- The gradient of `ConvexAnalysis.LowerBound.strongWorstFunction` is `L`-Lipschitz for
`μ ≤ L` (`∇² f ⪯ L I` in [Nesterov, Section 2.1.4][Nesterov], from `0 ⪯ A ⪯ 4 I`). -/
theorem norm_strongWorstGradient_sub_le (e : H) {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) (x y : H) :
    ‖strongWorstGradient R e μ L x - strongWorstGradient R e μ L y‖ ≤ L * ‖x - y‖ := by
  set A := (R.toContinuousLinearMap)†
  have hA : ‖A (x - y)‖ ≤ ‖x - y‖ := by
    refine (A.le_opNorm _).trans ?_
    rw [show ‖A‖ = ‖R.toContinuousLinearMap‖ from
      LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H))
        R.toContinuousLinearMap]
    exact mul_le_of_le_one_left (norm_nonneg _) R.norm_toContinuousLinearMap_le
  have e1 : strongWorstGradient R e μ L x - strongWorstGradient R e μ L y =
      ((L - μ) / 4) • ((2 : ℝ) • (x - y) - R (x - y) - A (x - y)) + μ • (x - y) := by
    simp only [strongWorstGradient, map_sub, A]
    module
  rw [e1]
  have h2 : ‖(2 : ℝ) • (x - y) - R (x - y) - A (x - y)‖ ≤ 4 * ‖x - y‖ := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le ((2 : ℝ) • (x - y)) (R (x - y))
    rw [norm_smul, R.norm_map, Real.norm_two] at this
    linarith
  calc ‖((L - μ) / 4) • ((2 : ℝ) • (x - y) - R (x - y) - A (x - y)) + μ • (x - y)‖
      ≤ (L - μ) / 4 * (4 * ‖x - y‖) + μ * ‖x - y‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
        · rw [norm_smul, Real.norm_of_nonneg hμ]
    _ = L * ‖x - y‖ := by ring

/-- The Krylov subspaces `𝒦ₖ(R, e) = span {e, R e, …, Rᵏ⁻¹ e}` are Nesterov's `ℝ^{k,∞}`, the points
whose coordinates after the `k`-th vanish. `R†` maps `𝒦ₖ(R, e)` into itself for `e ⊥ range R`. -/
theorem adjoint_isometry_mem_krylovSubspace (he : ∀ y, ⟪e, R y⟫ = 0) {k : ℕ} {u : H}
    (hu : u ∈ krylovSubspace R.toLinearMap e k) :
    ((R.toContinuousLinearMap)†) u ∈ krylovSubspace R.toLinearMap e k := by
  have hle : krylovSubspace R.toLinearMap e k ≤
      (krylovSubspace R.toLinearMap e k).comap ((R.toContinuousLinearMap)†).toLinearMap := by
    rw [krylovSubspace, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    cases i with
    | zero =>
      simp [adjoint_isometry_apply_eq_zero R he]
    | succ i =>
      dsimp only
      rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.coe_coe]
      erw [adjoint_isometry_apply R]
      exact pow_apply_mem_krylovSubspace (by simp only [Set.mem_Iio] at hi; omega)
  exact hle hu

/-- The gradient of the worst function maps `𝒦ₖ(R, e)` into `𝒦ₖ₊₁(R, e)`: Nesterov's
"`∇² f` is tridiagonal and `∇ f (0) = -(L - μ) / 4 e₁`". -/
theorem strongWorstGradient_mem_krylovSubspace (he : ∀ y, ⟪e, R y⟫ = 0) (μ L : ℝ) {k : ℕ}
    {u : H} (hu : u ∈ krylovSubspace R.toLinearMap e k) :
    strongWorstGradient R e μ L u ∈ krylovSubspace R.toLinearMap e (k + 1) := by
  have hmono := krylovSubspace_mono R.toLinearMap e (Nat.le_succ k)
  have h1 : u ∈ krylovSubspace R.toLinearMap e (k + 1) := hmono hu
  have h2 : R u ∈ krylovSubspace R.toLinearMap e (k + 1) := apply_mem_krylovSubspace_succ hu
  have h3 := hmono (adjoint_isometry_mem_krylovSubspace R he hu)
  have h4 : e ∈ krylovSubspace R.toLinearMap e (k + 1) := self_mem_krylovSubspace k.succ_pos
  set K := krylovSubspace R.toLinearMap e (k + 1)
  exact K.add_mem (K.smul_mem _ (K.sub_mem (K.sub_mem (K.sub_mem (K.smul_mem _ h1) h2) h3) h4))
    (K.smul_mem _ h1)

omit [CompleteSpace H] in
/-- Points of `𝒦ₖ(R, e)` are orthogonal to the range of `Rᵏ`, for `e ⊥ range R`. -/
theorem inner_eq_zero_of_mem_krylovSubspace (he : ∀ y, ⟪e, R y⟫ = 0) {k : ℕ} {u : H}
    (hu : u ∈ krylovSubspace R.toLinearMap e k) (w : H) :
    ⟪u, (R.toLinearMap ^ k) w⟫ = 0 := by
  have hle : krylovSubspace R.toLinearMap e k ≤ (ℝ ∙ (R.toLinearMap ^ k) w)ᗮ := by
    rw [krylovSubspace, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_Iio] at hi
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
    dsimp only
    rw [real_inner_comm, show i + j + 1 = i + (j + 1) by ring, pow_add, mul_apply_eq_comp,
      inner_isometry_pow_apply, pow_succ', mul_apply_eq_comp]
    exact he ((R.toLinearMap ^ j) w)
  have := hle hu
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at this

/-- **Nesterov's minimizer** `x* = ∑ qⁱ⁺¹ Rⁱ e` of the worst function, whose coordinates on `ℓ²`
are `(x*)⁽ⁱ⁾ = qⁱ` ([Nesterov, Section 2.1.4][Nesterov]). -/
noncomputable def strongWorstPoint (e : H) (q : ℝ) : H :=
  ∑' i : ℕ, q ^ (i + 1) • (R.toLinearMap ^ i) e

/-- The series `∑ qⁱ⁺¹ Rⁱ e` of `ConvexAnalysis.LowerBound.strongWorstPoint` converges absolutely
for `0 ≤ q < 1`. -/
theorem summable_strongWorstPoint (he1 : ‖e‖ = 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun i : ℕ ↦ q ^ (i + 1) • (R.toLinearMap ^ i) e := by
  refine Summable.of_norm ?_
  simp_rw [norm_smul, norm_isometry_pow_apply, he1, mul_one,
    Real.norm_of_nonneg (pow_nonneg hq0 _)]
  simpa [pow_succ] using (summable_geometric_of_lt_one hq0 hq1).mul_right q

/-- The fixed point equation `x* = q e + q R x*`, which says that the coordinates of `x*` are a
geometric sequence. -/
theorem strongWorstPoint_eq (he1 : ‖e‖ = 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    strongWorstPoint R e q = q • e + q • R (strongWorstPoint R e q) := by
  have hs := summable_strongWorstPoint R he1 hq0 hq1
  have h1 : R (strongWorstPoint R e q) =
      ∑' i : ℕ, R (q ^ (i + 1) • (R.toLinearMap ^ i) e) :=
    R.toContinuousLinearMap.map_tsum hs
  rw [h1, ← tsum_const_smul'']
  conv_lhs => rw [strongWorstPoint, hs.tsum_eq_zero_add]
  simp only [zero_add, pow_one, pow_zero, one_apply_eq_self]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [map_smul, smul_smul, pow_succ' (R.toLinearMap) i, mul_apply_eq_comp,
    LinearIsometry.coe_toLinearMap, ← pow_succ']

variable {R}

/-- `⟪x*, e⟫ = q`: the first coordinate of `x*`. -/
theorem inner_strongWorstPoint (he1 : ‖e‖ = 1) (he : ∀ y, ⟪e, R y⟫ = 0) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) : ⟪strongWorstPoint R e q, e⟫ = q := by
  rw [strongWorstPoint_eq R he1 hq0 hq1, inner_add_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, he1, real_inner_comm, he]
  simp

/-- `R† x* = q x*`. -/
theorem adjoint_strongWorstPoint (he1 : ‖e‖ = 1) (he : ∀ y, ⟪e, R y⟫ = 0) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) :
    ((R.toContinuousLinearMap)†) (strongWorstPoint R e q) = q • strongWorstPoint R e q := by
  conv_lhs => rw [strongWorstPoint_eq R he1 hq0 hq1]
  rw [map_add, map_smul, map_smul, adjoint_isometry_apply_eq_zero R he,
    adjoint_isometry_apply, smul_zero, zero_add]

/-- `x* = p + qᵏ Rᵏ x*` with `p ∈ 𝒦ₖ(R, e)` (the first `k` coordinates and the tail). -/
theorem exists_strongWorstPoint_eq (he1 : ‖e‖ = 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∃ p ∈ krylovSubspace R.toLinearMap e k,
      strongWorstPoint R e q = p + q ^ k • (R.toLinearMap ^ k) (strongWorstPoint R e q) := by
  induction k with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, hpk⟩ := ih
    refine ⟨p + q ^ (k + 1) • (R.toLinearMap ^ k) e,
      (krylovSubspace _ _ _).add_mem (krylovSubspace_mono _ _ (Nat.le_succ k) hp)
        ((krylovSubspace _ _ _).smul_mem _ (pow_apply_mem_krylovSubspace (Nat.lt_succ_self k))),
      ?_⟩
    conv_lhs => rw [hpk]
    conv_lhs => rw [strongWorstPoint_eq R he1 hq0 hq1]
    have hcomm : ∀ w : H, (R.toLinearMap ^ k) (R w) = (R.toLinearMap ^ (k + 1)) w := by
      intro w
      show (R.toLinearMap ^ k) (R.toLinearMap w) = _
      rw [← mul_apply_eq_comp, ← pow_succ]
    rw [map_add, map_smul, map_smul, hcomm, smul_add, smul_smul, smul_smul, ← pow_succ]
    abel

/-- **The tail bound** of the proof of [Nesterov, Theorem 2.1.13][Nesterov]: every point `y` of
`𝒦ₖ(R, e)` (Nesterov's `ℝ^{k,∞}`) has `‖y - x*‖² ≥ q²ᵏ ‖x*‖²`. -/
theorem le_norm_sub_strongWorstPoint_sq (he1 : ‖e‖ = 1) (he : ∀ y, ⟪e, R y⟫ = 0) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ} {y : H} (hy : y ∈ krylovSubspace R.toLinearMap e k) :
    q ^ (2 * k) * ‖strongWorstPoint R e q‖ ^ 2 ≤ ‖y - strongWorstPoint R e q‖ ^ 2 := by
  obtain ⟨p, hp, hpk⟩ := exists_strongWorstPoint_eq (R := R) he1 hq0 hq1 k
  set xs := strongWorstPoint R e q
  have hyp : y - p ∈ krylovSubspace R.toLinearMap e k := Submodule.sub_mem _ hy hp
  have horth : ⟪y - p, q ^ k • (R.toLinearMap ^ k) xs⟫ = 0 := by
    rw [inner_smul_right, inner_eq_zero_of_mem_krylovSubspace R he hyp, mul_zero]
  have e1 : y - xs = (y - p) - q ^ k • (R.toLinearMap ^ k) xs := by
    conv_lhs => rw [hpk]
    abel
  rw [e1, norm_sub_sq_real, horth, norm_smul, norm_isometry_pow_apply,
    Real.norm_of_nonneg (pow_nonneg hq0 k), mul_pow, ← pow_mul, mul_comm k 2]
  nlinarith [sq_nonneg ‖y - p‖]

/-- The ratio `q = (√(L / μ) - 1) / (√(L / μ) + 1)` lies in `(0, 1)` for `0 < μ < L` and satisfies
`(L - μ) / 4 (1 - q)² = μ q`, the equation `q² - 2 (Q + 1) / (Q - 1) q + 1 = 0` of
[Nesterov, Section 2.1.4][Nesterov] with `Q = L / μ`. -/
theorem strongWorstRatio_spec {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    0 < (√(L / μ) - 1) / (√(L / μ) + 1) ∧ (√(L / μ) - 1) / (√(L / μ) + 1) < 1 ∧
      (L - μ) / 4 * (1 - (√(L / μ) - 1) / (√(L / μ) + 1)) ^ 2 =
        μ * ((√(L / μ) - 1) / (√(L / μ) + 1)) := by
  set s := √(L / μ)
  have hs1 : 1 < s := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hμ).2 hμL)
  have hs2 : s ^ 2 = L / μ := Real.sq_sqrt (div_pos (hμ.trans hμL) hμ).le
  have hL : L = μ * s ^ 2 := by rw [hs2]; field_simp
  refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_⟩
  rw [hL]
  field_simp
  ring

/-- The gradient of the worst function vanishes at `x*`, for `(L - μ) / 4 (1 - q)² = μ q` and
`q ≠ 0`: with `R x* = (x* - q e) / q` and `R† x* = q x*`, the gradient is
`(μ - (L - μ) / 4 (1 - q)² / q) x*`. -/
theorem strongWorstGradient_strongWorstPoint (he1 : ‖e‖ = 1) (he : ∀ y, ⟪e, R y⟫ = 0)
    {μ L q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hq : (L - μ) / 4 * (1 - q) ^ 2 = μ * q) :
    strongWorstGradient R e μ L (strongWorstPoint R e q) = 0 := by
  set xs := strongWorstPoint R e q
  have h1 := strongWorstPoint_eq R he1 hq0.le hq1
  have h2 := adjoint_strongWorstPoint he1 he hq0.le hq1
  refine (smul_right_injective H hq0.ne').eq_iff.1 ?_
  rw [smul_zero]
  have e1 : q • strongWorstGradient R e μ L xs = (μ * q - (L - μ) / 4 * (1 - q) ^ 2) • xs := by
    rw [strongWorstGradient, h2]
    linear_combination (norm := module) ((L - μ) / 4) • h1
  rw [e1, hq, sub_self, zero_smul]

end Shift

/-! ### The lower bound -/

section Bound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **The lower complexity bound for strongly convex optimization**
([Nesterov, Theorem 2.1.13][Nesterov]) in a real Hilbert space with a linear isometry `R` and a
unit vector `e ⊥ range R` (a unilateral shift, which exists exactly in infinite dimension; on
`ℓ²` the right shift and the first unit vector, see
`ConvexAnalysis.LowerBound.exists_le_sub_of_mem_span_lp`): for `0 < μ < L` and every `x0` there
are an infinitely differentiable `μ`-strongly convex `f` with an `L`-Lipschitz gradient `f'` and
its unique minimizer `xs ≠ x0` such that for every sequence `x` with `x 0 = x0` and
Assumption 2.1.4 up to `k` (`x j ∈ x 0 + span {f' (x 0), …, f' (x (j - 1))}` for `j < k`), every
point `y` of `x 0 + span {f' (x 0), …, f' (x (k - 1))}`, in particular `y = x k`, has
`‖y - xs‖² ≥ q²ᵏ ‖x0 - xs‖²` and `f y - f xs ≥ μ / 2 q²ᵏ ‖x0 - xs‖²` with
`q = (√Q - 1) / (√Q + 1)`, `Q = L / μ`. The function is
`f x = ConvexAnalysis.LowerBound.strongWorstFunction R e μ L (x - x0)`. -/
theorem exists_le_sub_of_mem_span_of_isometry (R : H →ₗᵢ[ℝ] H) {e : H} (he1 : ‖e‖ = 1)
    (he : ∀ y, ⟪e, R y⟫ = 0) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (x0 : H) :
    ∃ (f : H → ℝ) (f' : H → H) (xs : H),
      ContDiff ℝ ∞ f ∧ StrongConvexOn univ μ f ∧ (∀ x, HasGradientAt f (f' x) x) ∧
      (∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) ∧ IsMinOn f univ xs ∧
      (∀ z, IsMinOn f univ z → z = xs) ∧ xs ≠ x0 ∧
      ∀ (x : ℕ → H) (k : ℕ), x 0 = x0 →
        (∀ j < k, x j - x 0 ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ f' (x i))) →
        ∀ y, y - x 0 ∈ Submodule.span ℝ (Set.range fun i : Fin k ↦ f' (x i)) →
          ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (2 * k) * ‖x0 - xs‖ ^ 2 ≤ ‖y - xs‖ ^ 2 ∧
          μ / 2 * ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (2 * k) * ‖x0 - xs‖ ^ 2 ≤
            f y - f xs := by
  obtain ⟨hq0, hq1, hq⟩ := strongWorstRatio_spec hμ hμL
  set q := (√(L / μ) - 1) / (√(L / μ) + 1)
  set g := strongWorstGradient R e μ L
  set w := strongWorstPoint R e q
  have hg0 : g w = 0 := strongWorstGradient_strongWorstPoint he1 he hq0 hq1 hq
  have hgrad : ∀ x,
      HasGradientAt (fun x ↦ strongWorstFunction R e μ L (x - x0)) (g (x - x0)) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have := (hasGradientAt_strongWorstFunction R e μ L (x - x0)).hasFDerivAt.comp x
      (hasFDerivAt_sub_const (𝕜 := ℝ) x0)
    simpa [Function.comp_def] using this
  have hsc : StrongConvexOn univ μ (fun x ↦ strongWorstFunction R e μ L (x - x0)) := by
    refine strongConvexOn_of_forall_add_inner_add_le (f' := fun x ↦ g (x - x0)) convex_univ
      fun x _ y _ ↦ ?_
    have := StrongConvexOn.add_hasGradientWithinAt_add_le
      (strongConvexOn_strongWorstFunction R e hμL.le) (mem_univ (x - x0)) (mem_univ (y - x0))
      (hasGradientWithinAt_univ.2 (hasGradientAt_strongWorstFunction R e μ L (x - x0)))
    simpa [sub_sub_sub_cancel_right] using this
  -- the gradient inequality at the minimizer `x0 + w`
  have hlow : ∀ y, strongWorstFunction R e μ L (x0 + w - x0) + μ / 2 * ‖y - (x0 + w)‖ ^ 2 ≤
      strongWorstFunction R e μ L (y - x0) := by
    intro y
    have := StrongConvexOn.add_hasGradientWithinAt_add_le hsc (mem_univ (x0 + w)) (mem_univ y)
      (hasGradientWithinAt_univ.2 (hgrad (x0 + w)))
    simpa [hg0] using this
  have hmin : IsMinOn (fun x ↦ strongWorstFunction R e μ L (x - x0)) univ (x0 + w) :=
    fun y _ ↦ by
      have := hlow y
      have : 0 ≤ μ / 2 * ‖y - (x0 + w)‖ ^ 2 := by positivity
      simp only [Set.mem_ofPred_eq]
      linarith
  have hw0 : w ≠ 0 := by
    intro h0
    have := inner_strongWorstPoint (R := R) he1 he hq0.le hq1
    rw [show strongWorstPoint R e q = w from rfl, h0, inner_zero_left] at this
    exact hq0.ne this
  have hnorm : ‖x0 - (x0 + w)‖ = ‖w‖ := by rw [sub_add_cancel_left, norm_neg]
  refine ⟨fun x ↦ strongWorstFunction R e μ L (x - x0), fun x ↦ g (x - x0), x0 + w,
    (contDiff_strongWorstFunction R e μ L).comp (contDiff_id.sub contDiff_const), hsc, hgrad,
    fun x y ↦ ?_, hmin, fun z hz ↦ ?_, fun h ↦ hw0 ?_, fun x k hx0 hx y hy ↦ ?_⟩
  · simpa [sub_sub_sub_cancel_right] using
      norm_strongWorstGradient_sub_le R e hμ.le hμL.le (x - x0) (y - x0)
  · have h1 := hlow z
    have h2 := hz (mem_univ (x0 + w))
    simp only [Set.mem_ofPred_eq] at h2
    have h3 : μ / 2 * ‖z - (x0 + w)‖ ^ 2 ≤ 0 := by linarith
    have h4 : ‖z - (x0 + w)‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖z - (x0 + w)‖ = 0 := by nlinarith [norm_nonneg (z - (x0 + w))]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · simpa using congrArg (· - x0) h
  · subst hx0
    -- the iterates stay in the Krylov subspaces
    have hK : y - x 0 ∈ krylovSubspace R.toLinearMap e k :=
      span_le_of_forall_mem (krylovSubspace_mono R.toLinearMap e)
        (fun j u hu ↦ strongWorstGradient_mem_krylovSubspace R he μ L hu)
        (z := fun j ↦ x j - x 0) hx hy
    have ht := le_norm_sub_strongWorstPoint_sq (R := R) he1 he hq0.le hq1 hK
    rw [show y - x 0 - strongWorstPoint R e q = y - (x 0 + w) by
      rw [show strongWorstPoint R e q = w from rfl]; abel] at ht
    rw [hnorm]
    refine ⟨ht, ?_⟩
    have := hlow y
    have : μ / 2 * (q ^ (2 * k) * ‖w‖ ^ 2) ≤ μ / 2 * ‖y - (x 0 + w)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    simp only
    linarith

/-- **Nesterov's constant step scheme is optimal**: on the worst function of
`ConvexAnalysis.LowerBound.exists_le_sub_of_mem_span_of_isometry`, the constant step scheme III
(2.2.22), `x (k + 1) = y k - f' (y k) / L`, `y (k + 1) = x (k + 1) + β (x (k + 1) - x k)`,
`β = (1 - √(μ / L)) / (1 + √(μ / L))`, `y 0 = x 0 = x0`, has
`μ / 2 q²ᵏ ‖x0 - xs‖² ≤ f (x k) - f xs ≤ (1 - √(μ / L))ᵏ (L + μ) / 2 ‖x0 - xs‖²` with
`q = (√Q - 1) / (√Q + 1)`, `Q = L / μ`. The upper bound is
`ConvexAnalysis.constantStep_sub_le_of_isMinOn` and holds for every such `f`; the lower bound holds
for every method whose output after `k` gradients lies in their span
(`ConvexAnalysis.sub_mem_span_of_accelerated`). Since `q² ≥ 1 - 4 / (√Q + 1)` and
`1 - √(μ / L) = 1 - 1 / √Q`, the numbers of iterations for a given accuracy agree up to a constant
factor and an additive term, the optimality statement of [Nesterov, Section 2.2.1][Nesterov]
(this comparison of iteration numbers is not formalized). -/
theorem exists_le_sub_le_of_constantStep (R : H →ₗᵢ[ℝ] H) {e : H} (he1 : ‖e‖ = 1)
    (he : ∀ y, ⟪e, R y⟫ = 0) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (x0 : H) :
    ∃ (f : H → ℝ) (f' : H → H) (xs : H),
      ContDiff ℝ ∞ f ∧ StrongConvexOn univ μ f ∧ (∀ x, HasGradientAt f (f' x) x) ∧
      (∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) ∧ IsMinOn f univ xs ∧ xs ≠ x0 ∧
      ∀ (x y : ℕ → H), x 0 = x0 → y 0 = x 0 → (∀ k, x (k + 1) = y k - L⁻¹ • f' (y k)) →
        (∀ k, y (k + 1) = x (k + 1) +
          ((1 - √(μ / L)) / (1 + √(μ / L))) • (x (k + 1) - x k)) → ∀ k,
          μ / 2 * ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (2 * k) * ‖x0 - xs‖ ^ 2 ≤
            f (x k) - f xs ∧
          f (x k) - f xs ≤ (1 - √(μ / L)) ^ k * ((L + μ) / 2 * ‖x0 - xs‖ ^ 2) := by
  obtain ⟨f, f', xs, hc, hf, hf', hLf, hmin, -, hne, hlow⟩ :=
    exists_le_sub_of_mem_span_of_isometry R he1 he hμ hμL x0
  refine ⟨f, f', xs, hc, hf, hf', hLf, hmin, hne, fun x y hx0 hy0 hx hy k ↦ ⟨?_, ?_⟩⟩
  · have hs := sub_mem_span_of_accelerated (c := fun _ ↦ L⁻¹) hy0 hx hy
    have h := (hlow y k (hy0.trans hx0) (fun j _ ↦ by rw [hy0]; exact (hs j).2) (x k)
      (by rw [hy0]; exact (hs k).1)).2
    exact h
  · have h := constantStep_sub_le_of_isMinOn hf hf' hLf hμ hμL.le hy0 hx hy hmin k
    rwa [hx0] at h

end Bound

/-! ### The space `ℓ²` -/

section L2

open scoped lp

/-- The right shift of a sequence, `(a 0, a 1, …) ↦ (0, a 0, a 1, …)`. -/
def shiftSeq (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => a i

/-- The right shift of a square-summable sequence is square-summable. -/
theorem memℓp_shiftSeq (x : ℓ²(ℕ, ℝ)) : Memℓp (shiftSeq x) 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  refine memℓp_gen ((summable_nat_add_iff 1).1 ?_)
  simpa [shiftSeq] using (lp.memℓp x).summable hp

/-- The right shift of `ℓ²(ℕ, ℝ)`, a linear map. -/
noncomputable def lpShiftLinear : ℓ²(ℕ, ℝ) →ₗ[ℝ] ℓ²(ℕ, ℝ) where
  toFun x := ⟨shiftSeq x, memℓp_shiftSeq x⟩
  map_add' x y := by
    ext i
    cases i with
    | zero => show (0 : ℝ) = 0 + 0; simp
    | succ n => rfl
  map_smul' c x := by
    ext i
    cases i with
    | zero => show (0 : ℝ) = c • 0; simp
    | succ n => rfl

/-- The first coordinate of a shifted sequence is `0`. -/
theorem lpShiftLinear_apply_zero (x : ℓ²(ℕ, ℝ)) : lpShiftLinear x 0 = 0 := rfl

/-- The shift moves each coordinate one place to the right. -/
theorem lpShiftLinear_apply_succ (x : ℓ²(ℕ, ℝ)) (i : ℕ) : lpShiftLinear x (i + 1) = x i := rfl

/-- The right shift of `ℓ²` preserves the inner product. -/
theorem inner_lpShiftLinear (x y : ℓ²(ℕ, ℝ)) : ⟪lpShiftLinear x, lpShiftLinear y⟫ = ⟪x, y⟫ := by
  have hs := lp.summable_inner (𝕜 := ℝ) (lpShiftLinear x) (lpShiftLinear y)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hs.tsum_eq_zero_add]
  simp only [lpShiftLinear_apply_zero, lpShiftLinear_apply_succ, inner_zero_left, zero_add]

/-- **The right shift of `ℓ²`** `(x⁽⁰⁾, x⁽¹⁾, …) ↦ (0, x⁽⁰⁾, x⁽¹⁾, …)`, a linear isometry whose
range is orthogonal to the first unit vector. -/
noncomputable def lpRightShift : ℓ²(ℕ, ℝ) →ₗᵢ[ℝ] ℓ²(ℕ, ℝ) :=
  lpShiftLinear.isometryOfInner inner_lpShiftLinear

/-- The first unit vector of `ℓ²` has norm `1`. -/
theorem norm_lp_single_zero : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1‖ = 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

/-- The first unit vector of `ℓ²` is orthogonal to the range of the right shift. -/
theorem inner_lp_single_zero_lpRightShift (y : ℓ²(ℕ, ℝ)) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, lpRightShift y⟫ = 0 := by
  rw [lp.inner_single_left]
  simp [lpRightShift, lpShiftLinear_apply_zero]

/-- **The lower complexity bound for strongly convex optimization**
[Nesterov, Theorem 2.1.13][Nesterov] on Nesterov's space `ℝ^∞ = ℓ²`: for `0 < μ < L` and every
`x0 ∈ ℓ²` there are an infinitely differentiable `μ`-strongly convex `f` with an `L`-Lipschitz
gradient `f'` and its unique minimizer `xs ≠ x0` such that every sequence of test points with
Assumption 2.1.4 has `‖x k - xs‖² ≥ q²ᵏ ‖x0 - xs‖²` (2.1.34) and
`f (x k) - f xs ≥ μ / 2 q²ᵏ ‖x0 - xs‖²` (2.1.35), `q = (√Q - 1) / (√Q + 1)`, `Q = L / μ`, and so
does every point `y` of `x 0 + span {f' (x 0), …, f' (x (k - 1))}`. The function is Nesterov's
`f_{μ,Q}` shifted to `x0`. -/
theorem exists_le_sub_of_mem_span_lp {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) (x0 : ℓ²(ℕ, ℝ)) :
    ∃ (f : ℓ²(ℕ, ℝ) → ℝ) (f' : ℓ²(ℕ, ℝ) → ℓ²(ℕ, ℝ)) (xs : ℓ²(ℕ, ℝ)),
      ContDiff ℝ ∞ f ∧ StrongConvexOn univ μ f ∧ (∀ x, HasGradientAt f (f' x) x) ∧
      (∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) ∧ IsMinOn f univ xs ∧
      (∀ z, IsMinOn f univ z → z = xs) ∧ xs ≠ x0 ∧
      ∀ (x : ℕ → ℓ²(ℕ, ℝ)) (k : ℕ), x 0 = x0 →
        (∀ j < k, x j - x 0 ∈ Submodule.span ℝ (Set.range fun i : Fin j ↦ f' (x i))) →
        ∀ y, y - x 0 ∈ Submodule.span ℝ (Set.range fun i : Fin k ↦ f' (x i)) →
          ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (2 * k) * ‖x0 - xs‖ ^ 2 ≤ ‖y - xs‖ ^ 2 ∧
          μ / 2 * ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ (2 * k) * ‖x0 - xs‖ ^ 2 ≤
            f y - f xs :=
  exists_le_sub_of_mem_span_of_isometry lpRightShift norm_lp_single_zero
    inner_lp_single_zero_lpRightShift hμ hμL x0

end L2

end LowerBound

end ConvexAnalysis
