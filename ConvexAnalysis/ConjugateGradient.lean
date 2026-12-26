/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.LineSearchRates
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# The linear conjugate gradient method

Conjugate direction methods and the conjugate gradient method of Hestenes and Stiefel for a
linear system `A x = b` with a symmetric positive definite `A`, equivalently for the
minimization of `⟪A x, x⟫ / 2 - ⟪b, x⟫` [NW, Section 5.1][NW]: expanding subspace minimization,
the orthogonality, conjugacy and Krylov subspace properties of the conjugate gradient method,
its optimality on Krylov subspaces, finite termination, and the eigenvalue and Chebyshev bounds
on the error in the `A`-norm `‖z‖²_A = ⟪A z, z⟫`.

## Main definitions

* `ConvexAnalysis.krylovSubspace A v k`: the Krylov subspace `span {v, A v, …, A^(k - 1) v}`;
  NW's `K(r₀; k)` ((5.15)) is `krylovSubspace A r₀ (k + 1)`.
* `ConvexAnalysis.IsCGRun A b x r p`: a run of the conjugate gradient method,
  [NW, Algorithm 5.2][NW] with the formulas (5.24).
* `ConvexAnalysis.cgState A b x₀`: the run from `x₀`, defined by recursion
  (`ConvexAnalysis.isCGRun_cgState`).

## Main statements

* `ConvexAnalysis.linearIndependent_of_inner_map_eq_zero`: nonzero conjugate vectors are linearly
  independent [NW, Exercise 5.2][NW].
* `ConvexAnalysis.inner_conjugateDirection_eq_zero`, `ConvexAnalysis.conjugateDirection_isMinOn`:
  **expanding subspace minimization** [NW, Theorem 5.2][NW] for the conjugate direction method
  (5.6), (5.7), in every real inner product space.
* `ConvexAnalysis.conjugateDirection_apply_finrank_eq`: **conjugate direction methods terminate in
  `n` steps** [NW, Theorem 5.1][NW].
* `ConvexAnalysis.IsCGRun.inner_r_r_of_lt`, `ConvexAnalysis.IsCGRun.inner_map_p_p`,
  `ConvexAnalysis.IsCGRun.inner_r_p_of_lt`,
  `ConvexAnalysis.IsCGRun.span_r_eq_krylovSubspace_and_span_p_eq`: **the properties of the
  conjugate gradient method** [NW, Theorem 5.3][NW]: orthogonal residuals (5.16), conjugate
  directions (5.19) and the Krylov subspaces (5.17), (5.18).
* `ConvexAnalysis.IsCGRun.inner_map_p_p_of_pos`, `ConvexAnalysis.IsCGRun.inner_r_r_eq_zero_of_pos`,
  `ConvexAnalysis.IsCGRun.apply_x_succ_of_pos`: the same for an indefinite `A` as long as
  `⟪A (p i), p i⟫ > 0`, and the decrease of the quadratic in one step.
* `ConvexAnalysis.IsCGRun.norm_sub_lt_of_pos`: **the distance to `x 0` increases**
  [NW, Theorem 7.3][NW]; `ConvexAnalysis.IsCGRun.norm_sub_le_of_apply_eq`: it stays below
  `‖x⋆ - x 0‖`.
* `ConvexAnalysis.IsCGRun.le_add_of_mem_krylovSubspace`,
  `ConvexAnalysis.IsCGRun.inner_sub_le_inner_aeval`: **the conjugate gradient method minimizes the
  quadratic over `x 0 + 𝒦ₖ(A, r 0)`**, and in polynomial form `‖x k - x⋆‖_A ≤ ‖Q(A) (x 0 - x⋆)‖_A`
  for every polynomial `Q` of degree `≤ k` with `Q 0 = 1` [NW, (5.29), (5.30)][NW].
* `ConvexAnalysis.IsCGRun.inner_sub_le_of_abs_eval_le`: the eigenvalue bound [NW, (5.33)][NW].
* `ConvexAnalysis.IsCGRun.apply_eq_of_card_le`: **termination after `r` steps for `r` distinct
  eigenvalues** [NW, Theorem 5.4][NW]; `ConvexAnalysis.IsCGRun.apply_eq_of_finrank_le`:
  termination after `n = dim H` steps [NW, Theorem 5.3][NW].
* `ConvexAnalysis.IsCGRun.inner_sub_le_of_mem_or_mem_Icc`,
  `ConvexAnalysis.IsCGRun.inner_sub_le_eigenvalues`: **Luenberger's bound**
  `‖x (k + 1) - x⋆‖_A ≤ (λₙ₋ₖ - λ₁) / (λₙ₋ₖ + λ₁) ‖x 0 - x⋆‖_A` [NW, Theorem 5.5][NW].
* `ConvexAnalysis.IsCGRun.inner_sub_le_chebyshev`: **the Chebyshev rate**
  `‖x k - x⋆‖_A ≤ 2 ((√κ - 1) / (√κ + 1))^k ‖x 0 - x⋆‖_A` [NW, (5.36)][NW].

## Implementation notes

The operator is a continuous linear `A : H →L[ℝ] H`, symmetric (`(A : H →ₗ[ℝ] H).IsSymmetric`)
and positive definite in the form `∀ z ≠ 0, 0 < ⟪A z, z⟫`, as in `QuasiNewton.lean`; quadratics
are the hypothesis `∀ z, f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫`, so that `quadratic_add_eq` and
`quadratic_sub_eq` of `LineSearchRates.lean` apply. Theorems 5.2 and 5.3 and the optimality on
Krylov subspaces hold in every real inner product space; finite termination and the eigenvalue
bounds use finite dimension, Mathlib's spectral theorem (`LinearMap.IsSymmetric.eigenvectorBasis`)
and its eigenvalues `Module.End.HasEigenvalue`. Krylov subspaces and polynomials `Q(A)`
(`Polynomial.aeval`) are taken in the algebra `Module.End ℝ H` of the linear map `A`.

Algorithm 5.2 stops when `r k = 0`; with Lean's `x / 0 = 0` the run then stays at the solution
(`ConvexAnalysis.IsCGRun.r_eq_zero_of_le`), so the predicate describes the whole sequence and the
statements need no stopping index. The step of Algorithm 5.2 is the exact step (5.7) of the
conjugate direction method (`ConvexAnalysis.IsCGRun.x_succ_eq`). The conjugacy (5.19) is proved
by induction as in NW, with `A p i ∈ span {r i, r (i + 1)}` in place of (5.23), so that the Krylov
subspaces are not needed for it, and with the equivalence of (5.14d) and (5.24d)
([NW, Exercise 5.6][NW]) inside the induction. The Krylov equalities (5.17), (5.18) hold for
every `k` (NW assume that `x k` is not the solution; once `r k = 0`, all three subspaces stop
growing), and so does the optimality on `x 0 + 𝒦ₖ(A, r 0)`.
Termination in `n` steps follows from Theorem 5.4 applied to all eigenvalues (NW use Theorem 5.1).

NW state Theorem 5.5 without proof and (5.36) without proof. Their sketch of Theorem 5.5 says
that `Q (λ) = (1 - 2 λ / (λ₁ + λₙ₋ₖ)) ∏ (1 - λ / λⱼ)`, the product over the `k` largest
eigenvalues, attains the value `(λₙ₋ₖ - λ₁) / (λₙ₋ₖ + λ₁)` "precisely" as its maximum on the
remaining eigenvalues; for `k ≥ 1` and `λ₁ < λₙ₋ₖ` it stays strictly below it (for the
eigenvalues `1, 2, 4` and `k = 1` the maximum is `1/4 < 1/3`), which is what the bound needs. The
proof here uses this polynomial, for any set `s` of at most `k` reals with `c ≤ 2 τ` for `τ ∈ s` and
the other eigenvalues in `[a, c]`. The Chebyshev rate applies (5.33) to
`T_k ((c + a - 2 λ) / (c - a)) / T_k (σ)`, `σ = (c + a) / (c - a)`, with Mathlib's
`Polynomial.Chebyshev.abs_eval_T_real_le_one` and `T_k (cosh θ) = cosh (k θ)`
(`Polynomial.Chebyshev.T_real_cosh`) for the lower bound `T_k (σ) ≥ ((√κ + 1) / (√κ - 1))^k / 2`.

Left out: preconditioning (Algorithm 5.3 and (5.40)), the approximate bounds for clustered
eigenvalues (a remark in NW), and Exercises 5.1, 5.7–5.10.

Mathlib has no conjugate gradient or conjugate direction method and no Krylov subspaces, and no
open Mathlib PR proposes them (searched on 2026-12-03 for conjugate gradient, Krylov,
Krylov subspace, conjugate directions, Fletcher-Reeves, Polak-Ribiere, nonlinear CG, Chebyshev
polynomial bound, Chebyshev extremal; Mathlib has the Chebyshev polynomials and their extremal
properties on `[-1, 1]`). optlib has no conjugate gradient method. ReasBook's formalization of
[Sun–Yuan][SunYuan2006] (branch v4.30.0, Chapter 4, matrices on `EuclideanSpace ℝ (Fin n)`)
proves the linear independence of conjugate families and the termination of quadratic conjugate
direction methods (Definition 4.1.1, Theorem 4.1.3); its linear conjugate gradient theorem (Theorem
4.2.1) contains `sorry` there and is proved on its later branch `book/optimization-lean432`. Nothing
is adapted from it.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 5.1
  (Theorems 5.1–5.5, Algorithms 5.1, 5.2, (5.5)–(5.36), Exercises 5.2, 5.6).
* [T. Steihaug, *The conjugate gradient method and trust regions in large scale optimization*,
  SIAM J. Numer. Anal. 20 (1983), 626–637][Steihaug1983].
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapter 4.

## Tags

conjugate gradient method, conjugate directions, expanding subspace minimization, Krylov
subspace, finite termination, eigenvalues, Chebyshev polynomials, condition number
-/

@[expose] public section

open Set Filter Topology Polynomial Module
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Krylov subspaces -/

section Krylov

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {A : Module.End R M}
  {v w : M} {i k : ℕ}

/-- The **Krylov subspace** `𝒦ₖ(A, v) = span {v, A v, …, A^(k - 1) v}`, spanned by the first `k`
powers of `A` applied to `v`. Nocedal–Wright's `K(r₀; k)` [NW, (5.15)][NW] is
`krylovSubspace A r₀ (k + 1)`. -/
def krylovSubspace (A : Module.End R M) (v : M) (k : ℕ) : Submodule R M :=
  Submodule.span R ((fun i ↦ (A ^ i) v) '' Iio k)

/-- `A^i v ∈ 𝒦ₖ(A, v)` for `i < k`. -/
theorem pow_apply_mem_krylovSubspace (h : i < k) : (A ^ i) v ∈ krylovSubspace A v k :=
  Submodule.subset_span ⟨i, h, rfl⟩

/-- `v ∈ 𝒦ₖ(A, v)` for `k > 0`. -/
theorem self_mem_krylovSubspace (hk : 0 < k) : v ∈ krylovSubspace A v k := by
  simpa using pow_apply_mem_krylovSubspace (A := A) (v := v) hk

/-- The Krylov subspaces increase with `k`. -/
theorem krylovSubspace_mono (A : Module.End R M) (v : M) : Monotone (krylovSubspace A v) :=
  fun _ _ h ↦ Submodule.span_mono (image_mono (Iio_subset_Iio h))

/-- `𝒦₀(A, v) = {0}`. -/
@[simp]
theorem krylovSubspace_zero : krylovSubspace A v 0 = ⊥ := by
  simp [krylovSubspace]

/-- `A` maps `𝒦ₖ(A, v)` into `𝒦ₖ₊₁(A, v)`. -/
theorem apply_mem_krylovSubspace_succ (hw : w ∈ krylovSubspace A v k) :
    A w ∈ krylovSubspace A v (k + 1) := by
  have h : A w ∈ (krylovSubspace A v k).map A := Submodule.mem_map_of_mem hw
  rw [krylovSubspace, Submodule.map_span, ← image_comp] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i + 1, Nat.succ_lt_succ hi, by simp [pow_succ']⟩

/-- The elements of `𝒦ₖ(A, v)` are the vectors `q(A) v` for the polynomials `q` of degree
`< k`. -/
theorem mem_krylovSubspace_iff :
    w ∈ krylovSubspace A v k ↔ ∃ q : R[X], q.degree < k ∧ aeval A q v = w := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨X ^ i, (degree_X_pow_le i).trans_lt (by exact_mod_cast hi), by simp⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨q₁, hq₁, rfl⟩ := hx
      obtain ⟨q₂, hq₂, rfl⟩ := hy
      exact ⟨q₁ + q₂, (degree_add_le _ _).trans_lt (max_lt hq₁ hq₂), by simp⟩
    | smul a x _ hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨a • q, (degree_smul_le a q).trans_lt hq, by simp⟩
  · rintro ⟨q, hq, rfl⟩
    rw [aeval_eq_sum_range]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hc : q.coeff i = 0
    · simp [hc]
    refine Submodule.smul_mem _ _ (pow_apply_mem_krylovSubspace ?_)
    exact_mod_cast (le_degree_of_ne_zero hc).trans_lt hq

end Krylov

/-! ### Conjugate directions -/

section ConjugateDirections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H →L[ℝ] H} {b : H}
  {f : H → ℝ}

/-- **Conjugate vectors are linearly independent** [NW, Exercise 5.2][NW]: nonzero vectors
`p i` with `⟪A (p i), p j⟫ = 0` for `i ≠ j` are linearly independent if `A` is positive
definite. -/
theorem linearIndependent_of_inner_map_eq_zero {ι : Type*} {p : ι → H}
    (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) (hp : ∀ i, p i ≠ 0)
    (hconj : Pairwise fun i j ↦ ⟪A (p i), p j⟫_ℝ = 0) : LinearIndependent ℝ p := by
  rw [linearIndependent_iff']
  intro s g hs i hi
  have h := congrArg (fun z ↦ ⟪A z, p i⟫_ℝ) hs
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, map_zero, inner_zero_left] at h
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hconj hji, mul_zero])
    (fun h' ↦ absurd hi h')] at h
  exact (mul_eq_zero.1 h).resolve_right (hA _ (hp i)).ne'

/-- A vector orthogonal to every `p i`, `i < k`, is orthogonal to their span. -/
theorem inner_eq_zero_of_mem_span_image {p : ℕ → H} {r : H} {k : ℕ}
    (h : ∀ i < k, ⟪r, p i⟫_ℝ = 0) {w : H} (hw : w ∈ Submodule.span ℝ (p '' Iio k)) :
    ⟪r, w⟫_ℝ = 0 := by
  have hle : Submodule.span ℝ (p '' Iio k) ≤ (ℝ ∙ r)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h i hi)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hw)

/-- Positive definiteness `∀ z ≠ 0, 0 < ⟪A z, z⟫` gives `⟪A z, z⟫ ≥ 0`. -/
theorem inner_map_self_nonneg_of_pos (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) (z : H) :
    0 ≤ ⟪A z, z⟫_ℝ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (hA z hz).le

/-- A point `y` whose residual `A y - b` is orthogonal to `d` is at least as good as `y + d` for
the quadratic `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with symmetric positive semidefinite `A`. -/
theorem quadratic_le_add_of_inner_eq_zero (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA0 : ∀ z, 0 ≤ ⟪A z, z⟫_ℝ) (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {y d : H}
    (h : ⟪A y - b, d⟫_ℝ = 0) : f y ≤ f (y + d) := by
  rw [quadratic_add_eq hAs hf, h]
  linarith [hA0 d]

/-- **Expanding subspace minimization, orthogonality** [NW, Theorem 5.2, (5.11)][NW]: along the
conjugate direction method `x (k + 1) = x k + α k p k` with the exact steps
`α k = -⟪A (x k) - b, p k⟫ / ⟪A (p k), p k⟫` ((5.6), (5.7)) and directions `p 0, …, p (k - 1)`
conjugate with respect to `A` and with `⟪A (p i), p i⟫ > 0` for the nonzero `p i`, the residual
`A (x k) - b` is orthogonal to `p 0, …, p (k - 1)`. Neither symmetry nor definiteness of `A` is
needed. -/
theorem inner_conjugateDirection_eq_zero_of_pos {x p : ℕ → H} {k : ℕ}
    (hA : ∀ i < k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ)
    (hx : ∀ j < k, x (j + 1) = x j + (-⟪A (x j) - b, p j⟫_ℝ / ⟪A (p j), p j⟫_ℝ) • p j)
    (hconj : ∀ i < k, ∀ j < k, i ≠ j → ⟪A (p i), p j⟫_ℝ = 0) :
    ∀ i < k, ⟪A (x k) - b, p i⟫_ℝ = 0 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have hstep : ⟪A (x (k + 1)) - b, p i⟫_ℝ = ⟪A (x k) - b, p i⟫_ℝ +
        (-⟪A (x k) - b, p k⟫_ℝ / ⟪A (p k), p k⟫_ℝ) * ⟪A (p k), p i⟫_ℝ := by
      rw [hx k k.lt_succ_self, map_add, map_smul, add_sub_right_comm, inner_add_left,
        real_inner_smul_left]
    rw [hstep]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
    · rw [ih (fun i hi ↦ hA i (by omega)) (fun j hj ↦ hx j (by omega))
        (fun i hi j hj hij ↦ hconj i (by omega) j (by omega) hij) i hik,
        hconj k (by omega) i (by omega) (by omega), mul_zero, add_zero]
    · rcases eq_or_ne (p i) 0 with hp | hp
      · simp [hp]
      have := hA _ (by omega) hp
      field_simp
      ring

/-- **Expanding subspace minimization, orthogonality** [NW, Theorem 5.2, (5.11)][NW] for a positive
definite `A`; see `ConvexAnalysis.inner_conjugateDirection_eq_zero_of_pos`. -/
theorem inner_conjugateDirection_eq_zero {x p : ℕ → H} (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
    {k : ℕ}
    (hx : ∀ j < k, x (j + 1) = x j + (-⟪A (x j) - b, p j⟫_ℝ / ⟪A (p j), p j⟫_ℝ) • p j)
    (hconj : ∀ i < k, ∀ j < k, i ≠ j → ⟪A (p i), p j⟫_ℝ = 0) :
    ∀ i < k, ⟪A (x k) - b, p i⟫_ℝ = 0 :=
  inner_conjugateDirection_eq_zero_of_pos (fun _ _ ↦ hA _) hx hconj

/-- **Expanding subspace minimization** [NW, Theorem 5.2][NW]: along the conjugate direction
method with conjugate directions `p 0, …, p (k - 1)`, the iterate `x k` lies in
`x 0 + span {p 0, …, p (k - 1)}` and minimizes the quadratic `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with
symmetric positive definite `A` on this affine subspace. -/
theorem conjugateDirection_isMinOn {x p : ℕ → H} (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ)
    {k : ℕ}
    (hx : ∀ j < k, x (j + 1) = x j + (-⟪A (x j) - b, p j⟫_ℝ / ⟪A (p j), p j⟫_ℝ) • p j)
    (hconj : ∀ i < k, ∀ j < k, i ≠ j → ⟪A (p i), p j⟫_ℝ = 0) :
    x k - x 0 ∈ Submodule.span ℝ (p '' Iio k) ∧
      IsMinOn f {y | y - x 0 ∈ Submodule.span ℝ (p '' Iio k)} (x k) := by
  have hmem : ∀ j ≤ k, x j - x 0 ∈ Submodule.span ℝ (p '' Iio j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hx j (by omega), add_sub_right_comm]
      exact Submodule.add_mem _
        (Submodule.span_mono (image_mono (Iio_subset_Iio j.le_succ)) (ih (by omega)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, j.lt_succ_self, rfl⟩))
  refine ⟨hmem k le_rfl, fun y hy ↦ ?_⟩
  have hd : y - x k ∈ Submodule.span ℝ (p '' Iio k) := by
    have e : y - x k = (y - x 0) - (x k - x 0) := by abel
    rw [e]
    exact Submodule.sub_mem _ hy (hmem k le_rfl)
  have h := quadratic_le_add_of_inner_eq_zero hAs (inner_map_self_nonneg_of_pos hA) hf
    (inner_eq_zero_of_mem_span_image (inner_conjugateDirection_eq_zero hA hx hconj) hd)
  rwa [add_sub_cancel] at h

/-- **Conjugate direction methods terminate once the directions span the space**: if
`p 0, …, p (k - 1)` are conjugate and span `H`, then `A (x k) = b`. -/
theorem conjugateDirection_apply_eq_of_span_eq_top {x p : ℕ → H}
    (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
    {k : ℕ}
    (hx : ∀ j < k, x (j + 1) = x j + (-⟪A (x j) - b, p j⟫_ℝ / ⟪A (p j), p j⟫_ℝ) • p j)
    (hconj : ∀ i < k, ∀ j < k, i ≠ j → ⟪A (p i), p j⟫_ℝ = 0)
    (hspan : Submodule.span ℝ (p '' Iio k) = ⊤) : A (x k) = b := by
  have h := inner_eq_zero_of_mem_span_image (inner_conjugateDirection_eq_zero hA hx hconj)
    (hspan ▸ Submodule.mem_top (x := A (x k) - b))
  rwa [inner_self_eq_zero, sub_eq_zero] at h

/-- **Conjugate direction methods terminate in `n` steps** [NW, Theorem 5.1][NW]: in a space of
dimension `n`, for nonzero conjugate directions `p 0, …, p (n - 1)` with respect to the positive
definite `A`, the conjugate direction method reaches the solution of `A x = b` after `n` steps. -/
theorem conjugateDirection_apply_finrank_eq [FiniteDimensional ℝ H] {x p : ℕ → H}
    (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
    (hx : ∀ j < finrank ℝ H,
      x (j + 1) = x j + (-⟪A (x j) - b, p j⟫_ℝ / ⟪A (p j), p j⟫_ℝ) • p j)
    (hp : ∀ i < finrank ℝ H, p i ≠ 0)
    (hconj : ∀ i < finrank ℝ H, ∀ j < finrank ℝ H, i ≠ j → ⟪A (p i), p j⟫_ℝ = 0) :
    A (x (finrank ℝ H)) = b := by
  refine conjugateDirection_apply_eq_of_span_eq_top hA hx hconj ?_
  set n := finrank ℝ H
  have hli : LinearIndependent ℝ fun i : Fin n ↦ p i :=
    linearIndependent_of_inner_map_eq_zero hA (fun i ↦ hp i i.2)
      fun i j hij ↦ hconj i i.2 j j.2 (Fin.val_injective.ne hij)
  have hrange : Set.range (fun i : Fin n ↦ p i) = p '' Iio n := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← hrange]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp [n])

end ConjugateDirections

/-! ### The conjugate gradient method -/

section CG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H →L[ℝ] H} {b : H}
  {f : H → ℝ} {x r p : ℕ → H}

/-- A run of the **conjugate gradient method** (Hestenes–Stiefel) for `A x = b`, in the form of
[NW, Algorithm 5.2][NW]: residuals `r k`, directions `p k` and iterates `x k` with
`r 0 = A (x 0) - b`, `p 0 = -r 0` and ((5.24))
`α k = ‖r k‖² / ⟪A (p k), p k⟫`, `x (k + 1) = x k + α k p k`, `r (k + 1) = r k + α k A (p k)`,
`β (k + 1) = ‖r (k + 1)‖² / ‖r k‖²`, `p (k + 1) = -r (k + 1) + β (k + 1) p k`.
NW stop when `r k = 0`; with Lean's `x / 0 = 0` the run then stays at the solution
(`ConvexAnalysis.IsCGRun.r_eq_zero_of_le`). -/
structure IsCGRun (A : H →L[ℝ] H) (b : H) (x r p : ℕ → H) : Prop where
  /-- The first residual, `r 0 = A (x 0) - b`. -/
  r_zero : r 0 = A (x 0) - b
  /-- The first direction is the steepest descent direction, `p 0 = -r 0`. -/
  p_zero : p 0 = -r 0
  /-- The step (5.24a), (5.24b). -/
  x_succ : ∀ k, x (k + 1) = x k + (‖r k‖ ^ 2 / ⟪A (p k), p k⟫_ℝ) • p k
  /-- The residual update (5.24c). -/
  r_succ : ∀ k, r (k + 1) = r k + (‖r k‖ ^ 2 / ⟪A (p k), p k⟫_ℝ) • A (p k)
  /-- The direction update (5.24d), (5.24e). -/
  p_succ : ∀ k, p (k + 1) = -r (k + 1) + (‖r (k + 1)‖ ^ 2 / ‖r k‖ ^ 2) • p k

/-- The state `(x k, r k, p k)` of the conjugate gradient method from `x₀`, defined by the
recursion of [NW, Algorithm 5.2][NW]; `ConvexAnalysis.isCGRun_cgState` shows that it is a run. -/
noncomputable def cgState (A : H →L[ℝ] H) (b x₀ : H) : ℕ → H × H × H
  | 0 => (x₀, A x₀ - b, -(A x₀ - b))
  | k + 1 =>
    let s := cgState A b x₀ k
    let α := ‖s.2.1‖ ^ 2 / ⟪A s.2.2, s.2.2⟫_ℝ
    let r' := s.2.1 + α • A s.2.2
    (s.1 + α • s.2.2, r', -r' + (‖r'‖ ^ 2 / ‖s.2.1‖ ^ 2) • s.2.2)

/-- Every starting point has a conjugate gradient run. -/
theorem isCGRun_cgState (A : H →L[ℝ] H) (b x₀ : H) :
    IsCGRun A b (fun k ↦ (cgState A b x₀ k).1) (fun k ↦ (cgState A b x₀ k).2.1)
      (fun k ↦ (cgState A b x₀ k).2.2) where
  r_zero := rfl
  p_zero := rfl
  x_succ _ := rfl
  r_succ _ := rfl
  p_succ _ := rfl

namespace IsCGRun

variable (h : IsCGRun A b x r p)
include h

/-- The residuals are `r k = A (x k) - b`, the gradients of `⟪A z, z⟫ / 2 - ⟪b, z⟫` ((5.4)). -/
theorem r_eq (k : ℕ) : r k = A (x k) - b := by
  induction k with
  | zero => exact h.r_zero
  | succ k ih => rw [h.r_succ, h.x_succ, ih, map_add, map_smul]; abel

/-- The direction vanishes with the residual. -/
theorem p_eq_zero_of_r_eq_zero {k : ℕ} (hk : r k = 0) : p k = 0 := by
  cases k with
  | zero => rw [h.p_zero, hk, neg_zero]
  | succ k => rw [h.p_succ, hk]; simp

/-- Once a residual vanishes, the run stays at the solution. -/
theorem r_eq_zero_of_le {i k : ℕ} (hi : r i = 0) (hik : i ≤ k) : r k = 0 := by
  induction k, hik using Nat.le_induction with
  | base => exact hi
  | succ k _ ih => rw [h.r_succ, ih]; simp

/-- Once a residual vanishes, the iterates stay at the solution. -/
theorem x_eq_of_r_eq_zero_of_le {i k : ℕ} (hi : r i = 0) (hik : i ≤ k) : x k = x i := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [h.x_succ, h.r_eq_zero_of_le hi hk, ih]; simp

/-- `r 0 = -p 0`. -/
theorem r_zero_eq_neg : r 0 = -p 0 := by rw [h.p_zero, neg_neg]

/-- The direction update (5.24e) solved for the residual:
`r (i + 1) = -p (i + 1) + β (i + 1) p i`. -/
theorem r_succ_eq_neg_add (i : ℕ) :
    r (i + 1) = -p (i + 1) + (‖r (i + 1)‖ ^ 2 / ‖r i‖ ^ 2) • p i := by
  rw [h.p_succ]; abel

/-- A run is determined by its starting point: it is the recursion `ConvexAnalysis.cgState`. -/
theorem eq_cgState (k : ℕ) : (x k, r k, p k) = cgState A b (x 0) k := by
  induction k with
  | zero => simp [cgState, h.p_zero, h.r_zero]
  | succ k ih =>
    rw [cgState, ← ih]
    simp only [h.x_succ, h.r_succ, h.p_succ]

/-! The algebraic properties hold for every symmetric `A`, also an indefinite one, as long as
`⟪A (p i), p i⟫ > 0` for the nonzero directions used so far: for `i < k` in statements on `r k` and
`p k`. The Newton–CG methods of `NewtonCG.lean` use them in this form (names with `_of_pos`). -/

/-- The exact step makes `r (k + 1)` orthogonal to `p k`. -/
private theorem inner_r_succ_p_aux {k : ℕ} (hk : ⟪r k, p k⟫_ℝ = -‖r k‖ ^ 2)
    (hA : p k ≠ 0 → 0 < ⟪A (p k), p k⟫_ℝ) : ⟪r (k + 1), p k⟫_ℝ = 0 := by
  rcases eq_or_ne (p k) 0 with hp | hp
  · simp [hp]
  have := hA hp
  rw [h.r_succ, inner_add_left, real_inner_smul_left, hk]
  field_simp
  ring

/-- `⟪r k, p k⟫ = -‖r k‖²` if `⟪A (p i), p i⟫ > 0` for the nonzero `p i`, `i < k`. -/
theorem inner_r_p_of_pos {k : ℕ} (hA : ∀ i < k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ) :
    ⟪r k, p k⟫_ℝ = -‖r k‖ ^ 2 := by
  induction k with
  | zero => rw [h.p_zero, inner_neg_right, real_inner_self_eq_norm_sq]
  | succ k ih =>
    have h1 := h.inner_r_succ_p_aux (ih fun i hi ↦ hA i (by omega)) (hA k (by omega))
    rw [h.p_succ, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right, h1, mul_zero, add_zero]

/-- The step is the exact step (5.7), see `ConvexAnalysis.IsCGRun.x_succ_eq`, if
`⟪A (p i), p i⟫ > 0` for the nonzero `p i`, `i < k`. -/
theorem x_succ_eq_of_pos {k : ℕ} (hA : ∀ i < k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ) :
    x (k + 1) = x k + (-⟪A (x k) - b, p k⟫_ℝ / ⟪A (p k), p k⟫_ℝ) • p k := by
  rw [h.x_succ, ← h.r_eq, h.inner_r_p_of_pos hA, neg_neg]

/-- A nonzero residual `r k` has a nonzero direction if `⟪A (p i), p i⟫ > 0` for the nonzero `p i`,
`i < k`. -/
theorem p_ne_zero_of_pos {k : ℕ} (hA : ∀ i < k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ)
    (hk : r k ≠ 0) : p k ≠ 0 := by
  intro hp
  have := h.inner_r_p_of_pos hA
  rw [hp, inner_zero_right, eq_comm, neg_eq_zero] at this
  exact hk (by simpa using this)

/-- For `r k ≠ 0`, `A (p k) = (r (k + 1) - r k) / α k` with `α k > 0` if `⟪A (p i), p i⟫ > 0` for
the nonzero `p i`, `i ≤ k`. -/
theorem map_p_eq_of_pos {k : ℕ} (hA : ∀ i ≤ k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ)
    (hk : r k ≠ 0) : A (p k) = (⟪A (p k), p k⟫_ℝ / ‖r k‖ ^ 2) • (r (k + 1) - r k) := by
  have hq := hA k le_rfl (h.p_ne_zero_of_pos (fun i hi ↦ hA i hi.le) hk)
  have hr : 0 < ‖r k‖ ^ 2 := by positivity
  rw [h.r_succ, add_sub_cancel_left, smul_smul, div_mul_div_comm, mul_comm, div_self
    (mul_pos hr hq).ne', one_smul]

/-- **Conjugacy of the directions** [NW, Theorem 5.3, (5.19)][NW] for a symmetric `A` with
`⟪A (p i), p i⟫ > 0` for the nonzero `p i`, `i < k`: `⟪A (p i), p j⟫ = 0` for `i, j ≤ k`, `i ≠ j`.
-/
theorem inner_map_p_p_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {k : ℕ}
    (hA : ∀ i < k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ) :
    ∀ i ≤ k, ∀ j ≤ k, i ≠ j → ⟪A (p i), p j⟫_ℝ = 0 := by
  have hsymm : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := fun u v ↦ hAs u v
  induction k with
  | zero => intro i hi j hj hij; omega
  | succ k ih =>
    replace ih := ih fun i hi ↦ hA i (by omega)
    -- the residual `r (k + 1)` is orthogonal to `p 0, …, p k` and to `r 0, …, r k`
    have horth : ∀ j < k + 1, ⟪A (x (k + 1)) - b, p j⟫_ℝ = 0 :=
      inner_conjugateDirection_eq_zero_of_pos hA
        (fun j hj ↦ h.x_succ_eq_of_pos fun i hi ↦ hA i (by omega))
        fun i hi j hj hij ↦ ih i (by omega) j (by omega) hij
    have hrp : ∀ j ≤ k, ⟪r (k + 1), p j⟫_ℝ = 0 := fun j hj ↦ by
      rw [h.r_eq]; exact horth j (by omega)
    have hrr : ∀ j ≤ k, ⟪r (k + 1), r j⟫_ℝ = 0 := by
      intro j hj
      cases j with
      | zero => rw [h.r_zero_eq_neg, inner_neg_right, hrp 0 hj, neg_zero]
      | succ j =>
        rw [h.r_succ_eq_neg_add j, inner_add_right, inner_neg_right, real_inner_smul_right,
          hrp _ hj,
          hrp _ (by omega)]
        simp
    -- `⟪A (p (k + 1)), p i⟫ = 0` for `i ≤ k`
    have hnew : ∀ i ≤ k, ⟪A (p (k + 1)), p i⟫_ℝ = 0 := by
      intro i hi
      rcases eq_or_ne (p i) 0 with hp | hp
      · simp [hp]
      have hri : r i ≠ 0 := fun hr ↦ hp (h.p_eq_zero_of_r_eq_zero hr)
      have hq := hA _ (by omega) hp
      have hr : 0 < ‖r i‖ ^ 2 := by positivity
      rw [h.p_succ, map_add, map_neg, map_smul, inner_add_left, inner_neg_left,
        real_inner_smul_left, hsymm, h.map_p_eq_of_pos (fun j hj ↦ hA j (by omega)) hri,
        real_inner_smul_right, inner_sub_right]
      rcases Nat.lt_or_ge i k with hik | hik
      · rw [hrr _ (by omega), hrr _ hik.le, ih k le_rfl i hi (by omega)]
        simp
      · obtain rfl : i = k := le_antisymm hi hik
        rw [hrr i le_rfl, real_inner_self_eq_norm_sq]
        field_simp
        ring
    intro i hi j hj hij
    rcases Nat.lt_or_ge i (k + 1) with hi' | hi'
    · rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · exact ih i (by omega) j (by omega) hij
      · obtain rfl : j = k + 1 := by omega
        rw [hsymm, real_inner_comm]
        exact hnew i (by omega)
    · obtain rfl : i = k + 1 := by omega
      exact hnew j (by omega)

/-- **The residual is orthogonal to the previous directions** [NW, (5.11), (5.22)][NW] for a
symmetric `A` with `⟪A (p j), p j⟫ > 0` for the nonzero `p j`, `j < k`. -/
theorem inner_r_p_eq_zero_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {i k : ℕ}
    (hA : ∀ j < k, p j ≠ 0 → 0 < ⟪A (p j), p j⟫_ℝ) (hik : i < k) : ⟪r k, p i⟫_ℝ = 0 := by
  rw [h.r_eq]
  exact inner_conjugateDirection_eq_zero_of_pos hA
    (fun j hj ↦ h.x_succ_eq_of_pos fun i hi ↦ hA i (hi.trans hj))
    (fun i hi j hj hij ↦ h.inner_map_p_p_of_pos hAs hA i hi.le j hj.le hij) i hik

/-- **The residuals are mutually orthogonal** [NW, Theorem 5.3, (5.16)][NW] for a symmetric `A` with
`⟪A (p j), p j⟫ > 0` for the nonzero `p j`, `j < k`: `⟪r k, r i⟫ = 0` for `i < k`. -/
theorem inner_r_r_eq_zero_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {i k : ℕ}
    (hA : ∀ j < k, p j ≠ 0 → 0 < ⟪A (p j), p j⟫_ℝ) (hik : i < k) : ⟪r k, r i⟫_ℝ = 0 := by
  cases i with
  | zero => rw [h.r_zero_eq_neg, inner_neg_right, h.inner_r_p_eq_zero_of_pos hAs hA hik, neg_zero]
  | succ i =>
    rw [h.r_succ_eq_neg_add i, inner_add_right, inner_neg_right, real_inner_smul_right,
      h.inner_r_p_eq_zero_of_pos hAs hA hik,
      h.inner_r_p_eq_zero_of_pos hAs hA (by omega)]
    simp

/-- `⟪r 0, p k⟫ = -‖r k‖²`: every direction is a descent direction for the quadratic at `x 0`, for a
symmetric `A` with `⟪A (p j), p j⟫ > 0` for the nonzero `p j`, `j < k`. -/
theorem inner_r_zero_p_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {k : ℕ}
    (hA : ∀ j < k, p j ≠ 0 → 0 < ⟪A (p j), p j⟫_ℝ) : ⟪r 0, p k⟫_ℝ = -‖r k‖ ^ 2 := by
  induction k with
  | zero => exact h.inner_r_p_of_pos hA
  | succ k ih =>
    rw [h.p_succ, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_comm,
      h.inner_r_r_eq_zero_of_pos hAs hA k.succ_pos, ih fun j hj ↦ hA j (by omega)]
    rcases eq_or_ne (r k) 0 with hr | hr
    · simp [h.r_eq_zero_of_le hr k.le_succ]
    have : 0 < ‖r k‖ ^ 2 := by positivity
    field_simp
    ring

/-- The quadratic along the direction `p k`: for `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with a symmetric `A`
and `⟪A (p i), p i⟫ > 0` for the nonzero `p i`, `i < k`,
`f (x k + τ p k) = f (x k) - τ ‖r k‖² + τ² ⟪A (p k), p k⟫ / 2`. -/
theorem apply_add_smul_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {k : ℕ}
    (hA : ∀ i < k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ) (τ : ℝ) :
    f (x k + τ • p k) = f (x k) - τ * ‖r k‖ ^ 2 + τ ^ 2 * ⟪A (p k), p k⟫_ℝ / 2 := by
  rw [quadratic_add_eq hAs hf, ← h.r_eq, map_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, h.inner_r_p_of_pos hA]
  ring

/-- **The decrease in one step of the conjugate gradient method**: for
`f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with a symmetric `A` and `⟪A (p i), p i⟫ > 0` for the nonzero `p i`,
`i ≤ k`, `f (x (k + 1)) = f (x k) - ‖r k‖⁴ / (2 ⟪A (p k), p k⟫)`. -/
theorem apply_x_succ_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {k : ℕ}
    (hA : ∀ i ≤ k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ) :
    f (x (k + 1)) = f (x k) - ‖r k‖ ^ 4 / (2 * ⟪A (p k), p k⟫_ℝ) := by
  rw [h.x_succ, h.apply_add_smul_of_pos hAs hf fun i hi ↦ hA i hi.le]
  rcases eq_or_ne (p k) 0 with hp | hp
  · simp [hp]
  have := hA k le_rfl hp
  field_simp
  ring

/-- The directions make acute angles, `⟪p k, p i⟫ ≥ 0` for `i ≤ k`, for a symmetric `A` with
`⟪A (p j), p j⟫ > 0` for the nonzero `p j`, `j < k`. -/
theorem inner_p_p_nonneg_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {i k : ℕ}
    (hA : ∀ j < k, p j ≠ 0 → 0 < ⟪A (p j), p j⟫_ℝ) (hik : i ≤ k) : 0 ≤ ⟪p k, p i⟫_ℝ := by
  induction k with
  | zero => obtain rfl : i = 0 := by omega
            exact real_inner_self_nonneg
  | succ k ih =>
    rcases hik.eq_or_lt with rfl | hlt
    · exact real_inner_self_nonneg
    rw [h.p_succ, inner_add_left, inner_neg_left, h.inner_r_p_eq_zero_of_pos hAs hA hlt,
      real_inner_smul_left, neg_zero, zero_add]
    exact mul_nonneg (by positivity) (ih (fun j hj ↦ hA j (by omega)) (by omega))

/-- `⟪x k - x 0, p m⟫ ≥ 0` for `k ≤ m`, for a symmetric `A` with `⟪A (p j), p j⟫ > 0` for the
nonzero `p j`, `j < m`; see the proof of [NW, Theorem 7.3][NW]. -/
theorem inner_sub_p_nonneg_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {k m : ℕ}
    (hA : ∀ j < m, p j ≠ 0 → 0 < ⟪A (p j), p j⟫_ℝ) (hkm : k ≤ m) :
    0 ≤ ⟪x k - x 0, p m⟫_ℝ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h.x_succ, add_sub_right_comm, inner_add_left, real_inner_smul_left]
    refine add_nonneg (ih (by omega)) ?_
    rcases eq_or_ne (p k) 0 with hp | hp
    · simp [hp]
    have := hA k (by omega) hp
    exact mul_nonneg (by positivity) (by
      rw [real_inner_comm]; exact h.inner_p_p_nonneg_of_pos hAs hA (by omega))

/-- **The distance to the starting point increases** [NW, Theorem 7.3][NW], due to
[Steihaug][Steihaug1983]: `‖x k - x 0‖ < ‖x (k + 1) - x 0‖` as long as `r k ≠ 0`, for a symmetric
`A` with `⟪A (p i), p i⟫ > 0` for the nonzero `p i`, `i ≤ k`. -/
theorem norm_sub_lt_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {k : ℕ}
    (hA : ∀ i ≤ k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ) (hk : r k ≠ 0) :
    ‖x k - x 0‖ < ‖x (k + 1) - x 0‖ := by
  have hA' := fun i (hi : i < k) ↦ hA i hi.le
  have hp := h.p_ne_zero_of_pos hA' hk
  have hq := hA k le_rfl hp
  have h1 := h.inner_sub_p_nonneg_of_pos hAs hA' le_rfl
  set α := ‖r k‖ ^ 2 / ⟪A (p k), p k⟫_ℝ with hα
  have hα0 : 0 < α := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [h.x_succ, ← hα, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hα0.le]
  have h2 : 0 < (α * ‖p k‖) ^ 2 := by positivity
  have h3 := mul_nonneg hα0.le h1
  linarith

/-- `⟪r k, x i - x 0⟫ = 0` for `i ≤ k`, [NW, (7.12)][NW] for `i = k`, for a symmetric `A` with
`⟪A (p j), p j⟫ > 0` for the nonzero `p j`, `j < k`. -/
theorem inner_r_sub_eq_zero_of_pos (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {i k : ℕ}
    (hA : ∀ j < k, p j ≠ 0 → 0 < ⟪A (p j), p j⟫_ℝ) (hik : i ≤ k) : ⟪r k, x i - x 0⟫_ℝ = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [h.x_succ, add_sub_right_comm, inner_add_right, ih (by omega), real_inner_smul_right,
      h.inner_r_p_eq_zero_of_pos hAs hA (by omega), mul_zero, add_zero]

/-- **Positive curvature for semidefinite systems**: if `A` is symmetric positive semidefinite and
`A x⋆ = b` has a solution, then `⟪A (p i), p i⟫ > 0` for every nonzero direction `p i`, since the
directions lie in the range of `A`. -/
theorem inner_map_p_p_pos_of_apply_eq (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA0 : ∀ z, 0 ≤ ⟪A z, z⟫_ℝ) {xs : H} (hxs : A xs = b) (i : ℕ) (hpi : p i ≠ 0) :
    0 < ⟪A (p i), p i⟫_ℝ := by
  have hr : ∀ i, ∃ w, r i = A w := fun i ↦ ⟨x i - xs, by rw [map_sub, hxs, h.r_eq]⟩
  have hw : ∀ i, ∃ w, p i = A w := fun i ↦ by
    induction i with
    | zero => obtain ⟨w, hw⟩ := hr 0; exact ⟨-w, by rw [h.p_zero, hw, map_neg]⟩
    | succ i ih =>
      obtain ⟨w, hw⟩ := hr (i + 1)
      obtain ⟨v, hv⟩ := ih
      exact ⟨-w + (‖r (i + 1)‖ ^ 2 / ‖r i‖ ^ 2) • v, by
        rw [h.p_succ, hw, map_add, map_neg, map_smul, ← hv]⟩
  by_contra! hc
  -- zero curvature puts `p i` into the kernel of `A`, which is orthogonal to the range
  have h0 : A (p i) = 0 := by
    have h1 := inner_map_sq_le_mul hAs hA0 (p i) (A (p i))
    simp only [ContinuousLinearMap.coe_coe, le_antisymm hc (hA0 (p i)), zero_mul] at h1
    exact inner_self_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  obtain ⟨w, hw⟩ := hw i
  have h2 : ⟪A w, p i⟫_ℝ = ⟪w, A (p i)⟫_ℝ := hAs _ _
  rw [h0, inner_zero_right, ← hw] at h2
  exact hpi (inner_self_eq_zero.1 h2)

/-- **The iterates stay closer to the starting point than the solution**: if `A x⋆ = b`, then
`‖x k - x 0‖ ≤ ‖x⋆ - x 0‖`, for a symmetric positive semidefinite `A`. No finite dimension is
needed: `⟪x⋆ - x k, p i⟫ ≥ 0` for `i < k`. -/
theorem norm_sub_le_of_apply_eq (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA0 : ∀ z, 0 ≤ ⟪A z, z⟫_ℝ) {xs : H} (hxs : A xs = b) (k : ℕ) :
    ‖x k - x 0‖ ≤ ‖xs - x 0‖ := by
  have hA : ∀ i < k, p i ≠ 0 → 0 < ⟪A (p i), p i⟫_ℝ := fun i _ ↦
    h.inner_map_p_p_pos_of_apply_eq hAs hA0 hxs i
  set e := xs - x k with he
  have hAe : A e = -r k := by rw [he, map_sub, hxs, h.r_eq, neg_sub]
  -- `x k - x i` is orthogonal to `r k`
  have hdiff : ∀ i ≤ k, ⟪r k, x i - x 0⟫_ℝ = 0 := fun i hi ↦ h.inner_r_sub_eq_zero_of_pos hAs hA hi
  -- `⟪e, -r i⟫ = ⟪A e, e⟫` for `i ≤ k`
  have hr : ∀ i ≤ k, ⟪e, r i⟫_ℝ ≤ 0 := fun i hi ↦ by
    have h1 : r i = -A (e + (x k - x i)) := by
      rw [he, show xs - x k + (x k - x i) = xs - x i by abel, map_sub, hxs, h.r_eq, neg_sub]
    have h2 : ⟪e, A (e + (x k - x i))⟫_ℝ = ⟪A e, e + (x k - x i)⟫_ℝ := (hAs _ _).symm
    have h3 : ⟪A e, x k - x i⟫_ℝ = 0 := by
      rw [hAe, inner_neg_left, show x k - x i = (x k - x 0) - (x i - x 0) by abel,
        inner_sub_right, hdiff k le_rfl, hdiff i hi, sub_zero, neg_zero]
    rw [h1, inner_neg_right, h2, inner_add_right, h3, add_zero, neg_nonpos]
    exact hA0 e
  have hp : ∀ i ≤ k, 0 ≤ ⟪e, p i⟫_ℝ := fun i hi ↦ by
    induction i with
    | zero => rw [h.p_zero, inner_neg_right, neg_nonneg]; exact hr 0 hi
    | succ i ih =>
      rw [h.p_succ, inner_add_right, inner_neg_right, real_inner_smul_right]
      exact add_nonneg (neg_nonneg.2 (hr _ hi)) (mul_nonneg (by positivity) (ih (by omega)))
  have hx : ∀ i ≤ k, 0 ≤ ⟪e, x i - x 0⟫_ℝ := fun i hi ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [h.x_succ, add_sub_right_comm, inner_add_right, real_inner_smul_right]
      refine add_nonneg (ih (by omega)) ?_
      rcases eq_or_ne (p i) 0 with h0 | h0
      · simp [h0]
      have := hA i (by omega) h0
      exact mul_nonneg (by positivity) (hp i (by omega))
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [show xs - x 0 = e + (x k - x 0) by rw [he]; abel, norm_add_sq_real]
  have := hx k le_rfl
  linarith [sq_nonneg ‖e‖]

variable (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
include hA

/-- `⟪r k, p k⟫ = -‖r k‖²`. -/
theorem inner_r_p (k : ℕ) : ⟪r k, p k⟫_ℝ = -‖r k‖ ^ 2 :=
  h.inner_r_p_of_pos fun _ _ ↦ hA _

/-- The residual `r (k + 1)` is orthogonal to the direction `p k`. -/
theorem inner_r_succ_p (k : ℕ) : ⟪r (k + 1), p k⟫_ℝ = 0 :=
  h.inner_r_succ_p_aux (h.inner_r_p hA k) (hA _)

/-- The step of the conjugate gradient method is the exact step (5.7) of the conjugate direction
method: `‖r k‖² / ⟪A (p k), p k⟫ = -⟪A (x k) - b, p k⟫ / ⟪A (p k), p k⟫`. -/
theorem x_succ_eq (k : ℕ) :
    x (k + 1) = x k + (-⟪A (x k) - b, p k⟫_ℝ / ⟪A (p k), p k⟫_ℝ) • p k :=
  h.x_succ_eq_of_pos fun _ _ ↦ hA _

/-- A nonzero residual has a nonzero direction. -/
theorem p_ne_zero {k : ℕ} (hk : r k ≠ 0) : p k ≠ 0 :=
  h.p_ne_zero_of_pos (fun _ _ ↦ hA _) hk

/-- For a nonzero residual, `A (p k) = (r (k + 1) - r k) / α k` with `α k > 0`. -/
theorem map_p_eq {k : ℕ} (hk : r k ≠ 0) :
    A (p k) = (⟪A (p k), p k⟫_ℝ / ‖r k‖ ^ 2) • (r (k + 1) - r k) :=
  h.map_p_eq_of_pos (fun _ _ ↦ hA _) hk

/-- **Conjugacy of the directions of the conjugate gradient method** [NW, Theorem 5.3, (5.19)][NW],
for all pairs of indices: `⟪A (p i), p j⟫ = 0` for `i ≠ j`. -/
theorem inner_map_p_p (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {i j : ℕ} (hij : i ≠ j) :
    ⟪A (p i), p j⟫_ℝ = 0 :=
  h.inner_map_p_p_of_pos hAs (fun _ _ ↦ hA _) i (le_max_left _ _) j (le_max_right _ _) hij

/-- **The residual is orthogonal to the previous directions** [NW, (5.11), (5.22)][NW]:
`⟪r k, p i⟫ = 0` for `i < k`. -/
theorem inner_r_p_of_lt (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {i k : ℕ} (hik : i < k) :
    ⟪r k, p i⟫_ℝ = 0 :=
  h.inner_r_p_eq_zero_of_pos hAs (fun _ _ ↦ hA _) hik

/-- **The residuals are mutually orthogonal** [NW, Theorem 5.3, (5.16)][NW]: `⟪r k, r i⟫ = 0`
for `i < k`. -/
theorem inner_r_r_of_lt (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {i k : ℕ} (hik : i < k) :
    ⟪r k, r i⟫_ℝ = 0 :=
  h.inner_r_r_eq_zero_of_pos hAs (fun _ _ ↦ hA _) hik

/-- The residuals are mutually orthogonal: `⟪r i, r j⟫ = 0` for `i ≠ j`. -/
theorem inner_r_r (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {i j : ℕ} (hij : i ≠ j) :
    ⟪r i, r j⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · rw [real_inner_comm]; exact h.inner_r_r_of_lt hA hAs hlt
  · exact h.inner_r_r_of_lt hA hAs hlt

end IsCGRun

/-! #### Krylov subspaces and optimality -/

namespace IsCGRun

variable (h : IsCGRun A b x r p)
include h

/-- `r k` and `p k` lie in `𝒦ₖ₊₁(A, r 0) = K(r 0; k)` [NW, Theorem 5.3, (5.17), (5.18)][NW]
(the inclusions, which hold for all `k`). -/
theorem r_mem_and_p_mem_krylovSubspace (k : ℕ) :
    r k ∈ krylovSubspace (A : H →ₗ[ℝ] H) (r 0) (k + 1) ∧
      p k ∈ krylovSubspace (A : H →ₗ[ℝ] H) (r 0) (k + 1) := by
  induction k with
  | zero =>
    have h0 := self_mem_krylovSubspace (A := (A : H →ₗ[ℝ] H)) (v := r 0) Nat.one_pos
    exact ⟨h0, by rw [h.p_zero]; exact Submodule.neg_mem _ h0⟩
  | succ k ih =>
    have hmono := krylovSubspace_mono (A : H →ₗ[ℝ] H) (r 0) (Nat.le_succ (k + 1))
    have hAp : A (p k) ∈ krylovSubspace (A : H →ₗ[ℝ] H) (r 0) (k + 1 + 1) :=
      apply_mem_krylovSubspace_succ ih.2
    have hr : r (k + 1) ∈ krylovSubspace (A : H →ₗ[ℝ] H) (r 0) (k + 1 + 1) := by
      rw [h.r_succ]
      exact Submodule.add_mem _ (hmono ih.1) (Submodule.smul_mem _ _ hAp)
    refine ⟨hr, ?_⟩
    rw [h.p_succ]
    exact Submodule.add_mem _ (Submodule.neg_mem _ hr) (Submodule.smul_mem _ _ (hmono ih.2))

/-- The iterates satisfy `x k - x 0 ∈ 𝒦ₖ(A, r 0)` [NW, (5.25)][NW]. -/
theorem sub_mem_krylovSubspace (k : ℕ) :
    x k - x 0 ∈ krylovSubspace (A : H →ₗ[ℝ] H) (r 0) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h.x_succ, add_sub_right_comm]
    exact Submodule.add_mem _ (krylovSubspace_mono _ _ k.le_succ ih)
      (Submodule.smul_mem _ _ (h.r_mem_and_p_mem_krylovSubspace k).2)

/-- `r i ∈ span {p 0, …, p i}`. -/
theorem r_mem_span_p (i : ℕ) : r i ∈ Submodule.span ℝ (p '' Iio (i + 1)) := by
  cases i with
  | zero =>
    rw [h.r_zero_eq_neg]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, Nat.one_pos, rfl⟩)
  | succ i =>
    rw [h.r_succ_eq_neg_add i]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.subset_span ⟨i + 1, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩))

/-- `span {r 0, …, r (k - 1)} ≤ span {p 0, …, p (k - 1)}`. -/
theorem span_r_le_span_p (k : ℕ) :
    Submodule.span ℝ (r '' Iio k) ≤ Submodule.span ℝ (p '' Iio k) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact Submodule.span_mono (image_mono (Iio_subset_Iio hi)) (h.r_mem_span_p i)

variable (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
include hA

/-- `𝒦ₖ(A, r 0)` is contained in `span {r 0, …, r (k - 1)}`, for every `k` (the reverse
inclusions of [NW, Theorem 5.3, (5.17)][NW]). -/
theorem krylovSubspace_le_span_r (k : ℕ) :
    krylovSubspace (A : H →ₗ[ℝ] H) (r 0) k ≤ Submodule.span ℝ (r '' Iio k) := by
  induction k with
  | zero => simp
  | succ k ih' =>
    rw [krylovSubspace, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    cases i with
    | zero => exact Submodule.subset_span ⟨0, by omega, by simp⟩
    | succ i =>
      have hi' : i + 1 < k + 1 := hi
      -- `A^(i+1) r₀ = A (A^i r₀)` with `A^i r₀ ∈ span {p 0, …, p (k - 1)}`
      have hmem : ((A : H →ₗ[ℝ] H) ^ i) (r 0) ∈ Submodule.span ℝ (p '' Iio k) :=
        h.span_r_le_span_p k (ih' (pow_apply_mem_krylovSubspace (by omega)))
      have hmap : Submodule.map (A : H →ₗ[ℝ] H) (Submodule.span ℝ (p '' Iio k)) ≤
          Submodule.span ℝ (r '' Iio (k + 1)) := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        have hj' : j < k := hj
        simp only [ContinuousLinearMap.coe_coe, SetLike.mem_coe]
        rcases eq_or_ne (r j) 0 with hrj | hrj
        · rw [h.p_eq_zero_of_r_eq_zero hrj, map_zero]
          exact Submodule.zero_mem _
        rw [h.map_p_eq hA hrj]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span ⟨j + 1, by simp; omega, rfl⟩)
          (Submodule.subset_span ⟨j, by simp; omega, rfl⟩))
      have := hmap (Submodule.mem_map_of_mem hmem)
      simpa [pow_succ'] using this

/-- **The Krylov subspaces of the conjugate gradient method** [NW, Theorem 5.3, (5.17),
(5.18)][NW]: `span {r 0, …, r k} = span {p 0, …, p k} = 𝒦ₖ₊₁(A, r 0) = K(r 0; k)` for every
`k`; NW assume that `x k` is not the solution (after termination all three stop growing). -/
theorem span_r_eq_krylovSubspace_and_span_p_eq (k : ℕ) :
    Submodule.span ℝ (r '' Iio (k + 1)) = krylovSubspace (A : H →ₗ[ℝ] H) (r 0) (k + 1) ∧
      Submodule.span ℝ (p '' Iio (k + 1)) = krylovSubspace (A : H →ₗ[ℝ] H) (r 0) (k + 1) := by
  have hK := h.krylovSubspace_le_span_r hA (k + 1)
  have hp : Submodule.span ℝ (p '' Iio (k + 1)) ≤
      krylovSubspace (A : H →ₗ[ℝ] H) (r 0) (k + 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact krylovSubspace_mono _ _ (show i + 1 ≤ k + 1 by simp at hi; omega)
      (h.r_mem_and_p_mem_krylovSubspace i).2
  have hrp := h.span_r_le_span_p (k + 1)
  exact ⟨le_antisymm (hrp.trans hp) hK, le_antisymm hp (hK.trans hrp)⟩

/-- **The residual `r k` is orthogonal to `𝒦ₖ(A, r 0)`**, for every `k`. -/
theorem inner_r_eq_zero_of_mem_krylovSubspace (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {k : ℕ}
    {w : H} (hw : w ∈ krylovSubspace (A : H →ₗ[ℝ] H) (r 0) k) : ⟪r k, w⟫_ℝ = 0 :=
  inner_eq_zero_of_mem_span_image (fun _ hi ↦ h.inner_r_r_of_lt hA hAs hi)
    (h.krylovSubspace_le_span_r hA k hw)

/-- **The conjugate gradient method minimizes over Krylov subspaces** [NW, (5.29)][NW]: `x k`
minimizes the quadratic `f z = ⟪A z, z⟫ / 2 - ⟪b, z⟫` with symmetric positive definite `A` on
`x 0 + 𝒦ₖ(A, r 0)`, and `x k - x 0 ∈ 𝒦ₖ(A, r 0)`. -/
theorem le_add_of_mem_krylovSubspace (hAs : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hf : ∀ z, f z = ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ) {k : ℕ} {w : H}
    (hw : w ∈ krylovSubspace (A : H →ₗ[ℝ] H) (r 0) k) : f (x k) ≤ f (x 0 + w) := by
  have hd : x 0 + w - x k ∈ krylovSubspace (A : H →ₗ[ℝ] H) (r 0) k := by
    have e : x 0 + w - x k = w - (x k - x 0) := by abel
    rw [e]
    exact Submodule.sub_mem _ hw (h.sub_mem_krylovSubspace k)
  have hle := quadratic_le_add_of_inner_eq_zero hAs (inner_map_self_nonneg_of_pos hA) hf
    (d := x 0 + w - x k) (by rw [← h.r_eq]; exact h.inner_r_eq_zero_of_mem_krylovSubspace hA hAs hd)
  rwa [add_sub_cancel] at hle

/-- **The polynomial form of the optimality of the conjugate gradient method** [NW, (5.29),
(5.30)][NW]: for the solution `x⋆` of `A x⋆ = b` and every polynomial `Q` of degree `≤ k` with
`Q 0 = 1`, the error `e k = x k - x⋆` satisfies `‖e k‖²_A ≤ ‖Q(A) e 0‖²_A`, where
`‖z‖²_A = ⟪A z, z⟫` ((5.27)). -/
theorem inner_sub_le_inner_aeval (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) {xs : H} (hxs : A xs = b)
    {k : ℕ} {Q : ℝ[X]} (hQk : Q.natDegree ≤ k) (hQ0 : Q.eval 0 = 1) :
    ⟪A (x k - xs), x k - xs⟫_ℝ ≤
      ⟪A (aeval (A : H →ₗ[ℝ] H) Q (x 0 - xs)), aeval (A : H →ₗ[ℝ] H) Q (x 0 - xs)⟫_ℝ := by
  set f : H → ℝ := fun z ↦ ⟪A z, z⟫_ℝ / 2 - ⟪b, z⟫_ℝ with hf
  have hQne : Q ≠ 0 := by rintro rfl; simp at hQ0
  -- `Q = 1 + X q` with `deg q < k`
  set q := Q.divX
  have hqdeg : q.degree < k :=
    (degree_divX_lt hQne).trans_le ((degree_le_natDegree).trans (by exact_mod_cast hQk))
  have hQq : Q = X * q + C 1 := by
    rw [← hQ0, ← coeff_zero_eq_eval_zero, X_mul_divX_add]
  set w := aeval (A : H →ₗ[ℝ] H) q (r 0)
  have hw : w ∈ krylovSubspace (A : H →ₗ[ℝ] H) (r 0) k := mem_krylovSubspace_iff.2 ⟨q, hqdeg, rfl⟩
  have hkey : x 0 + w - xs = aeval (A : H →ₗ[ℝ] H) Q (x 0 - xs) := by
    rw [hQq, mul_comm, map_add, aeval_C, map_mul, aeval_X, LinearMap.add_apply,
      mul_apply_eq_comp]
    simp only [ContinuousLinearMap.coe_coe, map_sub, hxs, Algebra.algebraMap_eq_smul_one,
      one_smul, one_apply_eq_self, w, h.r_zero]
    abel
  have hle := h.le_add_of_mem_krylovSubspace hA hAs (fun z ↦ rfl) hw (f := f)
  have e1 := quadratic_sub_eq hAs (fun z ↦ rfl) hxs (x k) (f := f)
  have e2 := quadratic_sub_eq hAs (fun z ↦ rfl) hxs (x 0 + w) (f := f)
  rw [hkey] at e2
  linarith

end IsCGRun

end CG

/-! ### Eigenvalue bounds -/

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- In an orthonormal basis of eigenvectors of a symmetric `T`, the coordinates of `Q(T) u` are
those of `u` multiplied by `Q (λ i)`. -/
theorem repr_aeval_eigenvectorBasis {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric) {n : ℕ}
    (hn : finrank ℝ H = n) (Q : ℝ[X]) (u : H) (i : Fin n) :
    (hT.eigenvectorBasis hn).repr (aeval T Q u) i =
      Q.eval (hT.eigenvalues hn i) * (hT.eigenvectorBasis hn).repr u i := by
  induction Q using Polynomial.induction_on generalizing u with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂, add_mul]
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, ih,
      hT.eigenvectorBasis_apply_self_apply]
    simp only [eval_mul, eval_X, RCLike.ofReal_real_eq_id, id_eq]
    ring

/-- `⟪T u, u⟫ = ∑ λ i c i²` in an orthonormal basis of eigenvectors of a symmetric `T`. -/
theorem inner_map_self_eq_sum_eigenvalues {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric) {n : ℕ}
    (hn : finrank ℝ H = n) (u : H) :
    ⟪T u, u⟫_ℝ = ∑ i, hT.eigenvalues hn i * (hT.eigenvectorBasis hn).repr u i ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner (T u) u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, ← OrthonormalBasis.repr_apply_apply, ← OrthonormalBasis.repr_apply_apply,
    hT.eigenvectorBasis_apply_self_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- **The spectral bound behind [NW, (5.33)][NW]**: for a symmetric positive semidefinite `T` and a
polynomial `Q` with `|Q μ| ≤ M` at every eigenvalue `μ` of `T`,
`⟪T (Q(T) e), Q(T) e⟫ ≤ M² ⟪T e, e⟫`. -/
theorem inner_map_aeval_le_of_abs_eval_le {T : H →ₗ[ℝ] H} (hT : T.IsSymmetric)
    (hT0 : ∀ z, 0 ≤ ⟪T z, z⟫_ℝ) {Q : ℝ[X]} {M : ℝ}
    (hQ : ∀ μ, Module.End.HasEigenvalue T μ → |Q.eval μ| ≤ M) (e : H) :
    ⟪T (aeval T Q e), aeval T Q e⟫_ℝ ≤ M ^ 2 * ⟪T e, e⟫_ℝ := by
  rw [inner_map_self_eq_sum_eigenvalues hT rfl, inner_map_self_eq_sum_eigenvalues hT rfl,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [repr_aeval_eigenvectorBasis]
  have hμ := hT.hasEigenvalue_eigenvalues rfl i
  have h0 : 0 ≤ hT.eigenvalues rfl i :=
    eigenvalue_nonneg_of_nonneg hμ fun z ↦ by rw [RCLike.re_to_real, real_inner_comm]; exact hT0 z
  have hQM : Q.eval (hT.eigenvalues rfl i) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQ _ hμ) 2
  have := mul_le_mul_of_nonneg_left hQM
    (mul_nonneg h0 (sq_nonneg ((hT.eigenvectorBasis rfl).repr e i)))
  nlinarith

/-- An affine polynomial `a - c X` has degree at most `1`. -/
theorem natDegree_C_sub_C_mul_X_le (a c : ℝ) : (C a - C c * X).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

/-- The polynomial `∏ τ ∈ s, (1 - X / τ)`, which is `1` at `0` and vanishes on `s \ {0}`. -/
noncomputable def oneSubDivProd (s : Finset ℝ) : ℝ[X] :=
  ∏ τ ∈ s, (1 - C τ⁻¹ * X)

/-- `∏ τ ∈ s, (1 - X / τ)` has degree at most `#s`. -/
theorem natDegree_oneSubDivProd_le (s : Finset ℝ) : (oneSubDivProd s).natDegree ≤ s.card := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun τ _ ↦ show (1 - C τ⁻¹ * X).natDegree ≤ 1 by
    rw [← C_1]; exact natDegree_C_sub_C_mul_X_le 1 _).trans ?_
  simp

/-- `∏ τ ∈ s, (1 - X / τ)` is `1` at `0`. -/
@[simp]
theorem eval_zero_oneSubDivProd (s : Finset ℝ) : (oneSubDivProd s).eval 0 = 1 := by
  simp [oneSubDivProd, eval_prod]

/-- `∏ τ ∈ s, (1 - X / τ)` vanishes at the nonzero `μ ∈ s`. -/
theorem eval_oneSubDivProd_eq_zero {s : Finset ℝ} {μ : ℝ} (hμ : μ ∈ s) (hμ0 : μ ≠ 0) :
    (oneSubDivProd s).eval μ = 0 := by
  rw [oneSubDivProd, eval_prod]
  exact Finset.prod_eq_zero hμ (by simp [hμ0])

/-- `|∏ τ ∈ s, (1 - μ / τ)| ≤ 1` if `0 ≤ μ ≤ 2 τ` for all `τ ∈ s`. -/
theorem abs_eval_oneSubDivProd_le_one {s : Finset ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : ∀ τ ∈ s, μ ≤ 2 * τ) : |(oneSubDivProd s).eval μ| ≤ 1 := by
  rw [oneSubDivProd, eval_prod, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun τ hτ ↦ ?_
  have h2 := hs τ hτ
  rcases eq_or_lt_of_le hμ with rfl | hμ'
  · simp
  have hτ0 : 0 < τ := by linarith
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [abs_le]
  constructor
  · rw [← div_eq_inv_mul, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hτ0]; linarith
  · have : 0 ≤ τ⁻¹ * μ := by positivity
    linarith

omit [FiniteDimensional ℝ H] in
/-- The eigenvalues of a positive definite `A` are positive. -/
theorem pos_of_hasEigenvalue {A : H →L[ℝ] H} (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (A : H →ₗ[ℝ] H) μ) : 0 < μ :=
  eigenvalue_pos_of_pos hμ fun z hz ↦ by
    rw [RCLike.re_to_real, real_inner_comm]; exact hA z hz

/-- A positive definite `A` on a finite-dimensional space has a solution of `A x⋆ = b`. -/
theorem exists_apply_eq_of_pos {A : H →L[ℝ] H} (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ) (b : H) :
    ∃ xs, A xs = b := by
  have hinj : Function.Injective (A : H →ₗ[ℝ] H) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    by_contra hz0
    have := hA z hz0
    simp_all
  exact LinearMap.injective_iff_surjective.1 hinj b

/-- **A lower bound for Chebyshev polynomials** outside `[-1, 1]`: `T_k ((u + u⁻¹) / 2) ≥ u^k / 2`
for `u > 0`, from `T_k (cosh θ) = cosh (k θ)` with `θ = log u`. -/
theorem pow_div_two_le_eval_chebyshev_T {u : ℝ} (hu : 0 < u) (k : ℕ) :
    u ^ k / 2 ≤ (Chebyshev.T ℝ k).eval ((u + u⁻¹) / 2) := by
  have hc : (u + u⁻¹) / 2 = Real.cosh (Real.log u) := by
    rw [Real.cosh_eq, Real.exp_log hu, Real.exp_neg, Real.exp_log hu]
  have he : Real.exp ((k : ℤ) * Real.log u) = u ^ k := by
    rw [Int.cast_natCast, ← Real.log_pow, Real.exp_log (pow_pos hu k)]
  rw [hc, Chebyshev.T_real_cosh, Real.cosh_eq, he]
  linarith [Real.exp_pos (-((k : ℤ) * Real.log u))]

namespace IsCGRun

variable {A : H →L[ℝ] H} {b : H} {x r p : ℕ → H} (h : IsCGRun A b x r p)
  (hAs : (A : H →ₗ[ℝ] H).IsSymmetric) (hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫_ℝ)
include h hAs hA

/-- **The eigenvalue bound of the conjugate gradient method** [NW, (5.33)][NW]: for the solution
`x⋆` of `A x⋆ = b` and every polynomial `Q` of degree `≤ k` with `Q 0 = 1` and `|Q μ| ≤ M` at the
eigenvalues `μ` of `A`, `‖x k - x⋆‖²_A ≤ M² ‖x 0 - x⋆‖²_A`. -/
theorem inner_sub_le_of_abs_eval_le {xs : H} (hxs : A xs = b) {k : ℕ} {Q : ℝ[X]}
    (hQk : Q.natDegree ≤ k) (hQ0 : Q.eval 0 = 1) {M : ℝ}
    (hQ : ∀ μ, Module.End.HasEigenvalue (A : H →ₗ[ℝ] H) μ → |Q.eval μ| ≤ M) :
    ⟪A (x k - xs), x k - xs⟫_ℝ ≤ M ^ 2 * ⟪A (x 0 - xs), x 0 - xs⟫_ℝ :=
  (h.inner_sub_le_inner_aeval hA hAs hxs hQk hQ0).trans
    (inner_map_aeval_le_of_abs_eval_le hAs (inner_map_self_nonneg_of_pos hA) hQ (x 0 - xs))

/-- **Finite termination with few eigenvalues** [NW, Theorem 5.4][NW]: if the eigenvalues of the
symmetric positive definite `A` lie in a set `s` of `r ≤ k` reals (`A` has at most `r` distinct
eigenvalues), then `A (x k) = b`: the conjugate gradient method terminates in at most `r`
steps. -/
theorem apply_eq_of_card_le {s : Finset ℝ}
    (hs : ∀ μ, Module.End.HasEigenvalue (A : H →ₗ[ℝ] H) μ → μ ∈ s) {k : ℕ} (hk : s.card ≤ k) :
    A (x k) = b := by
  obtain ⟨xs, hxs⟩ := exists_apply_eq_of_pos hA b
  have hle := h.inner_sub_le_of_abs_eval_le hAs hA hxs
    ((natDegree_oneSubDivProd_le s).trans hk) (eval_zero_oneSubDivProd s) (M := 0)
    fun μ hμ ↦ by
      rw [eval_oneSubDivProd_eq_zero (hs μ hμ) (pos_of_hasEigenvalue hA hμ).ne', abs_zero]
  rw [zero_pow two_ne_zero, zero_mul] at hle
  by_contra hne
  have hne' : x k - xs ≠ 0 := fun h0 ↦ hne (by rw [sub_eq_zero.1 h0, hxs])
  exact absurd hle (not_le.2 (hA _ hne'))

/-- **The conjugate gradient method terminates in at most `n = dim H` steps** [NW, Theorem 5.3][NW]:
`A (x k) = b` for `k ≥ n`. -/
theorem apply_eq_of_finrank_le {k : ℕ} (hk : finrank ℝ H ≤ k) : A (x k) = b := by
  classical
  refine h.apply_eq_of_card_le hAs hA (s := Finset.univ.image (hAs.eigenvalues rfl)) ?_ ?_
  · intro μ hμ
    obtain ⟨i, hi⟩ := hAs.exists_eigenvalues_eq rfl hμ
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, by simpa using hi⟩
  · exact (Finset.card_image_le).trans (by simpa using hk)

/-- **The eigenvalue clustering bound** [NW, Theorem 5.5][NW] (Luenberger), in a general form: if
every eigenvalue of `A` lies in a set `s` of at most `k` reals with `c ≤ 2 τ` for `τ ∈ s`, or in
`[a, c]` with `a > 0`, then
`‖x (k + 1) - x⋆‖²_A ≤ ((c - a) / (c + a))² ‖x 0 - x⋆‖²_A`. NW's (5.35) is the case where `s`
holds the `k` largest eigenvalues, `a = λ₁` and `c = λₙ₋ₖ`. -/
theorem inner_sub_le_of_mem_or_mem_Icc {xs : H} (hxs : A xs = b) {s : Finset ℝ} {a c : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hsc : ∀ τ ∈ s, c ≤ 2 * τ)
    (hs : ∀ μ, Module.End.HasEigenvalue (A : H →ₗ[ℝ] H) μ → μ ∈ s ∨ μ ∈ Icc a c) {k : ℕ}
    (hk : s.card ≤ k) :
    ⟪A (x (k + 1) - xs), x (k + 1) - xs⟫_ℝ ≤
      ((c - a) / (c + a)) ^ 2 * ⟪A (x 0 - xs), x 0 - xs⟫_ℝ := by
  set Q : ℝ[X] := (1 - C (2 / (a + c)) * X) * oneSubDivProd s
  have hQk : Q.natDegree ≤ k + 1 := by
    refine (natDegree_mul_le).trans ?_
    rw [add_comm k]
    refine add_le_add (by rw [← C_1]; exact natDegree_C_sub_C_mul_X_le 1 _)
      ((natDegree_oneSubDivProd_le s).trans hk)
  have hQ0 : Q.eval 0 = 1 := by simp [Q]
  refine h.inner_sub_le_of_abs_eval_le hAs hA hxs hQk hQ0 fun μ hμ ↦ ?_
  have hμ0 := pos_of_hasEigenvalue hA hμ
  have hac' : 0 < a + c := by linarith
  rcases hs μ hμ with hμs | hμI
  · rw [show Q.eval μ = 0 by simp [Q, eval_mul, eval_oneSubDivProd_eq_zero hμs hμ0.ne'],
      abs_zero]
    exact div_nonneg (by linarith) (by linarith)
  · simp only [Q, eval_mul, eval_sub, eval_one, eval_C, eval_X, abs_mul]
    have h1 : |1 - 2 / (a + c) * μ| ≤ (c - a) / (c + a) := by
      have hne : a + c ≠ 0 := hac'.ne'
      have hne' : c + a ≠ 0 := by linarith
      have e1 : (c - a) / (c + a) - (1 - 2 / (a + c) * μ) = 2 * (μ - a) / (a + c) := by
        field_simp; ring
      have e2 : (1 - 2 / (a + c) * μ) + (c - a) / (c + a) = 2 * (c - μ) / (a + c) := by
        field_simp; ring
      have n1 : 0 ≤ 2 * (μ - a) / (a + c) := div_nonneg (by linarith [hμI.1]) hac'.le
      have n2 : 0 ≤ 2 * (c - μ) / (a + c) := div_nonneg (by linarith [hμI.2]) hac'.le
      rw [abs_le]
      constructor <;> linarith
    have h2 : |(oneSubDivProd s).eval μ| ≤ 1 :=
      abs_eval_oneSubDivProd_le_one hμ0.le fun τ hτ ↦ (hμI.2.trans (hsc τ hτ))
    calc |1 - 2 / (a + c) * μ| * |(oneSubDivProd s).eval μ| ≤ (c - a) / (c + a) * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = (c - a) / (c + a) := mul_one _

/-- **Luenberger's eigenvalue bound** [NW, Theorem 5.5, (5.35)][NW] in NW's form: with the
eigenvalues `λ₁ ≤ ⋯ ≤ λₙ` of `A` (Mathlib's `LinearMap.IsSymmetric.eigenvalues` lists them in
decreasing order, so `λₙ₋ₖ` is `eigenvalues k` and `λ₁` is `eigenvalues (n - 1)`),
`‖x (k + 1) - x⋆‖²_A ≤ ((λₙ₋ₖ - λ₁) / (λₙ₋ₖ + λ₁))² ‖x 0 - x⋆‖²_A` for `k < n`. -/
theorem inner_sub_le_eigenvalues {xs : H} (hxs : A xs = b) {n : ℕ} (hn : finrank ℝ H = n)
    {k : ℕ} (hk : k < n) :
    ⟪A (x (k + 1) - xs), x (k + 1) - xs⟫_ℝ ≤
      ((hAs.eigenvalues hn ⟨k, hk⟩ - hAs.eigenvalues hn ⟨n - 1, by omega⟩) /
        (hAs.eigenvalues hn ⟨k, hk⟩ + hAs.eigenvalues hn ⟨n - 1, by omega⟩)) ^ 2 *
        ⟪A (x 0 - xs), x 0 - xs⟫_ℝ := by
  classical
  set ev := hAs.eigenvalues hn
  have hanti := hAs.eigenvalues_antitone hn
  have hpos : ∀ i, 0 < ev i := fun i ↦ pos_of_hasEigenvalue hA (hAs.hasEigenvalue_eigenvalues hn i)
  set g : ℕ → ℝ := fun j ↦ if hj : j < n then ev ⟨j, hj⟩ else 0
  refine h.inner_sub_le_of_mem_or_mem_Icc hAs hA hxs (s := (Finset.range k).image g)
    (hpos _) (hanti (Fin.mk_le_mk.2 (by omega))) ?_ ?_ ((Finset.card_image_le).trans (by simp))
  · intro τ hτ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hτ
    have hj' : j < k := Finset.mem_range.1 hj
    simp only [g, hj'.trans hk, ↓reduceDIte]
    have := hanti (show (⟨j, hj'.trans hk⟩ : Fin n) ≤ ⟨k, hk⟩ from Fin.mk_le_mk.2 hj'.le)
    linarith [hpos ⟨j, hj'.trans hk⟩]
  · intro μ hμ
    obtain ⟨i, rfl⟩ := hAs.exists_eigenvalues_eq hn hμ
    rcases Nat.lt_or_ge i.1 k with hik | hik
    · left
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hik, by simp [g, i.2, ev]⟩
    · right
      exact ⟨hanti (Fin.mk_le_mk.2 (by omega)), hanti (Fin.mk_le_mk.2 hik)⟩

/-- **The Chebyshev rate of the conjugate gradient method** [NW, (5.36)][NW]: if the eigenvalues
of `A` lie in `[a, c]` with `0 < a ≤ c` (for instance `a = λ₁`, `c = λₙ`), then with
`κ = c / a`, `‖x k - x⋆‖_A ≤ 2 ((√κ - 1) / (√κ + 1))^k ‖x 0 - x⋆‖_A`, stated for the squares
`‖z‖²_A = ⟪A z, z⟫`. The proof applies (5.33) to the shifted and scaled Chebyshev polynomial
`T_k ((c + a - 2 λ) / (c - a)) / T_k ((c + a) / (c - a))`. -/
theorem inner_sub_le_chebyshev {xs : H} (hxs : A xs = b) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hs : ∀ μ, Module.End.HasEigenvalue (A : H →ₗ[ℝ] H) μ → μ ∈ Icc a c) (k : ℕ) :
    ⟪A (x k - xs), x k - xs⟫_ℝ ≤
      (2 * ((√(c / a) - 1) / (√(c / a) + 1)) ^ k) ^ 2 * ⟪A (x 0 - xs), x 0 - xs⟫_ℝ := by
  have he0 : 0 ≤ ⟪A (x 0 - xs), x 0 - xs⟫_ℝ := inner_map_self_nonneg_of_pos hA _
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hsc : √a ≤ √c := Real.sqrt_le_sqrt hac
  have hρ : (√(c / a) - 1) / (√(c / a) + 1) = (√c - √a) / (√c + √a) := by
    rw [Real.sqrt_div' c ha.le]
    field_simp
  rw [hρ]
  have hρ0 : 0 ≤ (√c - √a) / (√c + √a) := div_nonneg (by linarith) (by linarith)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, mul_one]
    linarith
  rcases eq_or_lt_of_le hac with rfl | hac'
  · -- one eigenvalue: termination after one step
    have hx := h.apply_eq_of_card_le hAs hA (s := {a}) (k := k)
      (fun μ hμ ↦ by
        have := hs μ hμ
        rw [Finset.mem_singleton]; exact le_antisymm this.2 this.1)
      (by rw [Finset.card_singleton]; exact hk)
    rw [map_sub, hx, hxs, sub_self, inner_zero_left]
    positivity
  -- `σ = (c + a) / (c - a) = (u + u⁻¹) / 2` with `u = (√c + √a) / (√c - √a)`
  have hca : 0 < c - a := by linarith
  have hsc' : √a < √c := Real.sqrt_lt_sqrt ha.le hac'
  set u := (√c + √a) / (√c - √a) with hu_def
  have hu : 0 < u := div_pos (by linarith) (by linarith)
  set σ := (c + a) / (c - a) with hσ_def
  have hσu : σ = (u + u⁻¹) / 2 := by
    have h1 : √c ^ 2 = c := Real.sq_sqrt (by linarith)
    have h2 : √a ^ 2 = a := Real.sq_sqrt ha.le
    rw [hσ_def, hu_def, inv_div]
    have hne : √c - √a ≠ 0 := by linarith
    have hne' : √c + √a ≠ 0 := by linarith
    field_simp
    nlinarith [h1, h2]
  have hT : u ^ k / 2 ≤ (Chebyshev.T ℝ k).eval σ := hσu ▸ pow_div_two_le_eval_chebyshev_T hu k
  have hTpos : 0 < (Chebyshev.T ℝ k).eval σ := lt_of_lt_of_le (by positivity) hT
  set M := ((Chebyshev.T ℝ k).eval σ)⁻¹
  set Q : ℝ[X] := C M * (Chebyshev.T ℝ k).comp (C σ - C (2 / (c - a)) * X)
  have hQk : Q.natDegree ≤ k := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    calc k * (C σ - C (2 / (c - a)) * X).natDegree ≤ k * 1 :=
          Nat.mul_le_mul_left _ (natDegree_C_sub_C_mul_X_le _ _)
      _ = k := mul_one k
  have hQ0 : Q.eval 0 = 1 := by
    simp [Q, M, eval_comp, inv_mul_cancel₀ hTpos.ne']
  have hle := h.inner_sub_le_of_abs_eval_le hAs hA hxs hQk hQ0 (M := M) fun μ hμ ↦ by
    have hμI := hs μ hμ
    have hcne : c - a ≠ 0 := hca.ne'
    have ht : |σ - 2 / (c - a) * μ| ≤ 1 := by
      have e1 : σ - 2 / (c - a) * μ - 1 = 2 * (a - μ) / (c - a) := by
        rw [hσ_def]; field_simp; ring
      have e2 : σ - 2 / (c - a) * μ + 1 = 2 * (c - μ) / (c - a) := by
        rw [hσ_def]; field_simp; ring
      have n1 : 2 * (a - μ) / (c - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hμI.1])
        hca.le
      have n2 : 0 ≤ 2 * (c - μ) / (c - a) := div_nonneg (by linarith [hμI.2]) hca.le
      rw [abs_le]
      constructor <;> linarith
    have hTt := Chebyshev.abs_eval_T_real_le_one (k : ℤ) ht
    simp only [Q, eval_mul, eval_C, eval_comp, eval_sub, eval_X, abs_mul]
    rw [abs_of_pos (inv_pos.2 hTpos)]
    calc M * |(Chebyshev.T ℝ k).eval (σ - 2 / (c - a) * μ)| ≤ M * 1 :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hTt) (inv_pos.2 hTpos).le
      _ = M := mul_one M
  -- `M ≤ 2 ρ^k`
  have hM : M ≤ 2 * ((√c - √a) / (√c + √a)) ^ k := by
    have hinv : (√c - √a) / (√c + √a) = u⁻¹ := by rw [hu_def, inv_div]
    rw [hinv, inv_pow]
    calc M ≤ (u ^ k / 2)⁻¹ := inv_anti₀ (by positivity) hT
      _ = 2 * (u ^ k)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hM0 : 0 ≤ M := (inv_pos.2 hTpos).le
  calc ⟪A (x k - xs), x k - xs⟫_ℝ ≤ M ^ 2 * ⟪A (x 0 - xs), x 0 - xs⟫_ℝ := hle
    _ ≤ (2 * ((√c - √a) / (√c + √a)) ^ k) ^ 2 * ⟪A (x 0 - xs), x 0 - xs⟫_ℝ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM0 hM 2) he0

end IsCGRun

end Spectral

end ConvexAnalysis
