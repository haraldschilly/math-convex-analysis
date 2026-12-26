/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.BarrierMethods
public import ConvexAnalysis.SelfConcordantNewton
public import ConvexAnalysis.SmoothConvex

/-!
# Self-concordant barriers and the path-following scheme

A **self-concordant barrier** with the parameter `ν` is a standard self-concordant function `F`
(`SelfConcordant.lean`) with `⟪∇F x, u⟫² ≤ ν ⟪∇²F x u, u⟫` for all `u`. For the minimization of a
linear function `⟪c, ·⟫` over the closure of its domain, the **path-following scheme** takes one
Newton step for `t ⟪c, ·⟫ + F` after each increase of `t`. The parameter `t` can grow by the factor
`1 + γ / (β + √ν)`, so `O(√ν log (ν / ε))` Newton steps give the accuracy `ε`,
[Nesterov, Section 5.3][Nesterov].

## Main definitions

* `ConvexAnalysis.IsSelfConcordantBarrier D ν F F' A T`: `F` is a barrier with the parameter `ν` for
  `closure D`, [Nesterov, Definition 5.3.2][Nesterov]. The equivalent form (5.3.4) is
  `ConvexAnalysis.isSelfConcordantBarrier_iff`.
* `ConvexAnalysis.IsCenteringStep τ β l ξ`: the parameters for which a Newton step with factor
  `(1 + ξ)⁻¹` leads from a decrement `l ≤ τ ≤ 1/2` to one of at most `β`.
* `ConvexAnalysis.IsPathFollowingRun F' A c γ t x p q ξ`: a run of the scheme (5.3.29).

## Main statements

Examples and operations:
* `ConvexAnalysis.isSelfConcordantBarrier_neg_log`,
  `ConvexAnalysis.isSelfConcordantBarrier_neg_log_sub_quadratic`: `-log x` and the barrier of a
  convex quadratic inequality have the parameter `1`, [Nesterov, Example 5.3.1][Nesterov].
* `ConvexAnalysis.IsSelfConcordantBarrier.add`, `ConvexAnalysis.IsSelfConcordantBarrier.sum`,
  `ConvexAnalysis.IsSelfConcordantBarrier.comp_affine`: [Nesterov, Theorems 5.3.2, 5.3.3][Nesterov].
* `ConvexAnalysis.isSelfConcordantBarrier_polyhedron`: **the logarithmic barrier of a polyhedron**
  has the number of inequalities as parameter.
* `ConvexAnalysis.IsSelfConcordantOn.isSelfConcordantBarrier_neg_log_sub`: level sets of
  self-concordant functions, [Nesterov, Theorem 5.3.4][Nesterov].

Inequalities, for `x ∈ D`:
* `ConvexAnalysis.IsSelfConcordantBarrier.concaveOn_exp_neg_div`: `exp (-F / ν)` is concave,
  [Nesterov, Lemma 5.3.1][Nesterov], with the converse
  `ConvexAnalysis.IsSelfConcordantBarrier.of_concaveOn_exp_neg_div`.
* `ConvexAnalysis.IsSelfConcordantBarrier.inner_gradient_lt`,
  `ConvexAnalysis.IsSelfConcordantBarrier.inner_gradient_le`,
  `ConvexAnalysis.IsSelfConcordantBarrier.sq_div_sub_le_inner`,
  `ConvexAnalysis.IsSelfConcordantBarrier.sub_mul_log_le`: **(5.3.10)–(5.3.12)**, with the converse
  `ConvexAnalysis.IsSelfConcordantBarrier.of_sub_mul_log_le`, [Nesterov, Theorem 5.3.7][Nesterov].
* `ConvexAnalysis.IsSelfConcordantBarrier.localNorm_sub_le`: `‖y - x‖_x ≤ ν + 2 √ν` for the points
  `y ∈ closure D` with `⟪F' x, y - x⟫ ≥ 0`, [Nesterov, Theorem 5.3.8][Nesterov].
* `ConvexAnalysis.IsSelfConcordantBarrier.localNorm_sub_center_le`,
  `ConvexAnalysis.IsSelfConcordantBarrier.localNorm_center_le`: **the analytic center**,
  [Nesterov, Theorem 5.3.9, Corollary 5.3.4][Nesterov].

Path-following:
* `ConvexAnalysis.IsSelfConcordantBarrier.mul_sub_le_of_central`,
  `ConvexAnalysis.IsSelfConcordantBarrier.mul_sub_le_of_localNorm_le`: **the gap on and near the
  central path**, [Nesterov, Theorem 5.3.10][Nesterov].
* `ConvexAnalysis.IsPathFollowingRun.centered`: the iterates stay close to the central path.
* `ConvexAnalysis.IsPathFollowingRun.complexity`: **the complexity of the path-following scheme**,
  [Nesterov, Theorem 5.3.11][Nesterov], with an explicit bound.
* `ConvexAnalysis.IsSelfConcordantBarrier.exists_pathFollowing_of_localNorm_le`,
  `ConvexAnalysis.IsSelfConcordantBarrier.exists_pathFollowing`: the same for Nesterov's parameters
  (5.3.28), with the existence of runs, from an approximately centered point and, on a bounded
  domain in finite dimension, from the analytic center.

## Implementation notes

As in `SelfConcordantNewton.lean`, `H` is a real Hilbert space and there are no inverse Hessians:
`‖g‖*_x` is `‖p‖_x` for a solution `p` of `A x p = g`. The gap bounds are stated for all
`y ∈ closure D` in place of the optimal value `c⋆`, so `D` need not be bounded and the minimum need
not be attained.

*The proof of Theorem 5.3.7.* Nesterov proves item 1 by integrating `φ' ≥ φ² / ν` for
`φ t = ⟪F' (x + t (y - x)), y - x⟫`. Here (5.3.10)–(5.3.12) all follow from the tangent inequality
of the concave function `exp (-F / ν)`, `ConvexAnalysis.IsSelfConcordantBarrier.exp_neg_div_le`;
(5.3.11) comes from the product of the inequalities for `(x, y)` and `(y, x)` and holds without the
assumption `⟪F' x, y - x⟫ ≥ 0`. The strict inequality (5.3.10) needs `ν > 0`: a constant function on
`H` is a barrier with the parameter `0`. The proofs of Theorems 5.3.8 and 5.3.10 in the book use
(5.3.10) at points `y` of the closed set, where only `≤` is given by continuity; this is enough.

*Corollary 5.3.4.* The book proves it for bounded domains with the support functions of the
ellipsoids. Here `x + u` and `x - u` lie in the ellipsoid around the center for all `u` in the unit
Dikin ellipsoid at `x`, and the triangle inequality for `2 u` gives the Hessian bound (5.3.17). The
domain need not be bounded.

*Complexity.* The book states Theorem 5.3.11 with `O(·)`. The bound here is
`1 + (1 + (β + √ν) / γ) log (K ‖c‖*_{x 0} / (γ ε))` with `K = ν + (β + √ν) β / (1 - β)`. It has the
norm of `c` at the starting point; `ConvexAnalysis.IsPathFollowingRun.complexity_center` has the
norm at the analytic center used in the book. Boundedness of the domain is replaced by a coercive
Hessian at the starting point.

*Relation to other files.* `BarrierMethods.lean` has the barrier method of [NW, Section 19.6][NW]
for general convex constraints; its function `P(·; μ)` for a linear objective and a polyhedron is
`t⁻¹ (t ⟪c, ·⟫ + F)` with `μ = t⁻¹` (`ConvexAnalysis.mul_logBarrier_eq`). `InteriorPointLP.lean` has
primal–dual path-following methods for linear programs, with the analogous `O(√n log (1 / ε))`.

Left out: non-constant linear and quadratic functions are not barriers (Example 5.3.1 (1), (2)), the
barrier of an epigraph (Theorem 5.3.5, Corollary 5.3.1), implicit barriers (Theorem 5.3.6), and the
computation of an approximate analytic center (Section 5.3.5).

Mathlib has no self-concordant functions, barriers or interior-point methods, and no open pull
request covers them (searched on 2026-12-25). ReasBook (branch v4.30.0) formalizes parts of
Nesterov's Section 5.3 in finite dimension with `iteratedFDeriv`; its Theorem 5.3.11 is not complete
there, but on its later branch `book/optimization-lean432` (no `sorry` by a text search on
2026-12-26). Nothing is adapted.

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Sections 5.3.2 to 5.3.4.
* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006.

## Tags

self-concordant barrier, central path, path-following, interior-point method, analytic center,
logarithmic barrier, complexity
-/

@[expose] public section

open Set Filter Topology Real
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `F` is a **self-concordant barrier** with the parameter `ν` for the set `closure D`
[Nesterov, Definition 5.3.2][Nesterov]: a standard self-concordant function on `D` with
`⟪F' x, u⟫² ≤ ν ⟪A x u, u⟫` for all `u`, which is (5.3.6). The equivalent (5.3.4), the definition in
the book, is `ConvexAnalysis.isSelfConcordantBarrier_iff`; it contains `0 ≤ ν`. -/
structure IsSelfConcordantBarrier (D : Set H) (ν : ℝ) (F : H → ℝ) (F' : H → H) (A : H → H →L[ℝ] H)
    (T : H → H →L[ℝ] H →L[ℝ] H) : Prop extends IsSelfConcordantOn D 1 F F' A T where
  /-- The parameter is nonnegative. -/
  param_nonneg : 0 ≤ ν
  /-- The gradient is bounded by the Hessian. -/
  sq_inner_gradient_le : ∀ x ∈ D, ∀ u, ⟪F' x, u⟫_ℝ ^ 2 ≤ ν * ⟪A x u, u⟫_ℝ

/-- The definition in the book, [Nesterov, (5.3.4)][Nesterov], for a nonempty domain:
`2 ⟪F' x, u⟫ - ⟪A x u, u⟫ ≤ ν` for all `u`. -/
theorem isSelfConcordantBarrier_iff {D : Set H} {ν : ℝ} {F : H → ℝ} {F' : H → H}
    {A : H → H →L[ℝ] H} {T : H → H →L[ℝ] H →L[ℝ] H} (hD : D.Nonempty) :
    IsSelfConcordantBarrier D ν F F' A T ↔ IsSelfConcordantOn D 1 F F' A T ∧
      ∀ x ∈ D, ∀ u, 2 * ⟪F' x, u⟫_ℝ - ⟪A x u, u⟫_ℝ ≤ ν := by
  constructor
  · refine fun h ↦ ⟨h.toIsSelfConcordantOn, fun x hx u ↦ ?_⟩
    have h1 := h.sq_inner_gradient_le x hx u
    have h2 := h.inner_nonneg x hx u
    have h3 := h.param_nonneg
    have h4 : (2 * ⟪F' x, u⟫_ℝ) ^ 2 ≤ (ν + ⟪A x u, u⟫_ℝ) ^ 2 := by
      nlinarith [sq_nonneg (ν - ⟪A x u, u⟫_ℝ)]
    linarith [abs_le_of_sq_le_sq' h4 (by positivity)]
  · rintro ⟨h, h1⟩
    obtain ⟨x₀, hx₀⟩ := hD
    refine ⟨h, by simpa using h1 x₀ hx₀ 0, fun x hx u ↦ ?_⟩
    -- a quadratic function of the scaling of `u`
    have h2 : ∀ s : ℝ, 0 ≤ ⟪A x u, u⟫_ℝ * (s * s) + (-(2 * ⟪F' x, u⟫_ℝ)) * s + ν := fun s ↦ by
      have := h1 x hx (s • u)
      rw [map_smul, inner_smul_right, inner_smul_right, real_inner_smul_left] at this
      linarith
    have := discrim_le_zero h2
    rw [discrim] at this
    linarith

namespace IsSelfConcordantBarrier

variable {D : Set H} {ν : ℝ} {F : H → ℝ} {F' : H → H} {A : H → H →L[ℝ] H}
  {T : H → H →L[ℝ] H →L[ℝ] H} {x y z u v w p q r c : H}

/-! ### Operations -/

/-- The parameter can be increased. -/
theorem mono (hF : IsSelfConcordantBarrier D ν F F' A T) {ν' : ℝ} (h : ν ≤ ν') :
    IsSelfConcordantBarrier D ν' F F' A T where
  __ := hF
  param_nonneg := hF.param_nonneg.trans h
  sq_inner_gradient_le x hx u := (hF.sq_inner_gradient_le x hx u).trans
    (mul_le_mul_of_nonneg_right h (hF.inner_nonneg x hx u))

/-- The derivatives matter only on the domain. -/
theorem congr (hF : IsSelfConcordantBarrier D ν F F' A T) {F₁ : H → ℝ} {F₁' : H → H}
    {A₁ : H → H →L[ℝ] H} (h : EqOn F₁ F D) (h' : EqOn F₁' F' D) (hA : EqOn A₁ A D) :
    IsSelfConcordantBarrier D ν F₁ F₁' A₁ T where
  toIsSelfConcordantOn := hF.toIsSelfConcordantOn.congr h h' hA
  param_nonneg := hF.param_nonneg
  sq_inner_gradient_le x hx u := by rw [h' hx, hA hx]; exact hF.sq_inner_gradient_le x hx u

/-- [Nesterov, Theorem 5.3.1][Nesterov]: the function `t ⟪c, ·⟫ + F` of the path-following scheme is
standard self-concordant. -/
theorem isSelfConcordantOn_add_inner (hF : IsSelfConcordantBarrier D ν F F' A T) (c : H) (t : ℝ) :
    IsSelfConcordantOn D 1 (fun x ↦ t * ⟪c, x⟫_ℝ + F x) (fun x ↦ t • c + F' x) A T :=
  (hF.toIsSelfConcordantOn.add_inner (t • c) 0).congr
    (fun x _ ↦ by simp only [real_inner_smul_left]; ring) (fun x _ ↦ add_comm _ _) fun _ _ ↦ rfl

/-- The constants are barriers with the parameter `0` for the whole space. -/
theorem zero : IsSelfConcordantBarrier (univ : Set H) 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) where
  toIsSelfConcordantOn := .zero zero_le_one
  param_nonneg := le_rfl
  sq_inner_gradient_le _ _ _ := by simp

/-- **Multiples** `α F` with `α ≥ 1` are barriers with the parameter `α ν`. -/
theorem const_mul (hF : IsSelfConcordantBarrier D ν F F' A T) {α : ℝ} (hα : 1 ≤ α) :
    IsSelfConcordantBarrier D (α * ν) (fun x ↦ α * F x) (fun x ↦ α • F' x) (fun x ↦ α • A x)
      (fun x ↦ α • T x) where
  toIsSelfConcordantOn := (hF.toIsSelfConcordantOn.const_mul (by linarith : 0 < α)).mono
    (by rw [div_le_one (by positivity)]; exact one_le_sqrt.2 hα)
  param_nonneg := mul_nonneg (by linarith) hF.param_nonneg
  sq_inner_gradient_le x hx u := by
    change ⟪α • F' x, u⟫_ℝ ^ 2 ≤ α * ν * ⟪α • A x u, u⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_left]
    calc _ = α ^ 2 * ⟪F' x, u⟫_ℝ ^ 2 := by ring
      _ ≤ α ^ 2 * (ν * ⟪A x u, u⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (hF.sq_inner_gradient_le x hx u) (sq_nonneg α)
      _ = _ := by ring

/-- **Sums of barriers** [Nesterov, Theorem 5.3.2][Nesterov]: the parameters add. -/
theorem add {D₁ D₂ : Set H} {ν₁ ν₂ : ℝ} {F₁ F₂ : H → ℝ} {F₁' F₂' : H → H}
    {A₁ A₂ : H → H →L[ℝ] H} {T₁ T₂ : H → H →L[ℝ] H →L[ℝ] H}
    (h₁ : IsSelfConcordantBarrier D₁ ν₁ F₁ F₁' A₁ T₁)
    (h₂ : IsSelfConcordantBarrier D₂ ν₂ F₂ F₂' A₂ T₂) :
    IsSelfConcordantBarrier (D₁ ∩ D₂) (ν₁ + ν₂) (fun x ↦ F₁ x + F₂ x) (fun x ↦ F₁' x + F₂' x)
      (fun x ↦ A₁ x + A₂ x) (fun x ↦ T₁ x + T₂ x) where
  toIsSelfConcordantOn := by
    simpa only [max_self] using h₁.toIsSelfConcordantOn.add h₂.toIsSelfConcordantOn
  param_nonneg := add_nonneg h₁.param_nonneg h₂.param_nonneg
  sq_inner_gradient_le x hx u := by
    change ⟪F₁' x + F₂' x, u⟫_ℝ ^ 2 ≤ (ν₁ + ν₂) * ⟪A₁ x u + A₂ x u, u⟫_ℝ
    rw [inner_add_left, inner_add_left]
    have e1 := h₁.sq_inner_gradient_le x hx.1 u
    have e2 := h₂.sq_inner_gradient_le x hx.2 u
    have a1 := h₁.inner_nonneg x hx.1 u
    have a2 := h₂.inner_nonneg x hx.2 u
    have n1 := h₁.param_nonneg
    have n2 := h₂.param_nonneg
    set g₁ := ⟪F₁' x, u⟫_ℝ
    set g₂ := ⟪F₂' x, u⟫_ℝ
    set q₁ := ⟪A₁ x u, u⟫_ℝ
    set q₂ := ⟪A₂ x u, u⟫_ℝ
    have h : 2 * (g₁ * g₂) ≤ ν₁ * q₂ + ν₂ * q₁ := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      calc (2 * (g₁ * g₂)) ^ 2 = 4 * (g₁ ^ 2 * g₂ ^ 2) := by ring
        _ ≤ 4 * ((ν₁ * q₁) * (ν₂ * q₂)) := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (ν₁ * q₂ - ν₂ * q₁)]
    linarith

/-- **Finite sums of barriers**, [Nesterov, Theorem 5.3.2][Nesterov]. -/
theorem sum {ι : Type*} (s : Finset ι) {D : ι → Set H} {ν : ι → ℝ} {F : ι → H → ℝ}
    {F' : ι → H → H} {A : ι → H → H →L[ℝ] H} {T : ι → H → H →L[ℝ] H →L[ℝ] H}
    (h : ∀ i ∈ s, IsSelfConcordantBarrier (D i) (ν i) (F i) (F' i) (A i) (T i)) :
    IsSelfConcordantBarrier (⋂ i ∈ s, D i) (∑ i ∈ s, ν i) (fun x ↦ ∑ i ∈ s, F i x)
      (fun x ↦ ∑ i ∈ s, F' i x) (fun x ↦ ∑ i ∈ s, A i x) (fun x ↦ ∑ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, Finset.set_biInter_insert] using h1

/-- **Affine substitutions** [Nesterov, Theorem 5.3.3][Nesterov] keep the parameter. -/
theorem comp_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hF : IsSelfConcordantBarrier D ν F F' A T) (B : E →L[ℝ] H) (b : H) :
    IsSelfConcordantBarrier {x : E | B x + b ∈ D} ν (fun x ↦ F (B x + b))
      (fun x ↦ (B†) (F' (B x + b))) (fun x ↦ ((B†) ∘L A (B x + b)) ∘L B)
      (fun x ↦ ((ContinuousLinearMap.compL ℝ E H E).flip B ∘L
        ContinuousLinearMap.compL ℝ H H E (B†)) ∘L (T (B x + b) ∘L B)) where
  toIsSelfConcordantOn := hF.toIsSelfConcordantOn.comp_affine B b
  param_nonneg := hF.param_nonneg
  sq_inner_gradient_le x hx u := by
    change ⟪(B†) (F' (B x + b)), u⟫_ℝ ^ 2 ≤ ν * ⟪(B†) (A (B x + b) (B u)), u⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact hF.sq_inner_gradient_le _ hx _

/-! ### The bounds for the gradient -/

/-- [Nesterov, (5.3.5)][Nesterov]: the dual local norm of the gradient is at most `√ν`; here
`A x p = F' x`. -/
theorem localNorm_le_sqrt (hF : IsSelfConcordantBarrier D ν F F' A T) (hx : x ∈ D)
    (hp : A x p = F' x) : localNorm (A x) p ≤ √ν := by
  have h1 := hF.sq_inner_gradient_le x hx p
  rw [hF.toIsSelfConcordantOn.inner_eq_sq_localNorm hx hp,
    ← sq_localNorm (hF.inner_nonneg x hx p)] at h1
  have h0 := localNorm_nonneg (A x) p
  refine le_sqrt_of_sq_le ?_
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simpa using hF.param_nonneg
  · exact le_of_mul_le_mul_right (by nlinarith) (pow_pos h 2)

/-- `|⟪F' x, u⟫| ≤ √ν ‖u‖_x`, the square root of (5.3.6). -/
theorem abs_inner_gradient_le (hF : IsSelfConcordantBarrier D ν F F' A T) (hx : x ∈ D) (u : H) :
    |⟪F' x, u⟫_ℝ| ≤ √ν * localNorm (A x) u := by
  rw [localNorm, ← sqrt_mul hF.param_nonneg]
  exact abs_le_sqrt (hF.sq_inner_gradient_le x hx u)

/-- The tangent inequality of the concave function `exp (-F / ν)`:
`exp (-F y / ν) ≤ exp (-F x / ν) (1 - ⟪F' x, y - x⟫ / ν)`. The bounds (5.3.10)–(5.3.12) follow from
it. -/
theorem exp_neg_div_le (hF : IsSelfConcordantBarrier D ν F F' A T) (hν : 0 < ν) (hx : x ∈ D)
    (hy : y ∈ D) :
    exp (-F y / ν) ≤ exp (-F x / ν) * (1 - ⟪F' x, y - x⟫_ℝ / ν) := by
  set d := y - x with hd
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ D := fun t ht ↦ hF.convex.add_smul_sub_mem hx hy ht
  set φ : ℝ → ℝ := fun t ↦ ⟪F' (x + t • d), d⟫_ℝ with hφ
  set ψ : ℝ → ℝ := fun t ↦ exp (-F (x + t • d) / ν) with hψ
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ t * (-φ t / ν)) t := fun t ht ↦ by
    have e1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have e2' := (hF.hasGradientAt _ (hz t ht)).hasFDerivAt.comp_hasDerivAt t e1
    have e2 : HasDerivAt (fun t : ℝ ↦ F (x + t • d)) (φ t) t := e2'
    exact (e2.neg.div_const ν).exp
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ ψ t * (-φ t / ν))
      (ψ t * (-φ t / ν) * (-φ t / ν) + ψ t * (-⟪A (x + t • d) d, d⟫_ℝ / ν)) t := fun t ht ↦
    (h1 t ht).mul ((hasDerivAt_inner_apply_add_smul
      (hF.hasFDerivAt_gradient _ (hz t ht))).neg.div_const ν)
  have h3 : AntitoneOn (fun t ↦ ψ t * (-φ t / ν)) (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (h2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h2 t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
        have h4 := hF.sq_inner_gradient_le _ (hz t (interior_subset ht)) d
        have h5 : ψ t * (-φ t / ν) * (-φ t / ν) + ψ t * (-⟪A (x + t • d) d, d⟫_ℝ / ν) =
            ψ t * ((φ t ^ 2 - ν * ⟪A (x + t • d) d, d⟫_ℝ) / ν ^ 2) := by field_simp; ring
        rw [h5]
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h4) (sq_nonneg ν))
  have h6 : AntitoneOn (fun t ↦ ψ t - t * (ψ 0 * (-φ 0 / ν))) (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ ((h1 t ht).sub ((hasDerivAt_id t).mul_const _)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((h1 t (interior_subset ht)).sub
        ((hasDerivAt_id t).mul_const _)).hasDerivWithinAt) fun t ht ↦ by
        have := h3 (left_mem_Icc.2 zero_le_one) (interior_subset ht) (interior_subset ht).1
        simp only at this
        linarith
  have h7 := h6 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [ψ, φ, d, zero_smul, add_zero, one_smul, add_sub_cancel, zero_mul, sub_zero, one_mul]
    at h7
  calc _ ≤ exp (-F x / ν) + exp (-F x / ν) * (-⟪F' x, y - x⟫_ℝ / ν) := by linarith
    _ = _ := by ring

/-- **The gradient of a barrier** [Nesterov, Theorem 5.3.7][Nesterov], (5.3.10):
`⟪F' x, y - x⟫ < ν` for `x, y ∈ D`. The hypothesis `ν > 0` is needed: a constant function is a
barrier with the parameter `0`. -/
theorem inner_gradient_lt (hF : IsSelfConcordantBarrier D ν F F' A T) (hν : 0 < ν) (hx : x ∈ D)
    (hy : y ∈ D) : ⟪F' x, y - x⟫_ℝ < ν := by
  have h : 0 < 1 - ⟪F' x, y - x⟫_ℝ / ν := (mul_pos_iff_of_pos_left (exp_pos (-F x / ν))).1
    ((exp_pos _).trans_le (hF.exp_neg_div_le hν hx hy))
  rw [sub_pos, div_lt_one hν] at h
  exact h

/-- (5.3.10) for the closed set: `⟪F' x, y - x⟫ ≤ ν` for `x ∈ D`, `y ∈ closure D`. This is what the
proofs of [Nesterov, Theorems 5.3.8 and 5.3.10][Nesterov] use. -/
theorem inner_gradient_le (hF : IsSelfConcordantBarrier D ν F F' A T) (hx : x ∈ D)
    (hy : y ∈ closure D) : ⟪F' x, y - x⟫_ℝ ≤ ν := by
  have hc : IsClosed {y : H | ⟪F' x, y - x⟫_ℝ ≤ ν} := isClosed_le (by fun_prop) continuous_const
  refine closure_minimal (fun y hy ↦ ?_) hc hy
  change ⟪F' x, y - x⟫_ℝ ≤ ν
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact ((hF.mono (by linarith : ν ≤ ν + ε)).inner_gradient_lt
    (by linarith [hF.param_nonneg]) hx hy).le

/-- [Nesterov, Theorem 5.3.7][Nesterov], (5.3.12):
`F x - ν log (1 - ⟪F' x, y - x⟫ / ν) ≤ F y`. -/
theorem sub_mul_log_le (hF : IsSelfConcordantBarrier D ν F F' A T) (hν : 0 < ν) (hx : x ∈ D)
    (hy : y ∈ D) : F x - ν * log (1 - ⟪F' x, y - x⟫_ℝ / ν) ≤ F y := by
  have h0 : 0 < 1 - ⟪F' x, y - x⟫_ℝ / ν := by
    rw [sub_pos, div_lt_one hν]
    exact hF.inner_gradient_lt hν hx hy
  have h1 := log_le_log (exp_pos _) (hF.exp_neg_div_le hν hx hy)
  rw [log_mul (exp_pos _).ne' h0.ne', log_exp, log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hν.le
  rw [mul_add, mul_div_cancel₀ _ hν.ne', mul_div_cancel₀ _ hν.ne'] at h2
  linarith

/-- The inequality behind (5.3.11) and the converse of (5.3.12): if (5.3.12) holds for the pairs
`(x, y)` and `(y, x)`, in the form of the tangent inequality of `exp (-F / ν)`, then
`ν ⟪g, d⟫ ≤ ⟪g', d⟫ (ν - ⟪g, d⟫)`. -/
private theorem mul_le_mul_sub_of_exp {a b g g' : ℝ} (hν : 0 < ν) (ha : 0 < a) (hb : 0 < b)
    (h1 : b ≤ a * (1 - g / ν)) (h2 : a ≤ b * (1 + g' / ν)) : ν * g ≤ g' * (ν - g) := by
  have e1 : 0 < 1 - g / ν := pos_of_mul_pos_right (hb.trans_le h1) ha.le
  have h3 : a * 1 ≤ a * ((1 - g / ν) * (1 + g' / ν)) := by
    have e2 : 0 ≤ 1 + g' / ν := (pos_of_mul_pos_right (ha.trans_le h2) hb.le).le
    have := mul_le_mul_of_nonneg_right h1 e2
    linarith
  have h4 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h3 ha) (sq_nonneg ν)
  have h5 : ν ^ 2 * ((1 - g / ν) * (1 + g' / ν)) = (ν - g) * (ν + g') := by field_simp
  rw [h5] at h4
  linarith

/-- [Nesterov, Theorem 5.3.7][Nesterov], (5.3.11):
`⟪F' x, y - x⟫² / (ν - ⟪F' x, y - x⟫) ≤ ⟪F' y - F' x, y - x⟫`. Nesterov assumes
`⟪F' x, y - x⟫ ≥ 0`; this is not needed. -/
theorem sq_div_sub_le_inner (hF : IsSelfConcordantBarrier D ν F F' A T) (hν : 0 < ν) (hx : x ∈ D)
    (hy : y ∈ D) :
    ⟪F' x, y - x⟫_ℝ ^ 2 / (ν - ⟪F' x, y - x⟫_ℝ) ≤ ⟪F' y - F' x, y - x⟫_ℝ := by
  have h2 := hF.exp_neg_div_le hν hy hx
  have e : 1 - ⟪F' y, x - y⟫_ℝ / ν = 1 + ⟪F' y, y - x⟫_ℝ / ν := by
    rw [← neg_sub y x, inner_neg_right]; ring
  rw [e] at h2
  have h3 := mul_le_mul_sub_of_exp hν (exp_pos _) (exp_pos _) (hF.exp_neg_div_le hν hx hy) h2
  rw [div_le_iff₀ (sub_pos.2 (hF.inner_gradient_lt hν hx hy)), inner_sub_left]
  linarith

/-- [Nesterov, Lemma 5.3.1][Nesterov]: `exp (-F / ν)` is concave on the domain; for a parameter
`p ≥ ν` use `ConvexAnalysis.IsSelfConcordantBarrier.mono`. -/
theorem concaveOn_exp_neg_div (hF : IsSelfConcordantBarrier D ν F F' A T) (hν : 0 < ν) :
    ConcaveOn ℝ D fun x ↦ exp (-F x / ν) := by
  refine neg_convexOn_iff.1 (convexOn_of_forall_add_inner_le
    (f' := fun x ↦ (exp (-F x / ν) / ν) • F' x) hF.convex fun x hx y hy ↦ ?_)
  have := hF.exp_neg_div_le hν hx hy
  simp only [Pi.neg_apply, real_inner_smul_left]
  have e : exp (-F x / ν) * (1 - ⟪F' x, y - x⟫_ℝ / ν) =
    exp (-F x / ν) - exp (-F x / ν) / ν * ⟪F' x, y - x⟫_ℝ := by ring
  linarith

/-- **Characterization of barriers** [Nesterov, Theorem 5.3.7][Nesterov], item 2: a standard
self-concordant function with (5.3.12) for all `x, y ∈ D` with `⟪F' x, y - x⟫ < ν`, where the
logarithm is defined, is a `ν`-self-concordant barrier. The bound (5.3.10) then holds for all
`x, y ∈ D`. -/
theorem of_sub_mul_log_le (hF : IsSelfConcordantOn D 1 F F' A T) (hν : 0 < ν)
    (h : ∀ x ∈ D, ∀ y ∈ D, ⟪F' x, y - x⟫_ℝ < ν →
      F x - ν * log (1 - ⟪F' x, y - x⟫_ℝ / ν) ≤ F y) :
    IsSelfConcordantBarrier D ν F F' A T where
  toIsSelfConcordantOn := hF
  param_nonneg := hν.le
  sq_inner_gradient_le x hx u := by
    -- the tangent inequality of `exp (-F / ν)`
    have key : ∀ x ∈ D, ∀ y ∈ D, ⟪F' x, y - x⟫_ℝ < ν →
        exp (-F y / ν) ≤ exp (-F x / ν) * (1 - ⟪F' x, y - x⟫_ℝ / ν) := fun x hx y hy hxy ↦ by
      have h0 : 0 < 1 - ⟪F' x, y - x⟫_ℝ / ν := by
        rwa [sub_pos, div_lt_one hν]
      rw [← exp_log h0, ← exp_add, exp_le_exp, div_add' _ _ _ hν.ne']
      gcongr
      linarith [h x hx y hy hxy]
    set g := ⟪F' x, u⟫_ℝ
    have hx0 : x + (0 : ℝ) • u ∈ D := by simpa using hx
    have hc : ContinuousAt (fun s : ℝ ↦ x + s • u) 0 := by fun_prop
    have hd := hasDerivAt_inner_apply_add_smul (hF.hasFDerivAt_gradient _ hx0)
    have e0 : x + (0 : ℝ) • u = x := by simp
    have h5 : Tendsto (fun s : ℝ ↦ ⟪F' (x + s • u), u⟫_ℝ) (𝓝[>] 0) (𝓝 g) := by
      have := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [g] using this
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    -- the logarithms are defined for small `s`
    have h6 : ∀ᶠ s : ℝ in 𝓝[>] 0, s * g < ν :=
      (hid.mul_const g).eventually_lt_const (by simpa using hν)
    have h7 : ∀ᶠ s : ℝ in 𝓝[>] 0, -(s * ⟪F' (x + s • u), u⟫_ℝ) < ν :=
      (hid.mul h5).neg.eventually_lt_const (by simpa using hν)
    -- the difference quotients of the gradient
    have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, g * ⟪F' (x + s • u), u⟫_ℝ ≤
        ν * (s⁻¹ * (⟪F' (x + s • u), u⟫_ℝ - g)) := by
      filter_upwards [(hc.eventually (hF.isOpen.mem_nhds hx0)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin, h6, h7] with s hs (hs0 : 0 < s) hs6 hs7
      have e' : ⟪F' (x + s • u), x - (x + s • u)⟫_ℝ = -(s * ⟪F' (x + s • u), u⟫_ℝ) := by
        rw [show x - (x + s • u) = -(s • u) by abel, inner_neg_right, inner_smul_right]
      have k1 := key x hx _ hs (by rwa [add_sub_cancel_left, inner_smul_right])
      have k2 := key _ hs x hx (by rwa [e'])
      rw [add_sub_cancel_left, inner_smul_right] at k1
      have e : 1 - ⟪F' (x + s • u), x - (x + s • u)⟫_ℝ / ν =
          1 + s * ⟪F' (x + s • u), u⟫_ℝ / ν := by
        rw [e']; ring
      rw [e] at k2
      have k3 := mul_le_mul_sub_of_exp hν (exp_pos _) (exp_pos _) k1 k2
      have k4 : g * ⟪F' (x + s • u), u⟫_ℝ * (s * s) ≤
          ν * (⟪F' (x + s • u), u⟫_ℝ - g) * s := by linarith
      rw [← mul_assoc, mul_comm ν, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hs0]
      exact le_of_mul_le_mul_right (by linarith) hs0
    have h4 : Tendsto (fun s : ℝ ↦ s⁻¹ * (⟪F' (x + s • u), u⟫_ℝ - g)) (𝓝[>] 0)
        (𝓝 ⟪A x u, u⟫_ℝ) := by
      have := hd.tendsto_slope_zero_right
      simpa [g] using this
    have := le_of_tendsto_of_tendsto (h5.const_mul g) (h4.const_mul ν) h3
    simpa [sq] using this

/-- **The converse of [Nesterov, Lemma 5.3.1][Nesterov]**: a standard self-concordant function for
which `exp (-F / ν)` is concave is a `ν`-self-concordant barrier. -/
theorem of_concaveOn_exp_neg_div (hF : IsSelfConcordantOn D 1 F F' A T) (hν : 0 < ν)
    (hc : ConcaveOn ℝ D fun x ↦ exp (-F x / ν)) : IsSelfConcordantBarrier D ν F F' A T := by
  have key : ∀ x ∈ D, ∀ y ∈ D,
      exp (-F y / ν) ≤ exp (-F x / ν) * (1 - ⟪F' x, y - x⟫_ℝ / ν) := by
    intro x hx y hy
    have hd : HasDerivAt (fun s : ℝ ↦ exp (-F (x + s • (y - x)) / ν))
        (exp (-F x / ν) * (-⟪F' x, y - x⟫_ℝ / ν)) 0 := by
      have e1 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
      have h0 : HasFDerivAt F (InnerProductSpace.toDual ℝ H (F' x)) (x + (0 : ℝ) • (y - x)) := by
        simpa using (hF.hasGradientAt x hx).hasFDerivAt
      have e2' := h0.comp_hasDerivAt (0 : ℝ) e1
      have e2 : HasDerivAt (fun t : ℝ ↦ F (x + t • (y - x))) ⟪F' x, y - x⟫_ℝ 0 := e2'
      simpa using (e2.neg.div_const ν).exp
    have hs := hd.tendsto_slope_zero_right
    refine le_of_sub_nonneg ?_
    have := ge_of_tendsto hs (b := exp (-F y / ν) - exp (-F x / ν)) (by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      have := hc.2 hx hy (by linarith [hs.2] : 0 ≤ 1 - s) hs.1.le (by ring)
      rw [show (1 - s) • x + s • y = x + s • (y - x) by module] at this
      simp only [smul_eq_mul, zero_add, zero_smul, add_zero] at this ⊢
      rw [← div_eq_inv_mul, le_div_iff₀ hs.1]
      linarith)
    have e : exp (-F x / ν) * (1 - ⟪F' x, y - x⟫_ℝ / ν) =
      exp (-F x / ν) + exp (-F x / ν) * (-⟪F' x, y - x⟫_ℝ / ν) := by ring
    linarith
  refine .of_sub_mul_log_le hF hν fun x hx y hy hxy ↦ ?_
  have h1 : 0 < 1 - ⟪F' x, y - x⟫_ℝ / ν := by rwa [sub_pos, div_lt_one hν]
  have k := log_le_log (exp_pos _) (key x hx y hy)
  rw [log_mul (exp_pos _).ne' h1.ne', log_exp, log_exp] at k
  have h2 := mul_le_mul_of_nonneg_left k hν.le
  rw [mul_add, mul_div_cancel₀ _ hν.ne', mul_div_cancel₀ _ hν.ne'] at h2
  linarith

/-- **Recession directions** [Nesterov, Corollary 5.3.2][Nesterov], (5.3.13): if `D` contains the
ray `x + t h`, `t ≥ 0`, then `‖h‖_x ≤ -⟪F' x, h⟫`. Nesterov assumes this for the rays from all
points of `D`; by convexity it follows for them, up to the closure. -/
theorem localNorm_le_neg_inner (hF : IsSelfConcordantBarrier D ν F F' A T) (hx : x ∈ D) {h : H}
    (hh : ∀ t : ℝ, 0 ≤ t → x + t • h ∈ D) : localNorm (A x) h ≤ -⟪F' x, h⟫_ℝ := by
  -- the parallel rays are in the closure
  have hc : ∀ y ∈ D, ∀ t : ℝ, 0 ≤ t → y + t • h ∈ closure D := fun y hy t ht ↦ by
    have hl : Tendsto (fun s : ℝ ↦ y + s • (x - y) + t • h) (𝓝[>] 0) (𝓝 (y + t • h)) := by
      have : Continuous fun s : ℝ ↦ y + s • (x - y) + t • h := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    have := hF.convex hy (hh (t / s) (div_nonneg ht hs.1.le)) (by linarith [hs.2] : 0 ≤ 1 - s)
      hs.1.le (by ring)
    rwa [smul_add, smul_smul, mul_div_cancel₀ _ hs.1.ne', ← add_assoc,
      show (1 - s) • y + s • x = y + s • (x - y) by module] at this
  have h1 : ∀ y ∈ D, ⟪F' y, h⟫_ℝ ≤ 0 := fun y hy ↦ by
    by_contra! h0
    have ht : 0 ≤ (ν + 1) / ⟪F' y, h⟫_ℝ := by have := hF.param_nonneg; positivity
    have h2 := hF.inner_gradient_le hy (hc y hy _ ht)
    rw [add_sub_cancel_left, inner_smul_right, div_mul_cancel₀ _ h0.ne'] at h2
    linarith
  simpa using hF.toIsSelfConcordantOn.localNorm_le_of_forall_inner_nonpos hx h1

/-- (5.3.14) for `y ∈ D`. -/
private theorem apply_add_smul_le_of_mem (hF : IsSelfConcordantBarrier D ν F F' A T) (hx : x ∈ D)
    (hy : y ∈ D) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    F (x + α • (y - x)) ≤ F x - ν * log (1 - α) := by
  -- for a positive parameter, by concavity of `exp (-F / ν)`
  have key : ∀ ν : ℝ, 0 < ν → IsSelfConcordantBarrier D ν F F' A T →
      F (x + α • (y - x)) ≤ F x - ν * log (1 - α) := fun ν hν hF ↦ by
    have h2 := (hF.concaveOn_exp_neg_div hν).2 hx hy (by linarith : 0 ≤ 1 - α) h0 (by ring)
    rw [show (1 - α) • x + α • y = x + α • (y - x) by module] at h2
    simp only [smul_eq_mul] at h2
    have h3 : (1 - α) * exp (-F x / ν) ≤ exp (-F (x + α • (y - x)) / ν) := by
      have := mul_nonneg h0 (exp_pos (-F y / ν)).le
      linarith
    have h4 := log_le_log (mul_pos (by linarith) (exp_pos _)) h3
    rw [log_mul (by linarith) (exp_pos _).ne', log_exp, log_exp] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 hν.le
    rw [mul_add, mul_div_cancel₀ _ hν.ne', mul_div_cancel₀ _ hν.ne'] at h5
    linarith
  have hl : Tendsto (fun ε : ℝ ↦ F x - (ν + ε) * log (1 - α)) (𝓝[>] 0)
      (𝓝 (F x - ν * log (1 - α))) := by
    have : Continuous fun ε : ℝ ↦ F x - (ν + ε) * log (1 - α) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  exact key _ (by linarith [hF.param_nonneg]) (hF.mono (by linarith))

/-- [Nesterov, Corollary 5.3.3][Nesterov], (5.3.14): `F (x + α (y - x)) ≤ F x - ν log (1 - α)` for
`x ∈ D`, `y ∈ closure D` and `0 ≤ α < 1`. -/
theorem apply_add_smul_le (hF : IsSelfConcordantBarrier D ν F F' A T) (hx : x ∈ D)
    (hy : y ∈ closure D) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    F (x + α • (y - x)) ≤ F x - ν * log (1 - α) := by
  have hz : x + α • (y - x) ∈ D := by
    have := hF.convex.add_smul_sub_mem_interior' (x := y) (y := x) hy
      (by rwa [hF.isOpen.interior_eq]) (t := 1 - α) ⟨by linarith, by linarith⟩
    rw [hF.isOpen.interior_eq] at this
    convert this using 1
    module
  have hc : ContinuousAt (fun y ↦ F (x + α • (y - x))) y :=
    ContinuousAt.comp (f := fun y ↦ x + α • (y - x)) (hF.hasGradientAt _ hz).continuousAt
      (by fun_prop)
  have : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  exact le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun y hy ↦ hF.apply_add_smul_le_of_mem hx hy h0 h1)

/-- **The domain in the local norm** [Nesterov, Theorem 5.3.8][Nesterov], (5.3.16): if `x ∈ D`,
`y ∈ closure D` and `⟪F' x, y - x⟫ ≥ 0`, then `‖y - x‖_x ≤ ν + 2 √ν`. -/
theorem localNorm_sub_le (hF : IsSelfConcordantBarrier D ν F F' A T) (hx : x ∈ D)
    (hy : y ∈ closure D) (h : 0 ≤ ⟪F' x, y - x⟫_ℝ) :
    localNorm (A x) (y - x) ≤ ν + 2 * √ν := by
  set d := y - x with hd
  set r := localNorm (A x) d with hr
  have hr0 : 0 ≤ r := localNorm_nonneg _ _
  have hν := hF.param_nonneg
  -- the bound at the point `x + α d`
  have key : ∀ α ∈ Ioo (0 : ℝ) 1, (1 - α) * (α * r ^ 2) ≤ ν * (1 + α * r) := fun α hα ↦ by
    have hz : x + α • d ∈ D := by
      have := hF.convex.add_smul_sub_mem_interior' (x := y) (y := x) hy
        (by rwa [hF.isOpen.interior_eq]) (t := 1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩
      rw [hF.isOpen.interior_eq] at this
      convert this using 1
      rw [hd]
      module
    have h1 := hF.sq_div_one_add_le_inner hx hz
    rw [add_sub_cancel_left, inner_smul_right, localNorm_smul, abs_of_pos hα.1, ← hr, one_mul,
      div_le_iff₀ (by have := hα.1; positivity), inner_sub_left] at h1
    have h2 := hF.inner_gradient_le hz hy
    rw [show y - (x + α • d) = (1 - α) • d by rw [hd]; module, inner_smul_right] at h2
    have h3 : α * r ^ 2 ≤ ⟪F' (x + α • d), d⟫_ℝ * (1 + α * r) := by
      refine le_of_mul_le_mul_left ?_ hα.1
      have := mul_nonneg (mul_nonneg hα.1.le h) (show 0 ≤ 1 + α * r by have := hα.1; positivity)
      linarith
    calc (1 - α) * (α * r ^ 2) ≤ (1 - α) * (⟪F' (x + α • d), d⟫_ℝ * (1 + α * r)) :=
          mul_le_mul_of_nonneg_left h3 (by linarith [hα.2])
      _ = (1 - α) * ⟪F' (x + α • d), d⟫_ℝ * (1 + α * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by have := hα.1; positivity)
  set s := √ν with hs
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = ν := sq_sqrt hν
  rcases hs0.eq_or_lt with h0 | h0
  · -- `ν = 0`
    rw [← h0] at hs2 ⊢
    have := key (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [← hs2] at this ⊢
    nlinarith
  by_contra! hlt
  have hsr : s < r := by nlinarith
  have hrpos : 0 < r := h0.trans hsr
  have h1 := key (s / r) ⟨by positivity, (div_lt_one hrpos).2 hsr⟩
  have e1 : (1 - s / r) * (s / r * r ^ 2) = (r - s) * s := by field_simp
  have e2 : s / r * r = s := by field_simp
  rw [e1, e2, ← hs2] at h1
  have h2 : r - s ≤ s * (1 + s) := le_of_mul_le_mul_right (by linarith) h0
  rw [← hs2] at hlt
  linarith

/-- **The analytic center** [Nesterov, Theorem 5.3.9][Nesterov]: if `xF` minimizes the barrier
([Nesterov, Definition 5.3.3][Nesterov]), then `closure D` lies in the ellipsoid
`‖x - xF‖_{xF} ≤ ν + 2 √ν`. By `ConvexAnalysis.IsSelfConcordantOn.mem_closure_of_localNorm_le` it
contains the ellipsoid `‖x - xF‖_{xF} ≤ 1`. -/
theorem localNorm_sub_center_le (hF : IsSelfConcordantBarrier D ν F F' A T) {xF : H}
    (hxF : xF ∈ D) (hmin : IsMinOn F D xF) (hx : x ∈ closure D) :
    localNorm (A xF) (x - xF) ≤ ν + 2 * √ν :=
  hF.localNorm_sub_le hxF hx (by simp [hF.gradient_eq_zero hxF hmin])

/-- **The Hessian at the analytic center** [Nesterov, Corollary 5.3.4][Nesterov], (5.3.17):
`‖u‖_{xF} ≤ (ν + 2 √ν) ‖u‖_x` for all `x ∈ D`. Boundedness of `D` is not needed. -/
theorem localNorm_center_le (hF : IsSelfConcordantBarrier D ν F F' A T) {xF : H}
    (hxF : xF ∈ D) (hmin : IsMinOn F D xF) (hx : x ∈ D) (u : H) :
    localNorm (A xF) u ≤ (ν + 2 * √ν) * localNorm (A x) u := by
  set R := ν + 2 * √ν with hR
  have hR0 : 0 ≤ R := add_nonneg hF.param_nonneg (by positivity)
  -- vectors in the Dikin ellipsoid at `x`
  have key : ∀ u, localNorm (A x) u < 1 → localNorm (A xF) u ≤ R := fun u hu ↦ by
    have h1 : x + u ∈ D := hF.mem_of_localNorm_lt hx (by simpa using hu)
    have h2 : x - u ∈ D := hF.mem_of_localNorm_lt hx (by simpa using hu)
    have h3 := hF.localNorm_sub_center_le hxF hmin (subset_closure h1)
    have h4 := hF.localNorm_sub_center_le hxF hmin (subset_closure h2)
    have h5 := ConvexAnalysis.localNorm_sub_le (hF.isSymmetric hxF) (hF.inner_nonneg xF hxF)
      (x + u - xF) (x - u - xF)
    rw [show x + u - xF - (x - u - xF) = (2 : ℝ) • u by module, localNorm_smul,
      abs_of_pos two_pos] at h5
    linarith
  have h0 := localNorm_nonneg (A x) u
  have hl : Tendsto (fun ε : ℝ ↦ R * (localNorm (A x) u + ε)) (𝓝[>] 0)
      (𝓝 (R * localNorm (A x) u)) := by
    have : Continuous fun ε : ℝ ↦ R * (localNorm (A x) u + ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  have hs : 0 < localNorm (A x) u + ε := by linarith
  have h1 := key ((localNorm (A x) u + ε)⁻¹ • u) (by
    rw [localNorm_smul, abs_of_pos (inv_pos.2 hs), inv_mul_lt_iff₀ hs]
    linarith)
  rwa [localNorm_smul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs, mul_comm] at h1

/-- [Nesterov, Corollary 5.3.4][Nesterov] for the dual norms: if `A x p = v = A xF q`, then
`‖v‖*_x ≤ (ν + 2 √ν) ‖v‖*_{xF}`. -/
theorem dual_localNorm_le_center (hF : IsSelfConcordantBarrier D ν F F' A T) {xF : H}
    (hxF : xF ∈ D) (hmin : IsMinOn F D xF) (hx : x ∈ D) (hpq : A x p = A xF q) :
    localNorm (A x) p ≤ (ν + 2 * √ν) * localNorm (A xF) q := by
  refine localNorm_le_mul_of_apply_eq (hF.isSymmetric hxF) (hF.inner_nonneg xF hxF)
    (hF.inner_nonneg x hx) (add_nonneg hF.param_nonneg (by positivity)) (fun u ↦ ?_) hpq.symm
  rw [← sq_localNorm (hF.inner_nonneg xF hxF u), ← sq_localNorm (hF.inner_nonneg x hx u),
    ← mul_pow]
  exact pow_le_pow_left₀ (localNorm_nonneg _ _) (hF.localNorm_center_le hxF hmin hx u) 2

/-! ### The central path -/

/-- [Nesterov, Theorem 5.3.10][Nesterov], (5.3.23): a point `z` of the central path,
`t c + F' z = 0`, satisfies `t (⟪c, z⟫ - ⟪c, y⟫) ≤ ν` for all `y ∈ closure D`. -/
theorem mul_sub_le_of_central (hF : IsSelfConcordantBarrier D ν F F' A T) {t : ℝ} (hz : z ∈ D)
    (h0 : t • c + F' z = 0) (hy : y ∈ closure D) : t * (⟪c, z⟫_ℝ - ⟪c, y⟫_ℝ) ≤ ν := by
  have h1 := hF.inner_gradient_le hz hy
  rw [eq_neg_of_add_eq_zero_right h0, inner_neg_left, real_inner_smul_left, inner_sub_right] at h1
  linarith

/-- [Nesterov, Theorem 5.3.10][Nesterov], (5.3.24): if `x` is approximately centered,
`A x r = t c + F' x` with `‖r‖_x ≤ β < 1`, (5.3.22), then
`t (⟪c, x⟫ - ⟪c, y⟫) ≤ ν + (β + √ν) β / (1 - β)` for all `y ∈ closure D`. The Hessian is assumed
coercive at a point of the domain, for the existence of the point `x*(t)` of the central path. -/
theorem mul_sub_le_of_localNorm_le (hF : IsSelfConcordantBarrier D ν F F' A T) {t β μ : ℝ}
    {x₀ : H} (hx₀ : x₀ ∈ D) (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x₀ v, v⟫_ℝ) (hx : x ∈ D)
    (hr : A x r = t • c + F' x) (hβ : localNorm (A x) r ≤ β) (hβ1 : β < 1) (hy : y ∈ closure D) :
    t * (⟪c, x⟫_ℝ - ⟪c, y⟫_ℝ) ≤ ν + (β + √ν) * β / (1 - β) := by
  have hf := hF.isSelfConcordantOn_add_inner c t
  obtain ⟨m, hm, hmA⟩ := hf.exists_coercive hx₀ hx hμ hA
  have h1 : 1 * localNorm (A x) r < 1 := by linarith
  obtain ⟨z, hz, hmin⟩ := hf.exists_isMinOn hx hm hmA hr h1
  have h2 := hF.mul_sub_le_of_central hz (hf.gradient_eq_zero hz hmin) hy
  have h3 := hf.localNorm_le_decrement_div hx hz hmin hr h1
  have hr0 := localNorm_nonneg (A x) r
  have h4 : localNorm (A x) (z - x) ≤ β / (1 - β) := by
    refine h3.trans ?_
    rw [one_mul]
    gcongr
    linarith
  have h5 := (abs_le.1 (hf.abs_inner_le hx hr (z - x))).1
  have h6 := (abs_le.1 (hF.abs_inner_gradient_le hx (z - x))).2
  rw [inner_add_left, real_inner_smul_left, inner_sub_right c] at h5
  have h7 : (localNorm (A x) r + √ν) * localNorm (A x) (z - x) ≤ (β + √ν) * (β / (1 - β)) := by
    have := localNorm_nonneg (A x) (z - x)
    have := add_nonneg (hr0.trans hβ) (sqrt_nonneg ν)
    gcongr
  rw [← mul_div_assoc] at h7
  linarith

/-- [Nesterov, Lemma 5.3.2][Nesterov], (5.3.27): if `x` is approximately centered,
`A x r = t c + F' x` with `‖r‖_x ≤ β`, then `t ‖c‖*_x ≤ β + √ν`; here `A x q = c`. -/
theorem mul_dual_localNorm_le (hF : IsSelfConcordantBarrier D ν F F' A T) {t β : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ D) (hq : A x q = c) (hr : A x r = t • c + F' x) (hβ : localNorm (A x) r ≤ β) :
    t * localNorm (A x) q ≤ β + √ν := by
  have h1 : A x (r - t • q) = F' x := by rw [map_sub, map_smul, hq, hr, add_sub_cancel_left]
  have h2 := hF.localNorm_le_sqrt hx h1
  have h3 := ConvexAnalysis.localNorm_sub_le (hF.isSymmetric hx) (hF.inner_nonneg x hx) r
    (r - t • q)
  rw [sub_sub_cancel, localNorm_smul, abs_of_nonneg ht] at h3
  linarith

end IsSelfConcordantBarrier

/-! ### Examples of barriers -/

/-- **The barrier of a level set** [Nesterov, Theorem 5.3.4][Nesterov]: if `f` is self-concordant
with the constant `M`, `M² (β - f x) ≤ L` where `f x < β`, and `ν ≥ 1 + L`, then `-ν log (β - f)` is
a `ν`-self-concordant barrier with the domain `{x ∈ D | f x < β}`. With a lower bound `f⋆` of `f`
one can take Nesterov's `L = M² (β - f⋆)`,
`ConvexAnalysis.IsSelfConcordantOn.isSelfConcordantBarrier_neg_log_sub_of_le`. -/
theorem IsSelfConcordantOn.isSelfConcordantBarrier_neg_log_sub {D : Set H} {M : ℝ} {f : H → ℝ}
    {f' : H → H} {A : H → H →L[ℝ] H} {T : H → H →L[ℝ] H →L[ℝ] H}
    (hf : IsSelfConcordantOn D M f f' A T) {β L ν : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ D, f x < β → M ^ 2 * (β - f x) ≤ L) (hν : 1 + L ≤ ν) :
    IsSelfConcordantBarrier {x ∈ D | f x < β} ν (fun x ↦ ν * -log (β - f x))
      (fun x ↦ ν • (β - f x)⁻¹ • f' x)
      (fun x ↦ ν • ((β - f x)⁻¹ • A x + ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x)))
      (ν • fderiv ℝ fun x ↦ (β - f x)⁻¹ • A x +
        ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x)) where
  toIsSelfConcordantOn := by
    refine ((hf.neg_log_sub hL0 hL).const_mul (by linarith : 0 < ν)).mono ?_
    rw [div_le_one (sqrt_pos.2 (by linarith))]
    exact sqrt_le_sqrt hν
  param_nonneg := by linarith
  sq_inner_gradient_le x hx u := by
    have h := hf.sq_inner_neg_log_sub_le hx.1 hx.2 u
    set B := (β - f x)⁻¹ • A x + ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x)
    set g := (β - f x)⁻¹ • f' x
    change ⟪ν • g, u⟫_ℝ ^ 2 ≤ ν * ⟪ν • B u, u⟫_ℝ
    rw [real_inner_smul_left g, real_inner_smul_left (B u), mul_pow, ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg ν)

/-- [Nesterov, Theorem 5.3.4][Nesterov] with Nesterov's parameter `ν ≥ 1 + M² (β - f⋆)` for a lower
bound `f⋆ ≤ β` of `f`. -/
theorem IsSelfConcordantOn.isSelfConcordantBarrier_neg_log_sub_of_le {D : Set H} {M : ℝ}
    {f : H → ℝ} {f' : H → H} {A : H → H →L[ℝ] H} {T : H → H →L[ℝ] H →L[ℝ] H}
    (hf : IsSelfConcordantOn D M f f' A T) {β fs ν : ℝ} (hfs : ∀ x ∈ D, fs ≤ f x) (hβ : fs ≤ β)
    (hν : 1 + M ^ 2 * (β - fs) ≤ ν) :
    IsSelfConcordantBarrier {x ∈ D | f x < β} ν (fun x ↦ ν * -log (β - f x))
      (fun x ↦ ν • (β - f x)⁻¹ • f' x)
      (fun x ↦ ν • ((β - f x)⁻¹ • A x + ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x)))
      (ν • fderiv ℝ fun x ↦ (β - f x)⁻¹ • A x +
        ((β - f x)⁻¹) ^ 2 • (innerSL ℝ (f' x)).smulRight (f' x)) :=
  hf.isSelfConcordantBarrier_neg_log_sub (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hβ))
    (fun x hx _ ↦ by have := hfs x hx; gcongr) hν

/-- **The logarithmic barrier of a half-space** `-log (b - ⟪a, x⟫)` has the parameter `1`. -/
theorem isSelfConcordantBarrier_neg_log_sub_inner (a : H) (b : ℝ) :
    IsSelfConcordantBarrier {x | ⟪a, x⟫_ℝ < b} 1 (fun x ↦ -log (b - ⟪a, x⟫_ℝ))
      (fun x ↦ (b - ⟪a, x⟫_ℝ)⁻¹ • a)
      (fun x ↦ ((b - ⟪a, x⟫_ℝ)⁻¹) ^ 2 • (innerSL ℝ a).smulRight a)
      (fderiv ℝ fun x ↦ ((b - ⟪a, x⟫_ℝ)⁻¹) ^ 2 • (innerSL ℝ a).smulRight a) where
  toIsSelfConcordantOn := isSelfConcordantOn_neg_log_sub_inner a b
  param_nonneg := zero_le_one
  sq_inner_gradient_le x _ u := by
    change _ ≤ 1 * ⟪((b - ⟪a, x⟫_ℝ)⁻¹) ^ 2 • (⟪a, u⟫_ℝ • a), u⟫_ℝ
    simp only [real_inner_smul_left]
    exact le_of_eq (by ring)

/-- **The logarithm** `-log x` is a barrier for `[0, ∞)` with the parameter `1`,
[Nesterov, Example 5.3.1 (3)][Nesterov]. -/
theorem isSelfConcordantBarrier_neg_log :
    IsSelfConcordantBarrier (Ioi (0 : ℝ)) 1 (fun x ↦ -log x) (fun x ↦ -x⁻¹)
      (fun x ↦ (x⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ)
      (fderiv ℝ fun x : ℝ ↦ (x⁻¹) ^ 2 • ContinuousLinearMap.id ℝ ℝ) where
  toIsSelfConcordantOn := isSelfConcordantOn_neg_log
  param_nonneg := zero_le_one
  sq_inner_gradient_le x _ u := by
    simp
    exact le_of_eq (by ring)

/-- **The logarithmic barrier of a convex quadratic inequality** `⟪a, x⟫ + ⟪S x, x⟫ / 2 ≤ b`, for
example of an ellipsoid, has the parameter `1`, [Nesterov, Example 5.3.1 (4)][Nesterov]. The domain
is the set with `<`; its closure is the set with `≤` if there is a strictly feasible point. -/
theorem isSelfConcordantBarrier_neg_log_sub_quadratic (a : H) (b : ℝ) {S : H →L[ℝ] H}
    (hS : (S : H →ₗ[ℝ] H).IsSymmetric) (hS0 : ∀ u, 0 ≤ ⟪S u, u⟫_ℝ) :
    IsSelfConcordantBarrier {x : H | ⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ < b} 1
      (fun x ↦ -log (b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ)))
      (fun x ↦ (b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹ • (a + S x))
      (fun x ↦ (b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹ • S +
        ((b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹) ^ 2 • (innerSL ℝ (a + S x)).smulRight (a + S x))
      (fderiv ℝ fun x ↦ (b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹ • S +
        ((b - (⟪a, x⟫_ℝ + 1 / 2 * ⟪S x, x⟫_ℝ))⁻¹) ^ 2 •
          (innerSL ℝ (a + S x)).smulRight (a + S x)) where
  toIsSelfConcordantOn := isSelfConcordantOn_neg_log_sub_quadratic a b hS hS0
  param_nonneg := zero_le_one
  sq_inner_gradient_le x hx u := by
    rw [one_mul]
    have h := (isSelfConcordantOn_quadratic a 0 hS hS0).sq_inner_neg_log_sub_le (mem_univ x)
      (β := b) (by simpa using hx) u
    simpa only [add_zero] using h

/-- **The logarithmic barrier of a polyhedron** `{x | ⟪a i, x⟫ ≤ b i for all i}`: the function
`-∑ i, log (b i - ⟪a i, x⟫)` is a self-concordant barrier whose parameter is the number of
inequalities. The domain is the set with `<`; its closure is the polyhedron if there is a strictly
feasible point, `ConvexAnalysis.closure_ofPred_forall_inner_lt`. -/
theorem isSelfConcordantBarrier_polyhedron {ι : Type*} [Fintype ι] (a : ι → H) (b : ι → ℝ) :
    IsSelfConcordantBarrier {x | ∀ i, ⟪a i, x⟫_ℝ < b i} (Fintype.card ι)
      (fun x ↦ ∑ i, -log (b i - ⟪a i, x⟫_ℝ))
      (fun x ↦ ∑ i, (b i - ⟪a i, x⟫_ℝ)⁻¹ • a i)
      (fun x ↦ ∑ i, ((b i - ⟪a i, x⟫_ℝ)⁻¹) ^ 2 • (innerSL ℝ (a i)).smulRight (a i))
      (fun x ↦ ∑ i, fderiv ℝ
        (fun x ↦ ((b i - ⟪a i, x⟫_ℝ)⁻¹) ^ 2 • (innerSL ℝ (a i)).smulRight (a i)) x) := by
  have h := IsSelfConcordantBarrier.sum Finset.univ fun i _ ↦
    isSelfConcordantBarrier_neg_log_sub_inner (a i) (b i)
  simpa [ofPred_forall] using h

omit [CompleteSpace H] in
/-- The closure of `{x | ⟪a i, x⟫ < b i for all i}` is the polyhedron
`{x | ⟪a i, x⟫ ≤ b i for all i}` if there is a strictly feasible point. -/
theorem closure_ofPred_forall_inner_lt {ι : Type*} (a : ι → H) (b : ι → ℝ)
    (h : ∃ x, ∀ i, ⟪a i, x⟫_ℝ < b i) :
    closure {x | ∀ i, ⟪a i, x⟫_ℝ < b i} = {x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := by
  obtain ⟨x₀, h0⟩ := h
  refine Subset.antisymm (closure_minimal (fun x hx i ↦ (hx i).le) ?_) fun y hy ↦ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  · have ht : Tendsto (fun s : ℝ ↦ y + s • (x₀ - y)) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun s : ℝ ↦ y + s • (x₀ - y) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs i
    simp only [inner_add_right, inner_smul_right, inner_sub_right]
    nlinarith [mul_pos hs.1 (sub_pos.2 (h0 i)),
      mul_nonneg (sub_nonneg.2 hs.2.le) (sub_nonneg.2 (hy i))]

omit [CompleteSpace H] in
/-- **Two conventions**: for the linear objective `⟪c, ·⟫` over a polyhedron, `t` times the barrier
function `P(·; μ)` of [NW, (19.44)][NW] with `μ = 1 / t` is the function `t ⟪c, ·⟫ + F` of the
path-following scheme. -/
theorem mul_logBarrier_eq {ι : Type*} [Fintype ι] (a : ι → H) (b : ι → ℝ) (c x : H) {t : ℝ}
    (ht : t ≠ 0) :
    t * logBarrier (fun x ↦ ⟪c, x⟫_ℝ) (fun i x ↦ b i - ⟪a i, x⟫_ℝ) t⁻¹ x =
      t * ⟪c, x⟫_ℝ + ∑ i, -log (b i - ⟪a i, x⟫_ℝ) := by
  rw [logBarrier, mul_sub, ← mul_assoc, mul_inv_cancel₀ ht, one_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-! ### The path-following scheme -/

/-- The **centering steps** of the path-following scheme. A Newton step with factor `(1 + ξ)⁻¹`, for
a standard self-concordant function and a point with decrement `l ≤ τ`, leads to a decrement of at
most `β` in the three cases of [Nesterov, Theorem 5.2.2][Nesterov]: the standard step `ξ = 0`, the
damped step `ξ = l`, and the intermediate step `ξ = l² / (1 + l)`, with the condition on `τ` and `β`
from the respective bound. The predicate is meant for `τ ≤ 1/2`, as in
`ConvexAnalysis.IsSelfConcordantOn.centeringStep`. Nesterov's scheme (5.3.29) uses the intermediate
step. -/
def IsCenteringStep (τ β l ξ : ℝ) : Prop :=
  ξ = 0 ∧ τ ^ 2 / (1 - τ) ^ 2 ≤ β ∨ ξ = l ∧ τ ^ 2 * (1 + 1 / (1 + τ)) ≤ β ∨
    ξ = l ^ 2 / (1 + l) ∧ τ ^ 2 * (1 + τ + τ / (1 + τ + τ ^ 2)) ≤ β

/-- **Nesterov's parameters** (5.3.28), `τ = 0.29`, `β = 0.1263` (the book has `β ≈ 0.126`), for the
intermediate step; the step parameter of the scheme is `γ = τ - β = 0.1637` with `1 / γ < 6.11`. -/
theorem isCenteringStep_intermediate (l : ℝ) :
    IsCenteringStep 0.29 0.1263 l (l ^ 2 / (1 + l)) :=
  .inr (.inr ⟨rfl, by norm_num⟩)

/-- The parameters `τ = 1/4`, `β = 1/9`, `γ = 5/36` for the standard Newton step. -/
theorem isCenteringStep_newton (l : ℝ) : IsCenteringStep (1 / 4) (1 / 9) l 0 :=
  .inl ⟨rfl, by norm_num⟩

/-- The parameters `τ = 1/4`, `β = 9/80`, `γ = 11/80` for the damped Newton step. -/
theorem isCenteringStep_damped (l : ℝ) : IsCenteringStep (1 / 4) (9 / 80) l l :=
  .inr (.inl ⟨rfl, by norm_num⟩)

/-- The decrement bound `β` of a centering step is positive if `0 < τ < 1`. -/
theorem IsCenteringStep.pos {τ β l ξ : ℝ} (h : IsCenteringStep τ β l ξ) (hτ : 0 < τ) (hτ1 : τ < 1) :
    0 < β := by
  have h2 : 0 < 1 - τ := by linarith
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> exact lt_of_lt_of_le (by positivity) h

/-- **One centering step** [Nesterov, Theorem 5.2.2][Nesterov]: for a standard self-concordant
function, a point `x` with decrement `‖p‖_x ≤ τ ≤ 1/2` and a centering step, the new point is in the
domain and its decrement is at most `β`. -/
theorem IsSelfConcordantOn.centeringStep {D : Set H} {f : H → ℝ} {f' : H → H} {A : H → H →L[ℝ] H}
    {T : H → H →L[ℝ] H →L[ℝ] H} {x p : H} {τ β ξ : ℝ} (hf : IsSelfConcordantOn D 1 f f' A T)
    (hx : x ∈ D) (hp : A x p = f' x) (hτ : localNorm (A x) p ≤ τ) (hτ1 : τ ≤ 1 / 2)
    (hξ : IsCenteringStep τ β (localNorm (A x) p) ξ) :
    x - (1 + ξ)⁻¹ • p ∈ D ∧ ∀ q, A (x - (1 + ξ)⁻¹ • p) q = f' (x - (1 + ξ)⁻¹ • p) →
      localNorm (A (x - (1 + ξ)⁻¹ • p)) q ≤ β := by
  have h0 := localNorm_nonneg (A x) p
  have hτ0 := h0.trans hτ
  rcases hξ with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hξ, h⟩
  · simp only [add_zero, inv_one, one_smul]
    have h1 : 1 * localNorm (A x) p < 1 := by linarith
    refine ⟨hf.newton_mem hx h1, fun q hq ↦ (hf.newton_decrement_le hx hp h1 hq).trans
      (le_trans ?_ h)⟩
    rw [one_mul, one_mul]
    have : 0 < 1 - τ := by linarith
    gcongr
  · have h1 := hf.dampedNewton_mem hx p
    have h2 := fun q hq ↦ hf.dampedNewton_decrement_le hx hp (q := q) hq
    rw [one_mul] at h1 h2
    refine ⟨h1, fun q hq ↦ (h2 q hq).trans (le_trans ?_ h)⟩
    rw [one_mul]
    set l := localNorm (A x) p
    have h3 : l ^ 2 / (1 + l) ≤ τ ^ 2 / (1 + τ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg h0 hτ0, mul_nonneg (mul_nonneg h0 hτ0) (sub_nonneg.2 hτ),
        mul_nonneg (add_nonneg h0 hτ0) (sub_nonneg.2 hτ)]
    calc _ = l ^ 2 + l ^ 2 / (1 + l) := by ring
      _ ≤ τ ^ 2 + τ ^ 2 / (1 + τ) := by gcongr
      _ = _ := by ring
  · refine ⟨hf.intermediateNewton_mem hx (by simpa using hξ), fun q hq ↦
      (hf.intermediateNewton_decrement_le hx hp ?_ (by simpa using hξ) hq).trans (le_trans ?_ h)⟩
    · rw [one_mul]
      have a1 : localNorm (A x) p ≤ 1 / 2 := by linarith
      have a2 : localNorm (A x) p ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
      have a3 : localNorm (A x) p ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      linarith
    · rw [one_mul, one_mul]
      set l := localNorm (A x) p
      have h3 : l / (1 + l + l ^ 2) ≤ τ / (1 + τ + τ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : l * τ ≤ 1 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 this)]
      gcongr

/-- A run of the **path-following scheme** [Nesterov, (5.3.29)][Nesterov] for `min ⟪c, x⟫` over
`closure D`: `t₀ = 0`, `t₊ = t + γ / ‖c‖*_x` and
`x₊ = x - (1 + ξ)⁻¹ (A x)⁻¹ (t₊ c + F' x)`. The solutions `q k` of `A (x k) (q k) = c` and `p k` of
`A (x k) (p k) = t (k + 1) c + F' (x k)` are part of the data, so `‖c‖*_x = ‖q‖_x`. -/
structure IsPathFollowingRun (F' : H → H) (A : H → H →L[ℝ] H) (c : H) (γ : ℝ) (t : ℕ → ℝ)
    (x p q : ℕ → H) (ξ : ℕ → ℝ) : Prop where
  /-- The parameter starts with `0`. -/
  t_zero : t 0 = 0
  /-- `q k` represents `c` in the local metric. -/
  apply_dual : ∀ k, A (x k) (q k) = c
  /-- The update of the parameter. -/
  t_succ : ∀ k, t (k + 1) = t k + γ / localNorm (A (x k)) (q k)
  /-- `p k` is the Newton direction for the new parameter. -/
  apply_newton : ∀ k, A (x k) (p k) = t (k + 1) • c + F' (x k)
  /-- The step. -/
  x_succ : ∀ k, x (k + 1) = x k - (1 + ξ k)⁻¹ • p k

section Runs

variable {D : Set H} {ν : ℝ} {F : H → ℝ} {F' : H → H} {A : H → H →L[ℝ] H}
  {T : H → H →L[ℝ] H →L[ℝ] H} {c : H} {β γ μ : ℝ} {t : ℕ → ℝ} {x p q : ℕ → H} {ξ : ℕ → ℝ}

/-- **The decrement for the new parameter**: if `‖t c + F' x‖*_x ≤ β` and `t' = t + γ / ‖c‖*_x`,
then `‖t' c + F' x‖*_x ≤ β + |γ|`, [Nesterov, Section 5.3.4][Nesterov]. -/
theorem IsSelfConcordantBarrier.localNorm_le_add_abs (hF : IsSelfConcordantBarrier D ν F F' A T)
    {t t' : ℝ} {x r q p : H} (hx : x ∈ D) (hr : A x r = t • c + F' x)
    (hrβ : localNorm (A x) r ≤ β) (hq : A x q = c) (ht : t' = t + γ / localNorm (A x) q)
    (hp : A x p = t' • c + F' x) : localNorm (A x) p ≤ β + |γ| := by
  set L := localNorm (A x) q with hL
  have hL0 : 0 ≤ L := localNorm_nonneg _ _
  have e : A x p = A x (r + (γ / L) • q) := by
    rw [map_add, map_smul, hr, hq, hp, ht, add_smul]
    abel
  rw [localNorm_eq_of_apply_eq (hF.isSymmetric hx) e]
  refine (localNorm_add_le (hF.isSymmetric hx) (hF.inner_nonneg _ hx) _ _).trans ?_
  rw [localNorm_smul, abs_div, abs_of_nonneg hL0, ← hL]
  have : |γ| / L * L ≤ |γ| := by
    rcases hL0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_mul_cancel₀ _ h.ne']
  linarith

/-- **One step of the path-following scheme** [Nesterov, Section 5.3.4][Nesterov]: let `x` be
approximately centered for `t`, `‖t c + F' x‖*_x ≤ β`, (5.3.22), and let `t' = t + γ / ‖c‖*_x`.
After a centering step for `τ = β + |γ| ≤ 1/2`, (5.3.26), the new point is in `D` and approximately
centered for `t'`. The parameter `γ` may be negative. -/
theorem IsSelfConcordantBarrier.centered_step (hF : IsSelfConcordantBarrier D ν F F' A T)
    {t t' ξ : ℝ} {x r q p : H} (hx : x ∈ D) (hr : A x r = t • c + F' x)
    (hrβ : localNorm (A x) r ≤ β) (hq : A x q = c) (ht : t' = t + γ / localNorm (A x) q)
    (hp : A x p = t' • c + F' x) (hβγ : β + |γ| ≤ 1 / 2)
    (hξ : localNorm (A x) p ≤ β + |γ| → IsCenteringStep (β + |γ|) β (localNorm (A x) p) ξ) :
    x - (1 + ξ)⁻¹ • p ∈ D ∧ ∀ r', A (x - (1 + ξ)⁻¹ • p) r' = t' • c + F' (x - (1 + ξ)⁻¹ • p) →
      localNorm (A (x - (1 + ξ)⁻¹ • p)) r' ≤ β := by
  have h1 := hF.localNorm_le_add_abs hx hr hrβ hq ht hp
  exact (hF.isSelfConcordantOn_add_inner c t').centeringStep hx hp h1 hβγ (hξ h1)

/-- **The iterates stay close to the central path** (5.3.22): if `‖F' (x 0)‖*_{x 0} ≤ β` and the
steps are centering steps for `τ = β + |γ| ≤ 1/2`, then all `x k` are in `D` and
`‖t k c + F' (x k)‖*_{x k} ≤ β`. This is (5.3.26) with [Nesterov, Lemma 5.2.2][Nesterov], applied to
the barrier. -/
theorem IsPathFollowingRun.centered (hrun : IsPathFollowingRun F' A c γ t x p q ξ)
    (hF : IsSelfConcordantBarrier D ν F F' A T) (hx₀ : x 0 ∈ D) {r₀ : H}
    (hr₀ : A (x 0) r₀ = F' (x 0)) (hβ : localNorm (A (x 0)) r₀ ≤ β) (hβγ : β + |γ| ≤ 1 / 2)
    (hξ : ∀ k, IsCenteringStep (β + |γ|) β (localNorm (A (x k)) (p k)) (ξ k)) (k : ℕ) :
    x k ∈ D ∧ ∃ r, A (x k) r = t k • c + F' (x k) ∧ localNorm (A (x k)) r ≤ β := by
  induction k with
  | zero => exact ⟨hx₀, r₀, by rw [hr₀, hrun.t_zero, zero_smul, zero_add], hβ⟩
  | succ k ih =>
    obtain ⟨hxk, r, hr, hrβ⟩ := ih
    obtain ⟨h2, h3⟩ := hF.centered_step hxk hr hrβ (hrun.apply_dual k) (hrun.t_succ k)
      (hrun.apply_newton k) hβγ fun _ ↦ hξ k
    rw [← hrun.x_succ k] at h2 h3
    -- a solution of the equation at the new point
    have h4 : A (x (k + 1)) (p (k + 1) - (t (k + 1 + 1) - t (k + 1)) • q (k + 1)) =
        t (k + 1) • c + F' (x (k + 1)) := by
      rw [map_sub, map_smul, hrun.apply_newton, hrun.apply_dual, sub_smul]
      abel
    exact ⟨h2, _, h4, h3 _ h4⟩

/-- The local norm of a solution of `A x q = c` is positive if `c ≠ 0`. -/
private theorem localNorm_pos (hf : IsSelfConcordantBarrier D ν F F' A T) {x q : H} (hx : x ∈ D)
    (hc : c ≠ 0) (hq : A x q = c) : 0 < localNorm (A x) q := by
  refine (localNorm_nonneg _ _).lt_of_ne fun h ↦ hc ?_
  have h1 := hf.toIsSelfConcordantOn.abs_inner_le hx hq c
  rw [← h, zero_mul] at h1
  exact inner_self_eq_zero.1 (abs_nonpos_iff.1 h1)

/-- **The parameter grows geometrically**, [Nesterov, Section 5.3.4][Nesterov]:
`γ / ‖c‖*_{x 0} (1 + γ / (β + √ν))^k ≤ t (k + 1)`. -/
theorem IsPathFollowingRun.le_t_succ (hrun : IsPathFollowingRun F' A c γ t x p q ξ)
    (hF : IsSelfConcordantBarrier D ν F F' A T) (hx₀ : x 0 ∈ D) {r₀ : H}
    (hr₀ : A (x 0) r₀ = F' (x 0)) (hβ : localNorm (A (x 0)) r₀ ≤ β) (hγ : 0 < γ)
    (hβγ : β + γ ≤ 1 / 2)
    (hξ : ∀ k, IsCenteringStep (β + γ) β (localNorm (A (x k)) (p k)) (ξ k)) (hc : c ≠ 0) (k : ℕ) :
    γ / localNorm (A (x 0)) (q 0) * (1 + γ / (β + √ν)) ^ k ≤ t (k + 1) := by
  have hβ0 : 0 < β := (hξ 0).pos (by linarith [(localNorm_nonneg _ _).trans hβ]) (by linarith)
  have hB : 0 < β + √ν := by positivity
  induction k with
  | zero => rw [hrun.t_succ, hrun.t_zero]; simp
  | succ k ih =>
    have hcen := hrun.centered hF hx₀ hr₀ hβ (by rwa [abs_of_pos hγ])
      (by simpa only [abs_of_pos hγ] using hξ) (k + 1)
    obtain ⟨hxk, r, hr, hrβ⟩ := hcen
    have hL := localNorm_pos hF hxk hc (hrun.apply_dual (k + 1))
    have h0 : 0 ≤ t (k + 1) := le_trans (by have := localNorm_nonneg (A (x 0)) (q 0); positivity) ih
    have h1 := hF.mul_dual_localNorm_le h0 hxk (hrun.apply_dual (k + 1)) hr hrβ
    have h2 : γ / (β + √ν) * t (k + 1) ≤ γ / localNorm (A (x (k + 1))) (q (k + 1)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hB hL]
      have := mul_le_mul_of_nonneg_left h1 hγ.le
      linarith
    calc _ = γ / localNorm (A (x 0)) (q 0) * (1 + γ / (β + √ν)) ^ k * (1 + γ / (β + √ν)) := by
          rw [pow_succ]; ring
      _ ≤ t (k + 1) * (1 + γ / (β + √ν)) := by gcongr
      _ ≤ _ := by rw [hrun.t_succ (k + 1)]; linarith

/-- **Complexity of the path-following scheme** [Nesterov, Theorem 5.3.11][Nesterov], with an
explicit constant: let `K = ν + (β + √ν) β / (1 - β)`. After
`N ≥ 1 + (1 + (β + √ν) / γ) log (K ‖c‖*_{x 0} / (γ ε))` steps, `N ≥ 1`, the point `x N` is in `D`
and `⟪c, x N⟫ ≤ ⟪c, y⟫ + ε` for all `y ∈ closure D`; and the criterion `K ≤ ε t N` for stopping
holds. The book states `N ≤ O(√ν log (ν ‖c‖*_{xF} / ε))` with the norm at the analytic center `xF`;
for this norm see `ConvexAnalysis.IsPathFollowingRun.complexity_center`. -/
theorem IsPathFollowingRun.complexity (hrun : IsPathFollowingRun F' A c γ t x p q ξ)
    (hF : IsSelfConcordantBarrier D ν F F' A T) (hx₀ : x 0 ∈ D) (hμ : 0 < μ)
    (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A (x 0) v, v⟫_ℝ) {r₀ : H}
    (hr₀ : A (x 0) r₀ = F' (x 0)) (hβ : localNorm (A (x 0)) r₀ ≤ β) (hγ : 0 < γ)
    (hβγ : β + γ ≤ 1 / 2)
    (hξ : ∀ k, IsCenteringStep (β + γ) β (localNorm (A (x k)) (p k)) (ξ k)) (hc : c ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : 1 + (1 + (β + √ν) / γ) * log ((ν + (β + √ν) * β / (1 - β)) *
      localNorm (A (x 0)) (q 0) / (γ * ε)) ≤ N) :
    x N ∈ D ∧ ν + (β + √ν) * β / (1 - β) ≤ ε * t N ∧
      ∀ y ∈ closure D, ⟪c, x N⟫_ℝ ≤ ⟪c, y⟫_ℝ + ε := by
  have hν := hF.param_nonneg
  have hβ0 : 0 < β := (hξ 0).pos (by linarith [(localNorm_nonneg _ _).trans hβ]) (by linarith)
  have hB : 0 < β + √ν := by positivity
  have hβ1 : 0 < 1 - β := by linarith
  set K := ν + (β + √ν) * β / (1 - β) with hK
  have hK0 : 0 < K := by positivity
  have hL := localNorm_pos hF hx₀ hc (hrun.apply_dual 0)
  set L := localNorm (A (x 0)) (q 0)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by lia⟩
  obtain ⟨hxN, r, hr, hrβ⟩ := hrun.centered hF hx₀ hr₀ hβ (by rwa [abs_of_pos hγ])
    (by simpa only [abs_of_pos hγ] using hξ) (n + 1)
  have h1 := hrun.le_t_succ hF hx₀ hr₀ hβ hγ hβγ hξ hc n
  -- the geometric growth beats `K L / (γ ε)`
  set a := γ / (β + √ν) with ha
  have ha0 : 0 < a := by positivity
  have h2 : 1 ≤ (1 + (β + √ν) / γ) * log (1 + a) := by
    have h3 := one_sub_inv_le_log_of_pos (show 0 < 1 + a by linarith)
    have h4 : (1 + (β + √ν) / γ) * (1 - (1 + a)⁻¹) = 1 := by
      rw [ha]; field_simp; ring
    exact h4.symm.trans_le (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h3 : log (K * L / (γ * ε)) ≤ n * log (1 + a) := by
    push_cast at hN
    have hS : 0 < 1 + (β + √ν) / γ := by positivity
    refine le_of_mul_le_mul_left ?_ hS
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h4 : K * L / (γ * ε) ≤ (1 + a) ^ n := by
    rw [← log_pow] at h3
    exact (log_le_log_iff (by positivity) (by positivity)).1 h3
  have h5 : K ≤ ε * t (n + 1) := by
    calc K = ε * (γ / L * (K * L / (γ * ε))) := by field_simp
      _ ≤ ε * (γ / L * (1 + a) ^ n) := by gcongr
      _ ≤ _ := by gcongr
  refine ⟨hxN, h5, fun y hy ↦ ?_⟩
  have h6 := hF.mul_sub_le_of_localNorm_le hx₀ hμ hA hxN hr hrβ (by linarith) hy
  have ht : 0 < t (n + 1) := by
    by_contra! h
    nlinarith
  have h7 : t (n + 1) * (⟪c, x (n + 1)⟫_ℝ - ⟪c, y⟫_ℝ) ≤ t (n + 1) * ε := by linarith
  linarith [le_of_mul_le_mul_left h7 ht]

/-- **Complexity with the norm at the analytic center** `xF`, as in
[Nesterov, Theorem 5.3.11][Nesterov]: the bound of `ConvexAnalysis.IsPathFollowingRun.complexity`
with `(1 - β) / (1 - 2 β) ‖c‖*_{xF}` in place of `‖c‖*_{x 0}`. -/
theorem IsPathFollowingRun.complexity_center (hrun : IsPathFollowingRun F' A c γ t x p q ξ)
    (hF : IsSelfConcordantBarrier D ν F F' A T) (hx₀ : x 0 ∈ D) (hμ : 0 < μ)
    (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A (x 0) v, v⟫_ℝ) {r₀ : H}
    (hr₀ : A (x 0) r₀ = F' (x 0)) (hβ : localNorm (A (x 0)) r₀ ≤ β) (hγ : 0 < γ)
    (hβγ : β + γ ≤ 1 / 2)
    (hξ : ∀ k, IsCenteringStep (β + γ) β (localNorm (A (x k)) (p k)) (ξ k)) (hc : c ≠ 0)
    {xF qF : H} (hxF : xF ∈ D) (hmin : IsMinOn F D xF) (hqF : A xF qF = c)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : 1 + (1 + (β + √ν) / γ) * log ((ν + (β + √ν) * β / (1 - β)) *
      ((1 - β) / (1 - 2 * β) * localNorm (A xF) qF) / (γ * ε)) ≤ N) :
    x N ∈ D ∧ ν + (β + √ν) * β / (1 - β) ≤ ε * t N ∧
      ∀ y ∈ closure D, ⟪c, x N⟫_ℝ ≤ ⟪c, y⟫_ℝ + ε := by
  refine hrun.complexity hF hx₀ hμ hA hr₀ hβ hγ hβγ hξ hc hε hN1 (le_trans ?_ hN)
  have hν := hF.param_nonneg
  have hβ0 : 0 < β := (hξ 0).pos (by linarith [(localNorm_nonneg _ _).trans hβ]) (by linarith)
  have hβ1 : 0 < 1 - β := by linarith
  have hL := localNorm_pos hF hx₀ hc (hrun.apply_dual 0)
  have h := hF.toIsSelfConcordantOn.dual_localNorm_le_of_decrement_le (β := β) hx₀ hxF hmin
    hr₀
    (by rwa [one_mul]) (by linarith) (hrun.apply_dual 0) hqF
  gcongr

/-- Total solutions: a sequence that satisfies the equations of the scheme where `x k ∈ D`. -/
private theorem exists_preRun (hF : IsSelfConcordantBarrier D ν F F' A T) {x₀ : H} (hx₀ : x₀ ∈ D)
    (hμ : 0 < μ) (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x₀ v, v⟫_ℝ) (ρ : ℝ → ℝ) (c : H) (γ : ℝ) :
    ∃ (t : ℕ → ℝ) (x p q : ℕ → H), x 0 = x₀ ∧ t 0 = 0 ∧
      (∀ k, t (k + 1) = t k + γ / localNorm (A (x k)) (q k)) ∧
      (∀ k, x (k + 1) = x k - (1 + ρ (localNorm (A (x k)) (p k)))⁻¹ • p k) ∧
      ∀ k, x k ∈ D → A (x k) (q k) = c ∧ A (x k) (p k) = t (k + 1) • c + F' (x k) := by
  have hsol : ∀ y g, ∃ p, y ∈ D → A y p = g := fun y g ↦ by
    by_cases hy : y ∈ D
    · obtain ⟨p, hp⟩ := hF.exists_apply_eq hx₀ hy hμ hA g
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose S hS using hsol
  -- the state `(t, x)`
  let tn : ℝ × H → ℝ := fun s ↦ s.1 + γ / localNorm (A s.2) (S s.2 c)
  let pn : ℝ × H → H := fun s ↦ S s.2 (tn s • c + F' s.2)
  let s : ℕ → ℝ × H := fun k ↦ Nat.rec (0, x₀)
    (fun _ s ↦ (tn s, s.2 - (1 + ρ (localNorm (A s.2) (pn s)))⁻¹ • pn s)) k
  exact ⟨fun k ↦ (s k).1, fun k ↦ (s k).2, fun k ↦ pn (s k), fun k ↦ S (s k).2 c, rfl, rfl,
    fun k ↦ rfl, fun k ↦ rfl, fun k hk ↦ ⟨hS _ _ hk, hS _ _ hk⟩⟩

/-- **Existence of runs**: if the Hessian is coercive at the starting point, there is a run for
every rule `ξ k = ρ (‖p k‖_{x k})` with `0 ≤ ρ l` and `l < 1 + ρ l`, for example the damped and the
intermediate step, `ρ l = l` and `ρ l = l² / (1 + l)`. The starting point need not be centered; for
the standard Newton step, `ρ = 0`, see
`ConvexAnalysis.IsSelfConcordantBarrier.exists_isPathFollowingRun_of_centered`. -/
theorem IsSelfConcordantBarrier.exists_isPathFollowingRun
    (hF : IsSelfConcordantBarrier D ν F F' A T) {x₀ : H} (hx₀ : x₀ ∈ D) (hμ : 0 < μ)
    (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x₀ v, v⟫_ℝ) {ρ : ℝ → ℝ} (hρ : ∀ l, 0 ≤ l → 0 ≤ ρ l ∧ l < 1 + ρ l)
    (c : H) (γ : ℝ) :
    ∃ (t : ℕ → ℝ) (x p q : ℕ → H), x 0 = x₀ ∧ (∀ k, x k ∈ D) ∧
      IsPathFollowingRun F' A c γ t x p q fun k ↦ ρ (localNorm (A (x k)) (p k)) := by
  obtain ⟨t, x, p, q, h0, ht0, ht, hx, hpq⟩ := exists_preRun hF hx₀ hμ hA ρ c γ
  have hD : ∀ k, x k ∈ D := fun k ↦ by
    induction k with
    | zero => rwa [h0]
    | succ k ih =>
      have := hρ _ (localNorm_nonneg (A (x k)) (p k))
      rw [hx]
      exact hF.step_mem ih this.1 (by simpa using this.2)
  exact ⟨t, x, p, q, h0, hD, ht0, fun k ↦ (hpq k (hD k)).1, ht, fun k ↦ (hpq k (hD k)).2, hx⟩

/-- **Existence of runs from an approximately centered point**: if the Hessian is coercive at `x₀`
and `‖F' x₀‖*_{x₀} ≤ β`, there is a run for every rule `ξ k = ρ (‖p k‖_{x k})` that gives centering
steps for the decrements `l ≤ β + |γ| ≤ 1/2`. This covers the standard Newton step, `ρ = 0`. -/
theorem IsSelfConcordantBarrier.exists_isPathFollowingRun_of_centered
    (hF : IsSelfConcordantBarrier D ν F F' A T) {x₀ : H} (hx₀ : x₀ ∈ D) (hμ : 0 < μ)
    (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x₀ v, v⟫_ℝ) {r₀ : H} (hr₀ : A x₀ r₀ = F' x₀)
    (hβ : localNorm (A x₀) r₀ ≤ β) (hβγ : β + |γ| ≤ 1 / 2) {ρ : ℝ → ℝ}
    (hρ : ∀ l, 0 ≤ l → l ≤ β + |γ| → IsCenteringStep (β + |γ|) β l (ρ l)) (c : H) :
    ∃ (t : ℕ → ℝ) (x p q : ℕ → H), x 0 = x₀ ∧ (∀ k, x k ∈ D) ∧
      (∀ k, localNorm (A (x k)) (p k) ≤ β + |γ|) ∧
      IsPathFollowingRun F' A c γ t x p q fun k ↦ ρ (localNorm (A (x k)) (p k)) := by
  obtain ⟨t, x, p, q, h0, ht0, ht, hx, hpq⟩ := exists_preRun hF hx₀ hμ hA ρ c γ
  have hinv : ∀ k, x k ∈ D ∧ ∃ r, A (x k) r = t k • c + F' (x k) ∧ localNorm (A (x k)) r ≤ β :=
    fun k ↦ by
      induction k with
      | zero => rw [h0]; exact ⟨hx₀, r₀, by rw [hr₀, ht0, zero_smul, zero_add], hβ⟩
      | succ k ih =>
        obtain ⟨hxk, r, hr, hrβ⟩ := ih
        obtain ⟨h2, h3⟩ := hF.centered_step hxk hr hrβ (hpq k hxk).1 (ht k) (hpq k hxk).2 hβγ
          (hρ _ (localNorm_nonneg _ _))
        rw [← hx k] at h2 h3
        obtain ⟨r', hr'⟩ := hF.exists_apply_eq hx₀ h2 hμ hA (t (k + 1) • c + F' (x (k + 1)))
        exact ⟨h2, r', hr', h3 r' hr'⟩
  refine ⟨t, x, p, q, h0, fun k ↦ (hinv k).1, fun k ↦ ?_, ht0,
    fun k ↦ (hpq k (hinv k).1).1, ht, fun k ↦ (hpq k (hinv k).1).2, hx⟩
  obtain ⟨hxk, r, hr, hrβ⟩ := hinv k
  exact hF.localNorm_le_add_abs hxk hr hrβ (hpq k hxk).1 (ht k) (hpq k hxk).2

/-- **The path-following scheme with Nesterov's parameters** (5.3.28): let the Hessian be coercive
at `x₀` and `‖F' x₀‖*_{x₀} ≤ β = 0.1263`. With `γ = 0.1637` and intermediate Newton steps, runs from
`x₀` exist, all iterates are in `D`, and `N ≥ 1 + (1 + (β + √ν) / γ) log (K ‖c‖*_{x₀} / (γ ε))`
steps give the accuracy `ε`, `K = ν + (β + √ν) β / (1 - β)`. -/
theorem IsSelfConcordantBarrier.exists_pathFollowing_of_localNorm_le
    (hF : IsSelfConcordantBarrier D ν F F' A T) {x₀ : H} (hx₀ : x₀ ∈ D) (hμ : 0 < μ)
    (hA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A x₀ v, v⟫_ℝ) {r₀ : H} (hr₀ : A x₀ r₀ = F' x₀)
    (hβ : localNorm (A x₀) r₀ ≤ 0.1263) (hc : c ≠ 0) :
    ∃ (t : ℕ → ℝ) (x p q : ℕ → H), IsPathFollowingRun F' A c 0.1637 t x p q (fun k ↦
        localNorm (A (x k)) (p k) ^ 2 / (1 + localNorm (A (x k)) (p k))) ∧
      x 0 = x₀ ∧ (∀ k, x k ∈ D) ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 1 ≤ N →
        1 + (1 + (0.1263 + √ν) / 0.1637) * log ((ν + (0.1263 + √ν) * 0.1263 / (1 - 0.1263)) *
          localNorm (A (x 0)) (q 0) / (0.1637 * ε)) ≤ N →
        ∀ y ∈ closure D, ⟪c, x N⟫_ℝ ≤ ⟪c, y⟫_ℝ + ε := by
  obtain ⟨t, x, p, q, rfl, hD, hrun⟩ := hF.exists_isPathFollowingRun hx₀ hμ hA
    (ρ := fun l ↦ l ^ 2 / (1 + l)) (fun l hl ↦ ⟨by positivity, by
      rw [← sub_pos, show 1 + l ^ 2 / (1 + l) - l = 1 / (1 + l) by field_simp; ring]
      positivity⟩) c 0.1637
  refine ⟨t, x, p, q, hrun, rfl, hD, fun ε hε N hN1 hN ↦ ?_⟩
  exact (hrun.complexity hF hx₀ hμ hA hr₀ hβ (by norm_num) (by norm_num) (fun k ↦ by
      rw [show (0.1263 + 0.1637 : ℝ) = 0.29 by norm_num]
      exact isCenteringStep_intermediate _) hc hε hN1 hN).2.2

/-- **The path-following scheme from the analytic center** on a bounded domain in finite dimension:
the analytic center exists, and the conclusions of
`ConvexAnalysis.IsSelfConcordantBarrier.exists_pathFollowing_of_localNorm_le` hold for runs that
start there. -/
theorem IsSelfConcordantBarrier.exists_pathFollowing [ProperSpace H]
    (hF : IsSelfConcordantBarrier D ν F F' A T) (hD : D.Nonempty) (hb : Bornology.IsBounded D)
    (hc : c ≠ 0) :
    ∃ (t : ℕ → ℝ) (x p q : ℕ → H), IsPathFollowingRun F' A c 0.1637 t x p q (fun k ↦
        localNorm (A (x k)) (p k) ^ 2 / (1 + localNorm (A (x k)) (p k))) ∧
      IsMinOn F D (x 0) ∧ (∀ k, x k ∈ D) ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, 1 ≤ N →
        1 + (1 + (0.1263 + √ν) / 0.1637) * log ((ν + (0.1263 + √ν) * 0.1263 / (1 - 0.1263)) *
          localNorm (A (x 0)) (q 0) / (0.1637 * ε)) ≤ N →
        ∀ y ∈ closure D, ⟪c, x N⟫_ℝ ≤ ⟪c, y⟫_ℝ + ε := by
  obtain ⟨xF, ⟨hxF, hmin⟩, -⟩ := hF.existsUnique_isMinOn_of_isBounded hD hb
  obtain ⟨μ, hμ, hA⟩ := exists_mul_norm_sq_le_of_inner_pos fun u hu ↦
    hF.inner_pos_of_isBounded hb hxF hu
  obtain ⟨t, x, p, q, hrun, rfl, h⟩ := hF.exists_pathFollowing_of_localNorm_le hxF hμ hA (r₀ := 0)
    (by rw [map_zero, hF.gradient_eq_zero hxF hmin]) (by rw [localNorm_zero]; norm_num) hc
  exact ⟨t, x, p, q, hrun, hmin, h⟩

end Runs

end ConvexAnalysis
