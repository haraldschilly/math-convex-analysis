/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.LinearProgramming
public import ConvexAnalysis.PolyhedralConjugate

/-!
# The value of a linear program as a function of the right-hand side

The optimal value of `min c ⬝ᵥ x` subject to `A x = b`, `x ≥ 0` as a function of `b`. It is a
polyhedral convex function iff the dual program is feasible, and its subgradients at `b` are the
solutions of the dual program `max b ⬝ᵥ y` subject to `yᵀ A ≤ c`: the dual solutions say how the
value changes with `b`.

## Main definitions

* `ConvexAnalysis.lpValue A c b`: the value of the linear program, in `[-∞, ∞]`.

## Main statements

* `ConvexAnalysis.isPolyhedralFun_lpValue_iff`: **the value function is polyhedral iff the dual
  program is feasible**.
* `ConvexAnalysis.mem_subdifferential_lpValue_iff`, `ConvexAnalysis.forall_lpValue_add_le_iff`:
  **the subgradients of the value function are the dual solutions**, on `EuclideanSpace ℝ m` and
  with dot products on `m → ℝ`.
* `ConvexAnalysis.eventually_inv_mul_lpValue_sub_eq`: **sensitivity**, the change of the value in a
  direction `v` is the largest `v ⬝ᵥ y` over the dual solutions `y`.
* `ConvexAnalysis.eventually_lpValue_eq_of_forall_isMaxOn_eq`: **the shadow price**, if the dual
  solution `y` is unique: the value is `b' ⬝ᵥ y` for all right-hand sides `b'` near `b`.
* `ConvexAnalysis.lpValue_eq_iSup`: strong duality, also for infeasible programs;
  `ConvexAnalysis.lpValue_eq_of_eq`: the value from a pair of feasible points with equal objective
  values; `ConvexAnalysis.exists_lpValue_eq`: a finite value is attained.
* `ConvexAnalysis.lpValue_eq_top_iff`, `ConvexAnalysis.lpValue_eq_bot_iff`: the values `⊤` and `⊥`;
  `ConvexAnalysis.effectiveDomain_lpValue`, `ConvexAnalysis.convexFun_lpValue`: the domain, and
  convexity without a hypothesis.

## Implementation notes

The program is the standard form of `ConvexAnalysis.LinearProgramming`, whose duality theorem is
used throughout. The value function is the image of the polyhedral function `c ⬝ᵥ x + ι_{x ≥ 0}`
under `A`, so its epigraph is polyhedral by `ConvexAnalysis.isPolyhedralSet_epigraph_iInf_image`.
The polyhedral form is stated on `m → ℝ`; on `EuclideanSpace ℝ m`, where subgradients are defined,
it is `ConvexAnalysis.isPolyhedralFun_lpValue_ofLp`.

The general theory is in [R, Section 29][R]: the value function of a polyhedral convex program is
polyhedral, and its negative subgradients at `0` are the Kuhn–Tucker vectors. The sensitivity
theorem of the library for convex programs is in `ConvexAnalysis.KKT`. For the value function of
the inner problems in a decomposition see `ConvexAnalysis.IsValueFunction.isPolyhedralFun`.
PaperLib has Lipschitz bounds for the value of a program in another form
(`RhsSensitivity.lean`) and derivatives along a parameter (`ParametricSensitivity.lean`); optimal
bases and ranges of the right-hand side are not treated here. Nothing is adapted, and Mathlib has no
linear programming duality (2026-12-27).

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 29.

## Tags

linear programming, value function, sensitivity analysis, shadow price, dual solution, parametric
linear programming
-/

@[expose] public section

open Set Filter Topology Matrix WithLp
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (c : n → ℝ)

/-- **The value function of a linear program**: the infimum of `c ⬝ᵥ x` over the feasible set
`A x = b`, `x ≥ 0`, as a function of the right-hand side `b`. It is `⊤` if the program is
infeasible and `⊥` if it is unbounded. -/
noncomputable def lpValue (b : m → ℝ) : EReal :=
  ⨅ (x) (_ : 0 ≤ x ∧ A *ᵥ x = b), ((c ⬝ᵥ x : ℝ) : EReal)

variable {A c} {b : m → ℝ}

/-- The value of a linear program is at most the objective value of a feasible point. -/
theorem lpValue_le {x : n → ℝ} (hx : 0 ≤ x) (hAx : A *ᵥ x = b) :
    lpValue A c b ≤ ((c ⬝ᵥ x : ℝ) : EReal) :=
  iInf₂_le (f := fun x (_ : 0 ≤ x ∧ A *ᵥ x = b) ↦ ((c ⬝ᵥ x : ℝ) : EReal)) x ⟨hx, hAx⟩

/-- The value of a linear program is less than `⊤` iff the program is feasible. -/
theorem lpValue_lt_top_iff : lpValue A c b < ⊤ ↔ ∃ x, 0 ≤ x ∧ A *ᵥ x = b := by
  simp [lpValue, iInf_lt_iff]

/-- The value of an infeasible linear program is `⊤`. -/
theorem lpValue_eq_top_iff : lpValue A c b = ⊤ ↔ ¬∃ x, 0 ≤ x ∧ A *ᵥ x = b := by
  rw [← lpValue_lt_top_iff, lt_top_iff_ne_top, not_not]

/-- **A finite value of a linear program is attained.** -/
theorem exists_lpValue_eq [Fintype m] (hbot : lpValue A c b ≠ ⊥) (htop : lpValue A c b ≠ ⊤) :
    ∃ x, 0 ≤ x ∧ A *ᵥ x = b ∧ lpValue A c b = ((c ⬝ᵥ x : ℝ) : EReal) := by
  have hr := EReal.coe_toReal htop hbot
  obtain ⟨x, ⟨hx, hAx⟩, hmin⟩ := exists_isMinOn_lp A b c
    (lpValue_lt_top_iff.1 (lt_top_iff_ne_top.2 htop)) ⟨(lpValue A c b).toReal, by
      rintro _ ⟨x, ⟨hx, hAx⟩, rfl⟩
      exact EReal.coe_le_coe_iff.1 (hr.le.trans (lpValue_le hx hAx))⟩
  exact ⟨x, hx, hAx, (lpValue_le hx hAx).antisymm
    (le_iInf₂ fun z hz ↦ EReal.coe_le_coe_iff.2 (hmin hz))⟩

variable [Fintype m]

/-- **Weak duality** for the value function: `b ⬝ᵥ y` is a lower bound for every dual feasible
`y`. -/
theorem le_lpValue {y : m → ℝ} (hy : y ᵥ* A ≤ c) : ((b ⬝ᵥ y : ℝ) : EReal) ≤ lpValue A c b :=
  le_iInf₂ fun _ hx ↦ EReal.coe_le_coe_iff.2 (lp_weak_duality A b c hx.1 hx.2 hy)

/-- A pair of feasible points with equal objective values gives the value of the program. -/
theorem lpValue_eq_of_eq {x : n → ℝ} {y : m → ℝ} (hx : 0 ≤ x) (hAx : A *ᵥ x = b)
    (hy : y ᵥ* A ≤ c) (h : c ⬝ᵥ x = b ⬝ᵥ y) : lpValue A c b = ((b ⬝ᵥ y : ℝ) : EReal) :=
  ((lpValue_le hx hAx).trans_eq (by rw [h])).antisymm (le_lpValue hy)

/-- **Strong duality for the value function**: if the dual program is feasible, then the value of
`min c ⬝ᵥ x` subject to `A x = b`, `x ≥ 0` is the supremum of `b ⬝ᵥ y` over `yᵀ A ≤ c`. This
includes infeasible primal programs, where both are `⊤`. -/
theorem lpValue_eq_iSup (hd : ∃ y, y ᵥ* A ≤ c) (b : m → ℝ) :
    lpValue A c b = ⨆ (y) (_ : y ᵥ* A ≤ c), ((b ⬝ᵥ y : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun y hy ↦ le_lpValue hy)
  by_cases hp : ∃ x, 0 ≤ x ∧ A *ᵥ x = b
  · obtain ⟨x, y, hx, hAx, hy, h⟩ := (lp_feasible_and_dual_feasible_iff A b c).1 ⟨hp, hd⟩
    rw [lpValue_eq_of_eq hx hAx hy h]
    exact le_iSup₂ (f := fun y (_ : y ᵥ* A ≤ c) ↦ ((b ⬝ᵥ y : ℝ) : EReal)) y hy
  · have h := not_bddAbove_lp_dual_of_infeasible A b c hp hd
    refine le_top.trans_eq (EReal.eq_top_iff_forall_lt _ |>.2 fun M ↦ ?_).symm
    obtain ⟨_, ⟨y, hy, rfl⟩, hM⟩ := not_bddAbove_iff.1 h M
    exact (EReal.coe_lt_coe_iff.2 hM).trans_le
      (le_iSup₂ (f := fun y (_ : y ᵥ* A ≤ c) ↦ ((b ⬝ᵥ y : ℝ) : EReal)) y hy)

/-- If the dual program is infeasible, then the value function is `⊥` at every feasible right-hand
side. -/
theorem lpValue_eq_bot_of_dual_infeasible (hd : ¬∃ y, y ᵥ* A ≤ c)
    (hp : ∃ x, 0 ≤ x ∧ A *ᵥ x = b) : lpValue A c b = ⊥ := by
  by_contra hbot
  obtain ⟨x, hx, hAx, h⟩ := exists_lpValue_eq hbot (lpValue_lt_top_iff.2 hp).ne
  obtain ⟨_, y, -, -, hy, -⟩ := exists_lp_strong_duality A b c hp ⟨c ⬝ᵥ x, by
    rintro _ ⟨z, ⟨hz, hAz⟩, rfl⟩
    exact EReal.coe_le_coe_iff.1 (h.ge.trans (lpValue_le hz hAz))⟩
  exact hd ⟨y, hy⟩

/-- **The value of a linear program is `⊥` iff the program is feasible and its dual is not.** -/
theorem lpValue_eq_bot_iff :
    lpValue A c b = ⊥ ↔ (∃ x, 0 ≤ x ∧ A *ᵥ x = b) ∧ ¬∃ y, y ᵥ* A ≤ c :=
  ⟨fun h ↦ ⟨lpValue_lt_top_iff.1 (h ▸ bot_lt_top), fun ⟨_, hy⟩ ↦
    ((EReal.bot_lt_coe _).trans_le (le_lpValue hy)).ne' h⟩,
    fun h ↦ lpValue_eq_bot_of_dual_infeasible h.2 h.1⟩

/-! ### Polyhedral value functions -/

/-- The epigraph of the value function of a linear program is polyhedral, also if the dual program
is infeasible. -/
theorem isPolyhedralSet_epigraph_lpValue (A : Matrix m n ℝ) (c : n → ℝ) :
    IsPolyhedralSet (epigraph (lpValue A c)) := by
  have hP : IsPolyhedralFun fun x : n → ℝ ↦
      ((c ⬝ᵥ x : ℝ) : EReal) + convexIndicator {x | 0 ≤ x} x := by
    have h1 := isPolyhedralFun_coe_clm_sub
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ c : (n → ℝ) →ₗ[ℝ] ℝ)) 0
    have h2 : IsPolyhedralSet {x : n → ℝ | 0 ≤ x} := isPolyhedralSet_pi_Ici 0
    simpa using h1.add h2.isPolyhedralFun_convexIndicator
  convert isPolyhedralSet_epigraph_iInf_image hP.isPolyhedralSet_epigraph A.mulVecLin using 2
  funext b
  rw [lpValue]
  refine iInf_congr fun x ↦ ?_
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp [hx]

omit [Fintype m] in
/-- The effective domain of the value function is the set of the right-hand sides for which the
program is feasible. -/
theorem effectiveDomain_lpValue :
    effectiveDomain (lpValue A c) = {b | ∃ x, 0 ≤ x ∧ A *ᵥ x = b} :=
  Set.ext fun _ ↦ lpValue_lt_top_iff

/-- The value function of a linear program is convex, also if the dual program is infeasible. -/
theorem convexFun_lpValue (A : Matrix m n ℝ) (c : n → ℝ) : ConvexFun (lpValue A c) :=
  (isPolyhedralSet_epigraph_lpValue A c).convex

/-- **The value function of a linear program is polyhedral iff the dual program is feasible**, part
of [R, Theorem 29.2][R]: `b ↦ inf {c ⬝ᵥ x | A x = b, x ≥ 0}` is convex and piecewise linear on the
polyhedral cone of the right-hand sides for which the program is feasible, and `⊤` outside. If the
dual program is infeasible, the value is `⊥` on this cone. -/
theorem isPolyhedralFun_lpValue_iff :
    IsPolyhedralFun (lpValue A c) ↔ ∃ y, y ᵥ* A ≤ c := by
  constructor
  · intro h
    by_contra hd
    exact (h.bot_lt 0).ne' (lpValue_eq_bot_of_dual_infeasible hd ⟨0, le_rfl, mulVec_zero A⟩)
  · rintro ⟨y, hy⟩
    exact (isPolyhedralFun_iff_isPolyhedralSet_epigraph fun b ↦
      (EReal.bot_lt_coe _).trans_le (le_lpValue hy)).2 (isPolyhedralSet_epigraph_lpValue A c)

/-! ### Subgradients are dual solutions -/

/-- **The slopes of affine minorants of the value function are the dual solutions**: for a
right-hand side `b` with value other than `⊥`, the vector `y` satisfies
`lpValue b + (b' - b) ⬝ᵥ y ≤ lpValue b'` for all `b'` iff `y` is dual feasible and `b ⬝ᵥ y` is the
value of the program, that is, iff `y` is a dual solution
(`ConvexAnalysis.isMaxOn_iff_lpValue_eq`). This is the form without inner products of
`ConvexAnalysis.mem_subdifferential_lpValue_iff`. -/
theorem forall_lpValue_add_le_iff (hbot : lpValue A c b ≠ ⊥) {y : m → ℝ} :
    (∀ b', lpValue A c b + (((b' - b) ⬝ᵥ y : ℝ) : EReal) ≤ lpValue A c b') ↔
      y ᵥ* A ≤ c ∧ lpValue A c b = ((b ⬝ᵥ y : ℝ) : EReal) := by
  classical
  constructor
  · intro h
    have h0 : lpValue A c 0 ≤ 0 := by
      simpa using lpValue_le (c := c) (le_refl 0) (mulVec_zero A)
    have htop : lpValue A c b ≠ ⊤ := fun htop ↦ by
      have := (h 0).trans h0
      rw [htop, EReal.top_add_coe] at this
      exact absurd this (by simp)
    obtain ⟨x, hx, hAx, he⟩ := exists_lpValue_eq hbot htop
    have hy : y ᵥ* A ≤ c := fun j ↦ by
      -- the right-hand side `b + A eⱼ` has the feasible point `x + eⱼ`
      have h1 := (h (b + A *ᵥ Pi.single j 1)).trans (lpValue_le (x := x + Pi.single j 1)
        (add_nonneg hx (Pi.single_nonneg.2 zero_le_one)) (by rw [mulVec_add, hAx]))
      rw [he, ← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left, dotProduct_add,
        dotProduct_single_one, dotProduct_comm (A *ᵥ _), dotProduct_mulVec,
        dotProduct_single_one] at h1
      linarith
    refine ⟨hy, le_antisymm ?_ (le_lpValue hy)⟩
    have h1 := (h 0).trans h0
    rw [he, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, zero_sub,
      neg_dotProduct] at h1
    rw [he, EReal.coe_le_coe_iff]
    linarith
  · rintro ⟨hy, h⟩ b'
    rw [h, ← EReal.coe_add, ← add_dotProduct, add_sub_cancel]
    exact le_lpValue hy

/-- A dual feasible `y` attains the value of the program iff it is a dual solution. Then the program
is feasible. -/
theorem isMaxOn_iff_lpValue_eq {y : m → ℝ} (hy : y ᵥ* A ≤ c) :
    IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} y ↔
      lpValue A c b = ((b ⬝ᵥ y : ℝ) : EReal) := by
  constructor
  · intro h
    obtain ⟨x, y', hx, hAx, hy', he⟩ := exists_lp_strong_duality_of_dual A b c ⟨y, hy⟩
      ⟨b ⬝ᵥ y, forall_mem_image.2 fun _ hz ↦ h hz⟩
    exact ((lpValue_eq_of_eq hx hAx hy' he).trans_le (EReal.coe_le_coe_iff.2 (h hy'))).antisymm
      (le_lpValue hy)
  · intro h y' hy'
    exact EReal.coe_le_coe_iff.1 ((le_lpValue hy').trans_eq h)

/-- The value function on `EuclideanSpace ℝ m`, where the inner product is the dot product, is
polyhedral if the dual program is feasible; the converse, for `lpValue` itself, is in
`ConvexAnalysis.isPolyhedralFun_lpValue_iff`. -/
theorem isPolyhedralFun_lpValue_ofLp (hd : ∃ y, y ᵥ* A ≤ c) :
    IsPolyhedralFun fun b : EuclideanSpace ℝ m ↦ lpValue A c (ofLp b) :=
  (isPolyhedralFun_lpValue_iff.2 hd).comp (EuclideanSpace.equiv m ℝ : EuclideanSpace ℝ m →L[ℝ] _)

/-- **The subdifferential of the value function of a linear program is the set of dual solutions**,
compare [R, Theorem 29.1][R] on Kuhn–Tucker vectors: `y ∈ ∂(lpValue A c) b` iff `y` maximizes
`b ⬝ᵥ y` subject to `yᵀ A ≤ c`. No program has to be feasible: where the value is `⊤` or `⊥`, the
subdifferential is empty, and the dual program is unbounded or infeasible. -/
theorem mem_subdifferential_lpValue_iff {b y : EuclideanSpace ℝ m} :
    y ∈ subdifferential (fun b : EuclideanSpace ℝ m ↦ lpValue A c (ofLp b)) b ↔
      ofLp y ᵥ* A ≤ c ∧ IsMaxOn (fun y ↦ ofLp b ⬝ᵥ y) {y | y ᵥ* A ≤ c} (ofLp y) := by
  rw [and_congr_right fun hy ↦ isMaxOn_iff_lpValue_eq hy]
  by_cases hbot : lpValue A c (ofLp b) = ⊥
  · rw [subdifferential_eq_empty_of_eq_bot (f := fun b : EuclideanSpace ℝ m ↦ lpValue A c (ofLp b))
      hbot, hbot]
    simp
  by_cases htop : lpValue A c (ofLp b) = ⊤
  · rw [subdifferential_eq_empty_of_eq_top (f := fun b : EuclideanSpace ℝ m ↦ lpValue A c (ofLp b))
      htop, htop]
    simp
  have hr := EReal.coe_toReal htop hbot
  rw [← forall_lpValue_add_le_iff hbot, mem_subdifferential,
    hasSubgradientAt_iff_of_eq_coe (f := fun b : EuclideanSpace ℝ m ↦ lpValue A c (ofLp b)) hr.symm]
  refine ⟨fun h b' ↦ ?_, fun h b' ↦ ?_⟩
  · have := h (toLp 2 b')
    rwa [EReal.coe_add, hr, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm] at this
  · have := h (ofLp b')
    rwa [EReal.coe_add, hr, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]

/-- **Sensitivity of the value of a linear program**: if the program is feasible for `b` and the
dual program is feasible, then in every direction `v` the difference quotient
`(lpValue (b + t v) - lpValue b) / t` is equal, for all small `t > 0`, to the supremum of `v ⬝ᵥ y`
over the dual solutions `y`. It is `⊤` if `b + t v` is infeasible for all small `t > 0`. -/
theorem eventually_inv_mul_lpValue_sub_eq (hp : ∃ x, 0 ≤ x ∧ A *ᵥ x = b)
    (hd : ∃ y, y ᵥ* A ≤ c) (v : m → ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((t⁻¹ : ℝ) : EReal) * (lpValue A c (b + t • v) - lpValue A c b) =
        ⨆ (y) (_ : y ᵥ* A ≤ c ∧ IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} y),
          ((v ⬝ᵥ y : ℝ) : EReal) := by
  obtain ⟨y₀, hy₀⟩ := id hd
  have hbot : lpValue A c b ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le (le_lpValue hy₀)).ne'
  have hr := EReal.coe_toReal (lpValue_lt_top_iff.2 hp).ne hbot
  filter_upwards [(isPolyhedralFun_lpValue_ofLp hd).eventually_inv_mul_sub_eq_supportFunction
    (x := toLp 2 b) hr.symm (toLp 2 v)] with t ht
  rw [hr] at ht
  refine ht.trans (le_antisymm (iSup₂_le fun y hy ↦ ?_) (iSup₂_le fun y hy ↦ ?_))
  · rw [mem_subdifferential_lpValue_iff] at hy
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun y (_ : y ᵥ* A ≤ c ∧
      IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} y) ↦ ((v ⬝ᵥ y : ℝ) : EReal)) (ofLp y) hy)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  · refine le_trans (le_of_eq ?_) (inner_le_supportFunction
      ((mem_subdifferential_lpValue_iff (y := toLp 2 y)).2 hy) _)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- **The shadow price**: if `y` is the only dual solution for the right-hand side `b`, then the
value of the linear program is `b' ⬝ᵥ y` for all right-hand sides `b'` near `b`. So a small change
of the right-hand side by `v` changes the value by exactly `v ⬝ᵥ y`, and `y i` is the price of one
unit of `b i`. -/
theorem eventually_lpValue_eq_of_forall_isMaxOn_eq {y : m → ℝ} (hy : y ᵥ* A ≤ c)
    (hmax : IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} y)
    (huniq : ∀ z, z ᵥ* A ≤ c → IsMaxOn (fun y ↦ b ⬝ᵥ y) {y | y ᵥ* A ≤ c} z → z = y) :
    ∀ᶠ b' in 𝓝 b, lpValue A c b' = ((b' ⬝ᵥ y : ℝ) : EReal) := by
  have e : subdifferential (fun b : EuclideanSpace ℝ m ↦ lpValue A c (ofLp b)) (toLp 2 b) =
      {toLp 2 y} := by
    ext z
    rw [mem_subdifferential_lpValue_iff, mem_singleton_iff]
    exact ⟨fun h ↦ congrArg (toLp 2) (huniq _ h.1 h.2), by rintro rfl; exact ⟨hy, hmax⟩⟩
  have h := (isPolyhedralFun_lpValue_ofLp ⟨y, hy⟩).eventually_add_eq_add_supportFunction
    (x := toLp 2 b) ((isMaxOn_iff_lpValue_eq hy).1 hmax)
  have h0 : Tendsto (fun b' : m → ℝ ↦ toLp 2 (b' - b)) (𝓝 b) (𝓝 0) := by
    have : Continuous fun b' : m → ℝ ↦ toLp 2 (b' - b) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)
    simpa using this.tendsto b
  filter_upwards [h0.eventually h] with b' hb'
  rw [e] at hb'
  simp only [ofLp_add, add_sub_cancel] at hb'
  rw [hb', supportFunction, iSup_singleton, ← EReal.coe_add,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← add_dotProduct, add_sub_cancel]

end ConvexAnalysis
