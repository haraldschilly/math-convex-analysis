/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Subgradients and the subdifferential in a real inner product space

Subgradients of an extended valued function `f : H → EReal` on a real inner product space, paired
by the inner product, the subdifferential `∂f x`, and the normal cone `N_C x = ∂ι_C x`, with
Fermat's rule, scaling, and the monotonicity of `∂f`.

## Main definitions

* `ConvexAnalysis.HasSubgradientAt f u x`: `f x` is finite and `f x + ⟪y - x, u⟫ ≤ f y` for
  every `y`.
* `ConvexAnalysis.subdifferential f x`: the set of subgradients of `f` at `x`, `∂f(x)` in the
  literature.
* `ConvexAnalysis.normalCone C x`: the normal cone of `C` at `x`.

## Main statements

* `ConvexAnalysis.IsProper.zero_mem_subdifferential_iff`: Fermat's rule, `x` minimizes a proper
  `f` iff `0 ∈ ∂f x`; `ConvexAnalysis.hasSubgradientAt_zero_iff` is the version without
  hypotheses.
* `ConvexAnalysis.HasSubgradientAt.isProper`: a function with a subgradient somewhere is proper.
* `ConvexAnalysis.convex_subdifferential`, `ConvexAnalysis.isClosed_subdifferential`.
* `ConvexAnalysis.inner_sub_sub_nonneg_of_mem_subdifferential`: `∂f` is a monotone operator.
* `ConvexAnalysis.subdifferential_const_mul`: scaling, `∂(c f) x = c • ∂f x` for `c > 0`;
  `ConvexAnalysis.subdifferential_add_const`: `∂(f + c) x = ∂f x` for a real constant `c`;
  `ConvexAnalysis.subdifferential_add_inner`: the **tilt rule** `∂(f + ⟪a, ·⟫) x = ∂f x + a`.
* `ConvexAnalysis.subdifferential_convexIndicator`: `∂ι_C x = N_C x`.
* `ConvexAnalysis.isMinOn_of_mem_subdifferential_neg_mem_normalCone`: `0 ∈ ∂f x + N_C x` implies
  that `x` minimizes `f` on `C`, for any `f`;
  `ConvexAnalysis.isMinOn_add_of_zero_mem_subdifferential_add`: `0 ∈ ∂f x + ∂g x` implies that `x`
  minimizes `f + g`.
* `ConvexAnalysis.subdifferential_norm_zero`, `ConvexAnalysis.subdifferential_norm_of_ne_zero`:
  **the subdifferential of the norm**, `∂‖·‖ 0 = B(0; 1)`, the closed unit ball, and
  `∂‖·‖ x = {x / ‖x‖}` for `x ≠ 0` ([BC, Example 16.32][BC]); for `|·|` on `ℝ`,
  `∂|·| 0 = [-1, 1]` and `{±1}` elsewhere
  (`ConvexAnalysis.subdifferential_abs_zero`, `ConvexAnalysis.subdifferential_abs_of_pos`,
  `ConvexAnalysis.subdifferential_abs_of_neg`, [BC, Example 16.15][BC]).

The existence of subgradients is in `ConvexAnalysis.SubgradientExistence`, the sum rule and the
optimality condition `0 ∈ ∂f x + N_C x` in `ConvexAnalysis.SumRule`.

## Implementation notes

`HasSubgradientAt` is a structure that records that `f x` is finite, so `∂f x = ∅` whenever
`f x = ±∞`, as in [BC, Proposition 16.4][BC] for proper `f`. The open Mathlib PR #45868 does the
same for subgradients along a bilinear pairing: there the structure is `HasSubgradientWithinAt` and
`HasSubgradientAt` is its case `s = univ`. We pair with the inner product and have no `Within`
variant.

The open Mathlib PR #39168 (open on 2026-12-02) defines a predicate `Convex.IsAbsSubgradient x g`
for subgradients of `|·|` on `ℝ` with the same three cases, and its componentwise lift
`IsL1Subgradient` on `Fin n → ℝ`; the statements here are in terms of `HasSubgradientAt` and the
subdifferential, and cover the norm of any real inner product space. Mathlib has no subdifferential
of the norm.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 6, 16 and 20.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Example 3.34.

## Tags

subgradient, subdifferential, Fermat's rule, normal cone, indicator function, monotone operator,
subdifferential of the norm, absolute value
-/

@[expose] public section

open Set
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `u` is a subgradient of `f` at `x` [BC, Definition 16.1][BC]: the value `f x` is finite and the
affine function `y ↦ f x + ⟪y - x, u⟫` lies below `f`. -/
@[mk_iff]
structure HasSubgradientAt (f : H → EReal) (u x : H) : Prop where
  /-- The value at the base point is less than `⊤`. -/
  mem_effectiveDomain : x ∈ effectiveDomain f
  /-- The value at the base point is greater than `⊥`. -/
  bot_lt : ⊥ < f x
  /-- The affine minorant. -/
  le : ∀ y, f x + (⟪y - x, u⟫_ℝ : ℝ) ≤ f y

/-- `u` is a subgradient of `f` at `x` iff `f x` is finite and `f x + ⟪y - x, u⟫ ≤ f y` for every
`y`. -/
add_decl_doc hasSubgradientAt_iff

/-- The subdifferential `∂f x`: the set of subgradients of `f` at `x`. -/
def subdifferential (f : H → EReal) (x : H) : Set H := {u | HasSubgradientAt f u x}

/-- Membership in the subdifferential. -/
@[simp]
theorem mem_subdifferential {f : H → EReal} {u x : H} :
    u ∈ subdifferential f x ↔ HasSubgradientAt f u x :=
  Iff.rfl

variable {f g : H → EReal} {a u v x y : H}

/-- At a point with a subgradient, the value of `f` is a real number. -/
theorem HasSubgradientAt.exists_coe (h : HasSubgradientAt f u x) : ∃ r : ℝ, f x = r :=
  ⟨(f x).toReal, (EReal.coe_toReal h.mem_effectiveDomain.ne h.bot_lt.ne').symm⟩

/-- The subgradient inequality when `f x` is the real number `r`. -/
theorem hasSubgradientAt_iff_of_eq_coe {r : ℝ} (hr : f x = r) :
    HasSubgradientAt f u x ↔ ∀ y, ((r + ⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ f y := by
  constructor
  · intro h y
    have := h.le y
    rw [hr] at this
    exact_mod_cast this
  · intro h
    refine ⟨by simp [hr], by simp [hr], fun y ↦ ?_⟩
    rw [hr]
    exact_mod_cast h y

/-- Subgradients of a real valued function. -/
@[simp]
theorem hasSubgradientAt_coe_iff {f : H → ℝ} :
    HasSubgradientAt (fun y ↦ (f y : EReal)) u x ↔ ∀ y, f x + ⟪y - x, u⟫_ℝ ≤ f y := by
  refine (hasSubgradientAt_iff_of_eq_coe (f := fun y ↦ (f y : EReal)) rfl).trans ?_
  exact forall_congr' fun y ↦ EReal.coe_le_coe_iff

/-- A function with a subgradient somewhere is proper: the affine minorant keeps it above `⊥`. -/
theorem HasSubgradientAt.isProper (h : HasSubgradientAt f u x) : IsProper f := by
  obtain ⟨r, hr⟩ := h.exists_coe
  refine ⟨fun y ↦ ?_, x, h.mem_effectiveDomain⟩
  exact (EReal.bot_lt_coe _).trans_le ((hasSubgradientAt_iff_of_eq_coe hr).1 h y)

/-- `∂f x` is empty where `f x = ⊤`. -/
theorem subdifferential_eq_empty_of_eq_top (hx : f x = ⊤) : subdifferential f x = ∅ := by
  ext u
  simp only [mem_subdifferential, mem_empty_iff_false, iff_false]
  exact fun h ↦ h.mem_effectiveDomain.ne hx

/-- `∂f x` is empty where `f x = ⊥`. -/
theorem subdifferential_eq_empty_of_eq_bot (hx : f x = ⊥) : subdifferential f x = ∅ := by
  ext u
  simp only [mem_subdifferential, mem_empty_iff_false, iff_false]
  exact fun h ↦ h.bot_lt.ne' hx

/-- For a proper `f`, a subgradient is an affine minorant of `f` that touches `f` at `x`. -/
theorem IsProper.hasSubgradientAt_iff (hf : IsProper f) :
    HasSubgradientAt f u x ↔ ∀ y, f x + (⟪y - x, u⟫_ℝ : ℝ) ≤ f y := by
  refine ⟨(·.le), fun h ↦ ⟨?_, hf.bot_lt x, h⟩⟩
  obtain ⟨z, hz⟩ := hf.nonempty_effectiveDomain
  rw [mem_effectiveDomain, lt_top_iff_ne_top]
  intro hx
  have h' := h z
  rw [hx, EReal.top_add_coe, top_le_iff] at h'
  exact hz.ne h'

/-- Zero is a subgradient at `x` iff `f x` is finite and `x` minimizes `f`. -/
@[simp]
theorem hasSubgradientAt_zero_iff :
    HasSubgradientAt f 0 x ↔ x ∈ effectiveDomain f ∧ ⊥ < f x ∧ IsMinOn f univ x := by
  simp [hasSubgradientAt_iff, isMinOn_iff]

/-- **Fermat's rule** [BC, Theorem 16.3][BC]: a point minimizes a proper function `f` iff `0` is a
subgradient of `f` there. -/
theorem IsProper.zero_mem_subdifferential_iff (hf : IsProper f) :
    0 ∈ subdifferential f x ↔ IsMinOn f univ x := by
  rw [mem_subdifferential, hf.hasSubgradientAt_iff, isMinOn_iff]
  simp

/-- `0` is a subgradient of a constant function. -/
theorem hasSubgradientAt_const (c : ℝ) (x : H) :
    HasSubgradientAt (fun _ ↦ (c : EReal)) 0 x := by
  simp [isMinOn_iff]

/-- The subdifferential of a constant function is `{0}`. -/
@[simp]
theorem subdifferential_const (c : ℝ) (x : H) :
    subdifferential (fun _ ↦ (c : EReal)) x = {0} := by
  ext u
  simp only [mem_subdifferential, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hasSubgradientAt_const c x⟩
  have hu := (hasSubgradientAt_iff_of_eq_coe (f := fun _ : H ↦ (c : EReal)) (x := x) rfl).1 h
    (x + u)
  simp only [add_sub_cancel_left, real_inner_self_eq_norm_sq, EReal.coe_le_coe_iff] at hu
  have h0 : ‖u‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  simpa using h0

/-- The subdifferential of the zero function is `{0}`. -/
@[simp]
theorem subdifferential_zero (x : H) : subdifferential (0 : H → EReal) x = {0} := by
  have h0 : (0 : H → EReal) = fun _ ↦ ((0 : ℝ) : EReal) := by
    ext
    simp
  rw [h0, subdifferential_const]

/-- Adding a real number does not change finiteness from above. -/
private theorem add_coe_lt_top_iff (b : EReal) (c : ℝ) : b + c < ⊤ ↔ b < ⊤ := by
  induction b using EReal.rec <;> simp [← EReal.coe_add]

/-- Adding a real number does not change finiteness from below. -/
private theorem bot_lt_add_coe_iff (b : EReal) (c : ℝ) : ⊥ < b + c ↔ ⊥ < b := by
  simp [EReal.bot_lt_add_iff]

/-- Adding a real constant does not change the subgradients. -/
theorem hasSubgradientAt_add_const_iff (c : ℝ) :
    HasSubgradientAt (fun y ↦ f y + c) u x ↔ HasSubgradientAt f u x := by
  simp only [hasSubgradientAt_iff, mem_effectiveDomain]
  refine and_congr (add_coe_lt_top_iff _ c) (and_congr (bot_lt_add_coe_iff _ c)
    (forall_congr' fun y ↦ ?_))
  rw [add_right_comm, ← addOrderIso_apply c, ← addOrderIso_apply c, OrderIso.le_iff_le]

/-- `∂(f + c) x = ∂f x` for a real constant `c`, for every `f`. -/
@[simp]
theorem subdifferential_add_const (f : H → EReal) (c : ℝ) (x : H) :
    subdifferential (fun y ↦ f y + c) x = subdifferential f x := by
  ext u
  exact hasSubgradientAt_add_const_iff c

/-- The tilt rule for one subgradient: `u` is a subgradient of `f + ⟪a, ·⟫` at `x` iff `u - a` is
a subgradient of `f` at `x`, for every `f`. -/
theorem hasSubgradientAt_add_inner_iff :
    HasSubgradientAt (fun y ↦ f y + ⟪a, y⟫_ℝ) u x ↔ HasSubgradientAt f (u - a) x := by
  simp only [hasSubgradientAt_iff, mem_effectiveDomain]
  refine and_congr (add_coe_lt_top_iff _ _) (and_congr (bot_lt_add_coe_iff _ _)
    (forall_congr' fun y ↦ ?_))
  have e : ⟪a, x⟫_ℝ + ⟪y - x, u⟫_ℝ = ⟪y - x, u - a⟫_ℝ + ⟪a, y⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm a]
    ring
  rw [add_assoc, ← EReal.coe_add, e, EReal.coe_add, ← add_assoc,
    ← addOrderIso_apply ⟪a, y⟫_ℝ (f x + _), ← addOrderIso_apply ⟪a, y⟫_ℝ (f y),
    OrderIso.le_iff_le]

/-- The **tilt rule** `∂(f + ⟪a, ·⟫) x = ∂f x + a`, for every `f`. -/
theorem subdifferential_add_inner (f : H → EReal) (a x : H) :
    subdifferential (fun y ↦ f y + ⟪a, y⟫_ℝ) x = subdifferential f x + {a} := by
  ext u
  rw [mem_subdifferential, hasSubgradientAt_add_inner_iff, add_singleton]
  constructor
  · exact fun h ↦ ⟨u - a, h, sub_add_cancel u a⟩
  · rintro ⟨v, hv, rfl⟩
    simpa using hv

/-- Translation: the subgradients of `y ↦ f (y + b)` at `z` are those of `f` at `z + b`. -/
theorem subdifferential_comp_add_right (f : H → EReal) (b z : H) :
    subdifferential (fun y ↦ f (y + b)) z = subdifferential f (z + b) := by
  ext u
  simp only [mem_subdifferential, hasSubgradientAt_iff, mem_effectiveDomain]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun y ↦ ?_⟩
    have h := h3 (y - b)
    have e : y - b - z = y - (z + b) := by abel
    rwa [e, sub_add_cancel] at h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun y ↦ ?_⟩
    have h := h3 (y + b)
    have e : y + b - (z + b) = y - z := by abel
    rwa [e] at h

/-- Scaling: for `c > 0`, `c • u` is a subgradient of `c * f` at `x` iff `u` is a subgradient of
`f` at `x`. -/
theorem hasSubgradientAt_const_mul_iff {c : ℝ} (hc : 0 < c) :
    HasSubgradientAt (fun y ↦ (c : EReal) * f y) (c • u) x ↔ HasSubgradientAt f u x := by
  simp only [hasSubgradientAt_iff, mem_effectiveDomain]
  refine and_congr (coe_mul_lt_top_iff hc) (and_congr (bot_lt_coe_mul_iff hc)
    (forall_congr' fun y ↦ ?_))
  rw [real_inner_smul_right, EReal.coe_mul, ← EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c), coe_mul_le_coe_mul_iff hc]

/-- For `c ≥ 0`, `c • u` is a subgradient of `c * f` if `u` is a subgradient of `f`. At `c = 0`
the multiple is the zero function, as `0 * ⊤ = 0 * ⊥ = 0` in `EReal`. -/
theorem HasSubgradientAt.const_mul (h : HasSubgradientAt f u x) {c : ℝ} (hc : 0 ≤ c) :
    HasSubgradientAt (fun y ↦ (c : EReal) * f y) (c • u) x := by
  rcases hc.eq_or_lt with rfl | hc
  · have h0 : (fun y ↦ ((0 : ℝ) : EReal) * f y) = fun _ ↦ ((0 : ℝ) : EReal) := by
      ext
      simp
    rw [h0, zero_smul]
    exact hasSubgradientAt_const 0 x
  · exact (hasSubgradientAt_const_mul_iff hc).2 h

/-- For `c > 0`, `v` is a subgradient of `c * f` iff `c⁻¹ • v` is a subgradient of `f`; the form
used for proximal points of `c * f`. -/
theorem mem_subdifferential_const_mul_iff {c : ℝ} (hc : 0 < c) :
    v ∈ subdifferential (fun y ↦ (c : EReal) * f y) x ↔ c⁻¹ • v ∈ subdifferential f x := by
  rw [mem_subdifferential, mem_subdifferential, ← hasSubgradientAt_const_mul_iff (f := f) hc,
    smul_inv_smul₀ hc.ne']

/-- Scaling: `∂(c f) x = c • ∂f x` for `c > 0` [BC, Proposition 16.6][BC] (there for proper `f`).
The multiple is `y ↦ (c : EReal) * f y`, since `EReal` has no scalar multiplication by reals. The
equality fails at `c = 0`: for `f ≡ ⊤` the multiple is `0`, with `∂0 x = {0}`, while
`0 • ∂f x = ∅`. -/
theorem subdifferential_const_mul {c : ℝ} (hc : 0 < c) (f : H → EReal) (x : H) :
    subdifferential (fun y ↦ (c : EReal) * f y) x = c • subdifferential f x := by
  ext v
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_subdifferential_const_mul_iff hc]

/-- The inclusion `c • ∂f x ⊆ ∂(c f) x` holds for `c ≥ 0`, as needed for Lagrange multipliers
`λᵢ ≥ 0`. -/
theorem smul_subset_subdifferential_const_mul {c : ℝ} (hc : 0 ≤ c) (f : H → EReal) (x : H) :
    c • subdifferential f x ⊆ subdifferential (fun y ↦ (c : EReal) * f y) x := by
  rintro _ ⟨u, hu, rfl⟩
  exact HasSubgradientAt.const_mul hu hc

/-- The set of `u` with `c + ⟪y - x, u⟫ ≤ b y` for every `y` (`c : ℝ`, `b : H → EReal`) is convex:
it is an intersection of half-spaces. Subdifferentials and `ε`-subdifferentials are such sets. -/
theorem convex_setOf_forall_coe_add_inner_le (c : ℝ) (b : H → EReal) (x : H) :
    Convex ℝ {u | ∀ y, ((c + ⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ b y} := by
  intro u hu v hv s t hs ht hst y
  have e : c + ⟪y - x, s • u + t • v⟫_ℝ = s • (c + ⟪y - x, u⟫_ℝ) + t • (c + ⟪y - x, v⟫_ℝ) := by
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
    linear_combination c * hst.symm
  rw [e]
  rcases max_choice (c + ⟪y - x, u⟫_ℝ) (c + ⟪y - x, v⟫_ℝ) with h | h <;>
    refine (EReal.coe_le_coe_iff.2 ((Convex.combo_le_max _ _ hs ht hst).trans h.le)).trans ?_
  exacts [hu y, hv y]

/-- The set of `u` with `c + ⟪y - x, u⟫ ≤ b y` for every `y` (`c : ℝ`, `b : H → EReal`) is closed:
it is an intersection of closed half-spaces. -/
theorem isClosed_setOf_forall_coe_add_inner_le (c : ℝ) (b : H → EReal) (x : H) :
    IsClosed {u | ∀ y, ((c + ⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ b y} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun y ↦ isClosed_le (continuous_coe_real_ereal.comp
    (continuous_const.add (continuous_const.inner continuous_id))) continuous_const

/-- Where `f x = r`, the subdifferential is the set of `u` with `r + ⟪y - x, u⟫ ≤ f y` for all
`y`. -/
theorem subdifferential_eq_setOf_of_eq_coe {r : ℝ} (hr : f x = r) :
    subdifferential f x = {u | ∀ y, ((r + ⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ f y} :=
  ext fun _ ↦ hasSubgradientAt_iff_of_eq_coe hr

/-- The subdifferential is convex. -/
theorem convex_subdifferential (f : H → EReal) (x : H) : Convex ℝ (subdifferential f x) := by
  intro u hu
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu
  rw [subdifferential_eq_setOf_of_eq_coe hr] at hu ⊢
  exact convex_setOf_forall_coe_add_inner_le r f x hu

/-- The subdifferential is closed. -/
theorem isClosed_subdifferential (f : H → EReal) (x : H) : IsClosed (subdifferential f x) := by
  by_cases hx : ∃ r : ℝ, f x = r
  · obtain ⟨r, hr⟩ := hx
    rw [subdifferential_eq_setOf_of_eq_coe hr]
    exact isClosed_setOf_forall_coe_add_inner_le r f x
  · rw [show subdifferential f x = ∅ from eq_empty_iff_forall_notMem.2 fun u hu ↦ hx
      (HasSubgradientAt.exists_coe hu)]
    exact isClosed_empty

/-- The subdifferential is a monotone operator [BC, Example 20.3][BC]:
`⟪x - y, u - v⟫ ≥ 0` for `u ∈ ∂f x` and `v ∈ ∂f y`. -/
theorem inner_sub_sub_nonneg_of_mem_subdifferential (hu : u ∈ subdifferential f x)
    (hv : v ∈ subdifferential f y) : 0 ≤ ⟪x - y, u - v⟫_ℝ := by
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu
  obtain ⟨s, hs⟩ := HasSubgradientAt.exists_coe hv
  have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 hu y
  have h2 := (hasSubgradientAt_iff_of_eq_coe hs).1 hv x
  rw [hs] at h1
  rw [hr] at h2
  have h1' := EReal.coe_le_coe_iff.1 h1
  have h2' := EReal.coe_le_coe_iff.1 h2
  have : ⟪x - y, u - v⟫_ℝ = -⟪y - x, u⟫_ℝ - ⟪x - y, v⟫_ℝ := by
    rw [inner_sub_right, ← neg_sub y x, inner_neg_left]
  linarith

/-- The sum of subgradients is a subgradient of the sum. The converse needs a constraint
qualification; see `ConvexAnalysis.subdifferential_add`. -/
theorem HasSubgradientAt.add (hf : HasSubgradientAt f u x) (hg : HasSubgradientAt g v x) :
    HasSubgradientAt (f + g) (u + v) x := by
  obtain ⟨r, hr⟩ := hf.exists_coe
  obtain ⟨s, hs⟩ := hg.exists_coe
  have hfg : (f + g) x = ((r + s : ℝ) : EReal) := by simp [hr, hs]
  rw [hasSubgradientAt_iff_of_eq_coe hfg]
  intro y
  have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 hf y
  have h2 := (hasSubgradientAt_iff_of_eq_coe hs).1 hg y
  calc ((r + s + ⟪y - x, u + v⟫_ℝ : ℝ) : EReal)
      = ((r + ⟪y - x, u⟫_ℝ : ℝ) : EReal) + ((s + ⟪y - x, v⟫_ℝ : ℝ) : EReal) := by
        rw [← EReal.coe_add, inner_add_right]
        congr 1
        ring
    _ ≤ f y + g y := add_le_add h1 h2

/-- The easy inclusion of the sum rule, for any `f` and `g`: `∂f x + ∂g x ⊆ ∂(f + g) x`. -/
theorem subset_subdifferential_add (f g : H → EReal) (x : H) :
    subdifferential f x + subdifferential g x ⊆ subdifferential (f + g) x := by
  rintro _ ⟨v, hv, w, hw, rfl⟩
  exact hv.add hw

/-- If `0 ∈ ∂f x + ∂g x`, then `x` minimizes `f + g`, for any `f` and `g` (the easy inclusion
`ConvexAnalysis.subset_subdifferential_add` and Fermat's rule). -/
theorem isMinOn_add_of_zero_mem_subdifferential_add
    (h : 0 ∈ subdifferential f x + subdifferential g x) : IsMinOn (fun w ↦ f w + g w) univ x :=
  (hasSubgradientAt_zero_iff.1 (subset_subdifferential_add f g x h)).2.2

section NormalCone

variable {C : Set H}

/-- The normal cone of `C` at `x`: empty if `x ∉ C`, and otherwise the vectors `u` with
`⟪y - x, u⟫ ≤ 0` for all `y ∈ C` [BC, Definition 6.38][BC] (there for convex `C`). -/
def normalCone (C : Set H) (x : H) : Set H := {u | x ∈ C ∧ ∀ y ∈ C, ⟪y - x, u⟫_ℝ ≤ 0}

/-- Membership in the normal cone: `x ∈ C` and `⟪y - x, u⟫ ≤ 0` for all `y ∈ C`. -/
@[simp]
theorem mem_normalCone : u ∈ normalCone C x ↔ x ∈ C ∧ ∀ y ∈ C, ⟪y - x, u⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- The normal cone at a point outside `C` is empty. -/
theorem normalCone_of_notMem (hx : x ∉ C) : normalCone C x = ∅ := by
  ext u
  simp [hx]

/-- `0` lies in the normal cone at every point of `C`. -/
theorem zero_mem_normalCone (hx : x ∈ C) : 0 ∈ normalCone C x := by
  simp [hx]

/-- The normal cone is closed under multiplication by `c ≥ 0`. -/
theorem smul_mem_normalCone (hu : u ∈ normalCone C x) {c : ℝ} (hc : 0 ≤ c) :
    c • u ∈ normalCone C x := by
  refine ⟨hu.1, fun y hy ↦ ?_⟩
  rw [real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hu.2 y hy)

/-- The normal cone is closed under addition. -/
theorem add_mem_normalCone (hu : u ∈ normalCone C x) (hv : v ∈ normalCone C x) :
    u + v ∈ normalCone C x := by
  refine ⟨hu.1, fun y hy ↦ ?_⟩
  rw [inner_add_right]
  linarith [hu.2 y hy, hv.2 y hy]

/-- Subgradients of `f + ι_C` for a real valued `f`: `u ∈ ∂(f + ι_C) x` iff `x ∈ C` and
`f x + ⟪y - x, u⟫ ≤ f y` for all `y ∈ C`. -/
theorem hasSubgradientAt_coe_add_convexIndicator_iff_forall {f : H → ℝ} {C : Set H} {x u : H} :
    HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) u x ↔
      x ∈ C ∧ ∀ y ∈ C, f x + ⟪y - x, u⟫_ℝ ≤ f y := by
  constructor
  · intro h
    have hxC : x ∈ C := by
      by_contra hxC
      have := h.mem_effectiveDomain
      simp [mem_effectiveDomain, convexIndicator_of_notMem hxC] at this
    refine ⟨hxC, fun y hy ↦ ?_⟩
    have := h.le y
    simpa only [Pi.add_apply, convexIndicator_of_mem hxC, convexIndicator_of_mem hy, add_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff] using this
  · rintro ⟨hxC, h⟩
    have hr : ((fun y ↦ (f y : EReal)) + convexIndicator C) x = ((f x : ℝ) : EReal) := by
      simp [convexIndicator_of_mem hxC]
    refine (hasSubgradientAt_iff_of_eq_coe hr).2 fun y ↦ ?_
    by_cases hy : y ∈ C
    · simp only [Pi.add_apply, convexIndicator_of_mem hy, add_zero, EReal.coe_le_coe_iff]
      exact h y hy
    · simp [convexIndicator_of_notMem hy]

/-- The subdifferential of the indicator function is the normal cone [BC, Example 16.13][BC]. -/
theorem subdifferential_convexIndicator (C : Set H) (x : H) :
    subdifferential (convexIndicator C) x = normalCone C x := by
  ext u
  by_cases hx : x ∈ C
  · have h0 : convexIndicator C x = ((0 : ℝ) : EReal) := by simp [convexIndicator_of_mem hx]
    rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe h0]
    simp only [normalCone, mem_ofPred_eq, hx, true_and, zero_add]
    constructor
    · intro h y hy
      have := h y
      rw [convexIndicator_of_mem hy] at this
      exact_mod_cast this
    · intro h y
      by_cases hy : y ∈ C
      · rw [convexIndicator_of_mem hy]
        exact_mod_cast h y hy
      · rw [convexIndicator_of_notMem hy]
        exact le_top
  · simp only [mem_subdifferential, normalCone, mem_ofPred_eq, hx, false_and, iff_false]
    intro h
    exact hx (by simpa using h.mem_effectiveDomain)

/-- **Sufficiency of the optimality condition**: if `u ∈ ∂f x` and `-u ∈ N_C x`, then `x`
minimizes `f` on `C`. No convexity or continuity is needed. -/
theorem isMinOn_of_mem_subdifferential_neg_mem_normalCone (hu : u ∈ subdifferential f x)
    (hnu : -u ∈ normalCone C x) : IsMinOn f C x := by
  rw [isMinOn_iff]
  intro y hy
  have h1 := hu.le y
  have h2 : 0 ≤ ⟪y - x, u⟫_ℝ := by
    have := hnu.2 y hy
    rw [inner_neg_right] at this
    linarith
  calc f x ≤ f x + ((⟪y - x, u⟫_ℝ : ℝ) : EReal) := by
        simpa using add_le_add_right (EReal.coe_nonneg.2 h2) (f x)
    _ ≤ f y := h1

/-- The normal cone is convex. -/
theorem convex_normalCone (C : Set H) (x : H) : Convex ℝ (normalCone C x) :=
  subdifferential_convexIndicator C x ▸ convex_subdifferential _ x

/-- The normal cone is closed. -/
theorem isClosed_normalCone (C : Set H) (x : H) : IsClosed (normalCone C x) :=
  subdifferential_convexIndicator C x ▸ isClosed_subdifferential _ x

end NormalCone

section Norm

/-- The **subdifferential of the norm at `0`** is the closed unit ball,
[BC, Example 16.32][BC], [Beck, Example 3.34][Beck]: `∂‖·‖ 0 = closedBall 0 1`. -/
theorem subdifferential_norm_zero :
    subdifferential (fun y : H ↦ (‖y‖ : EReal)) 0 = Metric.closedBall 0 1 := by
  ext u
  rw [mem_subdifferential, hasSubgradientAt_coe_iff (f := fun y : H ↦ ‖y‖),
    mem_closedBall_zero_iff]
  simp only [norm_zero, zero_add, sub_zero]
  constructor
  · intro h
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have h1 := h u
    rw [real_inner_self_eq_norm_sq] at h1
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    nlinarith
  · intro h y
    calc ⟪y, u⟫_ℝ ≤ ‖y‖ * ‖u‖ := real_inner_le_norm y u
      _ ≤ ‖y‖ := mul_le_of_le_one_right (norm_nonneg y) h

/-- The **subdifferential of the norm away from `0`** is the unit vector in the direction of `x`,
[BC, Example 16.32][BC], [Beck, Example 3.34][Beck]: `∂‖·‖ x = {x / ‖x‖}` for `x ≠ 0`. -/
theorem subdifferential_norm_of_ne_zero (hx : x ≠ 0) :
    subdifferential (fun y : H ↦ (‖y‖ : EReal)) x = {‖x‖⁻¹ • x} := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  ext u
  rw [mem_subdifferential, hasSubgradientAt_coe_iff (f := fun y : H ↦ ‖y‖), mem_singleton_iff]
  constructor
  · intro h
    -- testing at `0` and `2 x` gives `⟪x, u⟫ = ‖x‖`
    have hxu : ⟪x, u⟫_ℝ = ‖x‖ := by
      have h0 := h 0
      have h2 := h ((2 : ℝ) • x)
      rw [zero_sub, inner_neg_left, norm_zero] at h0
      rw [show (2 : ℝ) • x - x = x by module, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
      linarith
    -- testing at `u` gives `‖u‖ ≤ 1`
    have hu : ‖u‖ ≤ 1 := by
      have h1 := h u
      rw [inner_sub_left, hxu, real_inner_self_eq_norm_sq] at h1
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      have : 0 < ‖u‖ := norm_pos_iff.2 hu0
      nlinarith
    have hsq : ‖u - ‖x‖⁻¹ • x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, real_inner_comm x u, hxu,
        Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne']
      nlinarith [norm_nonneg u]
    have h0 : ‖u - ‖x‖⁻¹ • x‖ = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · rintro rfl y
    rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 := real_inner_le_norm y x
    have h2 : ‖x‖⁻¹ * ⟪y, x⟫_ℝ ≤ ‖y‖ := by
      rw [inv_mul_le_iff₀ hn]
      linarith [mul_comm ‖y‖ ‖x‖]
    have e : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by
      field_simp
    linarith

/-- The **subdifferential of the absolute value at `0`** is `[-1, 1]` [BC, Example 16.15][BC]. -/
theorem subdifferential_abs_zero :
    subdifferential (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) 0 = Icc (-1) 1 := by
  have h := subdifferential_norm_zero (H := ℝ)
  simp only [Real.norm_eq_abs] at h
  rw [h, Real.closedBall_eq_Icc, zero_sub, zero_add]

/-- The subdifferential of the absolute value at `x > 0` is `{1}` [BC, Example 16.15][BC]. -/
theorem subdifferential_abs_of_pos {x : ℝ} (hx : 0 < x) :
    subdifferential (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) x = {1} := by
  have h := subdifferential_norm_of_ne_zero (H := ℝ) hx.ne'
  simp only [Real.norm_eq_abs] at h
  rw [h, abs_of_pos hx, smul_eq_mul, inv_mul_cancel₀ hx.ne']

/-- The subdifferential of the absolute value at `x < 0` is `{-1}` [BC, Example 16.15][BC]. -/
theorem subdifferential_abs_of_neg {x : ℝ} (hx : x < 0) :
    subdifferential (fun y : ℝ ↦ ((|y| : ℝ) : EReal)) x = {-1} := by
  have h := subdifferential_norm_of_ne_zero (H := ℝ) hx.ne
  simp only [Real.norm_eq_abs] at h
  rw [h, abs_of_neg hx, smul_eq_mul, inv_neg, neg_mul, inv_mul_cancel₀ hx.ne]

end Norm

end ConvexAnalysis
