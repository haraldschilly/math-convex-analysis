/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.MaxRule

/-!
# Elementary rules of subdifferential calculus

Rules for the subdifferential of an extended valued function `f : H → EReal` on a real inner
product space that need no qualification condition: adding a constant, tilting by a linear
function, the normal cone at an interior point, adding the indicator of a set at an interior
point, and the maximum of two functions.

## Main statements

* `ConvexAnalysis.subdifferential_add_const`: `∂(f + c) x = ∂f x` for a real constant `c`.
* `ConvexAnalysis.subdifferential_add_inner`: the **tilt rule** `∂(f + ⟪a, ·⟫) x = ∂f x + a`.
* `ConvexAnalysis.normalCone_eq_singleton_zero_of_mem_interior`: `N_C x = {0}` at an interior
  point of `C`.
* `ConvexAnalysis.subdifferential_add_convexIndicator_of_mem_interior`: `∂(f + ι_C) x = ∂f x` at an
  interior point `x` of `C`, for convex `f`, without a continuity condition.
* `ConvexAnalysis.subdifferential_max_of_eq`: the **max rule for two functions**,
  `∂ max(f, g) x = conv (∂f x ∪ ∂g x)` if `f x = g x`, and
  `ConvexAnalysis.subdifferential_max_of_lt`, `ConvexAnalysis.subdifferential_max_of_gt` for an
  inactive function.

## Implementation notes

The rules for `f + c` and `f + ⟪a, ·⟫` hold for every `f`. The rule for `f + ι_C` at an interior
point uses convexity of `f` to pass from the local subgradient inequality near `x` to the global
one (`ConvexAnalysis.ConvexFun.forall_le_of_eventually_le`); `x ∈ dom f` is not a hypothesis,
since a subgradient exists only where `f x` is finite. It needs neither continuity of `f` nor
convexity of `C`, unlike the sum rule `ConvexAnalysis.subdifferential_add_convexIndicator`. The
max rule for two functions is the case `ι = Bool` of
`ConvexAnalysis.subdifferential_iSup_eq_convexHull`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Proposition 6.44, Chapter 16 and Theorem 18.5.

## Tags

subdifferential, subgradient, tilt, normal cone, indicator function, max rule
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}
  {C : Set H} {a u x : H}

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

/-- The normal cone at an interior point of `C` is `{0}` [BC, Proposition 6.44][BC] (there for
nonempty convex `C` and points of the core, which contains the interior). Here `C` is any set. -/
theorem normalCone_eq_singleton_zero_of_mem_interior (hx : x ∈ interior C) :
    normalCone C x = {0} := by
  refine eq_singleton_iff_unique_mem.2 ⟨zero_mem_normalCone (interior_subset hx), fun u hu ↦ ?_⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • u ∈ C :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).eventually
      (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨t, htC, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h := hu.2 _ htC
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hle : ‖u‖ ^ 2 ≤ 0 := by nlinarith [mem_Ioi.1 ht]
  have h0 : ‖u‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  simpa using h0

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- The indicator function is nonnegative. -/
private theorem convexIndicator_nonneg (C : Set H) (y : H) : 0 ≤ convexIndicator C y := by
  by_cases hy : y ∈ C
  · rw [convexIndicator_of_mem hy]
  · rw [convexIndicator_of_notMem hy]
    exact le_top

/-- At an interior point `x` of `C`, the indicator of `C` does not change the subdifferential of
a convex function: `∂(f + ι_C) x = ∂f x`. No continuity of `f`, no convexity of `C` and no
hypothesis `x ∈ dom f` are needed (both sides are empty unless `f x` is finite). The inclusion
`⊇` holds for every `f` and every `x ∈ C`. -/
theorem subdifferential_add_convexIndicator_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior C) :
    subdifferential (f + convexIndicator C) x = subdifferential f x := by
  have hxC : x ∈ C := interior_subset hx
  have hfx : (f + convexIndicator C) x = f x := by
    simp [convexIndicator_of_mem hxC]
  ext u
  simp only [mem_subdifferential]
  constructor
  · intro hu
    have hdom : x ∈ effectiveDomain f := by
      have h := hu.mem_effectiveDomain
      rwa [mem_effectiveDomain, hfx] at h
    refine ⟨hdom, hfx ▸ hu.bot_lt, fun y ↦ ?_⟩
    -- near `x`, the points `x + t • (y - x)` lie in `C`, where `f + ι_C = f`
    have hC : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • (y - x) ∈ C :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).eventually
        (mem_interior_iff_mem_nhds.1 hx)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        f x + ((t * ⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ f (x + t • (y - x)) := by
      filter_upwards [hC.filter_mono nhdsWithin_le_nhds] with t ht
      have h := hu.le (x + t • (y - x))
      rwa [hfx, add_sub_cancel_left, real_inner_smul_left, Pi.add_apply,
        convexIndicator_of_mem ht, add_zero] at h
    simpa using hf.forall_le_of_eventually_le hdom hev 1 one_pos
  · intro hu
    refine ⟨?_, ?_, fun y ↦ ?_⟩
    · rw [mem_effectiveDomain, hfx]
      exact hu.mem_effectiveDomain
    · rw [hfx]
      exact hu.bot_lt
    · rw [hfx, Pi.add_apply]
      exact (hu.le y).trans (le_add_of_nonneg_right (convexIndicator_nonneg C y))

section Max

variable [CompleteSpace H]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The maximum of two functions as a supremum over `Bool`. -/
private theorem max_eq_iSup_cond (f g : H → EReal) :
    (fun y ↦ max (f y) (g y)) = fun y ↦ ⨆ b : Bool, cond b f g y := by
  ext y
  rw [iSup_bool_eq]
  rfl

/-- The max rule over `Bool`, with the active set written out. -/
private theorem subdifferential_max_eq (hf : ConvexFun f) (hg : ConvexFun g)
    (hfc : UpperSemicontinuousAt f x) (hgc : UpperSemicontinuousAt g x) :
    subdifferential (fun y ↦ max (f y) (g y)) x =
      convexHull ℝ ((⋃ (_ : f x = max (f x) (g x)), subdifferential f x) ∪
        ⋃ (_ : g x = max (f x) (g x)), subdifferential g x) := by
  rw [max_eq_iSup_cond, subdifferential_iSup_eq_convexHull (fun b ↦ by cases b <;> assumption)
    (fun b ↦ by cases b <;> assumption)]
  congr 1
  ext v
  simp only [iSup_bool_eq, mem_iUnion, mem_union, Bool.exists_bool, Bool.cond_true, Bool.cond_false,
    exists_prop]
  rw [or_comm]

/-- **Max rule for two functions** (the Dubovitskii–Milyutin theorem [BC, Theorem 18.5][BC] for
two functions, there continuous at `x`): if convex `f` and `g` are upper semicontinuous at `x`
and `f x = g x`, then `∂ max(f, g) x` is the convex hull of `∂f x ∪ ∂g x`. -/
theorem subdifferential_max_of_eq (hf : ConvexFun f) (hg : ConvexFun g)
    (hfc : UpperSemicontinuousAt f x) (hgc : UpperSemicontinuousAt g x) (h : f x = g x) :
    subdifferential (fun y ↦ max (f y) (g y)) x =
      convexHull ℝ (subdifferential f x ∪ subdifferential g x) := by
  rw [subdifferential_max_eq hf hg hfc hgc]
  simp [h]

/-- The max rule at a point where only `f` is active: if `g x < f x`, then
`∂ max(f, g) x = ∂f x`, for convex `f`, `g` upper semicontinuous at `x`. -/
theorem subdifferential_max_of_lt (hf : ConvexFun f) (hg : ConvexFun g)
    (hfc : UpperSemicontinuousAt f x) (hgc : UpperSemicontinuousAt g x) (h : g x < f x) :
    subdifferential (fun y ↦ max (f y) (g y)) x = subdifferential f x := by
  rw [subdifferential_max_eq hf hg hfc hgc, max_eq_left h.le]
  simp [h.ne, (convex_subdifferential f x).convexHull_eq]

/-- The max rule at a point where only `g` is active: if `f x < g x`, then
`∂ max(f, g) x = ∂g x`, for convex `f`, `g` upper semicontinuous at `x`. -/
theorem subdifferential_max_of_gt (hf : ConvexFun f) (hg : ConvexFun g)
    (hfc : UpperSemicontinuousAt f x) (hgc : UpperSemicontinuousAt g x) (h : f x < g x) :
    subdifferential (fun y ↦ max (f y) (g y)) x = subdifferential g x := by
  simp_rw [max_comm (f _)]
  exact subdifferential_max_of_lt hg hf hgc hfc h

end Max

end ConvexAnalysis
