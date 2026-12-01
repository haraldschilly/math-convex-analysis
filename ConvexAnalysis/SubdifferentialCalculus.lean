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
product space that need no qualification condition of the sum rule: locality (`∂h x = ∂f x` if
`h ≥ f` agrees with a convex `f` near `x`), the normal cone at an interior point, adding the
indicator of a set at an interior point, and the maximum of two functions. Adding a constant and
tilting by a linear function are in `ConvexAnalysis.Subgradient`
(`ConvexAnalysis.subdifferential_add_const`, `ConvexAnalysis.subdifferential_add_inner`).

## Main statements

* `ConvexAnalysis.ConvexFun.subdifferential_eq_of_le_of_eventuallyEq`: **locality**, if
  `f ≤ h`, `f` is convex and `h = f` near `x`, then `∂h x = ∂f x`.
* `ConvexAnalysis.normalCone_eq_singleton_zero_of_mem_interior`: `N_C x = {0}` at an interior
  point of `C`.
* `ConvexAnalysis.subdifferential_add_convexIndicator_of_mem_interior`: `∂(f + ι_C) x = ∂f x` at an
  interior point `x` of `C`, for convex `f`, without a continuity condition.
* `ConvexAnalysis.subdifferential_max_of_eq`: the **max rule for two functions**,
  `∂ max(f, g) x = conv (∂f x ∪ ∂g x)` if `f x = g x`, and
  `ConvexAnalysis.subdifferential_max_of_lt`, `ConvexAnalysis.subdifferential_max_of_gt` for an
  inactive function, which need convexity only of the active one.

## Implementation notes

Locality uses convexity of `f` to pass from the subgradient inequality near `x` to the global one
(`ConvexAnalysis.ConvexFun.forall_le_of_eventually_le`); `x ∈ dom f` is not a hypothesis, since a
subgradient exists only where `f x` is finite. The rule for `f + ι_C` at an interior point is its
case `h = f + ι_C`; it needs neither continuity of `f` nor convexity of `C`, unlike the sum rule
`ConvexAnalysis.subdifferential_add_convexIndicator`. The normal cone is the case `f = 0`. The
max rule with both functions active is the case `ι = Bool` of
`ConvexAnalysis.subdifferential_iSup_eq_convexHull` and needs upper semicontinuity; with one
function inactive, it is locality, since a convex function that is upper semicontinuous and finite
at `x` is continuous there (`ConvexAnalysis.ConvexFun.continuousAt_of_eventually_le`), so the
inactive function stays below the active one near `x`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Proposition 6.44 and Theorem 18.5.

## Tags

subdifferential, subgradient, locality, normal cone, indicator function, max rule
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g h : H → EReal}
  {C : Set H} {x : H}

/-- **Locality of the subdifferential**: if `f` is convex, `f ≤ h`, and `h = f` near `x`, then
`∂h x = ∂f x`. The inclusion `∂f x ⊆ ∂h x` needs only `f ≤ h` and `h x = f x`; the other one
needs convexity of `f`, to pass from the subgradient inequality near `x` to all of `H`. -/
theorem ConvexFun.subdifferential_eq_of_le_of_eventuallyEq (hf : ConvexFun f) (hle : f ≤ h)
    (heq : h =ᶠ[𝓝 x] f) : subdifferential h x = subdifferential f x := by
  have hx : h x = f x := heq.eq_of_nhds
  ext u
  simp only [mem_subdifferential]
  constructor
  · intro hu
    have hdom : x ∈ effectiveDomain f := by
      have h' := hu.mem_effectiveDomain
      rwa [mem_effectiveDomain, hx] at h'
    refine ⟨hdom, hx ▸ hu.bot_lt, fun y ↦ ?_⟩
    -- near `x`, the points `x + t • (y - x)` lie where `h = f`
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), h (x + t • (y - x)) = f (x + t • (y - x)) :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).eventually heq
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        f x + ((t * ⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ f (x + t • (y - x)) := by
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with t ht
      have h' := hu.le (x + t • (y - x))
      rwa [hx, add_sub_cancel_left, real_inner_smul_left, ht] at h'
    simpa using hf.forall_le_of_eventually_le hdom hev 1 one_pos
  · intro hu
    refine ⟨?_, ?_, fun y ↦ ?_⟩
    · rw [mem_effectiveDomain, hx]
      exact hu.mem_effectiveDomain
    · rw [hx]
      exact hu.bot_lt
    · rw [hx]
      exact (hu.le y).trans (hle y)

omit [InnerProductSpace ℝ H] in
/-- Near an interior point of `C`, the indicator of `C` is `0`. -/
private theorem convexIndicator_eventuallyEq_zero (hx : x ∈ interior C) :
    convexIndicator C =ᶠ[𝓝 x] 0 := by
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
  simp [convexIndicator_of_mem hy]

/-- The normal cone at an interior point of `C` is `{0}`, [BC, Proposition 6.44 (ii)][BC] (there
for nonempty convex `C` and points of the core, which contains the interior). Here `C` is any
set. -/
theorem normalCone_eq_singleton_zero_of_mem_interior (hx : x ∈ interior C) :
    normalCone C x = {0} := by
  rw [← subdifferential_convexIndicator, ← subdifferential_zero x]
  exact convexFun_zero.subdifferential_eq_of_le_of_eventuallyEq (convexIndicator_nonneg C)
    (convexIndicator_eventuallyEq_zero hx)

/-- At an interior point `x` of `C`, the indicator of `C` does not change the subdifferential of
a convex function: `∂(f + ι_C) x = ∂f x`. No continuity of `f`, no convexity of `C` and no
hypothesis `x ∈ dom f` are needed (both sides are empty unless `f x` is finite). The inclusion
`⊇` holds for every `f` and every `x ∈ C`. -/
theorem subdifferential_add_convexIndicator_of_mem_interior (hf : ConvexFun f)
    (hx : x ∈ interior C) :
    subdifferential (f + convexIndicator C) x = subdifferential f x := by
  refine hf.subdifferential_eq_of_le_of_eventuallyEq
    (fun y ↦ le_add_of_nonneg_right (convexIndicator_nonneg C y)) ?_
  filter_upwards [convexIndicator_eventuallyEq_zero hx] with y hy
  simp [hy]

/-- The max rule at a point where only `f` is active: if `g x < f x`, then
`∂ max(f, g) x = ∂f x`, for convex `f` upper semicontinuous at `x` and any `g` upper
semicontinuous at `x`. -/
theorem subdifferential_max_of_lt (hf : ConvexFun f) (hfc : UpperSemicontinuousAt f x)
    (hgc : UpperSemicontinuousAt g x) (h : g x < f x) :
    subdifferential (fun y ↦ max (f y) (g y)) x = subdifferential f x := by
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · rw [subdifferential_eq_empty_of_eq_top htop,
      subdifferential_eq_empty_of_eq_top (by simp [htop])]
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc (lt_top_iff_ne_top.2 htop)
  obtain ⟨c, hgc', hcf⟩ := exists_between h
  have hev : (fun y ↦ max (f y) (g y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hgc c hgc', (hf.continuousAt_of_eventually_le hM).eventually (lt_mem_nhds hcf)]
      with y h1 h2
    exact max_eq_left (h1.trans h2).le
  exact hf.subdifferential_eq_of_le_of_eventuallyEq (fun y ↦ le_max_left _ _) hev

/-- The max rule at a point where only `g` is active: if `f x < g x`, then
`∂ max(f, g) x = ∂g x`, for convex `g` upper semicontinuous at `x` and any `f` upper
semicontinuous at `x`. -/
theorem subdifferential_max_of_gt (hg : ConvexFun g) (hfc : UpperSemicontinuousAt f x)
    (hgc : UpperSemicontinuousAt g x) (h : f x < g x) :
    subdifferential (fun y ↦ max (f y) (g y)) x = subdifferential g x := by
  simp_rw [max_comm (f _)]
  exact subdifferential_max_of_lt hg hgc hfc h

section Max

variable [CompleteSpace H]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The maximum of two functions as a supremum over `Bool`. -/
private theorem max_eq_iSup_cond (f g : H → EReal) :
    (fun y ↦ max (f y) (g y)) = fun y ↦ ⨆ b : Bool, cond b f g y := by
  ext y
  rw [iSup_bool_eq]
  rfl

/-- **Max rule for two functions** (the Dubovitskii–Milyutin theorem [BC, Theorem 18.5][BC] for
two functions, there continuous at `x`): if convex `f` and `g` are upper semicontinuous at `x`
and `f x = g x`, then `∂ max(f, g) x` is the convex hull of `∂f x ∪ ∂g x`. -/
theorem subdifferential_max_of_eq (hf : ConvexFun f) (hg : ConvexFun g)
    (hfc : UpperSemicontinuousAt f x) (hgc : UpperSemicontinuousAt g x) (h : f x = g x) :
    subdifferential (fun y ↦ max (f y) (g y)) x =
      convexHull ℝ (subdifferential f x ∪ subdifferential g x) := by
  rw [max_eq_iSup_cond, subdifferential_iSup_eq_convexHull
    (fun b _ ↦ by cases b <;> assumption) (fun b ↦ by cases b <;> assumption)]
  congr 1
  ext v
  simp [iSup_bool_eq, h, or_comm]

end Max

end ConvexAnalysis
