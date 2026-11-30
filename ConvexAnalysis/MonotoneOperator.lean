/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Prox

/-!
# Monotone operators

## Main definitions

* `ConvexAnalysis.IsMonotoneOp T`: a set-valued operator `T : H → Set H` is monotone,
  `⟪x - y, u - v⟫ ≥ 0` for `u ∈ T x`, `v ∈ T y`.
* `ConvexAnalysis.IsMaximalMonotone T`: `T` is monotone and every point `(x, u)` that is
  monotonically related to the graph of `T` lies on it.
* `ConvexAnalysis.resolvent T x = {p | x - p ∈ T p}`, the resolvent `(id + T)⁻¹`. It is
  `protected`, since Mathlib has a root `resolvent` in spectral theory.

## Main results

* `ConvexAnalysis.IsMonotoneOp.norm_sub_sq_le_inner`: the resolvent of a monotone operator is
  firmly nonexpansive, in particular single valued (`IsMonotoneOp.resolvent_subsingleton`) and
  nonexpansive.
* `ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_of_surjective`: the easy direction of **Minty's
  theorem**: a monotone `T` with `id + T` surjective is maximal monotone.
* `ConvexAnalysis.ConvexFun.isMaximalMonotone_subdifferential`: **Rockafellar's theorem** for
  Hilbert spaces: the subdifferential of a proper lower semicontinuous convex function is maximal
  monotone. The surjectivity of `id + ∂f` is the existence of proximal points.
* `ConvexAnalysis.ConvexFun.resolvent_subdifferential`: the resolvent of `∂f` is `prox f`.

The converse direction of Minty's theorem (a maximal monotone operator has `id + T` surjective)
is not formalized.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 20, 21 and 23.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → Set H}
  {f : H → EReal} {x y p q : H}

/-- A set-valued operator `T : H → Set H` is **monotone** if `⟪x - y, u - v⟫ ≥ 0` whenever
`u ∈ T x` and `v ∈ T y` [BC, Chapter 20]. -/
def IsMonotoneOp (T : H → Set H) : Prop :=
  ∀ ⦃x y u v⦄, u ∈ T x → v ∈ T y → 0 ≤ ⟪x - y, u - v⟫_ℝ

/-- A monotone operator is **maximal monotone** if every point `(x, u)` that is monotonically
related to its graph lies on the graph [BC, Chapter 20]. -/
def IsMaximalMonotone (T : H → Set H) : Prop :=
  IsMonotoneOp T ∧ ∀ x u, (∀ y v, v ∈ T y → 0 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ T x

/-- The **resolvent** `(id + T)⁻¹` of `T`: the points `p` with `x - p ∈ T p` [BC, Chapter 23]. -/
protected def resolvent (T : H → Set H) (x : H) : Set H :=
  {p | x - p ∈ T p}

omit [InnerProductSpace ℝ H] in
@[simp]
theorem mem_resolvent : p ∈ ConvexAnalysis.resolvent T x ↔ x - p ∈ T p :=
  Iff.rfl

/-- The subdifferential of any function is monotone [BC, Chapter 20]. -/
theorem isMonotoneOp_subdifferential (f : H → EReal) : IsMonotoneOp (subdifferential f) :=
  fun _ _ _ _ hu hv ↦ inner_sub_sub_nonneg_of_mem_subdifferential hu hv

/-- The resolvent of a monotone operator is **firmly nonexpansive** [BC, Chapter 23]:
`‖p - q‖² ≤ ⟪p - q, x - y⟫` for `p ∈ J_T x` and `q ∈ J_T y`. -/
theorem IsMonotoneOp.norm_sub_sq_le_inner (hT : IsMonotoneOp T)
    (hp : p ∈ ConvexAnalysis.resolvent T x) (hq : q ∈ ConvexAnalysis.resolvent T y) :
    ‖p - q‖ ^ 2 ≤ ⟪p - q, x - y⟫_ℝ := by
  have h := hT hp hq
  rw [show x - p - (y - q) = (x - y) - (p - q) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq] at h
  linarith

/-- The resolvent of a monotone operator is nonexpansive. -/
theorem IsMonotoneOp.norm_sub_le (hT : IsMonotoneOp T) (hp : p ∈ ConvexAnalysis.resolvent T x)
    (hq : q ∈ ConvexAnalysis.resolvent T y) : ‖p - q‖ ≤ ‖x - y‖ := by
  have h := (hT.norm_sub_sq_le_inner hp hq).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · nlinarith

/-- The resolvent of a monotone operator has at most one value at each point. -/
theorem IsMonotoneOp.resolvent_subsingleton (hT : IsMonotoneOp T) (x : H) :
    (ConvexAnalysis.resolvent T x).Subsingleton := fun p hp q hq ↦ by
  have h := hT.norm_sub_le hp hq
  rw [sub_self, norm_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- The easy direction of **Minty's theorem** [BC, Chapter 21]: a monotone operator `T` such that
`id + T` is surjective (every resolvent value exists) is maximal monotone. -/
theorem IsMonotoneOp.isMaximalMonotone_of_surjective (hT : IsMonotoneOp T)
    (hsurj : ∀ z, (ConvexAnalysis.resolvent T z).Nonempty) : IsMaximalMonotone T := by
  refine ⟨hT, fun x u hrel ↦ ?_⟩
  obtain ⟨p, hp⟩ := hsurj (x + u)
  have h := hrel p (x + u - p) hp
  rw [show u - (x + u - p) = -(x - p) by abel, inner_neg_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at h
  have hpx : p = x := (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))))).symm
  rw [mem_resolvent, hpx, add_sub_cancel_left] at hp
  exact hp

variable [CompleteSpace H]

/-- The resolvent of `∂f` is `prox f`, for proper lower semicontinuous convex `f`
[BC, Chapter 23]. -/
theorem ConvexFun.resolvent_subdifferential (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (x : H) : ConvexAnalysis.resolvent (subdifferential f) x = {prox f x} := by
  ext q
  rw [mem_resolvent, mem_singleton_iff, mem_subdifferential, eq_comm, hf.prox_eq_iff hlsc hp]

/-- **Rockafellar's theorem** for Hilbert spaces [BC, Chapter 21]: the subdifferential of a proper
lower semicontinuous convex function is maximal monotone. -/
theorem ConvexFun.isMaximalMonotone_subdifferential (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) : IsMaximalMonotone (subdifferential f) :=
  (isMonotoneOp_subdifferential f).isMaximalMonotone_of_surjective fun z ↦
    ⟨prox f z, hf.hasSubgradientAt_prox hlsc hp z⟩

end ConvexAnalysis
