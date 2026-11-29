/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.SumRule
public import Mathlib.Data.EReal.BigOperators

/-!
# The sum rule for finitely many functions

## Main results

* `ConvexAnalysis.subdifferential_sum`: `∂(∑ i ∈ s, f i) x = ∑ i ∈ s, ∂(f i) x` for convex
  `f i : H → EReal` that never take the value `⊥`, if all but one of them are continuous at a
  common point `x₀` of their domains (complete `H`).
* `ConvexAnalysis.subdifferential_sum_of_mem_interior`: in finite dimension it suffices that `x₀`
  is an interior point of all but one of the domains.
* `ConvexAnalysis.continuousAt_sum`: a finite sum of `EReal` valued functions is continuous at a
  point where all summands are continuous and finite.

## Implementation notes

The proof is by induction on `s`, with the sum rule for two functions in each step. The
exceptional index `i₀` may lie outside `s`; then all summands are continuous at `x₀`. In KKT
theory the exceptional summand is the indicator of the affine constraints `{x | A x = b}`, which
is continuous nowhere, and the others are the objective and the indicators of the inequality
constraints, continuous at a Slater point.

The hypothesis that no `f i` takes the value `⊥` makes the partial sums convex
(`ConvexAnalysis.ConvexFun.add`, see `DESIGN.md`, section 3). It holds for proper functions.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapter 16.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 23.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

section Sum

variable {α ι : Type*} {s : Finset ι} {f : ι → α → EReal}

/-- A finite sum of values in `(⊥, ⊤)` lies in `(⊥, ⊤)`. -/
theorem bot_lt_sum_and_sum_lt_top {a : ι → EReal} (h : ∀ i ∈ s, ⊥ < a i ∧ a i < ⊤) :
    ⊥ < ∑ i ∈ s, a i ∧ ∑ i ∈ s, a i < ⊤ := by
  have e : ∑ i ∈ s, a i = ((∑ i ∈ s, (a i).toReal : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (h i hi).2.ne (h i hi).1.ne').symm
  rw [e]
  exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩

/-- A finite sum of functions that never take the value `⊥` never takes the value `⊥`. -/
theorem bot_lt_sum_apply (hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x) (x : α) : ⊥ < (∑ i ∈ s, f i) x := by
  classical
  rw [Finset.sum_apply]
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, EReal.bot_lt_add_iff]
    exact ⟨hbot j (Finset.mem_insert_self j s) x,
      ih fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)⟩

/-- The effective domain of a finite sum of functions that never take the value `⊥` is the
intersection of the effective domains. -/
theorem effectiveDomain_sum (hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x) :
    effectiveDomain (∑ i ∈ s, f i) = ⋂ i ∈ s, effectiveDomain (f i) := by
  classical
  ext x
  simp only [mem_effectiveDomain, mem_iInter]
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hbot' : ∀ i ∈ s, ∀ x, ⊥ < f i x := fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Pi.add_apply, lt_top_iff_ne_top,
      EReal.add_ne_top_iff_ne_top₂ (hbot j (Finset.mem_insert_self j s) x).ne'
        (bot_lt_sum_apply hbot' x).ne', ← lt_top_iff_ne_top, ← lt_top_iff_ne_top, ih hbot']
    simp

/-- A finite sum of `EReal` valued functions is continuous at a point where every summand is
continuous and finite. Addition on `EReal` is continuous away from `(⊥, ⊤)` and `(⊤, ⊥)`. -/
theorem continuousAt_sum [TopologicalSpace α] {x : α} (hc : ∀ i ∈ s, ContinuousAt (f i) x)
    (hfin : ∀ i ∈ s, ⊥ < f i x ∧ f i x < ⊤) : ContinuousAt (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact continuousAt_const
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hj' := hfin j (Finset.mem_insert_self j s)
    have hs := ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
      fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (f j x, (∑ i ∈ s, f i) x) :=
      EReal.continuousAt_add (.inl hj'.2.ne) (.inl hj'.1.ne')
    exact hadd.comp (f := fun y ↦ (f j y, (∑ i ∈ s, f i) y))
      ((hc j (Finset.mem_insert_self j s)).prodMk hs)

end Sum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} {s : Finset ι} {f : ι → H → EReal}

/-- **Sum rule for finitely many functions** [BC, Chapter 16]: for convex `f i : H → EReal` that
never take the value `⊥`, if all `f i` with `i ≠ i₀` are continuous at a point `x₀` of all the
domains, then `∂(∑ i ∈ s, f i) x = ∑ i ∈ s, ∂(f i) x` at every `x`. -/
theorem subdifferential_sum (hf : ∀ i ∈ s, ConvexFun (f i)) (hbot : ∀ i ∈ s, ∀ y, ⊥ < f i y)
    {x₀ : H} (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i)) (i₀ : ι)
    (hc : ∀ i ∈ s, i ≠ i₀ → ContinuousAt (f i) x₀) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, subdifferential_zero, Set.singleton_zero]
  | insert j s hj ih =>
    have hjs := Finset.mem_insert_self j s
    have hf' : ∀ i ∈ s, ConvexFun (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hbot' : ∀ i ∈ s, ∀ y, ⊥ < f i y := fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have hx₀' : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i) :=
      fun i hi ↦ hx₀ i (Finset.mem_insert_of_mem hi)
    have hc' : ∀ i ∈ s, i ≠ i₀ → ContinuousAt (f i) x₀ :=
      fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih hf' hbot' hx₀' hc']
    have hsum := ConvexFun.sum hf' hbot'
    have hdom : x₀ ∈ effectiveDomain (∑ i ∈ s, f i) := by
      rw [effectiveDomain_sum hbot']
      exact mem_iInter₂.2 hx₀'
    by_cases hj0 : j = i₀
    · -- the other summands are continuous at `x₀`
      refine subdifferential_add_of_continuousAt_right (hf j hjs) hsum (hx₀ j hjs) hdom ?_ x
      refine continuousAt_sum (fun i hi ↦ hc' i hi fun h ↦ hj (by rw [hj0, ← h]; exact hi))
        fun i hi ↦ ⟨hbot' i hi x₀, hx₀' i hi⟩
    · exact subdifferential_add (hf j hjs) hsum (hx₀ j hjs) hdom (hc j hjs hj0) x

/-- **Sum rule for finitely many functions in finite dimension**: it suffices that `x₀` lies in
the domain of every `f i` and in the interior of the domain of every `f i` with `i ≠ i₀`. -/
theorem subdifferential_sum_of_mem_interior [FiniteDimensional ℝ H]
    (hf : ∀ i ∈ s, ConvexFun (f i)) (hbot : ∀ i ∈ s, ∀ y, ⊥ < f i y) {x₀ : H}
    (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i)) (i₀ : ι)
    (hint : ∀ i ∈ s, i ≠ i₀ → x₀ ∈ interior (effectiveDomain (f i))) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x :=
  subdifferential_sum hf hbot hx₀ i₀
    (fun i hi hi₀ ↦ (hf i hi).continuousAt_of_mem_interior (hint i hi hi₀) (hbot i hi x₀)) x

end ConvexAnalysis
