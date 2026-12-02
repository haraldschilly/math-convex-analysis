/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.SumRule
public import Mathlib.Data.EReal.BigOperators

/-!
# The sum rule for finitely many functions

The subdifferential of a finite sum of convex functions `f i : H → EReal` on a real Hilbert space
is the sum of the subdifferentials, if all but one of the functions are continuous at a common
point of the domains [BC, Corollary 16.50][BC]; in finite dimension an interior point suffices.

## Main statements

* `ConvexAnalysis.subdifferential_sum`: `∂(∑ i ∈ s, f i) x = ∑ i ∈ s, ∂(f i) x` for convex
  `f i : H → EReal`, if all but one of them are continuous at a common point `x₀` of their domains
  (complete `H`).
* `ConvexAnalysis.subdifferential_sum_of_continuousAt`: the case where all `f i` are continuous at
  `x₀`, and `ConvexAnalysis.subdifferential_add_sum`, `∂(g + ∑ f i) x = ∂g x + ∑ ∂(f i) x` for any
  convex `g`.
* `ConvexAnalysis.subdifferential_sum_of_mem_interior`: in finite dimension it suffices that `x₀`
  is an interior point of all but one of the domains.
* `ConvexAnalysis.subset_subdifferential_sum`: the easy inclusion, for any `f i`.
* `ConvexAnalysis.continuousAt_sum`: a finite sum of `EReal` valued functions is continuous at a
  point where all summands are continuous and less than `⊤`.
* `ConvexAnalysis.lowerSemicontinuous_sum_of_bot_lt`: a finite sum of lower semicontinuous `EReal`
  valued functions that never take the value `⊥` is lower semicontinuous.

## Implementation notes

[BC, Corollary 16.50][BC] states the rule for lower semicontinuous proper convex functions under
conditions on the strong relative interiors of the domains; here the functions need not be lower
semicontinuous, and the qualification is continuity. The proof is by induction on `s`, with the sum
rule for two functions in each step. The exceptional index `i₀` may lie outside `s`; then all
summands are continuous at `x₀`. In KKT theory the exceptional summand is the indicator of the
affine constraints `{x | A x = b}`, which is continuous at none of its points unless `A = 0`, and
the others are the objective and the indicators of the inequality constraints, continuous at a
Slater point; this is the form of `ConvexAnalysis.subdifferential_add_sum`.

No properness is assumed. If some `f i` takes the value `⊥`, both sides of the rule are empty.
Otherwise the partial sums are convex (`ConvexAnalysis.ConvexFun.sum`, see `DESIGN.md`,
section 3).

## References

* [I. Ekeland, R. Temam, *Convex Analysis and Variational Problems*][ET], North-Holland, 1976,
  Chapter I.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorem 23.8.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Corollary 16.50.

## Tags

subdifferential, sum rule, Moreau–Rockafellar theorem, convex function, constraint qualification
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

section Sum

variable {α ι : Type*} {s : Finset ι} {f : ι → α → EReal}

/-- A finite sum of values below `⊤` is below `⊤`; no value needs to be above `⊥`. -/
theorem sum_lt_top {a : ι → EReal} (h : ∀ i ∈ s, a i < ⊤) : ∑ i ∈ s, a i < ⊤ :=
  Finset.sum_induction a (· < ⊤) (fun _ _ ha hb ↦ EReal.add_lt_top ha.ne hb.ne)
    EReal.zero_lt_top h

/-- A finite sum of functions is greater than `⊥` at a point where every summand is. -/
theorem bot_lt_sum_apply {x : α} (hbot : ∀ i ∈ s, ⊥ < f i x) : ⊥ < (∑ i ∈ s, f i) x := by
  rw [Finset.sum_apply]
  exact WithBot.bot_lt_sum_iff.2 hbot

/-- The effective domain of a finite sum contains the intersection of the effective domains. -/
theorem iInter_effectiveDomain_subset_effectiveDomain_sum :
    ⋂ i ∈ s, effectiveDomain (f i) ⊆ effectiveDomain (∑ i ∈ s, f i) := fun x hx ↦ by
  rw [mem_effectiveDomain, Finset.sum_apply]
  exact sum_lt_top fun i hi ↦ mem_iInter₂.1 hx i hi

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
        (bot_lt_sum_apply fun i hi ↦ hbot' i hi x).ne', ← lt_top_iff_ne_top,
      ← lt_top_iff_ne_top, ih hbot']
    simp

/-- A finite sum of `EReal` valued functions is continuous at a point where every summand is
continuous and less than `⊤`. Addition on `EReal` is continuous away from `(⊥, ⊤)` and
`(⊤, ⊥)`. -/
theorem continuousAt_sum [TopologicalSpace α] {x : α} (hc : ∀ i ∈ s, ContinuousAt (f i) x)
    (htop : ∀ i ∈ s, f i x < ⊤) : ContinuousAt (∑ i ∈ s, f i) x :=
  (Finset.sum_induction f (fun φ ↦ ContinuousAt φ x ∧ φ x < ⊤)
    (fun φ ψ hφ hψ ↦ ⟨(EReal.continuousAt_add (p := (φ x, ψ x)) (.inl hφ.2.ne)
      (.inr hψ.2.ne)).comp (f := fun y ↦ (φ y, ψ y)) (hφ.1.prodMk hψ.1),
      EReal.add_lt_top hφ.2.ne hψ.2.ne⟩)
    ⟨continuousAt_const, EReal.zero_lt_top⟩ fun i hi ↦ ⟨hc i hi, htop i hi⟩).1

/-- A finite sum of lower semicontinuous `EReal` valued functions that never take the value `⊥` is
lower semicontinuous. Mathlib's `lowerSemicontinuous_sum` needs `ContinuousAdd`, which `EReal`
does not have; addition is continuous away from `(⊥, ⊤)` and `(⊤, ⊥)`. -/
theorem lowerSemicontinuous_sum_of_bot_lt [TopologicalSpace α]
    (hf : ∀ i ∈ s, LowerSemicontinuous (f i)) (hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x) :
    LowerSemicontinuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ∀ x, ⊥ < ∑ j ∈ s, f j x := fun x ↦ by
      simpa [Finset.sum_apply] using bot_lt_sum_apply (s := s) (f := f) (x := x)
        fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj) x
    refine (hf i (Finset.mem_insert_self i s)).add'
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj))
      fun x ↦ EReal.continuousAt_add (Or.inr (hs x).ne')
        (Or.inl (hbot i (Finset.mem_insert_self i s) x).ne')

end Sum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} {s : Finset ι} {f : ι → H → EReal}

/-- A sum of subgradients is a subgradient of the sum. -/
theorem HasSubgradientAt.sum {u : ι → H} {x : H} (h : ∀ i ∈ s, HasSubgradientAt (f i) (u i) x) :
    HasSubgradientAt (∑ i ∈ s, f i) (∑ i ∈ s, u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isMinOn_iff]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The easy inclusion of the sum rule, for any `f i`: `∑ ∂(f i) x ⊆ ∂(∑ f i) x`. -/
theorem subset_subdifferential_sum (s : Finset ι) (f : ι → H → EReal) (x : H) :
    ∑ i ∈ s, subdifferential (f i) x ⊆ subdifferential (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (Set.add_subset_add_left ih).trans (subset_subdifferential_add _ _ x)

/-- If one summand takes the value `⊥`, both sides of the sum rule are empty. -/
private theorem subdifferential_sum_eq_empty_of_eq_bot {j : ι} (hj : j ∈ s) {y : H}
    (hy : f j y = ⊥) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∅ ∧ ∑ i ∈ s, subdifferential (f i) x = ∅ := by
  classical
  have hl : subdifferential (f j) x = ∅ :=
    eq_empty_iff_forall_notMem.2 fun u hu ↦ hu.isProper.ne_bot y hy
  constructor
  · refine eq_empty_iff_forall_notMem.2 fun u hu ↦ hu.isProper.ne_bot y ?_
    rw [Finset.sum_apply, ← Finset.add_sum_erase s _ hj, hy, EReal.bot_add]
  · rw [← Finset.add_sum_erase s _ hj, hl, Set.empty_add]

variable [CompleteSpace H]

/-- The sum rule for summands that never take the value `⊥`, by induction on `s`. -/
private theorem subdifferential_sum_of_bot_lt (hf : ∀ i ∈ s, ConvexFun (f i))
    (hbot : ∀ i ∈ s, ∀ y, ⊥ < f i y) {x₀ : H} (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i))
    (i₀ : ι) (hc : ∀ i ∈ s, i ≠ i₀ → ContinuousAt (f i) x₀) (x : H) :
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
    have hdom : x₀ ∈ effectiveDomain (∑ i ∈ s, f i) :=
      iInter_effectiveDomain_subset_effectiveDomain_sum (mem_iInter₂.2 hx₀')
    by_cases hj0 : j = i₀
    · -- the other summands are continuous at `x₀`
      refine subdifferential_add_of_continuousAt_right (hf j hjs) hsum (hx₀ j hjs) hdom ?_ x
      exact continuousAt_sum (fun i hi ↦ hc' i hi fun h ↦ hj (by rw [hj0, ← h]; exact hi)) hx₀'
    · exact subdifferential_add (hf j hjs) hsum (hx₀ j hjs) hdom (hc j hjs hj0) x

/-- **Sum rule for finitely many functions**: for convex `f i : H → EReal`, if all `f i` with
`i ≠ i₀` are continuous at a point `x₀` of all the domains, then
`∂(∑ i ∈ s, f i) x = ∑ i ∈ s, ∂(f i) x` at every `x`. No properness is assumed. This is the
classical continuity form [ET, Chapter I][ET]; [R, Theorem 23.8][R] has it on `ℝⁿ` under the
relative interior condition `⋂ i, ri (dom (f i)) ≠ ∅`, which there follows from the condition
here, with a refinement for polyhedral functions. -/
theorem subdifferential_sum (hf : ∀ i ∈ s, ConvexFun (f i)) {x₀ : H}
    (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i)) (i₀ : ι)
    (hc : ∀ i ∈ s, i ≠ i₀ → ContinuousAt (f i) x₀) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x := by
  by_cases hbot : ∀ i ∈ s, ∀ y, ⊥ < f i y
  · exact subdifferential_sum_of_bot_lt hf hbot hx₀ i₀ hc x
  · push Not at hbot
    obtain ⟨j, hj, y, hy⟩ := hbot
    obtain ⟨h1, h2⟩ := subdifferential_sum_eq_empty_of_eq_bot hj (le_bot_iff.1 hy) x
    rw [h1, h2]

/-- The sum rule when every `f i` is continuous at a common point `x₀` of the domains. -/
theorem subdifferential_sum_of_continuousAt (hf : ∀ i ∈ s, ConvexFun (f i)) {x₀ : H}
    (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i)) (hc : ∀ i ∈ s, ContinuousAt (f i) x₀) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · rw [Finset.sum_empty, Finset.sum_empty, subdifferential_zero, Set.singleton_zero]
  · exact subdifferential_sum hf hx₀ i₀ (fun i hi _ ↦ hc i hi) x

/-- The sum rule in the form used for KKT conditions: `∂(g + ∑ f i) x = ∂g x + ∑ ∂(f i) x` for
convex `g` and `f i`, if every `f i` is continuous at a point `x₀` of all the domains; `g` needs
no continuity. -/
theorem subdifferential_add_sum {g : H → EReal} (hg : ConvexFun g)
    (hf : ∀ i ∈ s, ConvexFun (f i)) {x₀ : H} (hx₀g : x₀ ∈ effectiveDomain g)
    (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i)) (hc : ∀ i ∈ s, ContinuousAt (f i) x₀) (x : H) :
    subdifferential (g + ∑ i ∈ s, f i) x =
      subdifferential g x + ∑ i ∈ s, subdifferential (f i) x := by
  classical
  -- index the summands by `Option ι`, with `none ↦ g`
  have h := subdifferential_sum (s := s.insertNone) (f := fun o ↦ o.elim g f)
    (fun o ho ↦ by cases o <;> simp_all) (x₀ := x₀) (fun o ho ↦ by cases o <;> simp_all) none
    (fun o ho h ↦ by cases o <;> simp_all) x
  simpa [Finset.sum_insertNone] using h

omit [CompleteSpace H] in
/-- **Sum rule for finitely many functions in finite dimension**: it suffices that `x₀` lies in
the domain of every `f i` and in the interior of the domain of every `f i` with `i ≠ i₀`. -/
theorem subdifferential_sum_of_mem_interior [FiniteDimensional ℝ H]
    (hf : ∀ i ∈ s, ConvexFun (f i)) {x₀ : H} (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i)) (i₀ : ι)
    (hint : ∀ i ∈ s, i ≠ i₀ → x₀ ∈ interior (effectiveDomain (f i))) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x :=
  subdifferential_sum hf hx₀ i₀
    (fun i hi hi₀ ↦ (hf i hi).continuousAt_of_mem_interior (hint i hi hi₀)) x

end ConvexAnalysis
