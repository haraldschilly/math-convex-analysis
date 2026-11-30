/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Brouwer

/-!
# The Poincaré–Miranda theorem

A continuous map `f` on a box `[a, b] ⊆ ℝⁿ` whose `i`-th component has opposite signs on the two
faces `x i = a i` and `x i = b i` of the box, for every `i`, has a zero in the box. In dimension
one this is the intermediate value theorem. In interval methods of global optimization it is the
classical existence test for a zero of `f` in a box (Miranda's test).

## Main statements

* `ConvexAnalysis.exists_mem_Icc_eq_zero`: the **Poincaré–Miranda theorem** on `Icc a b` in
  `ι → ℝ`, with `f x i ≤ 0` on the faces `x i = a i` and `0 ≤ f x i` on the faces `x i = b i`
  ([Granas–Dugundji, Section 5.9, (C.3)][GranasDugundji2003], there on the cube `[-1, 1]ⁿ`).
* `ConvexAnalysis.exists_mem_Icc_eq_zero'`: the same with the opposite signs, and
  `ConvexAnalysis.exists_mem_Icc_eq_zero_of_forall_or`, with the signs chosen per coordinate.
* `ConvexAnalysis.exists_mem_eq_zero_euclideanSpace`: the theorem on a box of
  `EuclideanSpace ℝ ι`.
* `ConvexAnalysis.exists_mem_Icc_eq_zero_real`: the one-dimensional case, derived from the
  general one; Mathlib's intermediate value theorem `intermediate_value_Icc` gives it directly.

## Implementation notes

Brouwer's theorem for boxes (`ConvexAnalysis.exists_isFixedPt_Icc`) applies to the map
`x ↦ clamp (x - f x)`, where `clamp` projects each coordinate onto `[a i, b i]`. At a fixed
point `x`, a coordinate `x i - f x i` that is clamped forces `x i` to a face, where the sign
condition contradicts the direction of the clamping; so no coordinate is clamped and `f x = 0`.

## References

* [H. Poincaré, *Sur certaines solutions particulières du problème des trois corps*][Poincare1883],
  C. R. Acad. Sci. Paris 97 (1883), 251–252.
* [C. Miranda, *Un'osservazione su un teorema di Brouwer*][Miranda1940], Boll. Un. Mat. Ital. (2) 3
  (1940), 5–7.
* [W. Kulpa, *The Poincaré–Miranda theorem*][Kulpa1997], Amer. Math. Monthly 104 (1997), 545–550.
* [A. Granas, J. Dugundji, *Fixed Point Theory*][GranasDugundji2003], Springer, 2003, Section 5.9,
  exercise (C.3).

## Tags

Poincaré–Miranda theorem, Miranda's existence test, intermediate value theorem, box, Brouwer fixed
point theorem
-/

public section

open Set

namespace ConvexAnalysis

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}

/-- The **Poincaré–Miranda theorem** ([Poincaré][Poincare1883], [Miranda][Miranda1940]): a
continuous map `f` on a box `Icc a b` in `ι → ℝ` with `f x i ≤ 0` on the faces `x i = a i` and
`0 ≤ f x i` on the faces `x i = b i` has a zero in the box. The exercise
[Granas–Dugundji, Section 5.9, (C.3)][GranasDugundji2003] states it on the cube `[-1, 1]ⁿ`. -/
theorem exists_mem_Icc_eq_zero (hab : a ≤ b) {f : (ι → ℝ) → ι → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : ∀ x ∈ Icc a b, ∀ i, x i = a i → f x i ≤ 0)
    (hb : ∀ x ∈ Icc a b, ∀ i, x i = b i → 0 ≤ f x i) :
    ∃ x ∈ Icc a b, f x = 0 := by
  set g : (ι → ℝ) → ι → ℝ := fun x i ↦ max (a i) (min (b i) (x i - f x i))
  have hg : ContinuousOn g (Icc a b) := continuousOn_pi.2 fun i ↦
    (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
      ((continuous_apply i).continuousOn.sub (continuousOn_pi.1 hf i))
  have hgK : MapsTo g (Icc a b) (Icc a b) := fun x _ ↦
    ⟨fun i ↦ le_max_left _ _, fun i ↦ max_le (hab i) (min_le_left _ _)⟩
  obtain ⟨x, hx, hfix⟩ := exists_isFixedPt_Icc hab hg hgK
  refine ⟨x, hx, funext fun i ↦ ?_⟩
  rw [Pi.zero_apply]
  have hi : max (a i) (min (b i) (x i - f x i)) = x i := congrFun hfix.eq i
  rcases lt_or_ge (x i - f x i) (a i) with h1 | h1
  · have hxa : x i = a i := by rw [← hi, max_eq_left ((min_le_right _ _).trans h1.le)]
    linarith [ha x hx i hxa]
  rcases lt_or_ge (b i) (x i - f x i) with h2 | h2
  · have hxb : x i = b i := by rw [← hi, min_eq_left h2.le, max_eq_right (hab i)]
    linarith [hb x hx i hxb]
  rw [min_eq_right h2, max_eq_right h1] at hi
  linarith

/-- The **Poincaré–Miranda theorem** with the opposite signs: `0 ≤ f x i` on the faces
`x i = a i` and `f x i ≤ 0` on the faces `x i = b i`. -/
theorem exists_mem_Icc_eq_zero' (hab : a ≤ b) {f : (ι → ℝ) → ι → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : ∀ x ∈ Icc a b, ∀ i, x i = a i → 0 ≤ f x i)
    (hb : ∀ x ∈ Icc a b, ∀ i, x i = b i → f x i ≤ 0) :
    ∃ x ∈ Icc a b, f x = 0 := by
  obtain ⟨x, hx, h⟩ := exists_mem_Icc_eq_zero hab hf.neg
    (fun x hx i hi ↦ neg_nonpos.2 (ha x hx i hi)) fun x hx i hi ↦ neg_nonneg.2 (hb x hx i hi)
  exact ⟨x, hx, neg_eq_zero.1 h⟩

/-- The **Poincaré–Miranda theorem** with the signs chosen per coordinate: for each `i`, the
component `f x i` is `≤ 0` on the face `x i = a i` and `≥ 0` on the face `x i = b i`, or the
other way round. This is the form of Miranda's existence test in interval methods. -/
theorem exists_mem_Icc_eq_zero_of_forall_or (hab : a ≤ b) {f : (ι → ℝ) → ι → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ i, ((∀ x ∈ Icc a b, x i = a i → f x i ≤ 0) ∧ ∀ x ∈ Icc a b, x i = b i → 0 ≤ f x i) ∨
      ((∀ x ∈ Icc a b, x i = a i → 0 ≤ f x i) ∧ ∀ x ∈ Icc a b, x i = b i → f x i ≤ 0)) :
    ∃ x ∈ Icc a b, f x = 0 := by
  classical
  set p : ι → Prop := fun i ↦
    (∀ x ∈ Icc a b, x i = a i → f x i ≤ 0) ∧ ∀ x ∈ Icc a b, x i = b i → 0 ≤ f x i
  set g : (ι → ℝ) → ι → ℝ := fun x i ↦ if p i then f x i else -f x i
  have hg : ContinuousOn g (Icc a b) := continuousOn_pi.2 fun i ↦ by
    by_cases hi : p i
    · simpa [g, hi] using continuousOn_pi.1 hf i
    · simpa [g, hi] using (continuousOn_pi.1 hf i).neg
  obtain ⟨x, hx, hgx⟩ := exists_mem_Icc_eq_zero hab hg (fun x hx i hxi ↦ by
      by_cases hi : p i
      · simpa [g, hi] using hi.1 x hx hxi
      · simpa [g, hi] using ((h i).resolve_left hi).1 x hx hxi) fun x hx i hxi ↦ by
      by_cases hi : p i
      · simpa [g, hi] using hi.2 x hx hxi
      · simpa [g, hi] using ((h i).resolve_left hi).2 x hx hxi
  refine ⟨x, hx, funext fun i ↦ ?_⟩
  have := congrFun hgx i
  by_cases hi : p i <;> simpa [g, hi] using this

/-- The **Poincaré–Miranda theorem** on a box of `EuclideanSpace ℝ ι`. -/
theorem exists_mem_eq_zero_euclideanSpace (hab : a ≤ b)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : ContinuousOn f {x | ∀ i, x i ∈ Icc (a i) (b i)})
    (ha : ∀ x : EuclideanSpace ℝ ι, (∀ j, x j ∈ Icc (a j) (b j)) → ∀ i, x i = a i → f x i ≤ 0)
    (hb : ∀ x : EuclideanSpace ℝ ι, (∀ j, x j ∈ Icc (a j) (b j)) → ∀ i, x i = b i → 0 ≤ f x i) :
    ∃ x : EuclideanSpace ℝ ι, (∀ i, x i ∈ Icc (a i) (b i)) ∧ f x = 0 := by
  have hmem : ∀ y : ι → ℝ, y ∈ Icc a b ↔ ∀ i, WithLp.toLp 2 y i ∈ Icc (a i) (b i) :=
    fun y ↦ ⟨fun hy i ↦ ⟨hy.1 i, hy.2 i⟩, fun hy ↦ ⟨fun i ↦ (hy i).1, fun i ↦ (hy i).2⟩⟩
  obtain ⟨y, hy, hfy⟩ := exists_mem_Icc_eq_zero (f := fun y ↦ WithLp.ofLp (f (WithLp.toLp 2 y)))
    hab ((PiLp.continuous_ofLp 2 _).comp_continuousOn
      (hf.comp (PiLp.continuous_toLp 2 _).continuousOn fun y hy ↦ (hmem y).1 hy))
    (fun y hy i hi ↦ ha _ ((hmem y).1 hy) i hi) fun y hy i hi ↦ hb _ ((hmem y).1 hy) i hi
  refine ⟨WithLp.toLp 2 y, (hmem y).1 hy, ?_⟩
  exact WithLp.ofLp_injective 2 (by simpa using hfy)

/-- The one-dimensional **Poincaré–Miranda theorem**, derived from the general one: a continuous
`f` on `[a, b]` with `f a ≤ 0 ≤ f b` has a zero in `[a, b]`. Mathlib's intermediate value
theorem `intermediate_value_Icc` gives the same. -/
theorem exists_mem_Icc_eq_zero_real {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ x ∈ Icc a b, f x = 0 := by
  have hmem : ∀ y : Unit → ℝ, y ∈ Icc (fun _ ↦ a) (fun _ ↦ b) → y () ∈ Icc a b :=
    fun y hy ↦ ⟨hy.1 (), hy.2 ()⟩
  obtain ⟨y, hy, hfy⟩ := exists_mem_Icc_eq_zero (f := fun y _ ↦ f (y ()))
    (fun _ ↦ hab) (continuousOn_pi.2 fun _ ↦ hf.comp (continuous_apply ()).continuousOn hmem)
    (fun y _ i hi ↦ by simpa [hi] using ha) fun y _ i hi ↦ by simpa [hi] using hb
  exact ⟨y (), hmem y hy, congrFun hfy ()⟩

end ConvexAnalysis
