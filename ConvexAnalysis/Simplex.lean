/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Brouwer

/-!
# The probability simplex

The probability simplex `{p : ι → ℝ | p ≥ 0, ∑ i, p i = 1}` on a finite type, a compact convex set
of vectors, and its relation to Mathlib's `Convexity.StdSimplex`.

## Main definitions

* `ConvexAnalysis.probabilitySimplex ι`: the probability vectors `p : ι → ℝ` on a finite type
  `ι`, with `p i ≥ 0` and `∑ i, p i = 1`.

## Main statements

* `ConvexAnalysis.convex_probabilitySimplex`, `ConvexAnalysis.isCompact_probabilitySimplex`: the
  probability simplex is a compact convex set, nonempty iff `ι` is
  (`ConvexAnalysis.probabilitySimplex_nonempty_iff`); it contains the vertices `Pi.single i 1`.
* `ConvexAnalysis.probabilitySimplex_eq_range_weights`: its points are those of Mathlib's
  `Convexity.StdSimplex ℝ ι`.
* `ConvexAnalysis.exists_isFixedPt_stdSimplex`: Brouwer's theorem for `Convexity.StdSimplex`.

## Implementation notes

The probability simplex is a set of vectors, `probabilitySimplex ι ⊆ ι → ℝ`, so that Brouwer's
theorem applies to it. This is by definition the set `stdSimplex ℝ ι` of Mathlib, deprecated
since 2026-08-29. Its replacement, the structure `Convexity.StdSimplex` of finitely supported
weights, is a type and not a subset of `ι → ℝ`; it has the same points
(`probabilitySimplex_eq_range_weights`). The simplex is the domain of the fixed-point arguments
for Schauder's theorem and the KKM lemma, and the set of mixed strategies of a finite game
(`ConvexAnalysis.mixedStrategies`).

## Tags

probability simplex, standard simplex, compact convex set, Brouwer fixed point theorem
-/

@[expose] public section

open Set Function

namespace ConvexAnalysis

/-- The **probability simplex** on a finite type `ι`: the vectors `p : ι → ℝ` with `p i ≥ 0` and
`∑ i, p i = 1`. -/
def probabilitySimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

variable {ι : Type*} [Fintype ι]

/-- The probability simplex is convex. -/
theorem convex_probabilitySimplex : Convex ℝ (probabilitySimplex ι) := by
  refine fun p hp q hq a b ha hb hab ↦ ⟨fun s ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp.1 s)) (mul_nonneg hb (hq.1 s))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- The probability simplex is closed. -/
theorem isClosed_probabilitySimplex : IsClosed (probabilitySimplex ι) := by
  have : probabilitySimplex ι = (⋂ s, {p | 0 ≤ p s}) ∩ {p | ∑ s, p s = 1} := by
    ext p
    simp [probabilitySimplex]
  rw [this]
  exact (isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- The probability simplex lies in the unit cube. -/
theorem probabilitySimplex_subset_Icc : probabilitySimplex ι ⊆ Icc 0 1 :=
  fun _ hp ↦ ⟨hp.1, fun s ↦
    (Finset.single_le_sum (fun s _ ↦ hp.1 s) (Finset.mem_univ s)).trans_eq hp.2⟩

/-- The probability simplex is compact. -/
theorem isCompact_probabilitySimplex : IsCompact (probabilitySimplex ι) :=
  isCompact_Icc.of_isClosed_subset isClosed_probabilitySimplex probabilitySimplex_subset_Icc

/-- The vertices `Pi.single i 1` lie in the probability simplex. -/
theorem single_mem_probabilitySimplex [DecidableEq ι] (i : ι) :
    Pi.single i 1 ∈ probabilitySimplex ι :=
  ⟨fun s ↦ by by_cases h : s = i <;> simp [h], by simp⟩

/-- The probability simplex on a nonempty type is nonempty. -/
theorem probabilitySimplex_nonempty [Nonempty ι] : (probabilitySimplex ι).Nonempty := by
  classical
  exact ⟨_, single_mem_probabilitySimplex (Classical.arbitrary ι)⟩

/-- The probability simplex is nonempty iff `ι` is. -/
theorem probabilitySimplex_nonempty_iff : (probabilitySimplex ι).Nonempty ↔ Nonempty ι := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun _ ↦ probabilitySimplex_nonempty⟩
  by_contra h
  rw [not_nonempty_iff] at h
  have := hp.2
  simp at this

/-- The probability simplex consists of the points of Mathlib's standard simplex
`Convexity.StdSimplex`. -/
theorem probabilitySimplex_eq_range_weights :
    probabilitySimplex ι = range (fun p ↦ p.weights : Convexity.StdSimplex ℝ ι → ι → ℝ) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext p
  simp [probabilitySimplex]

/-- Brouwer's fixed point theorem for Mathlib's standard simplex `Convexity.StdSimplex ℝ ι`. -/
theorem exists_isFixedPt_stdSimplex [Nonempty ι]
    {f : Convexity.StdSimplex ℝ ι → Convexity.StdSimplex ℝ ι} (hf : Continuous f) :
    ∃ x, IsFixedPt f x := by
  have hR := (probabilitySimplex_eq_range_weights (ι := ι)).symm
  exact exists_isFixedPt_of_homeomorph (K := range (fun p ↦ p.weights :
      Convexity.StdSimplex ℝ ι → ι → ℝ))
    (hR ▸ isCompact_probabilitySimplex) (hR ▸ convex_probabilitySimplex)
    (hR ▸ probabilitySimplex_nonempty)
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).toHomeomorph hf

end ConvexAnalysis
