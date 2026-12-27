/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Semialgebraic.Definable
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Semialgebraic sets and functions of optimization

Balls and spheres, sparse vectors, matrices of bounded rank, the `ℓ¹` norm and the number of nonzero
entries are semialgebraic. These are the constraints and penalties to which the convergence theory
under the Kurdyka–Łojasiewicz inequality is usually applied
([ABS, Section 2.2][AttouchBolteSvaiter2013]).

## Main statements

* `ConvexAnalysis.isSemialgebraic_closedBall`, `ConvexAnalysis.isSemialgebraic_ball`,
  `ConvexAnalysis.isSemialgebraic_sphere`: balls and spheres.
* `ConvexAnalysis.isSemialgebraicFun_card_support`,
  `ConvexAnalysis.isSemialgebraic_setOf_card_support_le`: the number of nonzero entries (the "`ℓ⁰`
  norm") and the vectors with at most `s` nonzero entries.
* `ConvexAnalysis.isSemialgebraic_setOf_rank_le`: the matrices of rank at most `r`.
* `ConvexAnalysis.isSemialgebraicFun_sum_abs`: the `ℓ¹` norm, and
  `ConvexAnalysis.isSemialgebraic_epigraph_sum_abs`: its epigraph.

## Implementation notes

The rank is not a first-order notion as Mathlib defines it. The description used here is a
factorization, `X = A * B` with `r` columns in `A` (`ConvexAnalysis.matrix_rank_le_iff_exists_mul`),
with quantifiers over spaces of matrices.

## References

* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 2.2.

## Tags

semialgebraic set, sparsity, rank constraint, ℓ¹ norm
-/

@[expose] public section

open Module Set

namespace ConvexAnalysis

section Balls

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Closed balls in a finite-dimensional inner product space are semialgebraic. -/
theorem isSemialgebraic_closedBall (x : H) (r : ℝ) :
    IsSemialgebraic (Metric.closedBall x r) := by
  have : IsSemialgebraic {y | dist y x ≤ r} := by semialg
  exact this

/-- Open balls in a finite-dimensional inner product space are semialgebraic. -/
theorem isSemialgebraic_ball (x : H) (r : ℝ) : IsSemialgebraic (Metric.ball x r) := by
  have : IsSemialgebraic {y | dist y x < r} := by semialg
  exact this

/-- Spheres in a finite-dimensional inner product space are semialgebraic. -/
theorem isSemialgebraic_sphere (x : H) (r : ℝ) : IsSemialgebraic (Metric.sphere x r) := by
  have : IsSemialgebraic {y | dist y x = r} := by semialg
  exact this

end Balls

section Coordinates

variable {ι : Type*} [Fintype ι]

/-- The number of nonzero entries of a vector is a semialgebraic function. -/
theorem isSemialgebraicFun_card_support :
    IsSemialgebraicFun fun x : EuclideanSpace ℝ ι ↦
      ((Finset.univ.filter fun i ↦ x i ≠ 0).card : ℝ) := by
  simp only [Finset.natCast_card_filter]
  exact IsSemialgebraicFun.finset_sum _ fun i _ ↦
    IsSemialgebraicFun.ite (by semialg) (by fun_prop) (by fun_prop)

/-- The vectors with at most `s` nonzero entries form a semialgebraic set. -/
theorem isSemialgebraic_setOf_card_support_le (s : ℕ) :
    IsSemialgebraic {x : EuclideanSpace ℝ ι | (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ s} := by
  have h := isSemialgebraicFun_card_support (ι := ι)
  have := IsSemialgebraic.ofPred_le h (isSemialgebraicFun_const (s : ℝ))
  simpa only [Nat.cast_le] using this

/-- The `ℓ¹` norm is a semialgebraic function. -/
theorem isSemialgebraicFun_sum_abs :
    IsSemialgebraicFun fun x : EuclideanSpace ℝ ι ↦ ∑ i, |x i| := by
  fun_prop

/-- The epigraph of the `ℓ¹` norm is a semialgebraic set. -/
theorem isSemialgebraic_epigraph_sum_abs :
    IsSemialgebraic {p : EuclideanSpace ℝ ι × ℝ | ∑ i, |p.1 i| ≤ p.2} := by
  semialg

end Coordinates

section Rank

variable {m k : Type*} [Fintype m] [Fintype k]

/-- A matrix over a field has rank at most `r` if and only if it is a product `A * B` where `A` has
`r` columns. -/
theorem matrix_rank_le_iff_exists_mul {K : Type*} [Field K] {X : Matrix m k K} {r : ℕ} :
    X.rank ≤ r ↔ ∃ (A : Matrix m (Fin r) K) (B : Matrix (Fin r) k K), X = A * B := by
  classical
  constructor
  · intro h
    let L := X.mulVecLin
    have hL : finrank K (LinearMap.range L) ≤ r := by
      rwa [Matrix.rank_eq_finrank_range_toLin X (Pi.basisFun K m) (Pi.basisFun K k),
        Matrix.toLin_eq_toLin', Matrix.toLin'_apply'] at h
    -- the range embeds in `Kʳ`, with a left inverse
    obtain ⟨g, hg⟩ : ∃ g : LinearMap.range L →ₗ[K] (Fin r → K), Function.Injective g := by
      let b := finBasis K (LinearMap.range L)
      let e : (Fin (finrank K (LinearMap.range L)) → K) →ₗ[K] (Fin r → K) :=
        LinearMap.pi fun i ↦ if h : i.1 < finrank K (LinearMap.range L) then
          LinearMap.proj ⟨i.1, h⟩ else 0
      have he : Function.Injective e := by
        intro x y hxy
        funext i
        simpa [e] using congrFun hxy (Fin.castLE hL i)
      exact ⟨e ∘ₗ b.equivFun.toLinearMap, he.comp b.equivFun.injective⟩
    obtain ⟨p, hp⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hg)
    refine ⟨LinearMap.toMatrix' ((LinearMap.range L).subtype ∘ₗ p),
      LinearMap.toMatrix' (g ∘ₗ L.rangeRestrict), ?_⟩
    rw [← LinearMap.toMatrix'_comp]
    have : ((LinearMap.range L).subtype ∘ₗ p) ∘ₗ g ∘ₗ L.rangeRestrict = L := by
      rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ g p, hp]
      rfl
    rw [this, Matrix.toMatrix'_mulVecLin]
  · rintro ⟨A, B, rfl⟩
    exact (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans (by simp))

/-- The matrices of rank at most `r` form a semialgebraic set. -/
theorem isSemialgebraic_setOf_rank_le (r : ℕ) :
    IsSemialgebraic {X : Matrix m k ℝ | X.rank ≤ r} := by
  simp only [matrix_rank_le_iff_exists_mul, ← Matrix.ext_iff, Matrix.mul_apply]
  semialg

end Rank

end ConvexAnalysis
