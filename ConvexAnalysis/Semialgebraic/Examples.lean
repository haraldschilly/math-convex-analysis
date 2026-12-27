/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Semialgebraic.Functions
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Semialgebraic sets and functions of optimization

Balls and spheres, sparse vectors, matrices of bounded rank or with orthonormal columns, solution
sets of polynomial systems, the `ℓ¹` norm and the number of nonzero entries are semialgebraic. Such
constraints and penalties are typical applications of the convergence theory under the
Kurdyka–Łojasiewicz inequality; least squares with the number of nonzero entries as penalty is
[ABS, Example 5.4][AttouchBolteSvaiter2013].

## Main statements

* `ConvexAnalysis.isSemialgebraic_closedBall`, `ConvexAnalysis.isSemialgebraic_ball`,
  `ConvexAnalysis.isSemialgebraic_sphere`: balls and spheres.
* `ConvexAnalysis.isSemialgebraicFun_card_support`,
  `ConvexAnalysis.isSemialgebraic_setOf_card_support_le`: the number of nonzero entries (the "`ℓ⁰`
  norm"), which `fun_prop` proves, and the vectors with at most `s` nonzero entries.
* `ConvexAnalysis.isSemialgebraic_setOf_rank_le`, `ConvexAnalysis.isClosed_setOf_rank_le`: the
  matrices of rank at most `r`.
* `ConvexAnalysis.isSemialgebraic_setOf_transpose_mul_self`: the matrices with orthonormal columns.
* `ConvexAnalysis.isSemialgebraic_setOf_eval_le`, `ConvexAnalysis.isSemialgebraic_setOf_eval_eq`:
  finite systems of polynomial inequalities and equations.
* `ConvexAnalysis.isSemialgebraicFun_sum_abs`: the `ℓ¹` norm, and
  `ConvexAnalysis.isSemialgebraic_epigraph_sum_abs`: its epigraph.

## Implementation notes

The rank is not a first-order notion as Mathlib defines it. The description used here is a
factorization, `X = A * B` with `r` columns in `A` (`ConvexAnalysis.matrix_rank_le_iff_exists_mul`),
with quantifiers over spaces of matrices.

## References

* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 5.3.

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
  semialg

/-- Open balls in a finite-dimensional inner product space are semialgebraic. -/
theorem isSemialgebraic_ball (x : H) (r : ℝ) : IsSemialgebraic (Metric.ball x r) := by
  semialg

/-- Spheres in a finite-dimensional inner product space are semialgebraic. -/
theorem isSemialgebraic_sphere (x : H) (r : ℝ) : IsSemialgebraic (Metric.sphere x r) := by
  semialg

end Balls

section Coordinates

variable {ι : Type*} [Fintype ι]

/-- The number of nonzero entries of a vector is a semialgebraic function. -/
theorem isSemialgebraicFun_card_support :
    IsSemialgebraicFun fun x : EuclideanSpace ℝ ι ↦
      ((Finset.univ.filter fun i ↦ x i ≠ 0).card : ℝ) := by
  fun_prop

/-- The vectors with at most `s` nonzero entries form a semialgebraic set. -/
theorem isSemialgebraic_setOf_card_support_le (s : ℕ) :
    IsSemialgebraic {x : EuclideanSpace ℝ ι | (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ s} := by
  have h := isSemialgebraicFun_card_support (ι := ι)
  have := IsSemialgebraic.ofPred_le h (isSemialgebraicFun_const (s : ℝ))
  simpa only [Nat.cast_le] using this

/-- The solutions of a finite system of polynomial inequalities `q j x ≤ 0` form a semialgebraic
set. -/
theorem isSemialgebraic_setOf_eval_le {κ : Type*} [Finite κ] (q : κ → MvPolynomial ι ℝ) :
    IsSemialgebraic {x : EuclideanSpace ℝ ι | ∀ j, (q j).eval x.ofLp ≤ 0} := by
  semialg

/-- The solutions of a finite system of polynomial equations `q j x = 0` form a semialgebraic
set. -/
theorem isSemialgebraic_setOf_eval_eq {κ : Type*} [Finite κ] (q : κ → MvPolynomial ι ℝ) :
    IsSemialgebraic {x : EuclideanSpace ℝ ι | ∀ j, (q j).eval x.ofLp = 0} := by
  semialg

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
    obtain ⟨g, hg⟩ := (finrank_le_iff_exists_linearMap (R := K) (M := LinearMap.range L)
      (M' := Fin r → K)).1 (by simpa using hL)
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
  simp only [matrix_rank_le_iff_exists_mul]
  semialg

/-- The matrices of rank at most `r` form a closed set. Mathlib has this for continuous linear maps:
`isOpen_setOfPred_nat_le_rank` says that the maps of rank at least `n` form an open set. The proof
transfers it to matrices. -/
theorem isClosed_setOf_rank_le (r : ℕ) : IsClosed {X : Matrix m k ℝ | X.rank ≤ r} := by
  classical
  let L : Matrix m k ℝ →ₗ[ℝ] (k → ℝ) →L[ℝ] (m → ℝ) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toLin'.toLinearMap
  have h : IsClosed {X | ¬ ((r + 1 : ℕ) : Cardinal) ≤ (L X : (k → ℝ) →ₗ[ℝ] (m → ℝ)).rank} :=
    ((isOpen_setOfPred_nat_le_rank (r + 1)).preimage
      L.continuous_of_finiteDimensional).isClosed_compl
  convert h using 3 with X
  have e : (L X : (k → ℝ) →ₗ[ℝ] (m → ℝ)).rank = X.rank := by
    rw [LinearMap.rank, ← Module.finrank_eq_rank,
      Matrix.rank_eq_finrank_range_toLin X (Pi.basisFun ℝ m) (Pi.basisFun ℝ k),
      Matrix.toLin_eq_toLin']
    rfl
  rw [e, Nat.cast_le]
  omega

/-- The matrices with orthonormal columns form a semialgebraic set. -/
theorem isSemialgebraic_setOf_transpose_mul_self [DecidableEq k] :
    IsSemialgebraic {X : Matrix m k ℝ | X.transpose * X = 1} := by
  semialg

end Rank

end ConvexAnalysis
