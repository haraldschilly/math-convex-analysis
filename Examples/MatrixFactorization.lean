/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
import ConvexAnalysis

/-!
# Nonnegative matrix factorization with a sparse factor

Given an `m × n` matrix `M`, we look for an `m × r` matrix `X ≥ 0` and an `r × n` matrix `Y` with
few nonzero entries such that `X Y` is close to `M`:

minimize `‖X‖² + ‖Y‖² + μ |{(l, j) | Y l j ≠ 0}| + ‖X Y - M‖² / 2` over `X ≥ 0` and all `Y`.

The norms are Frobenius norms. The problem is not convex, and the penalty on `Y` is not continuous.
PALM takes turns: a gradient step in `X` followed by the proximal map of the terms in `X`, then
the same for `Y`. We prove that it converges to a critical point from every start. Two things have
to be checked: that the terms are semialgebraic, which `fun_prop` does, and that they have bounded
sublevel sets, for which the squares of the norms are there.

A matrix is a point of `EuclideanSpace ℝ (m × r)` here, whose norm is the Frobenius norm.
-/

open Set Filter Topology Asymptotics ConvexAnalysis

namespace Examples.MatrixFactorization

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-! ### 1. The problem -/

/-- The product of matrices as a bounded bilinear map: `(X Y) i j = ∑ l, X i l * Y l j`. -/
noncomputable def product (m n r : Type*) [Fintype m] [Fintype n] [Fintype r] :
    EuclideanSpace ℝ (m × r) →L[ℝ] EuclideanSpace ℝ (r × n) →L[ℝ] EuclideanSpace ℝ (m × n) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun X Y ↦ WithLp.toLp 2 fun p ↦ ∑ l, X (p.1, l) * Y (l, p.2))
      (fun X X' Y ↦ by ext p; simp [add_mul, Finset.sum_add_distrib])
      (fun c X Y ↦ by ext p; simp [mul_assoc, Finset.mul_sum])
      (fun X Y Y' ↦ by ext p; simp [mul_add, Finset.sum_add_distrib])
      (fun c X Y ↦ by ext p; simp [mul_left_comm, Finset.mul_sum]))

/-- The entries of the product. -/
theorem product_apply (X : EuclideanSpace ℝ (m × r)) (Y : EuclideanSpace ℝ (r × n)) (i : m)
    (j : n) : product m n r X Y (i, j) = ∑ l, X (i, l) * Y (l, j) := rfl

/-- The terms in `X`: the square of the norm, and `⊤` if an entry is negative. -/
noncomputable def f (X : EuclideanSpace ℝ (m × r)) : EReal :=
  ((‖X‖ ^ 2 : ℝ) : EReal) + convexIndicator {X | ∀ p, 0 ≤ X p} X

/-- The terms in `Y`: the square of the norm and the number of nonzero entries. -/
noncomputable def g (μ : ℝ) (Y : EuclideanSpace ℝ (r × n)) : EReal :=
  ((‖Y‖ ^ 2 + μ * (nonzeroIndices Y).card : ℝ) : EReal)

/-! ### 2. The hypotheses of the convergence theorem -/

/-- `f` is semialgebraic. The set `X ≥ 0` is given by finitely many inequalities. -/
theorem isSemialgebraicEReal_f : IsSemialgebraicEReal (f (m := m) (r := r)) := by
  have h : IsSemialgebraic {X : EuclideanSpace ℝ (m × r) | ∀ p, 0 ≤ X p} := by semialg
  unfold f
  fun_prop (disch := semialg)

/-- `g` is semialgebraic. The library has the number of nonzero entries. -/
theorem isSemialgebraicEReal_g (μ : ℝ) : IsSemialgebraicEReal (g (r := r) (n := n) μ) := by
  have h := isSemialgebraicFun_card_support (ι := r × n)
  unfold g
  fun_prop

theorem lowerSemicontinuous_f : LowerSemicontinuous (f (m := m) (r := r)) := by
  have h : IsClosed {X : EuclideanSpace ℝ (m × r) | ∀ p, 0 ≤ X p} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun p ↦ isClosed_le continuous_const (by fun_prop)
  exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous.add'
    (lowerSemicontinuous_convexIndicator_iff.2 h) fun X ↦
      EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

theorem lowerSemicontinuous_g {μ : ℝ} (hμ : 0 ≤ μ) :
    LowerSemicontinuous (g (r := r) (n := n) μ) := by
  have h : LowerSemicontinuous fun Y : EuclideanSpace ℝ (r × n) ↦
      ((μ * (nonzeroIndices Y).card : ℝ) : EReal) :=
    lowerSemicontinuous_comp_nonzeroIndices (p := fun S ↦ ((μ * S.card : ℝ) : EReal))
      fun S T hST ↦ EReal.coe_le_coe_iff.2 (by have := Finset.card_le_card hST; gcongr)
  unfold g
  simp only [EReal.coe_add]
  exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous.add' h fun Y ↦
    EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- `f` is at least the square of the norm. -/
theorem norm_sq_le_f (X : EuclideanSpace ℝ (m × r)) : ((‖X‖ ^ 2 : ℝ) : EReal) ≤ f X :=
  le_add_of_nonneg_right (convexIndicator_nonneg _ _)

/-- `g` is at least the square of the norm. -/
theorem norm_sq_le_g {μ : ℝ} (hμ : 0 ≤ μ) (Y : EuclideanSpace ℝ (r × n)) :
    ((‖Y‖ ^ 2 : ℝ) : EReal) ≤ g μ Y :=
  EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right (by positivity))

/-- `f` is finite at `X = 0`. -/
theorem nonempty_effectiveDomain_f : (effectiveDomain (f (m := m) (r := r))).Nonempty :=
  ⟨0, by rw [mem_effectiveDomain, f, convexIndicator_of_mem fun _ ↦ le_rfl, add_zero]
         exact EReal.coe_lt_top _⟩

/-- A function that is at least the square of the norm is nonnegative. -/
theorem coe_zero_le {V : Type*} [NormedAddCommGroup V] {h : V → EReal}
    (hh : ∀ x, ((‖x‖ ^ 2 : ℝ) : EReal) ≤ h x) (x : V) : ((0 : ℝ) : EReal) ≤ h x :=
  (EReal.coe_le_coe_iff.2 (sq_nonneg ‖x‖)).trans (hh x)

/-- A function that is at least the square of the norm has bounded sublevel sets. -/
theorem isBounded_sublevel {V : Type*} [NormedAddCommGroup V] {h : V → EReal}
    (hh : ∀ x, ((‖x‖ ^ 2 : ℝ) : EReal) ≤ h x) (c : ℝ) : Bornology.IsBounded {x | h x ≤ c} :=
  isBounded_iff_forall_norm_le.2 ⟨√c, fun x hx ↦
    Real.le_sqrt_of_sq_le (EReal.coe_le_coe_iff.1 ((hh x).trans hx))⟩

/-! ### 3. PALM

The step for `X` is `1 / (2 max (1, ‖Y‖²))`, where `‖Y‖` stands for the norm of the linear map
`X ↦ X Y`, and the step for `Y` is the same with `Y ↦ X Y` and the new `X`. The `1` keeps the steps
bounded if a factor tends to zero, and the `2` can be any number above `1`. -/

/-- `z k = (X k, Y k)` is a run of PALM for the matrix `M`. -/
def IsRun (μ : ℝ) (M : EuclideanSpace ℝ (m × n))
    (z : ℕ → WithLp 2 (EuclideanSpace ℝ (m × r) × EuclideanSpace ℝ (r × n))) : Prop :=
  IsPALMSeq f (g μ) (bilinearLeastSquaresGradient (product m n r) M)
    (fun k ↦ (2 * max 1 (‖(product m n r).flip (z k).snd‖ ^ 2))⁻¹)
    (fun k ↦ (2 * max 1 (‖product m n r (z (k + 1)).fst‖ ^ 2))⁻¹) z

/-- There is a run from every start. -/
theorem exists_isRun {μ : ℝ} (hμ : 0 ≤ μ) (M : EuclideanSpace ℝ (m × n))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (m × r) × EuclideanSpace ℝ (r × n))) :
    ∃ z, z 0 = z₀ ∧ IsRun μ M z := by
  unfold IsRun
  exact exists_isPALMSeq_bilinearLeastSquares (product m n r) M (f := f) (g := g μ) (γ := 2)
    (ν := 1) (a₁ := 0) (a₂ := 0) lowerSemicontinuous_f (lowerSemicontinuous_g hμ)
    (coe_zero_le norm_sq_le_f) (coe_zero_le (norm_sq_le_g hμ)) nonempty_effectiveDomain_f
    ⟨0, EReal.coe_lt_top _⟩ two_pos one_pos z₀

/-- **Every run converges to a critical point**, from every start and for every `M` and `r`. The
path has finite length, and the distance to the limit is `O(k ^ (-p))` for some `p > 0`. The theorem
does not say which `p`, and the critical point need not be a solution. -/
theorem IsRun.exists_tendsto {μ : ℝ} (hμ : 0 ≤ μ) {M : EuclideanSpace ℝ (m × n)}
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ (m × r) × EuclideanSpace ℝ (r × n))} (hz : IsRun μ M z) :
    ∃ w, IsCriticalPoint (fun v : WithLp 2 (EuclideanSpace ℝ (m × r) × EuclideanSpace ℝ (r × n)) ↦
        f v.fst + g μ v.snd + ((‖product m n r v.fst v.snd - M‖ ^ 2 / 2 : ℝ) : EReal)) w ∧
      Tendsto z atTop (𝓝 w) ∧ Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ p : ℝ, 0 < p ∧ (fun k ↦ ‖z k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  unfold IsRun at hz
  exact palm_bilinearLeastSquares_exists_tendsto (product m n r) M (f := f) (g := g μ) (γ := 2)
    (ν := 1) (a₁ := 0) (a₂ := 0) isSemialgebraicEReal_f (isSemialgebraicEReal_g μ)
    lowerSemicontinuous_f (lowerSemicontinuous_g hμ) (coe_zero_le norm_sq_le_f)
    (coe_zero_le (norm_sq_le_g hμ)) nonempty_effectiveDomain_f ⟨0, EReal.coe_lt_top _⟩
    (isBounded_sublevel norm_sq_le_f) (isBounded_sublevel (norm_sq_le_g hμ)) one_lt_two one_pos hz

end Examples.MatrixFactorization
