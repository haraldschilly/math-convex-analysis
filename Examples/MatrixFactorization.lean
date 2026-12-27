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
-/

open Set Filter Topology Asymptotics ConvexAnalysis
open scoped Matrix.Norms.Frobenius

namespace Examples.MatrixFactorization

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-! ### 1. The problem -/

/-- The terms in `X`: the square of the norm, and `⊤` if an entry is negative. -/
noncomputable def f (X : Matrix m r ℝ) : EReal :=
  ((‖X‖ ^ 2 : ℝ) : EReal) + convexIndicator {X | ∀ i l, 0 ≤ X i l} X

/-- The number of nonzero entries of a matrix. -/
noncomputable def card (Y : Matrix r n ℝ) : ℕ :=
  (Finset.univ.filter fun p : r × n ↦ Y p.1 p.2 ≠ 0).card

/-- The terms in `Y`: the square of the norm and the number of nonzero entries. -/
noncomputable def g (μ : ℝ) (Y : Matrix r n ℝ) : EReal :=
  ((‖Y‖ ^ 2 + μ * card Y : ℝ) : EReal)

/-! ### 2. The hypotheses of the convergence theorem -/

/-- `f` is semialgebraic. The set `X ≥ 0` is given by finitely many inequalities. -/
theorem isSemialgebraicEReal_f : IsSemialgebraicEReal (f (m := m) (r := r)) := by
  have h : IsSemialgebraic {X : Matrix m r ℝ | ∀ i l, 0 ≤ X i l} := by semialg
  unfold f
  fun_prop (disch := semialg)

/-- `g` is semialgebraic. -/
theorem isSemialgebraicEReal_g (μ : ℝ) : IsSemialgebraicEReal (g (r := r) (n := n) μ) := by
  unfold g card
  fun_prop

/-- `f` is lower semicontinuous, since the set `X ≥ 0` is closed. -/
theorem lowerSemicontinuous_f : LowerSemicontinuous (f (m := m) (r := r)) := by
  have h : IsClosed {X : Matrix m r ℝ | ∀ i l, 0 ≤ X i l} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun l ↦
      isClosed_le continuous_const (continuous_id.matrix_elem i l)
  exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous.add'
    (lowerSemicontinuous_convexIndicator_iff.2 h) fun X ↦
      EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- `g` is lower semicontinuous: entries that are not zero stay so nearby, and the library has this
for vectors. -/
theorem lowerSemicontinuous_g {μ : ℝ} (hμ : 0 ≤ μ) :
    LowerSemicontinuous (g (r := r) (n := n) μ) := by
  have h : LowerSemicontinuous fun Y : Matrix r n ℝ ↦ ((μ * card Y : ℝ) : EReal) :=
    (lowerSemicontinuous_comp_nonzeroIndices (p := fun S ↦ ((μ * S.card : ℝ) : EReal))
      fun S T hST ↦ EReal.coe_le_coe_iff.2 (by have := Finset.card_le_card hST; gcongr)).comp
        (g := fun Y : Matrix r n ℝ ↦ WithLp.toLp 2 fun p : r × n ↦ Y p.1 p.2)
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun p ↦ continuous_id.matrix_elem p.1 p.2))
  unfold g
  simp only [EReal.coe_add]
  exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous.add' h fun Y ↦
    EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- `f` is at least the square of the norm. -/
theorem norm_sq_le_f (X : Matrix m r ℝ) : ((‖X‖ ^ 2 : ℝ) : EReal) ≤ f X :=
  le_add_of_nonneg_right (convexIndicator_nonneg _ _)

/-- `g` is at least the square of the norm. -/
theorem norm_sq_le_g {μ : ℝ} (hμ : 0 ≤ μ) (Y : Matrix r n ℝ) :
    ((‖Y‖ ^ 2 : ℝ) : EReal) ≤ g μ Y :=
  EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right (by positivity))

/-- `f` is finite at `X = 0`. -/
theorem nonempty_effectiveDomain_f : (effectiveDomain (f (m := m) (r := r))).Nonempty :=
  ⟨0, by rw [mem_effectiveDomain, f, convexIndicator_of_mem fun _ _ ↦ le_rfl, add_zero]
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

The steps are `1 / (2 max (1, ‖Y‖²))` for `X` and `1 / (2 max (1, ‖X‖²))` for `Y`, with the new `X`.
The `1` keeps the steps bounded if a factor tends to zero, and the `2` can be any number above `1`.
The gradient of `‖X Y - M‖² / 2` has the blocks `(X Y - M) Yᵀ` and `Xᵀ (X Y - M)`; the library has
it as `bilinearLeastSquaresGradient` of the product `matrixMulCLM`. -/

/-- The step that belongs to the other factor `Z`. -/
noncomputable def step {k l : Type*} [Fintype k] [Fintype l] (Z : Matrix k l ℝ) : ℝ :=
  (2 * max 1 (‖Z‖ ^ 2))⁻¹

/-- `z k = (X k, Y k)` is a run of PALM for the matrix `M`. -/
def IsRun (μ : ℝ) (M : Matrix m n ℝ) (z : ℕ → WithLp 2 (Matrix m r ℝ × Matrix r n ℝ)) : Prop :=
  IsPALMSeq f (g μ) (bilinearLeastSquaresGradient (matrixMulCLM m n r) M)
    (fun k ↦ step (z k).snd) (fun k ↦ step (z (k + 1)).fst) z

/-- There is a run from every start. -/
theorem exists_isRun {μ : ℝ} (hμ : 0 ≤ μ) (M : Matrix m n ℝ)
    (z₀ : WithLp 2 (Matrix m r ℝ × Matrix r n ℝ)) : ∃ z, z 0 = z₀ ∧ IsRun μ M z :=
  exists_isPALMSeq_bilinearLeastSquares (matrixMulCLM m n r) M (a₁ := 0) (a₂ := 0)
    lowerSemicontinuous_f (lowerSemicontinuous_g hμ) (coe_zero_le norm_sq_le_f)
    (coe_zero_le (norm_sq_le_g hμ)) nonempty_effectiveDomain_f ⟨0, EReal.coe_lt_top _⟩
    (fun _ ↦ by unfold step; positivity) (fun _ ↦ by unfold step; positivity) z₀

/-- **Every run converges to a critical point**, from every start and for every `M` and `r`. The
path has finite length, and the distance to the limit is `O(k ^ (-p))` for some `p > 0`. The theorem
does not say which `p`, and the critical point need not be a solution. -/
theorem IsRun.exists_tendsto {μ : ℝ} (hμ : 0 ≤ μ) {M : Matrix m n ℝ}
    {z : ℕ → WithLp 2 (Matrix m r ℝ × Matrix r n ℝ)} (hz : IsRun μ M z) :
    ∃ w, IsCriticalPoint (fun v : WithLp 2 (Matrix m r ℝ × Matrix r n ℝ) ↦
        f v.fst + g μ v.snd + ((‖v.fst * v.snd - M‖ ^ 2 / 2 : ℝ) : EReal)) w ∧
      Tendsto z atTop (𝓝 w) ∧ Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ p : ℝ, 0 < p ∧ (fun k ↦ ‖z k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  -- the Frobenius norm of a factor bounds the norm of the multiplication with it
  obtain ⟨h1, h2, h3⟩ := inv_mul_max_isStep (γ := 2) (ν := 1)
    (L := fun Y : Matrix r n ℝ ↦ ‖Y‖ ^ 2) (N := fun Y ↦ ‖(matrixMulCLM m n r).flip Y‖ ^ 2)
    (by fun_prop) (fun Y ↦ by gcongr; exact norm_flip_matrixMulCLM_apply_le Y) one_lt_two one_pos
  obtain ⟨h4, h5, h6⟩ := inv_mul_max_isStep (γ := 2) (ν := 1)
    (L := fun X : Matrix m r ℝ ↦ ‖X‖ ^ 2) (N := fun X ↦ ‖matrixMulCLM m n r X‖ ^ 2)
    (by fun_prop) (fun X ↦ by gcongr; exact norm_matrixMulCLM_apply_le X) one_lt_two one_pos
  obtain ⟨w, hw, hlim, hsum, p, hp, -, hrate⟩ := palm_bilinearLeastSquares_exists_tendsto
    (matrixMulCLM m n r) M (a₁ := 0) (a₂ := 0) isSemialgebraicEReal_f (isSemialgebraicEReal_g μ)
    lowerSemicontinuous_f (lowerSemicontinuous_g hμ) (coe_zero_le norm_sq_le_f)
    (coe_zero_le (norm_sq_le_g hμ)) nonempty_effectiveDomain_f ⟨0, EReal.coe_lt_top _⟩
    (isBounded_sublevel norm_sq_le_f) (isBounded_sublevel (norm_sq_le_g hμ)) h1 h4 h2 h5 h3 h6 hz
  exact ⟨w, hw, hlim, hsum, p, hp, hrate⟩

end Examples.MatrixFactorization
