/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.SemialgebraicDescent
public import ConvexAnalysis.Lasso
public import ConvexAnalysis.SpectralFunction

/-!
# Bilinear least squares and matrix factorization by PALM

PALM for `f x + g y + ‖B x y - m‖² / 2` with a bilinear map `B` between finite-dimensional inner
product spaces and semialgebraic `f`, `g` that are bounded below and have bounded sublevel sets.
Matrix factorization `‖X Y - M‖² / 2` with penalties or constraints on the factors is the case of
the matrix product. All hypotheses are on the data and the steps, and the iterates are proved to be
bounded.

## Main definitions

* `ConvexAnalysis.bilinearLeastSquaresGradient B m`: the gradient of `‖B x y - m‖² / 2` on
  `WithLp 2 (H × K)`, with the blocks `(B · y)† (B x y - m)` and `(B x)† (B x y - m)`.
* `ConvexAnalysis.matrixMulCLM m n r`: the product `X Y` of matrices as a bounded bilinear map for
  the Frobenius norms (scope `Matrix.Norms.Frobenius`).

## Main statements

* `ConvexAnalysis.palm_bilinearLeastSquares_exists_tendsto`: **PALM converges for bilinear least
  squares** to a critical point, with finite length and at least at a polynomial rate, from every
  start; `ConvexAnalysis.palm_bilinearLeastSquares_exists_tendsto_of_max` has the steps of the
  source.
* `ConvexAnalysis.palm_bilinearLeastSquares_isBounded_range`: the iterates are bounded.
* `ConvexAnalysis.exists_isPALMSeq_bilinearLeastSquares`: iterates exist from every start.
* `ConvexAnalysis.inv_mul_max_isStep`: the steps `1 / (γ max (ν, L))` for a continuous upper bound
  `L` of the block modulus.

## Implementation notes

The partial gradients have the Lipschitz constants `‖B · y‖²` and `‖B x‖²`. The steps are any
continuous functions `σ y` and `τ x` below the inverses of these numbers. On the bounded set of the
iterates they are bounded away from `0`, and from the inverses by a factor. The source has
`1 / (γ₁ max (ν₁, ‖B · y‖²))` with `γ₁ > 1` and a number `ν₁ > 0` that keeps the step bounded when
`y` tends to `0` [BST, Remark 4.1][BolteSabachTeboulle2014]. An upper bound that is easier to
compute can take the place of the operator norm, for matrices the Frobenius norms
(`ConvexAnalysis.norm_matrixMulCLM_apply_le`, `ConvexAnalysis.norm_flip_matrixMulCLM_apply_le`).
Boundedness of the sublevel sets of `f` and `g` is
needed: for `f = g = 0` the products `B x y` determine `x` and `y` at best up to scaling, and the
objective has unbounded sublevel sets. For constraint sets it means that the sets are bounded.

[BST, Theorem 4.1][BolteSabachTeboulle2014] is on nonnegative matrix factorization with bounds on
the number of nonzero entries. There the constraint sets are unbounded and the iterates are assumed
to be bounded; that case follows in the same way from
`ConvexAnalysis.palm_exists_tendsto_of_isSemialgebraic`.

## References

* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex and
  nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494, Section 4.

## Tags

matrix factorization, bilinear least squares, PALM, alternating minimization, semialgebraic
optimization
-/

@[expose] public section

open Set Filter Topology Asymptotics WithLp
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

variable {H K E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (B : H →L[ℝ] K →L[ℝ] E) (m : E)

/-- The gradient of `(x, y) ↦ ‖B x y - m‖² / 2` on the Hilbert product `WithLp 2 (H × K)`; see
`ConvexAnalysis.hasGradientAt_bilinearLeastSquares`. -/
noncomputable def bilinearLeastSquaresGradient (v : WithLp 2 (H × K)) : WithLp 2 (H × K) :=
  toLp 2 ((B.flip v.snd).adjoint (B v.fst v.snd - m), (B v.fst).adjoint (B v.fst v.snd - m))

/-- `ConvexAnalysis.bilinearLeastSquaresGradient` is the gradient of `‖B x y - m‖² / 2`. -/
theorem hasGradientAt_bilinearLeastSquares (v : WithLp 2 (H × K)) :
    HasGradientAt (fun v : WithLp 2 (H × K) ↦ ‖B v.fst v.snd - m‖ ^ 2 / 2)
      (bilinearLeastSquaresGradient B m v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun v : WithLp 2 (H × K) ↦ v.fst) (fstL 2 ℝ H K) v :=
    (fstL 2 ℝ H K).hasFDerivAt
  have h2 : HasFDerivAt (fun v : WithLp 2 (H × K) ↦ v.snd) (sndL 2 ℝ H K) v :=
    (sndL 2 ℝ H K).hasFDerivAt
  have h := (((B.hasFDerivAt.comp v h1).clm_apply h2).sub_const m).norm_sq.mul_const (2⁻¹ : ℝ)
  convert h using 1
  · funext y
    simp [div_eq_mul_inv]
  · ext d
    change ⟪bilinearLeastSquaresGradient B m v, d⟫_ℝ = _
    rw [prod_inner_apply]
    simp only [bilinearLeastSquaresGradient, ContinuousLinearMap.adjoint_inner_left]
    simp [inner_sub_left]
    ring

/-- The adjoint as a continuous linear map; on real spaces it is linear and not only
conjugate-linear. -/
private noncomputable def adjointL {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    (V →L[ℝ] W) →L[ℝ] (W →L[ℝ] V) := LinearMap.toContinuousLinearMap
  { toFun := fun A ↦ A.adjoint
    map_add' := fun A A' ↦ map_add _ A A'
    map_smul' := fun c A ↦ by simp }

/-- The gradient of `‖B x y - m‖² / 2` is Lipschitz on bounded sets. It is not Lipschitz on the
whole space in general. -/
theorem exists_lipschitzOnWith_bilinearLeastSquaresGradient {S : Set (WithLp 2 (H × K))}
    (hS : Bornology.IsBounded S) :
    ∃ M, LipschitzOnWith M (bilinearLeastSquaresGradient B m) S := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  have hc : ContDiff ℝ 1 (bilinearLeastSquaresGradient B m) := by
    have h1 : ContDiff ℝ 1 fun v : WithLp 2 (H × K) ↦ v.fst := (fstL 2 ℝ H K).contDiff
    have h2 : ContDiff ℝ 1 fun v : WithLp 2 (H × K) ↦ v.snd := (sndL 2 ℝ H K).contDiff
    have h3 : ContDiff ℝ 1 fun v : WithLp 2 (H × K) ↦ B v.fst v.snd - m :=
      ((B.contDiff.comp h1).clm_apply h2).sub contDiff_const
    have h4 : ContDiff ℝ 1 fun v : WithLp 2 (H × K) ↦ adjointL (B.flip v.snd) :=
      (adjointL (V := H) (W := E)).contDiff.comp (B.flip.contDiff.comp h2)
    have h5 : ContDiff ℝ 1 fun v : WithLp 2 (H × K) ↦ adjointL (B v.fst) :=
      (adjointL (V := K) (W := E)).contDiff.comp (B.contDiff.comp h1)
    exact (prodContinuousLinearEquiv 2 ℝ H K).symm.contDiff.comp
      ((h4.clm_apply h3).prodMk (h5.clm_apply h3))
  obtain ⟨M, hM⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)
  exact ⟨M, hM.mono hR⟩

/-- On a compact set continuous positive steps `σ` with `σ N < 1` lie between positive bounds, and
`σ N < 1` holds with a factor `γ > 1` to spare. -/
private theorem exists_forall_mem_Icc_of_mul_lt_one {V : Type*} [TopologicalSpace V] {S : Set V}
    (hS : IsCompact S) {σ N : V → ℝ} (hσ : Continuous σ) (hN : Continuous N) (hσ0 : ∀ y, 0 < σ y)
    (hN0 : ∀ y, 0 ≤ N y) (h : ∀ y, σ y * N y < 1) :
    ∃ τ₀ τ₁ γ : ℝ, 0 < τ₀ ∧ 1 < γ ∧ ∀ y ∈ S, σ y ∈ Icc τ₀ τ₁ ∧ γ * σ y * N y ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, 2, one_pos, one_lt_two, by simp⟩
  obtain ⟨y₀, -, h₀⟩ := hS.exists_isMinOn hne hσ.continuousOn
  obtain ⟨y₁, -, h₁⟩ := hS.exists_isMaxOn hne hσ.continuousOn
  obtain ⟨y₂, -, h₂⟩ := hS.exists_isMaxOn hne (hσ.mul hN).continuousOn
  have h3 : 0 ≤ σ y₂ * N y₂ := mul_nonneg (hσ0 _).le (hN0 _)
  refine ⟨σ y₀, σ y₁, 2 / (1 + σ y₂ * N y₂), hσ0 _, ?_, fun y hy ↦ ⟨⟨h₀ hy, h₁ hy⟩, ?_⟩⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith [h y₂]
  · have h4 : σ y * N y ≤ σ y₂ * N y₂ := h₂ hy
    rw [mul_assoc, div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith [h y₂]

variable {f : H → EReal} {g : K → EReal} {σ : K → ℝ} {τ : H → ℝ} {z : ℕ → WithLp 2 (H × K)}
  {a₁ a₂ : ℝ}

/-- **The iterates of PALM for bilinear least squares are bounded** if `f` and `g` are bounded below
and have bounded sublevel sets. They need not be semialgebraic. -/
theorem palm_bilinearLeastSquares_isBounded_range (hfa : ∀ x, (a₁ : EReal) ≤ f x)
    (hga : ∀ y, (a₂ : EReal) ≤ g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hfb : ∀ c : ℝ, Bornology.IsBounded {x | f x ≤ c})
    (hgb : ∀ c : ℝ, Bornology.IsBounded {y | g y ≤ c}) (hσ0 : ∀ y, 0 < σ y) (hτ0 : ∀ x, 0 < τ x)
    (hσB : ∀ y, σ y * ‖B.flip y‖ ^ 2 ≤ 1) (hτB : ∀ x, τ x * ‖B x‖ ^ 2 ≤ 1)
    (hz : IsPALMSeq f g (bilinearLeastSquaresGradient B m)
      (fun k ↦ σ (z k).snd) (fun k ↦ τ (z (k + 1)).fst) z) :
    Bornology.IsBounded (range z) :=
  palm_isBounded_range (L₁ := fun y ↦ ‖B.flip y‖ ^ 2) (L₂ := fun x ↦ ‖B x‖ ^ 2) hfdom hgdom
    (hasGradientAt_bilinearLeastSquares B m)
    (fun y x x' ↦ norm_adjoint_apply_sub_sub_le (B.flip y) m x x')
    (fun x y y' ↦ norm_adjoint_apply_sub_sub_le (B x) m y y') le_rfl (fun k ↦ hσ0 _)
    (fun k ↦ hτ0 _) (fun k ↦ by simpa using hσB _) (fun k ↦ by simpa using hτB _) hz
    (isBounded_setOf_add_le hfa hga (m := 0) (fun v ↦ by positivity) hfb hgb)

/-- **PALM for bilinear least squares** (special case of
[BST, Theorem 3.1][BolteSabachTeboulle2014], with boundedness proved). Let `f`, `g` be semialgebraic
and lower semicontinuous, finite somewhere, bounded below, with bounded sublevel sets. Let the steps
be `σ (y k)` and `τ (x (k + 1))` with continuous functions `σ, τ > 0` such that
`σ y ‖B · y‖² < 1` and `τ x ‖B x‖² < 1`. Then the iterates converge from every start to a critical
point of `f x + g y + ‖B x y - m‖² / 2`, with finite length, and the distance to the limit and the
difference of the values are `O(k ^ (-p))` for some `p > 0`, which the theorem does not determine.
For the steps of the source see `ConvexAnalysis.palm_bilinearLeastSquares_exists_tendsto_of_max`. -/
theorem palm_bilinearLeastSquares_exists_tendsto (hf : IsSemialgebraicEReal f)
    (hg : IsSemialgebraicEReal g) (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g)
    (hfa : ∀ x, (a₁ : EReal) ≤ f x)
    (hga : ∀ y, (a₂ : EReal) ≤ g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hfb : ∀ c : ℝ, Bornology.IsBounded {x | f x ≤ c})
    (hgb : ∀ c : ℝ, Bornology.IsBounded {y | g y ≤ c}) (hσ : Continuous σ) (hτ : Continuous τ)
    (hσ0 : ∀ y, 0 < σ y) (hτ0 : ∀ x, 0 < τ x) (hσB : ∀ y, σ y * ‖B.flip y‖ ^ 2 < 1)
    (hτB : ∀ x, τ x * ‖B x‖ ^ 2 < 1)
    (hz : IsPALMSeq f g (bilinearLeastSquaresGradient B m)
      (fun k ↦ σ (z k).snd) (fun k ↦ τ (z (k + 1)).fst) z) :
    ∃ w, IsCriticalPoint (fun v : WithLp 2 (H × K) ↦
        f v.fst + g v.snd + ((‖B v.fst v.snd - m‖ ^ 2 / 2 : ℝ) : EReal)) w ∧
      Tendsto z atTop (𝓝 w) ∧ Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ p : ℝ, 0 < p ∧
        (fun k ↦ (f (z k).fst + g (z k).snd +
            ((‖B (z k).fst (z k).snd - m‖ ^ 2 / 2 : ℝ) : EReal)).toReal -
          (f w.fst + g w.snd + ((‖B w.fst w.snd - m‖ ^ 2 / 2 : ℝ) : EReal)).toReal) =O[atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
        (fun k ↦ ‖z k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  have hbdd := palm_bilinearLeastSquares_isBounded_range B m hfa hga hfdom hgdom hfb hgb hσ0 hτ0
    (fun y ↦ (hσB y).le) (fun x ↦ (hτB x).le) hz
  -- the iterates are bounded, so the steps stay between two positive bounds
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  have hR (k) : ‖z k‖ ≤ R := hR _ ⟨k, rfl⟩
  obtain ⟨s₀, s₁, γ₁, hs₀, hγ₁, h1⟩ := exists_forall_mem_Icc_of_mul_lt_one
    (isCompact_closedBall (0 : K) R) hσ (B.flip.continuous.norm.pow 2) hσ0
    (fun _ ↦ sq_nonneg _) hσB
  obtain ⟨t₀, t₁, γ₂, ht₀, hγ₂, h2⟩ := exists_forall_mem_Icc_of_mul_lt_one
    (isCompact_closedBall (0 : H) R) hτ (B.continuous.norm.pow 2) hτ0 (fun _ ↦ sq_nonneg _) hτB
  have h1 (k) := h1 (z k).snd (mem_closedBall_zero_iff.2 ((norm_snd_le (x := z k)).trans (hR k)))
  have h2 (k) := h2 (z k).fst (mem_closedBall_zero_iff.2 ((norm_fst_le (x := z k)).trans (hR k)))
  have hsa : IsSemialgebraicFun fun v : WithLp 2 (H × K) ↦ ‖B v.fst v.snd - m‖ ^ 2 / 2 := by
    have h : IsSemialgebraicFun fun v : WithLp 2 (H × K) ↦ B v.fst v.snd :=
      (LinearMap.isSemialgebraicFun₂ ((ContinuousLinearMap.coeLM ℝ).comp (B : H →ₗ[ℝ] K →L[ℝ] E))
        ).comp (f := fun v : WithLp 2 (H × K) ↦ (v.fst, v.snd)) (by fun_prop)
    obtain ⟨G, hG⟩ : ∃ G : WithLp 2 (H × K) → E, ∀ v, B v.fst v.snd = G v := ⟨_, fun _ ↦ rfl⟩
    simp only [hG] at h ⊢
    have h' : IsSemialgebraicFun G := h
    fun_prop
  obtain ⟨w, h3, h4, h5, -, p, hp, h6, h7⟩ := palm_exists_tendsto_of_isSemialgebraic hf hg hsa hflsc
    hglsc (fun x ↦ (EReal.bot_lt_coe _).trans_le (hfa x))
    (fun y ↦ (EReal.bot_lt_coe _).trans_le (hga y)) hfdom hgdom
    (hasGradientAt_bilinearLeastSquares B m)
    (fun S hS ↦ exists_lipschitzOnWith_bilinearLeastSquaresGradient B m hS)
    (L₁ := fun y ↦ ‖B.flip y‖ ^ 2) (L₂ := fun x ↦ ‖B x‖ ^ 2)
    (fun y x x' ↦ norm_adjoint_apply_sub_sub_le (B.flip y) m x x')
    (fun x y y' ↦ norm_adjoint_apply_sub_sub_le (B x) m y y') (lt_min hγ₁ hγ₂)
    (τ₁ := max s₁ t₁) (lt_min hs₀ ht₀)
    (fun k ↦ ⟨(min_le_left _ _).trans (h1 k).1.1, (h1 k).1.2.trans (le_max_left _ _)⟩)
    (fun k ↦ ⟨(min_le_right _ _).trans (h2 (k + 1)).1.1, (h2 (k + 1)).1.2.trans (le_max_right _ _)⟩)
    (fun k ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (hσ0 _).le) (sq_nonneg _)).trans (h1 k).2)
    (fun k ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (hτ0 _).le) (sq_nonneg _)).trans (h2 (k + 1)).2) hz hbdd
  exact ⟨w, h3, h4, h5, p, hp, h6, h7⟩

/-- **Existence of the iterates** of PALM for bilinear least squares with positive steps
`σ (y k)` and `τ (x (k + 1))`, from every start. -/
theorem exists_isPALMSeq_bilinearLeastSquares (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) (hfa : ∀ x, (a₁ : EReal) ≤ f x)
    (hga : ∀ y, (a₂ : EReal) ≤ g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hσ0 : ∀ y, 0 < σ y) (hτ0 : ∀ x, 0 < τ x)
    (z₀ : WithLp 2 (H × K)) :
    ∃ z, z 0 = z₀ ∧ IsPALMSeq f g (bilinearLeastSquaresGradient B m)
      (fun k ↦ σ (z k).snd) (fun k ↦ τ (z (k + 1)).fst) z :=
  exists_isPALMSeq_of_adaptive hflsc hglsc hfdom hgdom hfa hga hσ0 hτ0 _ z₀

/-- The steps `1 / (γ max (ν, L))` with `γ > 1`, `ν > 0` and a continuous upper bound `L` of `N`
satisfy the hypotheses of `ConvexAnalysis.palm_bilinearLeastSquares_exists_tendsto`. -/
theorem inv_mul_max_isStep {V : Type*} [TopologicalSpace V] {L N : V → ℝ} (hL : Continuous L)
    (hN : ∀ y, N y ≤ L y) {γ ν : ℝ} (hγ : 1 < γ) (hν : 0 < ν) :
    Continuous (fun y ↦ (γ * max ν (L y))⁻¹) ∧ (∀ y, 0 < (γ * max ν (L y))⁻¹) ∧
      ∀ y, (γ * max ν (L y))⁻¹ * N y < 1 := by
  have h (y) : 0 < max ν (L y) := lt_max_of_lt_left hν
  have hγ0 : 0 < γ := one_pos.trans hγ
  refine ⟨(continuous_const.mul (continuous_const.max hL)).inv₀ fun y ↦ (mul_pos hγ0 (h y)).ne',
    fun y ↦ inv_pos.2 (mul_pos hγ0 (h y)), fun y ↦ ?_⟩
  rw [inv_mul_lt_one₀ (mul_pos hγ0 (h y))]
  exact ((hN y).trans (le_max_right _ _)).trans_lt (lt_mul_of_one_lt_left (h y) hγ)

/-- **PALM for bilinear least squares with the steps of the source** (special case of
[BST, Theorem 3.1][BolteSabachTeboulle2014], with boundedness proved): the steps are
`1 / (γ₁ max (ν₁, ‖B · y k‖²))` and `1 / (γ₂ max (ν₂, ‖B x (k + 1)‖²))` with `γ₁, γ₂ > 1` and
`ν₁, ν₂ > 0`. Such iterates exist from every start by
`ConvexAnalysis.exists_isPALMSeq_bilinearLeastSquares`. -/
theorem palm_bilinearLeastSquares_exists_tendsto_of_max {γ₁ γ₂ ν₁ ν₂ : ℝ}
    (hf : IsSemialgebraicEReal f)
    (hg : IsSemialgebraicEReal g) (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g)
    (hfa : ∀ x, (a₁ : EReal) ≤ f x)
    (hga : ∀ y, (a₂ : EReal) ≤ g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hfb : ∀ c : ℝ, Bornology.IsBounded {x | f x ≤ c})
    (hgb : ∀ c : ℝ, Bornology.IsBounded {y | g y ≤ c}) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂)
    (hz : IsPALMSeq f g (bilinearLeastSquaresGradient B m)
      (fun k ↦ (γ₁ * max ν₁ (‖B.flip (z k).snd‖ ^ 2))⁻¹)
      (fun k ↦ (γ₂ * max ν₂ (‖B (z (k + 1)).fst‖ ^ 2))⁻¹) z) :
    ∃ w, IsCriticalPoint (fun v : WithLp 2 (H × K) ↦
        f v.fst + g v.snd + ((‖B v.fst v.snd - m‖ ^ 2 / 2 : ℝ) : EReal)) w ∧
      Tendsto z atTop (𝓝 w) ∧ Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ p : ℝ, 0 < p ∧
        (fun k ↦ (f (z k).fst + g (z k).snd +
            ((‖B (z k).fst (z k).snd - m‖ ^ 2 / 2 : ℝ) : EReal)).toReal -
          (f w.fst + g w.snd + ((‖B w.fst w.snd - m‖ ^ 2 / 2 : ℝ) : EReal)).toReal) =O[atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
        (fun k ↦ ‖z k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  obtain ⟨h1, h2, h3⟩ := inv_mul_max_isStep (B.flip.continuous.norm.pow 2) (fun _ ↦ le_rfl) hγ₁ hν₁
  obtain ⟨h4, h5, h6⟩ := inv_mul_max_isStep (B.continuous.norm.pow 2) (fun _ ↦ le_rfl) hγ₂ hν₂
  exact palm_bilinearLeastSquares_exists_tendsto B m hf hg hflsc hglsc hfa hga hfdom hgdom hfb hgb
    h1 h4 h2 h5 h3 h6 hz

section Matrix

open scoped Matrix.Norms.Frobenius

variable (m n r : Type*) [Fintype m] [Fintype n] [Fintype r]

/-- The product of real matrices as a bounded bilinear map for the Frobenius norms. -/
noncomputable def matrixMulCLM :
    Matrix m r ℝ →L[ℝ] Matrix r n ℝ →L[ℝ] Matrix m n ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun X Y ↦ X * Y) Matrix.add_mul Matrix.smul_mul
    Matrix.mul_add fun c X Y ↦ Matrix.mul_smul X c Y) 1 fun X Y ↦ by
      simpa using Matrix.frobenius_norm_mul X Y

variable {m n r}

/-- `ConvexAnalysis.matrixMulCLM` is the product. -/
@[simp]
theorem matrixMulCLM_apply (X : Matrix m r ℝ) (Y : Matrix r n ℝ) :
    matrixMulCLM m n r X Y = X * Y := rfl

/-- The operator `Y ↦ X Y` has at most the Frobenius norm of `X` as norm. -/
theorem norm_matrixMulCLM_apply_le (X : Matrix m r ℝ) : ‖matrixMulCLM m n r X‖ ≤ ‖X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Y ↦ Matrix.frobenius_norm_mul X Y

/-- The operator `X ↦ X Y` has at most the Frobenius norm of `Y` as norm. -/
theorem norm_flip_matrixMulCLM_apply_le (Y : Matrix r n ℝ) :
    ‖(matrixMulCLM m n r).flip Y‖ ≤ ‖Y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X ↦
    (Matrix.frobenius_norm_mul X Y).trans_eq (mul_comm _ _)

end Matrix

end ConvexAnalysis
