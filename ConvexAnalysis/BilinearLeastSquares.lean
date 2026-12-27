/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.SemialgebraicDescent
public import ConvexAnalysis.Lasso

/-!
# Bilinear least squares and matrix factorization by PALM

PALM for `f x + g y + ‖B x y - m‖² / 2` with a bilinear map `B` between finite-dimensional inner
product spaces and semialgebraic `f`, `g` that are bounded below and have bounded sublevel sets.
Matrix factorization `‖X Y - M‖² / 2` with penalties or constraints on the factors is the case of
the matrix product. All hypotheses are on the data and the steps: the steps are those of the source,
with a safeguard, and the iterates are proved to be bounded.

## Main definitions

* `ConvexAnalysis.bilinearLeastSquaresGradient B m`: the gradient of `‖B x y - m‖² / 2` on
  `WithLp 2 (H × K)`, with the blocks `(B · y)† (B x y - m)` and `(B x)† (B x y - m)`.

## Main statements

* `ConvexAnalysis.palm_bilinearLeastSquares_exists_tendsto`: **PALM converges for bilinear least
  squares** to a critical point, with finite length and at least at a polynomial rate, from every
  start.
* `ConvexAnalysis.palm_bilinearLeastSquares_isBounded_range`: the iterates are bounded.
* `ConvexAnalysis.exists_isPALMSeq_bilinearLeastSquares`: iterates exist from every start.

## Implementation notes

The partial gradients have the Lipschitz constants `‖B · y‖²` and `‖B x‖²`. The steps are
`1 / (γ max (ν, ‖B · y k‖²))` and `1 / (γ max (ν, ‖B x (k + 1)‖²))` with `γ > 1` and `ν > 0`. The
number `ν` keeps them bounded when a factor tends to `0`, as in
[BST, Remark 4.1][BolteSabachTeboulle2014]. Boundedness of the sublevel sets of `f` and `g` is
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
    let adjH : (H →L[ℝ] E) →L[ℝ] (E →L[ℝ] H) := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A.adjoint
        map_add' := fun A A' ↦ map_add _ A A'
        map_smul' := fun c A ↦ by simp }
    let adjK : (K →L[ℝ] E) →L[ℝ] (E →L[ℝ] K) := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A.adjoint
        map_add' := fun A A' ↦ map_add _ A A'
        map_smul' := fun c A ↦ by simp }
    have h4 : ContDiff ℝ 1 fun v : WithLp 2 (H × K) ↦ adjH (B.flip v.snd) :=
      adjH.contDiff.comp (B.flip.contDiff.comp h2)
    have h5 : ContDiff ℝ 1 fun v : WithLp 2 (H × K) ↦ adjK (B v.fst) :=
      adjK.contDiff.comp (B.contDiff.comp h1)
    exact (prodContinuousLinearEquiv 2 ℝ H K).symm.contDiff.comp
      ((h4.clm_apply h3).prodMk (h5.clm_apply h3))
  obtain ⟨M, hM⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)
  exact ⟨M, hM.mono hR⟩

variable {f : H → EReal} {g : K → EReal} {z : ℕ → WithLp 2 (H × K)} {γ ν a₁ a₂ : ℝ}

/-- **The iterates of PALM for bilinear least squares are bounded** if `f` and `g` are bounded below
and have bounded sublevel sets. They need not be semialgebraic. -/
theorem palm_bilinearLeastSquares_isBounded_range (hfa : ∀ x, (a₁ : EReal) ≤ f x)
    (hga : ∀ y, (a₂ : EReal) ≤ g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hfb : ∀ c : ℝ, Bornology.IsBounded {x | f x ≤ c})
    (hgb : ∀ c : ℝ, Bornology.IsBounded {y | g y ≤ c}) (hγ : 1 < γ) (hν : 0 < ν)
    (hz : IsPALMSeq f g (bilinearLeastSquaresGradient B m)
      (fun k ↦ (γ * max ν (‖B.flip (z k).snd‖ ^ 2))⁻¹)
      (fun k ↦ (γ * max ν (‖B (z (k + 1)).fst‖ ^ 2))⁻¹) z) :
    Bornology.IsBounded (range z) := by
  have hγ0 : 0 < γ := one_pos.trans hγ
  have hpos (c : ℝ) : 0 < (γ * max ν c)⁻¹ :=
    inv_pos.2 (mul_pos hγ0 (lt_max_of_lt_left hν))
  have hle (c : ℝ) : γ * (γ * max ν c)⁻¹ * c ≤ 1 := by
    have : 0 < max ν c := lt_max_of_lt_left hν
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hγ0.ne', one_mul, inv_mul_le_iff₀ this, mul_one]
    exact le_max_right _ _
  exact palm_isBounded_range (L₁ := fun y ↦ ‖B.flip y‖ ^ 2) (L₂ := fun x ↦ ‖B x‖ ^ 2) hfdom hgdom
    (hasGradientAt_bilinearLeastSquares B m)
    (fun y x x' ↦ norm_adjoint_apply_sub_sub_le (B.flip y) m x x')
    (fun x y y' ↦ norm_adjoint_apply_sub_sub_le (B x) m y y') hγ (fun k ↦ hpos _) (fun k ↦ hpos _)
    (fun k ↦ hle _) (fun k ↦ hle _) hz
    (isBounded_setOf_add_le hfa hga (m := 0) (fun v ↦ by positivity) hfb hgb)

/-- **PALM for bilinear least squares** (special case of
[BST, Theorem 3.1][BolteSabachTeboulle2014], with boundedness proved). Let `f`, `g` be semialgebraic
and lower semicontinuous, finite somewhere, bounded below, with bounded sublevel sets, and let the
steps be `1 / (γ max (ν, ‖B · y k‖²))` and `1 / (γ max (ν, ‖B x (k + 1)‖²))` with `γ > 1`, `ν > 0`.
Then the iterates converge from every start to a critical point of `f x + g y + ‖B x y - m‖² / 2`,
with finite length and with `‖z k - w‖ = O(k ^ (-p))` for some `p > 0`, which the theorem does not
determine. -/
theorem palm_bilinearLeastSquares_exists_tendsto (hf : IsSemialgebraicEReal f)
    (hg : IsSemialgebraicEReal g) (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g)
    (hfa : ∀ x, (a₁ : EReal) ≤ f x)
    (hga : ∀ y, (a₂ : EReal) ≤ g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hfb : ∀ c : ℝ, Bornology.IsBounded {x | f x ≤ c})
    (hgb : ∀ c : ℝ, Bornology.IsBounded {y | g y ≤ c}) (hγ : 1 < γ) (hν : 0 < ν)
    (hz : IsPALMSeq f g (bilinearLeastSquaresGradient B m)
      (fun k ↦ (γ * max ν (‖B.flip (z k).snd‖ ^ 2))⁻¹)
      (fun k ↦ (γ * max ν (‖B (z (k + 1)).fst‖ ^ 2))⁻¹) z) :
    ∃ w, IsCriticalPoint (fun v : WithLp 2 (H × K) ↦
        f v.fst + g v.snd + ((‖B v.fst v.snd - m‖ ^ 2 / 2 : ℝ) : EReal)) w ∧
      Tendsto z atTop (𝓝 w) ∧ Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ p : ℝ, 0 < p ∧ (fun k ↦ ‖z k - w‖) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) := by
  have hbdd := palm_bilinearLeastSquares_isBounded_range B m hfa hga hfdom hgdom hfb hgb hγ hν hz
  have hγ0 : 0 < γ := one_pos.trans hγ
  have hle (c : ℝ) : γ * (γ * max ν c)⁻¹ * c ≤ 1 := by
    have : 0 < max ν c := lt_max_of_lt_left hν
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hγ0.ne', one_mul, inv_mul_le_iff₀ this, mul_one]
    exact le_max_right _ _
  -- the steps stay between two positive bounds, as the iterates are bounded
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  have hR (k) : ‖z k‖ ≤ R := hR _ ⟨k, rfl⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hstep (c : ℝ) (hc : c ≤ (‖B‖ * R) ^ 2) :
      (γ * max ν c)⁻¹ ∈ Icc (γ * max ν ((‖B‖ * R) ^ 2))⁻¹ (γ * ν)⁻¹ := by
    have : 0 < max ν c := lt_max_of_lt_left hν
    exact ⟨by gcongr, by gcongr; exact le_max_left _ _⟩
  have h1 (k) : ‖B.flip (z k).snd‖ ^ 2 ≤ (‖B‖ * R) ^ 2 := by
    gcongr
    refine (B.flip.le_opNorm _).trans ?_
    rw [B.opNorm_flip]
    gcongr
    exact (norm_snd_le (x := z k)).trans (hR k)
  have h2 (k) : ‖B (z k).fst‖ ^ 2 ≤ (‖B‖ * R) ^ 2 := by
    gcongr
    refine (B.le_opNorm _).trans ?_
    gcongr
    exact (norm_fst_le (x := z k)).trans (hR k)
  have hsa : IsSemialgebraicFun fun v : WithLp 2 (H × K) ↦ ‖B v.fst v.snd - m‖ ^ 2 / 2 := by
    have h : IsSemialgebraicFun fun v : WithLp 2 (H × K) ↦ B v.fst v.snd :=
      (LinearMap.isSemialgebraicFun₂ ((ContinuousLinearMap.coeLM ℝ).comp (B : H →ₗ[ℝ] K →L[ℝ] E))
        ).comp (f := fun v : WithLp 2 (H × K) ↦ (v.fst, v.snd)) (by fun_prop)
    obtain ⟨G, hG⟩ : ∃ G : WithLp 2 (H × K) → E, ∀ v, B v.fst v.snd = G v := ⟨_, fun _ ↦ rfl⟩
    simp only [hG] at h ⊢
    have h' : IsSemialgebraicFun G := h
    fun_prop
  obtain ⟨w, h3, h4, h5, -, p, hp, -, h6⟩ := palm_exists_tendsto_of_isSemialgebraic hf hg hsa hflsc
    hglsc (fun x ↦ (EReal.bot_lt_coe _).trans_le (hfa x))
    (fun y ↦ (EReal.bot_lt_coe _).trans_le (hga y)) hfdom hgdom
    (hasGradientAt_bilinearLeastSquares B m)
    (fun S hS ↦ exists_lipschitzOnWith_bilinearLeastSquaresGradient B m hS)
    (L₁ := fun y ↦ ‖B.flip y‖ ^ 2) (L₂ := fun x ↦ ‖B x‖ ^ 2)
    (fun y x x' ↦ norm_adjoint_apply_sub_sub_le (B.flip y) m x x')
    (fun x y y' ↦ norm_adjoint_apply_sub_sub_le (B x) m y y') hγ
    (inv_pos.2 (mul_pos hγ0 (lt_max_of_lt_left hν))) (fun k ↦ hstep _ (h1 k))
    (fun k ↦ hstep _ (h2 (k + 1))) (fun k ↦ hle _) (fun k ↦ hle _) hz hbdd
  exact ⟨w, h3, h4, h5, p, hp, h6⟩

/-- **Existence of the iterates** of PALM for bilinear least squares with the steps of
`ConvexAnalysis.palm_bilinearLeastSquares_exists_tendsto`, from every start. -/
theorem exists_isPALMSeq_bilinearLeastSquares (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) (hfa : ∀ x, (a₁ : EReal) ≤ f x)
    (hga : ∀ y, (a₂ : EReal) ≤ g y) (hfdom : (effectiveDomain f).Nonempty)
    (hgdom : (effectiveDomain g).Nonempty) (hγ : 0 < γ) (hν : 0 < ν) (z₀ : WithLp 2 (H × K)) :
    ∃ z, z 0 = z₀ ∧ IsPALMSeq f g (bilinearLeastSquaresGradient B m)
      (fun k ↦ (γ * max ν (‖B.flip (z k).snd‖ ^ 2))⁻¹)
      (fun k ↦ (γ * max ν (‖B (z (k + 1)).fst‖ ^ 2))⁻¹) z :=
  exists_isPALMSeq_of_adaptive hflsc hglsc hfdom hgdom hfa hga
    (σ := fun y ↦ (γ * max ν (‖B.flip y‖ ^ 2))⁻¹) (τ := fun x ↦ (γ * max ν (‖B x‖ ^ 2))⁻¹)
    (fun _ ↦ inv_pos.2 (mul_pos hγ (lt_max_of_lt_left hν)))
    (fun _ ↦ inv_pos.2 (mul_pos hγ (lt_max_of_lt_left hν))) _ z₀

end ConvexAnalysis
