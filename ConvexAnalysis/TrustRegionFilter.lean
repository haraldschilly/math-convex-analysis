/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.FilterGlobalConvergence

/-!
# A filter method with trust-region steps: convergence to KKT points

The filter algorithm of `ConvexAnalysis.FilterGlobalConvergence` for the nonlinear program `min f`
subject to `c i = 0` (`i ∈ E`), `c i ≥ 0` (`i ∉ E`), with the `ℓ₁` measure of infeasibility and the
trust-region optimality phase of [GKV, Algorithm 3.2][GonzagaKarasVanti2004]. Under the
Mangasarian–Fromovitz constraint qualification this phase is efficient enough, and the cluster
points of the iterates are KKT points.

## Main definitions

* `ConvexAnalysis.linearizedSet`: the linearized set `L(z)`.
* `ConvexAnalysis.IsProjectedGradientStep`: the projected gradient direction
  `P_{L(z)}(z - ∇f z) - z`.
* `ConvexAnalysis.IsTrustRegionFilterRun`: runs of the filter method with trust-region steps.

## Main statements

* `ConvexAnalysis.IsProjectedGradientStep.eq_zero_iff_exists_isKKTPoint`: at a feasible point the
  projected gradient direction vanishes exactly at KKT points, without a constraint qualification.
* `ConvexAnalysis.MFCQAt.exists_forall_le_norm_projectedGradientStep`: near a feasible point with
  MFCQ that is not a KKT point its norm is bounded below by a positive number.
* `ConvexAnalysis.l1Infeasibility_le_add_mul_sq_of_mem_linearizedSet`: along steps into the
  linearized set the infeasibility grows at most quadratically;
  `ConvexAnalysis.not_exists_abs_l1Infeasibility_sub_le`,
  `ConvexAnalysis.exists_norm_not_violation_le_add_sq` and
  `ConvexAnalysis.not_exists_abs_l1Infeasibility_sub_le_mul_add`:
  [GKV, Lemmas 3.3 and 4.6][GonzagaKarasVanti2004] are false as stated.
* `ConvexAnalysis.IsTrustRegionFilterRun.exists_forall_le_sub`: the efficiency conditions (H6), (H7)
  of the optimality phase [GKV, Lemma 3.5][GonzagaKarasVanti2004].
* `ConvexAnalysis.IsTrustRegionFilterRun.exists_mapClusterPt_isKKTPoint`: **some cluster point of
  the iterates is a KKT point**, for all margins `θ`, also `θ = 0`.
* `ConvexAnalysis.IsTrustRegionFilterRun.exists_isKKTPoint_of_mapClusterPt`: **every cluster point
  is a KKT point**, for the modified algorithm.
* `ConvexAnalysis.IsProjectedGradientStep.exists_optimalityPhase`: **one optimality phase can be
  completed** if the projected gradient direction is not `0`: trial steps exist and the inner loop
  terminates (`ConvexAnalysis.IsProjectedGradientStep.exists_forall_acceptable`).
  `ConvexAnalysis.not_mul_predictedReduction_lt_of_mem_linearizedSet`: if the direction is `0` at an
  infeasible point, no trial step may pass the strict test of GKV.

## Implementation notes

* **Hypotheses.** As in the paper, except for the generalizations below: the iterates `x k` and the
  points `z k` lie in a compact set `X` (H1), the gradients are Lipschitz on an open set containing
  `X` (H2), MFCQ holds at the feasible cluster points (H3; for the second theorem only at the given
  one), `‖z k - x k‖ ≤ C h (x k)` (H5) and `‖B k‖ ≤ β` (H8). (H6) and (H7) are proved. Here `X` need
  not be convex, the space is any complete inner product space, and the `B k` need not be symmetric.
  Runs are infinite sequences, as the paper assumes for its theorems; its stopping rule is not
  modelled.
* **The feasibility phase** is a hypothesis: it ends in every iteration at an acceptable point `z k`
  with `h (z k) < (1 - α) h (x k)` and `‖z k - x k‖ ≤ C h (x k)`. It may fail near infeasible
  stationary points of `h`; GKV then stop without success.
* **Tests.** An accepted step satisfies `ared ≥ η pred`, a rejected one is forbidden or has
  `ared ≤ η pred`; so runs with GKV's strict test `ared > η pred` are covered. The decrease
  condition uses the bound `β` in place of `‖B k‖`, which is weaker. All norms are the norm of the
  space.
* **[GKV, Lemma 3.3][GonzagaKarasVanti2004]** claims `|h (z + d) - h z| = O(‖d‖²)` for
  `z + d ∈ L(z)`, where `h` is any norm of the vector of violations. The lower bound fails already
  for one violated inequality constraint, since the step may repair it to first order. The upper
  bound, which is all the convergence proof uses, holds for the `ℓ₁` norm (and, not formalized, for
  every monotone norm) if `z` and `z + d` lie in a convex set on which the gradients of the
  constraints are Lipschitz, but not for all norms.
* **Termination of the inner loop.** GKV derive it from `z k ∉ F̄ k`, the forbidden region with the
  temporary entry. At a feasible iterate `z k = x k`, and the temporary entry `(f (x k), 0)` forbids
  `z k`. If the projected gradient direction `p` is not `0`, the loop terminates nevertheless, since
  the accepted steps decrease `f`. If `p = 0` at an infeasible `z k`, it need not terminate with
  their strict test; the test `ared ≥ η pred` used here accepts the step `0`. GKV stop at
  "stationary" points `z k`, a word that p. 4 of the preprint uses for feasible points.
* **Proof.** GKV use the continuity of `z ↦ P_{L(z)}(z - ∇f z)` under MFCQ. Here a strictly feasible
  descent direction at the limit point, corrected to stay tangential to the equality constraints,
  bounds the projected gradient direction from below nearby, by the variational inequality of the
  projection; and `‖d‖ ≤ φ` for the descent rate `φ` along it.
* Not treated: a concrete feasibility phase and the existence of runs in general, the simplified
  tangential step [GKV, Section 4.3][GonzagaKarasVanti2004], and other measures of infeasibility
  than the `ℓ₁` norm.
* Mathlib search (December 2026): see `ConvexAnalysis.FilterMethods`.

## References

* [C. C. Gonzaga, E. Karas, M. Vanti, *A globally convergent filter method for nonlinear
  programming*][GonzagaKarasVanti2004], SIAM J. Optim. 14 (2004), 646–669;
  preprint at Optimization Online.
* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 15.4.

## Tags

filter method, trust region, nonlinear programming, global convergence, projected gradient, KKT
point, Mangasarian–Fromovitz constraint qualification
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### The linearized set and the projected gradient direction -/

section Linearized

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} {E : Set ι}
  {c : ι → H → ℝ} {c' : ι → H → H} {z g d u : H} {L : Set H}

/-- The **linearized set** `L(z)` [GKV, (1.4)][GonzagaKarasVanti2004], in the library's sign
convention `c i ≥ 0`: the points `y` with `⟪∇c i z, y - z⟫ = 0` for `i ∈ E` and
`c i z + ⟪∇c i z, y - z⟫ ≥ min (c i z) 0` for `i ∉ E`. To first order, a step from `z` into `L(z)`
does not increase any constraint violation. -/
def linearizedSet (E : Set ι) (c : ι → H → ℝ) (c' : ι → H → H) (z : H) : Set H :=
  {y | (∀ i ∈ E, ⟪c' i z, y - z⟫_ℝ = 0) ∧ ∀ i ∉ E, min (c i z) 0 ≤ c i z + ⟪c' i z, y - z⟫_ℝ}

/-- `z ∈ L(z)`. -/
theorem self_mem_linearizedSet : z ∈ linearizedSet E c c' z := by simp [linearizedSet]

/-- `L(z)` is convex. -/
theorem convex_linearizedSet : Convex ℝ (linearizedSet E c c' z) := by
  intro y hy w hw a b ha hb hab
  have h1 : a • y + b • w - z = a • (y - z) + b • (w - z) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h1, inner_add_right, inner_smul_right, inner_smul_right, hy.1 i hi, hw.1 i hi]
    simp
  · rw [h1, inner_add_right, inner_smul_right, inner_smul_right]
    have h2 := mul_le_mul_of_nonneg_left (hy.2 i hi) ha
    have h3 := mul_le_mul_of_nonneg_left (hw.2 i hi) hb
    obtain rfl : a = 1 - b := by linarith
    linarith

/-- `L(z)` is closed. -/
theorem isClosed_linearizedSet : IsClosed (linearizedSet E c c' z) := by
  simp only [linearizedSet, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop))

/-- `d` is the **projected gradient direction** `P_L(z - g) - z` at `z` for the gradient `g` and the
set `L` [GKV, (1.5)][GonzagaKarasVanti2004]: `z + d` is a point of `L` nearest to `z - g`. -/
structure IsProjectedGradientStep (L : Set H) (g z d : H) : Prop where
  /-- `z + d` lies in `L`. -/
  mem : z + d ∈ L
  /-- `z + d` is nearest to `z - g`. -/
  norm_le : ∀ y ∈ L, ‖z - g - (z + d)‖ ≤ ‖z - g - y‖

/-- The projected gradient direction exists for nonempty closed convex sets in complete spaces. -/
theorem exists_isProjectedGradientStep [CompleteSpace H] (hne : L.Nonempty) (hcl : IsClosed L)
    (hL : Convex ℝ L) (g z : H) : ∃ d, IsProjectedGradientStep L g z d := by
  obtain ⟨v, hv, h⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hL (z - g)
  refine ⟨v - z, by simpa using hv, fun y hy ↦ ?_⟩
  rw [add_sub_cancel, h]
  exact ciInf_le (f := fun w : L ↦ ‖z - g - w‖)
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨y, hy⟩

/-- The variational inequality of the projection: `-⟪g, u⟫ ≤ -⟪g, d⟫ - ⟪d, d - u⟫` for all `u` with
`z + u ∈ L`. -/
theorem IsProjectedGradientStep.neg_inner_le (h : IsProjectedGradientStep L g z d)
    (hL : Convex ℝ L) (hu : z + u ∈ L) : -⟪g, u⟫_ℝ ≤ -⟪g, d⟫_ℝ - ⟪d, d - u⟫_ℝ := by
  have : Nonempty L := ⟨⟨_, h.mem⟩⟩
  have h1 : ‖z - g - (z + d)‖ = ⨅ w : L, ‖z - g - w‖ :=
    le_antisymm (le_ciInf fun w ↦ h.norm_le w w.2)
      (ciInf_le (f := fun w : L ↦ ‖z - g - w‖)
        ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨_, h.mem⟩)
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hL h.mem).1 h1 _ hu
  rw [show z - g - (z + d) = -(g + d) by abel, show z + u - (z + d) = u - d by abel,
    inner_neg_left, inner_add_left, inner_sub_right, inner_sub_right] at h2
  rw [inner_sub_right]
  linarith

/-- `‖d‖² ≤ -⟪g, d⟫`, if `z ∈ L`: the projected gradient direction is a descent direction. -/
theorem IsProjectedGradientStep.norm_sq_le (h : IsProjectedGradientStep L g z d)
    (hL : Convex ℝ L) (hz : z ∈ L) : ‖d‖ ^ 2 ≤ -⟪g, d⟫_ℝ := by
  have := h.neg_inner_le hL (u := 0) (by simpa using hz)
  rw [inner_zero_right, sub_zero, real_inner_self_eq_norm_sq] at this
  linarith

/-- The descent along any step `u` into `L` bounds `‖d‖` from below:
`-⟪g, u⟫ ≤ ‖d‖ (‖g‖ + ‖u‖)`. -/
theorem IsProjectedGradientStep.neg_inner_le_norm_mul (h : IsProjectedGradientStep L g z d)
    (hL : Convex ℝ L) (hu : z + u ∈ L) : -⟪g, u⟫_ℝ ≤ ‖d‖ * (‖g‖ + ‖u‖) := by
  have h1 := h.neg_inner_le hL hu
  have h2 := neg_le_of_abs_le (abs_real_inner_le_norm g d)
  have h3 := real_inner_le_norm d u
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
  nlinarith [sq_nonneg ‖d‖]

/-- The **descent rate** `φ = -⟪g, d / ‖d‖⟫` along the projected gradient direction `d`
[GKV, Section 3][GonzagaKarasVanti2004]. For `d = 0` it is `0`. -/
noncomputable def projectedDescentRate (g d : H) : ℝ := -⟪g, d⟫_ℝ / ‖d‖

/-- `‖d‖ ≤ φ`: so a lower bound on `‖d‖` suffices for the decrease conditions. -/
theorem IsProjectedGradientStep.norm_le_projectedDescentRate
    (h : IsProjectedGradientStep L g z d) (hL : Convex ℝ L) (hz : z ∈ L) :
    ‖d‖ ≤ projectedDescentRate g d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [projectedDescentRate]
  · rw [projectedDescentRate, le_div_iff₀ (norm_pos_iff.2 hd), ← sq]
    exact h.norm_sq_le hL hz

end Linearized

section Stationarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H}
  {a z d : H}

/-- **At a feasible point the projected gradient direction vanishes exactly at KKT points**
[GKV, Section 1][GonzagaKarasVanti2004]. No constraint qualification is needed. -/
theorem IsProjectedGradientStep.eq_zero_iff_exists_isKKTPoint
    (h : IsProjectedGradientStep (linearizedSet E c c' z) (f' z) z d) (hz : z ∈ feasibleSet E c)
    (hf : HasGradientAt f (f' z) z) (hc : ∀ i, HasGradientAt (c i) (c' i z) z) :
    d = 0 ↔ ∃ lam, IsKKTPoint E f c z lam := by
  constructor
  · rintro rfl
    refine exists_isKKTPoint_of_forall_linearizedCone hz fun v hv ↦ ?_
    rw [hf.gradient]
    -- a small multiple of `v` is a step into `L(z)`
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, i ∉ E → 0 ≤ c i z + ⟪c' i z, t • v⟫_ℝ := by
      refine eventually_all.2 fun i ↦ ?_
      by_cases hi : i ∈ E
      · simp [hi]
      rcases (hz.2 i hi).eq_or_lt with h2 | h2
      · filter_upwards [self_mem_nhdsWithin] with t ht _
        have h3 := hv.2 i hi h2.symm
        rw [(hc i).gradient] at h3
        rw [← h2, inner_smul_right, zero_add]
        exact mul_nonneg (le_of_lt ht) h3
      · have h3 : Tendsto (fun t : ℝ ↦ c i z + ⟪c' i z, t • v⟫_ℝ) (𝓝[>] 0) (𝓝 (c i z)) := by
          have : Continuous fun t : ℝ ↦ c i z + ⟪c' i z, t • v⟫_ℝ := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [h3.eventually (lt_mem_nhds h2)] with t ht _ using ht.le
    obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
    have h2 := h.neg_inner_le convex_linearizedSet (u := t • v) ⟨fun i hi ↦ by
      have h3 := hv.1 i hi
      rw [(hc i).gradient] at h3
      rw [add_sub_cancel_left, inner_smul_right, h3, mul_zero], fun i hi ↦ by
      rw [add_sub_cancel_left]
      exact (min_le_right _ _).trans (ht i hi)⟩
    rw [inner_smul_right, inner_zero_right, inner_zero_left, sub_zero, neg_zero, neg_nonpos] at h2
    exact nonneg_of_mul_nonneg_right h2 ht0
  · rintro ⟨lam, hl⟩
    have h1 : 0 ≤ ⟪f' z, d⟫_ℝ := by
      rw [← hf.gradient, hl.inner_gradient_eq_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hm := h.mem
      rw [(hc i).gradient]
      by_cases hi : i ∈ E
      · have := hm.1 i hi
        rw [add_sub_cancel_left] at this
        rw [this, mul_zero]
      · have h2 := hm.2 i hi
        rw [add_sub_cancel_left] at h2
        rcases mul_eq_zero.1 (hl.complementary i) with h3 | h3
        · rw [h3, zero_mul]
        · rw [h3, min_self, zero_add] at h2
          exact mul_nonneg (hl.nonneg i hi) h2
    have h2 := h.norm_sq_le convex_linearizedSet self_mem_linearizedSet
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith) (sq_nonneg ‖d‖)))

omit [CompleteSpace H] [Fintype ι] in
/-- A direction `v` tangential to linearly independent `c' i a`, `i ∈ E`, extends to directions
tangential to `c' i z` for `z` near `a`, which tend to `v`. -/
theorem exists_tendsto_forall_inner_eq_zero [Finite E] (hc' : ∀ i ∈ E, ContinuousAt (c' i) a)
    (hli : LinearIndependent ℝ fun i : E ↦ c' i a) {v : H} (hv : ∀ i ∈ E, ⟪c' i a, v⟫_ℝ = 0) :
    ∃ W : H → H, Tendsto W (𝓝 a) (𝓝 v) ∧ ∀ᶠ y in 𝓝 a, ∀ i ∈ E, ⟪c' i y, W y⟫_ℝ = 0 := by
  classical
  have := Fintype.ofFinite E
  choose b hb using fun j : E ↦ exists_inner_eq_of_linearIndependent hli (Pi.single j (1 : ℝ))
  let M : H → Matrix E E ℝ := fun y ↦ Matrix.of fun i j ↦ ⟪c' i y, b j⟫_ℝ
  have hMa : M a = 1 := by
    ext i j
    simp only [M, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]
  have hM : ContinuousAt M a := by
    refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
    exact (hc' i i.2).inner continuousAt_const
  have hdet : ContinuousAt (fun y ↦ (M y).det) a :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hM
  have hdet0 : ∀ᶠ y in 𝓝 a, IsUnit (M y).det := by
    have h1 : (M a).det ≠ 0 := by rw [hMa, Matrix.det_one]; exact one_ne_zero
    filter_upwards [hdet.eventually_ne h1] with y hy using isUnit_iff_ne_zero.2 hy
  let w : H → E → ℝ := fun y i ↦ ⟪c' i y, v⟫_ℝ
  have hw : ContinuousAt w a := continuousAt_pi.2 fun i ↦ (hc' i i.2).inner continuousAt_const
  have hwa : w a = 0 := funext fun i ↦ hv i i.2
  let s : H → E → ℝ := fun y ↦ (M y)⁻¹.mulVec (w y)
  have hs : Tendsto s (𝓝 a) (𝓝 0) := by
    have hinv : ContinuousAt (fun y ↦ (M y)⁻¹) a := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      refine ContinuousAt.smul (hdet.inv₀ ?_) ?_
      · rw [hMa, Matrix.det_one]
        exact one_ne_zero
      · exact (Continuous.matrix_adjugate continuous_id).continuousAt.comp hM
    have h1 : ContinuousAt s a :=
      (Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp (hinv.prodMk hw)
    have h2 := h1.tendsto
    simpa [s, hwa] using h2
  refine ⟨fun y ↦ v - ∑ j, s y j • b j, ?_, ?_⟩
  · have h1 : Tendsto (fun y ↦ ∑ j, s y j • b j) (𝓝 a) (𝓝 (∑ j : E, (0 : ℝ) • b j)) :=
      tendsto_finsetSum _ fun j _ ↦ (tendsto_pi_nhds.1 hs j).smul_const (b j)
    simpa using h1.const_sub v
  · filter_upwards [hdet0] with y hy i hi
    have h1 := congrFun (Matrix.mulVec_mulVec (w y) (M y) (M y)⁻¹) ⟨i, hi⟩
    rw [Matrix.mul_nonsing_inv _ hy, Matrix.one_mulVec] at h1
    rw [inner_sub_right, inner_sum]
    simp only [inner_smul_right]
    have h2 : (M y).mulVec (s y) ⟨i, hi⟩ = ∑ j, s y j * ⟪c' i y, b j⟫_ℝ := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [← h2, h1]
    exact sub_self _

/-- **The projected gradient direction does not vanish near a feasible point that satisfies MFCQ and
is not a KKT point** (the part of [GKV, Lemma 1.1][GonzagaKarasVanti2004] that the convergence
theorem needs; the continuity of the projections is not needed). -/
theorem MFCQAt.exists_forall_le_norm_projectedGradientStep (hM : MFCQAt E c a)
    (ha : a ∈ feasibleSet E c) (hKKT : ¬∃ lam, IsKKTPoint E f c a lam)
    (hf : HasGradientAt f (f' a) a) (hc : ∀ i, HasGradientAt (c i) (c' i a) a)
    (hf' : ContinuousAt f' a) (hc' : ∀ i, ContinuousAt (c' i) a) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 a, ∀ d,
      IsProjectedGradientStep (linearizedSet E c c' y) (f' y) y d → δ ≤ ‖d‖ := by
  -- a strictly feasible descent direction
  obtain ⟨v, hvf, hvE, hvI⟩ : ∃ v, ⟪f' a, v⟫_ℝ < 0 ∧ (∀ i ∈ E, ⟪c' i a, v⟫_ℝ = 0) ∧
      ∀ i ∉ E, c i a = 0 → 0 < ⟪c' i a, v⟫_ℝ := by
    have h1 : ¬∀ d ∈ linearizedCone E c a, 0 ≤ ⟪gradient f a, d⟫_ℝ := fun h ↦
      hKKT (exists_isKKTPoint_of_forall_linearizedCone ha h)
    push Not at h1
    obtain ⟨v, hv, hvf⟩ := h1
    obtain ⟨-, w, hwE, hwI⟩ := hM
    rw [hf.gradient] at hvf
    have hv1 := hv.1
    have hv2 := hv.2
    simp only [(hc _).gradient] at hwE hwI hv1 hv2
    set t := -⟪f' a, v⟫_ℝ / (2 * (|⟪f' a, w⟫_ℝ| + 1)) with ht
    have hp : 0 < |⟪f' a, w⟫_ℝ| + 1 := by positivity
    have ht0 : 0 < t := div_pos (by linarith) (by positivity)
    have ht1 : t * (|⟪f' a, w⟫_ℝ| + 1) = -⟪f' a, v⟫_ℝ / 2 := by
      rw [ht]
      field_simp
    refine ⟨v + t • w, ?_, fun i hi ↦ ?_, fun i hi hci ↦ ?_⟩
    · rw [inner_add_right, inner_smul_right]
      nlinarith [le_abs_self ⟪f' a, w⟫_ℝ]
    · rw [inner_add_right, inner_smul_right, hv1 i hi, hwE i hi]
      simp
    · rw [inner_add_right, inner_smul_right]
      exact add_pos_of_nonneg_of_pos (hv2 i hi hci) (mul_pos ht0 (hwI i hi hci))
  obtain ⟨W, hW, hWE⟩ := exists_tendsto_forall_inner_eq_zero (E := E) (fun i _ ↦ hc' i)
    (by simpa only [(hc _).gradient] using hM.1) hvE
  have hcW : ∀ i, Tendsto (fun y ↦ ⟪c' i y, W y⟫_ℝ) (𝓝 a) (𝓝 ⟪c' i a, v⟫_ℝ) := fun i ↦
    (hc' i).tendsto.inner hW
  have hcc : ∀ i, ContinuousAt (c i) a := fun i ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hc i)).continuousAt
  -- a step length for which the inactive constraints stay positive
  obtain ⟨τ, hτ, hτ0⟩ : ∃ τ : ℝ, (∀ i, i ∉ E → c i a ≠ 0 → 0 < c i a + τ * ⟪c' i a, v⟫_ℝ) ∧
      0 < τ := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, i ∉ E → c i a ≠ 0 → 0 < c i a + t * ⟪c' i a, v⟫_ℝ := by
      refine eventually_all.2 fun i ↦ ?_
      by_cases hi : i ∈ E
      · simp [hi]
      by_cases hci : c i a = 0
      · simp [hci]
      have h3 : Tendsto (fun t : ℝ ↦ c i a + t * ⟪c' i a, v⟫_ℝ) (𝓝[>] 0) (𝓝 (c i a)) := by
        have : Continuous fun t : ℝ ↦ c i a + t * ⟪c' i a, v⟫_ℝ := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [h3.eventually (lt_mem_nhds (lt_of_le_of_ne (ha.2 i hi) (Ne.symm hci)))]
        with t ht _ _ using ht
    exact (h1.and self_mem_nhdsWithin).exists
  have hmem : ∀ᶠ y in 𝓝 a, y + τ • W y ∈ linearizedSet E c c' y := by
    have h1 : ∀ᶠ y in 𝓝 a, ∀ i, i ∉ E → min (c i y) 0 ≤ c i y + τ * ⟪c' i y, W y⟫_ℝ := by
      refine eventually_all.2 fun i ↦ ?_
      by_cases hi : i ∈ E
      · simp [hi]
      by_cases hci : c i a = 0
      · filter_upwards [(hcW i).eventually (lt_mem_nhds (hvI i hi hci))] with y hy _
        exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_pos hτ0 hy).le)
      · filter_upwards [((hcc i).tendsto.add ((hcW i).const_mul τ)).eventually
          (lt_mem_nhds (hτ i hi hci))] with y hy _
        exact (min_le_right _ _).trans hy.le
    filter_upwards [h1, hWE] with y hy1 hy2
    exact ⟨fun i hi ↦ by rw [add_sub_cancel_left, inner_smul_right, hy2 i hi, mul_zero],
      fun i hi ↦ by rw [add_sub_cancel_left, inner_smul_right]; exact hy1 i hi⟩
  set κ := -(τ * ⟪f' a, v⟫_ℝ) / 2 with hκ
  have hκ0 : 0 < κ := by
    have := mul_neg_of_pos_of_neg hτ0 hvf
    rw [hκ]
    linarith
  set R := ‖f' a‖ + ‖τ • v‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  have h1 : ∀ᶠ y in 𝓝 a, κ < -⟪f' y, τ • W y⟫_ℝ := by
    have h2 : Tendsto (fun y ↦ -⟪f' y, τ • W y⟫_ℝ) (𝓝 a) (𝓝 (-⟪f' a, τ • v⟫_ℝ)) :=
      (hf'.tendsto.inner (hW.const_smul τ)).neg
    refine h2.eventually (lt_mem_nhds ?_)
    rw [inner_smul_right]
    linarith
  have h2 : ∀ᶠ y in 𝓝 a, ‖f' y‖ + ‖τ • W y‖ < R :=
    (hf'.tendsto.norm.add (hW.const_smul τ).norm).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨κ / R, by positivity, ?_⟩
  filter_upwards [hmem, h1, h2] with y hy1 hy2 hy3 d hd
  have h3 := hd.neg_inner_le_norm_mul convex_linearizedSet hy1
  rw [div_le_iff₀ hR0]
  exact hy2.le.trans (h3.trans (mul_le_mul_of_nonneg_left hy3.le (norm_nonneg d)))

end Stationarity

/-! ### The infeasibility along steps into the linearized set -/

section Infeasibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} {E : Set ι}
  {c : ι → H → ℝ} {c' : ι → H → H} {z y : H} {L : ℝ}

/-- Along a step from `z` into `L(z)` a constraint violation grows at most by the linearization
error. -/
theorem abs_constraintViolation_le_of_mem_linearizedSet (hy : y ∈ linearizedSet E c c' z) (i : ι) :
    |constraintViolation E c i y| ≤
      |constraintViolation E c i z| + |c i y - c i z - ⟪c' i z, y - z⟫_ℝ| := by
  by_cases hi : i ∈ E
  · rw [constraintViolation_of_mem hi, constraintViolation_of_mem hi, hy.1 i hi, sub_zero]
    calc |c i y| = |c i z + (c i y - c i z)| := by rw [add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
  · rw [constraintViolation_of_notMem hi, constraintViolation_of_notMem hi,
      abs_of_nonpos (min_le_right _ _), abs_of_nonpos (min_le_right _ _)]
    have h1 := hy.2 i hi
    have h2 := neg_abs_le (c i y - c i z - ⟪c' i z, y - z⟫_ℝ)
    have h3 := abs_nonneg (c i y - c i z - ⟪c' i z, y - z⟫_ℝ)
    have h4 : min (c i z) 0 - |c i y - c i z - ⟪c' i z, y - z⟫_ℝ| ≤ min (c i y) 0 :=
      le_min (by linarith) (by linarith [min_le_right (c i z) 0])
    linarith

/-- **The infeasibility grows at most quadratically along steps into the linearized set**: if the
gradients of the constraints are `L`-Lipschitz on a convex set `s`, then
`h y ≤ h z + m L ‖y - z‖²` for `z, y ∈ s`, `y ∈ L(z)`, with the number `m` of constraints. This is
the corrected form of [GKV, Lemma 3.3][GonzagaKarasVanti2004], which claims
`|h y - h z| = O(‖y - z‖²)` (`ConvexAnalysis.not_exists_abs_l1Infeasibility_sub_le`). -/
theorem l1Infeasibility_le_add_mul_sq_of_mem_linearizedSet [CompleteSpace H] [Fintype ι] {s : Set H}
    (hs : Convex ℝ s) (hc : ∀ i, ∀ y ∈ s, HasGradientAt (c i) (c' i y) y)
    (hL : ∀ i, ∀ y ∈ s, ∀ w ∈ s, ‖c' i y - c' i w‖ ≤ L * ‖y - w‖) (hL0 : 0 ≤ L)
    (hz : z ∈ s) (hys : y ∈ s) (hy : y ∈ linearizedSet E c c' z) :
    l1Infeasibility E c y ≤ l1Infeasibility E c z + Fintype.card ι * L * ‖y - z‖ ^ 2 := by
  have h1 : ∀ i, |c i y - c i z - ⟪c' i z, y - z⟫_ℝ| ≤ L * ‖y - z‖ ^ 2 := fun i ↦ by
    have h2 := abs_sub_sub_inner_le_of_segment (g := c i) (g' := c' i) (v := c' i z)
      (C := L * ‖y - z‖) (fun w hw ↦ hc i w (hs.segment_subset hz hys hw)) fun w hw ↦
        (hL i w (hs.segment_subset hz hys hw) z hz).trans
          (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) hL0)
    calc _ ≤ _ := h2
      _ = _ := by ring
  calc l1Infeasibility E c y
      ≤ ∑ i, (|constraintViolation E c i z| + L * ‖y - z‖ ^ 2) := Finset.sum_le_sum fun i _ ↦
        (abs_constraintViolation_le_of_mem_linearizedSet hy i).trans (by gcongr; exact h1 i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, l1Infeasibility]
      ring

/-- A bound `t ≤ K t²` fails for arbitrarily small `t > 0`: the common part of the counterexamples
below. -/
private theorem exists_small_step (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧ t ≤ 1 ∧ K * t ^ 2 < t := by
  have h0 : 0 < |K| + 1 := by positivity
  have ht0 : 0 < 1 / (|K| + 1) := by positivity
  refine ⟨min δ (1 / (|K| + 1)), lt_min hδ ht0, min_le_left _ _, (min_le_right _ _).trans ?_, ?_⟩
  · rw [div_le_one h0]
    linarith [abs_nonneg K]
  · set t := min δ (1 / (|K| + 1)) with ht
    have h1 : 0 < t := lt_min hδ ht0
    have h2 : t * (|K| + 1) ≤ 1 := (le_div_iff₀ h0).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg t), mul_pos h1 h1]

/-- **[GKV, Lemma 3.3][GonzagaKarasVanti2004] is false as stated**: a step into the linearized set
can decrease the infeasibility to first order. For the constraint `y ≥ 0` on `ℝ` and `z = -1`, the
points `z + t`, `t ∈ [0, 1]`, lie in `L(z)` and `h (z + t) - h z = -t`. So there is no bound
`|h (z + d) - h z| ≤ K ‖d‖²` for `z`, `z + d` in the compact set `[-1, 1]`, not even for small `d`.
The upper bound, the part used in the convergence proof, holds:
`ConvexAnalysis.l1Infeasibility_le_add_mul_sq_of_mem_linearizedSet`. -/
theorem not_exists_abs_l1Infeasibility_sub_le :
    ¬∃ K : ℝ, ∃ δ > 0, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ d : ℝ, ‖d‖ ≤ δ → z + d ∈ Icc (-1 : ℝ) 1 →
      z + d ∈ linearizedSet (∅ : Set Unit) (fun _ y ↦ y) (fun _ _ ↦ 1) z →
      |l1Infeasibility (∅ : Set Unit) (fun _ (y : ℝ) ↦ y) (z + d) -
        l1Infeasibility (∅ : Set Unit) (fun _ (y : ℝ) ↦ y) z| ≤ K * ‖d‖ ^ 2 := by
  rintro ⟨K, δ, hδ, hK⟩
  have hin : ∀ y : ℝ, y ≤ 0 → l1Infeasibility (∅ : Set Unit) (fun _ (y : ℝ) ↦ y) y = -y :=
    fun y hy ↦ by simp [l1Infeasibility, constraintViolation, hy]
  obtain ⟨t, ht0, htδ, ht1, htK⟩ := exists_small_step K hδ
  have h1 := hK (-1) (by constructor <;> norm_num) t (by rwa [Real.norm_of_nonneg ht0.le])
    ⟨by linarith, by linarith⟩ ⟨by simp, fun i _ ↦ by simp [ht0.le]⟩
  rw [hin _ (by linarith), hin _ (by norm_num), Real.norm_of_nonneg ht0.le,
    show -(-1 + t) - -(-1 : ℝ) = -t by ring, abs_neg, abs_of_pos ht0] at h1
  linarith

/-- **[GKV, Lemma 4.6][GonzagaKarasVanti2004] is false as stated** as well: it claims
`|h (z + d) - h z| = h x O(‖d‖) + O(‖d‖²)` for `z + d` in the linearized set with the derivatives at
`x`, where `‖z - x‖ = O(h x)`. For the constraint `y ≥ 0` on `ℝ`, `z = x = -t` and `d = t` the left
side is `t` and the right side `O(t²)`, for arbitrarily small `t`. -/
theorem not_exists_abs_l1Infeasibility_sub_le_mul_add :
    ¬∃ K : ℝ, ∃ δ > 0, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ d : ℝ, ‖d‖ ≤ δ → x + d ∈ Icc (-1 : ℝ) 1 →
      x + d ∈ linearizedSet (∅ : Set Unit) (fun _ y ↦ y) (fun _ _ ↦ 1) x →
      |l1Infeasibility (∅ : Set Unit) (fun _ (y : ℝ) ↦ y) (x + d) -
        l1Infeasibility (∅ : Set Unit) (fun _ (y : ℝ) ↦ y) x| ≤
      K * (l1Infeasibility (∅ : Set Unit) (fun _ (y : ℝ) ↦ y) x * ‖d‖ + ‖d‖ ^ 2) := by
  rintro ⟨K, δ, hδ, hK⟩
  have hin : ∀ y : ℝ, y ≤ 0 → l1Infeasibility (∅ : Set Unit) (fun _ (y : ℝ) ↦ y) y = -y :=
    fun y hy ↦ by simp [l1Infeasibility, constraintViolation, hy]
  obtain ⟨t, ht0, htδ, ht1, htK⟩ := exists_small_step (2 * K) hδ
  have h1 := hK (-t) ⟨by linarith, by linarith⟩ t (by rwa [Real.norm_of_nonneg ht0.le])
    ⟨by linarith, by linarith⟩ ⟨by simp, fun i _ ↦ by simp [ht0.le]⟩
  rw [hin _ (by linarith), hin _ (by linarith), Real.norm_of_nonneg ht0.le,
    show -(-t + t) - -(-t) = -t by ring, abs_neg, abs_of_pos ht0] at h1
  linarith

/-- **A counterexample to [GKV, Lemma 3.3][GonzagaKarasVanti2004] for an arbitrary norm**: for a
measure of infeasibility `h = N(v)` with an *arbitrary* norm `N` of the vector `v` of violations, as
GKV allow, even the upper bound fails. On `ℝ²` with the constraints `y₀ ≥ 0`, `y₁ ≥ 0` take the norm
`N (a, b) = |a| + 2 |a - b|` (a seminorm that vanishes only at `0`) and `z = (-1, -1)`: the steps
`(t, 0)`, `t ∈ [0, 1]`, lie in the linearized set and increase `N` from `1` to `1 + t`, so there is
no bound with `K ‖d‖²` even for small `d`. For a monotone norm, as the `ℓ₁` norm, this cannot
happen. -/
theorem exists_norm_not_violation_le_add_sq :
    ∃ N : Seminorm ℝ (Fin 2 → ℝ), (∀ v, N v = 0 → v = 0) ∧
      let c : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y ↦ y i
      let c' : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun i _ ↦ EuclideanSpace.single i 1
      let z : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
      ¬∃ K : ℝ, ∃ δ > 0, ∀ d, ‖d‖ ≤ δ → z + d ∈ linearizedSet ∅ c c' z →
        N (fun i ↦ constraintViolation ∅ c i (z + d)) ≤
          N (fun i ↦ constraintViolation ∅ c i z) + K * ‖d‖ ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N : Seminorm ℝ (Fin 2 → ℝ), ∀ v, N v = |v 0| + 2 * |v 0 - v 1| := by
    refine ⟨Seminorm.of (fun v ↦ |v 0| + 2 * |v 0 - v 1|) (fun v w ↦ ?_) (fun a v ↦ ?_),
      fun _ ↦ rfl⟩
    · have h1 := abs_add_le (v 0) (w 0)
      have h2 := abs_add_le (v 0 - v 1) (w 0 - w 1)
      rw [show v 0 - v 1 + (w 0 - w 1) = v 0 + w 0 - (v 1 + w 1) by ring] at h2
      simp only [Pi.add_apply]
      linarith
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, Real.norm_eq_abs]
      ring
  refine ⟨N, fun v hv ↦ ?_, ?_⟩
  · rw [hN] at hv
    have h1 : v 0 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (v 0), abs_nonneg (v 0 - v 1)])
    have h2 : v 0 - v 1 = 0 :=
      abs_eq_zero.1 (by linarith [abs_nonneg (v 0), abs_nonneg (v 0 - v 1)])
    ext i
    fin_cases i
    · exact h1
    · simp only [Fin.mk_one, Pi.zero_apply]
      linarith
  · intro c c' z
    rintro ⟨K, δ, hδ, hK⟩
    obtain ⟨t, ht0, htδ, ht1, htK⟩ := exists_small_step K hδ
    have hn : ‖EuclideanSpace.single (0 : Fin 2) t‖ = t := by
      rw [PiLp.norm_single, Real.norm_of_nonneg ht0.le]
    have h1 := hK (EuclideanSpace.single 0 t) (by rwa [hn])
      ⟨by simp, fun i _ ↦ by
        fin_cases i <;> simp [c, c', z, EuclideanSpace.inner_single_left, ht0.le]⟩
    have h2 : min (-1 + t) 0 = -1 + t := min_eq_left (by linarith)
    rw [hn, hN, hN] at h1
    simp only [constraintViolation, c, z] at h1
    norm_num [h2] at h1
    rw [abs_of_nonpos (by linarith), abs_of_pos ht0] at h1
    linarith

end Infeasibility

/-! ### The trust-region optimality phase -/

section TrustRegion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **predicted reduction** `m(0) - m(d) = -(⟪g, d⟫ + ⟪B d, d⟫ / 2)` of the quadratic model
[GKV, (3.2)][GonzagaKarasVanti2004]. -/
noncomputable def predictedReduction (g : H) (B : H →L[ℝ] H) (d : H) : ℝ :=
  quadraticModel 0 g B 0 - quadraticModel 0 g B d

/-- The predicted reduction as a formula. -/
theorem predictedReduction_eq (g : H) (B : H →L[ℝ] H) (d : H) :
    predictedReduction g B d = -(⟪g, d⟫_ℝ + ⟪B d, d⟫_ℝ / 2) :=
  quadraticModel_zero_sub_quadraticModel d

/-- The lower bound `(ξ φ / 2) min (φ / β, ‖p‖, Δ)` for the predicted reduction of a trial step of
radius `Δ` [GKV, (3.8)][GonzagaKarasVanti2004], with the projected gradient direction `p` and the
descent rate `φ` along it. -/
noncomputable def generalizedCauchyDecrease (ξ β : ℝ) (g p : H) (Δ : ℝ) : ℝ :=
  ξ * projectedDescentRate g p / 2 * min (min (projectedDescentRate g p / β) ‖p‖) Δ

/-- **The generalized Cauchy point**: a step along the projected gradient direction `p` satisfies
the decrease condition with `ξ = 1`, for `‖B‖ ≤ β`. So trial steps as in
`ConvexAnalysis.IsTrustRegionFilterRun` exist for every radius. -/
theorem IsProjectedGradientStep.exists_generalizedCauchyDecrease_le {L : Set H} {g z p : H}
    (h : IsProjectedGradientStep L g z p) (hL : Convex ℝ L) (hz : z ∈ L) {B : H →L[ℝ] H} {β Δ : ℝ}
    (hβ : 0 < β) (hB : ‖B‖ ≤ β) (hΔ : 0 ≤ Δ) :
    ∃ d, ‖d‖ ≤ Δ ∧ z + d ∈ L ∧ generalizedCauchyDecrease 1 β g p Δ ≤ predictedReduction g B d := by
  rcases eq_or_ne p 0 with rfl | hp
  · refine ⟨0, by simpa using hΔ, by simpa using hz, ?_⟩
    simp [generalizedCauchyDecrease, projectedDescentRate, predictedReduction_eq]
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp
  set φ := projectedDescentRate g p with hφ
  have hφ0 : 0 < φ := hn.trans_le (h.norm_le_projectedDescentRate hL hz)
  have hgp : ⟪g, p⟫_ℝ = -(φ * ‖p‖) := by
    rw [hφ, projectedDescentRate, div_mul_cancel₀ _ hn.ne', neg_neg]
  set s := min (min (φ / β) ‖p‖) Δ with hs
  have hs0 : 0 ≤ s := le_min (le_min (div_pos hφ0 hβ).le hn.le) hΔ
  have hs1 : s * β ≤ φ := (le_div_iff₀ hβ).1 ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s / ‖p‖ ≤ 1 :=
    (div_le_one hn).2 ((min_le_left _ _).trans (min_le_right _ _))
  have hnd : ‖(s / ‖p‖) • p‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  refine ⟨(s / ‖p‖) • p, hnd.trans_le (min_le_right _ _), ?_, ?_⟩
  · have := hL.add_smul_sub_mem hz h.mem ⟨by positivity, hs2⟩
    rwa [add_sub_cancel_left] at this
  · have h1 := inner_apply_self_le_of_norm_le hB ((s / ‖p‖) • p)
    rw [hnd] at h1
    have h2 : ⟪g, (s / ‖p‖) • p⟫_ℝ = -(φ * s) := by
      rw [inner_smul_right, hgp]
      field_simp
    rw [predictedReduction_eq, h2, generalizedCauchyDecrease, ← hφ, ← hs]
    nlinarith [mul_le_mul_of_nonneg_left hs1 hs0]

variable {ι : Type*} [Fintype ι]

/-- A **run of the filter method with the trust-region optimality phase** of Gonzaga, Karas and
Vanti [GKV, Algorithms 2.1 and 3.2][GonzagaKarasVanti2004], for `min f` subject to `c i = 0`
(`i ∈ E`), `c i ≥ 0` (`i ∉ E`), with the `ℓ₁` measure of infeasibility. From the point `z k` of the
feasibility phase, trial steps `d k Δ` with the radii `Δ = r k / 2 ^ i`, `i = 0, 1, …`, into the
linearized set `L(z k)` are computed, each with at least the decrease `generalizedCauchyDecrease` of
the model with the matrix `B k`. A trial step is rejected if it is forbidden by the filter or if the
actual reduction is at most `η` times the predicted one; the step `i = j k` is accepted. The
feasibility phase is only required to succeed. Runs are infinite: the stopping rule of GKV is not
part of the predicate, and a run never reaches a feasible point where the method would have to stop
(`ConvexAnalysis.IsFilterRun`). -/
structure IsTrustRegionFilterRun (E : Set ι) (f : H → ℝ) (f' : H → H) (c : ι → H → ℝ)
    (c' : ι → H → H) (α : ℝ) (θ : ℝ → ℝ) (η ξ β Δmin : ℝ) (B : ℕ → H →L[ℝ] H) (x z p : ℕ → H)
    (r : ℕ → ℝ) (j : ℕ → ℕ) (d : ℕ → ℝ → H) : Prop
    extends IsFilterRun f (l1Infeasibility E c) α θ x z where
  /-- `p k` is the projected gradient direction at `z k`. -/
  projected : ∀ k, IsProjectedGradientStep (linearizedSet E c c' (z k)) (f' (z k)) (z k) (p k)
  /-- The initial radii are at least `Δmin`. -/
  radius_le : ∀ k, Δmin ≤ r k
  /-- The trial steps lie in the trust region. -/
  norm_step_le : ∀ k, ∀ i ≤ j k, ‖d k (r k / 2 ^ i)‖ ≤ r k / 2 ^ i
  /-- The trial points lie in the linearized set. -/
  step_mem : ∀ k, ∀ i ≤ j k, z k + d k (r k / 2 ^ i) ∈ linearizedSet E c c' (z k)
  /-- The trial steps decrease the model enough. -/
  step_decrease : ∀ k, ∀ i ≤ j k, generalizedCauchyDecrease ξ β (f' (z k)) (p k) (r k / 2 ^ i) ≤
    predictedReduction (f' (z k)) (B k) (d k (r k / 2 ^ i))
  /-- The trial steps before the last one are rejected. -/
  rejected : ∀ k, ∀ i < j k,
    IsFilterAcceptable (insert (filterShift α (f (x k), l1Infeasibility E c (x k)))
      (runFilter f (l1Infeasibility E c) α θ x k)) (f (z k + d k (r k / 2 ^ i)),
        l1Infeasibility E c (z k + d k (r k / 2 ^ i))) →
    f (z k) - f (z k + d k (r k / 2 ^ i)) ≤
      η * predictedReduction (f' (z k)) (B k) (d k (r k / 2 ^ i))
  /-- The last trial step gives the next iterate. -/
  succ_eq : ∀ k, x (k + 1) = z k + d k (r k / 2 ^ j k)
  /-- The last trial step achieves the fraction `η` of the predicted reduction. -/
  accepted : ∀ k, η * predictedReduction (f' (z k)) (B k) (d k (r k / 2 ^ j k)) ≤
    f (z k) - f (x (k + 1))

variable [CompleteSpace H] {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H}
  {α η ξ β Δmin L : ℝ} {θ : ℝ → ℝ} {B : ℕ → H →L[ℝ] H} {x z p : ℕ → H} {r : ℕ → ℝ} {j : ℕ → ℕ}
  {d : ℕ → ℝ → H} {X U : Set H} {a : H}

omit [Fintype ι] in
/-- The actual reduction differs from the predicted one by at most `(L + β / 2) ‖d‖²`, if `f'` is
`L`-Lipschitz on a convex set with `z` and `z + d` [GKV, Lemma 3.1][GonzagaKarasVanti2004]. -/
theorem predictedReduction_sub_le {s : Set H} (hs : Convex ℝ s)
    (hf : ∀ y ∈ s, HasGradientAt f (f' y) y)
    (hL : ∀ y ∈ s, ∀ w ∈ s, ‖f' y - f' w‖ ≤ L * ‖y - w‖) (hL0 : 0 ≤ L) {B : H →L[ℝ] H}
    (hB : ‖B‖ ≤ β) {z d : H} (hz : z ∈ s) (hzd : z + d ∈ s) :
    predictedReduction (f' z) B d - (L + β / 2) * ‖d‖ ^ 2 ≤ f z - f (z + d) := by
  have h1 := abs_sub_sub_inner_le_of_segment (g := f) (g' := f') (v := f' z)
    (C := L * ‖z + d - z‖) (fun w hw ↦ hf w (hs.segment_subset hz hzd hw)) fun w hw ↦
      (hL w (hs.segment_subset hz hzd hw) z hz).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) hL0)
  rw [add_sub_cancel_left] at h1
  have h2 := (abs_le.1 (abs_inner_apply_self_le_of_norm_le hB d)).1
  have h3 := (abs_le.1 h1).2
  rw [predictedReduction_eq]
  nlinarith

omit [CompleteSpace H] in
/-- A lower bound on the generalized Cauchy decrease, from a lower bound `δ` on `‖p‖`. -/
theorem IsProjectedGradientStep.le_generalizedCauchyDecrease {S : Set H} {g z p : H}
    (h : IsProjectedGradientStep S g z p) (hS : Convex ℝ S) (hz : z ∈ S) (hξ : 0 < ξ) (hβ : 0 < β)
    {δ Δ : ℝ} (hδ : 0 < δ) (hp : δ ≤ ‖p‖) (hΔ : 0 ≤ Δ) :
    ξ * δ / 2 * min (min (δ / β) δ) Δ ≤ generalizedCauchyDecrease ξ β g p Δ := by
  have h1 : δ ≤ projectedDescentRate g p := hp.trans (h.norm_le_projectedDescentRate hS hz)
  have h2 : 0 ≤ projectedDescentRate g p := hδ.le.trans h1
  unfold generalizedCauchyDecrease
  gcongr

omit [CompleteSpace H] [Fintype ι] in
/-- A trial step of small radius `ρ` achieves more than the fraction `η` of the predicted reduction
[GKV, Lemma 3.4][GonzagaKarasVanti2004]. -/
theorem mul_predictedReduction_lt {g v : H} {B : H →L[ℝ] H} {R e K ρ : ℝ} (hη1 : η < 1)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hv : ‖v‖ ≤ ρ) (hp : e * ρ ≤ predictedReduction g B v)
    (hR : predictedReduction g B v - K * ‖v‖ ^ 2 ≤ R) (hKρ : K * ρ < (1 - η) * e) :
    η * predictedReduction g B v < R := by
  have h1 := mul_le_mul_of_nonneg_left hp (sub_pos.2 hη1).le
  have h2 : K * ‖v‖ ^ 2 ≤ K * ρ ^ 2 := by gcongr
  have h3 := mul_lt_mul_of_pos_right hKρ hρ
  have h4 : K * ρ ^ 2 = K * ρ * ρ := by ring
  have h5 : (1 - η) * (e * ρ) = (1 - η) * e * ρ := by ring
  linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] in
/-- If a trial point `y` with `f y < f (x k) - α h (x k)` and `h y ≤ (1 - α) h (x k) + K ρ²` is
forbidden, a permanent filter pair forbids it, and `α H ≤ K ρ²` for the filter slack `H`
[GKV, proof of Lemma 3.5][GonzagaKarasVanti2004]. -/
theorem mul_filterSlack_le_of_not_isFilterAcceptable {f h : H → ℝ} {x : ℕ → H} {k : ℕ} {y : H}
    {K ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h0 : 0 ≤ h (x k))
    (hS : h (x k) ≤ filterSlack (runFilter f h α θ x k) (f (x k)))
    (hy : ¬IsFilterAcceptable (insert (filterShift α (f (x k), h (x k))) (runFilter f h α θ x k))
      (f y, h y)) (hfy : f y < f (x k) - α * h (x k))
    (hhy : h y ≤ (1 - α) * h (x k) + K * ρ ^ 2) :
    α * filterSlack (runFilter f h α θ x k) (f (x k)) ≤ K * ρ ^ 2 := by
  unfold IsFilterAcceptable at hy
  push Not at hy
  obtain ⟨w, hw, hwle⟩ := hy
  obtain ⟨hw1, hw2⟩ := Prod.le_def.1 hwle
  simp only at hw1 hw2
  rcases hw with rfl | hw
  · exact absurd hw1 (not_le.2 hfy)
  have h1 := ((le_filterSlack_iff (finite_runFilter k)).1
    (le_refl (filterSlack (runFilter f h α θ x k) (f (x k))))).2 w hw
      (by linarith [mul_nonneg hα0.le h0])
  have h2 := mul_le_mul_of_nonneg_left hS (sub_pos.2 hα1).le
  linarith

/-- **Efficiency of the trust-region optimality phase** [GKV, Lemma 3.5][GonzagaKarasVanti2004]:
near a feasible point `a` that satisfies MFCQ and is not a KKT point, the optimality phase satisfies
the conditions (H6) and (H7) of GKV: `f (z k) - f (x (k + 1))` is at least `M √H`, with the filter
slack `H`, and at least `M ‖x (k + 1) - z k‖`. The gradients of `f` and the `c i` are `L`-Lipschitz
on an open set `U` with `X ⊆ U`, where `X` is bounded and contains all `x k` and `z k`. -/
theorem IsTrustRegionFilterRun.exists_forall_le_sub
    (hr : IsTrustRegionFilterRun E f f' c c' α θ η ξ β Δmin B x z p r j d)
    (hα0 : 0 < α) (hα1 : α < 1) (hθ0 : θ 0 ≤ 0)
    (hη0 : 0 < η) (hη1 : η < 1) (hξ : 0 < ξ) (hβ : 0 < β) (hΔ : 0 < Δmin) (hB : ∀ k, ‖B k‖ ≤ β)
    (hX : Bornology.IsBounded X) (hU : IsOpen U) (hXU : X ⊆ U)
    (hf : ∀ y ∈ U, HasGradientAt f (f' y) y) (hc : ∀ i, ∀ y ∈ U, HasGradientAt (c i) (c' i y) y)
    (hfL : ∀ y ∈ U, ∀ w ∈ U, ‖f' y - f' w‖ ≤ L * ‖y - w‖)
    (hcL : ∀ i, ∀ y ∈ U, ∀ w ∈ U, ‖c' i y - c' i w‖ ≤ L * ‖y - w‖)
    {K : NNReal} (hK : LipschitzOnWith K f X)
    (hx : ∀ k, x k ∈ X) (hz : ∀ k, z k ∈ X) {C : ℝ}
    (H5 : ∀ k, dist (z k) (x k) ≤ C * l1Infeasibility E c (x k))
    (haX : a ∈ X) (ha : a ∈ feasibleSet E c) (hM : MFCQAt E c a)
    (hKKT : ¬∃ lam, IsKKTPoint E f c a lam) :
    ∃ M > 0, ∃ V ∈ 𝓝 a, ∀ k, x k ∈ V →
      M * √(filterSlack (runFilter f (l1Infeasibility E c) α θ x k) (f (x k))) ≤
        f (z k) - f (x (k + 1)) ∧
      M * dist (x (k + 1)) (z k) ≤ f (z k) - f (x (k + 1)) := by
  wlog hL0 : 0 ≤ L generalizing L
  · exact this (L := 0)
      (fun y hy w hw ↦ (hfL y hy w hw).trans (by
        nlinarith [norm_nonneg (y - w), not_le.1 hL0]))
      (fun i y hy w hw ↦ (hcL i y hy w hw).trans (by
        nlinarith [norm_nonneg (y - w), not_le.1 hL0])) le_rfl
  have haU := hXU haX
  have hcont : ∀ g : H → H, (∀ y ∈ U, ∀ w ∈ U, ‖g y - g w‖ ≤ L * ‖y - w‖) → ContinuousAt g a := by
    intro g hg
    have h1 : LipschitzOnWith (Real.toNNReal L) g U := LipschitzOnWith.of_dist_le_mul
      fun y hy w hw ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]
        exact hg y hy w hw
    exact h1.continuousOn.continuousAt (hU.mem_nhds haU)
  obtain ⟨δ, hδ, hδ'⟩ := hM.exists_forall_le_norm_projectedGradientStep ha hKKT (hf a haU)
    (fun i ↦ hc i a haU) (hcont _ hfL) fun i ↦ hcont _ (hcL i)
  obtain ⟨σ, hσ, hσU⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds haU) hδ')
  set h := l1Infeasibility E c with hh
  have h0 : ∀ y, 0 ≤ h y := fun y ↦ l1Infeasibility_nonneg
  have hha : h a = 0 := l1Infeasibility_eq_zero_iff.2 ha
  have hhc : ContinuousAt h a := by
    exact continuousAt_l1Infeasibility fun i ↦
      (hasGradientAt_iff_hasFDerivAt.1 (hc i a haU)).continuousAt
  -- the constants
  set e : ℝ := ξ * δ / 2 with he
  have he0 : 0 < e := by positivity
  set Δ₁ : ℝ := min (δ / β) δ with hΔ₁
  have hΔ₁0 : 0 < Δ₁ := lt_min (by positivity) hδ
  set K₁ : ℝ := L + β / 2 with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set K₂ : ℝ := Fintype.card ι * L with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hη' : 0 < 1 - η := sub_pos.2 hη1
  set Δ₂ : ℝ := min (min Δ₁ (σ / 2)) ((1 - η) * e / (K₁ + 1)) with hΔ₂
  have hΔ₂0 : 0 < Δ₂ := lt_min (lt_min hΔ₁0 (half_pos hσ)) (by positivity)
  have hΔ₂1 : Δ₂ ≤ Δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hΔ₂2 : Δ₂ ≤ σ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hΔ₂3 : Δ₂ * (K₁ + 1) ≤ (1 - η) * e := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set m : ℝ := min (Δ₂ / 2) (min Δmin (√(α / (K₂ + 1)) / 2)) with hm
  have hm0 : 0 < m := lt_min (half_pos hΔ₂0) (lt_min hΔ (by positivity))
  have hm1 : 2 * m ≤ Δ₂ := by linarith [min_le_left (Δ₂ / 2) (min Δmin (√(α / (K₂ + 1)) / 2))]
  have hm2 : m ≤ Δmin := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : 2 * m ≤ √(α / (K₂ + 1)) := by
    linarith [(min_le_right (Δ₂ / 2) (min Δmin (√(α / (K₂ + 1)) / 2))).trans (min_le_right _ _)]
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set N : ℝ := K * C' with hN
  have hN0 : 0 ≤ N := mul_nonneg K.2 hC'0
  set q : ℝ := min 1 (η * e * m / (N + α)) with hq
  have hq0 : 0 < q := lt_min one_pos (by positivity)
  have hq1 : q * (N + α) ≤ η * e * m := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set D : ℝ := diam X + 1 with hD
  have hD0 : 0 < D := by have := diam_nonneg (s := X); positivity
  -- the trial steps of small radius
  have hpred : ∀ k, z k ∈ ball a σ → ∀ i ≤ j k,
      e * min Δ₁ (r k / 2 ^ i) ≤ predictedReduction (f' (z k)) (B k) (d k (r k / 2 ^ i)) :=
    fun k hk i hi ↦ by
      have h1 : 0 ≤ r k / 2 ^ i := div_nonneg (hΔ.le.trans (hr.radius_le k)) (by positivity)
      exact ((hr.projected k).le_generalizedCauchyDecrease convex_linearizedSet
        self_mem_linearizedSet hξ hβ hδ ((hσU hk).2 _ (hr.projected k)) h1).trans
          (hr.step_decrease k i hi)
  -- the neighborhood
  have hV1 : ∀ᶠ y in 𝓝 a, h y < q ^ 2 :=
    hhc.eventually (gt_mem_nhds (by rw [hha]; positivity))
  have hV2 : ∀ᶠ y in 𝓝 a, C' * h y < σ / 4 :=
    (hhc.tendsto.const_mul C').eventually (gt_mem_nhds (by rw [hha, mul_zero]; positivity))
  refine ⟨min (η * e * m) (min (η * e) (η * e * Δ₁ / D)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    {y | h y < q ^ 2 ∧ C' * h y < σ / 4 ∧ y ∈ ball a (σ / 4)},
    hV1.and (hV2.and (ball_mem_nhds a (by positivity))), fun k hk ↦ ?_⟩
  obtain ⟨hk1, hk2, hk3⟩ := hk
  have hq2 : √(h (x k)) < q := by
    rw [Real.sqrt_lt' hq0]
    exact hk1
  have hk4 : h (x k) ≤ 1 :=
    hk1.le.trans (pow_le_one₀ hq0.le (min_le_left _ _))
  set S := filterSlack (runFilter f h α θ x k) (f (x k)) with hS
  have hS0 : 0 < S := hr.toIsFilterRun.filterSlack_pos hα1 h0 hθ0 k _
  have hS1 : S ≤ 1 := filterSlack_le_one (finite_runFilter k)
  have hhS : h (x k) ≤ S := hr.toIsFilterRun.infeasibility_le_filterSlack hk4
  have hs0 : 0 < √S := Real.sqrt_pos.2 hS0
  have hs1 : √S ≤ 1 := Real.sqrt_le_one.2 hS1
  have hzx : dist (z k) (x k) ≤ C' * h (x k) :=
    (H5 k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 _))
  have hzb : dist (z k) a < σ / 2 := by
    have := dist_triangle (z k) (x k) a
    rw [mem_ball] at hk3
    linarith
  have hzσ : z k ∈ ball a σ := by rw [mem_ball]; linarith
  have hzh : h (z k) ≤ (1 - α) * h (x k) := by
    by_cases h1 : h (x k) = 0
    · rw [hr.feasibility_eq k h1, h1, mul_zero]
    · exact (hr.feasibility_lt k h1).le
  have hzf : f (z k) ≤ f (x k) + N * h (x k) := by
    have h1 : |f (z k) - f (x k)| ≤ K * dist (z k) (x k) := by
      simpa [Real.dist_eq] using hK.dist_le_mul _ (hz k) _ (hx k)
    have h2 := mul_le_mul_of_nonneg_left hzx K.2
    rw [← mul_assoc] at h2
    have h3 : (K : ℝ) * dist (z k) (x k) ≤ N * h (x k) := h2
    linarith [(abs_le.1 h1).2]
  -- `(N + α) h (x k) < η e m √S`
  have hNα : (N + α) * h (x k) < η * e * m * √S := by
    calc (N + α) * h (x k) = (N + α) * (√(h (x k)) * √(h (x k))) := by
          rw [Real.mul_self_sqrt (h0 _)]
      _ ≤ (N + α) * (√(h (x k)) * √S) := by gcongr
      _ < (N + α) * (q * √S) := by gcongr
      _ = q * (N + α) * √S := by ring
      _ ≤ η * e * m * √S := by gcongr
  -- no radius below `m √S` is reached
  have hrad : ∀ i ≤ j k, m * √S ≤ r k / 2 ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [pow_zero, div_one]
      calc m * √S ≤ m * 1 := by gcongr
        _ ≤ r k := by linarith [hr.radius_le k]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : r k / 2 ^ (i + 1) = r k / 2 ^ i / 2 := by rw [pow_succ, div_div]
      rw [h2, le_div_iff₀ two_pos]
      set ρ := r k / 2 ^ i with hρ
      have hρ0 : 0 < ρ := (mul_pos hm0 hs0).trans_le h1
      by_cases h3 : 2 * m ≤ ρ
      · have := mul_le_mul_of_nonneg_left hs1 hm0.le
        linarith
      rw [not_le] at h3
      have hρ2 : ρ ≤ Δ₂ := h3.le.trans hm1
      set v := d k ρ with hv
      have hvn : ‖v‖ ≤ ρ := hr.norm_step_le k i (by omega)
      have hvp : e * ρ ≤ predictedReduction (f' (z k)) (B k) v := by
        have := hpred k hzσ i (by omega)
        rwa [min_eq_right (hρ2.trans hΔ₂1)] at this
      have hzv : z k + v ∈ ball a σ := by
        rw [mem_ball, dist_eq_norm]
        have h4 : z k + v - a = (z k - a) + v := by abel
        rw [h4]
        rw [dist_eq_norm] at hzb
        linarith [norm_add_le (z k - a) v]
      have hred := predictedReduction_sub_le (f := f) (f' := f') (convex_ball a σ)
        (fun y hy ↦ hf y (hσU hy).1)
        (fun y hy w hw ↦ hfL y (hσU hy).1 w (hσU hw).1) hL0 (hB k) hzσ hzv
      rw [← hK₁] at hred
      -- the reduction is sufficient, so the step was forbidden
      have h4 : K₁ * ρ < (1 - η) * e := by
        have := mul_le_mul_of_nonneg_right hρ2 (add_pos hK₁0 one_pos).le
        linarith
      have hsuff := mul_predictedReduction_lt hη1 hK₁0.le hρ0 hvn hvp hred h4
      have hforb := mt (hr.rejected k i (by omega)) (not_le.2 hsuff)
      have hfv : f (z k + v) < f (x k) - α * h (x k) := by
        have h5 := mul_le_mul_of_nonneg_left hvp hη0.le
        have h6 := mul_le_mul_of_nonneg_left h1 (mul_pos hη0 he0).le
        linarith
      have h5 := l1Infeasibility_le_add_mul_sq_of_mem_linearizedSet (convex_ball a σ)
        (fun i y hy ↦ hc i y (hσU hy).1)
        (fun i y hy w hw ↦ hcL i y (hσU hy).1 w (hσU hw).1) hL0 hzσ hzv
        (hr.step_mem k i (by omega))
      rw [add_sub_cancel_left, ← hK₂, ← hh] at h5
      have hv2 : K₂ * ‖v‖ ^ 2 ≤ K₂ * ρ ^ 2 := by gcongr
      have h6 : α * S ≤ K₂ * ρ ^ 2 :=
        mul_filterSlack_le_of_not_isFilterAcceptable hα0 hα1 (h0 _) hhS hforb hfv (by linarith)
      have h7 : √(α / (K₂ + 1)) * √S ≤ ρ := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_iff.2 ⟨hρ0.le, ?_⟩
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith [sq_nonneg ρ]
      calc m * √S * 2 = 2 * m * √S := by ring
        _ ≤ √(α / (K₂ + 1)) * √S := by gcongr
        _ ≤ ρ := h7
  set ρ := r k / 2 ^ j k with hρ
  have h1 := hrad (j k) le_rfl
  have hred : η * (e * min Δ₁ ρ) ≤ f (z k) - f (x (k + 1)) :=
    (mul_le_mul_of_nonneg_left (hpred k hzσ (j k) le_rfl) hη0.le).trans (hr.accepted k)
  have hρ0 : 0 < ρ := (mul_pos hm0 hs0).trans_le h1
  constructor
  · refine le_trans ?_ hred
    have h2 : m * √S ≤ min Δ₁ ρ := by
      refine le_min ?_ h1
      calc m * √S ≤ m * 1 := by gcongr
        _ ≤ Δ₁ := by linarith
    calc _ ≤ η * e * m * √S := by gcongr; exact min_le_left _ _
      _ = η * (e * (m * √S)) := by ring
      _ ≤ _ := by gcongr
  · refine le_trans ?_ hred
    have h2 : dist (x (k + 1)) (z k) ≤ ρ := by
      rw [hr.succ_eq k, dist_eq_norm, add_sub_cancel_left]
      exact hr.norm_step_le k (j k) le_rfl
    have h3 : dist (x (k + 1)) (z k) ≤ D :=
      (dist_le_diam_of_mem hX (hx _) (hz _)).trans (by linarith)
    rcases le_total ρ Δ₁ with h4 | h4
    · rw [min_eq_right h4]
      calc _ ≤ η * e * dist (x (k + 1)) (z k) := by
            gcongr
            exact (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ η * e * ρ := by gcongr
        _ = _ := by ring
    · rw [min_eq_left h4]
      calc _ ≤ η * e * Δ₁ / D * dist (x (k + 1)) (z k) := by
            gcongr
            exact (min_le_right _ _).trans (min_le_right _ _)
        _ ≤ η * e * Δ₁ / D * D := by gcongr
        _ = _ := by field_simp

section Convergence

variable (hr : IsTrustRegionFilterRun E f f' c c' α θ η ξ β Δmin B x z p r j d)
  (hα0 : 0 < α) (hα1 : α < 1) (hθ : ∀ t, 0 ≤ t → 0 ≤ θ t)
  (hθo : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → θ t ≤ ε * √t)
  (hη0 : 0 < η) (hη1 : η < 1) (hξ : 0 < ξ) (hβ : 0 < β) (hΔ : 0 < Δmin) (hB : ∀ k, ‖B k‖ ≤ β)
  (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U)
  (hf : ∀ y ∈ U, HasGradientAt f (f' y) y) (hc : ∀ i, ∀ y ∈ U, HasGradientAt (c i) (c' i y) y)
  (hfL : ∀ y ∈ U, ∀ w ∈ U, ‖f' y - f' w‖ ≤ L * ‖y - w‖)
  (hcL : ∀ i, ∀ y ∈ U, ∀ w ∈ U, ‖c' i y - c' i w‖ ≤ L * ‖y - w‖)
  (hx : ∀ k, x k ∈ X) (hz : ∀ k, z k ∈ X) {C : ℝ}
  (H5 : ∀ k, dist (z k) (x k) ≤ C * l1Infeasibility E c (x k))

include hX hU hXU hf hfL in
omit [Fintype ι] in
/-- `f` is Lipschitz on `X`, under the hypotheses of the convergence theorems. -/
private theorem exists_lipschitzOnWith_objective : ∃ K, LipschitzOnWith K f X := by
  refine exists_lipschitzOnWith_of_isCompact_of_hasGradientAt hX hU hXU hf ?_
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun y hy w hw ↦ ?_).continuousOn
  rw [dist_eq_norm, dist_eq_norm]
  exact (hfL y hy w hw).trans (by gcongr; exact Real.le_coe_toNNReal L)

include hXU hc in
/-- The measure of infeasibility is continuous on `X`. -/
private theorem continuousOn_infeasibility : ContinuousOn (l1Infeasibility E c) X := by
  intro y hy
  exact (continuousAt_l1Infeasibility fun i ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hc i y (hXU hy))).continuousAt).continuousWithinAt

include hr hα0 hα1 hθ hθo hη0 hη1 hξ hβ hΔ hB hX hU hXU hf hc hfL hcL hx hz H5

/-- **Global convergence of the filter method with trust-region steps, first form**
[GKV, Theorem 2.7 with Lemma 3.5][GonzagaKarasVanti2004]: some cluster point of the iterates is a
KKT point. Let all `x k`, `z k` lie in a compact set `X`, let `f` and the `c i` have `L`-Lipschitz
gradients on an open set `U ⊇ X`, let `‖B k‖ ≤ β`, let the feasibility phase satisfy
`‖z k - x k‖ ≤ C h (x k)` (H5), and let every feasible cluster point satisfy MFCQ. The margin
`θ = 0` (Algorithm 2.1) is allowed. That the feasibility phase succeeds in every iteration is part
of the hypothesis on the run. -/
theorem IsTrustRegionFilterRun.exists_mapClusterPt_isKKTPoint
    (hM : ∀ a ∈ X, MapClusterPt a atTop x → a ∈ feasibleSet E c → MFCQAt E c a) :
    ∃ a ∈ X, MapClusterPt a atTop x ∧ ∃ lam, IsKKTPoint E f c a lam := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_objective hX hU hXU hf hfL
  have hh := continuousOn_infeasibility (E := E) hXU hc
  obtain ⟨a, haX, hac, -, h1⟩ := hr.toIsFilterRun.exists_mapClusterPt_mem
    (S := {a | ∃ lam, IsKKTPoint E f c a lam}) hα0 hα1 (fun _ ↦ l1Infeasibility_nonneg) hθ hθo hX
    hK.continuousOn hh hx fun a haX hac ha haS ↦ by
      obtain ⟨M, hM0, V, hV, hMV⟩ := hr.toIsFilterRun.exists_forall_le_sub
        (fun _ ↦ l1Infeasibility_nonneg) hh hx hz hK H5 haX ha
        (hr.exists_forall_le_sub hα0 hα1 (nonpos_of_forall_le_mul_sqrt hθo) hη0 hη1 hξ hβ hΔ hB
          hX.isBounded hU hXU hf hc hfL hcL hK hx hz H5 haX (l1Infeasibility_eq_zero_iff.1 ha)
          (hM a haX hac (l1Infeasibility_eq_zero_iff.1 ha)) haS)
      exact ⟨M, hM0, V, hV, fun k hk ↦ (hMV k hk).1⟩
  exact ⟨a, haX, hac, h1⟩

/-- **Global convergence of the filter method with trust-region steps, second form**
[GKV, Theorem 4.5 with Lemma 3.5][GonzagaKarasVanti2004]: under the hypotheses of
`ConvexAnalysis.IsTrustRegionFilterRun.exists_mapClusterPt_isKKTPoint` and with a margin `θ` that is
bounded below by positive numbers away from `0`, as `θ t = min (t ^ 2) ε`
(`ConvexAnalysis.min_sq_margin`), **every** cluster point `a` of the iterates that satisfies MFCQ,
if it is feasible, is a KKT point. MFCQ is needed only at `a`, not at the other cluster points. -/
theorem IsTrustRegionFilterRun.exists_isKKTPoint_of_mapClusterPt
    (hθpos : ∀ s > 0, ∃ δ > 0, ∀ t ≥ s, δ ≤ θ t) (hac : MapClusterPt a atTop x)
    (hM : a ∈ feasibleSet E c → MFCQAt E c a) :
    ∃ lam, IsKKTPoint E f c a lam := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_objective hX hU hXU hf hfL
  have hh := continuousOn_infeasibility (E := E) hXU hc
  have haX : a ∈ X := hX.isClosed.mem_of_mapClusterPt hac (Eventually.of_forall hx)
  exact (hr.toIsFilterRun.mem_of_mapClusterPt (S := {a | ∃ lam, IsKKTPoint E f c a lam}) hα0 hα1
    (fun _ ↦ l1Infeasibility_nonneg) hθ hθo hθpos hX.isBounded hK hh hx hz H5
    (fun ha haS ↦ hr.exists_forall_le_sub hα0 hα1 (nonpos_of_forall_le_mul_sqrt hθo) hη0 hη1 hξ hβ
      hΔ hB hX.isBounded hU hXU hf hc hfL hcL hK hx hz H5 haX (l1Infeasibility_eq_zero_iff.1 ha)
      (hM (l1Infeasibility_eq_zero_iff.1 ha)) haS) haX hac).2

end Convergence

/-- **The inner loop of the optimality phase terminates**: if the projected gradient direction `p`
at `z` is not `0`, then all trial steps with small radii are acceptable to a finite filter `G` and
achieve the fraction `η < 1` of the predicted reduction. The hypothesis `hG` says that every pair of
`G` has an infeasibility above `h z` or an objective value at least `f z`. It holds in every
iteration of a run (`ConvexAnalysis.IsFilterRun.forall_mem_insert_runFilter_le_or_lt`): for an
acceptable `z`, and also for a feasible iterate `x k = z k`, which its own temporary pair
`(f (x k), 0)` dominates. GKV derive the termination from `z k ∉ F̄ k`, which is not true in the
second case. -/
theorem IsProjectedGradientStep.exists_forall_acceptable {z p : H} {B : H →L[ℝ] H}
    (h : IsProjectedGradientStep (linearizedSet E c c' z) (f' z) z p) (hp : p ≠ 0)
    {G : Set (ℝ × ℝ)} (hGf : G.Finite)
    (hG : ∀ q ∈ G, f z ≤ q.1 ∨ l1Infeasibility E c z < q.2) (hη0 : 0 < η) (hη1 : η < 1)
    (hξ : 0 < ξ) (hβ : 0 < β) (hf : HasGradientAt f (f' z) z)
    (hc : ∀ i, ContinuousAt (c i) z) :
    ∃ ε > 0, ∀ Δ, 0 < Δ → Δ ≤ ε → ∀ d : H, ‖d‖ ≤ Δ →
      generalizedCauchyDecrease ξ β (f' z) p Δ ≤ predictedReduction (f' z) B d →
      IsFilterAcceptable G (f (z + d), l1Infeasibility E c (z + d)) ∧
        η * predictedReduction (f' z) B d < f z - f (z + d) := by
  have hδ : 0 < ‖p‖ := norm_pos_iff.2 hp
  set e : ℝ := ξ * ‖p‖ / 2 with he
  have he0 : 0 < e := by positivity
  set κ : ℝ := (1 - η) * e / 4 with hκ
  have hκ0 : 0 < κ := by have := sub_pos.2 hη1; positivity
  have h1 : ∀ᶠ y in 𝓝 z, |f y - f z - ⟪f' z, y - z⟫_ℝ| ≤ κ * ‖y - z‖ :=
    ((hasGradientAt_iff_isLittleO.1 hf).def hκ0).mono fun y hy ↦ by simpa using hy
  have hhc : ContinuousAt (l1Infeasibility E c) z := continuousAt_l1Infeasibility hc
  have h2 : ∀ᶠ y in 𝓝 z, ∀ q ∈ G, l1Infeasibility E c z < q.2 → l1Infeasibility E c y < q.2 := by
    refine (eventually_all_finite hGf).2 fun q _ ↦ ?_
    by_cases hq : l1Infeasibility E c z < q.2
    · exact (hhc.eventually (gt_mem_nhds hq)).mono fun y hy _ ↦ hy
    · exact Eventually.of_forall fun y h ↦ absurd h hq
  obtain ⟨σ, hσ, hσ'⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  set ε : ℝ := min (min (min (‖p‖ / β) ‖p‖) (σ / 2)) (κ / (‖B‖ + 1)) with hε
  have hε0 : 0 < ε :=
    lt_min (lt_min (lt_min (by positivity) hδ) (by positivity)) (by positivity)
  refine ⟨ε, hε0, fun Δ hΔ0 hΔ d hd hdec ↦ ?_⟩
  have h3 : Δ ≤ min (‖p‖ / β) ‖p‖ := hΔ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h4 : Δ ≤ σ / 2 := hΔ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h5 : Δ * (‖B‖ + 1) ≤ κ := (le_div_iff₀ (by positivity)).1 (hΔ.trans (min_le_right _ _))
  have h6 := h.le_generalizedCauchyDecrease convex_linearizedSet self_mem_linearizedSet hξ hβ hδ
    le_rfl hΔ0.le
  rw [min_eq_right h3, ← he] at h6
  obtain ⟨h7, h8⟩ := hσ' (y := z + d) (by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
  rw [add_sub_cancel_left] at h7
  have h9 := (abs_le.1 (abs_inner_apply_self_le_of_norm_le (le_refl ‖B‖) d)).1
  have h10 := (abs_le.1 h7).2
  have h11 := h6.trans hdec
  have h12 : ‖B‖ * ‖d‖ ^ 2 ≤ κ * Δ := by
    calc ‖B‖ * ‖d‖ ^ 2 ≤ ‖B‖ * Δ ^ 2 := by gcongr
      _ ≤ Δ * (‖B‖ + 1) * Δ := by nlinarith
      _ ≤ κ * Δ := by gcongr
  have h13 : κ * ‖d‖ ≤ κ * Δ := by gcongr
  have h14 : (1 - η) * (e * Δ) ≤ (1 - η) * predictedReduction (f' z) B d :=
    mul_le_mul_of_nonneg_left h11 (sub_pos.2 hη1).le
  have h15 : (1 - η) * (e * Δ) = 4 * (κ * Δ) := by rw [hκ]; ring
  have h16 := mul_pos hκ0 hΔ0
  have hred : η * predictedReduction (f' z) B d < f z - f (z + d) := by
    have h17 := predictedReduction_eq (f' z) B d
    linarith
  refine ⟨fun q hq hle ↦ ?_, hred⟩
  obtain ⟨h17, h18⟩ := Prod.le_def.1 hle
  simp only at h17 h18
  rcases hG q hq with h19 | h19
  · have h20 := mul_pos hη0 ((mul_pos he0 hΔ0).trans_le h11)
    linarith
  · exact absurd h18 (not_le.2 (h8 q hq h19))

/-- **One optimality phase**: let `z` be the result of the feasibility phase from `x`, that is
`z = x` for a feasible `x` acceptable to the filter `F`, or a point acceptable to `F` with the
temporary pair of `x`. If the projected gradient direction `p` at `z` is not `0`, then for every
initial radius `r > 0` there are trial steps for the radii `r / 2 ^ i`, `i ≤ j`, of which the last
one is accepted, also with the strict test of GKV, and the earlier ones are rejected. These are the
conditions of `ConvexAnalysis.IsTrustRegionFilterRun` on one iteration. For `p = 0` this may fail
with the strict test (`ConvexAnalysis.not_mul_predictedReduction_lt_of_mem_linearizedSet`). -/
theorem IsProjectedGradientStep.exists_optimalityPhase {x z p : H} {B : H →L[ℝ] H}
    {F : Set (ℝ × ℝ)} {r : ℝ}
    (h : IsProjectedGradientStep (linearizedSet E c c' z) (f' z) z p) (hp : p ≠ 0) (hF : F.Finite)
    (hz : (l1Infeasibility E c x = 0 ∧ z = x ∧ IsFilterAcceptable F (f x, l1Infeasibility E c x)) ∨
      IsFilterAcceptable (insert (filterShift α (f x, l1Infeasibility E c x)) F)
        (f z, l1Infeasibility E c z))
    (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hβ : 0 < β) (hB : ‖B‖ ≤ β)
    (hr : 0 < r) (hf : HasGradientAt f (f' z) z) (hc : ∀ i, ContinuousAt (c i) z) :
    ∃ (j : ℕ) (d : ℝ → H),
      (∀ i ≤ j, ‖d (r / 2 ^ i)‖ ≤ r / 2 ^ i ∧ z + d (r / 2 ^ i) ∈ linearizedSet E c c' z ∧
        generalizedCauchyDecrease ξ β (f' z) p (r / 2 ^ i) ≤
          predictedReduction (f' z) B (d (r / 2 ^ i))) ∧
      (∀ i < j, IsFilterAcceptable (insert (filterShift α (f x, l1Infeasibility E c x)) F)
          (f (z + d (r / 2 ^ i)), l1Infeasibility E c (z + d (r / 2 ^ i))) →
        f z - f (z + d (r / 2 ^ i)) ≤ η * predictedReduction (f' z) B (d (r / 2 ^ i))) ∧
      IsFilterAcceptable (insert (filterShift α (f x, l1Infeasibility E c x)) F)
        (f (z + d (r / 2 ^ j)), l1Infeasibility E c (z + d (r / 2 ^ j))) ∧
      η * predictedReduction (f' z) B (d (r / 2 ^ j)) < f z - f (z + d (r / 2 ^ j)) := by
  classical
  set G := insert (filterShift α (f x, l1Infeasibility E c x)) F with hGdef
  have hG : ∀ q ∈ G, f z ≤ q.1 ∨ l1Infeasibility E c z < q.2 :=
    forall_mem_insert_filterShift_le_or_lt hz
  have hstep : ∀ Δ : ℝ, ∃ d : H, 0 ≤ Δ → ‖d‖ ≤ Δ ∧ z + d ∈ linearizedSet E c c' z ∧
      generalizedCauchyDecrease ξ β (f' z) p Δ ≤ predictedReduction (f' z) B d := fun Δ ↦ by
    by_cases hΔ : 0 ≤ Δ
    · obtain ⟨d, h1, h2, h3⟩ := h.exists_generalizedCauchyDecrease_le convex_linearizedSet
        self_mem_linearizedSet hβ hB hΔ
      refine ⟨d, fun _ ↦ ⟨h1, h2, le_trans ?_ h3⟩⟩
      have h4 : 0 ≤ projectedDescentRate (f' z) p := (norm_nonneg _).trans
        (h.norm_le_projectedDescentRate convex_linearizedSet self_mem_linearizedSet)
      unfold generalizedCauchyDecrease
      gcongr
    · exact ⟨0, fun h1 ↦ absurd h1 hΔ⟩
  choose d hd using hstep
  have hrad : ∀ i : ℕ, 0 < r / 2 ^ i := fun i ↦ by positivity
  obtain ⟨ε, hε, hεd⟩ := h.exists_forall_acceptable hp (B := B) (hF.insert _) hG hη0 hη1 hξ0
    hβ hf hc
  have hex : ∃ i : ℕ, IsFilterAcceptable G
      (f (z + d (r / 2 ^ i)), l1Infeasibility E c (z + d (r / 2 ^ i))) ∧
      η * predictedReduction (f' z) B (d (r / 2 ^ i)) < f z - f (z + d (r / 2 ^ i)) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) (one_half_lt_one (α := ℝ))
    have h1 : r / 2 ^ n ≤ ε := by
      have h2 := (lt_div_iff₀ hr).1 hn
      rw [one_div, inv_pow] at h2
      rw [div_eq_inv_mul]
      exact h2.le
    have h2 := hd (r / 2 ^ n) (hrad n).le
    exact ⟨n, hεd _ (hrad n) h1 _ h2.1 h2.2.2⟩
  refine ⟨Nat.find hex, d, fun i _ ↦ hd _ (hrad i).le, fun i hi hacc ↦ ?_, Nat.find_spec hex⟩
  exact not_lt.1 fun h1 ↦ Nat.find_min hex hi ⟨hacc, h1⟩

omit [CompleteSpace H] in
/-- **The inner loop need not terminate if the projected gradient direction is `0`** at an
infeasible point `z`: GKV conclude that Algorithm 3.2 "always terminates" (p. 14 of the preprint),
but with their strict test `ared > η pred` no trial step may be acceptable. For orthonormal
`e₀, e₁`, for example in `ℝ²`, take `f y = ⟪e₁, y⟫² / 2`, the constraint `⟪e₀, y⟫ = 0`, `B = 0` and
`α = 1/4`. From `x = 4 e₀` the feasibility phase may end at `z = e₀`: it is acceptable with the
temporary pair of `x` and `h z = 1 < 3 = (1 - α) h x`. The projected gradient direction at `z` is
`0`, and for every step `d` into `L(z)` the predicted reduction is `0` and the actual one is not
positive. The stopping test does not apply in the reading of p. 4, where only feasible points are
called stationary. With the test `ared ≥ η pred` of `ConvexAnalysis.IsTrustRegionFilterRun` the step
`d = 0` is accepted. -/
theorem not_mul_predictedReduction_lt_of_mem_linearizedSet {e₀ e₁ : H} (h0 : ‖e₀‖ = 1)
    (h01 : ⟪e₁, e₀⟫_ℝ = 0) (η : ℝ) :
    let f : H → ℝ := fun y ↦ ⟪e₁, y⟫_ℝ ^ 2 / 2
    let f' : H → H := fun y ↦ ⟪e₁, y⟫_ℝ • e₁
    let c : Unit → H → ℝ := fun _ y ↦ ⟪e₀, y⟫_ℝ
    let h : H → ℝ := l1Infeasibility univ c
    let x : H := (4 : ℝ) • e₀
    (∀ y, HasFDerivAt f (innerSL ℝ (f' y)) y) ∧
    h e₀ ≠ 0 ∧ h e₀ < (1 - 1 / 4) * h x ∧
    IsFilterAcceptable {filterShift (1 / 4) (f x, h x)} (f e₀, h e₀) ∧
    IsProjectedGradientStep (linearizedSet univ c (fun _ _ ↦ e₀) e₀) (f' e₀) e₀ 0 ∧
    ∀ d, e₀ + d ∈ linearizedSet univ c (fun _ _ ↦ e₀) e₀ →
      ¬η * predictedReduction (f' e₀) 0 d < f e₀ - f (e₀ + d) := by
  intro f f' c h x
  have hh : ∀ t : ℝ, h (t • e₀) = |t| := fun t ↦ by
    simp [h, c, l1Infeasibility_univ, inner_smul_right, h0]
  have h1 : h e₀ = 1 := by simpa using hh 1
  have h4 : h x = 4 := by simpa using hh 4
  have hf' : f' e₀ = 0 := by simp [f', h01]
  refine ⟨fun y ↦ ?_, by simp [h1], by rw [h1, h4]; norm_num, ?_, ⟨by simp [linearizedSet],
    fun y _ ↦ by simp [hf']⟩, fun d _ ↦ ?_⟩
  · have h2 := (((innerSL ℝ e₁).hasFDerivAt (x := y)).pow 2).mul_const (1 / 2 : ℝ)
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    · ext w
      simp [f']
      ring
    · simp only [f, innerSL_apply_apply]
      ring
  · intro q hq hle
    rw [mem_singleton_iff.1 hq, h1, h4] at hle
    have := hle.2
    norm_num [filterShift] at this
  · rw [hf', predictedReduction_eq]
    simp only [f, inner_zero_left, zero_apply, h01, inner_add_right]
    simp only [zero_add, zero_div, neg_zero, mul_zero, not_lt]
    nlinarith [sq_nonneg ⟪e₁, d⟫_ℝ]

end TrustRegion

end ConvexAnalysis
