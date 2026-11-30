/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.WeakConvergence
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Fejér monotone sequences and the Krasnosel'skiĭ–Mann iteration

## Main definitions

* `ConvexAnalysis.FejerMonotone x C`: the sequence `x` is Fejér monotone with respect to `C`,
  `‖x (k + 1) - z‖ ≤ ‖x k - z‖` for every `z ∈ C` and every `k`.

## Main results

For a Fejér monotone sequence `x` with respect to `C`:

* `ConvexAnalysis.FejerMonotone.isBounded_range`: `x` is bounded if `C` is nonempty, and
  `ConvexAnalysis.FejerMonotone.tendsto_norm_sub`: `‖x k - z‖` decreases to a limit for `z ∈ C`.
* `ConvexAnalysis.FejerMonotone.tendsto_of_tendsto_comp`: if a subsequence converges to a point of
  `C`, so does the whole sequence.
* `ConvexAnalysis.FejerMonotone.exists_tendsto_toWeakSpace`: in a Hilbert space, if every weak
  sequential cluster point of `x` lies in `C ≠ ∅`, then `x` converges weakly to a point of `C`.
* `ConvexAnalysis.FejerMonotone.exists_tendsto`: in a proper space (finite dimension), if every
  cluster point of `x` lies in `C ≠ ∅`, then `x` converges to a point of `C`.

For a nonexpansive `T : H → H` (`LipschitzWith 1 T`):

* `ConvexAnalysis.LipschitzWith.isFixedPt_of_tendsto_toWeakSpace`: the **demiclosedness
  principle**, `x ⇀ z` and `x k - T (x k) → 0` imply `T z = z`; more generally
  `ConvexAnalysis.LipschitzWith.sub_apply_eq_of_tendsto_toWeakSpace`.
* The **Krasnosel'skiĭ–Mann iteration** `x (k + 1) = x k + t k • (T (x k) - x k)` with
  `t k ∈ [0, 1]` and `∑ t k (1 - t k) = ∞`, for `T` with a fixed point: it is Fejér monotone with
  respect to the fixed points (`ConvexAnalysis.krasnoselskiiMann_fejerMonotone`), the residual
  `T (x k) - x k` tends to `0` (`ConvexAnalysis.krasnoselskiiMann_tendsto_sub`), and `x` converges
  weakly to a fixed point (`ConvexAnalysis.krasnoselskiiMann_exists_tendsto_toWeakSpace`), in
  finite dimension in norm (`ConvexAnalysis.krasnoselskiiMann_exists_tendsto`).
* `ConvexAnalysis.norm_one_sub_smul_add_smul_sq`: the identity
  `‖(1 - t) u + t v‖² = (1 - t) ‖u‖² + t ‖v‖² - t (1 - t) ‖u - v‖²` behind it.
* `ConvexAnalysis.exists_tendsto_toWeakSpace_of_norm_sub_sq_le_inner`: the iterates of a firmly
  nonexpansive map with a fixed point, such as `prox f`, converge weakly to a fixed point, in
  finite dimension in norm (`ConvexAnalysis.exists_tendsto_of_norm_sub_sq_le_inner`).

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 2, 4 and 5.
* M. A. Krasnosel'skiĭ, *Two remarks on the method of successive approximations*, Uspehi Mat.
  Nauk 10 (1955), 123–127.
* W. R. Mann, *Mean value methods in iteration*, Proc. Amer. Math. Soc. 4 (1953), 506–510.
-/

@[expose] public section

open Set Filter Topology Bornology Finset Function
open scoped InnerProductSpace

namespace ConvexAnalysis

section Normed

variable {H : Type*} [NormedAddCommGroup H]

/-- A sequence `x` is **Fejér monotone** with respect to a set `C` [BC, Chapter 5] if no step
moves it away from a point of `C`: `‖x (k + 1) - z‖ ≤ ‖x k - z‖` for every `z ∈ C` and `k`. -/
def FejerMonotone (x : ℕ → H) (C : Set H) : Prop :=
  ∀ z ∈ C, ∀ k, ‖x (k + 1) - z‖ ≤ ‖x k - z‖

variable {x : ℕ → H} {C D : Set H} {z : H}

/-- A sequence that is Fejér monotone with respect to `C` is so with respect to every subset. -/
theorem FejerMonotone.mono (h : FejerMonotone x C) (hDC : D ⊆ C) : FejerMonotone x D :=
  fun z hz ↦ h z (hDC hz)

/-- The distances of a Fejér monotone sequence to a point of `C` decrease. -/
theorem FejerMonotone.antitone_norm_sub (h : FejerMonotone x C) (hz : z ∈ C) :
    Antitone fun k ↦ ‖x k - z‖ :=
  antitone_nat_of_succ_le (h z hz)

/-- For a Fejér monotone sequence, `‖x m - z‖ ≤ ‖x k - z‖` for `z ∈ C` and `k ≤ m`. -/
theorem FejerMonotone.norm_sub_le (h : FejerMonotone x C) (hz : z ∈ C) {k m : ℕ} (hkm : k ≤ m) :
    ‖x m - z‖ ≤ ‖x k - z‖ :=
  h.antitone_norm_sub hz hkm

/-- For a Fejér monotone sequence and `z ∈ C`, `‖x k - z‖` converges [BC, Chapter 5]. -/
theorem FejerMonotone.tendsto_norm_sub (h : FejerMonotone x C) (hz : z ∈ C) :
    Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 (⨅ k, ‖x k - z‖)) :=
  tendsto_atTop_ciInf (h.antitone_norm_sub hz) ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩

/-- A Fejér monotone sequence with respect to a nonempty set is bounded [BC, Chapter 5]. -/
theorem FejerMonotone.isBounded_range (h : FejerMonotone x C) (hC : C.Nonempty) :
    IsBounded (range x) := by
  obtain ⟨c, hc⟩ := hC
  refine isBounded_iff_forall_norm_le.2 ⟨‖x 0 - c‖ + ‖c‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  calc ‖x k‖ = ‖(x k - c) + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖x k - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ ‖x 0 - c‖ + ‖c‖ := by gcongr; exact h.norm_sub_le hc (Nat.zero_le k)

/-- If a subsequence of a Fejér monotone sequence converges to a point `z ∈ C`, then the whole
sequence converges to `z` [BC, Chapter 5]. -/
theorem FejerMonotone.tendsto_of_tendsto_comp (h : FejerMonotone x C) (hz : z ∈ C) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hxz : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 z)) :
    Tendsto x atTop (𝓝 z) := by
  have h1 := h.tendsto_norm_sub hz
  rw [tendsto_nhds_unique (h1.comp hφ) (tendsto_iff_norm_sub_tendsto_zero.1 hxz)] at h1
  exact tendsto_iff_norm_sub_tendsto_zero.2 h1

/-- **Strong convergence of Fejér monotone sequences** in a proper space, for example in finite
dimension [BC, Chapter 5]: if `x` is Fejér monotone with respect to a nonempty `C` and every
cluster point of `x` lies in `C`, then `x` converges to a point of `C`. -/
theorem FejerMonotone.exists_tendsto [ProperSpace H] (h : FejerMonotone x C) (hC : C.Nonempty)
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun k ↦ x (φ k)) atTop (𝓝 z) → z ∈ C) :
    ∃ z ∈ C, Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, -, φ, hφ, hz⟩ := tendsto_subseq_of_bounded (h.isBounded_range hC) (mem_range_self ·)
  have hzC := hclus z φ hφ hz
  exact ⟨z, hzC, h.tendsto_of_tendsto_comp hzC hφ.tendsto_atTop hz⟩

end Normed

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Weak convergence of Fejér monotone sequences** [BC, Chapter 5]: if `x` is Fejér monotone
with respect to a nonempty `C` and every weak sequential cluster point of `x` lies in `C`, then `x`
converges weakly to a point of `C`. -/
theorem FejerMonotone.exists_tendsto_toWeakSpace [CompleteSpace H] {x : ℕ → H} {C : Set H}
    (h : FejerMonotone x C) (hC : C.Nonempty)
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  exists_mem_tendsto_toWeakSpace_of_tendsto_norm_sub hC (fun _ hz ↦ ⟨_, h.tendsto_norm_sub hz⟩)
    hclus

/-- `‖(1 - t) • u + t • v‖² = (1 - t) ‖u‖² + t ‖v‖² - t (1 - t) ‖u - v‖²` [BC, Chapter 2]. -/
theorem norm_one_sub_smul_add_smul_sq (t : ℝ) (u v : H) :
    ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- **Demiclosedness principle** [BC, Chapter 4]: for a nonexpansive `T`, if `x ⇀ z` and
`x k - T (x k) → u` in norm, then `z - T z = u`. -/
theorem LipschitzWith.sub_apply_eq_of_tendsto_toWeakSpace [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) {x : ℕ → H} {z u : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hTx : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 u)) : z - T z = u := by
  set w := z - T z - u with hw
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace hx)
  set e : ℕ → ℝ := fun k ↦ ‖x k - T (x k) - u‖
  have he : Tendsto e atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hTx
  -- `‖w‖² ≤ e k ² + 2 e k ‖x k - z‖ - 2 ⟪x k - z, w⟫`, and the right side tends to `0`
  have hbound : ∀ k, ‖w‖ ^ 2 ≤ e k ^ 2 + 2 * (e k * (R + ‖z‖)) - 2 * ⟪x k - z, w⟫_ℝ := by
    intro k
    have h1 : ‖x k - T z - u‖ ≤ e k + ‖x k - z‖ := by
      calc ‖x k - T z - u‖ = ‖(x k - T (x k) - u) + (T (x k) - T z)‖ := by congr 1; abel
        _ ≤ ‖x k - T (x k) - u‖ + ‖T (x k) - T z‖ := norm_add_le _ _
        _ ≤ e k + ‖x k - z‖ := by
          gcongr
          simpa using hT.norm_sub_le (x k) z
    have h2 : ‖x k - T z - u‖ ^ 2 = ‖x k - z‖ ^ 2 + 2 * ⟪x k - z, w⟫_ℝ + ‖w‖ ^ 2 := by
      have hsplit : x k - T z - u = (x k - z) + w := by
        rw [hw]
        abel
      rw [hsplit, norm_add_sq_real]
    have h3 : 0 ≤ e k := norm_nonneg _
    have h4 : ‖x k - z‖ ≤ R + ‖z‖ := (norm_sub_le _ _).trans (by linarith [hR _ ⟨k, rfl⟩])
    nlinarith [mul_self_le_mul_self (norm_nonneg _) h1, mul_le_mul_of_nonneg_left h4 h3]
  have hinner : Tendsto (fun k ↦ ⟪x k - z, w⟫_ℝ) atTop (𝓝 0) := by
    simp_rw [inner_sub_left]
    simpa using (tendsto_inner_of_tendsto_toWeakSpace hx w).sub_const ⟪z, w⟫_ℝ
  have hlim : Tendsto (fun k ↦ e k ^ 2 + 2 * (e k * (R + ‖z‖)) - 2 * ⟪x k - z, w⟫_ℝ) atTop
      (𝓝 0) := by
    simpa using ((he.pow 2).add ((he.mul_const (R + ‖z‖)).const_mul 2)).sub
      (hinner.const_mul 2)
  have hw : ‖w‖ ^ 2 = 0 := le_antisymm (ge_of_tendsto' hlim hbound) (sq_nonneg _)
  rw [sq_eq_zero_iff, norm_eq_zero] at hw
  exact sub_eq_zero.1 hw

/-- **Demiclosedness principle** [BC, Chapter 4]: for a nonexpansive `T`, if `x ⇀ z` and
`x k - T (x k) → 0` in norm, then `z` is a fixed point of `T`. -/
theorem LipschitzWith.isFixedPt_of_tendsto_toWeakSpace [CompleteSpace H] {T : H → H}
    (hT : LipschitzWith 1 T) {x : ℕ → H} {z : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hTx : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0)) : IsFixedPt T z :=
  (sub_eq_zero.1 (LipschitzWith.sub_apply_eq_of_tendsto_toWeakSpace hT hx hTx)).symm

section KrasnoselskiiMann

variable {T : H → H} {t : ℕ → ℝ} {x : ℕ → H}

/-- One step of the **Krasnosel'skiĭ–Mann iteration** `x (k + 1) = x k + t k • (T (x k) - x k)`
for a nonexpansive `T`, `t k ∈ [0, 1]` and a fixed point `y` of `T` [BC, Chapter 5]:
`‖x (k + 1) - y‖² ≤ ‖x k - y‖² - t k (1 - t k) ‖T (x k) - x k‖²`. -/
theorem krasnoselskiiMann_norm_sub_sq_le (hT : LipschitzWith 1 T) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) {y : H} (hy : IsFixedPt T y) (k : ℕ) :
    ‖x (k + 1) - y‖ ^ 2 ≤ ‖x k - y‖ ^ 2 - t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 := by
  have e : x (k + 1) - y = (1 - t k) • (x k - y) + t k • (T (x k) - y) := by
    rw [hx k, sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
    abel
  rw [e, norm_one_sub_smul_add_smul_sq, sub_sub_sub_cancel_right,
    norm_sub_rev (x k) (T (x k))]
  have h1 : ‖T (x k) - y‖ ≤ ‖x k - y‖ := by simpa [hy.eq] using hT.norm_sub_le (x k) y
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (ht k).1
  linarith

/-- The **Krasnosel'skiĭ–Mann iteration** for a nonexpansive `T` and `t k ∈ [0, 1]` is Fejér
monotone with respect to the fixed points of `T` [BC, Chapter 5]. -/
theorem krasnoselskiiMann_fejerMonotone (hT : LipschitzWith 1 T) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) : FejerMonotone x (fixedPoints T) := by
  intro y hy k
  have h := krasnoselskiiMann_norm_sub_sq_le hT ht hx hy k
  have h0 : 0 ≤ t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 :=
    mul_nonneg (mul_nonneg (ht k).1 (sub_nonneg.2 (ht k).2)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- The residual `‖T (x k) - x k‖` of the **Krasnosel'skiĭ–Mann iteration** decreases
[BC, Chapter 5]. -/
theorem krasnoselskiiMann_norm_sub_succ_le (hT : LipschitzWith 1 T)
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) (k : ℕ) :
    ‖T (x (k + 1)) - x (k + 1)‖ ≤ ‖T (x k) - x k‖ := by
  set d := T (x k) - x k
  have hstep : x (k + 1) - x k = t k • d := by rw [hx k, add_sub_cancel_left]
  have e : T (x (k + 1)) - x (k + 1) = (T (x (k + 1)) - T (x k)) + (1 - t k) • d := by
    have e' : T (x (k + 1)) - x (k + 1) = (T (x (k + 1)) - T (x k)) + d - (x (k + 1) - x k) := by
      simp only [d]
      abel
    rw [e', hstep, sub_smul, one_smul]
    abel
  have hLip : ‖T (x (k + 1)) - T (x k)‖ ≤ ‖x (k + 1) - x k‖ := by
    simpa using hT.norm_sub_le (x (k + 1)) (x k)
  calc ‖T (x (k + 1)) - x (k + 1)‖ ≤ ‖T (x (k + 1)) - T (x k)‖ + ‖(1 - t k) • d‖ := by
        rw [e]
        exact norm_add_le _ _
    _ ≤ t k * ‖d‖ + (1 - t k) * ‖d‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (ht k).2)]
        rw [hstep, norm_smul, Real.norm_of_nonneg (ht k).1] at hLip
        linarith
    _ = ‖d‖ := by ring

/-- Summed form of `krasnoselskiiMann_norm_sub_sq_le`:
`∑_{k < N} t k (1 - t k) ‖T (x k) - x k‖² ≤ ‖x 0 - y‖² - ‖x N - y‖²`. -/
theorem krasnoselskiiMann_sum_le (hT : LipschitzWith 1 T) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) {y : H} (hy : IsFixedPt T y) (N : ℕ) :
    ∑ k ∈ range N, t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 ≤ ‖x 0 - y‖ ^ 2 - ‖x N - y‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    linarith [krasnoselskiiMann_norm_sub_sq_le hT ht hx hy N]

/-- For the **Krasnosel'skiĭ–Mann iteration** of a nonexpansive `T` with a fixed point, with
`t k ∈ [0, 1]` and `∑ t k (1 - t k) = ∞`, the residual `T (x k) - x k` tends to `0`
[BC, Chapter 5]. -/
theorem krasnoselskiiMann_tendsto_sub (hT : LipschitzWith 1 T) (hfix : (fixedPoints T).Nonempty)
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k * (1 - t k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) :
    Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) := by
  obtain ⟨y, hy⟩ := hfix
  have hanti : Antitone fun k ↦ ‖T (x k) - x k‖ :=
    antitone_nat_of_succ_le (krasnoselskiiMann_norm_sub_succ_le hT ht hx)
  -- `‖T (x N) - x N‖² ∑_{k < N} t k (1 - t k) ≤ ‖x 0 - y‖²`
  have hbound : ∀ N, ‖T (x N) - x N‖ ^ 2 * ∑ k ∈ range N, t k * (1 - t k) ≤ ‖x 0 - y‖ ^ 2 := by
    intro N
    have h1 : ‖T (x N) - x N‖ ^ 2 * ∑ k ∈ range N, t k * (1 - t k) ≤
        ∑ k ∈ range N, t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have hk : ‖T (x N) - x N‖ ^ 2 ≤ ‖T (x k) - x k‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hanti (mem_range.1 hk).le) 2
      have h0 : 0 ≤ t k * (1 - t k) := mul_nonneg (ht k).1 (sub_nonneg.2 (ht k).2)
      nlinarith
    linarith [krasnoselskiiMann_sum_le hT ht hx hy N, sq_nonneg ‖x N - y‖]
  have hsq : Tendsto (fun N ↦ ‖T (x N) - x N‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N ↦ sq_nonneg _) ?_
      ((tendsto_const_nhds (x := ‖x 0 - y‖ ^ 2)).div_atTop hsum)
    filter_upwards [hsum.eventually_gt_atTop 0] with N hN
    rw [le_div_iff₀ hN]
    exact hbound N
  have hd := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hd
  exact tendsto_zero_iff_norm_tendsto_zero.2 hd

/-- **Krasnosel'skiĭ–Mann theorem** [BC, Chapter 5]: for a nonexpansive `T` with a fixed point,
`t k ∈ [0, 1]` and `∑ t k (1 - t k) = ∞`, the iteration `x (k + 1) = x k + t k • (T (x k) - x k)`
converges weakly to a fixed point of `T`. -/
theorem krasnoselskiiMann_exists_tendsto_toWeakSpace [CompleteSpace H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k * (1 - t k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) :
    ∃ z ∈ fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hres := krasnoselskiiMann_tendsto_sub hT hfix ht hsum hx
  refine (krasnoselskiiMann_fejerMonotone hT ht hx).exists_tendsto_toWeakSpace hfix
    fun z φ hφ hz ↦ LipschitzWith.isFixedPt_of_tendsto_toWeakSpace hT hz ?_
  simpa [Function.comp_def] using (hres.comp hφ.tendsto_atTop).neg

/-- **Krasnosel'skiĭ–Mann theorem** in finite dimension [BC, Chapter 5]: the iteration converges in
norm to a fixed point of `T`. -/
theorem krasnoselskiiMann_exists_tendsto [FiniteDimensional ℝ H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k * (1 - t k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) :
    ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) := by
  have hres := krasnoselskiiMann_tendsto_sub hT hfix ht hsum hx
  refine (krasnoselskiiMann_fejerMonotone hT ht hx).exists_tendsto hfix fun z φ hφ hz ↦ ?_
  have h1 : Tendsto (fun k ↦ T (x (φ k)) - x (φ k)) atTop (𝓝 (T z - z)) :=
    ((hT.continuous.tendsto z).comp hz).sub hz
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 (hres.comp hφ.tendsto_atTop))

end KrasnoselskiiMann

section FirmlyNonexpansive

variable {T : H → H} {x : ℕ → H}

/-- For a firmly nonexpansive `T`, `‖T x - T y‖² ≤ ⟪T x - T y, x - y⟫`, the reflection
`2 T - id` is nonexpansive [BC, Chapter 4]. -/
theorem lipschitzWith_two_smul_sub_of_norm_sub_sq_le_inner
    (hT : ∀ x y, ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ) :
    LipschitzWith 1 fun y ↦ (2 : ℝ) • T y - y := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have e : (2 : ℝ) • T a - a - ((2 : ℝ) • T b - b) = (2 : ℝ) • (T a - T b) - (a - b) := by
    rw [smul_sub]
    abel
  rw [e]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_two]
  nlinarith [hT a b]

private theorem fixedPoints_two_smul_sub :
    fixedPoints (fun y ↦ (2 : ℝ) • T y - y) = fixedPoints T := by
  ext y
  simp only [mem_fixedPoints, IsFixedPt]
  rw [sub_eq_iff_eq_add, ← two_smul ℝ y, smul_right_inj two_ne_zero]

private theorem tendsto_sum_half :
    Tendsto (fun N ↦ ∑ k ∈ range N, (fun _ ↦ (1 / 2 : ℝ)) k * (1 - (fun _ ↦ (1 / 2 : ℝ)) k))
      atTop atTop := by
  simp only [sum_const, card_range, nsmul_eq_mul]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)

private theorem iterate_eq_krasnoselskiiMann (hx : ∀ k, x (k + 1) = T (x k)) (k : ℕ) :
    x (k + 1) = x k + (fun _ ↦ (1 / 2 : ℝ)) k •
      ((fun y ↦ (2 : ℝ) • T y - y) (x k) - x k) := by
  rw [hx k]
  module

/-- **Iteration of a firmly nonexpansive map** [BC, Chapter 5]: if `T` is firmly nonexpansive,
`‖T x - T y‖² ≤ ⟪T x - T y, x - y⟫`, and has a fixed point, then `x (k + 1) = T (x k)` converges
weakly to a fixed point of `T`. This is the Krasnosel'skiĭ–Mann iteration of `2 T - id` with
`t k = 1 / 2`; it applies to `T = prox f` (the proximal point method). -/
theorem exists_tendsto_toWeakSpace_of_norm_sub_sq_le_inner [CompleteSpace H]
    (hT : ∀ x y, ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ) (hfix : (fixedPoints T).Nonempty)
    (hx : ∀ k, x (k + 1) = T (x k)) :
    ∃ z ∈ fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  rw [← fixedPoints_two_smul_sub] at hfix ⊢
  exact krasnoselskiiMann_exists_tendsto_toWeakSpace
    (lipschitzWith_two_smul_sub_of_norm_sub_sq_le_inner hT) hfix
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) tendsto_sum_half (iterate_eq_krasnoselskiiMann hx)

/-- **Iteration of a firmly nonexpansive map** in finite dimension [BC, Chapter 5]: the iteration
`x (k + 1) = T (x k)` converges in norm to a fixed point of `T`. -/
theorem exists_tendsto_of_norm_sub_sq_le_inner [FiniteDimensional ℝ H]
    (hT : ∀ x y, ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ) (hfix : (fixedPoints T).Nonempty)
    (hx : ∀ k, x (k + 1) = T (x k)) : ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) := by
  rw [← fixedPoints_two_smul_sub] at hfix ⊢
  exact krasnoselskiiMann_exists_tendsto
    (lipschitzWith_two_smul_sub_of_norm_sub_sq_le_inner hT) hfix
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) tendsto_sum_half (iterate_eq_krasnoselskiiMann hx)

end FirmlyNonexpansive

end Hilbert

end ConvexAnalysis
