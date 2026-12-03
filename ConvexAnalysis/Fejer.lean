/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Averaged
public import ConvexAnalysis.WeakConvergence
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Fejér monotone sequences and fixed point iterations

A sequence is Fejér monotone with respect to a set `C` if no step moves it away from a point of
`C`. Such sequences are bounded, and they converge weakly to a point of `C` as soon as their weak
cluster points lie in `C`. With the demiclosedness principle this gives the weak convergence of
the Picard iteration of averaged maps and of the Krasnosel'skiĭ–Mann iteration of nonexpansive
maps in Hilbert spaces, and convergence in norm in proper (finite-dimensional) spaces. Averaged
(`ConvexAnalysis.IsAveraged`) and firmly nonexpansive (`ConvexAnalysis.IsFirmlyNonexpansive`)
maps are defined in `Averaged.lean`. Quasi-Fejér monotone sequences and the Krasnosel'skiĭ–Mann
iteration with errors are in `QuasiFejer.lean`.

## Main definitions

* `ConvexAnalysis.FejerMonotone x C`: the sequence `x` is Fejér monotone with respect to `C`,
  `‖x (k + 1) - z‖ ≤ ‖x k - z‖` for every `z ∈ C` and every `k`.

## Main statements

For a Fejér monotone sequence `x` with respect to `C`:

* `ConvexAnalysis.FejerMonotone.isBounded_range`: `x` is bounded if `C` is nonempty, and
  `ConvexAnalysis.FejerMonotone.tendsto_norm_sub`: `‖x k - z‖` decreases to a limit for `z ∈ C`.
* `ConvexAnalysis.FejerMonotone.tendsto_of_tendsto_comp`: if a subsequence converges to a point of
  `C`, so does the whole sequence.
* `ConvexAnalysis.FejerMonotone.exists_tendsto_toWeakSpace`: in a Hilbert space, if every weak
  sequential cluster point of `x` lies in `C ≠ ∅`, then `x` converges weakly to a point of `C`.
* `ConvexAnalysis.FejerMonotone.exists_tendsto`: in a proper space (finite dimension), if every
  cluster point of `x` lies in `C ≠ ∅`, then `x` converges to a point of `C`.

For a nonexpansive `T` (`LipschitzWith 1 T`):

* `ConvexAnalysis.LipschitzWith.isFixedPt_of_tendsto_toWeakSpace`: the **demiclosedness
  principle** in an inner product space, `x ⇀ z` and `x k - T (x k) → 0` imply `T z = z`; more
  generally `ConvexAnalysis.LipschitzWith.sub_apply_eq_of_tendsto_toWeakSpace`.
* The **Picard iteration** `x (k + 1) = T (x k)` is Fejér monotone with respect to the fixed points
  of `T` (`ConvexAnalysis.picard_fejerMonotone`). If it is asymptotically regular,
  `x (k + 1) - x k → 0`, and `T` has a fixed point, it converges weakly to a fixed point in a
  Hilbert space (`ConvexAnalysis.picard_exists_tendsto_toWeakSpace`), in norm in a proper space
  (`ConvexAnalysis.picard_exists_tendsto`).
* The **Krasnosel'skiĭ–Mann iteration** `x (k + 1) = x k + t k • (T (x k) - x k)` with
  `t k ∈ [0, 1]` and `∑ t k (1 - t k) = ∞`, for `T` with a fixed point `y`: it is Fejér monotone
  with respect to the fixed points (`ConvexAnalysis.krasnoselskiiMann_fejerMonotone`), the residual
  satisfies `‖T (x N) - x N‖² ∑_{k < N} t k (1 - t k) ≤ ‖x 0 - y‖²`
  (`ConvexAnalysis.krasnoselskiiMann_norm_sub_sq_mul_sum_le`), so it tends to `0`
  (`ConvexAnalysis.krasnoselskiiMann_tendsto_sub`), and `x` converges weakly to a fixed point
  (`ConvexAnalysis.krasnoselskiiMann_exists_tendsto_toWeakSpace`), in a proper space in norm
  (`ConvexAnalysis.krasnoselskiiMann_exists_tendsto`).

For an `α`-**averaged** map `T` (`ConvexAnalysis.IsAveraged`) with a fixed point:

* the Picard iteration satisfies `‖x (k + 1) - y‖² ≤ ‖x k - y‖² - (1 - α) / α ‖x (k + 1) - x k‖²`
  for every fixed point `y` (`ConvexAnalysis.IsAveraged.picard_norm_sub_sq_le`), so
  `‖x (k + 1) - x k‖²` is summable (`ConvexAnalysis.IsAveraged.picard_summable_norm_sub_sq`);
* `ConvexAnalysis.IsAveraged.picard_exists_tendsto_toWeakSpace`: `x` converges weakly to a fixed
  point of `T`, in norm in a proper space (`ConvexAnalysis.IsAveraged.picard_exists_tendsto`);
* `ConvexAnalysis.IsAveraged.krasnoselskiiMann_exists_tendsto_toWeakSpace`: so does the relaxed
  iteration `x (k + 1) = x k + ρ k • (T (x k) - x k)` with `ρ k ∈ [0, 1 / α]` and
  `∑ ρ k (1 / α - ρ k) = ∞`, in a proper space in norm
  (`ConvexAnalysis.IsAveraged.krasnoselskiiMann_exists_tendsto`), since `id + α⁻¹ (T - id)` is
  nonexpansive (`ConvexAnalysis.IsAveraged.lipschitzWith_add_smul_sub`); the residual
  `T (x k) - x k` tends to `0` (`ConvexAnalysis.IsAveraged.krasnoselskiiMann_tendsto_sub`).
* **Firmly nonexpansive** maps, such as `prox f`, are the `1 / 2`-averaged maps
  (`ConvexAnalysis.isFirmlyNonexpansive_iff_isAveraged_half`), so their Picard iteration
  converges (`ConvexAnalysis.IsFirmlyNonexpansive.picard_exists_tendsto_toWeakSpace`,
  `ConvexAnalysis.IsFirmlyNonexpansive.picard_exists_tendsto`).

## Implementation notes

The results on Picard iterations of averaged maps need only the inequality that defines
`ConvexAnalysis.IsAveraged`, so they are stated in normed groups. The results in norm assume a
proper space and use `ConvexAnalysis.FejerMonotone.exists_tendsto`, with no weak topology. A real
normed space is proper iff it is finite-dimensional (`FiniteDimensional.proper_real`,
`FiniteDimensional.of_locallyCompactSpace`), so the results of later files stated with
`[FiniteDimensional ℝ H]` hold in the same spaces.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 4 and 5.
* [M. A. Krasnosel'skiĭ, *Two remarks on the method of successive
  approximations*][Krasnoselskii1955], Uspehi Mat. Nauk 10 (1955), no. 1,
  123–127.
* [W. R. Mann, *Mean value methods in iteration*][Mann1953], Proc. Amer. Math. Soc. 4 (1953),
  506–510.

## Tags

Fejér monotone sequence, nonexpansive map, averaged map, firmly nonexpansive map, demiclosedness
principle, Picard iteration, Krasnosel'skiĭ–Mann iteration, weak convergence
-/

@[expose] public section

open Set Filter Topology Bornology Finset Function
open scoped InnerProductSpace

namespace ConvexAnalysis

section Normed

variable {H : Type*} [NormedAddCommGroup H]

/-- A sequence `x` is **Fejér monotone** with respect to a set `C` [BC, Definition 5.1][BC] (there
for nonempty `C`) if no step moves it away from a point of `C`: `‖x (k + 1) - z‖ ≤ ‖x k - z‖` for
every `z ∈ C` and `k`. -/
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

/-- For a Fejér monotone sequence and `z ∈ C`, `‖x k - z‖` converges [BC, Proposition 5.4][BC]. -/
theorem FejerMonotone.tendsto_norm_sub (h : FejerMonotone x C) (hz : z ∈ C) :
    Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 (⨅ k, ‖x k - z‖)) :=
  tendsto_atTop_ciInf (h.antitone_norm_sub hz) ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩

/-- A Fejér monotone sequence with respect to a nonempty set is bounded
[BC, Proposition 5.4][BC]. -/
theorem FejerMonotone.isBounded_range (h : FejerMonotone x C) (hC : C.Nonempty) :
    IsBounded (range x) := by
  obtain ⟨c, hc⟩ := hC
  refine (Metric.isBounded_iff_subset_closedBall c).2 ⟨‖x 0 - c‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact h.norm_sub_le hc (Nat.zero_le k)

/-- If a subsequence of a Fejér monotone sequence converges to a point `z ∈ C`, then the whole
sequence converges to `z` [BC, Theorem 5.11][BC] (there for closed convex `C`). -/
theorem FejerMonotone.tendsto_of_tendsto_comp (h : FejerMonotone x C) (hz : z ∈ C) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hxz : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 z)) :
    Tendsto x atTop (𝓝 z) := by
  have h1 := h.tendsto_norm_sub hz
  rw [tendsto_nhds_unique (h1.comp hφ) (tendsto_iff_norm_sub_tendsto_zero.1 hxz)] at h1
  exact tendsto_iff_norm_sub_tendsto_zero.2 h1

/-- **Strong convergence of Fejér monotone sequences** in a proper space, for example in finite
dimension (compare [BC, Theorem 5.11][BC]): if `x` is Fejér monotone with respect to a nonempty `C`
and every cluster point of `x` lies in `C`, then `x` converges to a point of `C`. -/
theorem FejerMonotone.exists_tendsto [ProperSpace H] (h : FejerMonotone x C) (hC : C.Nonempty)
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun k ↦ x (φ k)) atTop (𝓝 z) → z ∈ C) :
    ∃ z ∈ C, Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, -, φ, hφ, hz⟩ := tendsto_subseq_of_bounded (h.isBounded_range hC) (mem_range_self ·)
  have hzC := hclus z φ hφ hz
  exact ⟨z, hzC, h.tendsto_of_tendsto_comp hzC hφ.tendsto_atTop hz⟩

end Normed

section Picard

variable {E : Type*} [NormedAddCommGroup E] {T : E → E} {x : ℕ → E} {α : ℝ}

/-- The Picard iteration `x (k + 1) = T (x k)` of a nonexpansive `T` is Fejér monotone with
respect to the fixed points of `T` (a special case of [BC, Example 5.3][BC], for quasinonexpansive
`T`). -/
theorem picard_fejerMonotone (hT : LipschitzWith 1 T) (hx : ∀ k, x (k + 1) = T (x k)) :
    FejerMonotone x (fixedPoints T) := by
  intro z hz k
  rw [hx k]
  simpa [hz.eq] using hT.norm_sub_le (x k) z

private theorem tendsto_sub_apply_comp (hx : ∀ k, x (k + 1) = T (x k))
    (hreg : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k ↦ x (φ k) - T (x (φ k))) atTop (𝓝 0) := by
  have h := (hreg.comp hφ.tendsto_atTop).neg
  rw [neg_zero] at h
  exact h.congr fun k ↦ by simp [hx]

/-- **Picard iteration of a nonexpansive map** in a proper space, for example in finite dimension
(compare [BC, Theorem 5.14][BC]): if `T` is nonexpansive with a fixed point and
`x (k + 1) - x k → 0`, then `x` converges in norm to a fixed point of `T`. -/
theorem picard_exists_tendsto [ProperSpace E] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (hx : ∀ k, x (k + 1) = T (x k))
    (hreg : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0)) :
    ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) := by
  refine (picard_fejerMonotone hT hx).exists_tendsto hfix fun z φ hφ hz ↦ ?_
  have h1 : Tendsto (fun k ↦ x (φ k) - T (x (φ k))) atTop (𝓝 (z - T z)) :=
    hz.sub ((hT.continuous.tendsto z).comp hz)
  exact (sub_eq_zero.1 (tendsto_nhds_unique h1 (tendsto_sub_apply_comp hx hreg hφ))).symm

/-- One step of the Picard iteration of an `α`-averaged map towards a fixed point `y` of `T`
[BC, Proposition 4.35][BC]: `‖x (k + 1) - y‖² ≤ ‖x k - y‖² - (1 - α) / α ‖x (k + 1) - x k‖²`. -/
theorem IsAveraged.picard_norm_sub_sq_le (hT : IsAveraged α T) (hx : ∀ k, x (k + 1) = T (x k))
    {y : E} (hy : IsFixedPt T y) (k : ℕ) :
    ‖x (k + 1) - y‖ ^ 2 ≤ ‖x k - y‖ ^ 2 - (1 - α) / α * ‖x (k + 1) - x k‖ ^ 2 := by
  have h := hT.2 (x k) y
  rwa [hy.eq, sub_self, sub_zero, ← hx k, norm_sub_rev (x k) (x (k + 1))] at h

/-- **Asymptotic regularity of an averaged map** [BC, Proposition 5.16][BC] (with `λ_n = 1`): if
`T` is averaged and has a fixed point, the steps of the Picard iteration have summable squared
norms. -/
theorem IsAveraged.picard_summable_norm_sub_sq (hT : IsAveraged α T)
    (hfix : (fixedPoints T).Nonempty) (hx : ∀ k, x (k + 1) = T (x k)) :
    Summable fun k ↦ ‖x (k + 1) - x k‖ ^ 2 := by
  obtain ⟨y, hy⟩ := hfix
  refine summable_of_mul_le_sub (a := fun k ↦ ‖x k - y‖ ^ 2) hT.one_sub_div_pos
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  linarith [hT.picard_norm_sub_sq_le hx hy k]

/-- **Asymptotic regularity of an averaged map** [BC, Proposition 5.16][BC]: if `T` is averaged
and has a fixed point, `x (k + 1) - x k → 0` along the Picard iteration. -/
theorem IsAveraged.picard_tendsto_sub (hT : IsAveraged α T) (hfix : (fixedPoints T).Nonempty)
    (hx : ∀ k, x (k + 1) = T (x k)) : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq (hT.picard_summable_norm_sub_sq hfix hx)

/-- **Iteration of an averaged map** in a proper space, for example in finite dimension
(compare [BC, Proposition 5.16][BC]): if `T` is averaged and has a fixed point, then
`x (k + 1) = T (x k)` converges in norm to a fixed point of `T`. -/
theorem IsAveraged.picard_exists_tendsto [ProperSpace E] (hT : IsAveraged α T)
    (hfix : (fixedPoints T).Nonempty) (hx : ∀ k, x (k + 1) = T (x k)) :
    ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) :=
  ConvexAnalysis.picard_exists_tendsto hT.lipschitzWith hfix hx (hT.picard_tendsto_sub hfix hx)

end Picard

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Weak convergence of Fejér monotone sequences** [BC, Theorem 5.5][BC]: if `x` is Fejér monotone
with respect to a nonempty `C` and every weak sequential cluster point of `x` lies in `C`, then `x`
converges weakly to a point of `C`. -/
theorem FejerMonotone.exists_tendsto_toWeakSpace [CompleteSpace H] {x : ℕ → H} {C : Set H}
    (h : FejerMonotone x C) (hC : C.Nonempty)
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  exists_mem_tendsto_toWeakSpace_of_tendsto_norm_sub hC (fun _ hz ↦ ⟨_, h.tendsto_norm_sub hz⟩)
    hclus

/-- **Demiclosedness principle** [BC, Theorem 4.27][BC] (there for `T` on a weakly sequentially
closed subset): for a nonexpansive `T`, if `x ⇀ z` and `x k - T (x k) → u` in norm, then
`z - T z = u`. -/
theorem LipschitzWith.sub_apply_eq_of_tendsto_toWeakSpace {T : H → H}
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

/-- **Demiclosedness principle** [BC, Corollary 4.28][BC]: for a nonexpansive `T`, if `x ⇀ z` and
`x k - T (x k) → 0` in norm, then `z` is a fixed point of `T`. -/
theorem LipschitzWith.isFixedPt_of_tendsto_toWeakSpace {T : H → H}
    (hT : LipschitzWith 1 T) {x : ℕ → H} {z : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hTx : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0)) : IsFixedPt T z :=
  (sub_eq_zero.1 (LipschitzWith.sub_apply_eq_of_tendsto_toWeakSpace hT hx hTx)).symm

section Picard

variable {T : H → H} {x : ℕ → H} {α : ℝ}

/-- **Picard iteration of a nonexpansive map** [BC, Theorem 5.14][BC] (there for `T` on a closed
convex subset): if `T` is nonexpansive with a fixed point and `x (k + 1) = T (x k)` is
asymptotically regular, `x (k + 1) - x k → 0`, then `x` converges weakly to a fixed point of `T`. -/
theorem picard_exists_tendsto_toWeakSpace [CompleteSpace H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (hx : ∀ k, x (k + 1) = T (x k))
    (hreg : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0)) :
    ∃ z ∈ fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  (picard_fejerMonotone hT hx).exists_tendsto_toWeakSpace hfix fun _ _ hφ hz ↦
    LipschitzWith.isFixedPt_of_tendsto_toWeakSpace hT hz (tendsto_sub_apply_comp hx hreg hφ)

/-- **Iteration of an averaged map** [BC, Proposition 5.16][BC] (with `λ_n = 1`): if `T` is
averaged and has a fixed point, then `x (k + 1) = T (x k)` converges weakly to a fixed point of
`T`. The proof combines Fejér monotonicity, asymptotic regularity
(`ConvexAnalysis.IsAveraged.picard_tendsto_sub`), the demiclosedness principle and Opial's
lemma. -/
theorem IsAveraged.picard_exists_tendsto_toWeakSpace [CompleteSpace H] (hT : IsAveraged α T)
    (hfix : (fixedPoints T).Nonempty) (hx : ∀ k, x (k + 1) = T (x k)) :
    ∃ z ∈ fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  ConvexAnalysis.picard_exists_tendsto_toWeakSpace hT.lipschitzWith hfix hx
    (hT.picard_tendsto_sub hfix hx)

end Picard

section KrasnoselskiiMann

variable {T : H → H} {t : ℕ → ℝ} {x : ℕ → H}

/-- One **Krasnosel'skiĭ–Mann step** `u + t • (T u - u)` for a nonexpansive `T`, `t ∈ [0, 1]` and
a fixed point `y` of `T`, by [BC, Corollary 2.15][BC] as in (5.16) of the proof of
[BC, Theorem 5.15][BC] and (5.44) of the proof of [BC, Proposition 5.34][BC]:
`‖u + t • (T u - u) - y‖² ≤ ‖u - y‖² - t (1 - t) ‖T u - u‖²`. -/
theorem LipschitzWith.norm_add_smul_sub_sub_sq_le (hT : LipschitzWith 1 T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (u : H) {y : H} (hy : IsFixedPt T y) :
    ‖u + t • (T u - u) - y‖ ^ 2 ≤ ‖u - y‖ ^ 2 - t * (1 - t) * ‖T u - u‖ ^ 2 := by
  have e : u + t • (T u - u) - y = (1 - t) • (u - y) + t • (T u - y) := by
    rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
    abel
  rw [e, norm_one_sub_smul_add_smul_sq, sub_sub_sub_cancel_right, norm_sub_rev u (T u)]
  have h1 : ‖T u - y‖ ≤ ‖u - y‖ := by simpa [hy.eq] using hT.norm_sub_le u y
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) ht.1
  linarith

/-- One step of the **Krasnosel'skiĭ–Mann iteration** `x (k + 1) = x k + t k • (T (x k) - x k)`
for a nonexpansive `T`, `t k ∈ [0, 1]` and a fixed point `y` of `T`, (5.16) in the proof of
[BC, Theorem 5.15][BC]:
`‖x (k + 1) - y‖² ≤ ‖x k - y‖² - t k (1 - t k) ‖T (x k) - x k‖²`. -/
theorem krasnoselskiiMann_norm_sub_sq_le (hT : LipschitzWith 1 T) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) {y : H} (hy : IsFixedPt T y) (k : ℕ) :
    ‖x (k + 1) - y‖ ^ 2 ≤ ‖x k - y‖ ^ 2 - t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 := by
  rw [hx k]
  exact LipschitzWith.norm_add_smul_sub_sub_sq_le hT (ht k) (x k) hy

/-- The **Krasnosel'skiĭ–Mann iteration** for a nonexpansive `T` and `t k ∈ [0, 1]` is Fejér
monotone with respect to the fixed points of `T` [BC, Theorem 5.15][BC]. -/
theorem krasnoselskiiMann_fejerMonotone (hT : LipschitzWith 1 T) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) : FejerMonotone x (fixedPoints T) := by
  intro y hy k
  have h := krasnoselskiiMann_norm_sub_sq_le hT ht hx hy k
  have h0 : 0 ≤ t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 :=
    mul_nonneg (mul_nonneg (ht k).1 (sub_nonneg.2 (ht k).2)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- The residual of the **inexact Krasnosel'skiĭ–Mann iteration**
`x (k + 1) = x k + t k • (T (x k) + e k - x k)` grows by at most `2 t k ‖e k‖`:
`‖T (x (k + 1)) - x (k + 1)‖ ≤ ‖T (x k) - x k‖ + 2 t k ‖e k‖`, the inexact form of (5.17) in the
proof of [BC, Theorem 5.15][BC]. -/
theorem inexactKrasnoselskiiMann_norm_sub_succ_le (hT : LipschitzWith 1 T) {e : ℕ → H}
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) + e k - x k))
    (k : ℕ) : ‖T (x (k + 1)) - x (k + 1)‖ ≤ ‖T (x k) - x k‖ + 2 * (t k * ‖e k‖) := by
  set d := T (x k) - x k
  have hstep : x (k + 1) - x k = t k • (d + e k) := by
    rw [hx k, add_sub_cancel_left]
    simp only [d]
    abel_nf
  have e1 : T (x (k + 1)) - x (k + 1) =
      (T (x (k + 1)) - T (x k)) + (1 - t k) • d - t k • e k := by
    have e' : T (x (k + 1)) - x (k + 1) =
        (T (x (k + 1)) - T (x k)) + d - (x (k + 1) - x k) := by
      simp only [d]
      abel
    rw [e', hstep, sub_smul, one_smul, smul_add]
    abel
  have hLip : ‖T (x (k + 1)) - T (x k)‖ ≤ t k * ‖d‖ + t k * ‖e k‖ := by
    have := hT.norm_sub_le (x (k + 1)) (x k)
    rw [hstep, norm_smul, Real.norm_of_nonneg (ht k).1] at this
    simp only [NNReal.coe_one, one_mul] at this
    nlinarith [norm_add_le d (e k), (ht k).1]
  rw [e1]
  calc ‖T (x (k + 1)) - T (x k) + (1 - t k) • d - t k • e k‖
      ≤ ‖T (x (k + 1)) - T (x k)‖ + ‖(1 - t k) • d‖ + ‖t k • e k‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ t k * ‖d‖ + t k * ‖e k‖ + (1 - t k) * ‖d‖ + t k * ‖e k‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (ht k).2),
          Real.norm_of_nonneg (ht k).1]
        linarith
    _ = ‖d‖ + 2 * (t k * ‖e k‖) := by ring

/-- The residual `‖T (x k) - x k‖` of the **Krasnosel'skiĭ–Mann iteration** decreases, (5.17) in
the proof of [BC, Theorem 5.15][BC]. -/
theorem krasnoselskiiMann_norm_sub_succ_le (hT : LipschitzWith 1 T)
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) (k : ℕ) :
    ‖T (x (k + 1)) - x (k + 1)‖ ≤ ‖T (x k) - x k‖ := by
  simpa using inexactKrasnoselskiiMann_norm_sub_succ_le hT (e := 0) ht
    (fun k ↦ by simpa using hx k) k

/-- Summed form of `krasnoselskiiMann_norm_sub_sq_le`:
`∑_{k < N} t k (1 - t k) ‖T (x k) - x k‖² ≤ ‖x 0 - y‖² - ‖x N - y‖²`. -/
theorem krasnoselskiiMann_sum_le (hT : LipschitzWith 1 T) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) {y : H} (hy : IsFixedPt T y) (N : ℕ) :
    ∑ k ∈ range N, t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 ≤ ‖x 0 - y‖ ^ 2 - ‖x N - y‖ ^ 2 :=
  (sum_le_sum fun k _ ↦ by linarith [krasnoselskiiMann_norm_sub_sq_le hT ht hx hy k]).trans_eq
    (sum_range_sub' (fun k ↦ ‖x k - y‖ ^ 2) N)

/-- **Rate of the Krasnosel'skiĭ–Mann iteration** (not stated in [BC]; from the proof of
[BC, Theorem 5.15][BC]): for a nonexpansive `T`,
`t k ∈ [0, 1]` and a fixed point `y` of `T`, the residual satisfies
`‖T (x N) - x N‖² ∑_{k < N} t k (1 - t k) ≤ ‖x 0 - y‖²`, since it decreases
(`krasnoselskiiMann_norm_sub_succ_le`). For `t k = 1 / 2` this is
`‖T (x N) - x N‖ ≤ 2 ‖x 0 - y‖ / √N`. -/
theorem krasnoselskiiMann_norm_sub_sq_mul_sum_le (hT : LipschitzWith 1 T)
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) {y : H}
    (hy : IsFixedPt T y) (N : ℕ) :
    ‖T (x N) - x N‖ ^ 2 * ∑ k ∈ range N, t k * (1 - t k) ≤ ‖x 0 - y‖ ^ 2 := by
  have hanti : Antitone fun k ↦ ‖T (x k) - x k‖ :=
    antitone_nat_of_succ_le (krasnoselskiiMann_norm_sub_succ_le hT ht hx)
  have h1 : ‖T (x N) - x N‖ ^ 2 * ∑ k ∈ range N, t k * (1 - t k) ≤
      ∑ k ∈ range N, t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk : ‖T (x N) - x N‖ ^ 2 ≤ ‖T (x k) - x k‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hanti (mem_range.1 hk).le) 2
    have h0 : 0 ≤ t k * (1 - t k) := mul_nonneg (ht k).1 (sub_nonneg.2 (ht k).2)
    nlinarith
  linarith [krasnoselskiiMann_sum_le hT ht hx hy N, sq_nonneg ‖x N - y‖]

/-- For the **Krasnosel'skiĭ–Mann iteration** of a nonexpansive `T` with a fixed point, with
`t k ∈ [0, 1]` and `∑ t k (1 - t k) = ∞`, the residual `T (x k) - x k` tends to `0`
[BC, Theorem 5.15][BC]. -/
theorem krasnoselskiiMann_tendsto_sub (hT : LipschitzWith 1 T) (hfix : (fixedPoints T).Nonempty)
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k * (1 - t k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) :
    Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) := by
  obtain ⟨y, hy⟩ := hfix
  refine tendsto_zero_of_tendsto_norm_sq (squeeze_zero' (Eventually.of_forall fun N ↦ sq_nonneg _)
    ?_ ((tendsto_const_nhds (x := ‖x 0 - y‖ ^ 2)).div_atTop hsum))
  filter_upwards [hsum.eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ hN]
  exact krasnoselskiiMann_norm_sub_sq_mul_sum_le hT ht hx hy N

/-- **Krasnosel'skiĭ–Mann theorem** [BC, Theorem 5.15][BC], called Groetsch's theorem there: for a
nonexpansive `T` with a fixed point, `t k ∈ [0, 1]` and `∑ t k (1 - t k) = ∞`, the iteration
`x (k + 1) = x k + t k • (T (x k) - x k)` converges weakly to a fixed point of `T`. -/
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

/-- **Krasnosel'skiĭ–Mann theorem** in a proper space, for example in finite dimension (from
[BC, Theorem 5.15][BC]): the iteration converges in norm to a fixed point of `T`. -/
theorem krasnoselskiiMann_exists_tendsto [ProperSpace H] (hT : LipschitzWith 1 T)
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

section Averaged

variable {T : H → H} {x : ℕ → H} {α : ℝ} {ρ : ℕ → ℝ}

/-- For `α ≠ 0`, the map `u ↦ u + α⁻¹ • (T u - u)` has the same fixed points as `T`. -/
theorem fixedPoints_add_smul_sub {α : ℝ} (hα : α ≠ 0) (T : H → H) :
    fixedPoints (fun u ↦ u + α⁻¹ • (T u - u)) = fixedPoints T := by
  ext y
  simp only [mem_fixedPoints, IsFixedPt, add_eq_left, smul_eq_zero, inv_eq_zero, hα, false_or,
    sub_eq_zero]

/-- Relaxation parameters: if `α > 0` and `∑ ρ k (1 / α - ρ k) = ∞`, then
`∑ α ρ k (1 - α ρ k) = ∞`; the sums differ by the factor `α²`. -/
theorem tendsto_sum_mul_one_sub_mul_of_tendsto_sum {α : ℝ} (hα : 0 < α) {ρ : ℕ → ℝ}
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k)) atTop atTop) :
    Tendsto (fun N ↦ ∑ k ∈ range N, α * ρ k * (1 - α * ρ k)) atTop atTop := by
  have e : ∀ N, ∑ k ∈ range N, α * ρ k * (1 - α * ρ k) =
      α ^ 2 * ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k) := fun N ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    field_simp
  simp_rw [e]
  exact hsum.const_mul_atTop (by positivity)

/-- If `α > 0` and `ρ ∈ [0, 1 / α]`, then `α ρ ∈ [0, 1]`. -/
theorem mul_mem_Icc_of_mem_Icc_inv {α ρ : ℝ} (hα : 0 < α) (hρ : ρ ∈ Icc (0 : ℝ) α⁻¹) :
    α * ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hα.le hρ.1, (mul_le_mul_of_nonneg_left hρ.2 hα.le).trans_eq (mul_inv_cancel₀ hα.ne')⟩

/-- The relaxed Krasnosel'skiĭ–Mann iteration of an `α`-averaged `T` with relaxation
`ρ k ∈ [0, 1 / α]` is the Krasnosel'skiĭ–Mann iteration of `id + α⁻¹ (T - id)` with
`t k = α ρ k`. -/
private theorem krasnoselskiiMann_relax (hT : IsAveraged α T) (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) α⁻¹)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (T (x k) - x k)) :
    fixedPoints (fun u ↦ u + α⁻¹ • (T u - u)) = fixedPoints T ∧
      (∀ k, α * ρ k ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun N ↦ ∑ k ∈ range N, α * ρ k * (1 - α * ρ k)) atTop atTop ∧
      ∀ k, x (k + 1) = x k + (α * ρ k) • ((fun u ↦ u + α⁻¹ • (T u - u)) (x k) - x k) := by
  have hα := hT.1.1
  refine ⟨fixedPoints_add_smul_sub hα.ne' T, fun k ↦ mul_mem_Icc_of_mem_Icc_inv hα (hρ k),
    tendsto_sum_mul_one_sub_mul_of_tendsto_sum hα hsum, fun k ↦ ?_⟩
  rw [hx k, add_sub_cancel_left, smul_smul, mul_right_comm, mul_inv_cancel₀ hα.ne', one_mul]

/-- The residual of the **relaxed Krasnosel'skiĭ–Mann iteration of an averaged map** tends to `0`
[BC, Proposition 5.16 (ii)][BC]: if `T` is `α`-averaged with a fixed point, `ρ k ∈ [0, 1 / α]` and
`∑ ρ k (1 / α - ρ k) = ∞`, then `T (x k) - x k → 0` along
`x (k + 1) = x k + ρ k • (T (x k) - x k)`. -/
theorem IsAveraged.krasnoselskiiMann_tendsto_sub (hT : IsAveraged α T)
    (hfix : (fixedPoints T).Nonempty) (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) α⁻¹)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (T (x k) - x k)) :
    Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) := by
  obtain ⟨hfixR, ht, hsum', hx'⟩ := krasnoselskiiMann_relax hT hρ hsum hx
  rw [← hfixR] at hfix
  have h := (ConvexAnalysis.krasnoselskiiMann_tendsto_sub hT.lipschitzWith_add_smul_sub hfix ht
    hsum' hx').const_smul α
  rw [smul_zero] at h
  refine h.congr fun k ↦ ?_
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hT.1.1.ne', one_smul]

/-- **Relaxed Krasnosel'skiĭ–Mann iteration of an averaged map** [BC, Proposition 5.16][BC]: if
`T` is `α`-averaged with a fixed point, `ρ k ∈ [0, 1 / α]` and `∑ ρ k (1 / α - ρ k) = ∞`, then
`x (k + 1) = x k + ρ k • (T (x k) - x k)` converges weakly to a fixed point of `T`. The limiting
case `α = 1`, outside `ConvexAnalysis.IsAveraged`, is the Krasnosel'skiĭ–Mann theorem for a
nonexpansive `T`, `ConvexAnalysis.krasnoselskiiMann_exists_tendsto_toWeakSpace`. -/
theorem IsAveraged.krasnoselskiiMann_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hT : IsAveraged α T) (hfix : (fixedPoints T).Nonempty) (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) α⁻¹)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (T (x k) - x k)) :
    ∃ z ∈ fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨hfixR, ht, hsum', hx'⟩ := krasnoselskiiMann_relax hT hρ hsum hx
  rw [← hfixR] at hfix ⊢
  exact ConvexAnalysis.krasnoselskiiMann_exists_tendsto_toWeakSpace hT.lipschitzWith_add_smul_sub
    hfix ht hsum' hx'

/-- **Relaxed Krasnosel'skiĭ–Mann iteration of an averaged map** in a proper space, for example in
finite dimension (from [BC, Proposition 5.16][BC]): the iteration converges in norm to a fixed
point of `T`. -/
theorem IsAveraged.krasnoselskiiMann_exists_tendsto [ProperSpace H]
    (hT : IsAveraged α T) (hfix : (fixedPoints T).Nonempty) (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) α⁻¹)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (T (x k) - x k)) :
    ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) := by
  obtain ⟨hfixR, ht, hsum', hx'⟩ := krasnoselskiiMann_relax hT hρ hsum hx
  rw [← hfixR] at hfix ⊢
  exact ConvexAnalysis.krasnoselskiiMann_exists_tendsto hT.lipschitzWith_add_smul_sub hfix ht hsum'
    hx'

end Averaged

section FirmlyNonexpansive

variable {T : H → H} {x : ℕ → H}

/-- **Iteration of a firmly nonexpansive map** [BC, Example 5.18][BC]: if `T` is firmly
nonexpansive and has a fixed point, then `x (k + 1) = T (x k)` converges weakly to a fixed point of
`T`. This is the averaged case `α = 1 / 2`; it applies to `T = prox f` (the proximal point
method). -/
theorem IsFirmlyNonexpansive.picard_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hT : IsFirmlyNonexpansive T) (hfix : (fixedPoints T).Nonempty)
    (hx : ∀ k, x (k + 1) = T (x k)) :
    ∃ z ∈ fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  hT.isAveraged.picard_exists_tendsto_toWeakSpace hfix hx

/-- **Iteration of a firmly nonexpansive map** in a proper space, for example in finite dimension
(from [BC, Example 5.18][BC]): the iteration `x (k + 1) = T (x k)` converges in norm to a fixed
point of `T`. -/
theorem IsFirmlyNonexpansive.picard_exists_tendsto [ProperSpace H]
    (hT : IsFirmlyNonexpansive T) (hfix : (fixedPoints T).Nonempty)
    (hx : ∀ k, x (k + 1) = T (x k)) : ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) :=
  hT.isAveraged.picard_exists_tendsto hfix hx

end FirmlyNonexpansive

end Hilbert

end ConvexAnalysis
