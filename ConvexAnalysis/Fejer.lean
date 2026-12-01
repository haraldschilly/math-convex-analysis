/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.WeakConvergence
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Fejér monotone sequences and fixed point iterations

A sequence is Fejér monotone with respect to a set `C` if no step moves it away from a point of
`C`. Such sequences are bounded, and they converge weakly to a point of `C` as soon as their weak
cluster points lie in `C`. With the demiclosedness principle this gives the weak convergence of
the Picard iteration of averaged maps and of the Krasnosel'skiĭ–Mann iteration of nonexpansive
maps in Hilbert spaces, and convergence in norm in finite dimension.

## Main definitions

* `ConvexAnalysis.FejerMonotone x C`: the sequence `x` is Fejér monotone with respect to `C`,
  `‖x (k + 1) - z‖ ≤ ‖x k - z‖` for every `z ∈ C` and every `k`.
* `ConvexAnalysis.IsAveraged α T`: `T` is `α`-averaged, `α ∈ (0, 1)` and
  `‖T u - T v‖² ≤ ‖u - v‖² - (1 - α) / α ‖(u - T u) - (v - T v)‖²` [BC, Proposition 4.35][BC].
* `ConvexAnalysis.IsFirmlyNonexpansive T`: `‖T u - T v‖² ≤ ⟪T u - T v, u - v⟫`
  [BC, Definition 4.1][BC].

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
  (`ConvexAnalysis.krasnoselskiiMann_exists_tendsto_toWeakSpace`), in finite dimension in norm
  (`ConvexAnalysis.krasnoselskiiMann_exists_tendsto`).
* `ConvexAnalysis.norm_one_sub_smul_add_smul_sq`: the identity
  `‖(1 - t) u + t v‖² = (1 - t) ‖u‖² + t ‖v‖² - t (1 - t) ‖u - v‖²` behind it.

For an `α`-**averaged** map `T` with a fixed point:

* `ConvexAnalysis.IsAveraged.of_norm_sub_sq_le_sub`: the inequality with any constant `κ > 0` in
  place of `(1 - α) / α` makes `T` `1 / (1 + κ)`-averaged; `ConvexAnalysis.isAveraged_iff` unfolds
  the definition.
* the Picard iteration satisfies `‖x (k + 1) - y‖² ≤ ‖x k - y‖² - (1 - α) / α ‖x (k + 1) - x k‖²`
  for every fixed point `y` (`ConvexAnalysis.IsAveraged.picard_norm_sub_sq_le`), so
  `‖x (k + 1) - x k‖²` is summable (`ConvexAnalysis.IsAveraged.picard_summable_norm_sub_sq`);
* `ConvexAnalysis.IsAveraged.picard_exists_tendsto_toWeakSpace`: `x` converges weakly to a fixed
  point of `T`, in norm in a proper space (`ConvexAnalysis.IsAveraged.picard_exists_tendsto`);
* `ConvexAnalysis.IsAveraged.krasnoselskiiMann_exists_tendsto_toWeakSpace`: so does the relaxed
  iteration `x (k + 1) = x k + ρ k • (T (x k) - x k)` with `ρ k ∈ [0, 1 / α]` and
  `∑ ρ k (1 / α - ρ k) = ∞`, in finite dimension in norm
  (`ConvexAnalysis.IsAveraged.krasnoselskiiMann_exists_tendsto`), since `id + α⁻¹ (T - id)` is
  nonexpansive (`ConvexAnalysis.IsAveraged.lipschitzWith_add_smul_sub`).
* **Firmly nonexpansive** maps, such as `prox f`, are the `1 / 2`-averaged maps
  (`ConvexAnalysis.IsFirmlyNonexpansive.isAveraged`); with `T` also `id - T` is firmly
  nonexpansive (`ConvexAnalysis.isFirmlyNonexpansive_id_sub_iff`), the reflection `2 T - id` is
  nonexpansive (`ConvexAnalysis.IsFirmlyNonexpansive.lipschitzWith_two_smul_sub`), and the Picard
  iteration converges (`ConvexAnalysis.IsFirmlyNonexpansive.picard_exists_tendsto_toWeakSpace`,
  `ConvexAnalysis.IsFirmlyNonexpansive.picard_exists_tendsto`).

## Implementation notes

Mathlib has no averaged or firmly nonexpansive maps, and no open pull request defines them (searched
on 2026-12-01). `IsAveraged` is parameterized by `α` as in [BC]; the results on Picard iterations
need only the inequality, so it is stated in normed groups.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 2, 4 and 5.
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

/-- If `c b k ≤ a k - a (k + 1)` with `c > 0`, `b ≥ 0` and `a ≥ 0`, then `b` is summable: the sums
`c ∑_{k < N} b k` telescope to at most `a 0`. -/
theorem summable_of_mul_le_sub {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ k, 0 ≤ b k)
    (ha : ∀ k, 0 ≤ a k) (hab : ∀ k, c * b k ≤ a k - a (k + 1)) : Summable b := by
  have hsum : ∀ N, c * ∑ k ∈ range N, b k ≤ a 0 - a N := fun N ↦ by
    rw [mul_sum, ← sum_range_sub']
    exact sum_le_sum fun k _ ↦ hab k
  refine summable_of_sum_range_le hb (c := a 0 / c) fun N ↦ ?_
  rw [le_div_iff₀ hc]
  linarith [hsum N, ha N]

/-- A sequence with summable squared norms tends to `0`. -/
theorem tendsto_zero_of_summable_norm_sq {E : Type*} [SeminormedAddCommGroup E] {v : ℕ → E}
    (h : Summable fun k ↦ ‖v k‖ ^ 2) : Tendsto v atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_norm_sq h.tendsto_atTop_zero

section Picard

variable {E : Type*} [NormedAddCommGroup E] {T : E → E} {x : ℕ → E} {κ α : ℝ}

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

/-- A map with `‖T u - T v‖² ≤ ‖u - v‖² - κ ‖(u - T u) - (v - T v)‖²` for some `κ ≥ 0` is
nonexpansive. -/
theorem lipschitzWith_of_norm_sub_sq_le_sub (hκ : 0 ≤ κ)
    (hT : ∀ u v, ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - κ * ‖u - T u - (v - T v)‖ ^ 2) :
    LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  nlinarith [hT u v, mul_nonneg hκ (sq_nonneg ‖u - T u - (v - T v)‖)]

/-- A map `T` is **`α`-averaged** if `α ∈ (0, 1)` and
`‖T u - T v‖² ≤ ‖u - v‖² - (1 - α) / α ‖(u - T u) - (v - T v)‖²` for all `u` and `v`. In a Hilbert
space these are the maps `(1 - α) id + α R` with a nonexpansive `R` ([BC, Definition 4.33][BC],
characterized by [BC, Proposition 4.35][BC];
`ConvexAnalysis.IsAveraged.lipschitzWith_add_smul_sub`). Here the inequality is the definition,
which makes sense in every normed group. -/
def IsAveraged (α : ℝ) (T : E → E) : Prop :=
  α ∈ Set.Ioo 0 1 ∧
    ∀ u v, ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - (1 - α) / α * ‖u - T u - (v - T v)‖ ^ 2

/-- The unfolding of `ConvexAnalysis.IsAveraged`. -/
theorem isAveraged_iff : IsAveraged α T ↔ α ∈ Set.Ioo 0 1 ∧
    ∀ u v, ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - (1 - α) / α * ‖u - T u - (v - T v)‖ ^ 2 :=
  Iff.rfl

/-- The inequality of an `α`-averaged map. -/
theorem IsAveraged.norm_sub_sq_le (hT : IsAveraged α T) (u v : E) :
    ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - (1 - α) / α * ‖u - T u - (v - T v)‖ ^ 2 :=
  hT.2 u v

/-- The constant `(1 - α) / α` of an `α`-averaged map is positive. -/
theorem IsAveraged.one_sub_div_pos (hT : IsAveraged α T) : 0 < (1 - α) / α :=
  div_pos (sub_pos.2 hT.1.2) hT.1.1

/-- A map with `‖T u - T v‖² ≤ ‖u - v‖² - κ ‖(u - T u) - (v - T v)‖²`, `κ > 0`, is
`1 / (1 + κ)`-averaged. -/
theorem IsAveraged.of_norm_sub_sq_le_sub (hκ : 0 < κ)
    (hT : ∀ u v, ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - κ * ‖u - T u - (v - T v)‖ ^ 2) :
    IsAveraged (1 + κ)⁻¹ T := by
  have h1 : (0 : ℝ) < 1 + κ := by linarith
  refine ⟨⟨inv_pos.2 h1, inv_lt_one_of_one_lt₀ (by linarith)⟩, fun u v ↦ ?_⟩
  have e : (1 - (1 + κ)⁻¹) / (1 + κ)⁻¹ = κ := by
    field_simp
    ring
  rw [e]
  exact hT u v

/-- An averaged map is nonexpansive. -/
theorem IsAveraged.lipschitzWith (hT : IsAveraged α T) : LipschitzWith 1 T :=
  lipschitzWith_of_norm_sub_sq_le_sub hT.one_sub_div_pos.le hT.2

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

/-- `‖(1 - t) • u + t • v‖² = (1 - t) ‖u‖² + t ‖v‖² - t (1 - t) ‖u - v‖²`
[BC, Corollary 2.15][BC]. -/
theorem norm_one_sub_smul_add_smul_sq (t : ℝ) (u v : H) :
    ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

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

/-- One step of the **Krasnosel'skiĭ–Mann iteration** `x (k + 1) = x k + t k • (T (x k) - x k)`
for a nonexpansive `T`, `t k ∈ [0, 1]` and a fixed point `y` of `T` [BC, Proposition 4.35][BC], as
in the proof of [BC, Theorem 5.15][BC]:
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
monotone with respect to the fixed points of `T` [BC, Theorem 5.15][BC]. -/
theorem krasnoselskiiMann_fejerMonotone (hT : LipschitzWith 1 T) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) : FejerMonotone x (fixedPoints T) := by
  intro y hy k
  have h := krasnoselskiiMann_norm_sub_sq_le hT ht hx hy k
  have h0 : 0 ≤ t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 :=
    mul_nonneg (mul_nonneg (ht k).1 (sub_nonneg.2 (ht k).2)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- The residual `‖T (x k) - x k‖` of the **Krasnosel'skiĭ–Mann iteration** decreases
(from the proof of [BC, Theorem 5.15][BC]). -/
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

/-- **Krasnosel'skiĭ–Mann theorem** in finite dimension (from [BC, Theorem 5.15][BC]): the iteration
converges in norm to a fixed point of `T`. -/
theorem krasnoselskiiMann_exists_tendsto [FiniteDimensional ℝ H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k * (1 - t k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) - x k)) :
    ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ := krasnoselskiiMann_exists_tendsto_toWeakSpace hT hfix ht hsum hx
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

end KrasnoselskiiMann

section Averaged

variable {T : H → H} {x : ℕ → H} {α : ℝ} {ρ : ℕ → ℝ}

/-- An `α`-averaged map is a relaxation of a nonexpansive map: `R = id + α⁻¹ (T - id)` is
nonexpansive, so `T = (1 - α) id + α R` [BC, Proposition 4.35][BC]. -/
theorem IsAveraged.lipschitzWith_add_smul_sub (hT : IsAveraged α T) :
    LipschitzWith 1 fun u ↦ u + α⁻¹ • (T u - u) := by
  set κ := (1 - α) / α
  have hκ : 0 ≤ κ := hT.one_sub_div_pos.le
  have e : α⁻¹ = 1 + κ := by
    simp only [κ]
    field_simp [hT.1.1.ne']
    ring
  rw [e]
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h := hT.2 u v
  have e1 : T u - T v = (u - v) + (T u - u - (T v - v)) := by abel
  have e2 : u - T u - (v - T v) = -(T u - u - (T v - v)) := by abel
  have e3 : u + (1 + κ) • (T u - u) - (v + (1 + κ) • (T v - v)) =
      (u - v) + (1 + κ) • (T u - u - (T v - v)) := by module
  rw [e1, e2, norm_neg, norm_add_sq_real] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [e3, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_of_nonneg (by linarith)]
  -- `2 ⟪u - v, d⟫ ≤ -(1 + κ) ‖d‖²` for `d = (T u - u) - (T v - v)`
  have h2 : 2 * ⟪u - v, T u - u - (T v - v)⟫_ℝ ≤ -(1 + κ) * ‖T u - u - (T v - v)‖ ^ 2 := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + κ by linarith)]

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
  refine ⟨?_, fun k ↦ ⟨mul_nonneg hα.le (hρ k).1, ?_⟩, ?_, fun k ↦ ?_⟩
  · ext y
    simp only [mem_fixedPoints, IsFixedPt, add_eq_left, smul_eq_zero, inv_eq_zero, hα.ne',
      false_or, sub_eq_zero]
  · calc α * ρ k ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left (hρ k).2 hα.le
      _ = 1 := mul_inv_cancel₀ hα.ne'
  · have e : ∀ N, ∑ k ∈ range N, α * ρ k * (1 - α * ρ k) =
        α ^ 2 * ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k) := fun N ↦ by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      field_simp
    simp_rw [e]
    exact hsum.const_mul_atTop (by positivity)
  · rw [hx k, add_sub_cancel_left, smul_smul, mul_right_comm, mul_inv_cancel₀ hα.ne', one_mul]

/-- **Relaxed Krasnosel'skiĭ–Mann iteration of an averaged map** [BC, Proposition 5.16][BC]: if
`T` is `α`-averaged with a fixed point, `ρ k ∈ [0, 1 / α]` and `∑ ρ k (1 / α - ρ k) = ∞`, then
`x (k + 1) = x k + ρ k • (T (x k) - x k)` converges weakly to a fixed point of `T`. For a
nonexpansive `T` (`α = 1`) this is `krasnoselskiiMann_exists_tendsto_toWeakSpace`. -/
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

/-- **Relaxed Krasnosel'skiĭ–Mann iteration of an averaged map** in finite dimension
(from [BC, Proposition 5.16][BC]): the iteration converges in norm to a fixed point of `T`. -/
theorem IsAveraged.krasnoselskiiMann_exists_tendsto [FiniteDimensional ℝ H]
    (hT : IsAveraged α T) (hfix : (fixedPoints T).Nonempty) (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) α⁻¹)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (T (x k) - x k)) :
    ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ := hT.krasnoselskiiMann_exists_tendsto_toWeakSpace hfix hρ hsum hx
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

end Averaged

section FirmlyNonexpansive

variable {T : H → H} {x : ℕ → H}

/-- If `‖a‖² ≤ ⟪a, b⟫`, then `‖a‖ ≤ ‖b‖`: the inequality of a firmly nonexpansive map implies
nonexpansiveness. -/
theorem norm_le_norm_of_sq_le_inner {a b : H} (h : ‖a‖ ^ 2 ≤ ⟪a, b⟫_ℝ) : ‖a‖ ≤ ‖b‖ := by
  have h' := h.trans (real_inner_le_norm a b)
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · nlinarith

/-- `‖a‖² ≤ ⟪a, b⟫` iff `‖b - a‖² ≤ ⟪b - a, b⟫`: with `a = T u - T v` and `b = u - v`, the
inequality of a firmly nonexpansive map holds for `T` iff it holds for `id - T`. -/
theorem sq_norm_le_inner_iff_sq_norm_sub_le_inner {a b : H} :
    ‖a‖ ^ 2 ≤ ⟪a, b⟫_ℝ ↔ ‖b - a‖ ^ 2 ≤ ⟪b - a, b⟫_ℝ := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm b a]
  constructor <;> intro h <;> linarith

/-- A map `T` is **firmly nonexpansive** if `‖T u - T v‖² ≤ ⟪T u - T v, u - v⟫` for all `u` and `v`
[BC, Definition 4.1][BC]; for example `prox f`
(`ConvexAnalysis.ConvexFun.isFirmlyNonexpansive_prox`) and the resolvent of a maximal monotone
operator (`ConvexAnalysis.IsMaximalMonotone.isFirmlyNonexpansive_resolventMap`). -/
def IsFirmlyNonexpansive (T : H → H) : Prop :=
  ∀ u v, ‖T u - T v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫_ℝ

/-- The unfolding of `ConvexAnalysis.IsFirmlyNonexpansive`. -/
theorem isFirmlyNonexpansive_iff :
    IsFirmlyNonexpansive T ↔ ∀ u v, ‖T u - T v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫_ℝ :=
  Iff.rfl

/-- A firmly nonexpansive map is `1 / 2`-averaged:
`‖T u - T v‖² ≤ ‖u - v‖² - ‖(u - T u) - (v - T v)‖²` [BC, Proposition 4.4, Remark 4.34][BC]. -/
theorem IsFirmlyNonexpansive.isAveraged (hT : IsFirmlyNonexpansive T) : IsAveraged (1 / 2) T := by
  refine ⟨by norm_num, fun u v ↦ ?_⟩
  rw [show (1 - 1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, one_mul]
  have e : u - T u - (v - T v) = (u - v) - (T u - T v) := by abel
  rw [e, norm_sub_sq_real (u - v), real_inner_comm (T u - T v)]
  linarith [hT u v]

/-- A firmly nonexpansive map is nonexpansive. -/
theorem IsFirmlyNonexpansive.lipschitzWith (hT : IsFirmlyNonexpansive T) : LipschitzWith 1 T :=
  hT.isAveraged.lipschitzWith

/-- `T` is firmly nonexpansive iff `id - T` is [BC, Proposition 4.4][BC]. -/
theorem isFirmlyNonexpansive_id_sub_iff :
    IsFirmlyNonexpansive (fun u ↦ u - T u) ↔ IsFirmlyNonexpansive T := by
  refine forall₂_congr fun u v ↦ ?_
  rw [show u - T u - (v - T v) = (u - v) - (T u - T v) by abel,
    ← sq_norm_le_inner_iff_sq_norm_sub_le_inner]

/-- If `T` is firmly nonexpansive, so is `id - T` [BC, Proposition 4.4][BC]. -/
theorem IsFirmlyNonexpansive.id_sub (hT : IsFirmlyNonexpansive T) :
    IsFirmlyNonexpansive fun u ↦ u - T u :=
  isFirmlyNonexpansive_id_sub_iff.2 hT

/-- For a firmly nonexpansive `T`, the reflection `2 T - id` is nonexpansive
[BC, Proposition 4.4][BC]: the case `α = 1 / 2` of
`ConvexAnalysis.IsAveraged.lipschitzWith_add_smul_sub`. -/
theorem IsFirmlyNonexpansive.lipschitzWith_two_smul_sub (hT : IsFirmlyNonexpansive T) :
    LipschitzWith 1 fun y ↦ (2 : ℝ) • T y - y := by
  have e : (fun y ↦ (2 : ℝ) • T y - y) = fun u ↦ u + (1 / 2 : ℝ)⁻¹ • (T u - u) := by
    funext u
    rw [one_div, inv_inv]
    module
  rw [e]
  exact hT.isAveraged.lipschitzWith_add_smul_sub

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

/-- **Iteration of a firmly nonexpansive map** in finite dimension (from [BC, Example 5.18][BC]):
the iteration `x (k + 1) = T (x k)` converges in norm to a fixed point of `T`. -/
theorem IsFirmlyNonexpansive.picard_exists_tendsto [FiniteDimensional ℝ H]
    (hT : IsFirmlyNonexpansive T) (hfix : (fixedPoints T).Nonempty)
    (hx : ∀ k, x (k + 1) = T (x k)) : ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) :=
  hT.isAveraged.picard_exists_tendsto hfix hx

end FirmlyNonexpansive

end Hilbert

end ConvexAnalysis
