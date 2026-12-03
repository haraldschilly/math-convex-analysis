/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Fejer

/-!
# Quasi-Fejér monotone sequences and the inexact Krasnosel'skiĭ–Mann iteration

A sequence is quasi-Fejér monotone with respect to a set `C` if each step moves it away from a
point of `C` by at most a summable error. Such sequences keep the main properties of Fejér
monotone sequences: they are bounded, their distances to the points of `C` converge, and they
converge weakly to a point of `C` iff their weak sequential cluster points lie in `C`. The main
application is the Krasnosel'skiĭ–Mann iteration with errors in the evaluation of the operator.

## Main definitions

* `ConvexAnalysis.QuasiFejerMonotone x C`: for every `z ∈ C` there are summable errors `ε k ≥ 0`
  with `‖x (k + 1) - z‖² ≤ ‖x k - z‖² + ε k` [BC, Definition 5.32][BC].

## Main statements

* `ConvexAnalysis.exists_tendsto_and_summable_of_succ_le`: the deterministic lemma
  [BC, Lemma 5.31][BC]: if `α, β, γ, ε ≥ 0`, `∑ γ k < ∞`, `∑ ε k < ∞` and
  `α (k + 1) ≤ (1 + γ k) α k - β k + ε k`, then `α` converges and `∑ β k < ∞`.
* `ConvexAnalysis.FejerMonotone.quasiFejerMonotone`: Fejér monotone sequences are quasi-Fejér
  monotone; `ConvexAnalysis.quasiFejerMonotone_of_norm_sub_le`: so are sequences with
  `‖x (k + 1) - z‖ ≤ ‖x k - z‖ + ε k`.
* For a quasi-Fejér monotone sequence [BC, Theorem 5.33][BC]:
  `ConvexAnalysis.QuasiFejerMonotone.tendsto_norm_sub` (`‖x k - z‖` converges for `z ∈ C`),
  `ConvexAnalysis.QuasiFejerMonotone.isBounded_range`,
  `ConvexAnalysis.QuasiFejerMonotone.exists_tendsto_toWeakSpace` (weak convergence to a point of `C`
  if every weak sequential cluster point lies in `C`; the converse is
  `ConvexAnalysis.QuasiFejerMonotone.exists_tendsto_toWeakSpace_iff`), and in a proper space
  `ConvexAnalysis.QuasiFejerMonotone.exists_tendsto` (convergence in norm).
* `ConvexAnalysis.tendsto_infDist_of_norm_sub_sq_le`: `d_C (x k)` converges if the errors do not
  depend on the point of `C` [BC, Theorem 5.33 (iii)][BC];
  `ConvexAnalysis.quasiFejerMonotone_neg_one_pow_smul` shows that this hypothesis cannot be dropped.
* The **inexact Krasnosel'skiĭ–Mann iteration** `x (k + 1) = x k + λ k • (T (x k) + e k - x k)` for
  a nonexpansive `T` with a fixed point, `λ k ∈ [0, 1]`, `∑ λ k (1 - λ k) = ∞` and
  `∑ λ k ‖e k‖ < ∞` [BC, Proposition 5.34][BC]: it is quasi-Fejér monotone with respect to the
  fixed points (`ConvexAnalysis.inexactKrasnoselskiiMann_quasiFejerMonotone`), the residual tends to
  `0` (`ConvexAnalysis.inexactKrasnoselskiiMann_tendsto_sub`), and `x` converges weakly to a fixed
  point (`ConvexAnalysis.inexactKrasnoselskiiMann_exists_tendsto_toWeakSpace`), in norm in a proper
  space (`ConvexAnalysis.inexactKrasnoselskiiMann_exists_tendsto`).
* The same for the relaxed iteration of an `α`-**averaged** map with `ρ k ∈ [0, 1 / α]`,
  `∑ ρ k (1 / α - ρ k) = ∞` and `∑ ρ k ‖e k‖ < ∞`:
  `ConvexAnalysis.IsAveraged.inexactKrasnoselskiiMann_exists_tendsto_toWeakSpace` and
  `ConvexAnalysis.IsAveraged.inexactKrasnoselskiiMann_exists_tendsto`.

## Implementation notes

**The errors depend on the point.** [BC, Definition 5.32][BC] lets the errors `ε` depend on
`z ∈ C`, and so does `ConvexAnalysis.QuasiFejerMonotone`. Under this definition the convergence
of `d_C (x k)` claimed in [BC, Theorem 5.33 (iii)][BC] fails: its proof takes the infimum over
`z ∈ C` of `‖x (k + 1) - z‖² ≤ ‖x k - z‖² + ε k`, which needs the same `ε` for all `z`. For an
orthonormal sequence `e`, the sequence `(-1)ᵏ e k` is quasi-Fejér monotone with respect to
`C = {0} ∪ {e j | j ∈ ℕ}` while `d_C` alternates between `0` and `1`
(`ConvexAnalysis.quasiFejerMonotone_neg_one_pow_smul`). The same sequence is a counterexample for
the closed convex hull of `C` (not formalized). Here the convergence of `d_C (x k)` is proved for
errors independent of `z` (`ConvexAnalysis.tendsto_infDist_of_norm_sub_sq_le`). In finite
dimension `d_C (x k)` converges also for errors that depend on `z`, since the component of `x k`
in the span of `C - C` converges (not formalized).

**The averaged form** is not stated in [BC]: it is [BC, Proposition 5.34][BC] for the nonexpansive
map `id + α⁻¹ (T - id)` with `λ k = α ρ k` and errors `α⁻¹ e k`, the reduction of
[BC, Proposition 5.16][BC].

**Exact iterations.** For `e = 0` the inexact theorems give the Krasnosel'skiĭ–Mann theorems of
`Fejer.lean` with the same hypotheses. Those stay where they are, since they come with the rate
`ConvexAnalysis.krasnoselskiiMann_norm_sub_sq_mul_sum_le` and are imported by the splitting
methods; the one-step inequality `ConvexAnalysis.LipschitzWith.norm_add_smul_sub_sub_sq_le` is
shared.

**Not formalized:** the nonlinear ergodic theorems of [BC, Section 5.5][BC] (Theorem 5.36 and
Corollary 5.37 on sequences close to a quasi-Fejér sequence and on moving averages).

**Mathlib.** Mathlib has no Fejér or quasi-Fejér monotone sequences and no Krasnosel'skiĭ–Mann
iteration, and no open Mathlib PR proposes them (searched on 2026-12-03 for Fejer, Fejér,
quasi-Fejer, Krasnoselskii, Krasnoselskii-Mann, Mann iteration, nonexpansive, fixed point
iteration, averaged operator, Robbins Siegmund, almost supermartingale). The deterministic lemma
[BC, Lemma 5.31][BC] is not in Mathlib; `StochasticGradient.lean` proves the stochastic
Robbins–Siegmund lemma through martingales, a different route. optlib and ReasBook have no
quasi-Fejér sequences.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Section 5.4.

## Tags

quasi-Fejér monotone sequence, Fejér monotone sequence, inexact Krasnosel'skiĭ–Mann iteration,
nonexpansive map, averaged map, weak convergence, summable errors
-/

@[expose] public section

open Set Filter Topology Bornology Finset Function Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### The deterministic lemma -/

section Lemma

/-- [BC, Lemma 5.31][BC] for `γ = 0`. -/
private theorem exists_tendsto_and_summable_of_succ_le_sub_add {α β ε : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) (hε : ∀ k, 0 ≤ ε k) (hεs : Summable ε)
    (h : ∀ k, α (k + 1) ≤ α k - β k + ε k) :
    (∃ a, Tendsto α atTop (𝓝 a)) ∧ Summable β := by
  set w : ℕ → ℝ := fun k ↦ α k + ∑ j ∈ range k, β j - ∑ j ∈ range k, ε j with hw_def
  have hw : Antitone w := antitone_nat_of_succ_le fun k ↦ by
    simp only [w, sum_range_succ]
    linarith [h k]
  have hεle : ∀ k, ∑ j ∈ range k, ε j ≤ ∑' j, ε j := fun k ↦
    hεs.sum_le_tsum _ fun j _ ↦ hε j
  have hwb : ∀ k, -∑' j, ε j ≤ w k := fun k ↦ by
    have := sum_nonneg fun j (_ : j ∈ range k) ↦ hβ j
    simp only [w]
    linarith [hα k, hεle k]
  have hβs : Summable β := summable_of_sum_range_le hβ (c := α 0 + ∑' j, ε j) fun k ↦ by
    have h0 := hw (Nat.zero_le k)
    simp only [w, range_zero, sum_empty] at h0
    linarith [hα k, hεle k]
  refine ⟨⟨(⨅ k, w k) - ∑' j, β j + ∑' j, ε j, ?_⟩, hβs⟩
  have hwt := tendsto_atTop_ciInf hw ⟨_, by rintro _ ⟨k, rfl⟩; exact hwb k⟩
  exact ((hwt.sub hβs.hasSum.tendsto_sum_nat).add hεs.hasSum.tendsto_sum_nat).congr fun k ↦ by
    simp only [w]
    ring

/-- **The deterministic Robbins–Siegmund lemma** [BC, Lemma 5.31][BC]: let `α, β, γ, ε ≥ 0` with
`∑ γ k < ∞` and `∑ ε k < ∞`, and `α (k + 1) ≤ (1 + γ k) α k - β k + ε k` for all `k`. Then `α`
converges and `∑ β k < ∞`. -/
theorem exists_tendsto_and_summable_of_succ_le {α β γ ε : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hβ : ∀ k, 0 ≤ β k) (hγ : ∀ k, 0 ≤ γ k) (hε : ∀ k, 0 ≤ ε k) (hγs : Summable γ)
    (hεs : Summable ε) (h : ∀ k, α (k + 1) ≤ (1 + γ k) * α k - β k + ε k) :
    (∃ a, Tendsto α atTop (𝓝 a)) ∧ Summable β := by
  -- `α k ≤ π k (α 0 + ∑_{j < k} ε j)` with `π k = ∏_{j < k} (1 + γ j) ≤ exp (∑ γ)`
  set π : ℕ → ℝ := fun k ↦ ∏ j ∈ range k, (1 + γ j) with hπ
  have hπsucc : ∀ k, π (k + 1) = π k * (1 + γ k) := fun k ↦ prod_range_succ _ _
  have hπ1 : ∀ k, 1 ≤ π k := by
    intro k
    induction k with
    | zero => simp [hπ]
    | succ k ih => rw [hπsucc]; nlinarith [hγ k]
  have hπle : ∀ k, π k ≤ Real.exp (∑' j, γ j) := by
    intro k
    calc π k ≤ ∏ j ∈ range k, Real.exp (γ j) :=
          prod_le_prod₀ (fun j _ ↦ by linarith [hγ j]) fun j _ ↦ by
            linarith [Real.add_one_le_exp (γ j)]
      _ = Real.exp (∑ j ∈ range k, γ j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' j, γ j) := Real.exp_le_exp.2 (hγs.sum_le_tsum _ fun j _ ↦ hγ j)
  have hbound : ∀ k, α k ≤ π k * (α 0 + ∑ j ∈ range k, ε j) := by
    intro k
    induction k with
    | zero => simp [hπ]
    | succ k ih =>
      rw [hπsucc, sum_range_succ]
      have h1 : (1 + γ k) * α k ≤ (1 + γ k) * (π k * (α 0 + ∑ j ∈ range k, ε j)) :=
        mul_le_mul_of_nonneg_left ih (by linarith [hγ k])
      have h2 : ε k ≤ π k * (1 + γ k) * ε k := by
        have : 1 ≤ π k * (1 + γ k) := by rw [← hπsucc]; exact hπ1 _
        nlinarith [hε k]
      nlinarith [h k, hβ k]
  set M := Real.exp (∑' j, γ j) * (α 0 + ∑' j, ε j)
  have hM : ∀ k, α k ≤ M := fun k ↦ by
    refine (hbound k).trans (mul_le_mul (hπle k) ?_ ?_ (Real.exp_pos _).le)
    · linarith [hεs.sum_le_tsum (range k) fun j _ ↦ hε j]
    · linarith [hα 0, sum_nonneg fun j (_ : j ∈ range k) ↦ hε j]
  refine exists_tendsto_and_summable_of_succ_le_sub_add hα hβ
    (fun k ↦ add_nonneg (mul_nonneg (hγ k) ((hα 0).trans (hM 0))) (hε k))
    ((hγs.mul_right M).add hεs) fun k ↦ ?_
  nlinarith [h k, hM k, hγ k]

/-- If `∑ a k = ∞` with `a ≥ 0`, `∑ a k b k < ∞` and `b k → ρ`, then `ρ ≤ 0`. -/
private theorem nonpos_of_summable_mul {a b : ℕ → ℝ} {ρ : ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, a k) atTop atTop) (hab : Summable fun k ↦ a k * b k)
    (hb : Tendsto b atTop (𝓝 ρ)) : ρ ≤ 0 := by
  by_contra hρ
  push Not at hρ
  have hs : Summable a := by
    refine Summable.of_norm_bounded_eventually_nat (hab.mul_left (2 / ρ)) ?_
    filter_upwards [hb.eventually (lt_mem_nhds (half_lt_self hρ))] with k hk
    rw [Real.norm_of_nonneg (ha k), div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith [ha k]
  exact not_tendsto_nhds_of_tendsto_atTop hsum _ hs.hasSum.tendsto_sum_nat

end Lemma

/-! ### Quasi-Fejér monotone sequences -/

section Normed

variable {H : Type*} [NormedAddCommGroup H]

/-- A sequence `x` is **quasi-Fejér monotone** with respect to a set `C`
[BC, Definition 5.32][BC] (there for nonempty `C`) if for every `z ∈ C` there are summable errors
`ε k ≥ 0` with `‖x (k + 1) - z‖² ≤ ‖x k - z‖² + ε k` for all `k`. The errors may depend on `z`. -/
def QuasiFejerMonotone (x : ℕ → H) (C : Set H) : Prop :=
  ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
    ∀ k, ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ε k

variable {x : ℕ → H} {C D : Set H} {z : H}

/-- A Fejér monotone sequence is quasi-Fejér monotone, with errors `0`. -/
theorem FejerMonotone.quasiFejerMonotone (h : FejerMonotone x C) : QuasiFejerMonotone x C :=
  fun z hz ↦ ⟨0, fun _ ↦ le_rfl, summable_zero, fun k ↦ by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (h z hz k) 2⟩

/-- A sequence that is quasi-Fejér monotone with respect to `C` is so with respect to every
subset. -/
theorem QuasiFejerMonotone.mono (h : QuasiFejerMonotone x C) (hDC : D ⊆ C) :
    QuasiFejerMonotone x D :=
  fun z hz ↦ h z (hDC hz)

/-- For a quasi-Fejér monotone sequence and `z ∈ C`, `‖x k - z‖` converges
[BC, Theorem 5.33 (i)][BC]. -/
theorem QuasiFejerMonotone.tendsto_norm_sub (h : QuasiFejerMonotone x C) (hz : z ∈ C) :
    ∃ a, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 a) := by
  obtain ⟨ε, hε, hεs, hle⟩ := h z hz
  obtain ⟨⟨a, ha⟩, -⟩ := exists_tendsto_and_summable_of_succ_le (β := 0) (γ := 0)
    (fun k ↦ sq_nonneg ‖x k - z‖) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hε summable_zero hεs
    fun k ↦ by simpa using hle k
  refine ⟨Real.sqrt a, ha.sqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)⟩

/-- A quasi-Fejér monotone sequence with respect to a nonempty set is bounded
[BC, Theorem 5.33 (ii)][BC]. -/
theorem QuasiFejerMonotone.isBounded_range (h : QuasiFejerMonotone x C) (hC : C.Nonempty) :
    IsBounded (range x) := by
  obtain ⟨c, hc⟩ := hC
  obtain ⟨a, ha⟩ := h.tendsto_norm_sub hc
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ ha)
  refine (isBounded_iff_subset_closedBall c).2 ⟨M, ?_⟩
  rintro _ ⟨k, rfl⟩
  simpa [dist_eq_norm] using hM _ ⟨k, rfl⟩

/-- If `‖x (k + 1) - z‖ ≤ ‖x k - z‖ + ε k` with summable `ε k ≥ 0`, then `‖x k - z‖` converges
(from [BC, Lemma 5.31][BC]). -/
theorem tendsto_norm_sub_of_norm_sub_le {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) (hεs : Summable ε)
    (hle : ∀ k, ‖x (k + 1) - z‖ ≤ ‖x k - z‖ + ε k) :
    ∃ a, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 a) :=
  (exists_tendsto_and_summable_of_succ_le (β := 0) (γ := 0) (fun k ↦ norm_nonneg (x k - z))
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hε summable_zero hεs fun k ↦ by simpa using hle k).1

/-- A sequence with `‖x (k + 1) - z‖ ≤ ‖x k - z‖ + ε k` for summable `ε k ≥ 0` (which may
depend on `z`) is quasi-Fejér monotone: `‖x k - z‖ ≤ B` by
[BC, Lemma 5.31][BC], and then `‖x (k + 1) - z‖² ≤ ‖x k - z‖² + (2 B + ε k) ε k`, as in the proof
of [BC, Proposition 5.34][BC]. -/
theorem quasiFejerMonotone_of_norm_sub_le
    (h : ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k, ‖x (k + 1) - z‖ ≤ ‖x k - z‖ + ε k) : QuasiFejerMonotone x C := by
  intro z hz
  obtain ⟨ε, hε, hεs, hle⟩ := h z hz
  obtain ⟨a, ha⟩ := tendsto_norm_sub_of_norm_sub_le hε hεs hle
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ ha)
  have hεt : ∀ k, ε k ≤ ∑' j, ε j := fun k ↦ hεs.le_tsum k fun j _ ↦ hε j
  have hB' : ∀ k, ‖x k - z‖ ≤ B := fun k ↦ by simpa using hB _ ⟨k, rfl⟩
  refine ⟨fun k ↦ (2 * B + ∑' j, ε j) * ε k, fun k ↦ ?_, hεs.mul_left _, fun k ↦ ?_⟩
  · exact mul_nonneg (by linarith [(norm_nonneg _).trans (hB' 0), (hε 0).trans (hεt 0)]) (hε k)
  · have hBk := hB' k
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hle k) 2
    nlinarith [hε k, hεt k, norm_nonneg (x k - z)]

/-- If a subsequence of a quasi-Fejér monotone sequence converges to a point `z ∈ C`, then the
whole sequence converges to `z`. -/
theorem QuasiFejerMonotone.tendsto_of_tendsto_comp (h : QuasiFejerMonotone x C) (hz : z ∈ C)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hxz : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 z)) :
    Tendsto x atTop (𝓝 z) := by
  obtain ⟨a, ha⟩ := h.tendsto_norm_sub hz
  rw [tendsto_nhds_unique (ha.comp hφ) (tendsto_iff_norm_sub_tendsto_zero.1 hxz)] at ha
  exact tendsto_iff_norm_sub_tendsto_zero.2 ha

/-- **Strong convergence of quasi-Fejér monotone sequences** in a proper space, for example in
finite dimension: if `x` is quasi-Fejér monotone with respect to a nonempty `C` and every
cluster point of `x` lies in `C`, then `x` converges to a point of `C`. -/
theorem QuasiFejerMonotone.exists_tendsto [ProperSpace H] (h : QuasiFejerMonotone x C)
    (hC : C.Nonempty)
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun k ↦ x (φ k)) atTop (𝓝 z) → z ∈ C) :
    ∃ z ∈ C, Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, -, φ, hφ, hz⟩ := tendsto_subseq_of_bounded (h.isBounded_range hC) (mem_range_self ·)
  have hzC := hclus z φ hφ hz
  exact ⟨z, hzC, h.tendsto_of_tendsto_comp hzC hφ.tendsto_atTop hz⟩

/-- **Convergence of the distance to `C`** [BC, Theorem 5.33 (iii)][BC], for errors that do not
depend on the point of `C`: if
`‖x (k + 1) - z‖² ≤ ‖x k - z‖² + ε k` for all `z ∈ C` with the same summable `ε k ≥ 0`, then
`d_C (x k)` converges. For the errors of `ConvexAnalysis.QuasiFejerMonotone`, which may depend on
`z`, this fails (`ConvexAnalysis.quasiFejerMonotone_neg_one_pow_smul`). -/
theorem tendsto_infDist_of_norm_sub_sq_le {ε : ℕ → ℝ} (hC : C.Nonempty) (hε : ∀ k, 0 ≤ ε k)
    (hεs : Summable ε) (hle : ∀ z ∈ C, ∀ k, ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ε k) :
    ∃ a, Tendsto (fun k ↦ infDist (x k) C) atTop (𝓝 a) := by
  have hstep : ∀ k, infDist (x (k + 1)) C ^ 2 ≤ infDist (x k) C ^ 2 + ε k := by
    intro k
    rcases le_or_gt (infDist (x (k + 1)) C ^ 2) (ε k) with h0 | h0
    · nlinarith [sq_nonneg (infDist (x k) C)]
    set s := Real.sqrt (infDist (x (k + 1)) C ^ 2 - ε k)
    have hs : s ^ 2 = infDist (x (k + 1)) C ^ 2 - ε k := Real.sq_sqrt (by linarith)
    have hsd : s ≤ infDist (x k) C := by
      refine (le_infDist hC).2 fun z hz ↦ ?_
      have h1 : infDist (x (k + 1)) C ≤ ‖x (k + 1) - z‖ := by
        simpa [dist_eq_norm] using infDist_le_dist_of_mem (x := x (k + 1)) hz
      have h2 := pow_le_pow_left₀ infDist_nonneg h1 2
      rw [dist_eq_norm]
      refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      linarith [hle z hz k]
    nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) hsd 2]
  obtain ⟨⟨a, ha⟩, -⟩ := exists_tendsto_and_summable_of_succ_le (β := 0) (γ := 0)
    (fun k ↦ sq_nonneg (infDist (x k) C)) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hε summable_zero
    hεs fun k ↦ by simpa using hstep k
  exact ⟨Real.sqrt a, ha.sqrt.congr fun k ↦ Real.sqrt_sq infDist_nonneg⟩

end Normed

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x : ℕ → H} {C : Set H}

/-- **Weak convergence of quasi-Fejér monotone sequences** [BC, Theorem 5.33 (iv)][BC]: if `x` is
quasi-Fejér monotone with respect to a nonempty `C` and every weak sequential cluster point of `x`
lies in `C`, then `x` converges weakly to a point of `C`. -/
theorem QuasiFejerMonotone.exists_tendsto_toWeakSpace [CompleteSpace H]
    (h : QuasiFejerMonotone x C) (hC : C.Nonempty)
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) :=
  exists_mem_tendsto_toWeakSpace_of_tendsto_norm_sub hC (fun _ hz ↦ h.tendsto_norm_sub hz) hclus

/-- A quasi-Fejér monotone sequence with respect to a nonempty `C` converges weakly to a point of
`C` iff every weak sequential cluster point of it lies in `C` ([BC, Theorem 5.33 (iv)][BC] and
the uniqueness of weak limits). -/
theorem QuasiFejerMonotone.exists_tendsto_toWeakSpace_iff [CompleteSpace H]
    (h : QuasiFejerMonotone x C) (hC : C.Nonempty) :
    (∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) ↔
      ∀ z (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C := by
  refine ⟨fun ⟨y, hy, hxy⟩ z φ hφ hz ↦ ?_, h.exists_tendsto_toWeakSpace hC⟩
  rwa [tendsto_toWeakSpace_unique hz (hxy.comp hφ.tendsto_atTop)]

/-- **A quasi-Fejér monotone sequence whose distance to the set does not converge**: for an
orthonormal sequence `e`, `x k = (-1)ᵏ e k` is quasi-Fejér monotone with respect to
`C = {0} ∪ {e j | j ∈ ℕ}` in the sense of [BC, Definition 5.32][BC], but `d_C (x k)` is `0` for
even and `1` for odd `k`, so it does not converge. This contradicts [BC, Theorem 5.33 (iii)][BC]
as stated; its proof needs errors independent of the point of `C`
(`ConvexAnalysis.tendsto_infDist_of_norm_sub_sq_le`). -/
theorem quasiFejerMonotone_neg_one_pow_smul {e : ℕ → H} (he : Orthonormal ℝ e) :
    QuasiFejerMonotone (fun k ↦ (-1 : ℝ) ^ k • e k) (insert 0 (range e)) ∧
      ¬ ∃ a, Tendsto (fun k ↦ infDist ((-1 : ℝ) ^ k • e k) (insert 0 (range e))) atTop (𝓝 a) := by
  classical
  have hn : ∀ k, ‖(-1 : ℝ) ^ k • e k‖ = 1 := fun k ↦ by simp [norm_smul, he.1 k]
  have hinner : ∀ k j, ⟪e k, e j⟫_ℝ = if k = j then 1 else 0 := orthonormal_iff_ite.1 he
  -- `‖x k - e j‖² = 2` for `k ≠ j`, and `≤ 4` always
  have hne : ∀ k j, k ≠ j → ‖(-1 : ℝ) ^ k • e k - e j‖ ^ 2 = 2 := fun k j hkj ↦ by
    rw [norm_sub_sq_real, hn, he.1 j, inner_smul_left, he.2 hkj]
    norm_num
  have hle4 : ∀ k j, ‖(-1 : ℝ) ^ k • e k - e j‖ ^ 2 ≤ 4 := fun k j ↦ by
    have h1 : ‖(-1 : ℝ) ^ k • e k - e j‖ ≤ 2 := by
      have := norm_sub_le ((-1 : ℝ) ^ k • e k) (e j)
      rw [hn, he.1 j] at this
      linarith
    nlinarith [norm_nonneg ((-1 : ℝ) ^ k • e k - e j)]
  refine ⟨?_, ?_⟩
  · rintro z (rfl | ⟨j, rfl⟩)
    · exact ⟨0, fun _ ↦ le_rfl, summable_zero, fun k ↦ by simp [hn]⟩
    refine ⟨fun k ↦ if k = j ∨ k + 1 = j then 4 else 0, fun k ↦ by positivity,
      summable_of_ne_finset_zero (s := {j, j - 1}) fun k hk ↦ ?_, fun k ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [ite_eq_right_iff]
      omega
    · dsimp only
      split_ifs with hk
      · linarith [hle4 (k + 1) j, sq_nonneg ‖(-1 : ℝ) ^ k • e k - e j‖]
      · rw [hne k j (by omega), hne (k + 1) j (by omega)]
        norm_num
  · have hC : (insert 0 (range e) : Set H).Nonempty := insert_nonempty _ _
    have heven : ∀ k, infDist ((-1 : ℝ) ^ (2 * k) • e (2 * k)) (insert 0 (range e)) = 0 :=
      fun k ↦ infDist_zero_of_mem (by simp [pow_mul])
    have hodd : ∀ k, infDist ((-1 : ℝ) ^ (2 * k + 1) • e (2 * k + 1)) (insert 0 (range e)) = 1 := by
      intro k
      have hx : (-1 : ℝ) ^ (2 * k + 1) • e (2 * k + 1) = -e (2 * k + 1) := by
        simp [pow_succ, pow_mul]
      rw [hx]
      refine le_antisymm ?_ ((le_infDist hC).2 ?_)
      · simpa [he.1] using infDist_le_dist_of_mem (x := -e (2 * k + 1)) (mem_insert 0 (range e))
      rintro y (rfl | ⟨j, rfl⟩)
      · simp [he.1]
      rw [dist_eq_norm]
      have h2 : ‖-e (2 * k + 1) - e j‖ ^ 2 = 2 + 2 * ⟪e (2 * k + 1), e j⟫_ℝ := by
        rw [norm_sub_sq_real, norm_neg, he.1, he.1, inner_neg_left]
        ring
      have h3 : 0 ≤ ⟪e (2 * k + 1), e j⟫_ℝ := by rw [hinner]; split_ifs <;> norm_num
      nlinarith [norm_nonneg (-e (2 * k + 1) - e j)]
    rintro ⟨a, ha⟩
    have h0 := ha.comp (tendsto_atTop_mono (fun k ↦ by omega : ∀ k, k ≤ 2 * k) tendsto_id)
    have h1 := ha.comp (tendsto_atTop_mono (fun k ↦ by omega : ∀ k, k ≤ 2 * k + 1) tendsto_id)
    simp only [Function.comp_def, heven, hodd] at h0 h1
    exact zero_ne_one (tendsto_nhds_unique h0 tendsto_const_nhds |>.symm.trans
      (tendsto_nhds_unique h1 tendsto_const_nhds))

/-! ### The inexact Krasnosel'skiĭ–Mann iteration -/

section KrasnoselskiiMann

variable {T : H → H} {t : ℕ → ℝ} {e : ℕ → H}

/-- The inexact Krasnosel'skiĭ–Mann step towards a fixed point `y`, unsquared, (5.43) in the proof
of [BC, Proposition 5.34][BC]: `‖x (k + 1) - y‖ ≤ ‖x k - y‖ + t k ‖e k‖`. -/
private theorem inexactKrasnoselskiiMann_norm_sub_le (hT : LipschitzWith 1 T)
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) + e k - x k))
    {y : H} (hy : IsFixedPt T y) (k : ℕ) :
    ‖x (k + 1) - y‖ ≤ ‖x k - y‖ + t k * ‖e k‖ := by
  have hs : x (k + 1) - y = (1 - t k) • (x k - y) + t k • (T (x k) - T y) + t k • e k := by
    rw [hx k, hy.eq]
    simp only [smul_sub, smul_add, sub_smul, one_smul]
    abel
  have h1 : ‖T (x k) - T y‖ ≤ ‖x k - y‖ := by simpa using hT.norm_sub_le (x k) y
  rw [hs]
  calc ‖(1 - t k) • (x k - y) + t k • (T (x k) - T y) + t k • e k‖
      ≤ ‖(1 - t k) • (x k - y)‖ + ‖t k • (T (x k) - T y)‖ + ‖t k • e k‖ :=
        norm_add₃_le
    _ ≤ (1 - t k) * ‖x k - y‖ + t k * ‖x k - y‖ + t k * ‖e k‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (ht k).2),
          Real.norm_of_nonneg (ht k).1]
        gcongr
        exact (ht k).1
    _ = ‖x k - y‖ + t k * ‖e k‖ := by ring

/-- The inexact Krasnosel'skiĭ–Mann step towards a fixed point `y`, squared, (5.46) in the proof
of [BC, Proposition 5.34][BC]: if `‖x k - y‖ ≤ B` and `t k ‖e k‖ ≤ D`, then
`‖x (k + 1) - y‖² ≤ ‖x k - y‖² - t k (1 - t k) ‖T (x k) - x k‖² + (2 B + D) t k ‖e k‖`. -/
private theorem inexactKrasnoselskiiMann_norm_sub_sq_le (hT : LipschitzWith 1 T)
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) + e k - x k))
    {y : H} (hy : IsFixedPt T y) (k : ℕ) {B D : ℝ} (hB : ‖x k - y‖ ≤ B) (hD : t k * ‖e k‖ ≤ D) :
    ‖x (k + 1) - y‖ ^ 2 ≤
      ‖x k - y‖ ^ 2 - t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 + (2 * B + D) * (t k * ‖e k‖) := by
  set u := x k + t k • (T (x k) - x k)
  have hu := LipschitzWith.norm_add_smul_sub_sub_sq_le hT (ht k) (x k) hy
  have huB : ‖u - y‖ ≤ B := by
    refine le_trans ?_ hB
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    nlinarith [mul_nonneg (mul_nonneg (ht k).1 (sub_nonneg.2 (ht k).2))
      (sq_nonneg ‖T (x k) - x k‖)]
  have hs : x (k + 1) - y = (u - y) + t k • e k := by
    simp only [u, hx k, smul_sub, smul_add]
    abel
  have hte : ‖t k • e k‖ = t k * ‖e k‖ := by rw [norm_smul, Real.norm_of_nonneg (ht k).1]
  have h1 : ‖x (k + 1) - y‖ ≤ ‖u - y‖ + t k * ‖e k‖ := by
    rw [hs, ← hte]
    exact norm_add_le _ _
  have h0 : 0 ≤ t k * ‖e k‖ := mul_nonneg (ht k).1 (norm_nonneg _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [norm_nonneg (u - y)]

/-- The residual of the inexact Krasnosel'skiĭ–Mann iteration grows by at most `2 t k ‖e k‖`:
`‖T (x (k + 1)) - x (k + 1)‖ ≤ ‖T (x k) - x k‖ + 2 t k ‖e k‖` (the inexact form of the argument
of [BC, Theorem 5.15 (ii)][BC]). -/
private theorem inexactKrasnoselskiiMann_norm_sub_succ_le (hT : LipschitzWith 1 T)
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

/-- The inexact Krasnosel'skiĭ–Mann iteration is bounded, with the squared step inequality: there
is `δ` with `‖x (k + 1) - y‖² ≤ ‖x k - y‖² - t k (1 - t k) ‖T (x k) - x k‖² + δ t k ‖e k‖`. -/
private theorem inexactKrasnoselskiiMann_exists_sq_le (hT : LipschitzWith 1 T)
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) (he : Summable fun k ↦ t k * ‖e k‖)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) + e k - x k)) {y : H} (hy : IsFixedPt T y) :
    ∃ δ, 0 ≤ δ ∧ ∀ k, ‖x (k + 1) - y‖ ^ 2 ≤
      ‖x k - y‖ ^ 2 - t k * (1 - t k) * ‖T (x k) - x k‖ ^ 2 + δ * (t k * ‖e k‖) := by
  have he0 : ∀ k, 0 ≤ t k * ‖e k‖ := fun k ↦ mul_nonneg (ht k).1 (norm_nonneg _)
  obtain ⟨a, ha⟩ := tendsto_norm_sub_of_norm_sub_le he0 he
    (inexactKrasnoselskiiMann_norm_sub_le hT ht hx hy)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ ha)
  have hB' : ∀ k, ‖x k - y‖ ≤ B := fun k ↦ by simpa using hB _ ⟨k, rfl⟩
  have hD : ∀ k, t k * ‖e k‖ ≤ ∑' j, t j * ‖e j‖ := fun k ↦ he.le_tsum k fun j _ ↦ he0 j
  refine ⟨2 * B + ∑' j, t j * ‖e j‖, ?_, fun k ↦
    inexactKrasnoselskiiMann_norm_sub_sq_le hT ht hx hy k (hB' k) (hD k)⟩
  linarith [(norm_nonneg _).trans (hB' 0), (he0 0).trans (hD 0)]

/-- The **inexact Krasnosel'skiĭ–Mann iteration** `x (k + 1) = x k + t k • (T (x k) + e k - x k)`
for a nonexpansive `T`, `t k ∈ [0, 1]` and `∑ t k ‖e k‖ < ∞` is quasi-Fejér monotone with respect
to the fixed points of `T` [BC, Proposition 5.34 (i)][BC]. -/
theorem inexactKrasnoselskiiMann_quasiFejerMonotone (hT : LipschitzWith 1 T)
    (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) (he : Summable fun k ↦ t k * ‖e k‖)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) + e k - x k)) :
    QuasiFejerMonotone x (fixedPoints T) := by
  intro y hy
  obtain ⟨δ, hδ, hle⟩ := inexactKrasnoselskiiMann_exists_sq_le hT ht he hx hy
  refine ⟨fun k ↦ δ * (t k * ‖e k‖), fun k ↦ mul_nonneg hδ (mul_nonneg (ht k).1 (norm_nonneg _)),
    he.mul_left δ, fun k ↦ ?_⟩
  have := mul_nonneg (mul_nonneg (ht k).1 (sub_nonneg.2 (ht k).2)) (sq_nonneg ‖T (x k) - x k‖)
  linarith [hle k]

/-- For the **inexact Krasnosel'skiĭ–Mann iteration** of a nonexpansive `T` with a fixed point,
with `t k ∈ [0, 1]`, `∑ t k (1 - t k) = ∞` and `∑ t k ‖e k‖ < ∞`, the residual `T (x k) - x k`
tends to `0` [BC, Proposition 5.34 (ii)][BC]. -/
theorem inexactKrasnoselskiiMann_tendsto_sub (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k * (1 - t k)) atTop atTop)
    (he : Summable fun k ↦ t k * ‖e k‖)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) + e k - x k)) :
    Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) := by
  obtain ⟨y, hy⟩ := hfix
  have he0 : ∀ k, 0 ≤ t k * ‖e k‖ := fun k ↦ mul_nonneg (ht k).1 (norm_nonneg _)
  have htt : ∀ k, 0 ≤ t k * (1 - t k) := fun k ↦ mul_nonneg (ht k).1 (sub_nonneg.2 (ht k).2)
  -- `∑ t k (1 - t k) ‖T (x k) - x k‖² < ∞`
  obtain ⟨δ, hδ, hle⟩ := inexactKrasnoselskiiMann_exists_sq_le hT ht he hx hy
  obtain ⟨-, hβ⟩ := exists_tendsto_and_summable_of_succ_le (γ := 0)
    (fun k ↦ sq_nonneg ‖x k - y‖) (fun k ↦ mul_nonneg (htt k) (sq_nonneg ‖T (x k) - x k‖))
    (fun _ ↦ le_rfl) (fun k ↦ mul_nonneg hδ (he0 k)) summable_zero (he.mul_left δ)
    fun k ↦ by simpa using hle k
  -- the residual converges, and its limit is `0`
  obtain ⟨ρ, hρ⟩ := tendsto_norm_sub_of_norm_sub_le (z := 0) (x := fun k ↦ T (x k) - x k)
    (fun k ↦ mul_nonneg two_pos.le (he0 k)) (he.mul_left 2)
    fun k ↦ by simpa using inexactKrasnoselskiiMann_norm_sub_succ_le hT ht hx k
  simp only [sub_zero] at hρ
  have hρ0 : ρ ^ 2 ≤ 0 := nonpos_of_summable_mul htt hsum hβ (hρ.pow 2)
  have : ρ = 0 := by nlinarith [sq_nonneg ρ]
  subst this
  exact tendsto_zero_iff_norm_tendsto_zero.2 hρ

/-- **Inexact Krasnosel'skiĭ–Mann theorem** [BC, Proposition 5.34 (iii)][BC]: for a nonexpansive
`T` with a fixed point, `t k ∈ [0, 1]`, `∑ t k (1 - t k) = ∞` and errors `e k` with
`∑ t k ‖e k‖ < ∞`, the iteration `x (k + 1) = x k + t k • (T (x k) + e k - x k)` converges weakly
to a fixed point of `T`. -/
theorem inexactKrasnoselskiiMann_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hT : LipschitzWith 1 T) (hfix : (fixedPoints T).Nonempty) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k * (1 - t k)) atTop atTop)
    (he : Summable fun k ↦ t k * ‖e k‖)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) + e k - x k)) :
    ∃ z ∈ fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hres := inexactKrasnoselskiiMann_tendsto_sub hT hfix ht hsum he hx
  refine (inexactKrasnoselskiiMann_quasiFejerMonotone hT ht he hx).exists_tendsto_toWeakSpace hfix
    fun z φ hφ hz ↦ LipschitzWith.isFixedPt_of_tendsto_toWeakSpace hT hz ?_
  simpa [Function.comp_def] using (hres.comp hφ.tendsto_atTop).neg

/-- **Inexact Krasnosel'skiĭ–Mann theorem** in a proper space, for example in finite dimension
(from [BC, Proposition 5.34][BC]): the iteration converges in norm to a fixed point of `T`. -/
theorem inexactKrasnoselskiiMann_exists_tendsto [ProperSpace H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k * (1 - t k)) atTop atTop)
    (he : Summable fun k ↦ t k * ‖e k‖)
    (hx : ∀ k, x (k + 1) = x k + t k • (T (x k) + e k - x k)) :
    ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) := by
  have hres := inexactKrasnoselskiiMann_tendsto_sub hT hfix ht hsum he hx
  refine (inexactKrasnoselskiiMann_quasiFejerMonotone hT ht he hx).exists_tendsto hfix
    fun z φ hφ hz ↦ ?_
  have h1 : Tendsto (fun k ↦ T (x (φ k)) - x (φ k)) atTop (𝓝 (T z - z)) :=
    ((hT.continuous.tendsto z).comp hz).sub hz
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 (hres.comp hφ.tendsto_atTop))

end KrasnoselskiiMann

section Averaged

variable {T : H → H} {α : ℝ} {ρ : ℕ → ℝ} {e : ℕ → H}

/-- The relaxed inexact Krasnosel'skiĭ–Mann iteration of an `α`-averaged `T` is the inexact
Krasnosel'skiĭ–Mann iteration of `id + α⁻¹ (T - id)` with `t k = α ρ k` and errors `α⁻¹ e k`. -/
private theorem inexactKrasnoselskiiMann_relax (hT : IsAveraged α T)
    (he : Summable fun k ↦ ρ k * ‖e k‖)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (T (x k) + e k - x k)) :
    (Summable fun k ↦ α * ρ k * ‖α⁻¹ • e k‖) ∧
      ∀ k, x (k + 1) = x k + (α * ρ k) •
        ((fun u ↦ u + α⁻¹ • (T u - u)) (x k) + α⁻¹ • e k - x k) := by
  have hα := hT.1.1
  refine ⟨he.congr fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα.le)]
    field_simp
  · rw [hx k]
    dsimp only
    have h : (α * ρ k) • (x k + α⁻¹ • (T (x k) - x k) + α⁻¹ • e k - x k) =
        (α * ρ k * α⁻¹) • (T (x k) + e k - x k) := by
      rw [mul_smul (α * ρ k)]
      congr 1
      simp only [smul_sub, smul_add]
      abel
    rw [h, mul_right_comm, mul_inv_cancel₀ hα.ne', one_mul]

/-- The residual of the **relaxed inexact Krasnosel'skiĭ–Mann iteration of an averaged map** tends
to `0` (from [BC, Propositions 5.16 and 5.34][BC]): if `T` is `α`-averaged with a fixed point,
`ρ k ∈ [0, 1 / α]`, `∑ ρ k (1 / α - ρ k) = ∞` and `∑ ρ k ‖e k‖ < ∞`, then `T (x k) - x k → 0`
along `x (k + 1) = x k + ρ k • (T (x k) + e k - x k)`. -/
theorem IsAveraged.inexactKrasnoselskiiMann_tendsto_sub (hT : IsAveraged α T)
    (hfix : (fixedPoints T).Nonempty) (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) α⁻¹)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k)) atTop atTop)
    (he : Summable fun k ↦ ρ k * ‖e k‖)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (T (x k) + e k - x k)) :
    Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) := by
  have hα := hT.1.1
  obtain ⟨he', hx'⟩ := inexactKrasnoselskiiMann_relax hT he hx
  rw [← fixedPoints_add_smul_sub hα.ne' T] at hfix
  have h := (ConvexAnalysis.inexactKrasnoselskiiMann_tendsto_sub hT.lipschitzWith_add_smul_sub
    hfix (fun k ↦ mul_mem_Icc_of_mem_Icc_inv hα (hρ k))
    (tendsto_sum_mul_one_sub_mul_of_tendsto_sum hα hsum) he' hx').const_smul α
  rw [smul_zero] at h
  refine h.congr fun k ↦ ?_
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]

/-- **Relaxed inexact Krasnosel'skiĭ–Mann iteration of an averaged map** (from
[BC, Propositions 5.16 and 5.34][BC]): if `T` is `α`-averaged with a fixed point,
`ρ k ∈ [0, 1 / α]`, `∑ ρ k (1 / α - ρ k) = ∞` and `∑ ρ k ‖e k‖ < ∞`, then
`x (k + 1) = x k + ρ k • (T (x k) + e k - x k)` converges weakly to a fixed point of `T`. -/
theorem IsAveraged.inexactKrasnoselskiiMann_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hT : IsAveraged α T) (hfix : (fixedPoints T).Nonempty) (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) α⁻¹)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k)) atTop atTop)
    (he : Summable fun k ↦ ρ k * ‖e k‖)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (T (x k) + e k - x k)) :
    ∃ z ∈ fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hα := hT.1.1
  obtain ⟨he', hx'⟩ := inexactKrasnoselskiiMann_relax hT he hx
  have hfixR := fixedPoints_add_smul_sub hα.ne' T
  rw [← hfixR] at hfix ⊢
  exact ConvexAnalysis.inexactKrasnoselskiiMann_exists_tendsto_toWeakSpace
    hT.lipschitzWith_add_smul_sub hfix (fun k ↦ mul_mem_Icc_of_mem_Icc_inv hα (hρ k))
    (tendsto_sum_mul_one_sub_mul_of_tendsto_sum hα hsum) he' hx'

/-- **Relaxed inexact Krasnosel'skiĭ–Mann iteration of an averaged map** in a proper space, for
example in finite dimension: the iteration converges in norm to a fixed point of `T`. -/
theorem IsAveraged.inexactKrasnoselskiiMann_exists_tendsto [ProperSpace H]
    (hT : IsAveraged α T) (hfix : (fixedPoints T).Nonempty) (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) α⁻¹)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (α⁻¹ - ρ k)) atTop atTop)
    (he : Summable fun k ↦ ρ k * ‖e k‖)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (T (x k) + e k - x k)) :
    ∃ z ∈ fixedPoints T, Tendsto x atTop (𝓝 z) := by
  have hα := hT.1.1
  obtain ⟨he', hx'⟩ := inexactKrasnoselskiiMann_relax hT he hx
  have hfixR := fixedPoints_add_smul_sub hα.ne' T
  rw [← hfixR] at hfix ⊢
  exact ConvexAnalysis.inexactKrasnoselskiiMann_exists_tendsto hT.lipschitzWith_add_smul_sub hfix
    (fun k ↦ mul_mem_Icc_of_mem_Icc_inv hα (hρ k))
    (tendsto_sum_mul_one_sub_mul_of_tendsto_sum hα hsum) he' hx'

end Averaged

end Hilbert

end ConvexAnalysis
