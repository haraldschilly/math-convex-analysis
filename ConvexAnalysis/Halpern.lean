/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BestApproximation
public import ConvexAnalysis.Splitting
public import ConvexAnalysis.VariationalInequality
public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Halpern's iteration and the Browder–Göhde–Kirk theorem

A nonexpansive self-map of a nonempty bounded closed convex subset of a Hilbert space has a fixed
point (Browder, Göhde, Kirk). For a nonexpansive `T` with fixed points, the Krasnosel'skiĭ–Mann
iteration converges only weakly to some fixed point (`Fejer.lean`); the methods of this file
converge in norm, and to a specified one, the projection `P_{Fix T} u` of an anchor `u`:
Browder's approximating curve `z ε = ε u + (1 - ε) T (z ε)` as `ε ↓ 0`, Halpern's iteration
`x (n + 1) = t n u + (1 - t n) T (x n)` with vanishing weights, and Haugazeau-type
forward–backward methods [BC, Chapters 4 and 30][BC].

## Main statements

* `ConvexAnalysis.tendsto_zero_of_le_one_sub_mul_add`: a **sequence lemma**, a form of Xu's
  lemma: `a (n + 1) ≤ (1 - γ n) a n + γ n b n + c n` with `γ n ∈ [0, 1]`, `∑ γ n = ∞`,
  `limsup b n ≤ 0` and `∑ c n` summable imply `a n → 0`.
* `ConvexAnalysis.LipschitzWith.isClosed_fixedPoints`,
  `ConvexAnalysis.LipschitzWith.convex_fixedPoints`: the fixed points of a nonexpansive map form
  a closed convex set [BC, Corollary 4.24][BC]; more generally the fixed points in `D` of a map
  quasinonexpansive on `D` form a closed set if `D` is closed
  (`ConvexAnalysis.isClosed_inter_fixedPoints_of_norm_sub_le`, [BC, Proposition 4.23][BC]) and a
  convex set if `D` is convex (`ConvexAnalysis.convex_inter_fixedPoints_of_norm_sub_le`,
  [BC, Proposition 4.22][BC]).
* `ConvexAnalysis.exists_isFixedPt_of_lipschitzOnWith_of_mapsTo`: the **Browder–Göhde–Kirk
  theorem** [BC, Theorem 4.29][BC].
* `ConvexAnalysis.existsUnique_eq_smul_add_smul`,
  `ConvexAnalysis.existsUnique_mem_eq_smul_add_smul`: the **approximating curve**
  [BC, Proposition 4.30][BC]; `ConvexAnalysis.norm_sub_sq_add_norm_sub_sq_le_of_eq_smul_add`
  ((vi) there), `ConvexAnalysis.tendsto_norm_atTop_of_eq_smul_add` (the curve is unbounded if `T`
  has no fixed point, (v)), and **Browder's theorem**
  `ConvexAnalysis.tendsto_prox_fixedPoints_of_eq_smul_add` (`z ε → P_{Fix T} u` as `ε ↓ 0`,
  (vii)), on a closed convex domain `ConvexAnalysis.tendsto_prox_inter_fixedPoints_of_eq_smul_add`.
* `ConvexAnalysis.halpern_tendsto`: the **Halpern–Wittmann theorem** [BC, Theorem 30.1][BC]:
  Halpern's iteration with `t n ∈ [0, 1]`, `t n → 0`, `∑ t n = ∞` and
  `∑ |t (n + 1) - t n| < ∞` converges in norm to `P_{Fix T} u`; on a closed convex domain
  `ConvexAnalysis.halpern_tendsto_of_mapsTo`, under Xu's condition `t n / t (n + 1) → 1`
  `ConvexAnalysis.halpern_tendsto_of_tendsto_div`, and for every asymptotically regular run
  `ConvexAnalysis.halpern_tendsto_of_tendsto_sub`.
* `ConvexAnalysis.fixedPoints_sum_smul_eq_iInter`: the fixed points of an average of
  quasinonexpansive maps with a common fixed point are the common fixed points
  [BC, Proposition 4.47][BC]; hence Halpern's iteration for averages
  `ConvexAnalysis.halpern_sum_smul_tendsto` [BC, Corollary 30.2][BC] and for averaged projections
  `ConvexAnalysis.halpern_sum_prox_convexIndicator_tendsto`, a strongly convergent algorithm for
  the projection onto `⋂ i, C i` (the sequence `x n` of [BC, Example 30.4][BC]).
* `ConvexAnalysis.haugazeau_half_tendsto`: Haugazeau's method for the maps `(id + R i) / 2` of
  nonexpansive `R i` converges in norm to the projection onto their common fixed points
  [BC, Remark 30.14][BC]; hence a **strongly convergent forward–backward method**
  `ConvexAnalysis.IsMaximalMonotone.haugazeau_forwardBackward_tendsto` [BC, Corollary 30.12][BC],
  with limit the zero of `A + B` nearest to `x 0`, and for `f + g`
  `ConvexAnalysis.haugazeau_forwardBackward_tendsto` [BC, Example 30.13][BC], both for steps with
  `γ L ≤ 2` (`ConvexAnalysis.IsMaximalMonotone.lipschitzWith_forwardBackwardStep`).

## Implementation notes

The maps are `T : H → H` and nonexpansive on all of `H` (`LipschitzWith 1 T`), as in `Fejer.lean`.
The forms of [BC] for a self-map `T` of a closed convex set `D` that is nonexpansive on `D`
(`LipschitzOnWith 1 T D`, `MapsTo T D D`) follow by applying them to `T ∘ P_D`, which is
nonexpansive on `H` and has the fixed points `D ∩ Fix T`
(`ConvexAnalysis.fixedPoints_comp_prox_convexIndicator`); the limit is then the projection onto
`D ∩ Fix T`. This is done for Browder's theorem and for the Halpern–Wittmann theorem; the other
results (unboundedness of the curve, Xu's condition, asymptotically regular runs, averages)
transfer in the same way and are not stated separately. The approximating curve is a hypothesis
on `z : ℝ → H` for all small `ε > 0` (`∀ᶠ ε in 𝓝[>] 0`), not a defined function. Quasinonexpansive
maps enter through the inequality `‖T x - y‖ ≤ ‖x - y‖` for fixed points `y`, on `H` or on a
set `D`, not through a predicate. The Browder–Göhde–Kirk theorem is the case `t = 1` of the fixed
point theorem for maps pointing into `D` in `VariationalInequality.lean`, whose proof goes through
variational inequalities of monotone operators instead of [BC]'s approximating curve.

The weights of Halpern's iteration lie in `[0, 1]` ([BC]: `(0, 1)`). The proof of
[BC, Theorem 30.1][BC] is reorganized: the iterates stay in the ball around `P_{Fix T} u` of
radius `max ‖x 0 - P u‖ ‖u - P u‖` (`ConvexAnalysis.halpern_norm_sub_le`), so [BC]'s reduction of
a general start `x 0` to `x 0 = u` is not needed; the two estimates (30.12) and (30.19) are both
the sequence lemma `ConvexAnalysis.tendsto_zero_of_le_one_sub_mul_add`, which also gives the
variant under Xu's condition; the limit superior (30.16) is taken through weak sequential
cluster points (`ConvexAnalysis.eventually_inner_le_add_of_isBounded`). Browder's theorem uses the
criterion `ConvexAnalysis.tendsto_of_norm_sub_sq_le_inner_add` of `BestApproximation.lean` along
sequences `ε k ↓ 0`.

Mathlib has no Browder–Göhde–Kirk theorem, no Halpern iteration and no approximating curve; it
has the mean ergodic theorem [BC, Corollary 30.5][BC]
(`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`), the linear case of Halpern's
iteration with `t n = 1 / (n + 2)`, and Banach's fixed point theorem (`ContractingWith.fixedPoint`),
which gives the approximating curve. No open Mathlib pull request covers these topics (searched
2026-12-03 for Browder Gohde Kirk, nonexpansive fixed point, nonexpansive, Kirk fixed point,
Halpern, Wittmann, approximating curve, Dykstra); optlib has none of them. ReasBook's formalization
of [BC][BC] (branch `v4.30.0`, Chapters 1–20) proves the Browder–Göhde–Kirk theorem [BC, Theorem
4.29][BC]; a text search of its version branches (2026-12-26) found no Halpern iteration and no
method of Dykstra or Haugazeau. Nothing is adapted.

Not formalized: Dykstra's algorithm for `m` sets [BC, Theorem 30.7][BC] (`BestApproximation.lean`
has two sets), Halpern's iteration for compositions of averaged maps [BC, Corollary 30.3][BC] and
with it the sequence `y n` of [BC, Example 30.4][BC] (both need [BC, Corollary 4.51][BC] for `m`
maps), items (i)–(iii) and (viii)–(xii) of [BC, Proposition 4.30][BC], and the Browder–Göhde–Kirk
theorem in uniformly convex Banach spaces.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Sections 4.4 and 4.5, Chapter 30.
* [F. E. Browder, *Fixed-point theorems for noncompact mappings in Hilbert space*][Browder1965],
  Proc. Nat. Acad. Sci. U.S.A. 53 (1965), 1272–1276.
* [D. Göhde, *Zum Prinzip der kontraktiven Abbildung*][Gohde1965], Math. Nachr. 30 (1965),
  251–258.
* [W. A. Kirk, *A fixed point theorem for mappings which do not increase distances*][Kirk1965],
  Amer. Math. Monthly 72 (1965), 1004–1006.
* [F. E. Browder, *Convergence of approximants to fixed points of nonexpansive nonlinear mappings
  in Banach spaces*][Browder1967], Arch. Rational Mech. Anal. 24 (1967), 82–90.
* [B. Halpern, *Fixed points of nonexpanding maps*][Halpern1967], Bull. Amer. Math. Soc. 73
  (1967), 957–961.
* [R. Wittmann, *Approximation of fixed points of nonexpansive mappings*][Wittmann1992], Arch.
  Math. 58 (1992), 486–491.
* [H.-K. Xu, *Iterative algorithms for nonlinear operators*][Xu2002], J. London Math. Soc. 66
  (2002), 240–256.
* [H.-K. Xu, *Another control condition in an iterative method for nonexpansive
  mappings*][Xu2002a], Bull. Austral. Math. Soc. 65 (2002), 109–113.
* [A. Granas, J. Dugundji, *Fixed Point Theory*][GranasDugundji2003], Springer, 2003, Section 4.1.

## Tags

nonexpansive map, fixed point, Browder–Göhde–Kirk theorem, approximating curve, Halpern iteration,
Wittmann's theorem, strong convergence, best approximation, Haugazeau's algorithm,
forward–backward method
-/

@[expose] public section

open Set Filter Topology Metric Function
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

/-! ### A sequence lemma -/

section Sequence

/-- If `γ n ∈ [0, 1]` and `∑ γ n = ∞`, then the products `∏_{m ≤ k < n} (1 - γ k)` tend to `0`
as `n → ∞`, for every `m` ((30.3) and (30.4) in the proof of [BC, Theorem 30.1][BC]). -/
theorem tendsto_prod_Ico_one_sub {γ : ℕ → ℝ} (hγ : ∀ n, γ n ∈ Icc (0 : ℝ) 1)
    (hγs : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, γ k) atTop atTop) (m : ℕ) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.Ico m n, (1 - γ k)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, γ k - ∑ k ∈ Finset.range m, γ k) atTop
      atTop := tendsto_atTop_add_const_right _ _ hγs
  have hexp : Tendsto (fun n ↦ Real.exp (-(∑ k ∈ Finset.range n, γ k -
      ∑ k ∈ Finset.range m, γ k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.prod_nonneg fun k _ ↦
    sub_nonneg.2 (hγ k).2) ?_ hexp
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← Finset.sum_Ico_eq_sub _ hn, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ ↦ sub_nonneg.2 (hγ k).2) fun k _ ↦ ?_
  linarith [Real.add_one_le_exp (-γ k)]

/-- The sequence lemma `ConvexAnalysis.tendsto_zero_of_le_one_sub_mul_add` for `c n ≥ 0`. -/
private theorem tendsto_zero_of_le_one_sub_mul_add_of_nonneg {a γ b c : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hγ : ∀ n, γ n ∈ Icc (0 : ℝ) 1)
    (hγs : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, γ k) atTop atTop)
    (hb : ∀ ε > 0, ∀ᶠ n in atTop, b n ≤ ε) (hc : ∀ n, 0 ≤ c n) (hcs : Summable c)
    (h : ∀ᶠ n in atTop, a (n + 1) ≤ (1 - γ n) * a n + γ n * b n + c n) :
    Tendsto a atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun δ hδ ↦ Eventually.of_forall fun n ↦ hδ.trans_le (ha n),
    fun δ hδ ↦ ?_⟩
  set ε := δ / 4 with hε
  have hε0 : 0 < ε := by positivity
  -- the tails of `∑ c` tend to `0`
  have htail := tendsto_sum_nat_add c
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((hb ε hε0).and (h.and
    (htail.eventually (gt_mem_nhds hε0))))
  -- `a n ≤ ε + ∏_{m ≤ k < n} (1 - γ k) a m + ∑_{m ≤ k < n} c k` for `n ≥ m`
  have hind : ∀ n, m ≤ n → a n ≤ ε + (∏ k ∈ Finset.Ico m n, (1 - γ k)) * a m +
      ∑ k ∈ Finset.Ico m n, c k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [hε0.le]
    | succ n hmn ih =>
      obtain ⟨hbn, hrec, -⟩ := hm n hmn
      rw [Finset.prod_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn]
      have hP : 0 ≤ ∏ k ∈ Finset.Ico m n, (1 - γ k) :=
        Finset.prod_nonneg fun k _ ↦ sub_nonneg.2 (hγ k).2
      have hS : 0 ≤ ∑ k ∈ Finset.Ico m n, c k := Finset.sum_nonneg fun k _ ↦ hc k
      have h0 := (hγ n).1
      have h1 := (hγ n).2
      have ham := ha m
      have e1 : (1 - γ n) * a n ≤ (1 - γ n) * (ε + (∏ k ∈ Finset.Ico m n, (1 - γ k)) * a m +
          ∑ k ∈ Finset.Ico m n, c k) := mul_le_mul_of_nonneg_left ih (by linarith)
      have e2 : γ n * b n ≤ γ n * ε := mul_le_mul_of_nonneg_left hbn h0
      nlinarith [mul_nonneg h0 hS]
  -- the partial sums of `c` from `m` are at most the tail
  have hcm : ∀ n, ∑ k ∈ Finset.Ico m n, c k ≤ ∑' k, c (k + m) := by
    intro n
    rcases le_total m n with hmn | hnm
    · rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [add_comm m]
      exact ((summable_nat_add_iff m).2 hcs).sum_le_tsum _ fun k _ ↦ hc _
    · rw [Finset.Ico_eq_empty_of_le hnm, Finset.sum_empty]
      exact tsum_nonneg fun k ↦ hc _
  have hprod := (tendsto_prod_Ico_one_sub hγ hγs m).mul_const (a m)
  rw [zero_mul] at hprod
  filter_upwards [eventually_ge_atTop m, hprod.eventually (gt_mem_nhds hε0)] with n hn hPn
  have := hind n hn
  linarith [hcm n, (hm m le_rfl).2.2]

/-- **A sequence lemma for strongly convergent methods**, a form of Xu's lemma ([Xu][Xu2002],
with its two cases combined; the estimates (30.12) and (30.19) in the proof of
[BC, Theorem 30.1][BC]): if `a n ≥ 0` and, for all large `n`,
`a (n + 1) ≤ (1 - γ n) a n + γ n b n + c n` with `γ n ∈ [0, 1]`, `∑ γ n = ∞`,
`limsup b n ≤ 0` (written as `b n ≤ ε` eventually for every `ε > 0`) and `∑ c n` summable, then
`a n → 0`. -/
theorem tendsto_zero_of_le_one_sub_mul_add {a γ b c : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hγ : ∀ n, γ n ∈ Icc (0 : ℝ) 1)
    (hγs : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, γ k) atTop atTop)
    (hb : ∀ ε > 0, ∀ᶠ n in atTop, b n ≤ ε) (hcs : Summable c)
    (h : ∀ᶠ n in atTop, a (n + 1) ≤ (1 - γ n) * a n + γ n * b n + c n) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_zero_of_le_one_sub_mul_add_of_nonneg ha hγ hγs hb (fun n ↦ abs_nonneg (c n)) hcs.abs
    (h.mono fun n hn ↦ hn.trans (by linarith [le_abs_self (c n)]))

end Sequence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Fixed points of nonexpansive maps -/

section FixedPoints

variable {T : H → H} {D : Set H}

/-- If `T` is quasinonexpansive, `‖T x - y‖ ≤ ‖x - y‖` for every `x` and every fixed point `y`,
then `x ↦ x + (T x - x) / 2` is firmly quasinonexpansive [BC, Proposition 4.2][BC] (`(ii) ⇒ (i)`
with `2 T' - id = T`); its fixed points are those of `T`
(`ConvexAnalysis.fixedPoints_add_smul_sub`). -/
theorem isFirmlyQuasiNonexpansive_add_inv_two_smul_sub
    (hT : ∀ x, ∀ y ∈ fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖) :
    IsFirmlyQuasiNonexpansive fun x ↦ x + (2 : ℝ)⁻¹ • (T x - x) := by
  intro x y hy
  rw [fixedPoints_add_smul_sub two_ne_zero] at hy
  have h := hT x y hy
  have e1 : x + (2 : ℝ)⁻¹ • (T x - x) - y = (2 : ℝ)⁻¹ • ((x - y) + (T x - y)) := by module
  have e2 : x + (2 : ℝ)⁻¹ • (T x - x) - x = (2 : ℝ)⁻¹ • ((T x - y) - (x - y)) := by module
  simp only at e1 e2 ⊢
  rw [e1, e2, norm_smul, norm_smul, mul_pow, mul_pow, norm_add_sq_real (x - y),
    norm_sub_sq_real (T x - y), real_inner_comm (x - y)]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  norm_num
  nlinarith

omit [InnerProductSpace ℝ H] in
/-- The fixed points in a closed set `D` of a map `T` that is quasinonexpansive on `D`,
`‖T x - y‖ ≤ ‖x - y‖` for `x ∈ D` and every fixed point `y ∈ D`, form a closed set
([BC, Proposition 4.23 (ii)][BC], there for closed convex `D`); no continuity of `T` is needed. -/
theorem isClosed_inter_fixedPoints_of_norm_sub_le (hDc : IsClosed D)
    (hT : ∀ x ∈ D, ∀ y ∈ D ∩ fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖) :
    IsClosed (D ∩ fixedPoints T) := by
  refine IsSeqClosed.isClosed fun y z hy hz ↦ ?_
  have hzD : z ∈ D := hDc.mem_of_tendsto hz (Eventually.of_forall fun n ↦ (hy n).1)
  -- `‖T z - y n‖ ≤ ‖z - y n‖ → 0`, so `y n → T z`
  have h1 : Tendsto y atTop (𝓝 (T z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hz)
    rw [norm_sub_rev, norm_sub_rev (y n)]
    exact hT z hzD (y n) (hy n)
  exact ⟨hzD, tendsto_nhds_unique h1 hz⟩

/-- The fixed points in a convex set `D` of a map `T` that is quasinonexpansive on `D` form a
convex set [BC, Proposition 4.22][BC]. -/
theorem convex_inter_fixedPoints_of_norm_sub_le (hD : Convex ℝ D)
    (hT : ∀ x ∈ D, ∀ y ∈ D ∩ fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖) :
    Convex ℝ (D ∩ fixedPoints T) := by
  intro x hx y hy a b ha hb hab
  have hzD : a • x + b • y ∈ D := hD hx.1 hy.1 ha hb hab
  refine ⟨hzD, ?_⟩
  obtain rfl : a = 1 - b := by linarith
  set z := (1 - b) • x + b • y with hz
  -- `‖T z - z‖² = (1 - b) ‖T z - x‖² + b ‖T z - y‖² - b (1 - b) ‖y - x‖² ≤ 0` (4.20)
  have h := norm_one_sub_smul_add_smul_sq b (T z - x) (T z - y)
  rw [show (1 - b) • (T z - x) + b • (T z - y) = T z - z by rw [hz]; module,
    show T z - x - (T z - y) = y - x by abel] at h
  have h1 := hT z hzD x hx
  have h2 := hT z hzD y hy
  rw [show z - x = b • (y - x) by rw [hz]; module, norm_smul, Real.norm_of_nonneg hb] at h1
  rw [show z - y = (1 - b) • (x - y) by rw [hz]; module, norm_smul,
    Real.norm_of_nonneg ha, norm_sub_rev x y] at h2
  have h1' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) ha
  have h2' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hb
  rw [mul_pow] at h1' h2'
  have h0 : ‖T z - z‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h0 (sq_nonneg _))))

omit [InnerProductSpace ℝ H] in
/-- The fixed points of a quasinonexpansive map form a closed set (the case `D = H` of
`ConvexAnalysis.isClosed_inter_fixedPoints_of_norm_sub_le`). -/
theorem isClosed_fixedPoints_of_norm_sub_le
    (hT : ∀ x, ∀ y ∈ fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖) : IsClosed (fixedPoints T) := by
  simpa using isClosed_inter_fixedPoints_of_norm_sub_le isClosed_univ
    fun x _ y hy ↦ hT x y hy.2

/-- The fixed points of a quasinonexpansive map form a convex set (the case `D = H` of
[BC, Proposition 4.22][BC]). -/
theorem convex_fixedPoints_of_norm_sub_le
    (hT : ∀ x, ∀ y ∈ fixedPoints T, ‖T x - y‖ ≤ ‖x - y‖) : Convex ℝ (fixedPoints T) := by
  simpa using convex_inter_fixedPoints_of_norm_sub_le convex_univ fun x _ y hy ↦ hT x y hy.2

omit [InnerProductSpace ℝ H] in
/-- A nonexpansive map is quasinonexpansive. -/
theorem LipschitzWith.norm_sub_le_of_isFixedPt (hT : LipschitzWith 1 T) (x : H) {y : H}
    (hy : IsFixedPt T y) : ‖T x - y‖ ≤ ‖x - y‖ := by
  simpa [hy.eq, dist_eq_norm] using hT.dist_le_mul x y

omit [InnerProductSpace ℝ H] in
/-- A map nonexpansive on `D` is quasinonexpansive on `D`. -/
theorem LipschitzOnWith.norm_sub_le_of_isFixedPt (hT : LipschitzOnWith 1 T D) {x : H}
    (hx : x ∈ D) {y : H} (hyD : y ∈ D) (hy : IsFixedPt T y) : ‖T x - y‖ ≤ ‖x - y‖ := by
  simpa [hy.eq, dist_eq_norm] using hT.dist_le_mul x hx y hyD

omit [InnerProductSpace ℝ H] in
/-- The fixed points of a nonexpansive map form a closed set [BC, Corollary 4.24][BC]; this is
Mathlib's `isClosed_fixedPoints` for continuous maps. -/
theorem LipschitzWith.isClosed_fixedPoints (hT : LipschitzWith 1 T) :
    IsClosed (fixedPoints T) :=
  _root_.isClosed_fixedPoints hT.continuous

/-- The fixed points of a nonexpansive map form a convex set [BC, Corollary 4.24][BC]. -/
theorem LipschitzWith.convex_fixedPoints (hT : LipschitzWith 1 T) :
    Convex ℝ (fixedPoints T) :=
  convex_fixedPoints_of_norm_sub_le fun x _ hy ↦ LipschitzWith.norm_sub_le_of_isFixedPt hT x hy

omit [InnerProductSpace ℝ H] in
/-- The fixed points in a closed set `D` of a map nonexpansive on `D` form a closed set
[BC, Corollary 4.24][BC] (there for closed convex `D` and `T : D → H`). -/
theorem LipschitzOnWith.isClosed_inter_fixedPoints (hT : LipschitzOnWith 1 T D)
    (hDc : IsClosed D) : IsClosed (D ∩ fixedPoints T) :=
  isClosed_inter_fixedPoints_of_norm_sub_le hDc fun _ hx _ hy ↦
    LipschitzOnWith.norm_sub_le_of_isFixedPt hT hx hy.1 hy.2

/-- The fixed points in a convex set `D` of a map nonexpansive on `D` form a convex set
[BC, Corollary 4.24][BC] (there for closed convex `D` and `T : D → H`). -/
theorem LipschitzOnWith.convex_inter_fixedPoints (hT : LipschitzOnWith 1 T D)
    (hD : Convex ℝ D) : Convex ℝ (D ∩ fixedPoints T) :=
  convex_inter_fixedPoints_of_norm_sub_le hD fun _ hx _ hy ↦
    LipschitzOnWith.norm_sub_le_of_isFixedPt hT hx hy.1 hy.2

/-- A map `T` nonexpansive on a nonempty closed convex set `D` gives the nonexpansive map
`T ∘ P_D` on the whole space. -/
theorem LipschitzOnWith.lipschitzWith_comp_prox_convexIndicator [CompleteSpace H]
    (hT : LipschitzOnWith 1 T D) (hD : Convex ℝ D) (hDc : IsClosed D) (hne : D.Nonempty) :
    LipschitzWith 1 (T ∘ prox (convexIndicator D)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hP := Convex.lipschitzWith_prox_convexIndicator hD hDc hne
    calc dist (T (prox (convexIndicator D) x)) (T (prox (convexIndicator D) y))
        ≤ 1 * dist (prox (convexIndicator D) x) (prox (convexIndicator D) y) :=
          hT.dist_le_mul _ (Convex.prox_convexIndicator_mem hD hDc hne x) _
            (Convex.prox_convexIndicator_mem hD hDc hne y)
      _ ≤ 1 * dist x y := by
          simpa using hP.dist_le_mul x y

/-- The points of `D` fixed by `T ∘ P_D` are the points of `D` fixed by `T`. -/
theorem inter_fixedPoints_comp_prox_convexIndicator :
    D ∩ fixedPoints (T ∘ prox (convexIndicator D)) = D ∩ fixedPoints T := by
  ext y
  refine and_congr_right fun hy ↦ ?_
  simp [mem_fixedPoints, IsFixedPt, prox_convexIndicator_of_mem hy]

/-- For a self-map `T` of a nonempty closed convex set `D`, the fixed points of `T ∘ P_D` are the
points of `D` fixed by `T`. -/
theorem fixedPoints_comp_prox_convexIndicator [CompleteSpace H] (hD : Convex ℝ D) (hDc : IsClosed D)
    (hne : D.Nonempty) (hTD : MapsTo T D D) :
    fixedPoints (T ∘ prox (convexIndicator D)) = D ∩ fixedPoints T := by
  rw [← inter_fixedPoints_comp_prox_convexIndicator]
  refine (inter_eq_right.2 fun y hy ↦ ?_).symm
  rw [← hy.eq]
  exact hTD (Convex.prox_convexIndicator_mem hD hDc hne y)

/-- The **Browder–Göhde–Kirk theorem** [BC, Theorem 4.29][BC],
[Granas–Dugundji, Theorem (4.1.3)][GranasDugundji2003] in Hilbert spaces ([Browder][Browder1965],
[Göhde][Gohde1965], [Kirk][Kirk1965]): a nonexpansive self-map of a nonempty bounded closed convex
set `D` has a fixed point in `D`. This is the case of
`ConvexAnalysis.exists_isFixedPt_of_lipschitzOnWith_of_exists_add_smul_mem` with `t = 1`. -/
theorem exists_isFixedPt_of_lipschitzOnWith_of_mapsTo [CompleteSpace H] (hD : Convex ℝ D)
    (hDc : IsClosed D) (hDb : Bornology.IsBounded D) (hne : D.Nonempty)
    (hT : LipschitzOnWith 1 T D) (hTD : MapsTo T D D) : ∃ x ∈ D, IsFixedPt T x :=
  exists_isFixedPt_of_lipschitzOnWith_of_exists_add_smul_mem hDc hD hDb hne hT
    fun x hx _ ↦ ⟨1, one_pos, by simpa using hTD hx⟩

end FixedPoints

/-! ### Browder's approximating curve -/

section Curve

variable {T : H → H} {D : Set H} {u : H}

omit [InnerProductSpace ℝ H] in
/-- For a nonexpansive `T` on a Banach space and `ε ∈ (0, 1]`, there is a unique point `z` with
`z = ε u + (1 - ε) T z` [BC, Proposition 4.30][BC] (there for `ε < 1`): the map
`z ↦ ε u + (1 - ε) T z` is a contraction. -/
theorem existsUnique_eq_smul_add_smul [NormedSpace ℝ H] [CompleteSpace H]
    (hT : LipschitzWith 1 T) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (u : H) :
    ∃! z, z = ε • u + (1 - ε) • T z := by
  have h1 : 0 ≤ 1 - ε := by linarith [hε.2]
  set K : NNReal := Real.toNNReal (1 - ε)
  have hK : (K : ℝ) = 1 - ε := Real.coe_toNNReal _ h1
  have hc : ContractingWith K fun z ↦ ε • u + (1 - ε) • T z := by
    refine ⟨Real.toNNReal_lt_one.2 (by linarith [hε.1]),
      LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [dist_eq_norm, hK, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg h1]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hT.dist_le_mul a b) h1
  have : Nonempty H := ⟨0⟩
  exact ⟨ContractingWith.fixedPoint _ hc, (ContractingWith.fixedPoint_isFixedPt hc).symm,
    fun z hz ↦ ContractingWith.fixedPoint_unique hc hz.symm⟩

/-- For a nonexpansive self-map `T` of a closed convex set `D`, `u ∈ D` and `ε ∈ (0, 1]`, there
is a unique `z ∈ D` with `z = ε u + (1 - ε) T z` [BC, Proposition 4.30][BC] (there for
`ε < 1`). -/
theorem existsUnique_mem_eq_smul_add_smul [CompleteSpace H] (hD : Convex ℝ D)
    (hDc : IsClosed D) (hT : LipschitzOnWith 1 T D) (hTD : MapsTo T D D) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hu : u ∈ D) : ∃! z, z ∈ D ∧ z = ε • u + (1 - ε) • T z := by
  have hne : D.Nonempty := ⟨u, hu⟩
  set P := prox (convexIndicator D)
  have hPD : ∀ z, P z ∈ D := Convex.prox_convexIndicator_mem hD hDc hne
  obtain ⟨z, hz, huniq⟩ := existsUnique_eq_smul_add_smul
    (LipschitzOnWith.lipschitzWith_comp_prox_convexIndicator hT hD hDc hne) hε u
  have hzD : z ∈ D := by
    rw [hz]
    exact hD hu (hTD (hPD z)) hε.1.le (by linarith [hε.2]) (by ring)
  refine ⟨z, ⟨hzD, ?_⟩, fun w ⟨hwD, hw⟩ ↦ huniq w ?_⟩
  · conv_lhs => rw [hz]
    simp [prox_convexIndicator_of_mem hzD]
  · simpa [P, prox_convexIndicator_of_mem hwD] using hw

/-- The key inequality of the approximating curve: if `T` is nonexpansive, `ε ∈ (0, 1]`,
`z = ε u + (1 - ε) T z` and `y` is a fixed point of `T`, then `⟪z - y, u - z⟫ ≥ 0`. -/
theorem inner_sub_sub_nonneg_of_eq_smul_add (hT : LipschitzWith 1 T) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) {z : H} (hz : z = ε • u + (1 - ε) • T z) {y : H}
    (hy : IsFixedPt T y) : 0 ≤ ⟪z - y, u - z⟫_ℝ := by
  have e : ε • (u - z) = (1 - ε) • ((z - y) - (T z - y)) := by
    have h0 : z - (ε • u + (1 - ε) • T z) = 0 := sub_eq_zero.2 hz
    have : ε • (u - z) - (1 - ε) • ((z - y) - (T z - y)) = -(z - (ε • u + (1 - ε) • T z)) := by
      module
    rw [h0, neg_zero, sub_eq_zero] at this
    exact this
  have h1 : ⟪z - y, T z - y⟫_ℝ ≤ ‖z - y‖ ^ 2 := by
    have := real_inner_le_norm (z - y) (T z - y)
    have h2 := LipschitzWith.norm_sub_le_of_isFixedPt hT z hy
    nlinarith [norm_nonneg (z - y)]
  have h3 : ε * ⟪z - y, u - z⟫_ℝ = (1 - ε) * (‖z - y‖ ^ 2 - ⟪z - y, T z - y⟫_ℝ) := by
    rw [← real_inner_smul_right, e, real_inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq]
  have h4 : 0 ≤ ε * ⟪z - y, u - z⟫_ℝ := by
    rw [h3]
    exact mul_nonneg (by linarith [hε.2]) (by linarith)
  exact (mul_nonneg_iff_of_pos_left hε.1).1 h4

/-- **The approximating curve moves toward the fixed points** [BC, Proposition 4.30 (vi)][BC]:
if `T` is nonexpansive, `ε ∈ (0, 1]`, `z = ε u + (1 - ε) T z` and `y` is a fixed point of `T`,
then `‖u - z‖² + ‖z - y‖² ≤ ‖u - y‖²`. -/
theorem norm_sub_sq_add_norm_sub_sq_le_of_eq_smul_add (hT : LipschitzWith 1 T) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) {z : H} (hz : z = ε • u + (1 - ε) • T z) {y : H}
    (hy : IsFixedPt T y) : ‖u - z‖ ^ 2 + ‖z - y‖ ^ 2 ≤ ‖u - y‖ ^ 2 := by
  have h := inner_sub_sub_nonneg_of_eq_smul_add hT hε hz hy
  rw [show u - y = (u - z) + (z - y) by abel, norm_add_sq_real, real_inner_comm]
  linarith

/-- On the approximating curve, `‖z - y‖² ≤ ⟪z - y, u - y⟫` for every fixed point `y`, so
`‖z - y‖ ≤ ‖u - y‖`. -/
theorem norm_sub_sq_le_inner_of_eq_smul_add (hT : LipschitzWith 1 T) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) {z : H} (hz : z = ε • u + (1 - ε) • T z) {y : H}
    (hy : IsFixedPt T y) : ‖z - y‖ ^ 2 ≤ ⟪z - y, u - y⟫_ℝ := by
  have h := inner_sub_sub_nonneg_of_eq_smul_add hT hε hz hy
  rw [show u - y = (u - z) + (z - y) by abel, inner_add_right, real_inner_self_eq_norm_sq]
  linarith

omit [InnerProductSpace ℝ H] in
/-- The residual on the approximating curve, the first identity of
[BC, Proposition 4.30 (iv)][BC]: if `z = ε u + (1 - ε) T z`, then `z - T z = ε (u - T z)`. -/
theorem sub_apply_eq_smul_of_eq_smul_add [Module ℝ H] {ε : ℝ} {z : H}
    (hz : z = ε • u + (1 - ε) • T z) :
    z - T z = ε • (u - T z) := by
  have h0 : z - (ε • u + (1 - ε) • T z) = 0 := sub_eq_zero.2 hz
  have : z - T z - ε • (u - T z) = z - (ε • u + (1 - ε) • T z) := by module
  rw [h0, sub_eq_zero] at this
  exact this

/-- The residual on the approximating curve is at most `2 ε ‖u - y‖` for every fixed point `y`
of a nonexpansive `T`. -/
theorem norm_sub_apply_le_of_eq_smul_add (hT : LipschitzWith 1 T) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) {z : H} (hz : z = ε • u + (1 - ε) • T z) {y : H}
    (hy : IsFixedPt T y) : ‖z - T z‖ ≤ 2 * ε * ‖u - y‖ := by
  have hzy := norm_le_norm_of_norm_sq_le_inner (norm_sub_sq_le_inner_of_eq_smul_add hT hε hz hy)
  have hTz := LipschitzWith.norm_sub_le_of_isFixedPt hT z hy
  rw [sub_apply_eq_smul_of_eq_smul_add hz, norm_smul, Real.norm_of_nonneg hε.1.le]
  have : ‖u - T z‖ ≤ 2 * ‖u - y‖ := by
    calc ‖u - T z‖ = ‖(u - y) - (T z - y)‖ := by congr 1; abel
      _ ≤ ‖u - y‖ + ‖T z - y‖ := norm_sub_le _ _
      _ ≤ 2 * ‖u - y‖ := by linarith
  nlinarith [hε.1]

/-- **Browder's theorem on the approximating curve** [BC, Proposition 4.30 (vii)][BC]
([Browder][Browder1967]): for a nonexpansive `T` with a fixed point on a Hilbert space, the
points `z ε = ε u + (1 - ε) T (z ε)` converge in norm to the projection of `u` onto the fixed
points of `T` as `ε ↓ 0`. The equation is needed only for small `ε > 0`. -/
theorem tendsto_prox_fixedPoints_of_eq_smul_add [CompleteSpace H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) {z : ℝ → H}
    (hz : ∀ᶠ ε in 𝓝[>] 0, z ε = ε • u + (1 - ε) • T (z ε)) :
    Tendsto z (𝓝[>] 0) (𝓝 (prox (convexIndicator (fixedPoints T)) u)) := by
  set C := fixedPoints T
  have hCc : IsClosed C := LipschitzWith.isClosed_fixedPoints hT
  have hCv : Convex ℝ C := LipschitzWith.convex_fixedPoints hT
  set p := prox (convexIndicator C) u
  have hp : IsFixedPt T p := Convex.prox_convexIndicator_mem hCv hCc hfix u
  rw [tendsto_iff_seq_tendsto]
  intro e he
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.eventually (hz.and (Ioo_mem_nhdsGT one_pos)))
  rw [← tendsto_add_atTop_iff_nat N]
  have hε : ∀ k, e (k + N) ∈ Ioc (0 : ℝ) 1 := fun k ↦
    Ioo_subset_Ioc_self (hN _ (Nat.le_add_left N k)).2
  have hw : ∀ k, z (e (k + N)) = e (k + N) • u + (1 - e (k + N)) • T (z (e (k + N))) :=
    fun k ↦ (hN _ (Nat.le_add_left N k)).1
  have hle : ∀ k, ‖z (e (k + N)) - p‖ ≤ ‖u - p‖ := fun k ↦
    norm_le_norm_of_norm_sq_le_inner (norm_sub_sq_le_inner_of_eq_smul_add hT (hε k) (hw k) hp)
  have hbdd : Bornology.IsBounded (range fun k ↦ z (e (k + N))) := by
    refine (isBounded_iff_subset_closedBall p).2 ⟨‖u - p‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hle k
  have hres : Tendsto (fun k ↦ z (e (k + N)) - T (z (e (k + N)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ norm_sub_apply_le_of_eq_smul_add hT (hε k) (hw k) hp) ?_
    simpa using ((he0.comp (tendsto_add_atTop_nat N)).const_mul 2).mul_const ‖u - p‖
  refine tendsto_of_norm_sub_sq_le_inner_add (C := C) (w := u - p) (e := fun _ ↦ 0) hbdd
    (fun c φ hφ hc ↦ LipschitzWith.isFixedPt_of_tendsto_toWeakSpace hT hc
      (hres.comp hφ.tendsto_atTop)) (fun c hc ↦ Convex.inner_sub_prox_convexIndicator_le hCv hCc
      hfix u hc) tendsto_const_nhds fun k ↦ ?_
  simpa using norm_sub_sq_le_inner_of_eq_smul_add hT (hε k) (hw k) hp

/-- **Browder's theorem on the approximating curve** [BC, Proposition 4.30 (vii)][BC] on a domain,
for a nonexpansive self-map `T` of a closed convex set `D` with a fixed point in `D`: points
`z ε ∈ D` with `z ε = ε u + (1 - ε) T (z ε)` for all small `ε > 0` converge in norm to the
projection of `u` onto the fixed points of `T` in `D` as `ε ↓ 0`. [BC] takes `u ∈ D` and the
curve for all `ε ∈ (0, 1)`; here `u` may lie outside `D` (`z ε ∈ D` is then a condition on `u`
and `ε`, which holds for instance for `D = [0, 2]`, `u = 3` and `T = P_[0,1]` with
`z ε = 1 + 2 ε`, `ε ≤ 1/2`). -/
theorem tendsto_prox_inter_fixedPoints_of_eq_smul_add [CompleteSpace H] (hD : Convex ℝ D)
    (hDc : IsClosed D) (hT : LipschitzOnWith 1 T D) (hTD : MapsTo T D D)
    (hfix : (D ∩ fixedPoints T).Nonempty) {z : ℝ → H}
    (hz : ∀ᶠ ε in 𝓝[>] 0, z ε ∈ D ∧ z ε = ε • u + (1 - ε) • T (z ε)) :
    Tendsto z (𝓝[>] 0) (𝓝 (prox (convexIndicator (D ∩ fixedPoints T)) u)) := by
  have hne : D.Nonempty := hfix.mono inter_subset_left
  have hfix' := fixedPoints_comp_prox_convexIndicator hD hDc hne hTD
  rw [← hfix'] at hfix ⊢
  refine tendsto_prox_fixedPoints_of_eq_smul_add
    (LipschitzOnWith.lipschitzWith_comp_prox_convexIndicator hT hD hDc hne) hfix
    (hz.mono fun ε hε ↦ ?_)
  simpa [prox_convexIndicator_of_mem hε.1] using hε.2

/-- Without fixed points the approximating curve is unbounded [BC, Proposition 4.30 (v)][BC]: if
a nonexpansive `T` on a Hilbert space has no fixed point and `z ε = ε u + (1 - ε) T (z ε)` for
all small `ε > 0`, then `‖z ε‖ → ∞` as `ε ↓ 0`. -/
theorem tendsto_norm_atTop_of_eq_smul_add [CompleteSpace H] (hT : LipschitzWith 1 T)
    (hfix : fixedPoints T = ∅) {z : ℝ → H}
    (hz : ∀ᶠ ε in 𝓝[>] 0, z ε = ε • u + (1 - ε) • T (z ε)) :
    Tendsto (fun ε ↦ ‖z ε‖) (𝓝[>] 0) atTop := by
  rw [tendsto_iff_seq_tendsto]
  intro e he
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin he
  by_contra hne
  obtain ⟨M, hM⟩ : ∃ M, ∃ᶠ n in atTop, ‖z (e n)‖ < M := by
    simpa [Filter.tendsto_atTop, not_eventually, not_le, frequently_atTop] using hne
  obtain ⟨φ, hφ, hφM⟩ := extraction_of_frequently_atTop
    (hM.and_eventually (he.eventually (hz.and (Ioo_mem_nhdsGT one_pos))))
  obtain ⟨c, ψ, hψ, hc⟩ := tendsto_toWeakSpace_subseq_of_isBounded
    (x := fun k ↦ z (e (φ k))) ((isBounded_iff_forall_norm_le).2
      ⟨M, by rintro _ ⟨k, rfl⟩; exact (hφM k).1.le⟩)
  -- the residuals `z - T z = ε (u - T z)` tend to `0`
  have hres : Tendsto (fun k ↦ z (e (φ (ψ k))) - T (z (e (φ (ψ k))))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ e (φ (ψ k)) * (‖u‖ + ‖T 0‖ + M)) (fun k ↦ ?_) ?_
    · have hk := hφM (ψ k)
      rw [sub_apply_eq_smul_of_eq_smul_add hk.2.1, norm_smul,
        Real.norm_of_nonneg hk.2.2.1.le]
      have hT0 : ‖T (z (e (φ (ψ k)))) - T 0‖ ≤ ‖z (e (φ (ψ k)))‖ := by
        simpa [dist_eq_norm] using hT.dist_le_mul (z (e (φ (ψ k)))) 0
      have : ‖u - T (z (e (φ (ψ k))))‖ ≤ ‖u‖ + ‖T 0‖ + M := by
        calc ‖u - T (z (e (φ (ψ k))))‖ ≤ ‖u‖ + ‖T (z (e (φ (ψ k)))) - T 0‖ + ‖T 0‖ := by
              calc ‖u - T (z (e (φ (ψ k))))‖
                  = ‖u - (T (z (e (φ (ψ k)))) - T 0) - T 0‖ := by congr 1; abel
                _ ≤ ‖u - (T (z (e (φ (ψ k)))) - T 0)‖ + ‖T 0‖ := norm_sub_le _ _
                _ ≤ ‖u‖ + ‖T (z (e (φ (ψ k)))) - T 0‖ + ‖T 0‖ := by
                    gcongr; exact norm_sub_le _ _
          _ ≤ ‖u‖ + ‖T 0‖ + M := by linarith [hk.1]
      exact mul_le_mul_of_nonneg_left this hk.2.2.1.le
    · simpa using (he0.comp (hφ.comp hψ).tendsto_atTop).mul_const (‖u‖ + ‖T 0‖ + M)
  have := LipschitzWith.isFixedPt_of_tendsto_toWeakSpace hT hc hres
  rw [← mem_fixedPoints, hfix] at this
  exact this

end Curve

/-! ### Halpern's iteration -/

section Halpern

variable {T : H → H} {D : Set H} {u : H} {t : ℕ → ℝ} {x : ℕ → H}

/-- If every weak sequential cluster point `z` of a bounded sequence `x` in a Hilbert space
satisfies `⟪z, w⟫ ≤ r`, then `limsup ⟪x n, w⟫ ≤ r`, written as `⟪x n, w⟫ ≤ r + ε` eventually for
every `ε > 0` (the step (30.16) in the proof of [BC, Theorem 30.1][BC]). -/
theorem eventually_inner_le_add_of_isBounded [CompleteSpace H] {x : ℕ → H}
    (hx : Bornology.IsBounded (range x)) {w : H} {r : ℝ}
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
        ⟪z, w⟫_ℝ ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ⟪x n, w⟫_ℝ ≤ r + ε := by
  by_contra h
  rw [not_eventually] at h
  simp only [not_le] at h
  obtain ⟨φ, hφ, hφx⟩ := extraction_of_frequently_atTop h
  obtain ⟨z, ψ, hψ, hz⟩ := tendsto_toWeakSpace_subseq_of_isBounded (x := fun k ↦ x (φ k))
    (hx.subset (range_comp_subset_range φ x))
  have h1 := hclus z (φ ∘ ψ) (hφ.comp hψ) hz
  have h2 := ge_of_tendsto' (tendsto_inner_of_tendsto_toWeakSpace hz w)
    fun k ↦ (hφx (ψ k)).le
  linarith

omit [InnerProductSpace ℝ H] in
/-- Halpern's iteration `x (n + 1) = t n u + (1 - t n) T (x n)` with `t n ∈ [0, 1]` stays in the
ball around a fixed point `y` of a nonexpansive `T` of radius `max ‖x 0 - y‖ ‖u - y‖`. -/
theorem halpern_norm_sub_le [NormedSpace ℝ H] (hT : LipschitzWith 1 T)
    (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1) (hx : ∀ n, x (n + 1) = t n • u + (1 - t n) • T (x n))
    {y : H} (hy : IsFixedPt T y) (n : ℕ) :
    ‖x n - y‖ ≤ max ‖x 0 - y‖ ‖u - y‖ := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have e : x (n + 1) - y = t n • (u - y) + (1 - t n) • (T (x n) - y) := by
      rw [hx n]
      module
    have h0 := (ht n).1
    have h1 : 0 ≤ 1 - t n := sub_nonneg.2 (ht n).2
    have hTx := LipschitzWith.norm_sub_le_of_isFixedPt hT (x n) hy
    rw [e]
    calc ‖t n • (u - y) + (1 - t n) • (T (x n) - y)‖
        ≤ t n * ‖u - y‖ + (1 - t n) * ‖T (x n) - y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
      _ ≤ t n * max ‖x 0 - y‖ ‖u - y‖ + (1 - t n) * max ‖x 0 - y‖ ‖u - y‖ := by
          gcongr
          · exact le_max_right _ _
          · exact hTx.trans ih
      _ = max ‖x 0 - y‖ ‖u - y‖ := by ring

omit [InnerProductSpace ℝ H] in
/-- Along Halpern's iteration of a nonexpansive `T` with `t n ∈ [0, 1]` and a fixed point `y`,
`‖u - T (x n)‖ ≤ ‖u - y‖ + max ‖x 0 - y‖ ‖u - y‖`. -/
theorem halpern_norm_sub_apply_le [NormedSpace ℝ H] (hT : LipschitzWith 1 T)
    (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1) (hx : ∀ n, x (n + 1) = t n • u + (1 - t n) • T (x n)) {y : H}
    (hy : IsFixedPt T y) (n : ℕ) : ‖u - T (x n)‖ ≤ ‖u - y‖ + max ‖x 0 - y‖ ‖u - y‖ :=
  calc ‖u - T (x n)‖ = ‖(u - y) - (T (x n) - y)‖ := by congr 1; abel
    _ ≤ ‖u - y‖ + ‖T (x n) - y‖ := norm_sub_le _ _
    _ ≤ ‖u - y‖ + max ‖x 0 - y‖ ‖u - y‖ := by
        linarith [(LipschitzWith.norm_sub_le_of_isFixedPt hT (x n) hy).trans
          (halpern_norm_sub_le hT ht hx hy n)]

omit [InnerProductSpace ℝ H] in
/-- The step estimate (30.11) in the proof of [BC, Theorem 30.1][BC]: for Halpern's iteration of
a nonexpansive `T` with `t n ∈ [0, 1]`,
`‖x (n + 2) - x (n + 1)‖ ≤ (1 - t (n + 1)) ‖x (n + 1) - x n‖ + |t (n + 1) - t n| ‖u - T (x n)‖`.
-/
theorem halpern_norm_sub_succ_le [NormedSpace ℝ H] (hT : LipschitzWith 1 T)
    (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1) (hx : ∀ n, x (n + 1) = t n • u + (1 - t n) • T (x n)) (n : ℕ) :
    ‖x (n + 2) - x (n + 1)‖ ≤
      (1 - t (n + 1)) * ‖x (n + 1) - x n‖ + |t (n + 1) - t n| * ‖u - T (x n)‖ := by
  have h1 : x (n + 2) = t (n + 1) • u + (1 - t (n + 1)) • T (x (n + 1)) := hx (n + 1)
  have e : x (n + 2) - x (n + 1) =
      (t (n + 1) - t n) • (u - T (x n)) + (1 - t (n + 1)) • (T (x (n + 1)) - T (x n)) := by
    rw [h1, hx n]
    module
  have h0 : 0 ≤ 1 - t (n + 1) := sub_nonneg.2 (ht (n + 1)).2
  have hL : ‖T (x (n + 1)) - T (x n)‖ ≤ ‖x (n + 1) - x n‖ := by
    simpa [dist_eq_norm] using hT.dist_le_mul (x (n + 1)) (x n)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg h0]
  nlinarith [mul_le_mul_of_nonneg_left hL h0]

/-- **Halpern's iteration, the strong convergence step** of the proof of
[BC, Theorem 30.1][BC]: for a nonexpansive `T` with a fixed point on a Hilbert space,
`t n ∈ [0, 1]`, `t n → 0` and `∑ t n = ∞`, if Halpern's iteration
`x (n + 1) = t n u + (1 - t n) T (x n)` is asymptotically regular, `x (n + 1) - x n → 0`, then it
converges in norm to the projection of `u` onto the fixed points of `T`. -/
theorem halpern_tendsto_of_tendsto_sub [CompleteSpace H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    (ht0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop)
    (hx : ∀ n, x (n + 1) = t n • u + (1 - t n) • T (x n))
    (hreg : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (fixedPoints T)) u)) := by
  set C := fixedPoints T
  have hCc : IsClosed C := LipschitzWith.isClosed_fixedPoints hT
  have hCv : Convex ℝ C := LipschitzWith.convex_fixedPoints hT
  set p := prox (convexIndicator C) u
  have hp : IsFixedPt T p := Convex.prox_convexIndicator_mem hCv hCc hfix u
  set R := max ‖x 0 - p‖ ‖u - p‖
  have hR : ∀ n, ‖x n - p‖ ≤ R := halpern_norm_sub_le hT ht hx hp
  have huT : ∀ n, ‖u - T (x n)‖ ≤ ‖u - p‖ + R := halpern_norm_sub_apply_le hT ht hx hp
  -- the residuals `x n - T (x n)` tend to `0` (30.14)
  have hres : Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 0) := by
    have e : ∀ n, x n - T (x n) = -(x (n + 1) - x n) + t n • (u - T (x n)) := fun n ↦ by
      rw [hx n]
      module
    have h2 : Tendsto (fun n ↦ t n • (u - T (x n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ t n * (‖u - p‖ + R)) (fun n ↦ ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (ht n).1]
        exact mul_le_mul_of_nonneg_left (huT n) (ht n).1
      · simpa using ht0.mul_const (‖u - p‖ + R)
    simpa [e] using hreg.neg.add h2
  have hbdd : Bornology.IsBounded (range x) := by
    refine (isBounded_iff_subset_closedBall p).2 ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hR n
  -- `limsup ⟪T (x n) - p, u - p⟫ ≤ 0` (30.16)
  have hlim : ∀ ε > 0, ∀ᶠ n in atTop, ⟪T (x n) - p, u - p⟫_ℝ ≤ ε := by
    intro ε hε
    have h1 := eventually_inner_le_add_of_isBounded hbdd (w := u - p) (r := ⟪p, u - p⟫_ℝ)
      (fun z φ hφ hz ↦ by
        have hzC : z ∈ C := LipschitzWith.isFixedPt_of_tendsto_toWeakSpace hT hz
          (hres.comp hφ.tendsto_atTop)
        have := Convex.inner_sub_prox_convexIndicator_le hCv hCc hfix u hzC
        rw [inner_sub_left] at this
        linarith) (half_pos hε)
    have h2 : Tendsto (fun n ↦ ⟪x n - T (x n), u - p⟫_ℝ) atTop (𝓝 0) := by
      simpa using hres.inner (tendsto_const_nhds (x := u - p))
    filter_upwards [h1, h2.eventually (Iio_mem_nhds (half_pos hε)),
      h2.eventually (Ioi_mem_nhds (neg_lt_zero.2 (half_pos hε)))] with n hn hn2 hn3
    have e : ⟪T (x n) - p, u - p⟫_ℝ =
        ⟪x n, u - p⟫_ℝ - ⟪p, u - p⟫_ℝ - ⟪x n - T (x n), u - p⟫_ℝ := by
      rw [← inner_sub_left, ← inner_sub_left]
      congr 1
      abel
    linarith
  -- the recursion (30.18) and the sequence lemma
  set b : ℕ → ℝ := fun n ↦ t n * ‖u - p‖ ^ 2 + 2 * max ⟪T (x n) - p, u - p⟫_ℝ 0
  have hb : ∀ ε > 0, ∀ᶠ n in atTop, b n ≤ ε := by
    intro ε hε
    have h1 : Tendsto (fun n ↦ t n * ‖u - p‖ ^ 2) atTop (𝓝 0) := by
      simpa using ht0.mul_const (‖u - p‖ ^ 2)
    filter_upwards [h1.eventually (Iio_mem_nhds (half_pos hε)), hlim (ε / 4) (by positivity)]
      with n hn1 hn2
    have : max ⟪T (x n) - p, u - p⟫_ℝ 0 ≤ ε / 4 := max_le hn2 (by positivity)
    simp only [b]
    linarith
  have hrec : ∀ n, ‖x (n + 1) - p‖ ^ 2 ≤ (1 - t n) * ‖x n - p‖ ^ 2 + t n * b n + 0 := by
    intro n
    have e : x (n + 1) - p = t n • (u - p) + (1 - t n) • (T (x n) - p) := by
      rw [hx n]
      module
    have h0 := (ht n).1
    have h1 : 0 ≤ 1 - t n := sub_nonneg.2 (ht n).2
    rw [e, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
    have hsq : ‖T (x n) - p‖ ^ 2 ≤ ‖x n - p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (LipschitzWith.norm_sub_le_of_isFixedPt hT (x n) hp) 2
    have hmax : (1 - t n) * ⟪u - p, T (x n) - p⟫_ℝ ≤ max ⟪T (x n) - p, u - p⟫_ℝ 0 := by
      rw [real_inner_comm]
      rcases le_total 0 ⟪T (x n) - p, u - p⟫_ℝ with hi | hi
      · rw [max_eq_left hi]
        nlinarith
      · rw [max_eq_right hi]
        nlinarith
    have hq : (1 - t n) ^ 2 * ‖T (x n) - p‖ ^ 2 ≤ (1 - t n) * ‖x n - p‖ ^ 2 := by
      have : (1 - t n) ^ 2 ≤ 1 - t n := by nlinarith [(ht n).2]
      calc (1 - t n) ^ 2 * ‖T (x n) - p‖ ^ 2 ≤ (1 - t n) * ‖T (x n) - p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ ≤ (1 - t n) * ‖x n - p‖ ^ 2 := mul_le_mul_of_nonneg_left hsq h1
    simp only [b]
    nlinarith [mul_le_mul_of_nonneg_left hmax h0]
  have hsq := tendsto_zero_of_le_one_sub_mul_add (a := fun n ↦ ‖x n - p‖ ^ 2) (c := fun _ ↦ 0)
    (fun n ↦ sq_nonneg _) ht hsum hb summable_zero (Eventually.of_forall hrec)
  exact tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_tendsto_norm_sq hsq)

omit [InnerProductSpace ℝ H] in
/-- Asymptotic regularity from a step recursion: if a sequence `x` in a normed group satisfies
`‖x (n + 2) - x (n + 1)‖ ≤ (1 - t (n + 1)) ‖x (n + 1) - x n‖ + t (n + 1) b n + c n` for all large
`n`, with `t n ∈ [0, 1]`, `∑ t n = ∞`, and `b`, `c` as in
`ConvexAnalysis.tendsto_zero_of_le_one_sub_mul_add`, then `x (n + 1) - x n → 0`. For Halpern's
iteration this gives the conditions of Wittmann and of Xu (with (30.11)). -/
theorem tendsto_sub_succ_of_norm_sub_succ_le {b c : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop)
    (hb : ∀ ε > 0, ∀ᶠ n in atTop, b n ≤ ε) (hcs : Summable c)
    (h : ∀ᶠ n in atTop, ‖x (n + 2) - x (n + 1)‖ ≤
      (1 - t (n + 1)) * ‖x (n + 1) - x n‖ + t (n + 1) * b n + c n) :
    Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) := by
  have hsum' : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t (k + 1)) atTop atTop := by
    have e : ∀ N, ∑ k ∈ Finset.range N, t (k + 1) = ∑ k ∈ Finset.range (N + 1), t k - t 0 :=
      fun N ↦ by rw [Finset.sum_range_succ']; ring
    simp_rw [e]
    exact tendsto_atTop_add_const_right _ _ (hsum.comp (tendsto_add_atTop_nat 1))
  exact tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_zero_of_le_one_sub_mul_add
    (fun n ↦ norm_nonneg _) (fun n ↦ ht (n + 1)) hsum' hb hcs h)

/-- **The Halpern–Wittmann theorem** [BC, Theorem 30.1][BC] ([Halpern][Halpern1967],
[Wittmann][Wittmann1992]): for a nonexpansive `T` with a fixed point on a Hilbert space, an anchor
`u`, a start `x 0`, and `t n ∈ [0, 1]` with `t n → 0`, `∑ t n = ∞` and
`∑ |t (n + 1) - t n| < ∞`, Halpern's iteration `x (n + 1) = t n u + (1 - t n) T (x n)` converges
in norm to the projection of `u` onto the fixed points of `T`. [BC] takes `t n ∈ (0, 1)` and `T`
on a closed convex set (`ConvexAnalysis.halpern_tendsto_of_mapsTo`). -/
theorem halpern_tendsto [CompleteSpace H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    (ht0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop)
    (hvar : Summable fun n ↦ |t (n + 1) - t n|)
    (hx : ∀ n, x (n + 1) = t n • u + (1 - t n) • T (x n)) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (fixedPoints T)) u)) := by
  obtain ⟨y, hy⟩ := hfix
  set M := ‖u - y‖ + max ‖x 0 - y‖ ‖u - y‖
  have huT : ∀ n, ‖u - T (x n)‖ ≤ M := halpern_norm_sub_apply_le hT ht hx hy
  refine halpern_tendsto_of_tendsto_sub hT ⟨y, hy⟩ ht ht0 hsum hx
    (tendsto_sub_succ_of_norm_sub_succ_le (b := fun _ ↦ 0) ht hsum (fun _ hε ↦
      Eventually.of_forall fun _ ↦ hε.le) (hvar.mul_left M)
      (Eventually.of_forall fun n ↦ ?_))
  have h1 := halpern_norm_sub_succ_le hT ht hx n
  have h2 := mul_le_mul_of_nonneg_left (huT n) (abs_nonneg (t (n + 1) - t n))
  simp only [mul_zero, add_zero]
  linarith

/-- **Halpern's iteration under Xu's condition** ([Xu][Xu2002a], [Xu][Xu2002]):
[BC, Theorem 30.1][BC] with the condition `∑ |t (n + 1) - t n| < ∞` replaced by
`t n / t (n + 1) → 1`. For a nonexpansive `T` with
a fixed point on a Hilbert space and `t n ∈ [0, 1]` with `t n → 0` and `∑ t n = ∞`, Halpern's
iteration `x (n + 1) = t n u + (1 - t n) T (x n)` converges in norm to the projection of `u` onto
the fixed points of `T`. -/
theorem halpern_tendsto_of_tendsto_div [CompleteSpace H] (hT : LipschitzWith 1 T)
    (hfix : (fixedPoints T).Nonempty) (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    (ht0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop)
    (hratio : Tendsto (fun n ↦ t n / t (n + 1)) atTop (𝓝 1))
    (hx : ∀ n, x (n + 1) = t n • u + (1 - t n) • T (x n)) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (fixedPoints T)) u)) := by
  obtain ⟨y, hy⟩ := hfix
  set M := ‖u - y‖ + max ‖x 0 - y‖ ‖u - y‖
  have huT : ∀ n, ‖u - T (x n)‖ ≤ M := halpern_norm_sub_apply_le hT ht hx hy
  have hM : 0 ≤ M := by positivity
  have hb : Tendsto (fun n ↦ M * |1 - t n / t (n + 1)|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).abs.const_mul M
  refine halpern_tendsto_of_tendsto_sub hT ⟨y, hy⟩ ht ht0 hsum hx
    (tendsto_sub_succ_of_norm_sub_succ_le (b := fun n ↦ M * |1 - t n / t (n + 1)|)
      (c := fun _ ↦ 0) ht hsum (fun ε hε ↦ (hb.eventually (Iio_mem_nhds hε)).mono fun _ h ↦ h.le)
      summable_zero ?_)
  filter_upwards [hratio.eventually (Ioi_mem_nhds one_half_lt_one)] with n hn
  have hpos : 0 < t (n + 1) := by
    rcases (ht (n + 1)).1.lt_or_eq with h | h
    · exact h
    · simp only [← h, div_zero] at hn
      norm_num at hn
  have e : t (n + 1) * (M * |1 - t n / t (n + 1)|) = |t (n + 1) - t n| * M := by
    rw [mul_left_comm, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub, mul_one,
      mul_div_cancel₀ _ hpos.ne', mul_comm]
  have h1 := halpern_norm_sub_succ_le hT ht hx n
  have h2 := mul_le_mul_of_nonneg_left (huT n) (abs_nonneg (t (n + 1) - t n))
  rw [e, add_zero]
  linarith

/-- **The Halpern–Wittmann theorem** [BC, Theorem 30.1][BC] as stated there, for a nonexpansive
self-map `T` of a nonempty closed convex set `D` with a fixed point in `D`: for `u`, `x 0 ∈ D` and
`t n ∈ [0, 1]` with `t n → 0`, `∑ t n = ∞` and `∑ |t (n + 1) - t n| < ∞`, Halpern's iteration
`x (n + 1) = t n u + (1 - t n) T (x n)` converges in norm to the projection of `u` onto the fixed
points of `T` in `D`. -/
theorem halpern_tendsto_of_mapsTo [CompleteSpace H] (hD : Convex ℝ D) (hDc : IsClosed D)
    (hT : LipschitzOnWith 1 T D) (hTD : MapsTo T D D) (hfix : (D ∩ fixedPoints T).Nonempty)
    (hu : u ∈ D) (hx0 : x 0 ∈ D) (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    (ht0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop)
    (hvar : Summable fun n ↦ |t (n + 1) - t n|)
    (hx : ∀ n, x (n + 1) = t n • u + (1 - t n) • T (x n)) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (D ∩ fixedPoints T)) u)) := by
  have hne : D.Nonempty := hfix.mono inter_subset_left
  have hxD : ∀ n, x n ∈ D := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hx n]
      exact hD hu (hTD ih) (ht n).1 (sub_nonneg.2 (ht n).2) (by ring)
  have hfix' := fixedPoints_comp_prox_convexIndicator hD hDc hne hTD
  rw [← hfix'] at hfix ⊢
  refine halpern_tendsto (LipschitzOnWith.lipschitzWith_comp_prox_convexIndicator hT hD hDc hne)
    hfix ht ht0 hsum hvar fun n ↦ ?_
  simpa [prox_convexIndicator_of_mem (hxD n)] using hx n

section Average

variable {ι : Type*} [Fintype ι] {S : ι → H → H} {ω : ι → ℝ}

/-- **Fixed points of an average of quasinonexpansive maps** [BC, Proposition 4.47][BC] (there for
`S i : D → H` on a set `D`; here on `H`): if each
`S i` is quasinonexpansive, the `S i` have a common fixed point, `ω i > 0` and `∑ ω i = 1`, then
the fixed points of `∑ ω i S i` are the common fixed points of the `S i`. -/
theorem fixedPoints_sum_smul_eq_iInter
    (hS : ∀ i x, ∀ y ∈ fixedPoints (S i), ‖S i x - y‖ ≤ ‖x - y‖)
    (hne : (⋂ i, fixedPoints (S i)).Nonempty) (hω : ∀ i, 0 < ω i) (hω1 : ∑ i, ω i = 1) :
    fixedPoints (fun x ↦ ∑ i, ω i • S i x) = ⋂ i, fixedPoints (S i) := by
  refine subset_antisymm (fun x hx ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨y, hy⟩ := hne
    rw [mem_iInter] at hy
    -- `2 ⟪S i x - x, x - y⟫ ≤ -‖S i x - x‖²` (4.43)
    have h1 : ∀ i, 2 * ⟪S i x - x, x - y⟫_ℝ ≤ -‖S i x - x‖ ^ 2 := fun i ↦ by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hS i x y (hy i)) 2
      rw [show S i x - y = (S i x - x) + (x - y) by abel, norm_add_sq_real] at h
      linarith
    have h0 : ∑ i, ω i • (S i x - x) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hω1, one_smul]
      exact sub_eq_zero.2 hx
    have h2 : ∑ i, ω i * (2 * ⟪S i x - x, x - y⟫_ℝ) = 0 := by
      simp_rw [mul_left_comm (ω _) 2, ← Finset.mul_sum, ← real_inner_smul_left,
        ← sum_inner, h0, inner_zero_left, mul_zero]
    have h3 : ∑ i, ω i * ‖S i x - x‖ ^ 2 ≤ 0 := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (h1 i) (hω i).le
      simp only [mul_neg, Finset.sum_neg_distrib] at this
      linarith
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hω i).le (sq_nonneg ‖S i x - x‖)).1
      (le_antisymm h3 (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i).le (sq_nonneg _)))
    refine mem_iInter.2 fun i ↦ ?_
    have := h4 i (Finset.mem_univ i)
    rw [mul_eq_zero, or_iff_right (hω i).ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
    exact this
  · rw [mem_iInter] at hy
    change ∑ i, ω i • S i y = y
    simp_rw [(hy _).eq, ← Finset.sum_smul, hω1, one_smul]

omit [InnerProductSpace ℝ H] in
/-- An average `∑ ω i S i` of nonexpansive maps with `ω i ≥ 0` and `∑ ω i = 1` is
nonexpansive. -/
theorem lipschitzWith_sum_smul [NormedSpace ℝ H] (hS : ∀ i, LipschitzWith 1 (S i))
    (hω : ∀ i, 0 ≤ ω i) (hω1 : ∑ i, ω i = 1) : LipschitzWith 1 fun x ↦ ∑ i, ω i • S i x :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ i, (ω i • S i a - ω i • S i b)‖ ≤ ∑ i, ‖ω i • S i a - ω i • S i b‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, ω i * dist a b := Finset.sum_le_sum fun i _ ↦ by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hω i), ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (by simpa using (hS i).dist_le_mul a b) (hω i)
      _ = 1 * dist a b := by rw [← Finset.sum_mul, hω1]
      _ = ((1 : NNReal) : ℝ) * dist a b := by simp

/-- **Halpern's iteration for an average of nonexpansive maps** [BC, Corollary 30.2][BC] (there
on a closed convex set): for nonexpansive `S i` with a common fixed point, `ω i > 0` with
`∑ ω i = 1`, and `t n` as in `ConvexAnalysis.halpern_tendsto`, the iteration
`x (n + 1) = t n u + (1 - t n) ∑ ω i S i (x n)` converges in norm to the projection of `u` onto
the common fixed points of the `S i`. -/
theorem halpern_sum_smul_tendsto [CompleteSpace H] (hS : ∀ i, LipschitzWith 1 (S i))
    (hne : (⋂ i, fixedPoints (S i)).Nonempty) (hω : ∀ i, 0 < ω i) (hω1 : ∑ i, ω i = 1)
    (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1) (ht0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop)
    (hvar : Summable fun n ↦ |t (n + 1) - t n|)
    (hx : ∀ n, x (n + 1) = t n • u + (1 - t n) • ∑ i, ω i • S i (x n)) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (⋂ i, fixedPoints (S i))) u)) := by
  have e := fixedPoints_sum_smul_eq_iInter
    (fun i x _ hy ↦ LipschitzWith.norm_sub_le_of_isFixedPt (hS i) x hy) hne hω hω1
  rw [← e] at hne ⊢
  exact halpern_tendsto (lipschitzWith_sum_smul hS (fun i ↦ (hω i).le) hω1) hne ht ht0 hsum
    hvar hx

/-- **Halpern's iteration with averaged projections**, the sequence `x n` of
[BC, Example 30.4][BC] (there with `t n = 1 / (n + 2)`): for closed convex sets `C i` with a
common point, `ω i > 0` with `∑ ω i = 1`, and `t n` as in `ConvexAnalysis.halpern_tendsto`, the
iteration
`x (n + 1) = t n u + (1 - t n) ∑ ω i P_{C i} (x n)` converges in norm to the projection of `u`
onto `⋂ i, C i`. -/
theorem halpern_sum_prox_convexIndicator_tendsto [CompleteSpace H] {C : ι → Set H}
    (hC : ∀ i, Convex ℝ (C i)) (hCc : ∀ i, IsClosed (C i)) (hne : (⋂ i, C i).Nonempty)
    (hω : ∀ i, 0 < ω i) (hω1 : ∑ i, ω i = 1)
    (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1) (ht0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop)
    (hvar : Summable fun n ↦ |t (n + 1) - t n|)
    (hx : ∀ n, x (n + 1) = t n • u + (1 - t n) • ∑ i, ω i • prox (convexIndicator (C i)) (x n)) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (⋂ i, C i)) u)) := by
  have hCne : ∀ i, (C i).Nonempty := fun i ↦ hne.mono (iInter_subset C i)
  have e : (⋂ i, fixedPoints (prox (convexIndicator (C i)))) = ⋂ i, C i :=
    iInter_congr fun i ↦ Convex.fixedPoints_prox_convexIndicator (hC i) (hCc i) (hCne i)
  rw [← e] at hne ⊢
  exact halpern_sum_smul_tendsto
    (fun i ↦ Convex.lipschitzWith_prox_convexIndicator (hC i) (hCc i) (hCne i)) hne hω hω1 ht
    ht0 hsum hvar hx

end Average

end Halpern

/-! ### Strongly convergent forward–backward methods -/

section HaugazeauForwardBackward

variable [CompleteSpace H] {x : ℕ → H}

omit [CompleteSpace H] in
/-- For a nonexpansive `N`, the map `(id + N) / 2`, written `u ↦ u + (N u - u) / 2`, is firmly
nonexpansive [BC, Proposition 4.4][BC] (`(iii) ⇒ (i)`); its fixed points are those of `N`
(`ConvexAnalysis.fixedPoints_add_smul_sub`). -/
theorem LipschitzWith.isFirmlyNonexpansive_add_inv_two_smul_sub {N : H → H}
    (hN : LipschitzWith 1 N) : IsFirmlyNonexpansive fun u ↦ u + (2 : ℝ)⁻¹ • (N u - u) := by
  have e : (fun u ↦ (1 - (2 : ℝ)⁻¹) • u + (2 : ℝ)⁻¹ • N u) = fun u ↦ u + (2 : ℝ)⁻¹ • (N u - u) :=
    funext fun u ↦ by module
  rw [isFirmlyNonexpansive_iff_isAveraged_half, ← e, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
  exact isAveraged_one_sub_smul_add_smul hN (by norm_num)

/-- **Haugazeau's method for nonexpansive maps** [BC, Remark 30.14][BC]: for nonexpansive `R i`
with a common fixed point and a control `s` that takes every value in every window of `m`
consecutive indices, `x (n + 1) = Q(x 0, x n, (x n + R (s n) (x n)) / 2)` converges in norm to the
projection of `x 0` onto the common fixed points of the `R i`. The maps `(id + R i) / 2` are
firmly nonexpansive with the fixed points of `R i`, so this is
`ConvexAnalysis.haugazeau_tendsto_of_isFirmlyNonexpansive`. -/
theorem haugazeau_half_tendsto {ι : Type*} {R : ι → H → H} (hR : ∀ i, LipschitzWith 1 (R i))
    (hne : (⋂ i, fixedPoints (R i)).Nonempty) {s : ℕ → ι} {m : ℕ}
    (hs : ∀ i n, ∃ k, n ≤ k ∧ k < n + m ∧ s k = i)
    (hx : ∀ n, x (n + 1) = haugazeauQ (x 0) (x n) ((2 : ℝ)⁻¹ • (x n + R (s n) (x n)))) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (⋂ i, fixedPoints (R i))) (x 0))) := by
  have e : (⋂ i, fixedPoints fun u ↦ u + (2 : ℝ)⁻¹ • (R i u - u)) = ⋂ i, fixedPoints (R i) :=
    iInter_congr fun i ↦ fixedPoints_add_smul_sub two_ne_zero (R i)
  rw [← e] at hne ⊢
  exact haugazeau_tendsto_of_isFirmlyNonexpansive
    (fun i ↦ LipschitzWith.isFirmlyNonexpansive_add_inv_two_smul_sub (hR i)) hne hs
    fun n ↦ by rw [hx n]; congr 1; module

/-- **Haugazeau's method for a nonexpansive map**, the case of one map of
`ConvexAnalysis.haugazeau_half_tendsto` ([BC, Remark 30.14][BC]): for a nonexpansive `N` with a
fixed point, `x (n + 1) = Q(x 0, x n, (x n + N (x n)) / 2)` converges in norm to the projection of
`x 0` onto the fixed points of `N`; it is the step from [BC, Theorem 30.8][BC] to
[BC, Corollary 30.12][BC]. -/
theorem LipschitzWith.haugazeau_half_tendsto {N : H → H} (hN : LipschitzWith 1 N)
    (hne : (fixedPoints N).Nonempty)
    (hx : ∀ n, x (n + 1) = haugazeauQ (x 0) (x n) ((2 : ℝ)⁻¹ • (x n + N (x n)))) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (fixedPoints N)) (x 0))) := by
  have h := (LipschitzWith.isFirmlyNonexpansive_add_inv_two_smul_sub hN).haugazeau_tendsto
    (by rwa [fixedPoints_add_smul_sub two_ne_zero]) (x := x)
    fun n ↦ by rw [hx n]; congr 1; module
  rwa [fixedPoints_add_smul_sub two_ne_zero] at h

variable {A : H → Set H} {B : H → H} {L γ : ℝ}

/-- The forward–backward operator `x ↦ J_{γ A} (x - γ B x)` of a maximal monotone `A` and a
`1 / L`-cocoercive `B`, `L ≥ 0`, is nonexpansive for `γ > 0` with `γ L ≤ 2`. -/
theorem IsMaximalMonotone.lipschitzWith_forwardBackwardStep (hA : IsMaximalMonotone A)
    (hL0 : 0 ≤ L) (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ)
    (hγL : γ * L ≤ 2) : LipschitzWith 1 (forwardBackwardStep A B γ) := by
  have h := (hA.const_smul hγ).isFirmlyNonexpansive_resolventMap.lipschitzWith.comp
    (lipschitzWith_sub_smul hL0 hB hγ.le hγL)
  rw [mul_one] at h
  exact h

/-- **A strongly convergent forward–backward method** [BC, Corollary 30.12][BC] (there with
`β = 1 / L` and `γ L < 2`): for a maximal monotone `A`, a `1 / L`-cocoercive `B`,
`‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫` with `L ≥ 0`, a step `γ > 0` with `γ L ≤ 2` and a zero of
`A + B`, the iteration `z n = (x n + J_{γ A} (x n - γ B (x n))) / 2`, `x (n + 1) = Q(x 0, x n, z n)`
converges in norm to the projection of `x 0` onto the zeros of `A + B`. -/
theorem IsMaximalMonotone.haugazeau_forwardBackward_tendsto (hA : IsMaximalMonotone A)
    (hL0 : 0 ≤ L) (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ)
    (hγL : γ * L ≤ 2) {xs : H} (hxs : 0 ∈ A xs + {B xs})
    (hx : ∀ n, x (n + 1) =
      haugazeauQ (x 0) (x n) ((2 : ℝ)⁻¹ • (x n + forwardBackwardStep A B γ (x n)))) :
    Tendsto x atTop (𝓝 (prox (convexIndicator {z | 0 ∈ A z + {B z}}) (x 0))) := by
  have e := hA.fixedPoints_forwardBackwardStep (B := B) hγ
  rw [← e]
  exact LipschitzWith.haugazeau_half_tendsto
    (hA.lipschitzWith_forwardBackwardStep hL0 hB hγ hγL) ⟨xs, e ▸ hxs⟩ hx

/-- **A strongly convergent proximal gradient method** [BC, Example 30.13][BC] (there with the
roles of `f` and `g` exchanged, `β = 1 / L` and `γ L < 2`): for a convex differentiable `f` with
an `L`-Lipschitz gradient `f'`, a proper lower semicontinuous convex `g`, a step `γ > 0` with
`γ L ≤ 2` and a minimizer of `f + g`, the iteration
`z n = (x n + prox_{γ g} (x n - γ f' (x n))) / 2`, `x (n + 1) = Q(x 0, x n, z n)` converges in
norm to the minimizer of `f + g` nearest to `x 0`. -/
theorem haugazeau_forwardBackward_tendsto {f : H → ℝ} {f' : H → H} {g : H → EReal}
    (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 2)
    {xs : H} (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (hx : ∀ n, x (n + 1) =
      haugazeauQ (x 0) (x n) ((2 : ℝ)⁻¹ • (x n + proxGradStep f' g γ (x n)))) :
    Tendsto x atTop
      (𝓝 (prox (convexIndicator {z | IsMinOn (fun w ↦ (f w : EReal) + g w) univ z}) (x 0))) := by
  have e : fixedPoints (proxGradStep f' g γ) =
      {z | IsMinOn (fun w ↦ (f w : EReal) + g w) univ z} :=
    Set.ext fun z ↦ ConvexAnalysis.proxGradStep_eq_self_iff hf (hf' z) hg hglsc hgp hγ
  rw [← e]
  exact LipschitzWith.haugazeau_half_tendsto
    (ConvexOn.lipschitzWith_proxGradStep hf hf' hL0 hL hg hglsc hgp hγ hγL) ⟨xs, e ▸ hxs⟩ hx

end HaugazeauForwardBackward

end ConvexAnalysis
