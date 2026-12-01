/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IterateConvergence
public import Mathlib.Analysis.PSeries

/-!
# Convergence of the iterates of FISTA

`Algorithms.lean` proves the `O(1 / k²)` rate of FISTA in the function values. Here the iterates
themselves converge: weakly to a minimizer of `F = f + g` in a Hilbert space, in norm in finite
dimension. FISTA is not Fejér monotone, so the argument of `IterateConvergence.lean` does not
apply. For `t k = (k + a) / a` with `a > 2` convergence was proved by
[Chambolle and Dossal (2015)][ChambolleDossal2015]; for the Beck–Teboulle momentum and the
critical case `a = 2` it was open until October 2025, when [Jang and Ryu][JangRyu2025] and,
independently, [Boţ, Fadili and Nguyen][BotFadiliNguyen2025] proved it. We follow the self-contained
exposition of Bauschke and Moursi [BM], whose argument covers all these cases at once.

## Main statements

FISTA is the iteration `x (k + 1) = prox_{g / L} (y k - f' (y k) / L)`, that is
`x (k + 1) = proxGradStep f' g L⁻¹ (y k)`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)` of
`ConvexAnalysis.fista_rate`, for convex `f` with an `L`-Lipschitz gradient `f'`, a proper lower
semicontinuous convex `g`, and momentum weights with `t k ≥ 1` and `t (k + 1)² - t (k + 1) ≤ t k²`.
Let `x⋆` be a minimizer of `F` (`IsMinOn (fun w ↦ (f w : EReal) + g w) univ x⋆`), and
`z (k + 1) = t k x (k + 1) - (t k - 1) x k`.

* `ConvexAnalysis.fista_norm_sub_le`: if `t 0 = 1` and `y 0 = x 0`, then
  `‖x k - x⋆‖ ≤ ‖x 0 - x⋆‖`, so the iterates are bounded (`ConvexAnalysis.fista_norm_aux_sub_le`
  for `z`).
* `ConvexAnalysis.fista_tendsto_sub`: `y k - x k → 0` if `t k → ∞`, for any `x 0`, `y 0` and
  `t 0`.
* `ConvexAnalysis.fista_exists_tendsto_toWeakSpace`: if `t k → ∞`, then `x` and `y` converge
  weakly to a minimizer of `F`, for any `x 0`, `y 0` and `t 0`. This is a mild generalization of
  [BM, Theorem 6.1][BM], which assumes `t k ≥ (k + 2) / 2` instead of `t k → ∞`. It covers the
  Beck–Teboulle momentum (`ConvexAnalysis.fista_exists_tendsto_toWeakSpace_beckTeboulle`) and
  `t k = (k + a) / a` for every `a ≥ 2`, that is the momentum `k / (k + a + 1)`
  (`ConvexAnalysis.fista_exists_tendsto_toWeakSpace_of_linear`); for `a > 2`, which
  `t k ≥ (k + 2) / 2` excludes, this is the theorem of Chambolle and Dossal.
* The same in finite dimension, with convergence in norm: the names without `toWeakSpace`.
* `ConvexAnalysis.fista_tendsto_succ_sub`: if `t k → ∞`, then `x (k + 1) - x k → 0`, since
  `z (k + 1) - x (k + 1) = (t k - 1) (x (k + 1) - x k)` is bounded; with `t 0 = 1` and
  `y 0 = x 0`, `(t k - 1) ‖x (k + 1) - x k‖ ≤ 2 ‖x 0 - x⋆‖`
  (`ConvexAnalysis.fista_mul_norm_sub_le`), so `k ‖x (k + 1) - x k‖ ≤ 4 ‖x 0 - x⋆‖` for the
  Beck–Teboulle momentum (`ConvexAnalysis.fista_mul_norm_sub_le_beckTeboulle`).
* **Nesterov's accelerated gradient method**, FISTA with `g = 0`,
  `x (k + 1) = y k - f' (y k) / L`: its iterates converge weakly to a minimizer of `f`
  (`ConvexAnalysis.acceleratedGradient_exists_tendsto_toWeakSpace`,
  `ConvexAnalysis.acceleratedGradient_exists_tendsto_toWeakSpace_beckTeboulle`), in norm in finite
  dimension (`ConvexAnalysis.acceleratedGradient_exists_tendsto`,
  `ConvexAnalysis.acceleratedGradient_exists_tendsto_beckTeboulle`), and
  `x (k + 1) - x k → 0` (`ConvexAnalysis.acceleratedGradient_tendsto_succ_sub`). The rate
  `f (x (N + 1)) - f z ≤ 2 L ‖x 0 - z‖² / (N + 2)²` is `ConvexAnalysis.acceleratedGradient_rate`
  in `Algorithms.lean`.

A general tool: `ConvexAnalysis.tendsto_of_tendsto_mul_sub_mul`, the **averaging lemma** of
[Boţ, Chenchene, Csetnek and Hulett][BotChencheneCsetnekHulett2025]: if `t k ≥ 1`, `∑ 1 / t k = ∞`
and `t k h (k + 1) - (t k - 1) h k → ℓ`, then `h k → ℓ`. [Salzo][Salzo2025]'s form of Opial's lemma
(`ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner`) and the passage from weak to norm
convergence in finite dimension (`ConvexAnalysis.tendsto_of_tendsto_toWeakSpace`) are in
`ConvexAnalysis.WeakConvergence`.

## Implementation notes

The proof follows [BM]: the energy `t k² (F (x (k + 1)) - F x⋆) + L / 2 ‖z (k + 1) - x⋆‖²` decreases
(`ConvexAnalysis.fista_lyapunov_succ_le`, in `Algorithms.lean`). It bounds `z` and hence `x`, and
gives `F (x k) → F x⋆`, so the weak cluster points of `x` are minimizers (weak lower
semicontinuity). For two minimizers `z₁`, `z₂` both energies converge, and their difference is
`-L ⟪z (k + 1), z₁ - z₂⟫` plus a constant. So
`⟪z (k + 1), z₁ - z₂⟫ = t k ⟪x (k + 1), z₁ - z₂⟫ - (t k - 1) ⟪x k, z₁ - z₂⟫` converges, and the
averaging lemma, with `∑ 1 / t k = ∞` from `t k ≤ t 0 + k` (a consequence of
`t (k + 1)² - t (k + 1) ≤ t k²`), gives the convergence of `⟪x k, z₁ - z₂⟫`. Salzo's lemma
concludes. Unlike the proof of Chambolle and Dossal, this needs neither `a > 2` nor the
summability of `k ‖x (k + 1) - x k‖²`.

## References

* [H. H. Bauschke, W. M. Moursi, *Understanding FISTA's weak convergence: A step-by-step
  introduction to the 2025 milestone*][BM], arXiv:2601.15398 (2026).
* [U. Jang, E. K. Ryu, *Point convergence of Nesterov's accelerated gradient method: an AI-assisted
  proof*][JangRyu2025], arXiv:2510.23513 (2025).
* [R. I. Boţ, J. Fadili, D.-K. Nguyen, *The iterates of Nesterov's accelerated algorithm converge in
  the critical regimes*][BotFadiliNguyen2025], arXiv:2510.22715 (2025).
* [R. I. Boţ, E. Chenchene, E. R. Csetnek, D. A. Hulett, *Accelerating diagonal methods for bilevel
  optimization: unified convergence via continuous-time dynamics*][BotChencheneCsetnekHulett2025],
  arXiv:2505.14389 (2025).
* [S. Salzo, *The iterates of FISTA converge even under inexact computations and stochastic
  gradients*][Salzo2025], arXiv:2511.12665 (2025).
* [A. Chambolle, C. Dossal, *On the convergence of the iterates of the "fast iterative
  shrinkage/thresholding algorithm"*][ChambolleDossal2015], J. Optim. Theory Appl. 166 (2015),
  968–982.
* [A. Beck, M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*][BeckTeboulle2009], SIAM J. Imaging Sci. 2 (2009), 183–202.

## Tags

FISTA, Nesterov acceleration, accelerated proximal gradient method, weak convergence of the
iterates, Opial's lemma, Lyapunov function
-/

@[expose] public section

open Set Filter Topology Bornology Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

/-- **Averaging lemma** (Boţ–Chenchene–Csetnek–Hulett; [BM, Lemma 4.1][BM] with `t k = 1 + φ k`):
if `t k ≥ 1`, `∑ 1 / t k = ∞` and `G k = t k h (k + 1) - (t k - 1) h k → ℓ`, then `h k → ℓ`. Each
`h (k + 1)` is the convex combination `(1 - 1 / t k) h k + (1 / t k) G k`, so the excess
`max (|h k - ℓ| - ε) 0` eventually contracts by the factors `1 - 1 / t k`. -/
theorem tendsto_of_tendsto_mul_sub_mul {t h : ℕ → ℝ} {ℓ : ℝ} (ht : ∀ k, 1 ≤ t k)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, (t k)⁻¹) atTop atTop)
    (hg : Tendsto (fun k ↦ t k * h (k + 1) - (t k - 1) * h k) atTop (𝓝 ℓ)) :
    Tendsto h atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hg (ε / 2) (half_pos hε)
  -- the excess `u n = max (|h n - ℓ| - ε / 2) 0` contracts by the factor `1 - 1 / t n`
  set u : ℕ → ℝ := fun n ↦ max (|h n - ℓ| - ε / 2) 0
  have hu0 : ∀ n, 0 ≤ u n := fun n ↦ le_max_right _ _
  have hle : ∀ n, |h n - ℓ| - ε / 2 ≤ u n := fun n ↦ le_max_left _ _
  have hstep : ∀ n ≥ K, u (n + 1) ≤ (1 - (t n)⁻¹) * u n := by
    intro n hn
    have hG := hK n hn
    rw [Real.dist_eq] at hG
    have hpos : 0 < t n := lt_of_lt_of_le one_pos (ht n)
    have ha0 : 0 < (t n)⁻¹ := inv_pos.2 hpos
    have ha1 : 0 ≤ 1 - (t n)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (ht n))
    have he : h (n + 1) - ℓ = (1 - (t n)⁻¹) * (h n - ℓ) +
        (t n)⁻¹ * (t n * h (n + 1) - (t n - 1) * h n - ℓ) := by
      field_simp
      ring
    have habs : |h (n + 1) - ℓ| ≤ (1 - (t n)⁻¹) * |h n - ℓ| + (t n)⁻¹ * (ε / 2) := by
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha1, abs_of_pos ha0]
      gcongr
    refine max_le ?_ (mul_nonneg ha1 (hu0 n))
    nlinarith [mul_le_mul_of_nonneg_left (hle n) ha1]
  have hanti : ∀ n ≥ K, u (n + 1) ≤ u n := fun n hn ↦
    (hstep n hn).trans (by nlinarith [hu0 n, inv_pos.2 (lt_of_lt_of_le one_pos (ht n))])
  -- some `u n` with `n ≥ K` is below `ε / 2`, since `∑ 1 / t k = ∞`
  obtain ⟨n, hnK, hn⟩ : ∃ n ≥ K, u n < ε / 2 := by
    by_contra hcon
    push Not at hcon
    have hbound : ∀ m, u (K + m) ≤ u K - ε / 2 * ∑ j ∈ range m, (t (K + j))⁻¹ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ← add_assoc]
        have h1 := hstep (K + m) (Nat.le_add_right K m)
        have h2 := hcon (K + m) (Nat.le_add_right K m)
        have h3 : 0 ≤ (t (K + m))⁻¹ := inv_nonneg.2 (by linarith [ht (K + m)])
        nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hsum.eventually_gt_atTop (2 * u K / ε + ∑ k ∈ range K, (t k)⁻¹))
    have h1 := hN (K + N) (Nat.le_add_left N K)
    rw [sum_range_add] at h1
    have h2 : 2 * u K / ε < ∑ j ∈ range N, (t (K + j))⁻¹ := by linarith
    rw [div_lt_iff₀ hε] at h2
    nlinarith [hbound N, hu0 (K + N)]
  refine ⟨n, fun m hm ↦ ?_⟩
  have hmono : ∀ j, u (n + j) ≤ u n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact (hanti (n + j) (by omega)).trans ih
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Real.dist_eq]
  linarith [hle (n + j), hmono j]

section Fista

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {L : ℝ} {g : H → EReal} {x y : ℕ → H} {t : ℕ → ℝ}

/-- The auxiliary sequence `z (k + 1) = t k x (k + 1) - (t k - 1) x k` of FISTA stays in the ball
of radius `‖x 0 - x⋆‖` around every minimizer `x⋆` of `F = f + g` [BM, Fact 2.2][BM]. -/
theorem fista_norm_aux_sub_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ≤ ‖x 0 - xs‖ := by
  obtain ⟨s, hs, hmin'⟩ := hgp.isMinOn_coe_add_iff.1 hmin
  choose r hr using fun k ↦ exists_coe_proxGradStep hg hglsc hgp (inv_pos.2 hL0) f' (y k)
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  have hE := fista_lyapunov_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hrk hs hmin k
  have hv0 : 0 ≤ f (x (k + 1)) + r k - (f xs + s) := by linarith [hmin' _ _ (hrk k)]
  have h1 : ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 ≤ ‖x 0 - xs‖ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (t k)) hv0]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

omit [CompleteSpace H] in
/-- If `t k ≥ 1`, each `x (k + 1)` is a convex combination of `x k` and
`z (k + 1) = t k x (k + 1) - (t k - 1) x k`; so if the `z (k + 1)` and `x 0` lie in the ball of
radius `R` around `x⋆`, all `x k` do. -/
private theorem fista_norm_sub_le_of_forall_le (ht1 : ∀ k, 1 ≤ t k) {xs : H} {R : ℝ}
    (hz : ∀ k, ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ≤ R) (h0 : ‖x 0 - xs‖ ≤ R) (k : ℕ) :
    ‖x k - xs‖ ≤ R := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have htk : 0 < t k := lt_of_lt_of_le one_pos (ht1 k)
    have htk1 : 0 ≤ t k - 1 := sub_nonneg.2 (ht1 k)
    -- `t k (x (k + 1) - x⋆) = (t k - 1) (x k - x⋆) + (z (k + 1) - x⋆)`
    have h1 : t k * ‖x (k + 1) - xs‖ ≤
        (t k - 1) * ‖x k - xs‖ + ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ := by
      calc t k * ‖x (k + 1) - xs‖ = ‖t k • (x (k + 1) - xs)‖ := by
            rw [norm_smul, Real.norm_of_nonneg htk.le]
        _ = ‖(t k - 1) • (x k - xs) + (t k • x (k + 1) - (t k - 1) • x k - xs)‖ := by
            congr 1
            module
        _ ≤ ‖(t k - 1) • (x k - xs)‖ + ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ :=
            norm_add_le _ _
        _ = (t k - 1) * ‖x k - xs‖ + ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ := by
            rw [norm_smul, Real.norm_of_nonneg htk1]
    have h2 : t k * ‖x (k + 1) - xs‖ ≤ t k * R := by
      nlinarith [mul_le_mul_of_nonneg_left ih htk1, hz k]
    exact le_of_mul_le_mul_left h2 htk

/-- **The iterates of FISTA are bounded** [BM, Theorem 3.1][BM]: `‖x k - x⋆‖ ≤ ‖x 0 - x⋆‖` for every
minimizer `x⋆` of `F = f + g`, although FISTA is not Fejér monotone. Each `x (k + 1)` is a convex
combination of `x k` and `z (k + 1)` (`fista_norm_aux_sub_le`). -/
theorem fista_norm_sub_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    ‖x k - xs‖ ≤ ‖x 0 - xs‖ :=
  fista_norm_sub_le_of_forall_le ht1
    (fista_norm_aux_sub_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hmin) le_rfl k

omit [CompleteSpace H] in
/-- If `t k → ∞` and both `x k` and `z (k + 1) = t k x (k + 1) - (t k - 1) x k` stay in the ball
of radius `R` around `x⋆`, then `y k - x k → 0`: `t (k + 1) (y (k + 1) - x (k + 1))` is
`z (k + 1) - x (k + 1)`. -/
private theorem fista_tendsto_sub_of_forall_le (ht1 : ∀ k, 1 ≤ t k)
    (htop : Tendsto t atTop atTop)
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {R : ℝ} (hz : ∀ k, ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ≤ R)
    (hxR : ∀ k, ‖x k - xs‖ ≤ R) : Tendsto (fun k ↦ y k - x k) atTop (𝓝 0) := by
  have hb : ∀ k, ‖y (k + 1) - x (k + 1)‖ ≤ 2 * R * (t (k + 1))⁻¹ := by
    intro k
    have hT : 0 < t (k + 1) := lt_of_lt_of_le one_pos (ht1 (k + 1))
    have e : y (k + 1) - x (k + 1) = (t (k + 1))⁻¹ •
        ((t k • x (k + 1) - (t k - 1) • x k - xs) - (x (k + 1) - xs)) := by
      rw [hy k, add_sub_cancel_left, div_eq_inv_mul, mul_smul]
      congr 1
      module
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT.le), mul_comm]
    gcongr
    linarith [norm_sub_le (t k • x (k + 1) - (t k - 1) • x k - xs) (x (k + 1) - xs), hz k,
      hxR (k + 1)]
  refine (tendsto_add_atTop_iff_nat 1).1 (squeeze_zero_norm hb ?_)
  simpa using ((tendsto_inv_atTop_zero.comp htop).comp (tendsto_add_atTop_nat 1)).const_mul
    (2 * R)

/-- The Lyapunov function of FISTA at a minimizer `x⋆` is at most its first value `M`, for any
`x 0`, `y 0` and `t 0`; so `z (k + 1) = t k x (k + 1) - (t k - 1) x k` and `x k` stay in a ball
around `x⋆`. -/
private theorem fista_bounded (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    {r : ℕ → ℝ} (hrk : ∀ k, g (x (k + 1)) = r k) :
    ∃ M R : ℝ, (∀ k, t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 ≤ M) ∧
      (∀ k, ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ≤ R) ∧ ∀ k, ‖x k - xs‖ ≤ R := by
  obtain ⟨s', hs', hmin'⟩ := hgp.isMinOn_coe_add_iff.1 hmin
  obtain rfl : s = s' := EReal.coe_injective (hs.symm.trans hs')
  have hv0 : ∀ k, 0 ≤ f (x (k + 1)) + r k - (f xs + s) := fun k ↦ by
    linarith [hmin' _ _ (hrk k)]
  set M := t 0 ^ 2 * (f (x (0 + 1)) + r 0 - (f xs + s)) +
    L / 2 * ‖t 0 • x (0 + 1) - (t 0 - 1) • x 0 - xs‖ ^ 2
  have hE : ∀ k, t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
      L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 ≤ M := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (fista_lyapunov_succ_le hf hf' hL0 hL hg hglsc hgp ht1 htt hx hy hrk hs hmin k).trans ih
  set R := max ‖x 0 - xs‖ √(2 * M / L)
  have hzR : ∀ k, ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ≤ R := fun k ↦ by
    refine le_max_of_le_right (Real.le_sqrt_of_sq_le ?_)
    rw [le_div_iff₀ hL0]
    nlinarith [hE k, mul_nonneg (sq_nonneg (t k)) (hv0 k)]
  exact ⟨M, R, hE, hzR, fista_norm_sub_le_of_forall_le ht1 hzR (le_max_left _ _)⟩

/-- **The two sequences of FISTA approach each other** [BM, Theorem 6.1][BM]: if `t k → ∞`, then
`y k - x k → 0`, for any `x 0`, `y 0` and `t 0`. -/
theorem fista_tendsto_sub (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    Tendsto (fun k ↦ y k - x k) atTop (𝓝 0) := by
  obtain ⟨s, hs, -⟩ := hgp.isMinOn_coe_add_iff.1 hmin
  choose r hr using fun k ↦ exists_coe_proxGradStep hg hglsc hgp (inv_pos.2 hL0) f' (y k)
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  obtain ⟨-, R, -, hzR, hxR⟩ :=
    fista_bounded hf hf' hL0 hL hg hglsc hgp ht1 htt hx hy hs hmin hrk
  exact fista_tendsto_sub_of_forall_le ht1 htop hy hzR hxR

/-- **Weak convergence of FISTA** ([Jang–Ryu][JangRyu2025] and
[Boţ–Fadili–Nguyen][BotFadiliNguyen2025] 2025, in the exposition of Bauschke–Moursi
[BM, Theorem 6.1][BM]): for convex `f` with an `L`-Lipschitz gradient `f'`, a proper
lower semicontinuous convex `g`, a minimizer of `F = f + g`, and momentum weights with `t k ≥ 1`,
`t (k + 1)² - t (k + 1) ≤ t k²` and `t k → ∞`, the iterates
`x (k + 1) = prox_{g / L} (y k - f' (y k) / L)`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)` converge weakly to a
minimizer of `F`, and so does `y`. The starting points `x 0`, `y 0` and the weight `t 0` are
arbitrary.

This is a mild generalization of [BM, Theorem 6.1][BM], with the same proof. Bauschke and Moursi
assume `t k ≥ (k + 2) / 2` and `t (k + 1)² - t (k + 1) ≤ t k²`; here the first condition is replaced
by `t k → ∞`, while the second gives `t k ≤ t 0 + k`, hence `∑ 1 / t k = ∞`, which is what the proof
uses. So the theorem also covers `t k = (k + a) / a` with `a > 2`
(`fista_exists_tendsto_toWeakSpace_of_linear`), which `t k ≥ (k + 2) / 2` excludes; for these
weights convergence is the theorem of [Chambolle and Dossal][ChambolleDossal2015], reproved here by
the argument of [BM]. The Beck–Teboulle momentum is
`fista_exists_tendsto_toWeakSpace_beckTeboulle`. -/
theorem fista_exists_tendsto_toWeakSpace (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨s, hs, hmin'⟩ := hgp.isMinOn_coe_add_iff.1 hmin
  choose r hr using fun k ↦ exists_coe_proxGradStep hg hglsc hgp (inv_pos.2 hL0) f' (y k)
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  set C := {z | IsMinOn (fun w ↦ (f w : EReal) + g w) univ z}
  have hv0 : ∀ k, 0 ≤ f (x (k + 1)) + r k - (f xs + s) := fun k ↦ by
    linarith [hmin' _ _ (hrk k)]
  -- the Lyapunov function at `x⋆` is at most its first value `M`, and `z (k + 1)` and `x` stay
  -- in a ball around `x⋆`
  obtain ⟨M, R, hE, hzR, hxR⟩ := fista_bounded hf hf' hL0 hL hg hglsc hgp ht1 htt hx hy hs hmin hrk
  have hbdd : IsBounded (range x) := by
    refine (Metric.isBounded_iff_subset_closedBall xs).2 ⟨R, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hxR k
  -- `F (x (k + 1)) = f (x (k + 1)) + r k` converges to `F x⋆`, since
  -- `t k² (F (x (k + 1)) - F x⋆) ≤ M`
  have hval : Tendsto (fun k ↦ f (x (k + 1)) + r k) atTop (𝓝 (f xs + s)) := by
    have hvle : ∀ k, f (x (k + 1)) + r k - (f xs + s) ≤ M * (t k)⁻¹ := by
      intro k
      have htk : 0 < t k := lt_of_lt_of_le one_pos (ht1 k)
      rw [← div_eq_mul_inv, le_div_iff₀ htk]
      nlinarith [mul_nonneg (mul_nonneg htk.le (hv0 k)) (sub_nonneg.2 (ht1 k)),
        mul_nonneg hL0.le (sq_nonneg ‖t k • x (k + 1) - (t k - 1) • x k - xs‖), hE k]
    have h0 : Tendsto (fun k ↦ M * (t k)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp htop).const_mul M
    simpa using (squeeze_zero hv0 hvle h0).add_const (f xs + s)
  -- weak cluster points of `x` are minimizers, by weak lower semicontinuity of `F`
  set F : H → EReal := fun w ↦ (f w : EReal) + g w with hF
  have hfc : Continuous f :=
    continuous_iff_continuousAt.2 fun w ↦ (hf' w).differentiableAt.continuousAt
  have hFc : ConvexFun F := (convexFun_coe_iff.2 hf).add hg fun _ ↦ EReal.bot_lt_coe _
  have hFl : LowerSemicontinuous F :=
    (continuous_coe_real_ereal.comp hfc).lowerSemicontinuous.add' hglsc
      fun _ ↦ EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  have hFlim : Tendsto (fun k ↦ F (x k)) atTop (𝓝 ((f xs + s : ℝ) : EReal)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ((continuous_coe_real_ereal.tendsto _).comp hval
      |>.congr fun k ↦ ?_)
    simp [F, hrk k]
  have hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C := by
    intro z φ hφ hz
    have h := hFc.le_liminf_of_tendsto_toWeakSpace hFl hz
    have hlim : Tendsto (fun k ↦ F (x (φ k))) atTop (𝓝 ((f xs + s : ℝ) : EReal)) :=
      hFlim.comp hφ.tendsto_atTop
    rw [hlim.liminf_eq] at h
    have hgz : g z ≠ ⊤ := fun htop ↦ by
      simp only [F, htop, EReal.coe_add_top, top_le_iff] at h
      exact EReal.coe_ne_top _ h
    obtain ⟨sz, hsz⟩ : ∃ sz : ℝ, g z = sz := ⟨_, (EReal.coe_toReal hgz (hgp.ne_bot z)).symm⟩
    refine hgp.isMinOn_coe_add_iff.2 ⟨sz, hsz, fun w r hw ↦ ?_⟩
    simp only [F, hsz] at h
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    linarith [hmin' w r hw]
  -- `∑ 1 / t k = ∞`, since `t (k + 1) ≤ t k + 1` gives `t k ≤ t 0 + k ≤ t 0 (k + 1)`
  have hsum : Tendsto (fun N ↦ ∑ k ∈ range N, (t k)⁻¹) atTop atTop := by
    have htk1 : ∀ k, t (k + 1) ≤ t k + 1 := fun k ↦ by
      by_contra hc
      push Not at hc
      nlinarith [htt k, ht1 k, mul_pos (by linarith : 0 < t (k + 1) - t k - 1)
        (by linarith [ht1 k, ht1 (k + 1)] : 0 < t (k + 1) + t k)]
    have htle : ∀ k : ℕ, t k ≤ t 0 * (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        nlinarith [htk1 k, ht1 0]
    have ht00 : 0 < t 0 := lt_of_lt_of_le one_pos (ht1 0)
    refine tendsto_atTop_mono (fun N ↦ ?_)
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (inv_pos.2 ht00))
    rw [mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [one_div, ← mul_inv]
    exact inv_anti₀ (lt_of_lt_of_le one_pos (ht1 k)) (htle k)
  -- for minimizers `z₁`, `z₂`, `⟪x k, z₁ - z₂⟫` converges: the difference of the two Lyapunov
  -- functions is `⟪z (k + 1), z₁ - z₂⟫` up to constants, and the averaging lemma applies
  have hconv : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ∃ a, Tendsto (fun k ↦ ⟪x k, z₁ - z₂⟫_ℝ) atTop (𝓝 a) := by
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨s₁, hs₁, hmin₁⟩ := hgp.isMinOn_coe_add_iff.1 hz₁
    obtain ⟨s₂, hs₂, hmin₂⟩ := hgp.isMinOn_coe_add_iff.1 hz₂
    have heq : f z₁ + s₁ = f z₂ + s₂ := le_antisymm (hmin₁ z₂ s₂ hs₂) (hmin₂ z₁ s₁ hs₁)
    have hlimE : ∀ w (sw : ℝ), g w = sw → w ∈ C → (∀ z (r : ℝ), g z = r → f w + sw ≤ f z + r) →
        ∃ a, Tendsto (fun k ↦ t k ^ 2 * (f (x (k + 1)) + r k - (f w + sw)) +
          L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - w‖ ^ 2) atTop (𝓝 a) := by
      intro w sw hw hwC hminw
      refine ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦
        fista_lyapunov_succ_le hf hf' hL0 hL hg hglsc hgp ht1 htt hx hy hrk hw hwC k) ⟨0, ?_⟩⟩
      rintro _ ⟨k, rfl⟩
      have h3 : 0 ≤ f (x (k + 1)) + r k - (f w + sw) := by linarith [hminw _ _ (hrk k)]
      exact add_nonneg (mul_nonneg (sq_nonneg _) h3) (mul_nonneg (half_pos hL0).le (sq_nonneg _))
    obtain ⟨a₁, h₁⟩ := hlimE z₁ s₁ hs₁ hz₁ hmin₁
    obtain ⟨a₂, h₂⟩ := hlimE z₂ s₂ hs₂ hz₂ hmin₂
    have hG : Tendsto (fun k ↦ t k * ⟪x (k + 1), z₁ - z₂⟫_ℝ - (t k - 1) * ⟪x k, z₁ - z₂⟫_ℝ)
        atTop (𝓝 ((L / 2 * (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2) - (a₁ - a₂)) / L)) := by
      refine (((h₁.sub h₂).const_sub (L / 2 * (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2))).div_const L).congr
        fun k ↦ ?_
      set u := t k • x (k + 1) - (t k - 1) • x k
      have hu : t k * ⟪x (k + 1), z₁ - z₂⟫_ℝ - (t k - 1) * ⟪x k, z₁ - z₂⟫_ℝ =
          ⟪u, z₁ - z₂⟫_ℝ := by
        simp only [u, inner_sub_left, real_inner_smul_left]
      rw [hu, div_eq_iff hL0.ne', norm_sub_sq_real u z₁, norm_sub_sq_real u z₂, inner_sub_right]
      linear_combination t k ^ 2 * heq
    exact ⟨_, tendsto_of_tendsto_mul_sub_mul ht1 hsum hG⟩
  obtain ⟨z, hz, h⟩ := exists_mem_tendsto_toWeakSpace_of_tendsto_inner hbdd hconv hclus
  refine ⟨z, hz, h, ?_⟩
  -- `y k - x k → 0`
  have hyx := h.add (tendsto_toWeakSpace_of_tendsto
    (fista_tendsto_sub_of_forall_le ht1 htop hy hzR hxR))
  rw [map_zero, add_zero] at hyx
  exact hyx.congr fun k ↦ by rw [← map_add, add_sub_cancel]

/-- **Weak convergence of FISTA with the Beck–Teboulle momentum**
`t (k + 1) = (1 + √(1 + 4 t k²)) / 2`, `t 0 = 1` ([Jang–Ryu][JangRyu2025] and
[Boţ–Fadili–Nguyen][BotFadiliNguyen2025] 2025; [BM, Theorem 6.1][BM]): `x` and `y` converge weakly
to a minimizer of `F = f + g`. -/
theorem fista_exists_tendsto_toWeakSpace_beckTeboulle (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hle := le_beckTeboulle ht0 ht
  refine fista_exists_tendsto_toWeakSpace hf hf' hL0 hL hg hglsc hgp
    (fun k ↦ by linarith [hle k, k.cast_nonneg (α := ℝ)]) (fun k ↦ (beckTeboulle_sq_sub ht k).le)
    (tendsto_atTop_mono hle ?_) hx hy hmin
  exact (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).atTop_div_const two_pos

/-- **Weak convergence of FISTA with `t k = (k + a) / a`**, `a ≥ 2`, that is with momentum
`k / (k + a + 1)`: `x` and `y` converge weakly to a minimizer of `F = f + g`. For `a > 2` this is
the theorem of [Chambolle and Dossal][ChambolleDossal2015], reproved by the argument of [BM];
`a = 2` is the critical case, the momentum `k / (k + 3)` of `fista_rate_of_linear_two`
([Jang–Ryu][JangRyu2025] and [Boţ–Fadili–Nguyen][BotFadiliNguyen2025] 2025). -/
theorem fista_exists_tendsto_toWeakSpace_of_linear (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {a : ℝ} (ha : 2 ≤ a)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((k : ℝ) / (k + a + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨-, ht1, htt, htop, hmom⟩ := fista_momentum_of_linear ha
  exact fista_exists_tendsto_toWeakSpace (t := fun k ↦ ((k : ℝ) + a) / a) hf hf' hL0 hL hg hglsc
    hgp ht1 htt htop hx (fun k ↦ by rw [hy k, hmom k]) hmin

omit [CompleteSpace H] in
/-- `z (k + 1) - x (k + 1) = (t k - 1) (x (k + 1) - x k)` for
`z (k + 1) = t k x (k + 1) - (t k - 1) x k`; so if `z (k + 1)` and `x (k + 1)` lie in the ball
of radius `R` around `x⋆`, then `(t k - 1) ‖x (k + 1) - x k‖ ≤ 2 R`. -/
private theorem fista_mul_norm_sub_le_of_le (ht1 : ∀ k, 1 ≤ t k) {xs : H} {R : ℝ} (k : ℕ)
    (hz : ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ≤ R) (hx : ‖x (k + 1) - xs‖ ≤ R) :
    (t k - 1) * ‖x (k + 1) - x k‖ ≤ 2 * R := by
  have e : (t k - 1) • (x (k + 1) - x k) =
      (t k • x (k + 1) - (t k - 1) • x k - xs) - (x (k + 1) - xs) := by module
  rw [← Real.norm_of_nonneg (sub_nonneg.2 (ht1 k)), ← norm_smul, e]
  linarith [norm_sub_le (t k • x (k + 1) - (t k - 1) • x k - xs) (x (k + 1) - xs)]

/-- **The steps of FISTA are bounded by the momentum**: if `t 0 = 1` and `y 0 = x 0`, then
`(t k - 1) ‖x (k + 1) - x k‖ ≤ 2 ‖x 0 - x⋆‖` for every minimizer `x⋆` of `F = f + g`. For the
Beck–Teboulle momentum this is `‖x (k + 1) - x k‖ ≤ 4 ‖x 0 - x⋆‖ / k`
(`ConvexAnalysis.fista_mul_norm_sub_le_beckTeboulle`). -/
theorem fista_mul_norm_sub_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    (t k - 1) * ‖x (k + 1) - x k‖ ≤ 2 * ‖x 0 - xs‖ :=
  fista_mul_norm_sub_le_of_le ht1 k
    (fista_norm_aux_sub_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hmin k)
    (fista_norm_sub_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hmin (k + 1))

/-- **The steps of FISTA with the Beck–Teboulle momentum** are `O(1 / k)`:
`k ‖x (k + 1) - x k‖ ≤ 4 ‖x 0 - x⋆‖` for every minimizer `x⋆` of `F = f + g`, if `y 0 = x 0`. -/
theorem fista_mul_norm_sub_le_beckTeboulle (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    k * ‖x (k + 1) - x k‖ ≤ 4 * ‖x 0 - xs‖ := by
  have h := fista_mul_norm_sub_le hf hf' hL0 hL hg hglsc hgp ht0 (one_le_beckTeboulle ht0 ht)
    (fun k ↦ (beckTeboulle_sq_sub ht k).le) hy0 hx hy hmin k
  have hk : (k : ℝ) / 2 ≤ t k - 1 := by linarith [le_beckTeboulle ht0 ht k]
  nlinarith [mul_le_mul_of_nonneg_right hk (norm_nonneg (x (k + 1) - x k))]

/-- **Asymptotic regularity of FISTA**: if `t k → ∞`, then `x (k + 1) - x k → 0`, for any `x 0`,
`y 0` and `t 0`; the steps are `O(1 / t k)`, since `(t k - 1) (x (k + 1) - x k)` is bounded. -/
theorem fista_tendsto_succ_sub (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
  obtain ⟨s, hs, -⟩ := hgp.isMinOn_coe_add_iff.1 hmin
  choose r hr using fun k ↦ exists_coe_proxGradStep hg hglsc hgp (inv_pos.2 hL0) f' (y k)
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  obtain ⟨-, R, -, hzR, hxR⟩ :=
    fista_bounded hf hf' hL0 hL hg hglsc hgp ht1 htt hx hy hs hmin hrk
  have hlim : Tendsto (fun k ↦ 2 * R * (t k - 1)⁻¹) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) htop)).const_mul (2 * R)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [htop.eventually_gt_atTop 1] with k hk
  rw [le_mul_inv_iff₀ (by linarith), mul_comm]
  exact fista_mul_norm_sub_le_of_le ht1 k (hzR k) (hxR (k + 1))

end Fista

section FiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → ℝ} {f' : H → H} {L : ℝ} {g : H → EReal} {x y : ℕ → H} {t : ℕ → ℝ}

/-- **Convergence of FISTA** in finite dimension: under the hypotheses of
`fista_exists_tendsto_toWeakSpace` (`t k → ∞` among them), `x` and `y` converge in norm to a
minimizer of `F = f + g`. -/
theorem fista_exists_tendsto (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨z, hz, hxz, hyz⟩ := fista_exists_tendsto_toWeakSpace hf hf' hL0 hL hg hglsc hgp
    ht1 htt htop hx hy hmin
  exact ⟨z, hz, tendsto_of_tendsto_toWeakSpace hxz, tendsto_of_tendsto_toWeakSpace hyz⟩

/-- **Convergence of FISTA with the Beck–Teboulle momentum** in finite dimension: `x` and `y`
converge in norm to a minimizer of `F = f + g`. -/
theorem fista_exists_tendsto_beckTeboulle (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨z, hz, hxz, hyz⟩ := fista_exists_tendsto_toWeakSpace_beckTeboulle hf hf' hL0 hL hg
    hglsc hgp ht0 ht hx hy hmin
  exact ⟨z, hz, tendsto_of_tendsto_toWeakSpace hxz, tendsto_of_tendsto_toWeakSpace hyz⟩

/-- **Convergence of FISTA with `t k = (k + a) / a`**, `a ≥ 2`, in finite dimension: `x` and `y`
converge in norm to a minimizer of `F = f + g`. -/
theorem fista_exists_tendsto_of_linear (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {a : ℝ} (ha : 2 ≤ a)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((k : ℝ) / (k + a + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨z, hz, hxz, hyz⟩ := fista_exists_tendsto_toWeakSpace_of_linear hf hf' hL0 hL hg hglsc
    hgp ha hx hy hmin
  exact ⟨z, hz, tendsto_of_tendsto_toWeakSpace hxz, tendsto_of_tendsto_toWeakSpace hyz⟩

end FiniteDimensional

section AcceleratedGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {f' : H → H} {L : ℝ} {x y : ℕ → H} {t : ℕ → ℝ}

/-- **Weak convergence of Nesterov's accelerated gradient method**, FISTA with `g = 0`
([Jang–Ryu][JangRyu2025] and [Boţ–Fadili–Nguyen][BotFadiliNguyen2025] 2025; [BM, Theorem 6.1][BM]
with `g = 0`): for convex `f` with an `L`-Lipschitz gradient `f'`, a minimizer of `f`, and
momentum weights with `t k ≥ 1`, `t (k + 1)² - t (k + 1) ≤ t k²` and `t k → ∞`, the iterates
`x (k + 1) = y k - f' (y k) / L`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)` converge weakly to a
minimizer of `f`, and so does `y`; `x (k + 1) - x k → 0`
(`ConvexAnalysis.fista_tendsto_succ_sub`). The rate is
`ConvexAnalysis.acceleratedGradient_rate`. [BM] assume `t k ≥ (k + 2) / 2` instead of `t k → ∞`,
so this is a mild generalization, as for `ConvexAnalysis.fista_exists_tendsto_toWeakSpace`. -/
theorem acceleratedGradient_exists_tendsto_toWeakSpace [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, hz, h⟩ := fista_exists_tendsto_toWeakSpace hf hf' hL0 hL convexFun_zero
    lowerSemicontinuous_const ⟨fun _ ↦ EReal.bot_lt_zero, 0, EReal.zero_lt_top⟩ ht1 htt htop
    (fun k ↦ (hx k).trans (proxGradStep_zero f' L⁻¹ (y k)).symm) hy
    (isMinOn_coe_add_zero_iff.2 hmin)
  exact ⟨z, isMinOn_coe_add_zero_iff.1 hz, h⟩

/-- **Weak convergence of Nesterov's accelerated gradient method with the Beck–Teboulle
momentum** `t 0 = 1`, `t (k + 1) = (1 + √(1 + 4 t k²)) / 2`: `x` and `y` converge weakly to a
minimizer of `f`. -/
theorem acceleratedGradient_exists_tendsto_toWeakSpace_beckTeboulle [CompleteSpace H]
    (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hle := le_beckTeboulle ht0 ht
  refine acceleratedGradient_exists_tendsto_toWeakSpace hf hf' hL0 hL
    (one_le_beckTeboulle ht0 ht) (fun k ↦ (beckTeboulle_sq_sub ht k).le)
    (tendsto_atTop_mono hle ?_) hx hy hmin
  exact (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).atTop_div_const two_pos

/-- **Convergence of Nesterov's accelerated gradient method** in finite dimension: under the
hypotheses of `ConvexAnalysis.acceleratedGradient_exists_tendsto_toWeakSpace`, `x` and `y`
converge in norm to a minimizer of `f`. -/
theorem acceleratedGradient_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧ Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨z, hz, hxz, hyz⟩ := acceleratedGradient_exists_tendsto_toWeakSpace hf hf' hL0 hL ht1
    htt htop hx hy hmin
  exact ⟨z, hz, tendsto_of_tendsto_toWeakSpace hxz, tendsto_of_tendsto_toWeakSpace hyz⟩

/-- **Convergence of Nesterov's accelerated gradient method with the Beck–Teboulle momentum** in
finite dimension: `x` and `y` converge in norm to a minimizer of `f`. -/
theorem acceleratedGradient_exists_tendsto_beckTeboulle [FiniteDimensional ℝ H]
    (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn f univ xs) :
    ∃ z, IsMinOn f univ z ∧ Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨z, hz, hxz, hyz⟩ := acceleratedGradient_exists_tendsto_toWeakSpace_beckTeboulle hf hf'
    hL0 hL ht0 ht hx hy hmin
  exact ⟨z, hz, tendsto_of_tendsto_toWeakSpace hxz, tendsto_of_tendsto_toWeakSpace hyz⟩

/-- **Asymptotic regularity of Nesterov's accelerated gradient method**: if `t k → ∞` and `f` has
a minimizer, then `x (k + 1) - x k → 0`, the case `g = 0` of
`ConvexAnalysis.fista_tendsto_succ_sub`. -/
theorem acceleratedGradient_tendsto_succ_sub [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn f univ xs) : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
  fista_tendsto_succ_sub hf hf' hL0 hL convexFun_zero lowerSemicontinuous_const
    ⟨fun _ ↦ EReal.bot_lt_zero, 0, EReal.zero_lt_top⟩ ht1 htt htop
    (fun k ↦ (hx k).trans (proxGradStep_zero f' L⁻¹ (y k)).symm) hy
    (isMinOn_coe_add_zero_iff.2 hmin)

end AcceleratedGradient

end ConvexAnalysis
