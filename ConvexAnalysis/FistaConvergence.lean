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
apply. For `t k = (k + a) / a` with `a > 2` convergence was proved by Chambolle and Dossal (2015);
for the Beck–Teboulle momentum and the critical case `a = 2` it was open until October 2025, when
Jang and Ryu and, independently, Boţ, Fadili and Nguyen proved it. We follow the self-contained
exposition of Bauschke and Moursi [BM], which covers all these cases at once.

## Main results

FISTA is the iteration `y 0 = x 0`, `x (k + 1) = prox_{g / L} (y k - f' (y k) / L)`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)` of `fista_rate`, for convex
`f` with an `L`-Lipschitz gradient `f'`, a proper lower semicontinuous convex `g`, and momentum
weights with `t 0 = 1`, `t k ≥ 1` and `t (k + 1)² - t (k + 1) ≤ t k²`. Let `x⋆` be a minimizer of
`F`, and `z (k + 1) = t k x (k + 1) - (t k - 1) x k`.

* `ConvexAnalysis.fista_lyapunov_succ_le`, `ConvexAnalysis.fista_lyapunov_le`: the energy
  `t k² (F (x (k + 1)) - F x⋆) + L / 2 ‖z (k + 1) - x⋆‖²` decreases and is at most
  `L / 2 ‖x 0 - x⋆‖²`.
* `ConvexAnalysis.fista_norm_sub_le`: `‖x k - x⋆‖ ≤ ‖x 0 - x⋆‖`, so the iterates are bounded
  (`ConvexAnalysis.fista_norm_aux_sub_le` for `z`).
* `ConvexAnalysis.fista_tendsto_sub`: `y k - x k → 0` if `t k → ∞`.
* `ConvexAnalysis.fista_exists_tendsto_toWeakSpace`: if `t k → ∞`, then `x` and `y` converge
  weakly to a minimizer of `F` [BM, Theorem 6.1]. In particular for the Beck–Teboulle momentum
  (`ConvexAnalysis.fista_exists_tendsto_toWeakSpace_beckTeboulle`) and for `t k = (k + a) / a`,
  `a ≥ 2`, that is the momentum `k / (k + a + 1)`
  (`ConvexAnalysis.fista_exists_tendsto_toWeakSpace_of_linear`).
* The same in finite dimension, with convergence in norm: the names without `toWeakSpace`.

Three general tools:

* `ConvexAnalysis.tendsto_of_tendsto_mul_sub_mul`: the **averaging lemma** of Boţ, Chenchene,
  Csetnek and Hulett: if `t k ≥ 1`, `∑ 1 / t k = ∞` and `t k h (k + 1) - (t k - 1) h k → ℓ`, then
  `h k → ℓ`.
* `ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner`: **Salzo's form of Opial's
  lemma**: a bounded sequence whose weak sequential cluster points lie in `C`, and for which
  `⟪x k, z - z'⟫` converges for all `z, z' ∈ C`, converges weakly to a point of `C`.
* `ConvexAnalysis.tendsto_of_tendsto_toWeakSpace`: in finite dimension, weak convergence implies
  convergence in norm.

## Proof

As in [BM]: the energy bounds `z` and hence `x`, and gives `F (x k) → F x⋆`, so the weak cluster
points of `x` are minimizers (weak lower semicontinuity). For two minimizers `z₁`, `z₂` both
energies converge, and their difference is `-L ⟪z (k + 1), z₁ - z₂⟫` plus a constant. So
`⟪z (k + 1), z₁ - z₂⟫ = t k ⟪x (k + 1), z₁ - z₂⟫ - (t k - 1) ⟪x k, z₁ - z₂⟫` converges, and the
averaging lemma, with `∑ 1 / t k = ∞` from `t k ≤ k + 1`, gives the convergence of
`⟪x k, z₁ - z₂⟫`. Salzo's lemma concludes. Unlike the proof of Chambolle and Dossal, this needs
neither `a > 2` nor the summability of `k ‖x (k + 1) - x k‖²`.

## References

* [BM] H. H. Bauschke, W. M. Moursi, *Understanding FISTA's weak convergence: A step-by-step
  introduction to the 2025 milestone*, arXiv:2601.15398 (2026).
* U. Jang, E. K. Ryu, *Point convergence of Nesterov's accelerated gradient method: an AI-assisted
  proof*, arXiv:2510.23513 (2025).
* R. I. Boţ, J. Fadili, D.-K. Nguyen, *The iterates of Nesterov's accelerated algorithm converge
  in the critical regimes*, arXiv:2510.22715 (2025).
* R. I. Boţ, E. Chenchene, E. R. Csetnek, D. A. Hulett, *Accelerating diagonal methods for bilevel
  optimization: unified convergence via continuous-time dynamics*, arXiv:2505.14389 (2025),
  Lemma A.4.
* S. Salzo, *The iterates of FISTA converge even under inexact computations and stochastic
  gradients*, arXiv:2511.12665 (2025).
* A. Chambolle, C. Dossal, *On the convergence of the iterates of the "fast iterative
  shrinkage/thresholding algorithm"*, J. Optim. Theory Appl. 166 (2015), 968–982.
* A. Beck, M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*, SIAM J. Imaging Sci. 2 (2009), 183–202.
-/

@[expose] public section

open Set Filter Topology Bornology Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

/-- **Averaging lemma** (Boţ–Chenchene–Csetnek–Hulett, Lemma A.4; [BM, Lemma 4.1] with
`t k = 1 + φ k`): if `t k ≥ 1`, `∑ 1 / t k = ∞` and `G k = t k h (k + 1) - (t k - 1) h k → ℓ`, then
`h k → ℓ`. Each `h (k + 1)` is the convex combination `(1 - 1 / t k) h k + (1 / t k) G k`, so the
excess `max (|h k - ℓ| - ε) 0` eventually contracts by the factors `1 - 1 / t k`. -/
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

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Salzo's form of Opial's lemma**: if `x` is bounded, every weak sequential cluster point of
`x` lies in `C`, and `⟪x k, z - z'⟫` converges for all `z, z' ∈ C`, then `x` converges weakly to
a point of `C`. -/
theorem exists_mem_tendsto_toWeakSpace_of_tendsto_inner [CompleteSpace H] {C : Set H}
    {x : ℕ → H} (hx : IsBounded (range x))
    (hconv : ∀ z ∈ C, ∀ z' ∈ C, ∃ a, Tendsto (fun k ↦ ⟪x k, z - z'⟫_ℝ) atTop (𝓝 a))
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, φ, hφ, hz⟩ := tendsto_toWeakSpace_subseq_of_isBounded hx
  have hzC := hclus z φ hφ hz
  refine ⟨z, hzC, tendsto_toWeakSpace_of_isBounded_of_forall_eq hx fun z' ψ hψ hz' ↦ ?_⟩
  -- two weak cluster points `z`, `z'` in `C` coincide
  obtain ⟨a, ha⟩ := hconv z hzC z' (hclus z' ψ hψ hz')
  have e1 := tendsto_nhds_unique (tendsto_inner_of_tendsto_toWeakSpace hz (z - z'))
    (ha.comp hφ.tendsto_atTop)
  have e2 := tendsto_nhds_unique (tendsto_inner_of_tendsto_toWeakSpace hz' (z - z'))
    (ha.comp hψ.tendsto_atTop)
  have h0 : ⟪z - z', z - z'⟫_ℝ = 0 := by
    rw [inner_sub_left]
    linarith
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 h0)).symm

/-- In finite dimension, weak convergence implies convergence in norm. -/
theorem tendsto_of_tendsto_toWeakSpace [FiniteDimensional ℝ H] {x : ℕ → H} {z : H}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) :
    Tendsto x atTop (𝓝 z) := by
  have hb := isBounded_range_of_tendsto_toWeakSpace h
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hb (x := fun n ↦ x (ns n))
    fun n ↦ mem_range_self _
  refine ⟨φ, ?_⟩
  have h1 := tendsto_toWeakSpace_of_tendsto ha
  have h2 : Tendsto (fun n ↦ toWeakSpace ℝ H (x (ns (φ n)))) atTop (𝓝 (toWeakSpace ℝ H z)) :=
    (h.comp hns).comp hφ.tendsto_atTop
  rw [tendsto_toWeakSpace_unique h1 h2] at ha
  exact ha

end Hilbert

section Fista

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {L : ℝ} {g : H → EReal} {x y : ℕ → H} {t : ℕ → ℝ}

/-- **The Lyapunov function of FISTA decreases** (implicit in Beck–Teboulle; [BM, Fact 2.2]): for
a minimizer `x⋆` of `F = f + g` and `r k = g (x (k + 1))`, the energy
`t k² (F (x (k + 1)) - F x⋆) + L / 2 ‖t k x (k + 1) - (t k - 1) x k - x⋆‖²` decreases. -/
theorem fista_lyapunov_succ_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) (k : ℕ) :
    t (k + 1) ^ 2 * (f (x (k + 2)) + r (k + 1) - (f xs + s)) +
        L / 2 * ‖t (k + 1) • x (k + 2) - (t (k + 1) - 1) • x (k + 1) - xs‖ ^ 2 ≤
      t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 := by
  have hv0 : 0 ≤ f (x (k + 1)) + r k - (f xs + s) := by linarith [hmin _ _ (hr k)]
  have hx' : x (k + 2) = proxGradStep f' g L (y (k + 1)) := hx (k + 1)
  have hr' : g (x (k + 2)) = r (k + 1) := hr (k + 1)
  set T := t (k + 1)
  have hT : 0 < T := lt_of_lt_of_le one_pos (ht1 (k + 1))
  set θ := T⁻¹
  have hθ0 : 0 ≤ θ := inv_nonneg.2 hT.le
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (ht1 (k + 1))
  have hTθ : T * θ = 1 := mul_inv_cancel₀ hT.ne'
  set z := (1 - θ) • x (k + 1) + θ • xs
  -- `F z ≤ (1 - θ) F (x (k + 1)) + θ F x⋆`
  have hgz := hg.apply_smul_add_smul_le (hr k).le hs.le (sub_nonneg.2 hθ1) hθ0
    (sub_add_cancel 1 θ)
  obtain ⟨sz, hsz⟩ : ∃ sz : ℝ, g z = sz :=
    ⟨_, (EReal.coe_toReal (hgz.trans_lt (EReal.coe_lt_top _)).ne (hgp.ne_bot z)).symm⟩
  rw [hsz, EReal.coe_le_coe_iff] at hgz
  have hfz := hf.2 (mem_univ (x (k + 1))) (mem_univ xs) (sub_nonneg.2 hθ1) hθ0
    (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at hfz
  -- the fundamental inequality of the step from `y (k + 1)`, compared with `z`
  obtain ⟨r', hr'', hle⟩ := proxGradStep_le hf hf' hL0 hL hg hglsc hgp (y (k + 1)) hsz
  rw [← hx'] at hr'' hle
  rw [EReal.coe_injective (hr''.symm.trans hr')] at hle
  -- `T (y (k + 1) - z)` and `T (x (k + 2) - z)` are the vectors of the two energies
  have hTc : T * ((t k - 1) / T) = t k - 1 := mul_div_cancel₀ _ hT.ne'
  have hA : T ^ 2 * ‖y (k + 1) - z‖ ^ 2 = ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 := by
    have e : T • (y (k + 1) - z) = t k • x (k + 1) - (t k - 1) • x k - xs := by
      rw [hy k]
      linear_combination (norm := module) hTc • (x (k + 1) - x k) + hTθ • (x (k + 1) - xs)
    rw [← e, norm_smul, Real.norm_of_nonneg hT.le, mul_pow]
  have hB : T ^ 2 * ‖x (k + 2) - z‖ ^ 2 = ‖T • x (k + 2) - (T - 1) • x (k + 1) - xs‖ ^ 2 := by
    have e : T • (x (k + 2) - z) = T • x (k + 2) - (T - 1) • x (k + 1) - xs := by
      linear_combination (norm := module) hTθ • (x (k + 1) - xs)
    rw [← e, norm_smul, Real.norm_of_nonneg hT.le, mul_pow]
  have hT2θ : T ^ 2 * θ = T := by rw [sq, mul_assoc, hTθ, mul_one]
  have m1 := mul_le_mul_of_nonneg_left hle (sq_nonneg T)
  have m3 := mul_le_mul_of_nonneg_right (htt k) hv0
  have hcomb : f z + sz ≤ (1 - θ) * (f (x (k + 1)) + r k) + θ * (f xs + s) := by linarith
  have m2 := mul_le_mul_of_nonneg_left hcomb (sq_nonneg T)
  have e3 : T ^ 2 * ((1 - θ) * (f (x (k + 1)) + r k) + θ * (f xs + s)) =
      (T ^ 2 - T) * (f (x (k + 1)) + r k) + T * (f xs + s) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, hT2θ]
  have e4 : T ^ 2 * (f z + sz + L / 2 * (‖y (k + 1) - z‖ ^ 2 - ‖x (k + 2) - z‖ ^ 2)) =
      T ^ 2 * (f z + sz) + L / 2 * (‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 -
        ‖T • x (k + 2) - (T - 1) • x (k + 1) - xs‖ ^ 2) := by
    rw [← hA, ← hB]
    ring
  linarith

/-- The Lyapunov function of FISTA is at most `L / 2 ‖x 0 - x⋆‖²` [BM, Fact 2.2]. -/
theorem fista_lyapunov_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) (k : ℕ) :
    t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 ≤ L / 2 * ‖x 0 - xs‖ ^ 2 := by
  induction k with
  | zero =>
    obtain ⟨r', hr', h⟩ := proxGradStep_le hf hf' hL0 hL hg hglsc hgp (y 0) hs
    rw [← hx 0] at hr' h
    rw [EReal.coe_injective (hr'.symm.trans (hr 0)), hy0] at h
    simp only [ht0, one_pow, one_mul, one_smul, sub_self, zero_smul, sub_zero]
    linarith
  | succ k ih =>
    exact (fista_lyapunov_succ_le hf hf' hL0 hL hg hglsc hgp ht1 htt hx hy hr hs hmin k).trans ih

/-- The auxiliary sequence `z (k + 1) = t k x (k + 1) - (t k - 1) x k` of FISTA stays in the ball
of radius `‖x 0 - x⋆‖` around every minimizer `x⋆` of `F = f + g` [BM, Fact 2.2]. -/
theorem fista_norm_aux_sub_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) (k : ℕ) :
    ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ≤ ‖x 0 - xs‖ := by
  have hstep := fun k ↦ proxGradStep_le hf hf' hL0 hL hg hglsc hgp (y k) hs
  choose r hr _ using hstep
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  have hE := fista_lyapunov_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hrk hs hmin k
  have hv0 : 0 ≤ f (x (k + 1)) + r k - (f xs + s) := by linarith [hmin _ _ (hrk k)]
  have h1 : ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 ≤ ‖x 0 - xs‖ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (t k)) hv0]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- **The iterates of FISTA are bounded** [BM, Theorem 3.1]: `‖x k - x⋆‖ ≤ ‖x 0 - x⋆‖` for every
minimizer `x⋆` of `F = f + g`, although FISTA is not Fejér monotone. Each `x (k + 1)` is a convex
combination of `x k` and `z (k + 1)` (`fista_norm_aux_sub_le`). -/
theorem fista_norm_sub_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) (k : ℕ) :
    ‖x k - xs‖ ≤ ‖x 0 - xs‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hz := fista_norm_aux_sub_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hs hmin k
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
    have h2 : t k * ‖x (k + 1) - xs‖ ≤ t k * ‖x 0 - xs‖ := by
      nlinarith [mul_le_mul_of_nonneg_left ih htk1]
    exact le_of_mul_le_mul_left h2 htk

/-- **The two sequences of FISTA approach each other** [BM, Theorem 6.1]: if `t k → ∞`, then
`y k - x k → 0`. -/
theorem fista_tendsto_sub (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    Tendsto (fun k ↦ y k - x k) atTop (𝓝 0) := by
  set R := ‖x 0 - xs‖
  -- `t (k + 1) (y (k + 1) - x (k + 1)) = z (k + 1) - x (k + 1)` has norm at most `2 R`
  have hb : ∀ k, ‖y (k + 1) - x (k + 1)‖ ≤ 2 * R * (t (k + 1))⁻¹ := by
    intro k
    have hT : 0 < t (k + 1) := lt_of_lt_of_le one_pos (ht1 (k + 1))
    have hz := fista_norm_aux_sub_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hs hmin k
    have hxk := fista_norm_sub_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hs hmin (k + 1)
    have e : y (k + 1) - x (k + 1) = (t (k + 1))⁻¹ •
        ((t k • x (k + 1) - (t k - 1) • x k - xs) - (x (k + 1) - xs)) := by
      rw [hy k, add_sub_cancel_left, div_eq_inv_mul, mul_smul]
      congr 1
      module
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hT.le), mul_comm]
    gcongr
    linarith [norm_sub_le (t k • x (k + 1) - (t k - 1) • x k - xs) (x (k + 1) - xs)]
  refine (tendsto_add_atTop_iff_nat 1).1 (squeeze_zero_norm hb ?_)
  simpa using ((tendsto_inv_atTop_zero.comp htop).comp (tendsto_add_atTop_nat 1)).const_mul
    (2 * R)

/-- **Weak convergence of FISTA** (Jang–Ryu and Boţ–Fadili–Nguyen 2025, in the exposition of
Bauschke–Moursi [BM, Theorem 6.1]): for convex `f` with an `L`-Lipschitz gradient `f'`, a proper
lower semicontinuous convex `g`, a minimizer of `F = f + g`, and momentum weights with `t 0 = 1`,
`t k ≥ 1`, `t (k + 1)² - t (k + 1) ≤ t k²` and `t k → ∞`, the iterates
`x (k + 1) = prox_{g / L} (y k - f' (y k) / L)`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)`, `y 0 = x 0`, converge
weakly to a minimizer of `F`, and so does `y`. This covers the Beck–Teboulle momentum
(`fista_exists_tendsto_toWeakSpace_beckTeboulle`) and `t k = (k + a) / a` for `a ≥ 2`
(`fista_exists_tendsto_toWeakSpace_of_linear`). -/
theorem fista_exists_tendsto_toWeakSpace (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hstep := fun k ↦ proxGradStep_le hf hf' hL0 hL hg hglsc hgp (y k) hs
  choose r hr _ using hstep
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  set C := {z | ∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r}
  -- `x` is bounded
  have hbdd : IsBounded (range x) := by
    refine (Metric.isBounded_iff_subset_closedBall xs).2 ⟨‖x 0 - xs‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact fista_norm_sub_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hs hmin k
  -- `F (x (k + 1)) = f (x (k + 1)) + r k` converges to `F x⋆`, since
  -- `t k² (F (x (k + 1)) - F x⋆) ≤ L / 2 ‖x 0 - x⋆‖²`
  have hval : Tendsto (fun k ↦ f (x (k + 1)) + r k) atTop (𝓝 (f xs + s)) := by
    have hv0 : ∀ k, 0 ≤ f (x (k + 1)) + r k - (f xs + s) := fun k ↦ by
      linarith [hmin _ _ (hrk k)]
    have hvle : ∀ k, f (x (k + 1)) + r k - (f xs + s) ≤ L / 2 * ‖x 0 - xs‖ ^ 2 * (t k)⁻¹ := by
      intro k
      have hE := fista_lyapunov_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hrk hs hmin k
      have htk : 0 < t k := lt_of_lt_of_le one_pos (ht1 k)
      rw [← div_eq_mul_inv, le_div_iff₀ htk]
      nlinarith [mul_nonneg (mul_nonneg htk.le (hv0 k)) (sub_nonneg.2 (ht1 k)),
        mul_nonneg hL0.le (sq_nonneg ‖t k • x (k + 1) - (t k - 1) • x k - xs‖)]
    have h0 : Tendsto (fun k ↦ L / 2 * ‖x 0 - xs‖ ^ 2 * (t k)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp htop).const_mul (L / 2 * ‖x 0 - xs‖ ^ 2)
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
    refine ⟨sz, hsz, fun w r hw ↦ ?_⟩
    simp only [F, hsz] at h
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    linarith [hmin w r hw]
  -- `∑ 1 / t k = ∞`, since `t (k + 1) ≤ t k + 1`
  have hsum : Tendsto (fun N ↦ ∑ k ∈ range N, (t k)⁻¹) atTop atTop := by
    have htk1 : ∀ k, t (k + 1) ≤ t k + 1 := fun k ↦ by
      by_contra hc
      push Not at hc
      nlinarith [htt k, ht1 k, mul_pos (by linarith : 0 < t (k + 1) - t k - 1)
        (by linarith [ht1 k, ht1 (k + 1)] : 0 < t (k + 1) + t k)]
    have htle : ∀ k : ℕ, t k ≤ k + 1 := by
      intro k
      induction k with
      | zero => simp [ht0]
      | succ k ih =>
        push_cast
        linarith [htk1 k]
    refine tendsto_atTop_mono (fun N ↦ sum_le_sum fun k _ ↦ ?_)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    rw [one_div]
    exact inv_anti₀ (lt_of_lt_of_le one_pos (ht1 k)) (htle k)
  -- for minimizers `z₁`, `z₂`, `⟪x k, z₁ - z₂⟫` converges: the difference of the two Lyapunov
  -- functions is `⟪z (k + 1), z₁ - z₂⟫` up to constants, and the averaging lemma applies
  have hconv : ∀ z₁ ∈ C, ∀ z₂ ∈ C, ∃ a, Tendsto (fun k ↦ ⟪x k, z₁ - z₂⟫_ℝ) atTop (𝓝 a) := by
    rintro z₁ ⟨s₁, hs₁, hmin₁⟩ z₂ ⟨s₂, hs₂, hmin₂⟩
    have heq : f z₁ + s₁ = f z₂ + s₂ := le_antisymm (hmin₁ z₂ s₂ hs₂) (hmin₂ z₁ s₁ hs₁)
    have hlimE : ∀ w (sw : ℝ), g w = sw → (∀ z (r : ℝ), g z = r → f w + sw ≤ f z + r) →
        ∃ a, Tendsto (fun k ↦ t k ^ 2 * (f (x (k + 1)) + r k - (f w + sw)) +
          L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - w‖ ^ 2) atTop (𝓝 a) := by
      intro w sw hw hminw
      refine ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦
        fista_lyapunov_succ_le hf hf' hL0 hL hg hglsc hgp ht1 htt hx hy hrk hw hminw k) ⟨0, ?_⟩⟩
      rintro _ ⟨k, rfl⟩
      have h3 : 0 ≤ f (x (k + 1)) + r k - (f w + sw) := by linarith [hminw _ _ (hrk k)]
      exact add_nonneg (mul_nonneg (sq_nonneg _) h3) (mul_nonneg (half_pos hL0).le (sq_nonneg _))
    obtain ⟨a₁, h₁⟩ := hlimE z₁ s₁ hs₁ hmin₁
    obtain ⟨a₂, h₂⟩ := hlimE z₂ s₂ hs₂ hmin₂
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
  have hyx := (h.add (tendsto_toWeakSpace_of_tendsto
    (fista_tendsto_sub hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt htop hy0 hx hy hs hmin)))
  rw [map_zero, add_zero] at hyx
  exact hyx.congr fun k ↦ by rw [← map_add, add_sub_cancel]

/-- The momentum weights `t k = (k + a) / a` with `a ≥ 2` satisfy the hypotheses of
`fista_exists_tendsto_toWeakSpace`, and `(t k - 1) / t (k + 1) = k / (k + a + 1)`. -/
private theorem linear_momentum {a : ℝ} (ha : 2 ≤ a) :
    (fun k : ℕ ↦ ((k : ℝ) + a) / a) 0 = 1 ∧ (∀ k : ℕ, 1 ≤ ((k : ℝ) + a) / a) ∧
      (∀ k : ℕ, ((((k + 1 : ℕ) : ℝ) + a) / a) ^ 2 - (((k + 1 : ℕ) : ℝ) + a) / a ≤
        (((k : ℝ) + a) / a) ^ 2) ∧
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) / a) atTop atTop ∧
      ∀ k : ℕ, (((k : ℝ) + a) / a - 1) / ((((k + 1 : ℕ) : ℝ) + a) / a) = (k : ℝ) / (k + a + 1) := by
  have ha0 : 0 < a := by linarith
  refine ⟨by simp [ha0.ne'], fun k ↦ ?_, fun k ↦ ?_,
    (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop).atTop_div_const ha0,
    fun k ↦ ?_⟩
  · rw [le_div_iff₀ ha0]
    linarith [k.cast_nonneg (α := ℝ)]
  · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have key : ((k : ℝ) + 1 + a) ^ 2 - a * ((k : ℝ) + 1 + a) ≤ ((k : ℝ) + a) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ha) (by linarith : (0 : ℝ) ≤ k + a)]
    have e : (((k : ℝ) + 1 + a) / a) ^ 2 - ((k : ℝ) + 1 + a) / a =
        (((k : ℝ) + 1 + a) ^ 2 - a * ((k : ℝ) + 1 + a)) / a ^ 2 := by
      field_simp
    push_cast
    rw [e, div_pow]
    gcongr
  · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h1 : (k : ℝ) + 1 + a ≠ 0 := by linarith
    have h2 : (k : ℝ) + a + 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring

/-- **Weak convergence of FISTA with the Beck–Teboulle momentum**
`t (k + 1) = (1 + √(1 + 4 t k²)) / 2` (Jang–Ryu and Boţ–Fadili–Nguyen 2025; [BM, Theorem 6.1]):
`x` and `y` converge weakly to a minimizer of `F = f + g`. -/
theorem fista_exists_tendsto_toWeakSpace_beckTeboulle (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hle := le_beckTeboulle ht0 ht
  refine fista_exists_tendsto_toWeakSpace hf hf' hL0 hL hg hglsc hgp ht0
    (fun k ↦ by linarith [hle k, k.cast_nonneg (α := ℝ)]) (fun k ↦ (beckTeboulle_sq_sub ht k).le)
    (tendsto_atTop_mono hle ?_) hy0 hx hy hs hmin
  exact (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).atTop_div_const two_pos

/-- **Weak convergence of FISTA with `t k = (k + a) / a`**, `a ≥ 2`, that is with momentum
`k / (k + a + 1)`: `x` and `y` converge weakly to a minimizer of `F = f + g`. For `a > 2` this is
the theorem of Chambolle and Dossal; `a = 2` is the critical case, the momentum `k / (k + 3)` of
`fista_rate_of_linear` (Jang–Ryu and Boţ–Fadili–Nguyen 2025). -/
theorem fista_exists_tendsto_toWeakSpace_of_linear (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {a : ℝ} (ha : 2 ≤ a) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((k : ℝ) / (k + a + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨ht0, ht1, htt, htop, hmom⟩ := linear_momentum ha
  exact fista_exists_tendsto_toWeakSpace (t := fun k ↦ ((k : ℝ) + a) / a) hf hf' hL0 hL hg hglsc
    hgp ht0 ht1 htt htop hy0 hx (fun k ↦ by rw [hy k, hmom k]) hs hmin

end Fista

section FiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → ℝ} {f' : H → H} {L : ℝ} {g : H → EReal} {x y : ℕ → H} {t : ℕ → ℝ}

/-- **Convergence of FISTA** in finite dimension: under the hypotheses of
`fista_exists_tendsto_toWeakSpace` (`t k → ∞` among them), `x` and `y` converge in norm to a
minimizer of `F = f + g`. -/
theorem fista_exists_tendsto (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (htop : Tendsto t atTop atTop)
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨z, hz, hxz, hyz⟩ := fista_exists_tendsto_toWeakSpace hf hf' hL0 hL hg hglsc hgp ht0
    ht1 htt htop hy0 hx hy hs hmin
  exact ⟨z, hz, tendsto_of_tendsto_toWeakSpace hxz, tendsto_of_tendsto_toWeakSpace hyz⟩

/-- **Convergence of FISTA with the Beck–Teboulle momentum** in finite dimension: `x` and `y`
converge in norm to a minimizer of `F = f + g`. -/
theorem fista_exists_tendsto_beckTeboulle (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨z, hz, hxz, hyz⟩ := fista_exists_tendsto_toWeakSpace_beckTeboulle hf hf' hL0 hL hg
    hglsc hgp ht0 ht hy0 hx hy hs hmin
  exact ⟨z, hz, tendsto_of_tendsto_toWeakSpace hxz, tendsto_of_tendsto_toWeakSpace hyz⟩

/-- **Convergence of FISTA with `t k = (k + a) / a`**, `a ≥ 2`, in finite dimension: `x` and `y`
converge in norm to a minimizer of `F = f + g`. -/
theorem fista_exists_tendsto_of_linear (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {a : ℝ} (ha : 2 ≤ a) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((k : ℝ) / (k + a + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : ∀ z (r : ℝ), g z = r → f xs + s ≤ f z + r) :
    ∃ z, (∃ s : ℝ, g z = s ∧ ∀ w (r : ℝ), g w = r → f z + s ≤ f w + r) ∧
      Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) := by
  obtain ⟨z, hz, hxz, hyz⟩ := fista_exists_tendsto_toWeakSpace_of_linear hf hf' hL0 hL hg hglsc
    hgp ha hy0 hx hy hs hmin
  exact ⟨z, hz, tendsto_of_tendsto_toWeakSpace hxz, tendsto_of_tendsto_toWeakSpace hyz⟩

end FiniteDimensional

end ConvexAnalysis
