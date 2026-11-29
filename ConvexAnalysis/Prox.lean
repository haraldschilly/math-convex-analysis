/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.FenchelMoreau

/-!
# The proximal operator

## Main definitions

* `ConvexAnalysis.IsProxAt f x p`: `p` minimizes `y ↦ f y + ‖y - x‖² / 2`.
* `ConvexAnalysis.prox f x`: the proximal point of `f` at `x`, a minimizer if one exists.

## Main results

* `ConvexAnalysis.isProxAt_iff_hasSubgradientAt`: for proper convex `f`, `p` is a proximal point
  at `x` iff `x - p ∈ ∂f p`; the direction `←` holds for every `f`.
* `ConvexAnalysis.ConvexFun.exists_isProxAt`: existence of a proximal point for proper lower
  semicontinuous convex `f` (complete `H`), and uniqueness, `IsProxAt.eq`.
* `ConvexAnalysis.ConvexFun.prox_eq_iff`: `prox f x = p ↔ x - p ∈ ∂f p`.
* `ConvexAnalysis.ConvexFun.norm_prox_sub_prox_sq_le`: `prox f` is firmly nonexpansive,
  `‖prox f x - prox f y‖² ≤ ⟪prox f x - prox f y, x - y⟫`, hence nonexpansive.
* `ConvexAnalysis.ConvexFun.prox_add_prox_fenchelConjugate`: the **Moreau decomposition**
  `prox f x + prox f* x = x`.
* `ConvexAnalysis.isProxAt_convexIndicator_iff`: the proximal point of `ι_C` is the nearest point
  of `C`, characterized by `x - p ∈ N_C p` for convex `C`.
* `ConvexAnalysis.isProxAt_const_mul_iff`: the proximal point of `γ f` is characterized by
  `(x - p) / γ ∈ ∂f p`.

## Implementation notes

Existence needs no weak compactness. The objective `g y = f y + ‖y - x‖² / 2` is bounded below,
because `f` has an affine minorant (`ConvexFun.exists_affine_minorant`), and it is strongly
convex: by the parallelogram law, `‖a - b‖² / 4 ≤ g a + g b - 2 inf g`. So a minimizing sequence
is a Cauchy sequence, and its limit is a minimizer because `g` is lower semicontinuous. The
characterization `x - p ∈ ∂f p` is proved directly, by comparing `p` with the points
`p + t (y - p)` and letting `t → 0`, so it needs neither the sum rule nor completeness.

`prox f x` is defined for every `f` and `x`, as a choice of a proximal point if one exists and as
`x` otherwise; the theorems about it assume that `f` is proper, lower semicontinuous and convex.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 12, 14 and 24.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {x y p q : H}

/-- `p` is a proximal point of `f` at `x`: it minimizes `y ↦ f y + ‖y - x‖² / 2`. -/
def IsProxAt (f : H → EReal) (x p : H) : Prop :=
  ∀ y, f p + ((‖p - x‖ ^ 2 / 2 : ℝ) : EReal) ≤ f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal)

/-- If `x - p ∈ ∂f p`, then `p` is a proximal point of `f` at `x`, for every `f`. -/
theorem HasSubgradientAt.isProxAt (h : HasSubgradientAt f (x - p) p) : IsProxAt f x p := by
  intro y
  obtain ⟨r, hr⟩ := h.exists_coe
  have hy := (hasSubgradientAt_iff_of_eq_coe hr).1 h y
  rw [hr, ← EReal.coe_add]
  refine le_trans ?_ (add_le_add hy le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have e : ‖y - x‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, p - x⟫_ℝ + ‖p - x‖ ^ 2 := by
    rw [show y - x = (y - p) + (p - x) by abel, norm_add_sq_real]
  have e2 : ⟪y - p, x - p⟫_ℝ = -⟪y - p, p - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  nlinarith [sq_nonneg ‖y - p‖]

omit [InnerProductSpace ℝ H] in
/-- At a proximal point of a proper `f`, the value of `f` is finite. -/
theorem IsProxAt.lt_top (hp : IsProper f) (h : IsProxAt f x p) : f p < ⊤ := by
  obtain ⟨z, hz⟩ := hp.nonempty_effectiveDomain
  have hpz := h z
  by_contra hne
  rw [not_lt, top_le_iff] at hne
  rw [hne, EReal.top_add_coe, top_le_iff] at hpz
  exact (EReal.add_lt_top hz.ne (EReal.coe_ne_top _)).ne hpz

/-- At a proximal point `p` of a proper convex `f` at `x`, `x - p ∈ ∂f p` [BC, Chapter 12]. -/
theorem IsProxAt.hasSubgradientAt (hf : ConvexFun f) (hp : IsProper f) (h : IsProxAt f x p) :
    HasSubgradientAt f (x - p) p := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f p = r :=
    ⟨_, (EReal.coe_toReal (h.lt_top hp).ne (hp.ne_bot p)).symm⟩
  rw [hasSubgradientAt_iff_of_eq_coe hr]
  intro y
  rcases eq_or_ne (f y) ⊤ with hy | hy
  · rw [hy]
    exact le_top
  obtain ⟨s, hs⟩ : ∃ s : ℝ, f y = s := ⟨_, (EReal.coe_toReal hy (hp.ne_bot y)).symm⟩
  rw [hs, EReal.coe_le_coe_iff]
  set A := (s - r) - ⟪y - p, x - p⟫_ℝ
  set B := ‖y - p‖ ^ 2 / 2
  -- comparison with `p + t (y - p)`
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ A + t * B := by
    intro t ht0 ht1
    have hconv := hf.apply_smul_add_smul_le (x := p) (y := y) hr.le hs.le (sub_nonneg.2 ht1)
      ht0.le (sub_add_cancel 1 t)
    have hmin := h ((1 - t) • p + t • y)
    rw [hr, ← EReal.coe_add] at hmin
    have h3 : ((r + ‖p - x‖ ^ 2 / 2 : ℝ) : EReal) ≤
        (((1 - t) * r + t * s + ‖(1 - t) • p + t • y - x‖ ^ 2 / 2 : ℝ) : EReal) := by
      refine hmin.trans ?_
      rw [EReal.coe_add]
      exact add_le_add hconv le_rfl
    rw [EReal.coe_le_coe_iff] at h3
    have e : (1 - t) • p + t • y - x = (p - x) + t • (y - p) := by module
    rw [e, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
      mul_pow] at h3
    have h4 : ⟪p - x, y - p⟫_ℝ = -⟪y - p, x - p⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [h4] at h3
    have h5 : 0 ≤ t * (A + t * B) := by
      simp only [A, B]
      nlinarith
    exact (mul_nonneg_iff_of_pos_left ht0).1 h5
  -- let `t → 0`
  by_contra hlt
  rw [not_le] at hlt
  have hA : A < 0 := by
    simp only [A]
    linarith
  have hB : 0 ≤ B := by positivity
  set t := min 1 (-A / (B + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos (neg_pos.2 hA) (by linarith))
  have h := key t ht0 (min_le_left _ _)
  have htB : t * B < -A := by
    calc t * B ≤ (-A / (B + 1)) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB
      _ < -A := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
  linarith

/-- For proper convex `f`, `p` is a proximal point of `f` at `x` iff `x - p ∈ ∂f p`
[BC, Chapter 12]. -/
theorem isProxAt_iff_hasSubgradientAt (hf : ConvexFun f) (hp : IsProper f) :
    IsProxAt f x p ↔ HasSubgradientAt f (x - p) p :=
  ⟨fun h ↦ h.hasSubgradientAt hf hp, fun h ↦ h.isProxAt⟩

/-- Proximal points are unique for proper convex `f`. -/
theorem IsProxAt.eq (hf : ConvexFun f) (hp : IsProper f) (h₁ : IsProxAt f x p)
    (h₂ : IsProxAt f x q) : p = q := by
  have h := inner_sub_sub_nonneg_of_mem_subdifferential (h₁.hasSubgradientAt hf hp)
    (h₂.hasSubgradientAt hf hp)
  rw [show x - p - (x - q) = -(p - q) by abel, inner_neg_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))))

/-- **Firm nonexpansiveness** [BC, Chapter 12]: for proximal points `p` at `x` and `q` at `y` of a
proper convex `f`, `‖p - q‖² ≤ ⟪p - q, x - y⟫`. -/
theorem IsProxAt.norm_sub_sq_le_inner (hf : ConvexFun f) (hp : IsProper f) (h₁ : IsProxAt f x p)
    (h₂ : IsProxAt f y q) : ‖p - q‖ ^ 2 ≤ ⟪p - q, x - y⟫_ℝ := by
  have h := inner_sub_sub_nonneg_of_mem_subdifferential (h₁.hasSubgradientAt hf hp)
    (h₂.hasSubgradientAt hf hp)
  rw [show x - p - (y - q) = (x - y) - (p - q) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq] at h
  linarith

/-- Proximal points depend nonexpansively on the base point. -/
theorem IsProxAt.norm_sub_le (hf : ConvexFun f) (hp : IsProper f) (h₁ : IsProxAt f x p)
    (h₂ : IsProxAt f y q) : ‖p - q‖ ≤ ‖x - y‖ := by
  have h := (h₁.norm_sub_sq_le_inner hf hp h₂).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · nlinarith

/-- A lower bound `y ↦ ⟪y, u⟫ - c ≤ f y` bounds the proximal objective below. -/
private theorem coe_le_add_norm_sq {u : H} {c : ℝ} (hmin : ∀ y, ((⟪y, u⟫_ℝ - c : ℝ) : EReal) ≤ f y)
    (y : H) :
    ((⟪x, u⟫_ℝ - ‖u‖ ^ 2 / 2 - c : ℝ) : EReal) ≤ f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal) := by
  refine le_trans ?_ (add_le_add (hmin y) le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have e : ⟪y, u⟫_ℝ = ⟪y - x, u⟫_ℝ + ⟪x, u⟫_ℝ := by rw [inner_sub_left]; ring
  nlinarith [norm_add_sq_real (y - x) u, sq_nonneg ‖y - x + u‖]

/-- For `f a ≤ s - ‖a - x‖² / 2` in `EReal` form. -/
private theorem le_coe_sub_of_add_le {a : EReal} {q s : ℝ} (h : a + q ≤ s) :
    a ≤ ((s - q : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | top => simp at h
  | coe a =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **Existence of proximal points** [BC, Chapter 12]: a proper lower semicontinuous convex
function on a complete space has a proximal point at every `x`. -/
theorem ConvexFun.exists_isProxAt [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (x : H) : ∃ p, IsProxAt f x p := by
  set g : H → EReal := fun y ↦ f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal) with hg
  obtain ⟨u, c, hmin⟩ := hf.exists_affine_minorant hlsc hp.ne_bot
  have hL : ∀ y, ((⟪x, u⟫_ℝ - ‖u‖ ^ 2 / 2 - c : ℝ) : EReal) ≤ g y := coe_le_add_norm_sq hmin
  obtain ⟨z, hz⟩ := hp.nonempty_effectiveDomain
  have hMbot : ⊥ < ⨅ y, g y := lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iInf hL)
  have hMtop : (⨅ y, g y) < ⊤ :=
    (iInf_le g z).trans_lt (EReal.add_lt_top hz.ne (EReal.coe_ne_top _))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (⨅ y, g y) = m := ⟨_, (EReal.coe_toReal hMtop.ne hMbot.ne').symm⟩
  have hgm : ∀ y, (m : EReal) ≤ g y := fun y ↦ hm ▸ iInf_le g y
  -- a minimizing sequence
  have hseq : ∀ n : ℕ, ∃ y, g y < ((m + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦ by
    refine iInf_lt_iff.1 ?_
    rw [hm, EReal.coe_lt_coe_iff]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose y hy using hseq
  -- strong convexity: `‖a - b‖² / 4 ≤ g a + g b - 2 m`
  have hmid : ∀ a b (sa sb : ℝ), g a ≤ sa → g b ≤ sb → ‖a - b‖ ^ 2 / 4 ≤ sa + sb - 2 * m := by
    intro a b sa sb ha hb
    have ha' := le_coe_sub_of_add_le ha
    have hb' := le_coe_sub_of_add_le hb
    have hc := hf.apply_smul_add_smul_le ha' hb' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h3 := (hgm ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)).trans (add_le_add hc le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h3
    have e1 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b - x = (1 / 2 : ℝ) • ((a - x) + (b - x)) := by
      module
    have hpar := parallelogram_law_with_norm ℝ (a - x) (b - x)
    rw [show a - x - (b - x) = a - b by abel] at hpar
    rw [e1, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h3
    nlinarith
  -- the minimizing sequence is a Cauchy sequence
  have hcau : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ Real.sqrt (8 * (1 / ((N : ℝ) + 1))))
      (fun n k N hn hk ↦ ?_) ?_
    · have h := hmid (y n) (y k) _ _ (hy n).le (hy k).le
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      rw [dist_eq_norm, Real.le_sqrt (norm_nonneg _) (by positivity)]
      linarith
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8
      rw [mul_zero] at h1
      have h := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at h
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcau
  -- the limit is a minimizer, by lower semicontinuity of `g`
  have hlscg : LowerSemicontinuous g :=
    hlsc.add' (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hgp : g p ≤ m := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have h1 : ∀ᶠ n in atTop, (c : EReal) < g (y n) := hp.eventually (hlscg p c hc2)
    have h2 : ∀ᶠ n : ℕ in atTop, m + 1 / ((n : ℝ) + 1) < c := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m
      rw [add_zero] at ht
      exact ht.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.1 hc1))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    have := hn1.trans (hy n)
    rw [EReal.coe_lt_coe_iff] at this
    linarith
  exact ⟨p, fun w ↦ hgp.trans (hgm w)⟩

/-- The proximal point of `f` at `x`: a minimizer of `y ↦ f y + ‖y - x‖² / 2` if one exists, and
`x` otherwise. For proper lower semicontinuous convex `f` it is unique
(`ConvexFun.prox_eq_iff`). -/
noncomputable def prox (f : H → EReal) (x : H) : H :=
  open Classical in if h : ∃ p, IsProxAt f x p then h.choose else x

omit [InnerProductSpace ℝ H] in
theorem isProxAt_prox_of_exists (h : ∃ p, IsProxAt f x p) : IsProxAt f x (prox f x) := by
  classical
  rw [prox, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

section Complete

variable [CompleteSpace H]

theorem ConvexFun.isProxAt_prox (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (x : H) : IsProxAt f x (prox f x) :=
  isProxAt_prox_of_exists (hf.exists_isProxAt hlsc hp x)

/-- `prox f x = p ↔ x - p ∈ ∂f p` for proper lower semicontinuous convex `f`
[BC, Chapter 12]. -/
theorem ConvexFun.prox_eq_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) : prox f x = p ↔ HasSubgradientAt f (x - p) p := by
  refine ⟨fun h ↦ h ▸ (hf.isProxAt_prox hlsc hp x).hasSubgradientAt hf hp, fun h ↦ ?_⟩
  exact (hf.isProxAt_prox hlsc hp x).eq hf hp h.isProxAt

theorem ConvexFun.hasSubgradientAt_prox (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (x : H) : HasSubgradientAt f (x - prox f x) (prox f x) :=
  (hf.prox_eq_iff hlsc hp).1 rfl

/-- `prox f` is firmly nonexpansive [BC, Chapter 12]. -/
theorem ConvexFun.norm_prox_sub_prox_sq_le (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (x y : H) :
    ‖prox f x - prox f y‖ ^ 2 ≤ ⟪prox f x - prox f y, x - y⟫_ℝ :=
  (hf.isProxAt_prox hlsc hp x).norm_sub_sq_le_inner hf hp (hf.isProxAt_prox hlsc hp y)

/-- `prox f` is nonexpansive. -/
theorem ConvexFun.norm_prox_sub_prox_le (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (x y : H) : ‖prox f x - prox f y‖ ≤ ‖x - y‖ :=
  (hf.isProxAt_prox hlsc hp x).norm_sub_le hf hp (hf.isProxAt_prox hlsc hp y)

/-- The fixed points of `prox f` are the minimizers of `f`. -/
theorem ConvexFun.prox_eq_self_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) : prox f x = x ↔ IsMinOn f univ x := by
  rw [hf.prox_eq_iff hlsc hp, sub_self, ← mem_subdifferential, hp.zero_mem_subdifferential_iff]

/-- **Moreau decomposition** [BC, Chapter 14]: `prox f x + prox f* x = x` for proper lower
semicontinuous convex `f`. -/
theorem ConvexFun.prox_add_prox_fenchelConjugate (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (x : H) :
    prox f x + prox (fenchelConjugate f) x = x := by
  have h := (hf.hasSubgradientAt_prox hlsc hp x).hasSubgradientAt_fenchelConjugate
  have hq : prox (fenchelConjugate f) x = x - prox f x := by
    refine ((convexFun_fenchelConjugate f).prox_eq_iff (lowerSemicontinuous_fenchelConjugate f)
      (hp.isProper_fenchelConjugate hf hlsc)).2 ?_
    rwa [sub_sub_cancel]
  rw [hq, add_sub_cancel]

end Complete

omit [InnerProductSpace ℝ H] in
/-- The proximal point of the indicator of a nonempty set `C` is a nearest point of `C`. -/
theorem isProxAt_convexIndicator_iff {C : Set H} (hC : C.Nonempty) :
    IsProxAt (convexIndicator C) x p ↔ p ∈ C ∧ ∀ y ∈ C, ‖p - x‖ ≤ ‖y - x‖ := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hC
    have hpC : p ∈ C := by
      by_contra hp
      have := h z
      rw [convexIndicator_of_notMem hp, convexIndicator_of_mem hz, EReal.top_add_coe,
        zero_add, top_le_iff] at this
      exact EReal.coe_ne_top _ this
    refine ⟨hpC, fun y hy ↦ ?_⟩
    have := h y
    rw [convexIndicator_of_mem hpC, convexIndicator_of_mem hy, zero_add, zero_add,
      EReal.coe_le_coe_iff] at this
    nlinarith [norm_nonneg (p - x), norm_nonneg (y - x)]
  · rintro ⟨hpC, hmin⟩ y
    by_cases hy : y ∈ C
    · rw [convexIndicator_of_mem hpC, convexIndicator_of_mem hy, zero_add, zero_add,
        EReal.coe_le_coe_iff]
      have := hmin y hy
      have h0 := norm_nonneg (p - x)
      nlinarith
    · rw [convexIndicator_of_notMem hy, EReal.top_add_coe]
      exact le_top

/-- For a nonempty convex `C`, `p` is the nearest point of `C` to `x` iff `x - p ∈ N_C p`, the
variational characterization of the projection (Mathlib's `norm_eq_iInf_iff_real_inner_le_zero`
for complete convex sets). -/
theorem isProxAt_convexIndicator_iff_mem_normalCone {C : Set H} (hC : Convex ℝ C)
    (hne : C.Nonempty) : IsProxAt (convexIndicator C) x p ↔ x - p ∈ normalCone C p := by
  rw [isProxAt_iff_hasSubgradientAt (convexFun_convexIndicator_iff.2 hC)
    (isProper_convexIndicator_iff.2 hne), ← mem_subdifferential, subdifferential_convexIndicator]

/-- The proximal point of `γ f`, `γ > 0`, is characterized by `(x - p) / γ ∈ ∂f p`. -/
theorem isProxAt_const_mul_iff (hf : ConvexFun f) (hp : IsProper f) {γ : ℝ} (hγ : 0 < γ) :
    IsProxAt (fun y ↦ (γ : EReal) * f y) x p ↔ HasSubgradientAt f (γ⁻¹ • (x - p)) p := by
  rw [isProxAt_iff_hasSubgradientAt (hf.const_mul hγ.le) (hp.const_mul hγ), ← mem_subdifferential,
    mem_subdifferential_const_mul_iff hγ, mem_subdifferential]

end ConvexAnalysis
