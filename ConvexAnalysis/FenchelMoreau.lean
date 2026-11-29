/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.Conjugate
public import ConvexAnalysis.SubgradientExistence

/-!
# The Fenchel–Moreau theorem

## Main results

* `ConvexAnalysis.exists_affine_minorant_of_lt`: a proper lower semicontinuous convex
  `f : H → EReal` is the supremum of its continuous affine minorants: below every point `(x, t)`
  with `t < f x` passes an affine minorant `⟪·, u⟫ - c` with `t < ⟪x, u⟫ - c` (complete `H`).
* `ConvexAnalysis.fenchelConjugate_fenchelConjugate_eq`: the **Fenchel–Moreau theorem**,
  `f** = f` for proper lower semicontinuous convex `f`.
* `ConvexAnalysis.fenchelConjugate_fenchelConjugate_eq_iff`: `f** = f` iff `f` is convex, lower
  semicontinuous, and proper or `≡ ⊤` or `≡ ⊥`.
* `ConvexAnalysis.hasSubgradientAt_fenchelConjugate_iff`: `x ∈ ∂f* u ↔ u ∈ ∂f x`, that is,
  `∂f* = (∂f)⁻¹`, for proper lower semicontinuous convex `f`.
* `ConvexAnalysis.IsProper.isProper_fenchelConjugate`: the conjugate of a proper lower
  semicontinuous convex function is proper.
* `ConvexAnalysis.mem_iff_forall_inner_le_supportFunction`: a closed convex set is the
  intersection of the half-spaces `⟪·, u⟫ ≤ σ_C u`.

## Implementation notes

The epigraph of `f` is closed and convex in `H × ℝ`, so Hahn–Banach separates a point `(x, t)`
below it by a functional `(y, s) ↦ ⟪y, v⟫ + s α` with `α ≤ 0`. If `α < 0`, the separating
hyperplane is the graph of an affine minorant. If `α = 0` the hyperplane is vertical: then
`⟪·, v⟫ < σ` on `dom f` and `⟪x, v⟫ > σ`, and adding a large multiple of `⟪·, v⟫ - σ` to some
affine minorant (which exists by the first case, at a point of the domain) gives one above `t`
at `x`.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 13 and 16.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 12.
-/

public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → EReal}

/-- Separation of a point below the epigraph of a lower semicontinuous convex function with
nonempty domain: a functional `(y, s) ↦ ⟪y, v⟫ + s α` with `α ≤ 0` that is `< σ` on the epigraph
and `> σ` at the point. -/
private theorem exists_separation_of_lt (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hdom : (effectiveDomain f).Nonempty) {x : H} {t : ℝ} (ht : (t : EReal) < f x) :
    ∃ v : H, ∃ α σ : ℝ, α ≤ 0 ∧ (∀ y (s : ℝ), f y ≤ s → ⟪y, v⟫_ℝ + s * α < σ) ∧
      σ < ⟪x, v⟫_ℝ + t * α := by
  have hcl : IsClosed (epigraph f) :=
    ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph.1 hlsc
  have hnot : ((x, t) : H × ℝ) ∉ epigraph f := fun h ↦ (not_le.2 ht) h
  obtain ⟨φ, σ, hφ, hσ⟩ := geometric_hahn_banach_closed_point hf hcl hnot
  set v := (InnerProductSpace.toDual ℝ H).symm (φ.comp (ContinuousLinearMap.inl ℝ H ℝ))
  have hsplit : ∀ y s, φ (y, s) = ⟪y, v⟫_ℝ + s * φ ((0 : H), (1 : ℝ)) := by
    intro y s
    rw [strongDual_prod_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hφ' : ∀ y (s : ℝ), f y ≤ s → ⟪y, v⟫_ℝ + s * φ ((0 : H), (1 : ℝ)) < σ :=
    fun y s hs ↦ hsplit y s ▸ hφ (y, s) hs
  refine ⟨v, _, σ, ?_, hφ', hsplit x t ▸ hσ⟩
  -- the epigraph is unbounded above, so `α ≤ 0`
  by_contra hα
  rw [not_le] at hα
  obtain ⟨y₀, hy₀⟩ := hdom
  obtain ⟨s₀, hs₀⟩ := mem_effectiveDomain_iff_exists_le.1 hy₀
  set α := φ ((0 : H), (1 : ℝ))
  set D := σ - ⟪y₀, v⟫_ℝ - s₀ * α
  have hl0 : 0 ≤ |D| / α + 1 := by positivity
  have h := hφ' y₀ (s₀ + (|D| / α + 1))
    (hs₀.trans (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right hl0)))
  have e : (s₀ + (|D| / α + 1)) * α = s₀ * α + |D| + α := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hα.ne', one_mul]
    ring
  rw [e] at h
  linarith [le_abs_self D]

omit [CompleteSpace H] in
/-- An affine minorant from a non-vertical separating functional. -/
private theorem affine_minorant_of_separation (hp : IsProper f) {v : H} {α σ : ℝ} (hα : α < 0)
    (hφ : ∀ y (s : ℝ), f y ≤ s → ⟪y, v⟫_ℝ + s * α < σ) (y : H) :
    (((⟪y, (-α)⁻¹ • v⟫_ℝ - (-α)⁻¹ * σ) : ℝ) : EReal) ≤ f y := by
  rcases eq_or_ne (f y) ⊤ with hy | hy
  · rw [hy]
    exact le_top
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f y = r := ⟨(f y).toReal, (EReal.coe_toReal hy (hp.ne_bot y)).symm⟩
  have h := hφ y r hr.le
  rw [hr, EReal.coe_le_coe_iff, real_inner_smul_right, ← mul_sub, inv_mul_le_iff₀ (neg_pos.2 hα)]
  linarith

/-- A proper lower semicontinuous convex function has a continuous affine minorant
[BC, Chapter 9]. -/
theorem exists_affine_minorant (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) : ∃ u : H, ∃ c : ℝ, ∀ y, ((⟪y, u⟫_ℝ - c : ℝ) : EReal) ≤ f y := by
  obtain ⟨x₀, hx₀⟩ := hp.nonempty_effectiveDomain
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r :=
    ⟨(f x₀).toReal, (EReal.coe_toReal hx₀.ne (hp.ne_bot x₀)).symm⟩
  obtain ⟨v, α, σ, hα, hφ, hσ⟩ := exists_separation_of_lt hf hlsc ⟨x₀, hx₀⟩
    (x := x₀) (t := r - 1) (by rw [hr, EReal.coe_lt_coe_iff]; linarith)
  rcases hα.lt_or_eq with hα | rfl
  · exact ⟨_, _, affine_minorant_of_separation hp hα hφ⟩
  · -- a vertical hyperplane cannot separate `(x₀, r - 1)` from `(x₀, r)`
    have h := hφ x₀ r hr.le
    simp only [mul_zero, add_zero] at h hσ
    exact absurd (h.trans hσ) (lt_irrefl _)

/-- A proper lower semicontinuous convex function is the supremum of its continuous affine
minorants: if `t < f x`, there is an affine minorant `⟪·, u⟫ - c` of `f` with
`t < ⟪x, u⟫ - c` [BC, Chapter 9]. -/
theorem exists_affine_minorant_of_lt (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) {x : H} {t : ℝ} (ht : (t : EReal) < f x) :
    ∃ u : H, ∃ c : ℝ, (∀ y, ((⟪y, u⟫_ℝ - c : ℝ) : EReal) ≤ f y) ∧ t < ⟪x, u⟫_ℝ - c := by
  obtain ⟨v, α, σ, hα, hφ, hσ⟩ := exists_separation_of_lt hf hlsc hp.nonempty_effectiveDomain ht
  rcases hα.lt_or_eq with hα | rfl
  · refine ⟨_, _, affine_minorant_of_separation hp hα hφ, ?_⟩
    rw [real_inner_smul_right, ← mul_sub, lt_inv_mul_iff₀ (neg_pos.2 hα)]
    linarith
  -- a vertical hyperplane: tilt an affine minorant by a large multiple of `⟪·, v⟫ - σ`
  simp only [mul_zero, add_zero] at hφ hσ
  obtain ⟨u₀, c₀, h₀⟩ := exists_affine_minorant hf hlsc hp
  set a := ⟪x, u₀⟫_ℝ - c₀
  set lam := (|t - a| + 1) / (⟪x, v⟫_ℝ - σ)
  have hgap : 0 < ⟪x, v⟫_ℝ - σ := by linarith
  have hlam : 0 ≤ lam := by positivity
  refine ⟨u₀ + lam • v, c₀ + lam * σ, fun y ↦ ?_, ?_⟩
  · rcases eq_or_ne (f y) ⊤ with hy | hy
    · rw [hy]
      exact le_top
    obtain ⟨s, hs⟩ := mem_effectiveDomain_iff_exists_le.1 (lt_top_iff_ne_top.2 hy)
    have hyv := hφ y s hs
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (h₀ y)
    rw [inner_add_right, real_inner_smul_right]
    nlinarith
  · rw [inner_add_right, real_inner_smul_right]
    have e : lam * (⟪x, v⟫_ℝ - σ) = |t - a| + 1 := div_mul_cancel₀ _ hgap.ne'
    have e' : ⟪x, u₀⟫_ℝ + lam * ⟪x, v⟫_ℝ - (c₀ + lam * σ) = a + lam * (⟪x, v⟫_ℝ - σ) := by
      simp only [a]
      ring
    rw [e', e]
    linarith [le_abs_self (t - a)]

/-- **Fenchel–Moreau theorem** [BC, Chapter 13], [R, Section 12]: a proper lower semicontinuous
convex function equals its biconjugate. -/
theorem fenchelConjugate_fenchelConjugate_eq (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) : fenchelConjugate (fenchelConjugate f) = f := by
  ext x
  refine le_antisymm (fenchelConjugate_fenchelConjugate_le f x) (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨t, hct, htf⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨u, d, hmin, htd⟩ := exists_affine_minorant_of_lt hf hlsc hp htf
  have hfu : fenchelConjugate f u ≤ d :=
    fenchelConjugate_le_iff'.2 fun y ↦ by
      rw [← EReal.coe_sub]
      exact hmin y
  calc c < t := hct
    _ < ((⟪x, u⟫_ℝ - d : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 htd
    _ = ((⟪u, x⟫_ℝ : ℝ) : EReal) - d := by rw [EReal.coe_sub, real_inner_comm]
    _ ≤ ((⟪u, x⟫_ℝ : ℝ) : EReal) - fenchelConjugate f u := EReal.sub_le_sub le_rfl hfu
    _ ≤ fenchelConjugate (fenchelConjugate f) x := inner_sub_le_fenchelConjugate _ u x

/-- `f** = f` iff `f` is convex, lower semicontinuous, and proper or identically `⊤` or `⊥`. -/
theorem fenchelConjugate_fenchelConjugate_eq_iff :
    fenchelConjugate (fenchelConjugate f) = f ↔
      ConvexFun f ∧ LowerSemicontinuous f ∧ (IsProper f ∨ f = ⊤ ∨ f = ⊥) := by
  constructor
  · intro h
    refine ⟨h ▸ convexFun_fenchelConjugate _, h ▸ lowerSemicontinuous_fenchelConjugate _, ?_⟩
    by_cases hbot : ∃ x, f x = ⊥
    · obtain ⟨x, hx⟩ := hbot
      have h1 : fenchelConjugate f = ⊤ := funext (fenchelConjugate_eq_top_of_eq_bot hx)
      rw [h1, fenchelConjugate_top] at h
      exact .inr (.inr h.symm)
    · push Not at hbot
      by_cases hdom : (effectiveDomain f).Nonempty
      · exact .inl ⟨fun x ↦ bot_lt_iff_ne_bot.2 (hbot x), hdom⟩
      · refine .inr (.inl (funext fun x ↦ ?_))
        by_contra hx
        exact hdom ⟨x, lt_top_iff_ne_top.2 hx⟩
  · rintro ⟨hf, hlsc, hp | rfl | rfl⟩
    · exact fenchelConjugate_fenchelConjugate_eq hf hlsc hp
    · simp
    · simp

/-- `∂f* = (∂f)⁻¹` for a proper lower semicontinuous convex `f` [BC, Chapter 16]:
`x ∈ ∂f* u ↔ u ∈ ∂f x`. -/
theorem hasSubgradientAt_fenchelConjugate_iff (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) {u x : H} :
    HasSubgradientAt (fenchelConjugate f) x u ↔ HasSubgradientAt f u x :=
  ⟨fun h ↦ h.of_hasSubgradientAt_fenchelConjugate
    (by rw [fenchelConjugate_fenchelConjugate_eq hf hlsc hp]),
    fun h ↦ h.hasSubgradientAt_fenchelConjugate⟩

/-- The conjugate of a proper lower semicontinuous convex function is proper. -/
theorem IsProper.isProper_fenchelConjugate (hp : IsProper f) (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) : IsProper (fenchelConjugate f) :=
  isProper_fenchelConjugate_iff.2 ⟨hp.nonempty_effectiveDomain, exists_affine_minorant hf hlsc hp⟩

/-- **Fenchel–Moreau for real valued functions**: a lower semicontinuous convex `f : H → ℝ` equals
its biconjugate. -/
theorem fenchelConjugate_fenchelConjugate_coe {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) :
    fenchelConjugate (fenchelConjugate fun x ↦ (f x : EReal)) = fun x ↦ (f x : EReal) :=
  fenchelConjugate_fenchelConjugate_eq (convexFun_coe_iff.2 hf)
    (continuous_coe_real_ereal.comp_lowerSemicontinuous hlsc EReal.coe_strictMono.monotone)
    ⟨fun _ ↦ EReal.bot_lt_coe _, ⟨0, EReal.coe_lt_top _⟩⟩

/-- A closed convex set is the intersection of the half-spaces `{x | ⟪x, u⟫ ≤ σ_C u}`
[BC, Chapter 7]. -/
theorem mem_iff_forall_inner_le_supportFunction {C : Set H} (hC : Convex ℝ C)
    (hcl : IsClosed C) {x : H} :
    x ∈ C ↔ ∀ u, ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ supportFunction C u := by
  refine ⟨fun hx u ↦ inner_le_supportFunction hx u, fun h ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · have h0 := h 0
    simp at h0
  have hι := fenchelConjugate_fenchelConjugate_eq (convexFun_convexIndicator_iff.2 hC)
    (lowerSemicontinuous_convexIndicator_iff.2 hcl) (isProper_convexIndicator_iff.2 hne)
  rw [fenchelConjugate_convexIndicator] at hι
  have hle : convexIndicator C x ≤ 0 := by
    rw [← hι]
    refine iSup_le fun u ↦ ?_
    rw [EReal.sub_nonpos, real_inner_comm]
    exact h u
  by_contra hx
  rw [convexIndicator_of_notMem hx] at hle
  exact absurd hle (by simp)

end ConvexAnalysis
