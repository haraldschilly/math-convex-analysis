/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Conjugate

/-!
# The infimal convolution

The infimal convolution (epi-sum) `(f □ g) x = ⨅ y, f y + g (x - y)` of `f, g : E → EReal`, its
domain, its convexity, the infimal convolution of two indicators, and the conjugate formulas that
need no duality: `(f □ g)* = f* + g*` and `(f + g)* ≤ f* □ g*`. The equality
`(f + g)* = f* □ g*` under a qualification condition is in `ConvexAnalysis.ConjugateCalculus`,
and the Moreau envelope as an infimal convolution in `ConvexAnalysis.MoreauEnvelope`
(`ConvexAnalysis.moreauEnvelope_eq_infimalConvolution`).

## Main definitions

* `ConvexAnalysis.infimalConvolution f g`: the infimal convolution (epi-sum)
  `(f □ g) x = ⨅ y, f y + g (x - y)`.

## Main statements

* `ConvexAnalysis.effectiveDomain_infimalConvolution`: `dom (f □ g) = dom f + dom g` for
  functions that never take the value `⊥`; the inclusion `⊇` holds for all functions
  (`ConvexAnalysis.add_subset_effectiveDomain_infimalConvolution`).
* `ConvexAnalysis.ConvexFun.infimalConvolution`: the infimal convolution of convex functions is
  convex, by `ConvexAnalysis.ConvexFun.iInf_prodMk`: marginal functions of convex functions are
  convex [BC, Proposition 8.35][BC].
* `ConvexAnalysis.infimalConvolution_convexIndicator`: `ι_C □ ι_D = ι_{C + D}`.
* `ConvexAnalysis.fenchelConjugate_infimalConvolution`: `(f □ g)* = f* + g*`;
  `ConvexAnalysis.fenchelConjugate_infimalConvolution_of_ne_bot` for functions that never take the
  value `⊥`.
* `ConvexAnalysis.fenchelConjugate_add_le_infimalConvolution`: `(f + g)* ≤ f* □ g*`, and
  `ConvexAnalysis.fenchelConjugate_add_le_infimalConvolution_of_ne_bot`.

## Implementation notes

Sums are taken in `EReal`, with `⊥ + ⊤ = ⊥`. [BC] works with functions with values in
`]-∞, +∞]`; here most formulas assume instead that `dom f` and `dom g` are nonempty, which also
allows the value `⊥`, and the variants `_of_ne_bot` cover [BC]'s setting. Without such a
hypothesis `(f □ g)* = f* + g*` fails: for `f ≡ ⊤` and `g` with `g 0 = ⊥`, `f □ g ≡ ⊥` and
`(f □ g)* ≡ ⊤`, while `f* + g* = ⊥ + ⊤ = ⊥`. For the same reason `dom (f □ g) = dom f + dom g`
assumes that `f` and `g` never take the value `⊥`. Convexity needs no such hypothesis: if `f` or
`g` takes the value `⊥`, then `f □ g ≡ ⊥`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Proposition 8.35, Definition 12.1, Example 12.3,
  Propositions 12.6, 12.11 and 13.24.

## Tags

infimal convolution, epi-sum, Fenchel conjugate, indicator function, Minkowski sum
-/

@[expose] public section

open Set
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

section Marginal

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The **marginal function** `y ↦ inf_x Φ (x, y)` of a jointly convex `Φ` is convex, with no
further hypothesis. This is more general than [BC, Proposition 8.35][BC] (the infimum over the
second variable of a convex `Φ : H × K → ]-∞, +∞]`): here `Φ` may take the value `⊥`, the spaces
are real vector spaces, and the infimum is over the first variable. -/
theorem ConvexFun.iInf_prodMk {Φ : E × F → EReal} (hΦ : ConvexFun Φ) :
    ConvexFun fun y ↦ ⨅ x, Φ (x, y) := by
  rintro ⟨y, t⟩ hy ⟨y', t'⟩ hy' a b ha hb hab
  simp only [mem_epigraph, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hy hy' ⊢
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  rw [EReal.coe_lt_coe_iff] at hr
  set ε := r - (a * t + b * t')
  have hε : 0 < ε := sub_pos.2 hr
  obtain ⟨x, hx⟩ := iInf_lt_iff.1 (hy.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right t hε)))
  obtain ⟨x', hx'⟩ :=
    iInf_lt_iff.1 (hy'.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right t' hε)))
  have h := hΦ.apply_smul_add_smul_le hx.le hx'.le ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk] at h
  refine (iInf_le _ (a • x + b • x')).trans (h.trans ?_)
  rw [EReal.coe_le_coe_iff]
  have e : a * (t + ε) + b * (t' + ε) = r := by
    simp only [ε]
    linear_combination (r - (a * t + b * t')) * hab
  exact e.le

end Marginal

section Basic

variable {E : Type*}

/-- The **infimal convolution** (epi-sum) `(f □ g) x = ⨅ y, f y + g (x - y)`
[BC, Definition 12.1][BC]. -/
noncomputable def infimalConvolution [Sub E] (f g : E → EReal) (x : E) : EReal :=
  ⨅ y, f y + g (x - y)

/-- Every `y` gives an upper bound for the infimal convolution. -/
theorem infimalConvolution_le [Sub E] (f g : E → EReal) (x y : E) :
    infimalConvolution f g x ≤ f y + g (x - y) :=
  iInf_le (fun y ↦ f y + g (x - y)) y

variable [AddCommGroup E] {f g : E → EReal}

/-- The infimal convolution is commutative [BC, Proposition 12.6 (iii)][BC]. -/
theorem infimalConvolution_comm (f g : E → EReal) :
    infimalConvolution f g = infimalConvolution g f := by
  ext x
  simp only [infimalConvolution]
  rw [← (Equiv.subLeft x).iInf_comp (g := fun y ↦ g y + f (x - y))]
  refine iInf_congr fun y ↦ ?_
  simp [add_comm]

/-- If `a + b < ⊤` and `b ≠ ⊥`, then `a < ⊤`. -/
private theorem lt_top_of_add_lt_top_left {a b : EReal} (hb : b ≠ ⊥) (h : a + b < ⊤) : a < ⊤ :=
  lt_top_iff_ne_top.2 fun ha ↦ by simp [ha, EReal.top_add_of_ne_bot hb] at h

/-- If `a + b < ⊤` and `a ≠ ⊥`, then `b < ⊤`. -/
private theorem lt_top_of_add_lt_top_right {a b : EReal} (ha : a ≠ ⊥) (h : a + b < ⊤) : b < ⊤ :=
  lt_top_of_add_lt_top_left ha (add_comm a b ▸ h)

/-- `dom f + dom g ⊆ dom (f □ g)`, for all `f` and `g`. -/
theorem add_subset_effectiveDomain_infimalConvolution (f g : E → EReal) :
    effectiveDomain f + effectiveDomain g ⊆ effectiveDomain (infimalConvolution f g) := by
  rintro _ ⟨y, hy, z, hz, rfl⟩
  refine (infimalConvolution_le f g (y + z) y).trans_lt ?_
  rw [add_sub_cancel_left]
  exact EReal.add_lt_top hy.ne hz.ne

/-- The **domain of an infimal convolution**, `dom (f □ g) = dom f + dom g`, for functions that
never take the value `⊥`, the setting of [BC, Proposition 12.6 (ii)][BC]. -/
theorem effectiveDomain_infimalConvolution (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) :
    effectiveDomain (infimalConvolution f g) = effectiveDomain f + effectiveDomain g := by
  refine Subset.antisymm (fun x hx ↦ ?_) (add_subset_effectiveDomain_infimalConvolution f g)
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 (mem_effectiveDomain.1 hx)
  exact ⟨y, lt_top_of_add_lt_top_left (hg _) hy, x - y, lt_top_of_add_lt_top_right (hf _) hy,
    add_sub_cancel y x⟩

/-- The infimal convolution of two indicators is the indicator of the Minkowski sum,
`ι_C □ ι_D = ι_{C + D}` [BC, Example 12.3][BC], for all sets `C` and `D` (there nonempty). -/
theorem infimalConvolution_convexIndicator (C D : Set E) :
    infimalConvolution (convexIndicator C) (convexIndicator D) = convexIndicator (C + D) := by
  ext x
  by_cases hx : x ∈ C + D
  · obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [convexIndicator_of_mem (add_mem_add hy hz)]
    refine le_antisymm ((infimalConvolution_le _ _ _ y).trans ?_)
      (le_iInf fun w ↦ add_nonneg (convexIndicator_nonneg C w) (convexIndicator_nonneg D _))
    simp [convexIndicator_of_mem hy, convexIndicator_of_mem hz]
  · rw [convexIndicator_of_notMem hx]
    refine top_le_iff.1 (le_iInf fun y ↦ ?_)
    by_cases hy : y ∈ C
    · have hxy : x - y ∉ D := fun h ↦ hx ⟨y, hy, x - y, h, add_sub_cancel y x⟩
      rw [convexIndicator_of_notMem hxy, EReal.add_top_of_ne_bot (convexIndicator_ne_bot C y)]
    · rw [convexIndicator_of_notMem hy, EReal.top_add_of_ne_bot (convexIndicator_ne_bot D _)]

/-- If `f` takes the value `⊥` somewhere, then `f □ g ≡ ⊥`. -/
private theorem infimalConvolution_eq_bot_of_eq_bot {y : E} (hy : f y = ⊥) (x : E) :
    infimalConvolution f g x = ⊥ :=
  le_bot_iff.1 ((infimalConvolution_le f g x y).trans_eq (by rw [hy, EReal.bot_add]))

variable [Module ℝ E]

/-- The **infimal convolution of convex functions is convex** [BC, Proposition 12.11][BC], with no
further hypothesis: if `f` or `g` takes the value `⊥`, then `f □ g ≡ ⊥`. -/
theorem ConvexFun.infimalConvolution (hf : ConvexFun f) (hg : ConvexFun g) :
    ConvexFun (infimalConvolution f g) := by
  by_cases hfb : ∃ y, f y = ⊥
  · obtain ⟨y, hy⟩ := hfb
    have h : ConvexAnalysis.infimalConvolution f g = fun _ ↦ ⊥ :=
      funext (infimalConvolution_eq_bot_of_eq_bot hy)
    rw [h]
    exact convexFun_bot
  by_cases hgb : ∃ z, g z = ⊥
  · obtain ⟨z, hz⟩ := hgb
    have h : ConvexAnalysis.infimalConvolution f g = fun _ ↦ ⊥ := by
      rw [infimalConvolution_comm]
      exact funext (infimalConvolution_eq_bot_of_eq_bot hz)
    rw [h]
    exact convexFun_bot
  simp only [not_exists] at hfb hgb
  have hΦ : ConvexFun fun p : E × E ↦ f p.1 + g (p.2 - p.1) :=
    (hf.comp_linearMap (LinearMap.fst ℝ E E)).add_of_bot_lt_right
      (hg.comp_linearMap (LinearMap.snd ℝ E E - LinearMap.fst ℝ E E))
      fun p ↦ bot_lt_iff_ne_bot.2 (hgb _)
  exact hΦ.iInf_prodMk

end Basic

section Conjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}

/-- The EReal inequality behind the conjugate of a sum: from `p - a ≤ α` and `q - b ≤ β` with
`α, β > ⊥` follows `(p + q) - (a + b) ≤ α + β`. -/
private theorem coe_add_sub_add_le {p q : ℝ} {a b α β : EReal} (hα : α ≠ ⊥) (hβ : β ≠ ⊥)
    (h1 : (p : EReal) - a ≤ α) (h2 : (q : EReal) - b ≤ β) :
    ((p + q : ℝ) : EReal) - (a + b) ≤ α + β := by
  induction α using EReal.rec with
  | bot => exact absurd rfl hα
  | top =>
    rw [EReal.top_add_of_ne_bot hβ]
    exact le_top
  | coe α =>
    induction β using EReal.rec with
    | bot => exact absurd rfl hβ
    | top =>
      rw [EReal.coe_add_top]
      exact le_top
    | coe β =>
      rw [ereal_sub_le_comm, ← EReal.coe_sub] at h1 h2
      rw [ereal_sub_le_comm, ← EReal.coe_add, ← EReal.coe_sub]
      calc ((p + q - (α + β) : ℝ) : EReal) = ((p - α : ℝ) : EReal) + ((q - β : ℝ) : EReal) := by
            rw [← EReal.coe_add]
            congr 1
            ring
        _ ≤ a + b := add_le_add h1 h2

/-- `f* + g* ≤ (f □ g)*`, for every `f` and `g`. -/
theorem le_fenchelConjugate_infimalConvolution (f g : H → EReal) (u : H) :
    fenchelConjugate f u + fenchelConjugate g u ≤ fenchelConjugate (infimalConvolution f g) u := by
  refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
  obtain ⟨y, hy⟩ := lt_iSup_iff.1 ha
  obtain ⟨z, hz⟩ := lt_iSup_iff.1 hb
  refine le_trans ?_ (inner_sub_le_fenchelConjugate (infimalConvolution f g) (y + z) u)
  have hle : infimalConvolution f g (y + z) ≤ f y + g z := by
    simpa using infimalConvolution_le f g (y + z) y
  refine le_trans ?_ (EReal.sub_le_sub le_rfl hle)
  generalize f y = p at hy ⊢
  generalize g z = q at hz ⊢
  induction p using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.coe_sub_bot]
    exact le_top
  | top => exact absurd hy (by simp [EReal.sub_top])
  | coe r =>
    induction q using EReal.rec with
    | bot =>
      rw [EReal.add_bot, EReal.coe_sub_bot]
      exact le_top
    | top => exact absurd hz (by simp [EReal.sub_top])
    | coe s =>
      rw [← EReal.coe_sub] at hy hz
      rw [← EReal.coe_add, ← EReal.coe_sub]
      calc a + b ≤ ((⟪y, u⟫_ℝ - r : ℝ) : EReal) + ((⟪z, u⟫_ℝ - s : ℝ) : EReal) :=
            add_le_add hy.le hz.le
        _ = ((⟪y + z, u⟫_ℝ - (r + s) : ℝ) : EReal) := by
            rw [← EReal.coe_add, inner_add_left]
            congr 1
            ring

/-- `(f □ g)* ≤ f* + g*` if `dom f` and `dom g` are nonempty. -/
theorem fenchelConjugate_infimalConvolution_le (hf : (effectiveDomain f).Nonempty)
    (hg : (effectiveDomain g).Nonempty) (u : H) :
    fenchelConjugate (infimalConvolution f g) u ≤ fenchelConjugate f u + fenchelConjugate g u := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine fenchelConjugate_le_iff.2 fun x ↦ ?_
  rw [ereal_sub_le_comm]
  refine le_iInf fun y ↦ ?_
  rw [← ereal_sub_le_comm]
  have e : ⟪x, u⟫_ℝ = ⟪y, u⟫_ℝ + ⟪x - y, u⟫_ℝ := by
    rw [inner_sub_left]
    ring
  rw [e]
  exact coe_add_sub_add_le (bot_lt_fenchelConjugate ha u).ne' (bot_lt_fenchelConjugate hb u).ne'
    (inner_sub_le_fenchelConjugate f y u) (inner_sub_le_fenchelConjugate g (x - y) u)

/-- **Conjugate of an infimal convolution**: `(f □ g)* = f* + g*` if `dom f` and `dom g` are
nonempty, [BC, Proposition 13.24 (i)][BC] (there for all functions with values in `]-∞, +∞]`, see
`ConvexAnalysis.fenchelConjugate_infimalConvolution_of_ne_bot`; here `f` and `g` may take the
value `⊥`). -/
theorem fenchelConjugate_infimalConvolution (hf : (effectiveDomain f).Nonempty)
    (hg : (effectiveDomain g).Nonempty) :
    fenchelConjugate (infimalConvolution f g) = fenchelConjugate f + fenchelConjugate g := by
  ext u
  exact le_antisymm (fenchelConjugate_infimalConvolution_le hf hg u)
    (le_fenchelConjugate_infimalConvolution f g u)

/-- A function with empty domain is `⊤`, so its conjugate is `⊥`. -/
private theorem fenchelConjugate_eq_bot_of_not_nonempty {φ : H → EReal}
    (h : ¬(effectiveDomain φ).Nonempty) : fenchelConjugate φ = ⊥ := by
  have hφ : φ = ⊤ := funext fun x ↦ not_lt_top_iff.1 fun hx ↦ h ⟨x, hx⟩
  rw [hφ, fenchelConjugate_top]

/-- **Conjugate of an infimal convolution** for functions that never take the value `⊥`, the
setting of [BC, Proposition 13.24 (i)][BC]: `(f □ g)* = f* + g*`. -/
theorem fenchelConjugate_infimalConvolution_of_ne_bot (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) :
    fenchelConjugate (infimalConvolution f g) = fenchelConjugate f + fenchelConjugate g := by
  by_cases h : (effectiveDomain f).Nonempty ∧ (effectiveDomain g).Nonempty
  · exact fenchelConjugate_infimalConvolution h.1 h.2
  -- `f ≡ ⊤` or `g ≡ ⊤`, so `f □ g ≡ ⊤` and both sides are `⊥`
  have hdom : ¬(effectiveDomain (infimalConvolution f g)).Nonempty := by
    rwa [effectiveDomain_infimalConvolution hf hg, Set.add_nonempty]
  ext u
  rw [fenchelConjugate_eq_bot_of_not_nonempty hdom]
  rcases not_and_or.1 h with h' | h' <;> simp [fenchelConjugate_eq_bot_of_not_nonempty h']

/-- `(f + g)* (v + w) ≤ f* v + g* w` if `f* v` and `g* w` are greater than `⊥`. -/
theorem fenchelConjugate_add_le {v w : H} (hv : fenchelConjugate f v ≠ ⊥)
    (hw : fenchelConjugate g w ≠ ⊥) :
    fenchelConjugate (f + g) (v + w) ≤ fenchelConjugate f v + fenchelConjugate g w := by
  refine fenchelConjugate_le_iff.2 fun x ↦ ?_
  rw [Pi.add_apply, inner_add_right]
  exact coe_add_sub_add_le hv hw (inner_sub_le_fenchelConjugate f x v)
    (inner_sub_le_fenchelConjugate g x w)

/-- `(f + g)* ≤ f* □ g*` if `dom f` and `dom g` are nonempty, [BC, Proposition 13.24 (ii)][BC]
(there for proper `f` and `g`). -/
theorem fenchelConjugate_add_le_infimalConvolution (hf : (effectiveDomain f).Nonempty)
    (hg : (effectiveDomain g).Nonempty) (u : H) :
    fenchelConjugate (f + g) u ≤
      infimalConvolution (fenchelConjugate f) (fenchelConjugate g) u := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine le_iInf fun w ↦ ?_
  have h := fenchelConjugate_add_le (f := f) (g := g) (v := w) (w := u - w)
    (bot_lt_fenchelConjugate ha w).ne' (bot_lt_fenchelConjugate hb (u - w)).ne'
  rwa [add_sub_cancel] at h

/-- `(f + g)* ≤ f* □ g*` for functions that never take the value `⊥`, the setting of
[BC, Proposition 13.24 (ii)][BC] without properness: if `dom f` or `dom g` is empty, then
`f + g ≡ ⊤` and `(f + g)* ≡ ⊥`. -/
theorem fenchelConjugate_add_le_infimalConvolution_of_ne_bot (hf : ∀ x, f x ≠ ⊥)
    (hg : ∀ x, g x ≠ ⊥) (u : H) :
    fenchelConjugate (f + g) u ≤
      infimalConvolution (fenchelConjugate f) (fenchelConjugate g) u := by
  by_cases h : (effectiveDomain f).Nonempty ∧ (effectiveDomain g).Nonempty
  · exact fenchelConjugate_add_le_infimalConvolution h.1 h.2 u
  have hdom : ¬(effectiveDomain (f + g)).Nonempty := by
    rintro ⟨x, hx⟩
    exact h ⟨⟨x, lt_top_of_add_lt_top_left (hg x) hx⟩, ⟨x, lt_top_of_add_lt_top_right (hf x) hx⟩⟩
  rw [fenchelConjugate_eq_bot_of_not_nonempty hdom]
  exact bot_le

end Conjugate

end ConvexAnalysis
