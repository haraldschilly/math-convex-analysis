/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Ekeland
public import ConvexAnalysis.FenchelMoreau
public import ConvexAnalysis.SumRule

/-!
# ε-subgradients and the Brøndsted–Rockafellar theorem

## Main definitions

* `ConvexAnalysis.HasEpsSubgradientAt ε f u x`: `f x` is finite and
  `f x + ⟪y - x, u⟫ - ε ≤ f y` for every `y`.
* `ConvexAnalysis.epsSubdifferential ε f x`: the set of `ε`-subgradients of `f` at `x`, `∂_ε f(x)`
  in the literature.

## Main results

* `ConvexAnalysis.HasEpsSubgradientAt.nonneg`, `ConvexAnalysis.HasEpsSubgradientAt.isProper`: a
  function with an `ε`-subgradient is proper, and `ε ≥ 0`.
* `ConvexAnalysis.epsSubdifferential_zero`: `∂_0 f x = ∂f x`;
  `ConvexAnalysis.monotone_epsSubdifferential`: `∂_ε f x` grows with `ε`;
  `ConvexAnalysis.iInter_epsSubdifferential`: `∂f x = ⋂ ε > 0, ∂_ε f x`.
* `ConvexAnalysis.zero_mem_epsSubdifferential_iff`: `0 ∈ ∂_ε f x` iff `x` minimizes `f` up to
  `ε`; `ConvexAnalysis.HasEpsSubgradientAt.add`: `∂_ε f x + ∂_δ g x ⊆ ∂_(ε + δ) (f + g) x`.
* `ConvexAnalysis.convex_epsSubdifferential`, `ConvexAnalysis.isClosed_epsSubdifferential`.
* `ConvexAnalysis.hasEpsSubgradientAt_iff_add_fenchelConjugate_le`: `u ∈ ∂_ε f x` iff
  `f x + f* u ≤ ⟪x, u⟫ + ε`, if `f x > ⊥` and `dom f ≠ ∅`.
* `ConvexAnalysis.forall_nonempty_epsSubdifferential_iff`: for finite `f x`, `∂_ε f x ≠ ∅` for
  all `ε > 0` iff `f** x = f x`; `ConvexAnalysis.ConvexFun.nonempty_epsSubdifferential`: this holds
  at every point where a lower semicontinuous convex `f` is finite. Such an `f` never takes the
  value `⊥` (`ConvexAnalysis.ConvexFun.ne_bot_of_lowerSemicontinuous`): a lower semicontinuous
  convex function with a value `⊥` is `⊥` on its whole domain
  (`ConvexAnalysis.ConvexFun.eq_bot_of_lowerSemicontinuous`).
* `ConvexAnalysis.ConvexFun.hasEpsSubgradientAt_fenchelConjugate_iff`: `x ∈ ∂_ε f* u` iff
  `u ∈ ∂_ε f x`, for lower semicontinuous convex `f` that never takes the value `⊥`.
* `ConvexAnalysis.HasEpsSubgradientAt.exists_mem_subdifferential_norm_sub_le`: the
  **Brøndsted–Rockafellar theorem**. For a lower semicontinuous convex `f` on a Hilbert space,
  `u₀ ∈ ∂_ε f x₀` and `μ > 0`, some `u ∈ ∂f x` has `‖x - x₀‖ ≤ ε / μ` and `‖u - u₀‖ ≤ μ`;
  `ConvexAnalysis.HasEpsSubgradientAt.exists_mem_subdifferential_norm_sub_le_sqrt` with
  `μ = √ε`, and `ConvexAnalysis.HasEpsSubgradientAt.exists_mem_subdifferential_abs_toReal_sub_le`
  with `|f x - f x₀| ≤ ε + (ε / μ) ‖u₀‖`.
* `ConvexAnalysis.ConvexFun.effectiveDomain_subset_closure_setOf_nonempty_subdifferential`: the
  domain of `∂f` is dense in the domain of `f`;
  `ConvexAnalysis.ConvexFun.effectiveDomain_fenchelConjugate_subset_closure_iUnion_subdifferential`:
  the range of `∂f` is dense in the domain of `f*`.

## Implementation notes

`HasEpsSubgradientAt` is a structure that records that `f x` is finite, like `HasSubgradientAt`,
so `∂_ε f x = ∅` whenever `f x = ±∞`, as in [BC, Chapter 16] for proper `f`, and `∂_0 f = ∂f`.
Without this condition every `u` would be an `ε`-subgradient at a point where `f x = ⊥`, and at
every point of `f ≡ ⊤`. The difference `⟪y - x, u⟫ - ε` is taken in `ℝ`.

The tolerance `ε` is a real number, not an `ℝ≥0`, like the other constants of the library: the
statements need no coercions (`ε / μ`, `√ε`, Ekeland's principle), and nothing is lost, since
`∂_ε f x = ∅` for `ε < 0` and every `ε`-subgradient forces `ε ≥ 0`
(`HasEpsSubgradientAt.nonneg`). So the Brøndsted–Rockafellar theorem has no hypothesis on `ε`,
and none on properness. The argument order `HasEpsSubgradientAt ε f u x` and
`epsSubdifferential ε f x` follows the notation `∂_ε f(x)`, as in Mathlib's `LipschitzWith K f`.

The Brøndsted–Rockafellar theorem is proved by Ekeland's principle
(`exists_dist_le_forall_lt_add_mul_dist`) for `f - ⟪·, u₀⟫`, which `x₀` minimizes up to `ε`,
with radius `ε / μ`. The point `x` it gives minimizes `f + μ ‖· - x‖ - ⟪·, u₀⟫`, and the sum rule
with the continuous summand (`subdifferential_add_of_continuousAt_right`) writes `0` as `u + z`
with `u ∈ ∂f x` and `‖z + u₀‖ ≤ μ`.

Mathlib has no `ε`-subdifferential and no Brøndsted–Rockafellar theorem, and no open pull request
for them (checked on 2026-11-30). optlib has neither. ReasBook defines approximate subgradients
for Rockafellar's book [R, Section 23] on `Fin n → ℝ`, with dual vectors, `ε : ℝ≥0` and convexity
of `f` as part of the definition; it has no Brøndsted–Rockafellar theorem. Nothing is adapted from
either library.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapter 16.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 23.
* A. Brøndsted, R. T. Rockafellar, *On the subdifferentiability of convex functions*, Proc. Amer.
  Math. Soc. 16 (1965).
* I. Ekeland, *On the variational principle*, J. Math. Anal. Appl. 47 (1974).
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section Bot

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {f : E → EReal}

/-- A lower semicontinuous convex function that takes the value `⊥` somewhere is `⊥` on its whole
domain: convexity spreads `⊥` along the segment `[y, z)` from a point `y` with `f y = ⊥` to a
point `z` of the domain (`ConvexFun.apply_smul_add_smul_eq_bot`), and lower semicontinuity at `z`
gives `f z = ⊥` [BC, Chapter 9]. -/
theorem ConvexFun.eq_bot_of_lowerSemicontinuous (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    {y z : E} (hy : f y = ⊥) (hz : z ∈ effectiveDomain f) : f z = ⊥ := by
  have hc : Tendsto (fun t : ℝ ↦ (1 - t) • y + t • z) (𝓝[<] 1) (𝓝 z) := by
    have h : ContinuousAt (fun t : ℝ ↦ (1 - t) • y + t • z) 1 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hbot : ∀ᶠ t in 𝓝[<] (1 : ℝ), f ((1 - t) • y + t • z) = ⊥ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact hf.apply_smul_add_smul_eq_bot hy hz (sub_pos.2 ht.2) ht.1.le (sub_add_cancel 1 t)
  by_contra hne
  obtain ⟨t, ht1, ht2⟩ :=
    ((hc.eventually (hlsc z ⊥ (bot_lt_iff_ne_bot.2 hne))).and hbot).exists
  rw [ht2] at ht1
  exact lt_irrefl _ ht1

/-- A lower semicontinuous convex function with one finite value never takes the value `⊥`
(`ConvexFun.eq_bot_of_lowerSemicontinuous`). -/
theorem ConvexFun.ne_bot_of_lowerSemicontinuous (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    {x : E} {r : ℝ} (hx : f x = r) (y : E) : f y ≠ ⊥ := fun hy ↦ by
  have h := hf.eq_bot_of_lowerSemicontinuous hlsc hy (z := x)
    (by rw [ConvexAnalysis.mem_effectiveDomain, hx]; exact EReal.coe_lt_top r)
  rw [hx] at h
  exact EReal.coe_ne_bot r h

/-- A lower semicontinuous convex function with one finite value is proper. -/
theorem ConvexFun.isProper_of_lowerSemicontinuous (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {x : E} {r : ℝ} (hx : f x = r) : IsProper f :=
  ⟨fun y ↦ bot_lt_iff_ne_bot.2 (hf.ne_bot_of_lowerSemicontinuous hlsc hx y), x,
    by rw [ConvexAnalysis.mem_effectiveDomain, hx]; exact EReal.coe_lt_top r⟩

end Bot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `u` is an `ε`-subgradient of `f` at `x`: the value `f x` is finite and the affine function
`y ↦ f x + ⟪y - x, u⟫ - ε` lies below `f`. -/
@[mk_iff]
structure HasEpsSubgradientAt (ε : ℝ) (f : H → EReal) (u x : H) : Prop where
  /-- The value at the base point is less than `⊤`. -/
  mem_effectiveDomain : x ∈ effectiveDomain f
  /-- The value at the base point is greater than `⊥`. -/
  bot_lt : ⊥ < f x
  /-- The affine minorant, lowered by `ε`. -/
  le : ∀ y, f x + ((⟪y - x, u⟫_ℝ - ε : ℝ) : EReal) ≤ f y

/-- The `ε`-subdifferential `∂_ε f x`: the set of `ε`-subgradients of `f` at `x`. -/
def epsSubdifferential (ε : ℝ) (f : H → EReal) (x : H) : Set H := {u | HasEpsSubgradientAt ε f u x}

variable {f g : H → EReal} {ε δ : ℝ} {u v x y : H}

@[simp]
theorem mem_epsSubdifferential :
    u ∈ epsSubdifferential ε f x ↔ HasEpsSubgradientAt ε f u x :=
  Iff.rfl

/-- At a point with an `ε`-subgradient, the value of `f` is a real number. -/
theorem HasEpsSubgradientAt.exists_coe (h : HasEpsSubgradientAt ε f u x) : ∃ r : ℝ, f x = r :=
  ⟨(f x).toReal, (EReal.coe_toReal h.mem_effectiveDomain.ne h.bot_lt.ne').symm⟩

/-- The `ε`-subgradient inequality when `f x` is the real number `r`. -/
theorem hasEpsSubgradientAt_iff_of_eq_coe {r : ℝ} (hr : f x = r) :
    HasEpsSubgradientAt ε f u x ↔ ∀ y, ((r + ⟪y - x, u⟫_ℝ - ε : ℝ) : EReal) ≤ f y := by
  have e : ∀ y, f x + ((⟪y - x, u⟫_ℝ - ε : ℝ) : EReal) = ((r + ⟪y - x, u⟫_ℝ - ε : ℝ) : EReal) :=
    fun y ↦ by rw [hr, ← EReal.coe_add, add_sub_assoc]
  refine ⟨fun h y ↦ e y ▸ h.le y, fun h ↦ ⟨by simp [hr], by simp [hr], fun y ↦ (e y).symm ▸ h y⟩⟩

/-- `ε`-subgradients of a real valued function. -/
@[simp]
theorem hasEpsSubgradientAt_coe_iff {f : H → ℝ} :
    HasEpsSubgradientAt ε (fun y ↦ (f y : EReal)) u x ↔
      ∀ y, f x + ⟪y - x, u⟫_ℝ - ε ≤ f y := by
  refine (hasEpsSubgradientAt_iff_of_eq_coe (f := fun y ↦ (f y : EReal)) rfl).trans ?_
  exact forall_congr' fun y ↦ EReal.coe_le_coe_iff

/-- An `ε`-subgradient exists only for `ε ≥ 0`. -/
theorem HasEpsSubgradientAt.nonneg (h : HasEpsSubgradientAt ε f u x) : 0 ≤ ε := by
  obtain ⟨r, hr⟩ := h.exists_coe
  have := (hasEpsSubgradientAt_iff_of_eq_coe hr).1 h x
  rw [hr, sub_self, inner_zero_left, EReal.coe_le_coe_iff] at this
  linarith

/-- `∂_ε f x = ∅` for `ε < 0`. -/
theorem epsSubdifferential_eq_empty_of_neg (hε : ε < 0) : epsSubdifferential ε f x = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ h ↦ h.nonneg.not_gt hε

/-- A function with an `ε`-subgradient somewhere is proper. -/
theorem HasEpsSubgradientAt.isProper (h : HasEpsSubgradientAt ε f u x) : IsProper f := by
  obtain ⟨r, hr⟩ := h.exists_coe
  refine ⟨fun y ↦ ?_, x, h.mem_effectiveDomain⟩
  exact (EReal.bot_lt_coe _).trans_le ((hasEpsSubgradientAt_iff_of_eq_coe hr).1 h y)

theorem epsSubdifferential_eq_empty_of_eq_top (hx : f x = ⊤) : epsSubdifferential ε f x = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ h ↦ h.mem_effectiveDomain.ne hx

theorem epsSubdifferential_eq_empty_of_eq_bot (hx : f x = ⊥) : epsSubdifferential ε f x = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ h ↦ h.bot_lt.ne' hx

/-- `0`-subgradients are subgradients. -/
@[simp]
theorem hasEpsSubgradientAt_zero : HasEpsSubgradientAt 0 f u x ↔ HasSubgradientAt f u x := by
  simp [hasEpsSubgradientAt_iff, hasSubgradientAt_iff]

/-- `∂_0 f x = ∂f x`. -/
@[simp]
theorem epsSubdifferential_zero (f : H → EReal) (x : H) :
    epsSubdifferential 0 f x = subdifferential f x := by
  ext u
  simp

/-- `ε`-subgradients are `δ`-subgradients for `ε ≤ δ`. -/
theorem HasEpsSubgradientAt.mono (h : HasEpsSubgradientAt ε f u x) (hεδ : ε ≤ δ) :
    HasEpsSubgradientAt δ f u x :=
  ⟨h.mem_effectiveDomain, h.bot_lt, fun y ↦
    (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (by linarith))).trans (h.le y)⟩

/-- The `ε`-subdifferential grows with `ε`. -/
theorem monotone_epsSubdifferential (f : H → EReal) (x : H) :
    Monotone fun ε ↦ epsSubdifferential ε f x :=
  fun _ _ h _ hu ↦ HasEpsSubgradientAt.mono hu h

theorem epsSubdifferential_mono (h : ε ≤ δ) :
    epsSubdifferential ε f x ⊆ epsSubdifferential δ f x :=
  monotone_epsSubdifferential f x h

/-- A subgradient is an `ε`-subgradient for every `ε ≥ 0`. -/
theorem HasSubgradientAt.hasEpsSubgradientAt (h : HasSubgradientAt f u x) (hε : 0 ≤ ε) :
    HasEpsSubgradientAt ε f u x :=
  (hasEpsSubgradientAt_zero.2 h).mono hε

/-- `∂f x ⊆ ∂_ε f x` for `ε ≥ 0`. -/
theorem subdifferential_subset_epsSubdifferential (hε : 0 ≤ ε) :
    subdifferential f x ⊆ epsSubdifferential ε f x :=
  fun _ hu ↦ HasSubgradientAt.hasEpsSubgradientAt hu hε

/-- If `r - ε ≤ a` for every `ε > 0`, then `r ≤ a`. -/
private theorem coe_le_of_forall_pos_coe_sub_le {r : ℝ} {a : EReal}
    (h : ∀ ε > 0, ((r - ε : ℝ) : EReal) ≤ a) : (r : EReal) ≤ a :=
  EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ by
    simpa using h (r - z) (by linarith [EReal.coe_lt_coe_iff.1 hz])

/-- `u` is a subgradient iff it is an `ε`-subgradient for every `ε > 0`. -/
theorem hasSubgradientAt_iff_forall_hasEpsSubgradientAt :
    HasSubgradientAt f u x ↔ ∀ ε > 0, HasEpsSubgradientAt ε f u x := by
  refine ⟨fun h ε hε ↦ h.hasEpsSubgradientAt hε.le, fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := (h 1 one_pos).exists_coe
  rw [hasSubgradientAt_iff_of_eq_coe hr]
  exact fun y ↦ coe_le_of_forall_pos_coe_sub_le fun ε hε ↦
    (hasEpsSubgradientAt_iff_of_eq_coe hr).1 (h ε hε) y

/-- `∂f x = ⋂ ε > 0, ∂_ε f x`. -/
theorem iInter_epsSubdifferential (f : H → EReal) (x : H) :
    ⋂ ε > 0, epsSubdifferential ε f x = subdifferential f x := by
  ext u
  simp [hasSubgradientAt_iff_forall_hasEpsSubgradientAt]

/-- **Approximate Fermat rule**: `0 ∈ ∂_ε f x` iff `f x` is finite and `x` minimizes `f` up to
`ε`. -/
theorem zero_mem_epsSubdifferential_iff :
    0 ∈ epsSubdifferential ε f x ↔
      x ∈ effectiveDomain f ∧ ⊥ < f x ∧ ∀ y, f x ≤ f y + ε := by
  simp only [mem_epsSubdifferential, hasEpsSubgradientAt_iff, inner_zero_right, zero_sub]
  refine and_congr_right fun hx ↦ and_congr_right fun hbot ↦ forall_congr' fun y ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal hx.ne hbot.ne').symm⟩
  rw [hr, ← EReal.coe_add, ← sub_eq_add_neg, EReal.coe_sub,
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot ε)) (.inl (EReal.coe_ne_top ε))]

/-- The sum of an `ε`-subgradient of `f` and a `δ`-subgradient of `g` is an
`(ε + δ)`-subgradient of `f + g`. -/
theorem HasEpsSubgradientAt.add (hf : HasEpsSubgradientAt ε f u x)
    (hg : HasEpsSubgradientAt δ g v x) : HasEpsSubgradientAt (ε + δ) (f + g) (u + v) x := by
  obtain ⟨r, hr⟩ := hf.exists_coe
  obtain ⟨s, hs⟩ := hg.exists_coe
  have hfg : (f + g) x = ((r + s : ℝ) : EReal) := by simp [hr, hs]
  rw [hasEpsSubgradientAt_iff_of_eq_coe hfg]
  intro y
  have h1 := (hasEpsSubgradientAt_iff_of_eq_coe hr).1 hf y
  have h2 := (hasEpsSubgradientAt_iff_of_eq_coe hs).1 hg y
  calc ((r + s + ⟪y - x, u + v⟫_ℝ - (ε + δ) : ℝ) : EReal)
      = ((r + ⟪y - x, u⟫_ℝ - ε : ℝ) : EReal) + ((s + ⟪y - x, v⟫_ℝ - δ : ℝ) : EReal) := by
        rw [← EReal.coe_add, inner_add_right]
        congr 1
        ring
    _ ≤ f y + g y := add_le_add h1 h2

/-- The `ε`-subdifferential is convex. -/
theorem convex_epsSubdifferential (ε : ℝ) (f : H → EReal) (x : H) :
    Convex ℝ (epsSubdifferential ε f x) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨r, hr⟩ := HasEpsSubgradientAt.exists_coe hu
  rw [mem_epsSubdifferential, hasEpsSubgradientAt_iff_of_eq_coe hr] at hu hv ⊢
  intro y
  have hi : ⟪y - x, a • u + b • v⟫_ℝ = a * ⟪y - x, u⟫_ℝ + b * ⟪y - x, v⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases le_total (⟪y - x, u⟫_ℝ) (⟪y - x, v⟫_ℝ) with h | h
  · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hv y)
    have h1 := mul_le_mul_of_nonneg_left h ha
    have h2 : a * ⟪y - x, v⟫_ℝ + b * ⟪y - x, v⟫_ℝ = ⟪y - x, v⟫_ℝ := by
      rw [← add_mul, hab, one_mul]
    rw [hi]
    linarith
  · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hu y)
    have h1 := mul_le_mul_of_nonneg_left h hb
    have h2 : a * ⟪y - x, u⟫_ℝ + b * ⟪y - x, u⟫_ℝ = ⟪y - x, u⟫_ℝ := by
      rw [← add_mul, hab, one_mul]
    rw [hi]
    linarith

/-- The `ε`-subdifferential is closed. -/
theorem isClosed_epsSubdifferential (ε : ℝ) (f : H → EReal) (x : H) :
    IsClosed (epsSubdifferential ε f x) := by
  by_cases hx : ∃ r : ℝ, f x = r
  · obtain ⟨r, hr⟩ := hx
    have : epsSubdifferential ε f x =
        ⋂ y, {u | ((r + ⟪y - x, u⟫_ℝ - ε : ℝ) : EReal) ≤ f y} := by
      ext u
      simp only [mem_iInter, mem_ofPred_eq, mem_epsSubdifferential,
        hasEpsSubgradientAt_iff_of_eq_coe hr]
    rw [this]
    refine isClosed_iInter fun y ↦ isClosed_le ?_ continuous_const
    exact continuous_coe_real_ereal.comp
      ((continuous_const.add (continuous_const.inner continuous_id)).sub continuous_const)
  · have : epsSubdifferential ε f x = ∅ :=
      eq_empty_iff_forall_notMem.2 fun u hu ↦ hx (HasEpsSubgradientAt.exists_coe hu)
    rw [this]
    exact isClosed_empty

/-! ### The conjugate characterization -/

/-- `ε`-subgradients through the conjugate: if `f x = r`, then `u ∈ ∂_ε f x` iff
`f* u ≤ ⟪x, u⟫ - r + ε`. -/
theorem hasEpsSubgradientAt_iff_fenchelConjugate_le {r : ℝ} (hr : f x = r) :
    HasEpsSubgradientAt ε f u x ↔ fenchelConjugate f u ≤ ((⟪x, u⟫_ℝ - r + ε : ℝ) : EReal) := by
  rw [hasEpsSubgradientAt_iff_of_eq_coe hr, fenchelConjugate_le_iff]
  refine forall_congr' fun y ↦ ?_
  rw [ereal_sub_le_comm, ← EReal.coe_sub]
  have e : r + ⟪y - x, u⟫_ℝ - ε = ⟪y, u⟫_ℝ - (⟪x, u⟫_ℝ - r + ε) := by
    rw [inner_sub_left]
    ring
  rw [e]

/-- **Approximate Fenchel–Young equality**: if `f x > ⊥` and the domain of `f` is nonempty (for
example, if `f x` is finite), then `u ∈ ∂_ε f x` iff `f x + f* u ≤ ⟪x, u⟫ + ε`. -/
theorem hasEpsSubgradientAt_iff_add_fenchelConjugate_le (hbot : ⊥ < f x)
    (hdom : (effectiveDomain f).Nonempty) :
    HasEpsSubgradientAt ε f u x ↔
      f x + fenchelConjugate f u ≤ ((⟪x, u⟫_ℝ + ε : ℝ) : EReal) := by
  obtain ⟨z, hz⟩ := hdom
  have hb := bot_lt_fenchelConjugate hz u
  rcases eq_top_or_lt_top (f x) with htop | hlt
  · rw [htop, EReal.top_add_of_ne_bot hb.ne']
    simp only [top_le_iff, EReal.coe_ne_top, iff_false]
    exact fun h ↦ h.mem_effectiveDomain.ne htop
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal hlt.ne hbot.ne').symm⟩
    rw [hasEpsSubgradientAt_iff_fenchelConjugate_le hr, hr]
    generalize fenchelConjugate f u = c at hb ⊢
    induction c using EReal.rec with
    | bot => exact absurd hb (lt_irrefl _)
    | top => simp only [top_le_iff, EReal.coe_ne_top, EReal.coe_add_top]
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro <;> linarith

/-- For a proper `f`, `u ∈ ∂_ε f x` iff `f x + f* u ≤ ⟪x, u⟫ + ε`. -/
theorem IsProper.hasEpsSubgradientAt_iff_add_fenchelConjugate_le (hf : IsProper f) :
    HasEpsSubgradientAt ε f u x ↔
      f x + fenchelConjugate f u ≤ ((⟪x, u⟫_ℝ + ε : ℝ) : EReal) :=
  ConvexAnalysis.hasEpsSubgradientAt_iff_add_fenchelConjugate_le (hf.bot_lt x)
    hf.nonempty_effectiveDomain

/-- `f` has `ε`-subgradients at a point `x` with `f x` finite for every `ε > 0` iff
`f** x = f x`. By the Fenchel–Moreau theorem this holds for lower semicontinuous convex `f`
(`ConvexFun.nonempty_epsSubdifferential`). -/
theorem forall_nonempty_epsSubdifferential_iff {r : ℝ} (hr : f x = r) :
    (∀ ε > 0, (epsSubdifferential ε f x).Nonempty) ↔
      fenchelConjugate (fenchelConjugate f) x = f x := by
  rw [hr]
  constructor
  · intro h
    refine le_antisymm ((fenchelConjugate_fenchelConjugate_le f x).trans_eq hr)
      (coe_le_of_forall_pos_coe_sub_le fun ε hε ↦ ?_)
    obtain ⟨u, hu⟩ := h ε hε
    refine le_trans ?_ (inner_sub_le_fenchelConjugate (fenchelConjugate f) u x)
    calc ((r - ε : ℝ) : EReal) = ((⟪u, x⟫_ℝ : ℝ) : EReal) - ((⟪x, u⟫_ℝ - r + ε : ℝ) : EReal) := by
          rw [← EReal.coe_sub, real_inner_comm]
          congr 1
          ring
      _ ≤ _ := EReal.sub_le_sub le_rfl ((hasEpsSubgradientAt_iff_fenchelConjugate_le hr).1 hu)
  · intro h ε hε
    have hlt : ((r - ε : ℝ) : EReal) < fenchelConjugate (fenchelConjugate f) x := by
      rw [h]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    rw [fenchelConjugate] at hlt
    obtain ⟨u, hu⟩ := lt_iSup_iff.1 hlt
    refine ⟨u, (hasEpsSubgradientAt_iff_fenchelConjugate_le hr).2 ?_⟩
    have hb : ⊥ < fenchelConjugate f u := bot_lt_fenchelConjugate (x := x)
      (by rw [ConvexAnalysis.mem_effectiveDomain, hr]; exact EReal.coe_lt_top r) u
    generalize fenchelConjugate f u = c at hu hb ⊢
    induction c using EReal.rec with
    | bot => exact absurd hb (lt_irrefl _)
    | top => simp [EReal.sub_top] at hu
    | coe s =>
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hu
      rw [EReal.coe_le_coe_iff, real_inner_comm]
      linarith

/-- A lower semicontinuous convex function has an `ε`-subgradient at every point where it is
finite, for every `ε > 0` [BC, Chapter 16]. The proof takes an affine minorant of `f` that lies
above `f x - ε` at `x` (`ConvexFun.exists_affine_minorant_of_lt`); `f` never takes the value `⊥`
since it is finite at `x` (`ConvexFun.ne_bot_of_lowerSemicontinuous`). -/
theorem ConvexFun.nonempty_epsSubdifferential [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hx : x ∈ effectiveDomain f) (hbot : ⊥ < f x)
    (hε : 0 < ε) : (epsSubdifferential ε f x).Nonempty := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal hx.ne hbot.ne').symm⟩
  obtain ⟨u, c, hc, hlt⟩ := hf.exists_affine_minorant_of_lt hlsc
    (hf.ne_bot_of_lowerSemicontinuous hlsc hr) (x := x) (t := r - ε)
    (by rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith))
  refine ⟨u, (hasEpsSubgradientAt_iff_of_eq_coe hr).2 fun y ↦
    le_trans (EReal.coe_le_coe_iff.2 ?_) (hc y)⟩
  rw [inner_sub_left]
  linarith

/-- `ε`-subgradients of the conjugate [BC, Chapter 16]: for a lower semicontinuous convex `f` that
never takes the value `⊥`, `x ∈ ∂_ε f* u ↔ u ∈ ∂_ε f x`. Both sides say
`f x + f* u ≤ ⟪x, u⟫ + ε`, by the Fenchel–Moreau theorem `f** = f`. -/
theorem ConvexFun.hasEpsSubgradientAt_fenchelConjugate_iff [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hbot : ∀ y, f y ≠ ⊥) :
    HasEpsSubgradientAt ε (fenchelConjugate f) x u ↔ HasEpsSubgradientAt ε f u x := by
  rcases (effectiveDomain f).eq_empty_or_nonempty with hdom | hdom
  · -- `f ≡ ⊤` and `f* ≡ ⊥`: neither side holds
    have htop : ∀ y, f y = ⊤ := fun y ↦ by
      simpa [effectiveDomain] using eq_empty_iff_forall_notMem.1 hdom y
    exact iff_of_false (fun h ↦ h.bot_lt.ne' (fenchelConjugate_eq_bot_iff.2 htop))
      fun h ↦ h.mem_effectiveDomain.ne (htop x)
  have hp : IsProper f := ⟨fun y ↦ bot_lt_iff_ne_bot.2 (hbot y), hdom⟩
  rw [IsProper.hasEpsSubgradientAt_iff_add_fenchelConjugate_le
    (hp.isProper_fenchelConjugate hf hlsc), hf.fenchelConjugate_fenchelConjugate_eq hlsc hbot,
    hp.hasEpsSubgradientAt_iff_add_fenchelConjugate_le, add_comm (fenchelConjugate f u),
    real_inner_comm]

/-! ### The Brøndsted–Rockafellar theorem -/

section BrondstedRockafellar

variable [CompleteSpace H]

omit [CompleteSpace H] in
/-- A subgradient `z` of `y ↦ μ d(y, w) - ⟪y, a⟫` at `w` has `‖z + a‖ ≤ μ`. -/
private theorem norm_add_le_of_hasSubgradientAt_dist {μ : ℝ} (hμ : 0 ≤ μ) {a w z : H}
    (h : HasSubgradientAt (fun y ↦ ((μ * dist y w - ⟪y, a⟫_ℝ : ℝ) : EReal)) z w) :
    ‖z + a‖ ≤ μ := by
  rw [hasSubgradientAt_coe_iff] at h
  have h1 := h (w + (z + a))
  simp only [dist_self, mul_zero, zero_sub, add_sub_cancel_left, dist_self_add_left,
    inner_add_left] at h1
  have h2 : ⟪z, z⟫_ℝ + ⟪a, z⟫_ℝ + (⟪z, a⟫_ℝ + ⟪a, a⟫_ℝ) = ‖z + a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    ring
  nlinarith [norm_nonneg (z + a)]

/-- **Brøndsted–Rockafellar theorem** [BC, Chapter 16]: let `f` be a lower semicontinuous convex
function on a Hilbert space and `u₀` an `ε`-subgradient of `f` at `x₀`. For every `μ > 0` there is
a subgradient `u` of `f` at a point `x` with `‖x - x₀‖ ≤ ε / μ` and `‖u - u₀‖ ≤ μ`. Moreover
`f x + μ ‖x - x₀‖ ≤ f x₀ + ⟪x - x₀, u₀⟫`; with `f x₀ + ⟪x - x₀, u₀⟫ - ε ≤ f x`, from the
`ε`-subgradient inequality, `f x` lies at most `ε` below `f x₀ + ⟪x - x₀, u₀⟫`.

`f` is proper and `ε ≥ 0` because it has an `ε`-subgradient. The proof applies Ekeland's
principle to `f - ⟪·, u₀⟫`, which `x₀` minimizes up to `ε`: the resulting point `x` minimizes
`f + μ ‖· - x‖ - ⟪·, u₀⟫`, and the sum rule splits `0` into a subgradient `u` of `f` and a
subgradient of the continuous part, which has norm at most `μ` after the shift by `u₀`. -/
theorem HasEpsSubgradientAt.exists_mem_subdifferential_norm_sub_le (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {u₀ x₀ : H} (h : HasEpsSubgradientAt ε f u₀ x₀) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ x u, u ∈ subdifferential f x ∧ ‖x - x₀‖ ≤ ε / μ ∧ ‖u - u₀‖ ≤ μ ∧
      f x + ((μ * ‖x - x₀‖ : ℝ) : EReal) ≤ f x₀ + ((⟪x - x₀, u₀⟫_ℝ : ℝ) : EReal) := by
  rcases h.nonneg.eq_or_lt with rfl | hε
  · exact ⟨x₀, u₀, hasEpsSubgradientAt_zero.1 h, by simp, by simp [hμ.le], by simp⟩
  obtain ⟨r, hr⟩ := h.exists_coe
  -- Ekeland's principle for `g = f - ⟪·, u₀⟫`, which `x₀` minimizes up to `ε`
  obtain ⟨g, hg_def⟩ : ∃ g : H → EReal, ∀ y, g y = f y + ((-⟪y, u₀⟫_ℝ : ℝ) : EReal) :=
    ⟨_, fun _ ↦ rfl⟩
  have hg : LowerSemicontinuous g := by
    rw [show g = fun y ↦ f y + ((-⟪y, u₀⟫_ℝ : ℝ) : EReal) from funext hg_def]
    exact hlsc.add' (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hgx₀ : g x₀ = ((r - ⟪x₀, u₀⟫_ℝ : ℝ) : EReal) := by
    rw [hg_def, hr, ← EReal.coe_add, sub_eq_add_neg]
  have hmin : ∀ y, g x₀ ≤ g y + ε := by
    intro y
    have hy := (hasEpsSubgradientAt_iff_of_eq_coe hr).1 h y
    calc g x₀ = ((r + ⟪y - x₀, u₀⟫_ℝ - ε : ℝ) : EReal) + ((-⟪y, u₀⟫_ℝ + ε : ℝ) : EReal) := by
          rw [hgx₀, ← EReal.coe_add, inner_sub_left]
          congr 1
          ring
      _ ≤ f y + ((-⟪y, u₀⟫_ℝ + ε : ℝ) : EReal) := add_le_add hy le_rfl
      _ = g y + ε := by rw [hg_def, EReal.coe_add, add_assoc]
  obtain ⟨w, h1, h2, h3⟩ :=
    exists_dist_le_forall_lt_add_mul_dist hg hgx₀ hε (div_pos hε hμ) hmin
  have hk : ε / (ε / μ) = μ := by field_simp
  rw [hk] at h1 h3
  -- `f w` is finite
  have hfw : f w ≠ ⊤ := by
    intro htop
    rw [hg_def, htop, EReal.top_add_coe, EReal.top_add_coe, hgx₀, top_le_iff] at h1
    exact EReal.coe_ne_top _ h1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, f w = s :=
    ⟨(f w).toReal, (EReal.coe_toReal hfw (h.isProper.ne_bot w)).symm⟩
  have hgw : g w = ((s - ⟪w, u₀⟫_ℝ : ℝ) : EReal) := by
    rw [hg_def, hs, ← EReal.coe_add, sub_eq_add_neg]
  -- `w` minimizes `f + φ` with `φ y = μ d(y, w) - ⟪y, u₀⟫`
  obtain ⟨φ, hφ_def⟩ : ∃ φ : H → ℝ, φ = fun y ↦ μ * dist y w - ⟪y, u₀⟫_ℝ := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    rw [hφ_def]
    fun_prop
  have hlin : ConcaveOn ℝ univ fun y : H ↦ ⟪y, u₀⟫_ℝ := by
    have := ((innerSL ℝ u₀ : H →L[ℝ] ℝ) : H →ₗ[ℝ] ℝ).concaveOn convex_univ
    simpa [real_inner_comm] using this
  have hφconv : ConvexOn ℝ univ φ := hφ_def ▸ ((convexOn_univ_dist w).smul hμ.le).sub hlin
  have hFw : (f + fun y ↦ (φ y : EReal)) w = ((s - ⟪w, u₀⟫_ℝ : ℝ) : EReal) := by
    simp only [Pi.add_apply, hφ_def, dist_self, mul_zero, hs, ← EReal.coe_add, sub_eq_add_neg,
      zero_add]
  have h0 : (0 : H) ∈ subdifferential (f + fun y ↦ (φ y : EReal)) w := by
    rw [mem_subdifferential, hasSubgradientAt_zero_iff, ConvexAnalysis.mem_effectiveDomain,
      isMinOn_iff, hFw]
    refine ⟨EReal.coe_lt_top _, EReal.bot_lt_coe _, fun y _ ↦ ?_⟩
    rcases eq_or_ne y w with hyw | hyw
    · rw [hyw, hFw]
    · refine ((hgw ▸ h3 y hyw).le).trans (le_of_eq ?_)
      rw [hg_def, Pi.add_apply, hφ_def, add_assoc, ← EReal.coe_add]
      congr 2
      ring
  rw [subdifferential_add_of_continuousAt_right hf (convexFun_coe_iff.2 hφconv) (x₀ := w)
    (by rw [ConvexAnalysis.mem_effectiveDomain, hs]; exact EReal.coe_lt_top _)
    (by simp [effectiveDomain])
    (continuous_coe_real_ereal.comp hφc).continuousAt] at h0
  obtain ⟨u, hu, z, hz, huz⟩ := h0
  rw [hφ_def] at hz
  have hz' := norm_add_le_of_hasSubgradientAt_dist hμ.le hz
  have hu' : u = -z := eq_neg_of_add_eq_zero_left huz
  refine ⟨w, u, hu, by rwa [← dist_eq_norm], ?_, ?_⟩
  · rwa [hu', ← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
  · rw [hgw, hgx₀, ← EReal.coe_add, EReal.coe_le_coe_iff, dist_eq_norm] at h1
    rw [hs, hr, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left]
    linarith

/-- **Brøndsted–Rockafellar theorem** with `μ = √ε`: an `ε`-subgradient `u₀` of a lower
semicontinuous convex `f` at `x₀` lies within `√ε` of a subgradient `u` of `f` at a point `x`
within `√ε` of `x₀`. -/
theorem HasEpsSubgradientAt.exists_mem_subdifferential_norm_sub_le_sqrt (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {u₀ x₀ : H} (h : HasEpsSubgradientAt ε f u₀ x₀) :
    ∃ x u, u ∈ subdifferential f x ∧ ‖x - x₀‖ ≤ √ε ∧ ‖u - u₀‖ ≤ √ε := by
  rcases h.nonneg.eq_or_lt with rfl | hε
  · exact ⟨x₀, u₀, hasEpsSubgradientAt_zero.1 h, by simp, by simp⟩
  obtain ⟨x, u, hu, hx, hu', -⟩ :=
    h.exists_mem_subdifferential_norm_sub_le hf hlsc (Real.sqrt_pos.2 hε)
  exact ⟨x, u, hu, Real.div_sqrt (x := ε) ▸ hx, hu'⟩

/-- **Brøndsted–Rockafellar theorem** with a bound on the values: the point `x` of
`HasEpsSubgradientAt.exists_mem_subdifferential_norm_sub_le` also has
`|f x - f x₀| ≤ ε + (ε / μ) ‖u₀‖`. Both values are finite, so `toReal` loses nothing. -/
theorem HasEpsSubgradientAt.exists_mem_subdifferential_abs_toReal_sub_le (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {u₀ x₀ : H} (h : HasEpsSubgradientAt ε f u₀ x₀) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ x u, u ∈ subdifferential f x ∧ ‖x - x₀‖ ≤ ε / μ ∧ ‖u - u₀‖ ≤ μ ∧
      |(f x).toReal - (f x₀).toReal| ≤ ε + ε / μ * ‖u₀‖ := by
  obtain ⟨x, u, hu, hx, hu', hval⟩ := h.exists_mem_subdifferential_norm_sub_le hf hlsc hμ
  refine ⟨x, u, hu, hx, hu', ?_⟩
  obtain ⟨r, hr⟩ := h.exists_coe
  obtain ⟨s, hs⟩ := HasSubgradientAt.exists_coe hu
  have hlow := (hasEpsSubgradientAt_iff_of_eq_coe hr).1 h x
  rw [hs, EReal.coe_le_coe_iff] at hlow
  rw [hs, hr, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hval
  rw [hs, hr, EReal.toReal_coe, EReal.toReal_coe, abs_le]
  have hcs : |⟪x - x₀, u₀⟫_ℝ| ≤ ε / μ * ‖u₀‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [abs_le] at hcs
  have hn : 0 ≤ μ * ‖x - x₀‖ := by positivity
  constructor <;> linarith [h.nonneg]

end BrondstedRockafellar

/-! ### Density of the domain of `∂f` -/

section Density

variable [CompleteSpace H]

/-- The points where a lower semicontinuous convex function has a subgradient are dense in its
domain [BC, Chapter 16]: `dom f ⊆ closure (dom ∂f)`. This is a corollary of the
Brøndsted–Rockafellar theorem. The hypothesis that `f` never takes the value `⊥` cannot be dropped:
otherwise `f` is `⊥` on its domain (`ConvexFun.eq_bot_of_lowerSemicontinuous`) and has no
subgradient. It holds if `f` has one finite value (`ConvexFun.ne_bot_of_lowerSemicontinuous`). -/
theorem ConvexFun.effectiveDomain_subset_closure_setOf_nonempty_subdifferential
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) :
    effectiveDomain f ⊆ closure {x | (subdifferential f x).Nonempty} := by
  intro x₀ hx₀
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨u₀, hu₀⟩ := hf.nonempty_epsSubdifferential hlsc hx₀ (bot_lt_iff_ne_bot.2 (hbot x₀))
    (half_pos hδ)
  obtain ⟨x, u, hu, hx, -, -⟩ := HasEpsSubgradientAt.exists_mem_subdifferential_norm_sub_le hf
    hlsc hu₀ one_pos
  refine ⟨x, ⟨u, hu⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  rw [div_one] at hx
  linarith

/-- The closure of the domain of `∂f` is the closure of the domain of `f`, for a lower
semicontinuous convex `f` that never takes the value `⊥` (a hypothesis that cannot be dropped, see
`ConvexFun.effectiveDomain_subset_closure_setOf_nonempty_subdifferential`). -/
theorem ConvexFun.closure_setOf_nonempty_subdifferential (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) :
    closure {x | (subdifferential f x).Nonempty} = closure (effectiveDomain f) :=
  (closure_mono (s := {x | (subdifferential f x).Nonempty}) fun _ hx ↦
      HasSubgradientAt.mem_effectiveDomain hx.some_mem).antisymm
    (closure_minimal (hf.effectiveDomain_subset_closure_setOf_nonempty_subdifferential hlsc hbot)
      isClosed_closure)

/-- The range of `∂f` is dense in the domain of `f*`, for a proper lower semicontinuous convex
`f`: apply the density of `dom ∂f*` to `f*` and use `∂f* = (∂f)⁻¹`. -/
theorem ConvexFun.effectiveDomain_fenchelConjugate_subset_closure_iUnion_subdifferential
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hp : IsProper f) :
    effectiveDomain (fenchelConjugate f) ⊆ closure (⋃ x, subdifferential f x) := by
  refine (ConvexFun.effectiveDomain_subset_closure_setOf_nonempty_subdifferential
    (convexFun_fenchelConjugate f) (lowerSemicontinuous_fenchelConjugate f)
    (hp.isProper_fenchelConjugate hf hlsc).ne_bot).trans (closure_mono ?_)
  rintro u ⟨x, hx⟩
  exact mem_iUnion.2 ⟨x, (hf.hasSubgradientAt_fenchelConjugate_iff hlsc hp.ne_bot).1 hx⟩

end Density

end ConvexAnalysis
