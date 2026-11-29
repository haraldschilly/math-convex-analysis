/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Subgradients and the subdifferential in a real inner product space

## Main definitions

* `ConvexAnalysis.HasSubgradientAt f u x`: `f x` is finite and `f x + ⟪y - x, u⟫ ≤ f y` for
  every `y`.
* `ConvexAnalysis.subdifferential f x`: the set of subgradients of `f` at `x`, `∂f(x)` in the
  literature.
* `ConvexAnalysis.normalCone C x`: the normal cone of `C` at `x`.

## Main results

* `ConvexAnalysis.IsProper.zero_mem_subdifferential_iff`: Fermat's rule, `x` minimizes a proper
  `f` iff `0 ∈ ∂f x`; `ConvexAnalysis.hasSubgradientAt_zero_iff` is the version without
  hypotheses.
* `ConvexAnalysis.HasSubgradientAt.isProper`: a function with a subgradient somewhere is proper.
* `ConvexAnalysis.convex_subdifferential`, `ConvexAnalysis.isClosed_subdifferential`.
* `ConvexAnalysis.inner_sub_sub_nonneg_of_mem_subdifferential`: `∂f` is a monotone operator.
* `ConvexAnalysis.subdifferential_convexIndicator`: `∂ι_C x = N_C x`.
* `ConvexAnalysis.isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone`: for a continuous
  convex `f : H → ℝ` and a convex `C`, `x ∈ C` minimizes `f` on `C` iff `0 ∈ ∂f x + N_C x`.
* `ConvexAnalysis.nonempty_subdifferential_of_continuous`: a continuous convex `f : H → ℝ` has a
  subgradient everywhere.
* `ConvexAnalysis.subdifferential_add_convexIndicator`: the sum rule `∂(f + ι_C) x = ∂f x + N_C x`
  for such `f` and `C`, at every `x`.

## Implementation notes

`HasSubgradientAt` is a structure that records that `f x` is finite, so `∂f x = ∅` whenever
`f x = ±∞`, as in [BC, Chapter 16] for proper `f`. The open Mathlib PR #45868 does the same for
subgradients along a bilinear pairing: there the structure is `HasSubgradientWithinAt` and
`HasSubgradientAt` is its case `s = univ`. We pair with the inner product and have no `Within`
variant.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 6, 16 and 20.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 27.
-/

@[expose] public section

open Set
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `u` is a subgradient of `f` at `x`: the value `f x` is finite and the affine function
`y ↦ f x + ⟪y - x, u⟫` lies below `f`. -/
@[mk_iff]
structure HasSubgradientAt (f : H → EReal) (u x : H) : Prop where
  /-- The value at the base point is less than `⊤`. -/
  mem_effectiveDomain : x ∈ effectiveDomain f
  /-- The value at the base point is greater than `⊥`. -/
  bot_lt : ⊥ < f x
  /-- The affine minorant. -/
  le : ∀ y, f x + (⟪y - x, u⟫_ℝ : ℝ) ≤ f y

/-- The subdifferential `∂f x`: the set of subgradients of `f` at `x`. -/
def subdifferential (f : H → EReal) (x : H) : Set H := {u | HasSubgradientAt f u x}

@[simp]
theorem mem_subdifferential {f : H → EReal} {u x : H} :
    u ∈ subdifferential f x ↔ HasSubgradientAt f u x :=
  Iff.rfl

variable {f g : H → EReal} {u v x y : H}

/-- At a point with a subgradient, the value of `f` is a real number. -/
theorem HasSubgradientAt.exists_coe (h : HasSubgradientAt f u x) : ∃ r : ℝ, f x = r :=
  ⟨(f x).toReal, (EReal.coe_toReal h.mem_effectiveDomain.ne h.bot_lt.ne').symm⟩

/-- The subgradient inequality when `f x` is the real number `r`. -/
theorem hasSubgradientAt_iff_of_eq_coe {r : ℝ} (hr : f x = r) :
    HasSubgradientAt f u x ↔ ∀ y, ((r + ⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ f y := by
  constructor
  · intro h y
    have := h.le y
    rw [hr] at this
    exact_mod_cast this
  · intro h
    refine ⟨by simp [hr], by simp [hr], fun y ↦ ?_⟩
    rw [hr]
    exact_mod_cast h y

/-- Subgradients of a real valued function. -/
@[simp]
theorem hasSubgradientAt_coe_iff {f : H → ℝ} :
    HasSubgradientAt (fun y ↦ (f y : EReal)) u x ↔ ∀ y, f x + ⟪y - x, u⟫_ℝ ≤ f y := by
  refine (hasSubgradientAt_iff_of_eq_coe (f := fun y ↦ (f y : EReal)) rfl).trans ?_
  exact forall_congr' fun y ↦ EReal.coe_le_coe_iff

/-- A function with a subgradient somewhere is proper: the affine minorant keeps it above `⊥`. -/
theorem HasSubgradientAt.isProper (h : HasSubgradientAt f u x) : IsProper f := by
  obtain ⟨r, hr⟩ := h.exists_coe
  refine ⟨fun y ↦ ?_, x, h.mem_effectiveDomain⟩
  exact (EReal.bot_lt_coe _).trans_le ((hasSubgradientAt_iff_of_eq_coe hr).1 h y)

theorem subdifferential_eq_empty_of_eq_top (hx : f x = ⊤) : subdifferential f x = ∅ := by
  ext u
  simp only [mem_subdifferential, mem_empty_iff_false, iff_false]
  exact fun h ↦ h.mem_effectiveDomain.ne hx

theorem subdifferential_eq_empty_of_eq_bot (hx : f x = ⊥) : subdifferential f x = ∅ := by
  ext u
  simp only [mem_subdifferential, mem_empty_iff_false, iff_false]
  exact fun h ↦ h.bot_lt.ne' hx

/-- For a proper `f`, a subgradient is an affine minorant of `f` that touches `f` at `x`. -/
theorem IsProper.hasSubgradientAt_iff (hf : IsProper f) :
    HasSubgradientAt f u x ↔ ∀ y, f x + (⟪y - x, u⟫_ℝ : ℝ) ≤ f y := by
  refine ⟨(·.le), fun h ↦ ⟨?_, hf.bot_lt x, h⟩⟩
  obtain ⟨z, hz⟩ := hf.nonempty_effectiveDomain
  rw [mem_effectiveDomain, lt_top_iff_ne_top]
  intro hx
  have h' := h z
  rw [hx, EReal.top_add_coe, top_le_iff] at h'
  exact hz.ne h'

/-- Zero is a subgradient at `x` iff `f x` is finite and `x` minimizes `f`. -/
@[simp]
theorem hasSubgradientAt_zero_iff :
    HasSubgradientAt f 0 x ↔ x ∈ effectiveDomain f ∧ ⊥ < f x ∧ IsMinOn f univ x := by
  simp [hasSubgradientAt_iff, isMinOn_iff]

/-- **Fermat's rule** [BC, Chapter 16]: a point minimizes a proper function `f` iff `0` is a
subgradient of `f` there. -/
theorem IsProper.zero_mem_subdifferential_iff (hf : IsProper f) :
    0 ∈ subdifferential f x ↔ IsMinOn f univ x := by
  rw [mem_subdifferential, hf.hasSubgradientAt_iff, isMinOn_iff]
  simp

/-- `0` is a subgradient of a constant function. -/
theorem hasSubgradientAt_const (c : ℝ) (x : H) :
    HasSubgradientAt (fun _ ↦ (c : EReal)) 0 x := by
  simp [isMinOn_iff]

/-- The subdifferential is convex. -/
theorem convex_subdifferential (f : H → EReal) (x : H) : Convex ℝ (subdifferential f x) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu
  rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe hr] at hu hv ⊢
  intro y
  have hi : ⟪y - x, a • u + b • v⟫_ℝ =
      a * ⟪y - x, u⟫_ℝ + b * ⟪y - x, v⟫_ℝ := by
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

/-- The subdifferential is closed. -/
theorem isClosed_subdifferential (f : H → EReal) (x : H) : IsClosed (subdifferential f x) := by
  by_cases hx : ∃ r : ℝ, f x = r
  · obtain ⟨r, hr⟩ := hx
    have : subdifferential f x = ⋂ y, {u | ((r + ⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ f y} := by
      ext u
      simp only [mem_iInter, mem_ofPred_eq, mem_subdifferential,
        hasSubgradientAt_iff_of_eq_coe hr]
    rw [this]
    refine isClosed_iInter fun y ↦ isClosed_le ?_ continuous_const
    exact continuous_coe_real_ereal.comp
      (continuous_const.add (continuous_const.inner continuous_id))
  · have : subdifferential f x = ∅ := by
      ext u
      simp only [mem_empty_iff_false, iff_false]
      exact fun hu ↦ hx (HasSubgradientAt.exists_coe hu)
    rw [this]
    exact isClosed_empty

/-- The subdifferential is a monotone operator [BC, Chapter 20]:
`⟪x - y, u - v⟫ ≥ 0` for `u ∈ ∂f x` and `v ∈ ∂f y`. -/
theorem inner_sub_sub_nonneg_of_mem_subdifferential (hu : u ∈ subdifferential f x)
    (hv : v ∈ subdifferential f y) : 0 ≤ ⟪x - y, u - v⟫_ℝ := by
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hu
  obtain ⟨s, hs⟩ := HasSubgradientAt.exists_coe hv
  have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 hu y
  have h2 := (hasSubgradientAt_iff_of_eq_coe hs).1 hv x
  rw [hs] at h1
  rw [hr] at h2
  have h1' := EReal.coe_le_coe_iff.1 h1
  have h2' := EReal.coe_le_coe_iff.1 h2
  have : ⟪x - y, u - v⟫_ℝ = -⟪y - x, u⟫_ℝ - ⟪x - y, v⟫_ℝ := by
    rw [inner_sub_right, ← neg_sub y x, inner_neg_left]
  linarith

/-- The sum of subgradients is a subgradient of the sum. The converse needs a constraint
qualification; see `subdifferential_add_convexIndicator`. -/
theorem HasSubgradientAt.add (hf : HasSubgradientAt f u x) (hg : HasSubgradientAt g v x) :
    HasSubgradientAt (f + g) (u + v) x := by
  obtain ⟨r, hr⟩ := hf.exists_coe
  obtain ⟨s, hs⟩ := hg.exists_coe
  have hfg : (f + g) x = ((r + s : ℝ) : EReal) := by simp [hr, hs]
  rw [hasSubgradientAt_iff_of_eq_coe hfg]
  intro y
  have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 hf y
  have h2 := (hasSubgradientAt_iff_of_eq_coe hs).1 hg y
  calc ((r + s + ⟪y - x, u + v⟫_ℝ : ℝ) : EReal)
      = ((r + ⟪y - x, u⟫_ℝ : ℝ) : EReal) + ((s + ⟪y - x, v⟫_ℝ : ℝ) : EReal) := by
        rw [← EReal.coe_add, inner_add_right]
        congr 1
        ring
    _ ≤ f y + g y := add_le_add h1 h2

section NormalCone

variable {C : Set H}

/-- The normal cone of `C` at `x`: empty if `x ∉ C`, and otherwise the vectors `u` with
`⟪y - x, u⟫ ≤ 0` for all `y ∈ C` [BC, Chapter 6]. -/
def normalCone (C : Set H) (x : H) : Set H := {u | x ∈ C ∧ ∀ y ∈ C, ⟪y - x, u⟫_ℝ ≤ 0}

@[simp]
theorem mem_normalCone : u ∈ normalCone C x ↔ x ∈ C ∧ ∀ y ∈ C, ⟪y - x, u⟫_ℝ ≤ 0 :=
  Iff.rfl

theorem normalCone_of_notMem (hx : x ∉ C) : normalCone C x = ∅ := by
  ext u
  simp [hx]

theorem zero_mem_normalCone (hx : x ∈ C) : 0 ∈ normalCone C x := by
  simp [hx]

theorem smul_mem_normalCone (hu : u ∈ normalCone C x) {c : ℝ} (hc : 0 ≤ c) :
    c • u ∈ normalCone C x := by
  refine ⟨hu.1, fun y hy ↦ ?_⟩
  rw [real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hu.2 y hy)

theorem add_mem_normalCone (hu : u ∈ normalCone C x) (hv : v ∈ normalCone C x) :
    u + v ∈ normalCone C x := by
  refine ⟨hu.1, fun y hy ↦ ?_⟩
  rw [inner_add_right]
  linarith [hu.2 y hy, hv.2 y hy]

/-- The subdifferential of the indicator function is the normal cone [BC, Chapter 16]. -/
theorem subdifferential_convexIndicator (C : Set H) (x : H) :
    subdifferential (convexIndicator C) x = normalCone C x := by
  ext u
  by_cases hx : x ∈ C
  · have h0 : convexIndicator C x = ((0 : ℝ) : EReal) := by simp [convexIndicator_of_mem hx]
    rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe h0]
    simp only [normalCone, mem_ofPred_eq, hx, true_and, zero_add]
    constructor
    · intro h y hy
      have := h y
      rw [convexIndicator_of_mem hy] at this
      exact_mod_cast this
    · intro h y
      by_cases hy : y ∈ C
      · rw [convexIndicator_of_mem hy]
        exact_mod_cast h y hy
      · rw [convexIndicator_of_notMem hy]
        exact le_top
  · simp only [mem_subdifferential, normalCone, mem_ofPred_eq, hx, false_and, iff_false]
    intro h
    exact hx (by simpa using h.mem_effectiveDomain)

theorem convex_normalCone (C : Set H) (x : H) : Convex ℝ (normalCone C x) :=
  subdifferential_convexIndicator C x ▸ convex_subdifferential _ x

theorem isClosed_normalCone (C : Set H) (x : H) : IsClosed (normalCone C x) :=
  subdifferential_convexIndicator C x ▸ isClosed_subdifferential _ x

end NormalCone

section Optimality

variable [CompleteSpace H]

/-- The separation argument behind the optimality condition: if a continuous convex `f` is
minimized on the convex set `D` at `x`, then some subgradient `v` of `f` at `x` satisfies
`⟪v, y - x⟫ ≥ 0` on `D`. Ported from `math-nonsmooth-optimality`, where `H = ℝⁿ`. -/
private theorem exists_subgradient_of_isMinOn {f : H → ℝ} {D : Set H}
    (hf : ConvexOn ℝ univ f) (hfc : Continuous f) (hD : Convex ℝ D) {x : H} (hx : x ∈ D)
    (hmin : ∀ y ∈ D, f x ≤ f y) :
    ∃ v : H, (∀ y, f x + ⟪v, y - x⟫_ℝ ≤ f y) ∧ ∀ y ∈ D, 0 ≤ ⟪v, y - x⟫_ℝ := by
  -- strict epigraph (open, convex) and the slice `D × {f x}` (convex)
  set S : Set (H × ℝ) := {p | f p.1 < p.2} with hS
  set T : Set (H × ℝ) := D ×ˢ ({f x} : Set ℝ) with hT
  have hSo : IsOpen S := isOpen_lt (hfc.comp continuous_fst) continuous_snd
  have hSc : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    simp only [hS, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    have h := hf.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at h
    refine lt_of_le_of_lt h ?_
    rcases ha.lt_or_eq with ha' | ha'
    · nlinarith [mul_lt_mul_of_pos_left hp ha', mul_le_mul_of_nonneg_left hq.le hb]
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hq
  have hTc : Convex ℝ T := hD.prod (convex_singleton _)
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro p hpS hpT
    rw [hT, mem_prod, mem_singleton_iff] at hpT
    have h1 : f p.1 < p.2 := hpS
    have h2 := hmin p.1 hpT.1
    linarith [hpT.2]
  obtain ⟨φ, u, hφS, hφT⟩ := geometric_hahn_banach_open hSc hSo hTc hdisj
  -- split the functional as `φ (y, r) = w y + r * α`
  set w : StrongDual ℝ H := φ.comp (ContinuousLinearMap.inl ℝ H ℝ) with hw
  set α : ℝ := φ ((0 : H), (1 : ℝ)) with hα
  have hsplit : ∀ y r, φ (y, r) = w y + r * α := by
    intro y r
    have : ((y, r) : H × ℝ) = (y, 0) + r • ((0 : H), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul, mul_comm]
    simp [hw]
  have hSy : ∀ y, ∀ ε > 0, w y + (f y + ε) * α < u := by
    intro y ε hε
    have := hφS (y, f y + ε) (by simp [hS, hε])
    rwa [hsplit] at this
  have hαneg : α < 0 := by
    have h1 := hSy x 1 one_pos
    have h2 := hφT (x, f x) (by simp [hT, hx])
    rw [hsplit] at h2
    nlinarith
  have hyu : ∀ y, w y + f y * α ≤ u := by
    intro y
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hε' : 0 < ε / -α := div_pos hε (neg_pos.mpr hαneg)
    have := hSy y (ε / -α) hε'
    have hα0 : α ≠ 0 := hαneg.ne
    have hc : (f y + ε / -α) * α = f y * α - ε := by
      field_simp
      ring
    linarith
  have hDu : ∀ d ∈ D, u ≤ w d + f x * α := by
    intro d hd
    have := hφT (d, f x) (by simp [hT, hd])
    rwa [hsplit] at this
  -- the subgradient
  refine ⟨(1 / -α) • (InnerProductSpace.toDual ℝ H).symm w, ?_, ?_⟩
  · intro y
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, map_sub]
    have h1 := hyu y
    have hux := hφT (x, f x) (by simp [hT, hx])
    rw [hsplit] at hux
    have key : w y - w x ≤ -α * (f y - f x) := by nlinarith
    have hpos : 0 < -α := neg_pos.mpr hαneg
    have h2 : (-α)⁻¹ * (w y - w x) ≤ f y - f x := by
      rw [inv_mul_le_iff₀ hpos]
      linarith
    simp only [one_div] at *
    linarith
  · intro d hd
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, map_sub]
    have h1 := hyu x
    have h2 := hDu d hd
    have hpos : 0 < 1 / -α := one_div_pos.mpr (neg_pos.mpr hαneg)
    exact mul_nonneg hpos.le (by linarith)

/-- **Optimality condition for nonsmooth convex problems**: for a continuous convex `f : H → ℝ`
and a convex set `C`, a point `x ∈ C` minimizes `f` on `C` iff there is a subgradient `u ∈ ∂f x`
with `-u ∈ N_C x`, that is, `0 ∈ ∂f x + N_C x`. Rockafellar proves this on `ℝⁿ` for proper
convex `f` under a relative interior condition [R, Section 27]. -/
theorem isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone {f : H → ℝ} {C : Set H}
    (hf : ConvexOn ℝ univ f) (hfc : Continuous f) (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔
      ∃ u ∈ subdifferential (fun y ↦ (f y : EReal)) x, -u ∈ normalCone C x := by
  simp only [mem_subdifferential, hasSubgradientAt_coe_iff, normalCone, mem_ofPred_eq,
    inner_neg_right, neg_nonpos, isMinOn_iff]
  constructor
  · intro hmin
    obtain ⟨v, hv, hvD⟩ := exists_subgradient_of_isMinOn hf hfc hC hx hmin
    refine ⟨v, fun y ↦ ?_, hx, fun y hy ↦ ?_⟩
    · rw [real_inner_comm]
      exact hv y
    · rw [real_inner_comm]
      exact hvD y hy
  · rintro ⟨u, hu, -, huC⟩ y hy
    linarith [hu y, huC y hy]

omit [CompleteSpace H] in
/-- The optimality condition in finite dimension, where convexity implies continuity. -/
theorem isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone_of_finiteDimensional
    [FiniteDimensional ℝ H] {f : H → ℝ} {C : Set H} (hf : ConvexOn ℝ univ f) (hC : Convex ℝ C)
    {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔
      ∃ u ∈ subdifferential (fun y ↦ (f y : EReal)) x, -u ∈ normalCone C x :=
  isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone hf
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hC hx

/-- A continuous convex function `f : H → ℝ` has a subgradient at every point
[BC, Chapter 16]. -/
theorem nonempty_subdifferential_of_continuous {f : H → ℝ} (hf : ConvexOn ℝ univ f)
    (hfc : Continuous f) (x : H) : (subdifferential (fun y ↦ (f y : EReal)) x).Nonempty := by
  obtain ⟨u, hu, -⟩ := (isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone hf hfc
    (convex_singleton x) (mem_singleton x)).1 (by simp [isMinOn_iff])
  exact ⟨u, hu⟩

/-- **Sum rule** with an indicator function [BC, Chapter 16]: for a continuous convex
`f : H → ℝ` and a convex set `C`, `∂(f + ι_C) x = ∂f x + N_C x` at every `x`. Both sides are
empty if `x ∉ C`. -/
theorem subdifferential_add_convexIndicator {f : H → ℝ} {C : Set H} (hf : ConvexOn ℝ univ f)
    (hfc : Continuous f) (hC : Convex ℝ C) (x : H) :
    subdifferential ((fun y ↦ (f y : EReal)) + convexIndicator C) x =
      subdifferential (fun y ↦ (f y : EReal)) x + normalCone C x := by
  by_cases hx : x ∉ C
  · have htop : ((fun y ↦ (f y : EReal)) + convexIndicator C) x = ⊤ := by simp [hx]
    rw [subdifferential_eq_empty_of_eq_top htop, normalCone_of_notMem hx, add_empty]
  rw [not_not] at hx
  ext u
  constructor
  · intro hu
    have hfx : ((fun y ↦ (f y : EReal)) + convexIndicator C) x = ((f x : ℝ) : EReal) := by
      simp [convexIndicator_of_mem hx]
    rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe hfx] at hu
    -- `x` minimizes `g y = f y - ⟪u, y⟫` on `C`
    set g : H → ℝ := fun y ↦ f y + innerSL ℝ (-u) y with hg
    have hgc : ConvexOn ℝ univ g := hf.add ((innerSL ℝ (-u)).toLinearMap.convexOn convex_univ)
    have hgcont : Continuous g := hfc.add (innerSL ℝ (-u)).continuous
    have hgmin : IsMinOn g C x := by
      rw [isMinOn_iff]
      intro y hy
      have h := hu y
      simp only [Pi.add_apply, convexIndicator_of_mem hy, add_zero] at h
      have h' := EReal.coe_le_coe_iff.1 h
      simp only [hg, innerSL_apply_apply, inner_neg_left]
      have : ⟪y - x, u⟫_ℝ = ⟪u, y⟫_ℝ - ⟪u, x⟫_ℝ := by
        rw [real_inner_comm, inner_sub_right]
      linarith
    obtain ⟨w, hw, hwC⟩ :=
      (isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone hgc hgcont hC hx).1 hgmin
    refine Set.mem_add.2 ⟨u + w, ?_, -w, hwC, by abel⟩
    rw [mem_subdifferential, hasSubgradientAt_coe_iff] at hw ⊢
    intro y
    have h := hw y
    simp only [hg, innerSL_apply_apply, inner_neg_left] at h
    have : ⟪y - x, u + w⟫_ℝ = ⟪u, y⟫_ℝ - ⟪u, x⟫_ℝ + ⟪y - x, w⟫_ℝ := by
      rw [inner_add_right, real_inner_comm, inner_sub_right]
    linarith
  · rintro hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 hu
    rw [← subdifferential_convexIndicator] at hb
    exact HasSubgradientAt.add ha hb

end Optimality

end ConvexAnalysis
