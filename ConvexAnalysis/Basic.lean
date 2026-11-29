/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Extended real valued functions

Functions of convex analysis take values in `EReal = [-∞, +∞]` (see `DESIGN.md`). This file
defines the basic notions for `f : E → EReal`.

## Main definitions

* `ConvexAnalysis.effectiveDomain f`: the points where `f < ⊤`.
* `ConvexAnalysis.IsProper f`: `f` never takes the value `⊥` and is somewhere less than `⊤`.
* `ConvexAnalysis.epigraph f`: the set `{(x, t) : E × ℝ | f x ≤ t}`.
* `ConvexAnalysis.ConvexFun f`: the epigraph of `f` is convex.
* `ConvexAnalysis.convexIndicator C`: the indicator function of convex analysis, `0` on `C` and
  `⊤` outside `C`.

## Main results

* `ConvexAnalysis.convexFun_coe_iff`: for a real valued `f`, `ConvexFun` agrees with Mathlib's
  `ConvexOn ℝ univ f`.
* `ConvexAnalysis.ConvexFun.convex_effectiveDomain`: the domain of a convex function is convex.
* `ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph`: `f` is lower semicontinuous iff its
  epigraph in `E × ℝ` is closed.
* `ConvexAnalysis.convexFun_convexIndicator_iff`: the indicator of `C` is convex iff `C` is convex.
* `ConvexAnalysis.lowerSemicontinuous_convexIndicator_iff`: the indicator of `C` is lower
  semicontinuous iff `C` is closed.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 1 and 8.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 4.
-/

@[expose] public section

open Set

namespace ConvexAnalysis

section Order

variable {α : Type*}

/-- The effective domain of `f`: the points where `f` takes a value less than `⊤`. -/
def effectiveDomain (f : α → EReal) : Set α := {x | f x < ⊤}

@[simp]
theorem mem_effectiveDomain {f : α → EReal} {x : α} : x ∈ effectiveDomain f ↔ f x < ⊤ :=
  Iff.rfl

/-- A function is proper if it never takes the value `⊥` and its effective domain is
nonempty. -/
@[mk_iff]
structure IsProper (f : α → EReal) : Prop where
  /-- The function is everywhere greater than `⊥`. -/
  bot_lt : ∀ x, ⊥ < f x
  /-- The function takes a value less than `⊤` somewhere. -/
  nonempty_effectiveDomain : (effectiveDomain f).Nonempty

theorem IsProper.ne_bot {f : α → EReal} (hf : IsProper f) (x : α) : f x ≠ ⊥ :=
  (hf.bot_lt x).ne'

/-- The epigraph of `f`: the points `(x, t)` of `α × ℝ` with `f x ≤ t`. Only real heights `t` are
used, as in [R, Section 4]. -/
def epigraph (f : α → EReal) : Set (α × ℝ) := {p | f p.1 ≤ p.2}

@[simp]
theorem mem_epigraph {f : α → EReal} {p : α × ℝ} : p ∈ epigraph f ↔ f p.1 ≤ p.2 :=
  Iff.rfl

/-- A point is in the effective domain iff `f` is below some real number there. -/
theorem mem_effectiveDomain_iff_exists_le {f : α → EReal} {x : α} :
    x ∈ effectiveDomain f ↔ ∃ t : ℝ, f x ≤ t := by
  rw [mem_effectiveDomain]
  constructor
  · intro h
    obtain ⟨t, ht, -⟩ := EReal.lt_iff_exists_real_btwn.1 h
    exact ⟨t, ht.le⟩
  · rintro ⟨t, ht⟩
    exact ht.trans_lt (EReal.coe_lt_top t)

/-- The effective domain is the projection of the epigraph. -/
theorem effectiveDomain_eq_image_epigraph (f : α → EReal) :
    effectiveDomain f = Prod.fst '' epigraph f := by
  ext x
  rw [mem_effectiveDomain_iff_exists_le]
  simp

/-- The epigraph of a real valued function, seen as an `EReal` valued function. -/
theorem epigraph_coe (f : α → ℝ) :
    epigraph (fun x ↦ (f x : EReal)) = {p : α × ℝ | p.1 ∈ univ ∧ f p.1 ≤ p.2} := by
  ext p
  simp [EReal.coe_le_coe_iff]

end Order

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A function `f : E → EReal` is convex if its epigraph is a convex subset of `E × ℝ`
[R, Section 4], [BC, Chapter 8]. -/
def ConvexFun (f : E → EReal) : Prop := Convex ℝ (epigraph f)

/-- For a real valued function, `ConvexFun` is Mathlib's `ConvexOn ℝ univ`. -/
theorem convexFun_coe_iff {f : E → ℝ} :
    ConvexFun (fun x ↦ (f x : EReal)) ↔ ConvexOn ℝ univ f := by
  rw [ConvexFun, epigraph_coe, convexOn_iff_convex_epigraph]

/-- The convexity inequality, for real upper bounds `t ≥ f x` and `s ≥ f y`. -/
theorem ConvexFun.le_of_le {f : E → EReal} (hf : ConvexFun f) {x y : E} {t s : ℝ}
    (hx : f x ≤ t) (hy : f y ≤ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ ((a * t + b * s : ℝ) : EReal) := by
  have h := hf (x := (x, t)) (y := (y, s)) hx hy ha hb hab
  simpa using h

/-- The effective domain of a convex function is convex. -/
theorem ConvexFun.convex_effectiveDomain {f : E → EReal} (hf : ConvexFun f) :
    Convex ℝ (effectiveDomain f) := by
  rw [effectiveDomain_eq_image_epigraph]
  exact hf.linear_image (LinearMap.fst ℝ E ℝ)

end Convex

section Topology

variable {α : Type*} [TopologicalSpace α]

/-- `f` is lower semicontinuous iff its epigraph in `α × ℝ` is closed [BC, Chapter 1]. -/
theorem lowerSemicontinuous_iff_isClosed_epigraph {f : α → EReal} :
    LowerSemicontinuous f ↔ IsClosed (epigraph f) := by
  constructor
  · intro hf
    have h := (_root_.lowerSemicontinuous_iff_isClosed_epigraph.1 hf).preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
    exact h
  · intro h
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    -- sublevel sets at real heights are slices of the epigraph
    have hreal : ∀ t : ℝ, IsClosed (f ⁻¹' Iic (t : EReal)) := fun t ↦
      h.preimage (continuous_id.prodMk continuous_const : Continuous fun x : α ↦ (x, t))
    intro y
    induction y with
    | bot =>
      have : f ⁻¹' Iic (⊥ : EReal) = ⋂ n : ℕ, f ⁻¹' Iic ((-(n : ℝ) : ℝ) : EReal) := by
        ext x
        simp only [mem_preimage, mem_Iic, le_bot_iff, mem_iInter]
        constructor
        · intro hx n
          simp [hx]
        · intro hx
          by_contra hne
          obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) < f x := by
            obtain ⟨r, -, hr⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 hne)
            exact ⟨r, hr⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (-r)
          have hlt : ((-(n : ℝ) : ℝ) : EReal) < r := EReal.coe_lt_coe_iff.2 (by linarith)
          exact lt_irrefl _ (((hx n).trans_lt hlt).trans hr)
      rw [this]
      exact isClosed_iInter fun n ↦ hreal _
    | coe t => exact hreal t
    | top => simp

end Topology

section Indicator

variable {E : Type*}

/-- The indicator function of convex analysis: `0` on `C` and `⊤` outside `C`. It is Mathlib's
`Set.indicator` of the complement with the constant `⊤`. -/
noncomputable def convexIndicator (C : Set E) : E → EReal := Cᶜ.indicator fun _ ↦ ⊤

theorem convexIndicator_of_mem {C : Set E} {x : E} (hx : x ∈ C) : convexIndicator C x = 0 := by
  simp [convexIndicator, hx]

theorem convexIndicator_of_notMem {C : Set E} {x : E} (hx : x ∉ C) :
    convexIndicator C x = ⊤ := by
  simp [convexIndicator, hx]

@[simp]
theorem epigraph_convexIndicator (C : Set E) :
    epigraph (convexIndicator C) = C ×ˢ Ici (0 : ℝ) := by
  ext ⟨x, t⟩
  by_cases hx : x ∈ C
  · simp [convexIndicator_of_mem hx, hx, EReal.coe_nonneg]
  · simp [convexIndicator_of_notMem hx, hx]

@[simp]
theorem effectiveDomain_convexIndicator (C : Set E) : effectiveDomain (convexIndicator C) = C := by
  ext x
  by_cases hx : x ∈ C
  · simp [convexIndicator_of_mem hx, hx]
  · simp [convexIndicator_of_notMem hx, hx]

theorem isProper_convexIndicator_iff {C : Set E} : IsProper (convexIndicator C) ↔ C.Nonempty := by
  refine ⟨fun h ↦ effectiveDomain_convexIndicator C ▸ h.nonempty_effectiveDomain, fun h ↦ ?_⟩
  refine ⟨fun x ↦ ?_, by simpa using h⟩
  by_cases hx : x ∈ C
  · simp [convexIndicator_of_mem hx]
  · simp [convexIndicator_of_notMem hx]

theorem convexFun_convexIndicator_iff [AddCommGroup E] [Module ℝ E] {C : Set E} :
    ConvexFun (convexIndicator C) ↔ Convex ℝ C := by
  refine ⟨fun h ↦ effectiveDomain_convexIndicator C ▸ h.convex_effectiveDomain, fun h ↦ ?_⟩
  rw [ConvexFun, epigraph_convexIndicator]
  exact h.prod (convex_Ici 0)

theorem lowerSemicontinuous_convexIndicator_iff [TopologicalSpace E] {C : Set E} :
    LowerSemicontinuous (convexIndicator C) ↔ IsClosed C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isOpen_compl.lowerSemicontinuous_indicator le_top⟩
  have h0 := h.isClosed_preimage 0
  convert h0 using 1
  ext x
  by_cases hx : x ∈ C
  · simp [convexIndicator_of_mem hx, hx]
  · simp [convexIndicator_of_notMem hx, hx]

end Indicator

end ConvexAnalysis
