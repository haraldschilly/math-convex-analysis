/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.Subgradient

/-!
# The Fenchel conjugate

## Main definitions

* `ConvexAnalysis.fenchelConjugate f`: the Fenchel conjugate `f* u = ⨆ x, ⟪x, u⟫ - f x` of
  `f : H → EReal`, also called the Legendre–Fenchel transform.
* `ConvexAnalysis.supportFunction C`: the support function `σ_C u = ⨆ x ∈ C, ⟪x, u⟫`.

## Main results

* `ConvexAnalysis.inner_sub_le_fenchelConjugate`: the **Fenchel–Young inequality**
  `⟪x, u⟫ - f x ≤ f* u`, for every `f`.
* `ConvexAnalysis.convexFun_fenchelConjugate` and
  `ConvexAnalysis.lowerSemicontinuous_fenchelConjugate`: `f*` is convex and lower semicontinuous,
  for every `f`.
* `ConvexAnalysis.fenchelConjugate_fenchelConjugate_le`: `f** ≤ f`.
* `ConvexAnalysis.hasSubgradientAt_iff_fenchelConjugate_eq`: `u ∈ ∂f x` iff equality holds in
  Fenchel–Young, and then `x ∈ ∂f* u` (`ConvexAnalysis.HasSubgradientAt.fenchelConjugate`).
* Calculus: `fenchelConjugate_add_const`, `fenchelConjugate_add_inner`,
  `fenchelConjugate_comp_add_right`, `fenchelConjugate_const_mul`.
* Examples: `ι_C* = σ_C` (`fenchelConjugate_convexIndicator`), `(½‖·‖²)* = ½‖·‖²`
  (`fenchelConjugate_half_norm_sq`), `‖·‖* = ι_B` for the closed unit ball
  (`fenchelConjugate_norm`).

## Implementation notes

The difference `⟪x, u⟫ - f x` is taken in `EReal`, so a point with `f x = ⊤` contributes `⊥` and a
point with `f x = ⊥` makes `f* ≡ ⊤`. Fenchel–Young is stated with the difference, which holds for
every `f`; the form `⟪x, u⟫ ≤ f x + f* u` fails for `f ≡ ⊤`, where `f* ≡ ⊥` and `⊤ + ⊥ = ⊥`
(`DESIGN.md`, section 3). The biconjugate is `fenchelConjugate (fenchelConjugate f)`; the pairing
is symmetric, so no separate definition is needed.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapter 13.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Sections 12 and 13.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

section EReal

/-- For a real `a`, `a - b ≤ c ↔ a - c ≤ b` in `EReal`. -/
theorem coe_sub_le_comm {a : ℝ} {b c : EReal} : (a : EReal) - b ≤ c ↔ (a : EReal) - c ≤ b := by
  induction b using EReal.rec <;> induction c using EReal.rec <;>
    simp [EReal.sub_top, ← EReal.coe_sub]
  constructor <;> intro h <;> linarith

/-- `a - (b + c) = (a - c) - b` in `EReal`, for real `a` and `c`. -/
theorem coe_sub_add_coe {a c : ℝ} {b : EReal} :
    (a : EReal) - (b + c) = ((a - c : ℝ) : EReal) - b := by
  induction b using EReal.rec <;> simp [EReal.sub_top, ← EReal.coe_sub, ← EReal.coe_add]
  ring

/-- `(a - b) + c = (a + c) - b` in `EReal`, for real `a` and `c`. -/
theorem coe_sub_add_coe' {a c : ℝ} {b : EReal} :
    (a : EReal) - b + c = ((a + c : ℝ) : EReal) - b := by
  induction b using EReal.rec <;> simp [EReal.sub_top, ← EReal.coe_sub, ← EReal.coe_add]
  ring

end EReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}
  {u x : H}

/-- The **Fenchel conjugate** `f* u = ⨆ x, ⟪x, u⟫ - f x` [BC, Chapter 13], [R, Section 12]. -/
noncomputable def fenchelConjugate (f : H → EReal) (u : H) : EReal :=
  ⨆ x, ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x

/-- The **Fenchel–Young inequality** `⟪x, u⟫ - f x ≤ f* u`, for every `f`. -/
theorem inner_sub_le_fenchelConjugate (f : H → EReal) (x u : H) :
    ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x ≤ fenchelConjugate f u :=
  le_iSup (fun x ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x) x

theorem fenchelConjugate_le_iff {c : EReal} :
    fenchelConjugate f u ≤ c ↔ ∀ x, ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x ≤ c :=
  iSup_le_iff

/-- An affine function minus a constant in `EReal` is convex; for `c = ⊥` it is `⊤`, for `c = ⊤`
it is `⊥`. -/
theorem convexFun_inner_sub (x : H) (c : EReal) :
    ConvexFun (fun u ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - c) := by
  induction c using EReal.rec with
  | bot => simpa [EReal.coe_sub_bot] using (convexFun_top : ConvexFun fun _ : H ↦ (⊤ : EReal))
  | top => simpa [EReal.sub_top] using (convexFun_bot : ConvexFun fun _ : H ↦ (⊥ : EReal))
  | coe r =>
    have h : ConvexOn ℝ univ (fun u ↦ ⟪x, u⟫_ℝ - r) := by
      refine ⟨convex_univ, fun y _ z _ a b _ _ hab ↦ le_of_eq ?_⟩
      simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
      linear_combination r * hab
    simpa [← EReal.coe_sub] using convexFun_coe_iff.2 h

/-- An affine function minus a constant in `EReal` is continuous. -/
theorem continuous_inner_sub (x : H) (c : EReal) :
    Continuous (fun u ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - c) := by
  induction c using EReal.rec with
  | bot => simpa [EReal.coe_sub_bot] using continuous_const
  | top => simpa [EReal.sub_top] using continuous_const
  | coe r =>
    have h : Continuous fun u ↦ ((⟪x, u⟫_ℝ - r : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (f := fun u ↦ ⟪x, u⟫_ℝ - r) (by fun_prop)
    simpa [← EReal.coe_sub] using h

/-- The conjugate of any function is convex [BC, Chapter 13]. -/
theorem convexFun_fenchelConjugate (f : H → EReal) : ConvexFun (fenchelConjugate f) :=
  ConvexFun.iSup fun x ↦ convexFun_inner_sub x (f x)

/-- The conjugate of any function is lower semicontinuous [BC, Chapter 13]. -/
theorem lowerSemicontinuous_fenchelConjugate (f : H → EReal) :
    LowerSemicontinuous (fenchelConjugate f) :=
  lowerSemicontinuous_iSup fun x ↦ (continuous_inner_sub x (f x)).lowerSemicontinuous

/-- The biconjugate lies below the function: `f** ≤ f`. -/
theorem fenchelConjugate_fenchelConjugate_le (f : H → EReal) (x : H) :
    fenchelConjugate (fenchelConjugate f) x ≤ f x := by
  refine iSup_le fun u ↦ ?_
  rw [coe_sub_le_comm, real_inner_comm]
  exact inner_sub_le_fenchelConjugate f x u

/-- Conjugation reverses the order. -/
theorem fenchelConjugate_anti (h : ∀ x, f x ≤ g x) (u : H) :
    fenchelConjugate g u ≤ fenchelConjugate f u :=
  iSup_mono fun x ↦ EReal.sub_le_sub le_rfl (h x)

@[simp]
theorem fenchelConjugate_top : fenchelConjugate (fun _ : H ↦ (⊤ : EReal)) = fun _ ↦ ⊥ := by
  ext u
  simp [fenchelConjugate, EReal.sub_top]

/-- If `f` takes the value `⊥` somewhere, then `f* ≡ ⊤`. -/
theorem fenchelConjugate_eq_top_of_eq_bot (hx : f x = ⊥) (u : H) : fenchelConjugate f u = ⊤ :=
  top_le_iff.1 <| by
    simpa [hx, EReal.coe_sub_bot] using inner_sub_le_fenchelConjugate f x u

/-- If the domain of `f` is nonempty, then `f* > ⊥` everywhere. -/
theorem bot_lt_fenchelConjugate (hx : x ∈ effectiveDomain f) (u : H) :
    ⊥ < fenchelConjugate f u := by
  obtain ⟨t, ht⟩ := mem_effectiveDomain_iff_exists_le.1 hx
  refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate f x u)
  calc (⊥ : EReal) < ((⟪x, u⟫_ℝ - t : ℝ) : EReal) := EReal.bot_lt_coe _
    _ ≤ ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x := by
      rw [EReal.coe_sub]
      exact EReal.sub_le_sub le_rfl ht

/-- Subgradients through the conjugate: if `f x = r`, then `u ∈ ∂f x` iff `f* u ≤ ⟪x, u⟫ - r`. -/
theorem hasSubgradientAt_iff_fenchelConjugate_le {r : ℝ} (hr : f x = r) :
    HasSubgradientAt f u x ↔ fenchelConjugate f u ≤ ((⟪x, u⟫_ℝ - r : ℝ) : EReal) := by
  rw [hasSubgradientAt_iff_of_eq_coe hr, fenchelConjugate_le_iff]
  refine forall_congr' fun y ↦ ?_
  rw [coe_sub_le_comm, ← EReal.coe_sub]
  have e : r + ⟪y - x, u⟫_ℝ = ⟪y, u⟫_ℝ - (⟪x, u⟫_ℝ - r) := by
    rw [inner_sub_left]
    ring
  rw [e]

/-- **Equality in Fenchel–Young** [BC, Chapter 16]: if `f x = r`, then `u ∈ ∂f x` iff
`f* u = ⟪x, u⟫ - r`. -/
theorem hasSubgradientAt_iff_fenchelConjugate_eq {r : ℝ} (hr : f x = r) :
    HasSubgradientAt f u x ↔ fenchelConjugate f u = ((⟪x, u⟫_ℝ - r : ℝ) : EReal) := by
  refine ⟨fun h ↦ le_antisymm ((hasSubgradientAt_iff_fenchelConjugate_le hr).1 h) ?_,
    fun h ↦ (hasSubgradientAt_iff_fenchelConjugate_le hr).2 h.le⟩
  have h := inner_sub_le_fenchelConjugate f x u
  rwa [hr, ← EReal.coe_sub] at h

/-- At a subgradient, `f* u = ⟪x, u⟫ - f x`. -/
theorem HasSubgradientAt.fenchelConjugate_eq (h : HasSubgradientAt f u x) :
    fenchelConjugate f u = ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x := by
  obtain ⟨r, hr⟩ := h.exists_coe
  rw [(hasSubgradientAt_iff_fenchelConjugate_eq hr).1 h, hr, EReal.coe_sub]

/-- If `u ∈ ∂f x`, then `x ∈ ∂f* u`, for every `f`. The converse holds for proper lower
semicontinuous convex `f`. -/
theorem HasSubgradientAt.fenchelConjugate (h : HasSubgradientAt f u x) :
    HasSubgradientAt (fenchelConjugate f) x u := by
  obtain ⟨r, hr⟩ := h.exists_coe
  have hu := (hasSubgradientAt_iff_fenchelConjugate_eq hr).1 h
  rw [hasSubgradientAt_iff_of_eq_coe hu]
  intro v
  have hv := inner_sub_le_fenchelConjugate f x v
  rw [hr, ← EReal.coe_sub] at hv
  refine le_trans (le_of_eq ?_) hv
  congr 1
  rw [inner_sub_left, real_inner_comm x v, real_inner_comm x u]
  ring

/-- Conjugate of `f + c`: `(f + c)* = f* - c`. -/
theorem fenchelConjugate_add_const (f : H → EReal) (c : ℝ) (u : H) :
    fenchelConjugate (fun y ↦ f y + c) u = fenchelConjugate f u - c := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, ← addOrderIso_apply, fenchelConjugate,
    fenchelConjugate, (addOrderIso _).map_iSup]
  refine iSup_congr fun x ↦ ?_
  rw [addOrderIso_apply, coe_sub_add_coe, coe_sub_add_coe', ← sub_eq_add_neg]

/-- Conjugate of `f + ⟪a, ·⟫`: `(f + ⟪a, ·⟫)* u = f* (u - a)`. -/
theorem fenchelConjugate_add_inner (f : H → EReal) (a u : H) :
    fenchelConjugate (fun y ↦ f y + ⟪a, y⟫_ℝ) u = fenchelConjugate f (u - a) := by
  refine iSup_congr fun x ↦ ?_
  rw [coe_sub_add_coe, inner_sub_right, real_inner_comm a x]

/-- Conjugate of a translate: `(f (· + a))* u = f* u - ⟪a, u⟫`. -/
theorem fenchelConjugate_comp_add_right (f : H → EReal) (a u : H) :
    fenchelConjugate (fun y ↦ f (y + a)) u = fenchelConjugate f u - ⟪a, u⟫_ℝ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, ← addOrderIso_apply, fenchelConjugate,
    fenchelConjugate, (addOrderIso _).map_iSup,
    ← (Equiv.addRight a).iSup_comp (g := fun y ↦ addOrderIso _ (((⟪y, u⟫_ℝ : ℝ) : EReal) - f y))]
  refine iSup_congr fun x ↦ ?_
  rw [Equiv.coe_addRight, addOrderIso_apply, coe_sub_add_coe', inner_add_left]
  congr 2
  ring

/-- Conjugate of a positive multiple: `(c f)* u = c f* (u / c)` for `c > 0`. -/
theorem fenchelConjugate_const_mul {c : ℝ} (hc : 0 < c) (f : H → EReal) (u : H) :
    fenchelConjugate (fun y ↦ (c : EReal) * f y) u = c * fenchelConjugate f (c⁻¹ • u) := by
  rw [← mulOrderIso_apply hc, fenchelConjugate, fenchelConjugate, (mulOrderIso hc).map_iSup]
  refine iSup_congr fun x ↦ ?_
  rw [mulOrderIso_apply, EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le)
    (EReal.coe_ne_top c), ← EReal.coe_mul, real_inner_smul_right, mul_inv_cancel_left₀ hc.ne']

section Examples

/-- The **support function** `σ_C u = ⨆ x ∈ C, ⟪x, u⟫` of a set `C`. -/
noncomputable def supportFunction (C : Set H) (u : H) : EReal :=
  ⨆ x ∈ C, ((⟪x, u⟫_ℝ : ℝ) : EReal)

/-- The conjugate of the indicator of `C` is the support function of `C` [BC, Chapter 13]. -/
theorem fenchelConjugate_convexIndicator (C : Set H) :
    fenchelConjugate (convexIndicator C) = supportFunction C := by
  ext u
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · by_cases hx : x ∈ C
    · rw [convexIndicator_of_mem hx, sub_zero]
      exact le_iSup₂ (f := fun x (_ : x ∈ C) ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal)) x hx
    · rw [convexIndicator_of_notMem hx, EReal.sub_top]
      exact bot_le
  · refine le_trans (le_of_eq ?_) (inner_sub_le_fenchelConjugate _ x u)
    rw [convexIndicator_of_mem hx, sub_zero]

/-- `½‖·‖²` is its own conjugate [BC, Chapter 13]. -/
theorem fenchelConjugate_half_norm_sq :
    fenchelConjugate (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) =
      fun u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal) := by
  ext u
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [norm_sub_sq_real x u, sq_nonneg ‖x - u‖]
  · refine le_trans (le_of_eq ?_) (inner_sub_le_fenchelConjugate _ u u)
    rw [← EReal.coe_sub, real_inner_self_eq_norm_sq]
    congr 1
    ring

/-- The conjugate of the norm is the indicator of the closed unit ball [BC, Chapter 13]. -/
theorem fenchelConjugate_norm :
    fenchelConjugate (fun x : H ↦ (‖x‖ : EReal)) = convexIndicator (Metric.closedBall 0 1) := by
  ext u
  by_cases hu : ‖u‖ ≤ 1
  · rw [convexIndicator_of_mem (by simpa using hu)]
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · rw [← EReal.coe_sub, EReal.coe_nonpos]
      nlinarith [real_inner_le_norm x u, norm_nonneg x]
    · refine le_trans (le_of_eq ?_) (inner_sub_le_fenchelConjugate _ 0 u)
      simp
  · rw [convexIndicator_of_notMem (by simpa using hu)]
    rw [not_le] at hu
    have hu0 : 0 < ‖u‖ := one_pos.trans hu
    rw [EReal.eq_top_iff_forall_lt]
    intro M
    -- along `t • u`, the value `t ‖u‖ (‖u‖ - 1)` is unbounded
    set t := (|M| + 1) / (‖u‖ * (‖u‖ - 1))
    have hpos : 0 < ‖u‖ * (‖u‖ - 1) := mul_pos hu0 (by linarith)
    have ht : 0 < t := div_pos (by positivity) hpos
    refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate _ (t • u) u)
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg ht.le]
    have e : t * ‖u‖ ^ 2 - t * ‖u‖ = |M| + 1 := by
      rw [show t * ‖u‖ ^ 2 - t * ‖u‖ = t * (‖u‖ * (‖u‖ - 1)) by ring, div_mul_cancel₀ _ hpos.ne']
    rw [e]
    linarith [le_abs_self M]

end Examples

end ConvexAnalysis
