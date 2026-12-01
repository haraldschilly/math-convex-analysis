/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Conjugate
public import ConvexAnalysis.SumRule

/-!
# Fenchel–Rockafellar duality

Strong duality for the primal problem `inf_x f x + g (A x)` and its Fenchel–Rockafellar dual
`sup_w -f* (A† w) - g* (-w)`, for convex `f : H → EReal`, `g : K → EReal` and a bounded linear map
`A : H →L[ℝ] K` between real Hilbert spaces, under a continuity qualification; the dual problem is
solvable, and no primal minimizer is needed.

## Main statements

* `ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`: **strong Fenchel–Rockafellar
  duality** for convex `f : H → EReal`, `g : K → EReal` and a bounded linear map `A`, if `g` is
  bounded above near `A x₀` for a point `x₀ ∈ dom f`: some `w` attains
  `-f* (A† w) - g* (-w) = inf_x f x + g (A x)`; with
  `ConvexAnalysis.iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp` the dual value equals the primal
  value. No primal minimizer is needed.
* `ConvexAnalysis.hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq`: the primal–dual optimality
  conditions `A† w ∈ ∂f x`, `-w ∈ ∂g (A x)`, and `ConvexAnalysis.isMinOn_add_comp_iff`, the primal
  optimality condition.
* `ConvexAnalysis.iSup_neg_fenchelConjugate_sub_eq_iInf_add`: **Fenchel duality**, the case
  `A = id`.

## Implementation notes

Strong duality follows from the sandwich theorem `ConvexAnalysis.exists_affine_sandwich` of
`ConvexAnalysis.SumRule`, applied to the infimum `c` of `f + g ∘ A`. Weak duality, `sup ≤ inf` for
every `f`, `g` and `A`, is `ConvexAnalysis.iSup_neg_fenchelConjugate_sub_le_iInf_add_comp` in
`ConvexAnalysis.Conjugate`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 15, 19 and 27.
* [I. Ekeland, R. Temam, *Convex Analysis and Variational Problems*][ET], North-Holland, 1976,
  Chapter I.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 31.1 and
  31.3, Corollary 31.2.1.

## Tags

Fenchel–Rockafellar duality, Fenchel duality, strong duality, conjugate function, primal–dual
optimality conditions
-/

public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : K → EReal}

section Complete

variable [CompleteSpace K]

/-- Strong duality when the primal value is greater than `⊥`; see
`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`. -/
private theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_bot_lt (hf : ConvexFun f)
    (hg : ConvexFun g)
    (A : H →L[ℝ] K) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) (hbot : ⊥ < ⨅ x, f x + g (A x)) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  set P := ⨅ x, f x + g (A x)
  have htop : P < ⊤ := (iInf_le _ x₀).trans_lt (EReal.add_lt_top hx₀.ne
    (hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)).ne)
  obtain ⟨c, hcP⟩ : ∃ c : ℝ, P = c := ⟨_, (EReal.coe_toReal htop.ne hbot.ne').symm⟩
  have hc : ∀ y, (c : EReal) ≤ f y + g (A y) := fun y ↦ hcP ▸ iInf_le _ y
  obtain ⟨w, β, hg', hf'⟩ := exists_affine_sandwich hf hg A hx₀ hM hc
  refine ⟨-w, le_antisymm (le_iInf fun x ↦ neg_fenchelConjugate_sub_le_add_comp f g A x (-w)) ?_⟩
  have h1 : fenchelConjugate f ((A†) (-w)) ≤ ((β - c : ℝ) : EReal) := by
    refine fenchelConjugate_le_iff.2 fun y ↦ ?_
    rw [map_neg, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, ereal_sub_le_comm,
      ← EReal.coe_sub]
    refine le_trans (le_of_eq ?_) (hf' y)
    congr 1
    ring
  have h2 : fenchelConjugate g (-(-w)) ≤ ((-β : ℝ) : EReal) := by
    rw [neg_neg]
    refine fenchelConjugate_le_iff.2 fun z ↦ ?_
    rw [ereal_sub_le_comm, ← EReal.coe_sub]
    refine le_trans (le_of_eq ?_) (hg' z)
    congr 1
    ring
  have h1' := EReal.neg_le_neg_iff.2 h1
  have h2' := EReal.neg_le_neg_iff.2 h2
  rw [← EReal.coe_neg, neg_sub] at h1'
  rw [← EReal.coe_neg, neg_neg] at h2'
  rw [hcP, sub_eq_add_neg]
  calc (c : EReal) = ((c - β : ℝ) : EReal) + ((β : ℝ) : EReal) := by
        rw [← EReal.coe_add, sub_add_cancel]
    _ ≤ _ := add_le_add h1' h2'

/-- **Strong Fenchel–Rockafellar duality** [BC, Theorem 15.23][BC], [R, Corollary 31.2.1][R]
([R, Theorem 31.1][R] for `A = id`): for convex
`f`, `g` with `g` bounded above near `A x₀` for some `x₀ ∈ dom f`, some `w` attains the primal value
in the dual problem: `-f* (A† w) - g* (-w) = inf_x f x + g (A x)`. No primal minimizer is needed; if
the primal value is `⊥`, weak duality makes every dual value `⊥`. [BC] assumes `f`, `g` proper,
lower semicontinuous and convex with `0 ∈ sri (dom g - A (dom f))`; here `f` and `g` need not be
lower semicontinuous, and the qualification is that `g` is bounded above near a point of
`A (dom f)`, a continuity condition as in [BC, Proposition 15.24][BC]. Rockafellar works on `ℝⁿ`
with closed `f`, `g` and a relative interior condition. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp (hf : ConvexFun f) (hg : ConvexFun g)
    (A : H →L[ℝ] K) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  rcases eq_bot_or_bot_lt (⨅ x, f x + g (A x)) with h | h
  · refine ⟨0, ?_⟩
    rw [h, ← le_bot_iff, ← h]
    exact le_iInf fun x ↦ neg_fenchelConjugate_sub_le_add_comp f g A x 0
  · exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_bot_lt hf hg A hx₀ hM h

/-- **Zero duality gap**: under the qualification of
`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`, the dual value equals the primal value. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp (hf : ConvexFun f) (hg : ConvexFun g)
    (A : H →L[ℝ] K) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) :
    ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨w, hw⟩ := exists_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg A hx₀ hM
  exact le_antisymm (iSup_neg_fenchelConjugate_sub_le_iInf_add_comp f g A)
    (hw ▸ le_iSup (fun w ↦ -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)) w)

/-- Strong Fenchel–Rockafellar duality with the qualification that `g` is continuous at `A x₀`,
for a point `x₀ ∈ dom f` with `A x₀ ∈ dom g`. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_continuousAt (hf : ConvexFun f)
    (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f)
    (hAx₀ : A x₀ ∈ effectiveDomain g) (hgc : ContinuousAt g (A x₀)) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hgc.upperSemicontinuousAt hAx₀
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg A hx₀ hM

/-- **Primal–dual optimality conditions** [BC, Theorem 19.1][BC], the Kuhn–Tucker conditions of
[R, Theorem 31.3][R]: at a point `x`
with finite primal value, `A† w ∈ ∂f x` and `-w ∈ ∂g (A x)` iff the dual value at `w` equals the
primal value at `x`; by weak duality such `x` and `w` then solve the primal and the dual problem. No
convexity is needed. -/
theorem hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq (A : H →L[ℝ] K) {x : H} {w : K}
    {r : ℝ} (hr : f x + g (A x) = r) :
    HasSubgradientAt f ((A†) w) x ∧ HasSubgradientAt g (-w) (A x) ↔
      -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = f x + g (A x) := by
  obtain ⟨a, c, ha, hc⟩ := ereal_exists_coe_of_add_eq_coe hr
  rw [hasSubgradientAt_iff_fenchelConjugate_eq ha, hasSubgradientAt_iff_fenchelConjugate_eq hc,
    ha, hc, ContinuousLinearMap.adjoint_inner_right, inner_neg_right]
  have h1 := inner_sub_le_fenchelConjugate f x ((A†) w)
  have h2 := inner_sub_le_fenchelConjugate g (A x) (-w)
  rw [ha, ← EReal.coe_sub, ContinuousLinearMap.adjoint_inner_right] at h1
  rw [hc, ← EReal.coe_sub, inner_neg_right] at h2
  constructor
  · rintro ⟨e1, e2⟩
    rw [e1, e2, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    ring
  · intro h
    rw [sub_eq_add_neg, ← EReal.coe_add] at h
    obtain ⟨s, t, hs, ht⟩ := ereal_exists_coe_of_add_eq_coe h
    rw [hs, ht, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    rw [← neg_neg (fenchelConjugate f _), hs, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h1
    rw [← neg_neg (fenchelConjugate g _), ht, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h2
    rw [← neg_neg (fenchelConjugate f _), hs, ← neg_neg (fenchelConjugate g _), ht,
      ← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
    constructor <;> linarith

/-- **Primal optimality condition** under the qualification of strong duality [BC, Theorem 27.2][BC]
(there for lower semicontinuous `f`, `g` under interiority conditions):
`x` minimizes `f + g ∘ A` (with a value greater than `⊥`) iff `-A† w ∈ ∂f x` for some
`w ∈ ∂g (A x)`. -/
theorem isMinOn_add_comp_iff (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) {x : H}
    (hx : ⊥ < f x + g (A x)) :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  have hdom : (f + g ∘ A) x₀ < ⊤ := EReal.add_lt_top hx₀.ne
    (hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)).ne
  have key : IsMinOn (f + g ∘ A) univ x ↔ (0 : H) ∈ subdifferential (f + g ∘ A) x := by
    rw [mem_subdifferential, hasSubgradientAt_zero_iff]
    exact ⟨fun h ↦ ⟨(h (mem_univ x₀)).trans_lt hdom, hx, h⟩, fun h ↦ h.2.2⟩
  rw [key, subdifferential_add_comp_continuousLinearMap_of_eventually_le hf hg A hx₀ hM]
  constructor
  · rintro ⟨v, hv, _, ⟨w, hw, rfl⟩, h0⟩
    exact ⟨w, hw, by rwa [← eq_neg_of_add_eq_zero_left h0]⟩
  · rintro ⟨w, hw, hv⟩
    exact ⟨_, hv, _, ⟨w, hw, rfl⟩, neg_add_cancel _⟩

end Complete

/-- Strong Fenchel–Rockafellar duality in finite dimension, with the qualification
`A x₀ ∈ interior (dom g)` for a point `x₀ ∈ dom f`. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_mem_interior [FiniteDimensional ℝ K]
    (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain f) (hAx₀ : A x₀ ∈ interior (effectiveDomain g)) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨M, hM⟩ := hg.exists_eventually_le_of_mem_interior hAx₀
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg A hx₀ hM

/-- **Fenchel duality** [BC, Proposition 15.13][BC]: for convex `f`, `g : H → EReal` with `g`
bounded above near a point of `dom f`, some `w` attains `-f* w - g* (-w) = inf_x f x + g x`. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add {g : H → EReal} (hf : ConvexFun f)
    (hg : ConvexFun g) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 x₀, g z ≤ M) :
    ∃ w : H, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  have h := exists_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg (ContinuousLinearMap.id ℝ H)
    hx₀ hM
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using h

/-- **Fenchel duality**, zero gap: `sup_w -f* w - g* (-w) = inf_x f x + g x`. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add {g : H → EReal} (hf : ConvexFun f)
    (hg : ConvexFun g) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 x₀, g z ≤ M) :
    ⨆ w, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  have h := iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg (ContinuousLinearMap.id ℝ H)
    hx₀ hM
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using h

end ConvexAnalysis
