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
* `ConvexAnalysis.isMinOn_add_comp_iff`: the primal optimality condition `-A† w ∈ ∂f x` for some
  `w ∈ ∂g (A x)`.
* `ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich`,
  `ConvexAnalysis.iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists` and
  `ConvexAnalysis.isMinOn_add_comp_iff_of_subdifferential_eq`: the steps that all qualification
  conditions share, from affine minorants to dual attainment, from there to a zero gap, and from the
  sum rule to the optimality condition.
* `ConvexAnalysis.iSup_neg_fenchelConjugate_sub_eq_iInf_add`: **Fenchel duality**, the case
  `A = id`.

## Implementation notes

Strong duality follows from the sandwich theorem `ConvexAnalysis.exists_affine_sandwich` of
`ConvexAnalysis.SumRule`, applied to the infimum `c` of `f + g ∘ A`. Weak duality, `sup ≤ inf` for
every `f`, `g` and `A`, is `ConvexAnalysis.iSup_neg_fenchelConjugate_sub_le_iInf_add_comp` in
`ConvexAnalysis.Conjugate`, and so are the primal–dual optimality conditions
`ConvexAnalysis.hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq` ([BC, Theorem 19.1][BC]), which
need no convexity.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 15, 19 and 27.
* [I. Ekeland, R. Temam, *Convex Analysis and Variational Problems*][ET], North-Holland, 1976,
  Chapter I.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorem 31.1 and
  Corollary 31.2.1.

## Tags

Fenchel–Rockafellar duality, Fenchel duality, strong duality, conjugate function, primal–dual
optimality conditions
-/

public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : K → EReal}

section Complete

variable [CompleteSpace K]

/-- **From an affine sandwich to strong duality**: suppose that some `x₀ ∈ dom f` has `A x₀ ∈ dom g`
and that every real lower bound `c` of `f + g ∘ A` admits `w` and `β` with `β + ⟪·, w⟫ ≤ g` and
`c - β - ⟪A ·, w⟫ ≤ f`. Then some `w` attains the primal value in the dual problem,
`-f* (A† w) - g* (-w) = inf_x f x + g (A x)`. This is the last step in the proof of
[BC, Theorem 15.23][BC], shared by the continuity form
(`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`) and the forms with polyhedral
terms and with relative interiors in `ConvexAnalysis.PolyhedralQualification`. No convexity is
needed. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich (A : H →L[ℝ] K)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) (hAx₀ : A x₀ ∈ effectiveDomain g)
    (h : ∀ c : ℝ, (∀ y, (c : EReal) ≤ f y + g (A y)) → ∃ (w : K) (β : ℝ),
      (∀ z, ((β + ⟪z, w⟫_ℝ : ℝ) : EReal) ≤ g z) ∧
        ∀ y, ((c - β - ⟪A y, w⟫_ℝ : ℝ) : EReal) ≤ f y) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  rcases eq_bot_or_bot_lt (⨅ x, f x + g (A x)) with hbot | hbot
  · refine ⟨0, ?_⟩
    rw [hbot, ← le_bot_iff, ← hbot]
    exact le_iInf fun x ↦ neg_fenchelConjugate_sub_le_add_comp f g A x 0
  set P := ⨅ x, f x + g (A x)
  have htop : P < ⊤ := (iInf_le _ x₀).trans_lt (EReal.add_lt_top hx₀.ne hAx₀.ne)
  obtain ⟨c, hcP⟩ : ∃ c : ℝ, P = c := ⟨_, (EReal.coe_toReal htop.ne hbot.ne').symm⟩
  obtain ⟨w, β, hg', hf'⟩ := h c fun y ↦ hcP ▸ iInf_le _ y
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

/-- **From dual attainment to a zero duality gap**: if some `w` attains the primal value in the dual
problem, the dual value equals the primal value, by weak duality. Shared by all qualification
conditions; no convexity is needed. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists (A : H →L[ℝ] K)
    (h : ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x)) :
    ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨w, hw⟩ := h
  exact le_antisymm (iSup_neg_fenchelConjugate_sub_le_iInf_add_comp f g A)
    (hw ▸ le_iSup (fun w ↦ -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)) w)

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
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich A hx₀
    (hM.self_of_nhds.trans_lt (EReal.coe_lt_top M))
    fun _ hc ↦ exists_affine_sandwich hf hg A hx₀ hM hc

/-- **Zero duality gap**: under the qualification of
`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`, the dual value equals the primal value. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp (hf : ConvexFun f) (hg : ConvexFun g)
    (A : H →L[ℝ] K) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) :
    ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) :=
  iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists A
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg A hx₀ hM)

/-- Strong Fenchel–Rockafellar duality with the qualification that `g` is continuous at `A x₀`,
for a point `x₀ ∈ dom f` with `A x₀ ∈ dom g`. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_continuousAt (hf : ConvexFun f)
    (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f)
    (hAx₀ : A x₀ ∈ effectiveDomain g) (hgc : ContinuousAt g (A x₀)) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hgc.upperSemicontinuousAt hAx₀
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg A hx₀ hM

/-- **From the sum rule to the optimality condition**: if some `x₀ ∈ dom f` has `A x₀ ∈ dom g` and
`∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))`, then `x` minimizes `f + g ∘ A` (with a value greater than
`⊥`) iff `-A† w ∈ ∂f x` for some `w ∈ ∂g (A x)`. This is the step from [BC, Theorem 16.47][BC] to
[BC, Theorem 27.2][BC], shared by all qualification conditions. -/
theorem isMinOn_add_comp_iff_of_subdifferential_eq (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain f) (hAx₀ : A x₀ ∈ effectiveDomain g) {x : H}
    (hx : ⊥ < f x + g (A x)) (h : subdifferential (f + g ∘ A) x =
      subdifferential f x + (A†) '' subdifferential g (A x)) :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  have key : IsMinOn (f + g ∘ A) univ x ↔ (0 : H) ∈ subdifferential (f + g ∘ A) x := by
    rw [mem_subdifferential, hasSubgradientAt_zero_iff]
    exact ⟨fun h ↦ ⟨(h (mem_univ x₀)).trans_lt (EReal.add_lt_top hx₀.ne hAx₀.ne), hx, h⟩,
      fun h ↦ h.2.2⟩
  rw [key, h]
  constructor
  · rintro ⟨v, hv, _, ⟨w, hw, rfl⟩, h0⟩
    exact ⟨w, hw, by rwa [← eq_neg_of_add_eq_zero_left h0]⟩
  · rintro ⟨w, hw, hv⟩
    exact ⟨_, hv, _, ⟨w, hw, rfl⟩, neg_add_cancel _⟩

/-- **Primal optimality condition** under the qualification of strong duality [BC, Theorem 27.2][BC]
(there for lower semicontinuous `f`, `g` under interiority conditions):
`x` minimizes `f + g ∘ A` (with a value greater than `⊥`) iff `-A† w ∈ ∂f x` for some
`w ∈ ∂g (A x)`. -/
theorem isMinOn_add_comp_iff (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) {x : H}
    (hx : ⊥ < f x + g (A x)) :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x :=
  isMinOn_add_comp_iff_of_subdifferential_eq A hx₀
    (hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)) hx
    (subdifferential_add_comp_continuousLinearMap_of_eventually_le hf hg A hx₀ hM x)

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
