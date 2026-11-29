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

## Main results

* `ConvexAnalysis.exists_affine_sandwich`: the **sandwich theorem**. If `f + g ∘ A ≥ c` for convex
  `f : H → EReal`, `g : K → EReal`, a bounded linear map `A`, and `g` is bounded above near `A x₀`
  for a point `x₀ ∈ dom f`, then an affine function separates: there are `w : K` and `β : ℝ` with
  `β + ⟪z, w⟫ ≤ g z` for all `z` and `c - β - ⟪A y, w⟫ ≤ f y` for all `y`.
* `ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`: **strong Fenchel–Rockafellar
  duality** under the same qualification: some `w` attains
  `-f* (A† w) - g* (-w) = inf_x f x + g (A x)`; with
  `iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp` the dual value equals the primal value. No primal
  minimizer is needed.
* `ConvexAnalysis.hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq`: the primal–dual optimality
  conditions `A† w ∈ ∂f x`, `-w ∈ ∂g (A x)`, and `isMinOn_add_comp_iff`, the primal optimality
  condition.
* `ConvexAnalysis.iSup_neg_fenchelConjugate_sub_eq_iInf_add`: **Fenchel duality**, the case
  `A = id`.

## Implementation notes

The sandwich theorem separates the interior of `epi g` from the image under `A × id` of
`{(y, t) | f y ≤ c - t}`, as in the proof of the sum rule; the qualification makes the separating
functional non-vertical. Weak duality, `sup ≤ inf` for every `f`, `g` and `A`, is
`iSup_neg_fenchelConjugate_sub_le_iInf_add_comp` in `ConvexAnalysis.Conjugate`.

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 15, 19 and 27.
* [ET] I. Ekeland, R. Temam, *Convex Analysis and Variational Problems*, North-Holland, 1976,
  Chapter I.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 31.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {f : H → EReal} {g : K → EReal}

omit [CompleteSpace H] in
/-- **Sandwich theorem** (Borwein–Lewis; the continuity form of [ET, Chapter I]): if
`c ≤ f y + g (A y)` for all `y`, for convex `f`, `g`
with `g` bounded above near `A x₀` for some `x₀ ∈ dom f`, then there are `w` and `β` with
`β + ⟪z, w⟫ ≤ g z` for all `z` and `c - β - ⟪A y, w⟫ ≤ f y` for all `y`. -/
theorem exists_affine_sandwich (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) {c : ℝ}
    (hc : ∀ y, (c : EReal) ≤ f y + g (A y)) :
    ∃ w : K, ∃ β : ℝ, (∀ z, ((β + ⟪z, w⟫_ℝ : ℝ) : EReal) ≤ g z) ∧
      ∀ y, ((c - β - ⟪A y, w⟫_ℝ : ℝ) : EReal) ≤ f y := by
  -- `f` and `g` are greater than `⊥`
  have hb := fun y ↦ EReal.bot_lt_add_iff.1 ((EReal.bot_lt_coe c).trans_le (hc y))
  have hfb : ∀ y, ⊥ < f y := fun y ↦ (hb y).1
  have hint₀ : A x₀ ∈ interior (effectiveDomain g) := by
    rw [mem_interior_iff_mem_nhds]
    exact hM.mono fun z hz ↦ hz.trans_lt (EReal.coe_lt_top M)
  have hgb : ∀ z, ⊥ < g z := hg.bot_lt_of_mem_interior hint₀ (hb x₀).2
  -- the set below `c - f`, mapped to `K × ℝ`
  set B₀ : Set (H × ℝ) := {p | f p.1 ≤ ((c - p.2 : ℝ) : EReal)}
  have hB₀c : Convex ℝ B₀ := by
    intro p hp q hq s t hs ht hst
    have h := hf.apply_smul_add_smul_le (show f p.1 ≤ _ from hp) (show f q.1 ≤ _ from hq) hs ht hst
    show f (s • p + t • q).1 ≤ ((c - (s • p + t • q).2 : ℝ) : EReal)
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    refine h.trans_eq ?_
    congr 1
    obtain rfl : t = 1 - s := by linarith
    ring
  set L : H × ℝ →ₗ[ℝ] K × ℝ := (A : H →ₗ[ℝ] K).prodMap LinearMap.id
  have hL' : ∀ p : H × ℝ, L p = (A p.1, p.2) := fun p ↦ rfl
  set B : Set (K × ℝ) := L '' B₀
  have hBc : Convex ℝ B := hB₀c.linear_image L
  have hdisj : Disjoint (interior (epigraph g)) B := by
    rw [Set.disjoint_left]
    rintro _ hA ⟨⟨y, t⟩, hyB, rfl⟩
    rw [hL'] at hA
    have h1 : g (A y) < t := lt_of_mem_interior_epigraph hA
    have h2 : f y ≤ ((c - t : ℝ) : EReal) := hyB
    obtain ⟨r, hr⟩ : ∃ r : ℝ, g (A y) = r :=
      ⟨_, (EReal.coe_toReal (h1.trans (EReal.coe_lt_top t)).ne (hgb _).ne').symm⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, f y = s :=
      ⟨_, (EReal.coe_toReal (h2.trans_lt (EReal.coe_lt_top _)).ne (hfb y).ne').symm⟩
    have h3 := hc y
    rw [hr, EReal.coe_lt_coe_iff] at h1
    rw [hs, EReal.coe_le_coe_iff] at h2
    rw [hs, hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
    linarith
  have hint := mem_interior_epigraph_of_eventually_le hM (lt_add_one M)
  obtain ⟨φ, d, hφA, hφB⟩ := geometric_hahn_banach_open hg.interior isOpen_interior hBc hdisj
  have hφepi : ∀ p ∈ epigraph g, φ p ≤ d := by
    intro p hp
    have hcl : p ∈ closure (interior (epigraph g)) := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior hg ⟨_, hint⟩]
      exact subset_closure hp
    exact closure_minimal (fun q hq ↦ (hφA q hq).le)
      (isClosed_le φ.continuous continuous_const) hcl
  -- the functional is not vertical
  set T₀ : ℝ := c - (f x₀).toReal
  have hx₀B : ((A x₀, min T₀ (M + 1)) : K × ℝ) ∈ B := by
    refine ⟨(x₀, min T₀ (M + 1)), ?_, hL' _⟩
    show f x₀ ≤ ((c - min T₀ (M + 1) : ℝ) : EReal)
    rw [← EReal.coe_toReal (mem_effectiveDomain.1 hx₀).ne (hfb x₀).ne']
    exact EReal.coe_le_coe_iff.2 (by have := min_le_left T₀ (M + 1); linarith)
  have hφ0 : φ ((0 : K), (1 : ℝ)) < 0 := by
    have h1 := hφA _ hint
    have h2 := hφB _ hx₀B
    rw [strongDual_prod_apply φ] at h1 h2
    by_contra hα0
    rw [not_lt] at hα0
    have := mul_le_mul_of_nonneg_right (min_le_right T₀ (M + 1)) hα0
    linarith
  set α := φ ((0 : K), (1 : ℝ))
  set v := (InnerProductSpace.toDual ℝ K).symm (φ.comp (ContinuousLinearMap.inl ℝ K ℝ))
  have hsplit : ∀ z s, φ (z, s) = ⟪z, v⟫_ℝ + s * α := fun z s ↦ strongDual_prod_apply_eq_inner φ z s
  have hpos : 0 < -α := neg_pos.2 hφ0
  refine ⟨(-α)⁻¹ • v, (-α)⁻¹ * (-d), fun z ↦ ?_, fun y ↦ ?_⟩
  · rcases eq_or_ne (g z) ⊤ with h | h
    · rw [h]
      exact le_top
    obtain ⟨r, hr⟩ : ∃ r : ℝ, g z = r := ⟨_, (EReal.coe_toReal h (hgb z).ne').symm⟩
    have h1 := hφepi (z, r) (mem_epigraph.2 hr.le)
    rw [hsplit] at h1
    rw [hr, EReal.coe_le_coe_iff, real_inner_smul_right, ← mul_add, inv_mul_le_iff₀ hpos]
    nlinarith
  · rcases eq_or_ne (f y) ⊤ with h | h
    · rw [h]
      exact le_top
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f y = r := ⟨_, (EReal.coe_toReal h (hfb y).ne').symm⟩
    have hyB : ((A y, c - r) : K × ℝ) ∈ B :=
      ⟨(y, c - r), show f y ≤ ((c - (c - r) : ℝ) : EReal) by rw [hr, sub_sub_cancel], hL' _⟩
    have h1 := hφB _ hyB
    rw [hsplit] at h1
    rw [hr, EReal.coe_le_coe_iff, real_inner_smul_right]
    have h2 : c - r ≤ (-α)⁻¹ * (⟪A y, v⟫_ℝ - d) := by
      rw [le_inv_mul_iff₀ hpos]
      nlinarith
    have e : (-α)⁻¹ * (-d) = -((-α)⁻¹ * d) := by ring
    rw [mul_sub] at h2
    linarith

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

/-- **Strong Fenchel–Rockafellar duality** [BC, Chapter 15], [R, Section 31]: for convex `f`, `g`
with `g` bounded above near `A x₀` for some `x₀ ∈ dom f`, some `w` attains the primal value in the
dual problem: `-f* (A† w) - g* (-w) = inf_x f x + g (A x)`. No primal minimizer is needed; if the
primal value is `⊥`, weak duality makes every dual value `⊥`. -/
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

/-- Strong Fenchel–Rockafellar duality in finite dimension, with the qualification
`A x₀ ∈ interior (dom g)` for a point `x₀ ∈ dom f`. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_mem_interior [FiniteDimensional ℝ K]
    (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain f) (hAx₀ : A x₀ ∈ interior (effectiveDomain g)) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨M, hM⟩ := hg.exists_eventually_le_of_mem_interior hAx₀
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg A hx₀ hM

/-- A sum of two `EReal`s that is real has real summands. -/
theorem ereal_exists_coe_of_add_eq_coe {a b : EReal} {r : ℝ} (h : a + b = r) :
    ∃ a' b' : ℝ, a = a' ∧ b = b' := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all [← EReal.coe_add]

/-- **Primal–dual optimality conditions** [BC, Chapter 19], [R, Section 31]: at a point `x` with
finite primal value, `A† w ∈ ∂f x` and `-w ∈ ∂g (A x)` iff the dual value at `w` equals the primal
value at `x`; by weak duality such `x` and `w` then solve the primal and the dual problem. No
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
    have hs : fenchelConjugate f ((A†) w) ≠ ⊤ := by
      intro ht
      rw [ht, EReal.neg_top, EReal.bot_sub, ← EReal.coe_add] at h
      exact EReal.bot_ne_coe _ h
    have ht : fenchelConjugate g (-w) ≠ ⊤ := by
      intro ht
      rw [ht, EReal.sub_top, ← EReal.coe_add] at h
      exact EReal.bot_ne_coe _ h
    obtain ⟨s, es⟩ : ∃ s : ℝ, fenchelConjugate f ((A†) w) = s :=
      ⟨_, (EReal.coe_toReal hs ((EReal.bot_lt_coe _).trans_le h1).ne').symm⟩
    obtain ⟨t, et⟩ : ∃ t : ℝ, fenchelConjugate g (-w) = t :=
      ⟨_, (EReal.coe_toReal ht ((EReal.bot_lt_coe _).trans_le h2).ne').symm⟩
    rw [es, et, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    rw [es, EReal.coe_le_coe_iff] at h1
    rw [et, EReal.coe_le_coe_iff] at h2
    rw [es, et, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
    constructor <;> linarith

/-- **Primal optimality condition** under the qualification of strong duality [BC, Chapter 27]:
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

omit [CompleteSpace K] in
/-- **Fenchel duality** [BC, Chapter 15]: for convex `f`, `g : H → EReal` with `g` bounded above
near a point of `dom f`, some `w` attains `-f* w - g* (-w) = inf_x f x + g x`. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add {g : H → EReal} (hf : ConvexFun f)
    (hg : ConvexFun g) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 x₀, g z ≤ M) :
    ∃ w : H, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  have h := exists_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg (ContinuousLinearMap.id ℝ H)
    hx₀ hM
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using h

omit [CompleteSpace K] in
/-- **Fenchel duality**, zero gap: `sup_w -f* w - g* (-w) = inf_x f x + g x`. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add {g : H → EReal} (hf : ConvexFun f)
    (hg : ConvexFun g) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 x₀, g z ≤ M) :
    ⨆ w, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  have h := iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp hf hg (ContinuousLinearMap.id ℝ H)
    hx₀ hM
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using h

end ConvexAnalysis
