/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.FenchelRockafellar
public import ConvexAnalysis.InfimalConvolution

/-!
# Calculus of conjugates

More rules for the Fenchel conjugate of `f : H → EReal` on a real Hilbert space: reflection and
scaling of the argument, sublinearity and additivity of support functions, and, under a
continuity qualification, the conjugate of `f + g ∘ A` for a bounded linear map `A`,
`(f + g ∘ A)* u = min_w f* (u - A† w) + g* w`, with its special cases, the conjugate of a sum
`(f + g)* = f* □ g*` and the conjugate of a composition `(g ∘ A)* u = min {g* w | A† w = u}`.
The infimal convolution and the conjugate formulas that need no duality are in
`ConvexAnalysis.InfimalConvolution`.

## Main statements

* `ConvexAnalysis.fenchelConjugate_comp_neg`: `(f ∘ (-·))* = f* ∘ (-·)`.
* `ConvexAnalysis.fenchelConjugate_comp_smul`: `(f (c • ·))* = f* (c⁻¹ • ·)` for `c ≠ 0`, and
  `ConvexAnalysis.fenchelConjugate_const_mul_comp_smul`: `(c f (c⁻¹ • ·))* = c f*` for `c > 0`.
* `ConvexAnalysis.ConvexFun.add_inner`, `ConvexAnalysis.LowerSemicontinuous.add_inner`,
  `ConvexAnalysis.effectiveDomain_add_inner`: the tilted function `f + ⟪a, ·⟫`.
* `ConvexAnalysis.supportFunction_apply_add_le`: support functions are subadditive (with
  `ConvexAnalysis.supportFunction_smul`, sublinear), and
  `ConvexAnalysis.supportFunction_add`: `σ_{C + D} = σ_C + σ_D`.
* `ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add` and
  `ConvexAnalysis.fenchelConjugate_add_comp_eq_iInf`: the **conjugate of `f + g ∘ A`**,
  `(f + g ∘ A)* u = ⨅ w, f* (u - A† w) + g* w` with the infimum attained, for convex `f`, `g` with
  `g` bounded above near a point of `A (dom f)`.
* `ConvexAnalysis.fenchelConjugate_add_eq_infimalConvolution`: the **conjugate of a sum**,
  `(f + g)* = f* □ g*`, for convex `f`, `g` with `f` bounded above near a point of `dom g`, and
  `ConvexAnalysis.exists_fenchelConjugate_add_eq_add`: the infimal convolution is exact;
  `ConvexAnalysis.fenchelConjugate_add_eq_infimalConvolution_of_continuousAt` with `f` continuous
  at a point of `dom f ∩ dom g`.
* `ConvexAnalysis.fenchelConjugate_comp_eq_iInf`: the **conjugate of a composition**,
  `(g ∘ A)* u = ⨅ {g* w | A† w = u}`, attained if `u ∈ range A†`
  (`ConvexAnalysis.exists_fenchelConjugate_comp_eq`), for convex `g` bounded above near a point
  of `range A`.

## Implementation notes

Sums and differences are taken in `EReal`, with `⊥ + ⊤ = ⊥` (see
`ConvexAnalysis.InfimalConvolution`). The conjugate of `f + g ∘ A` follows from strong
Fenchel–Rockafellar duality (`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`),
applied to the tilted function `f + ⟪-u, ·⟫`: `(f + g ∘ A)* u = -inf_x (f x - ⟪x, u⟫ + g (A x))`.
The qualification is the one of `ConvexAnalysis.FenchelRockafellar`, a continuity condition, and
no lower semicontinuity is needed. The sum is the case `A = id`, the composition the case `f = 0`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Example 11.2, Proposition 13.23, Theorem 15.3,
  Proposition 15.5, Proposition 15.24, Theorem 15.27, Corollary 15.28 and Exercise 7.2.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 5.

## Tags

Fenchel conjugate, infimal convolution, support function, sublinear function, epi-multiplication,
Attouch–Brézis theorem, conjugate of a sum, conjugate of a composition
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}
  {u : H}

section Elementary

/-- Conjugate of a scaling of the argument: `(f (c • ·))* u = f* (c⁻¹ • u)` for `c ≠ 0`, the case
`L = c • id` of [BC, Proposition 13.23 (iv)][BC] (composition with an invertible linear map). -/
theorem fenchelConjugate_comp_smul {c : ℝ} (hc : c ≠ 0) (f : H → EReal) (u : H) :
    fenchelConjugate (fun x ↦ f (c • x)) u = fenchelConjugate f (c⁻¹ • u) := by
  simp only [fenchelConjugate]
  rw [← (LinearEquiv.smulOfNeZero ℝ H c hc).toEquiv.iSup_comp
    (g := fun x ↦ ((⟪x, c⁻¹ • u⟫_ℝ : ℝ) : EReal) - f x)]
  refine iSup_congr fun x ↦ ?_
  simp only [LinearEquiv.coe_toEquiv, LinearEquiv.smulOfNeZero_apply, real_inner_smul_left,
    real_inner_smul_right, inv_mul_cancel_left₀ hc]

/-- Conjugate of a reflection: `(f ∘ (-·))* u = f* (-u)` [BC, Proposition 13.23 (v)][BC] (there for
functions with values in `]-∞, +∞]`), the case `c = -1` of
`ConvexAnalysis.fenchelConjugate_comp_smul`. -/
theorem fenchelConjugate_comp_neg (f : H → EReal) (u : H) :
    fenchelConjugate (fun x ↦ f (-x)) u = fenchelConjugate f (-u) := by
  simpa using fenchelConjugate_comp_smul (c := -1) (by norm_num) f u

/-- Conjugate of the epi-multiplication (right scalar multiplication [R, Section 5][R]) of `f` by
`c > 0`: `(c f (c⁻¹ • ·))* = c f*` [BC, Proposition 13.23 (ii)][BC] (there for functions with
values in `]-∞, +∞]`). -/
theorem fenchelConjugate_const_mul_comp_smul {c : ℝ} (hc : 0 < c) (f : H → EReal) (u : H) :
    fenchelConjugate (fun x ↦ (c : EReal) * f (c⁻¹ • x)) u = c * fenchelConjugate f u := by
  rw [fenchelConjugate_const_mul hc (fun x ↦ f (c⁻¹ • x)),
    fenchelConjugate_comp_smul (inv_ne_zero hc.ne'), inv_inv, smul_inv_smul₀ hc.ne']

end Elementary

section SupportFunction

variable {C D : Set H}

/-- Support functions are **subadditive**, `σ_C (u + v) ≤ σ_C u + σ_C v`, for every set `C`; with
positive homogeneity (`ConvexAnalysis.supportFunction_smul`) they are sublinear
[BC, Example 11.2][BC] (there for nonempty `C`). For `C = ∅` both sides are `⊥`. -/
theorem supportFunction_apply_add_le (C : Set H) (u v : H) :
    supportFunction C (u + v) ≤ supportFunction C u + supportFunction C v := by
  refine iSup₂_le fun x hx ↦ ?_
  rw [inner_add_right, EReal.coe_add]
  exact add_le_add (inner_le_supportFunction hx u) (inner_le_supportFunction hx v)

/-- The support function of a Minkowski sum is the sum of the support functions,
`σ_{C + D} = σ_C + σ_D` [BC, Exercise 7.2][BC], for all sets `C` and `D`. -/
theorem supportFunction_add (C D : Set H) (u : H) :
    supportFunction (C + D) u = supportFunction C u + supportFunction D u := by
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_)
  · obtain ⟨x, hx, y, hy, rfl⟩ := hz
    rw [inner_add_left, EReal.coe_add]
    exact add_le_add (inner_le_supportFunction hx u) (inner_le_supportFunction hy u)
  · simp only [supportFunction, lt_iSup_iff, exists_prop] at ha hb
    obtain ⟨x, hx, hax⟩ := ha
    obtain ⟨y, hy, hby⟩ := hb
    calc a + b ≤ ((⟪x, u⟫_ℝ : ℝ) : EReal) + ((⟪y, u⟫_ℝ : ℝ) : EReal) := add_le_add hax.le hby.le
      _ = ((⟪x + y, u⟫_ℝ : ℝ) : EReal) := by rw [inner_add_left, EReal.coe_add]
      _ ≤ supportFunction (C + D) u := inner_le_supportFunction (add_mem_add hx hy) u

end SupportFunction

section Tilt

/-- The tilted function `f + ⟪a, ·⟫` of a convex `f` is convex. -/
theorem ConvexFun.add_inner (hf : ConvexFun f) (a : H) :
    ConvexFun fun y ↦ f y + ((⟪a, y⟫_ℝ : ℝ) : EReal) :=
  hf.add_of_bot_lt_right (by simpa using convexFun_inner_sub a 0) fun _ ↦ EReal.bot_lt_coe _

/-- The tilted function `f + ⟪a, ·⟫` of a lower semicontinuous `f` is lower semicontinuous. -/
theorem LowerSemicontinuous.add_inner (hf : LowerSemicontinuous f) (a : H) :
    LowerSemicontinuous fun y ↦ f y + ((⟪a, y⟫_ℝ : ℝ) : EReal) :=
  LowerSemicontinuous.add_ereal hf
    (Continuous.lowerSemicontinuous_coe (continuous_const.inner continuous_id))

/-- The tilted function `f + ⟪a, ·⟫` has the domain of `f`. -/
theorem effectiveDomain_add_inner (f : H → EReal) (a : H) :
    effectiveDomain (fun y ↦ f y + ((⟪a, y⟫_ℝ : ℝ) : EReal)) = effectiveDomain f :=
  ext fun y ↦ ⟨fun hy ↦ mem_effectiveDomain.2 (lt_top_iff_ne_top.2 fun ha ↦ by
    simp [mem_effectiveDomain, ha] at hy),
    fun hy ↦ EReal.add_lt_top (mem_effectiveDomain.1 hy).ne (EReal.coe_ne_top _)⟩

end Tilt

section Duality

/-- The conjugate as the negative of an infimum, `φ* u = -inf_x (⟪-u, x⟫ + φ x)`. -/
private theorem fenchelConjugate_eq_neg_iInf (φ : H → EReal) (u : H) :
    fenchelConjugate φ u = -⨅ x, ((⟪-u, x⟫_ℝ : ℝ) : EReal) + φ x := by
  rw [show -(⨅ x, ((⟪-u, x⟫_ℝ : ℝ) : EReal) + φ x) =
      ⨆ x, -(((⟪-u, x⟫_ℝ : ℝ) : EReal) + φ x) from EReal.negOrderIso.map_iInf _]
  refine iSup_congr fun x ↦ ?_
  rw [EReal.neg_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
    ← EReal.coe_neg, inner_neg_left, neg_neg, real_inner_comm]

/-- `-(-a - b) = a + b` in `EReal` for `a, b ≠ ⊥`. -/
private theorem neg_neg_sub {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : -(-a - b) = a + b := by
  rw [EReal.neg_sub (Or.inr hb) (Or.inl (by simpa using ha)), neg_neg]

variable [CompleteSpace H] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K]

section LinearMap

variable {g : K → EReal}

/-- `(f + g ∘ A)* u ≤ f* (u - A† w) + g* w` for every `w`, if `dom f` and `dom (g ∘ A)` are
nonempty. -/
theorem fenchelConjugate_add_comp_le (A : H →L[ℝ] K) (hf : (effectiveDomain f).Nonempty)
    (hg : (effectiveDomain (g ∘ A)).Nonempty) (u : H) (w : K) :
    fenchelConjugate (f + g ∘ A) u ≤ fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have h := fenchelConjugate_add_le (f := f) (g := g ∘ A) (v := u - (A†) w) (w := (A†) w)
    (bot_lt_fenchelConjugate ha _).ne' (bot_lt_fenchelConjugate hb _).ne'
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add le_rfl (fenchelConjugate_comp_adjoint_le g A w))

/-- **From dual attainment to the conjugate of `f + g ∘ A`**: if the Fenchel–Rockafellar dual of
the tilted problem `inf_x f x - ⟪x, u⟫ + g (A x)` attains the primal value, then some `w` has
`(f + g ∘ A)* u = f* (u - A† w) + g* w`. This is the step from [BC, Theorem 15.23][BC] to
[BC, Theorem 15.27][BC], shared by the continuity form
(`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add`) and the form with the strong relative
interior
(`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior`).
No convexity is needed. -/
theorem exists_fenchelConjugate_add_comp_eq_add_of_exists_dual (A : H →L[ℝ] K)
    (hf : (effectiveDomain f).Nonempty) (hg : (effectiveDomain g).Nonempty) {u : H}
    (h : ∃ w : K, -fenchelConjugate (fun y ↦ f y + ((⟪-u, y⟫_ℝ : ℝ) : EReal)) ((A†) w) -
      fenchelConjugate g (-w) = ⨅ x, (f x + ((⟪-u, x⟫_ℝ : ℝ) : EReal)) + g (A x)) :
    ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨w, hw⟩ := h
  rw [fenchelConjugate_add_inner, sub_neg_eq_add] at hw
  have hinf : ⨅ x, (f x + ((⟪-u, x⟫_ℝ : ℝ) : EReal)) + g (A x) =
      ⨅ x, ((⟪-u, x⟫_ℝ : ℝ) : EReal) + (f + g ∘ A) x :=
    iInf_congr fun x ↦ by
      simp only [Pi.add_apply, Function.comp_apply]
      abel
  refine ⟨-w, ?_⟩
  rw [fenchelConjugate_eq_neg_iInf, ← hinf, ← hw,
    neg_neg_sub (bot_lt_fenchelConjugate hf.some_mem _).ne'
      (bot_lt_fenchelConjugate hg.some_mem _).ne',
    map_neg, sub_neg_eq_add, add_comm u]

/-- **From attainment to the formula for the conjugate of `f + g ∘ A`**: if `dom f` and
`dom (g ∘ A)` are nonempty and some `w` has `(f + g ∘ A)* u = f* (u - A† w) + g* w`, then
`(f + g ∘ A)* u = ⨅ w, f* (u - A† w) + g* w`. -/
theorem fenchelConjugate_add_comp_eq_iInf_of_exists_add (A : H →L[ℝ] K)
    (hf : (effectiveDomain f).Nonempty) (hg : (effectiveDomain (g ∘ A)).Nonempty) {u : H}
    (h : ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w) :
    fenchelConjugate (f + g ∘ A) u =
      ⨅ w, fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  refine le_antisymm (le_iInf (fenchelConjugate_add_comp_le A hf hg u)) ?_
  obtain ⟨w, hw⟩ := h
  exact hw ▸ iInf_le _ w

/-- **From the conjugate of `f + g ∘ A` to its subdifferential**: if every `u` has some `w` with
`(f + g ∘ A)* u = f* (u - A† w) + g* w`, then `∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))`. This is the
step from [BC, Theorem 15.27][BC] to [BC, Theorem 16.47][BC], shared by all qualification
conditions: at a subgradient the Fenchel–Young inequalities of `f` and `g` hold with equality. No
convexity is needed. -/
theorem subdifferential_add_comp_eq_of_forall_exists_add (A : H →L[ℝ] K)
    (h : ∀ u, ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w) (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) := by
  refine Subset.antisymm (fun u hu ↦ ?_)
    (subset_subdifferential_add_comp_continuousLinearMap f g A x)
  obtain ⟨w, hw⟩ := h u
  have hsum := hasSubgradientAt_iff_add_fenchelConjugate_eq.1 hu
  rw [hw, Pi.add_apply, Function.comp_apply] at hsum
  have hbot : ⊥ < f x + g (A x) + (fenchelConjugate f (u - (A†) w) + fenchelConjugate g w) :=
    hsum ▸ EReal.bot_lt_coe _
  obtain ⟨h12, h34⟩ := EReal.bot_lt_add_iff.1 hbot
  obtain ⟨h1, h2⟩ := EReal.bot_lt_add_iff.1 h12
  obtain ⟨h3, h4⟩ := EReal.bot_lt_add_iff.1 h34
  have htop : f x + g (A x) < ⊤ := hu.1
  have hfx : f x ≠ ⊤ := fun ht ↦ by simp [ht, EReal.top_add_of_ne_bot h2.ne'] at htop
  have hgx : g (A x) ≠ ⊤ := fun ht ↦ by simp [ht, EReal.add_top_of_ne_bot h1.ne'] at htop
  have y1 := inner_le_add_fenchelConjugate h1 ⟨x, hfx.lt_top⟩ (u - (A†) w)
  have y2 := inner_le_add_fenchelConjugate h2 ⟨A x, hgx.lt_top⟩ w
  -- all four terms are real
  have hF : fenchelConjugate f (u - (A†) w) ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot h4.ne', EReal.add_top_of_ne_bot h12.ne'] at hsum
    exact EReal.coe_ne_top _ hsum.symm
  have hG : fenchelConjugate g w ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot h3.ne', EReal.add_top_of_ne_bot h12.ne'] at hsum
    exact EReal.coe_ne_top _ hsum.symm
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f x = a := ⟨_, (EReal.coe_toReal hfx h1.ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, g (A x) = b := ⟨_, (EReal.coe_toReal hgx h2.ne').symm⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, fenchelConjugate f (u - (A†) w) = a' :=
    ⟨_, (EReal.coe_toReal hF h3.ne').symm⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, fenchelConjugate g w = b' :=
    ⟨_, (EReal.coe_toReal hG h4.ne').symm⟩
  rw [ha, ha', ← EReal.coe_add, EReal.coe_le_coe_iff] at y1
  rw [hb, hb', ← EReal.coe_add, EReal.coe_le_coe_iff] at y2
  rw [ha, hb, ha', hb', ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hsum
  have hin : ⟪x, u - (A†) w⟫_ℝ + ⟪A x, w⟫_ℝ = ⟪x, u⟫_ℝ := by
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, sub_add_cancel]
  refine ⟨u - (A†) w, hasSubgradientAt_iff_add_fenchelConjugate_eq.2 ?_, _,
    ⟨w, hasSubgradientAt_iff_add_fenchelConjugate_eq.2 ?_, rfl⟩, sub_add_cancel _ _⟩
  · rw [ha, ha', ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith
  · rw [hb, hb', ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith

/-- **Conjugate of `f + g ∘ A`, with attainment** [BC, Theorem 15.27][BC] under the condition
`cont g ∩ A (dom f) ≠ ∅` of [BC, Proposition 15.24 (vii)][BC]: for convex `f` and `g` with `g`
bounded above near `A x₀` for some `x₀ ∈ dom f`, every `u` has some `w` with
`(f + g ∘ A)* u = f* (u - A† w) + g* w`. [BC] assumes `f` and `g` proper and lower
semicontinuous, which is not needed here; the form with the weaker qualification
`0 ∈ sri (dom g - A (dom f))` for lower semicontinuous `f` and `g` is
`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior`. -/
theorem exists_fenchelConjugate_add_comp_eq_add (hf : ConvexFun f) (hg : ConvexFun g)
    (A : H →L[ℝ] K) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ}
    (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) (u : H) :
    ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  have hAx₀ : A x₀ ∈ effectiveDomain g := hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)
  exact exists_fenchelConjugate_add_comp_eq_add_of_exists_dual A ⟨x₀, hx₀⟩ ⟨_, hAx₀⟩
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp (hf.add_inner (-u)) hg A
      (EReal.add_lt_top hx₀.ne (EReal.coe_ne_top _)) hM)

/-- **Conjugate of `f + g ∘ A`** [BC, Theorem 15.27][BC] under the condition
`cont g ∩ A (dom f) ≠ ∅` of [BC, Proposition 15.24 (vii)][BC]:
`(f + g ∘ A)* u = ⨅ w, f* (u - A† w) + g* w` for convex `f` and `g` with `g` bounded above near
`A x₀` for some `x₀ ∈ dom f`; the infimum is attained
(`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add`). [BC] assumes `f` and `g` proper and
lower semicontinuous. -/
theorem fenchelConjugate_add_comp_eq_iInf (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain f) {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) (u : H) :
    fenchelConjugate (f + g ∘ A) u =
      ⨅ w, fenchelConjugate f (u - (A†) w) + fenchelConjugate g w :=
  fenchelConjugate_add_comp_eq_iInf_of_exists_add A ⟨x₀, hx₀⟩
    ⟨x₀, hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)⟩
    (exists_fenchelConjugate_add_comp_eq_add hf hg A hx₀ hM u)

/-- If `(g ∘ A)* u = (0 + g ∘ A)* u` is attained in the formula of
`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add` with `f = 0`, then `(g ∘ A)* u` is `⊤`
or attained by some `w` with `A† w = u`. -/
private theorem fenchelConjugate_comp_eq_top_or_exists (A : H →L[ℝ] K)
    (hdom : (effectiveDomain g).Nonempty) {u : H}
    (h : ∃ w, fenchelConjugate (0 + g ∘ A) u =
      fenchelConjugate (0 : H → EReal) (u - (A†) w) + fenchelConjugate g w) :
    fenchelConjugate (g ∘ A) u = ⊤ ∨
      ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u := by
  obtain ⟨w, hw⟩ := h
  rw [zero_add, fenchelConjugate_zero] at hw
  by_cases hAw : (A†) w = u
  · exact Or.inr ⟨w, hAw, by rw [hw, hAw, sub_self, convexIndicator_of_mem rfl, zero_add]⟩
  · refine Or.inl ?_
    rw [hw, convexIndicator_of_notMem (by simpa [sub_eq_zero] using Ne.symm hAw),
      EReal.top_add_of_ne_bot (bot_lt_fenchelConjugate hdom.some_mem w).ne']

/-- **From the conjugate of `f + g ∘ A` to the conjugate of `g ∘ A`, with attainment**: if the
formula of `ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add` holds with attainment for
`f = 0` at `u ∈ range A†`, then some `w` with `A† w = u` has `g* w = (g ∘ A)* u`. This is the
step from [BC, Theorem 15.27][BC] to [BC, Corollary 15.28][BC], shared by the continuity form
(`ConvexAnalysis.exists_fenchelConjugate_comp_eq`) and the form with the strong relative interior
(`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_zero_mem_strongRelativeInterior`). -/
theorem exists_fenchelConjugate_comp_eq_of_exists_add (A : H →L[ℝ] K)
    (hdom : (effectiveDomain g).Nonempty) {u : H} (hu : u ∈ range (A†))
    (h : ∃ w, fenchelConjugate (0 + g ∘ A) u =
      fenchelConjugate (0 : H → EReal) (u - (A†) w) + fenchelConjugate g w) :
    ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u := by
  rcases fenchelConjugate_comp_eq_top_or_exists A hdom h with h | h
  · obtain ⟨w, rfl⟩ := hu
    refine ⟨w, rfl, ?_⟩
    rw [h]
    exact top_le_iff.1 (h ▸ fenchelConjugate_comp_adjoint_le g A w)
  · exact h

/-- **From the conjugate of `f + g ∘ A` to the conjugate of `g ∘ A`**: if the formula of
`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add` holds with attainment for `f = 0` at
`u`, then `(g ∘ A)* u = ⨅ {g* w | A† w = u}`. -/
theorem fenchelConjugate_comp_eq_iInf_of_exists_add (A : H →L[ℝ] K)
    (hdom : (effectiveDomain g).Nonempty) {u : H}
    (h : ∃ w, fenchelConjugate (0 + g ∘ A) u =
      fenchelConjugate (0 : H → EReal) (u - (A†) w) + fenchelConjugate g w) :
    fenchelConjugate (g ∘ A) u = ⨅ (w : K) (_ : (A†) w = u), fenchelConjugate g w := by
  refine le_antisymm (le_iInf₂ fun w hw ↦ ?_) ?_
  · rw [← hw]
    exact fenchelConjugate_comp_adjoint_le g A w
  rcases fenchelConjugate_comp_eq_top_or_exists A hdom h with h | ⟨w, hw, h⟩
  · rw [h]
    exact le_top
  · exact (iInf₂_le w hw).trans h.le

/-- **Conjugate of a composition with attainment**: for convex `g` bounded above near a point
`A x₀` and `u` in the range of `A†`, some `w` with `A† w = u` has `g* w = (g ∘ A)* u`
([BC, Corollary 15.28][BC] under the condition `cont g ∩ range A ≠ ∅` of
[BC, Proposition 15.24 (vii)][BC] with `f = 0`; [BC] assumes `g` proper and lower
semicontinuous). -/
theorem exists_fenchelConjugate_comp_eq (hg : ConvexFun g) (A : H →L[ℝ] K)
    {x₀ : H} {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) {u : H} (hu : u ∈ range (A†)) :
    ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u :=
  exists_fenchelConjugate_comp_eq_of_exists_add A
    ⟨_, hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)⟩ hu
    (exists_fenchelConjugate_add_comp_eq_add (f := 0) convexFun_zero hg A (x₀ := x₀)
      EReal.zero_lt_top hM u)

/-- **Conjugate of a composition** with a bounded linear map, `(g ∘ A)* u = ⨅ {g* w | A† w = u}`
([BC, Corollary 15.28][BC] under the condition `cont g ∩ range A ≠ ∅` of
[BC, Proposition 15.24 (vii)][BC] with `f = 0`), for convex `g` bounded above near a point `A x₀`;
[BC] assumes `g` proper and lower semicontinuous. The infimum is attained when `u ∈ range A†`
(`ConvexAnalysis.exists_fenchelConjugate_comp_eq`), and is `⊤` otherwise. -/
theorem fenchelConjugate_comp_eq_iInf (hg : ConvexFun g) (A : H →L[ℝ] K)
    {x₀ : H} {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) (u : H) :
    fenchelConjugate (g ∘ A) u = ⨅ (w : K) (_ : (A†) w = u), fenchelConjugate g w :=
  fenchelConjugate_comp_eq_iInf_of_exists_add A
    ⟨_, hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)⟩
    (exists_fenchelConjugate_add_comp_eq_add (f := 0) convexFun_zero hg A (x₀ := x₀)
      EReal.zero_lt_top hM u)

end LinearMap

omit [CompleteSpace H] in
/-- **From attainment to the Attouch–Brézis formula**: if `dom f` and `dom g` are nonempty and every
`u` has some `w` with `(f + g)* u = f* w + g* (u - w)`, then `(f + g)* = f* □ g*`. -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_forall_exists_add
    (hf : (effectiveDomain f).Nonempty) (hg : (effectiveDomain g).Nonempty)
    (h : ∀ u, ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w)) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) := by
  ext u
  obtain ⟨w, hw⟩ := h u
  exact le_antisymm (fenchelConjugate_add_le_infimalConvolution hf hg u)
    (hw ▸ infimalConvolution_le _ _ u w)

/-- **Conjugate of a sum, with attainment**: for convex `f` and `g` with `f` bounded above near
a point `x₀ ∈ dom g`, every `u` has some `w` with `(f + g)* u = f* w + g* (u - w)`; so the
infimal convolution `f* □ g*` is exact
(`ConvexAnalysis.fenchelConjugate_add_eq_infimalConvolution`). This is the Attouch–Brézis theorem
[BC, Theorem 15.3][BC] under the condition `cont f ∩ dom g ≠ ∅` of
[BC, Proposition 15.5 (iv)][BC]; [BC] assumes `f` and `g` proper and lower semicontinuous, which
is not needed here. It is the case `A = id` of
`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add`, with the roles of `f` and `g`
exchanged. -/
theorem exists_fenchelConjugate_add_eq_add (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain g) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M) (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) := by
  obtain ⟨w, hw⟩ := exists_fenchelConjugate_add_comp_eq_add hg hf (ContinuousLinearMap.id ℝ H)
    hx₀ hM u
  refine ⟨w, ?_⟩
  rw [add_comm f g, add_comm (fenchelConjugate f w)]
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_id', Function.comp_id] using hw

/-- **Conjugate of a sum** (the Attouch–Brézis theorem [BC, Theorem 15.3][BC] with the condition
of [BC, Proposition 15.5 (iv)][BC]): `(f + g)* = f* □ g*` for convex `f` and `g` with `f` bounded
above near a point of `dom g`, and the infimal convolution is attained
(`ConvexAnalysis.exists_fenchelConjugate_add_eq_add`). [BC] assumes `f` and `g` proper and lower
semicontinuous. -/
theorem fenchelConjugate_add_eq_infimalConvolution (hf : ConvexFun f) (hg : ConvexFun g)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain g) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) :=
  fenchelConjugate_add_eq_infimalConvolution_of_forall_exists_add
    ⟨x₀, hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)⟩ ⟨x₀, hx₀⟩
    (exists_fenchelConjugate_add_eq_add hf hg hx₀ hM)

/-- **Conjugate of a sum** with the qualification that `f` is continuous at a point
`x₀ ∈ dom f ∩ dom g`: `(f + g)* = f* □ g*`, and the infimal convolution is attained. -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_continuousAt (hf : ConvexFun f)
    (hg : ConvexFun g) {x₀ : H} (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : x₀ ∈ effectiveDomain g)
    (hfc : ContinuousAt f x₀) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc.upperSemicontinuousAt hx₀f
  exact fenchelConjugate_add_eq_infimalConvolution hf hg hx₀g hM

end Duality

end ConvexAnalysis
