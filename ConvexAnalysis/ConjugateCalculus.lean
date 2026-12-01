/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.FenchelRockafellar
public import ConvexAnalysis.MoreauEnvelope

/-!
# Calculus of conjugates and the infimal convolution

More rules for the Fenchel conjugate of `f : H → EReal` on a real inner product space: reflection
and scaling of the argument, sublinearity and additivity of support functions, the infimal
convolution `f □ g` with `(f □ g)* = f* + g*`, and the conjugate of a sum,
`(f + g)* = f* □ g*` with attainment, under a continuity qualification; the conjugate of `g ∘ A`
for a bounded linear map `A` follows in the same way.

## Main definitions

* `ConvexAnalysis.infimalConvolution f g`: the infimal convolution (epi-sum)
  `(f □ g) x = ⨅ y, f y + g (x - y)`.

## Main statements

* `ConvexAnalysis.fenchelConjugate_comp_neg`: `(f ∘ (-·))* = f* ∘ (-·)`.
* `ConvexAnalysis.fenchelConjugate_comp_smul`: `(f (c • ·))* = f* (c⁻¹ • ·)` for `c ≠ 0`, and
  `ConvexAnalysis.fenchelConjugate_const_mul_comp_smul`: `(c f (c⁻¹ • ·))* = c f*` for `c > 0`.
* `ConvexAnalysis.supportFunction_add_le`: support functions are subadditive (with
  `ConvexAnalysis.supportFunction_smul`, sublinear), and
  `ConvexAnalysis.supportFunction_add`: `σ_{C + D} = σ_C + σ_D`.
* `ConvexAnalysis.fenchelConjugate_infimalConvolution`: `(f □ g)* = f* + g*`;
  `ConvexAnalysis.fenchelConjugate_infimalConvolution_of_ne_bot` for functions that never take the
  value `⊥`.
* `ConvexAnalysis.fenchelConjugate_add_le_infimalConvolution`: `(f + g)* ≤ f* □ g*`.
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

Sums and differences are taken in `EReal`, with `⊥ + ⊤ = ⊥`. [BC] works with functions with
values in `]-∞, +∞]`; here the formulas for the infimal convolution assume instead that `dom f`
and `dom g` are nonempty, which also allows the value `⊥`, and the variant `_of_ne_bot` covers
[BC]'s setting. Without such a hypothesis `(f □ g)* = f* + g*` fails: for `f ≡ ⊤` and `g` with
`g 0 = ⊥`, `f □ g ≡ ⊥` and `(f □ g)* ≡ ⊤`, while `f* + g* = ⊥ + ⊤ = ⊥`.

The conjugate of a sum and of a composition follow from strong Fenchel–Rockafellar duality
(`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`), applied to a tilted
function: `(f + g)* u = -inf_x (f x + g x - ⟪x, u⟫)`. The qualification is the one of
`ConvexAnalysis.FenchelRockafellar`, a continuity condition, and no lower semicontinuity is
needed.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Definition 12.1, Propositions 13.23, 13.24, 15.5 and
  15.24, Theorem 15.3, Corollary 15.28, Example 11.2 and Exercise 7.2.

## Tags

Fenchel conjugate, infimal convolution, epi-sum, support function, sublinear function,
Attouch–Brézis theorem, conjugate of a sum, conjugate of a composition
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}
  {u : H}

section Elementary

/-- Conjugate of a reflection: `(f ∘ (-·))* u = f* (-u)` [BC, Proposition 13.23][BC] (there for
functions with values in `]-∞, +∞]`). -/
theorem fenchelConjugate_comp_neg (f : H → EReal) (u : H) :
    fenchelConjugate (fun x ↦ f (-x)) u = fenchelConjugate f (-u) := by
  simp only [fenchelConjugate]
  rw [← (Equiv.neg H).iSup_comp (g := fun x ↦ ((⟪x, -u⟫_ℝ : ℝ) : EReal) - f x)]
  refine iSup_congr fun x ↦ ?_
  simp

/-- Conjugate of a scaling of the argument: `(f (c • ·))* u = f* (c⁻¹ • u)` for `c ≠ 0`, the case
`L = c • id` of [BC, Proposition 13.23][BC] (composition with an invertible linear map). -/
theorem fenchelConjugate_comp_smul {c : ℝ} (hc : c ≠ 0) (f : H → EReal) (u : H) :
    fenchelConjugate (fun x ↦ f (c • x)) u = fenchelConjugate f (c⁻¹ • u) := by
  simp only [fenchelConjugate]
  rw [← (LinearEquiv.smulOfNeZero ℝ H c hc).toEquiv.iSup_comp
    (g := fun x ↦ ((⟪x, c⁻¹ • u⟫_ℝ : ℝ) : EReal) - f x)]
  refine iSup_congr fun x ↦ ?_
  simp only [LinearEquiv.coe_toEquiv, LinearEquiv.smulOfNeZero_apply, real_inner_smul_left,
    real_inner_smul_right, inv_mul_cancel_left₀ hc]

/-- Conjugate of a perspective-type scaling: `(c f (c⁻¹ • ·))* = c f*` for `c > 0`
[BC, Proposition 13.23][BC] (there for functions with values in `]-∞, +∞]`). -/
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
theorem supportFunction_add_le (C : Set H) (u v : H) :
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

section InfimalConvolution

/-- The **infimal convolution** (epi-sum) `(f □ g) x = ⨅ y, f y + g (x - y)`
[BC, Definition 12.1][BC]. -/
noncomputable def infimalConvolution {E : Type*} [Sub E] (f g : E → EReal) (x : E) : EReal :=
  ⨅ y, f y + g (x - y)

/-- Every `y` gives an upper bound for the infimal convolution. -/
theorem infimalConvolution_le {E : Type*} [Sub E] (f g : E → EReal) (x y : E) :
    infimalConvolution f g x ≤ f y + g (x - y) :=
  iInf_le (fun y ↦ f y + g (x - y)) y

/-- The infimal convolution is commutative. -/
theorem infimalConvolution_comm {E : Type*} [AddCommGroup E] (f g : E → EReal) :
    infimalConvolution f g = infimalConvolution g f := by
  ext x
  simp only [infimalConvolution]
  rw [← (Equiv.subLeft x).iInf_comp (g := fun y ↦ g y + f (x - y))]
  refine iInf_congr fun y ↦ ?_
  simp [add_comm]

omit [InnerProductSpace ℝ H] in
/-- The Moreau envelope is the infimal convolution of `f` with `‖·‖² / (2γ)`
[BC, Definition 12.20][BC]. -/
theorem moreauEnvelope_eq_infimalConvolution (γ : ℝ) (f : H → EReal) :
    moreauEnvelope γ f = infimalConvolution f (fun z ↦ ((‖z‖ ^ 2 / (2 * γ) : ℝ) : EReal)) := by
  ext x
  simp only [moreauEnvelope, infimalConvolution, norm_sub_rev]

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
theorem fenchelConjugate_add_fenchelConjugate_le (f g : H → EReal) (u : H) :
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
nonempty [BC, Proposition 13.24][BC] (there for all functions with values in `]-∞, +∞]`, see
`fenchelConjugate_infimalConvolution_of_ne_bot`; here `f` and `g` may take the value `⊥`). -/
theorem fenchelConjugate_infimalConvolution (hf : (effectiveDomain f).Nonempty)
    (hg : (effectiveDomain g).Nonempty) :
    fenchelConjugate (infimalConvolution f g) = fenchelConjugate f + fenchelConjugate g := by
  ext u
  exact le_antisymm (fenchelConjugate_infimalConvolution_le hf hg u)
    (fenchelConjugate_add_fenchelConjugate_le f g u)

/-- **Conjugate of an infimal convolution** for functions that never take the value `⊥`, the
setting of [BC, Proposition 13.24][BC]: `(f □ g)* = f* + g*`. -/
theorem fenchelConjugate_infimalConvolution_of_ne_bot (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) :
    fenchelConjugate (infimalConvolution f g) = fenchelConjugate f + fenchelConjugate g := by
  by_cases hdf : (effectiveDomain f).Nonempty
  · by_cases hdg : (effectiveDomain g).Nonempty
    · exact fenchelConjugate_infimalConvolution hdf hdg
    -- `g ≡ ⊤`, so `f □ g ≡ ⊤` and both sides are `⊥`
    have hg' : g = ⊤ := funext fun x ↦ not_lt_top_iff.1 fun h ↦ hdg ⟨x, h⟩
    have h : infimalConvolution f g = ⊤ := by
      ext x
      simp [infimalConvolution, hg', EReal.add_top_of_ne_bot (hf _)]
    ext u
    rw [h]
    simp [hg']
  -- `f ≡ ⊤`, so `f □ g ≡ ⊤` and both sides are `⊥`
  have hf' : f = ⊤ := funext fun x ↦ not_lt_top_iff.1 fun h ↦ hdf ⟨x, h⟩
  have h : infimalConvolution f g = ⊤ := by
    ext x
    simp [infimalConvolution, hf', EReal.top_add_of_ne_bot (hg _)]
  ext u
  rw [h]
  simp [hf']

/-- `(f + g)* (v + w) ≤ f* v + g* w` if `f* v` and `g* w` are greater than `⊥`. -/
theorem fenchelConjugate_add_le {v w : H} (hv : fenchelConjugate f v ≠ ⊥)
    (hw : fenchelConjugate g w ≠ ⊥) :
    fenchelConjugate (f + g) (v + w) ≤ fenchelConjugate f v + fenchelConjugate g w := by
  refine fenchelConjugate_le_iff.2 fun x ↦ ?_
  rw [Pi.add_apply, inner_add_right]
  exact coe_add_sub_add_le hv hw (inner_sub_le_fenchelConjugate f x v)
    (inner_sub_le_fenchelConjugate g x w)

/-- `(f + g)* ≤ f* □ g*` if `dom f` and `dom g` are nonempty [BC, Proposition 13.24][BC] (there
for proper `f` and `g`). -/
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

end InfimalConvolution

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

variable [CompleteSpace H]

/-- **Conjugate of a sum, with attainment**: for convex `f` and `g` with `f` bounded above near
a point `x₀ ∈ dom g`, every `u` has some `w` with `(f + g)* u = f* w + g* (u - w)`; so the
infimal convolution `f* □ g*` is exact (`fenchelConjugate_add_eq_infimalConvolution`). This is
the Attouch–Brézis theorem [BC, Theorem 15.3][BC] under the condition `cont f ∩ dom g ≠ ∅` of
[BC, Proposition 15.5][BC]; [BC] assumes `f` and `g` proper and lower semicontinuous, which is not
needed here. -/
theorem exists_fenchelConjugate_add_eq_add (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain g) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M) (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) := by
  have hx₀f : x₀ ∈ effectiveDomain f := hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)
  -- the tilted function `G = g + ⟪-u, ·⟫`
  set G : H → EReal := fun y ↦ g y + ((⟪-u, y⟫_ℝ : ℝ) : EReal)
  have hG : ConvexFun G := hg.add_of_bot_lt_right (by simpa using convexFun_inner_sub (-u) 0)
    fun _ ↦ EReal.bot_lt_coe _
  have hGx₀ : x₀ ∈ effectiveDomain G := EReal.add_lt_top hx₀.ne (EReal.coe_ne_top _)
  obtain ⟨w, hw⟩ := exists_neg_fenchelConjugate_sub_eq_iInf_add hG hf hGx₀ hM
  rw [fenchelConjugate_add_inner, sub_neg_eq_add] at hw
  have hinf : ⨅ x, G x + f x = ⨅ x, ((⟪-u, x⟫_ℝ : ℝ) : EReal) + (f + g) x :=
    iInf_congr fun x ↦ by
      simp only [G, Pi.add_apply]
      abel
  refine ⟨-w, ?_⟩
  rw [fenchelConjugate_eq_neg_iInf, ← hinf, ← hw,
    neg_neg_sub (bot_lt_fenchelConjugate hx₀ _).ne' (bot_lt_fenchelConjugate hx₀f _).ne',
    sub_neg_eq_add, add_comm u w, add_comm]

/-- **Conjugate of a sum** (the Attouch–Brézis theorem [BC, Theorem 15.3][BC] with the condition
of [BC, Proposition 15.5][BC]): `(f + g)* = f* □ g*` for convex `f` and `g` with `f` bounded above
near a point of `dom g`, and the infimal convolution is attained
(`exists_fenchelConjugate_add_eq_add`). [BC] assumes `f` and `g` proper and lower
semicontinuous. -/
theorem fenchelConjugate_add_eq_infimalConvolution (hf : ConvexFun f) (hg : ConvexFun g)
    {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain g) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) := by
  ext u
  have hx₀f : x₀ ∈ effectiveDomain f := hM.self_of_nhds.trans_lt (EReal.coe_lt_top M)
  refine le_antisymm (fenchelConjugate_add_le_infimalConvolution ⟨x₀, hx₀f⟩ ⟨x₀, hx₀⟩ u) ?_
  obtain ⟨w, hw⟩ := exists_fenchelConjugate_add_eq_add hf hg hx₀ hM u
  exact hw ▸ infimalConvolution_le _ _ u w

/-- **Conjugate of a sum** with the qualification that `f` is continuous at a point
`x₀ ∈ dom f ∩ dom g`: `(f + g)* = f* □ g*`, and the infimal convolution is attained. -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_continuousAt (hf : ConvexFun f)
    (hg : ConvexFun g) {x₀ : H} (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : x₀ ∈ effectiveDomain g)
    (hfc : ContinuousAt f x₀) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc.upperSemicontinuousAt hx₀f
  exact fenchelConjugate_add_eq_infimalConvolution hf hg hx₀g hM

section LinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Under the qualification, `(g ∘ A)* u` is `⊤` or attained by some `w` with `A† w = u`. -/
private theorem fenchelConjugate_comp_eq_top_or_exists {g : K → EReal} (hg : ConvexFun g)
    (A : H →L[ℝ] K) {x₀ : H} {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) (u : H) :
    fenchelConjugate (g ∘ A) u = ⊤ ∨
      ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u := by
  have hF : ConvexFun fun x : H ↦ ((⟪-u, x⟫_ℝ : ℝ) : EReal) := by
    simpa using convexFun_inner_sub (-u) 0
  obtain ⟨w, hw⟩ := exists_neg_fenchelConjugate_sub_eq_iInf_add_comp hF hg A
    (x₀ := x₀) (EReal.coe_lt_top _) hM
  rw [fenchelConjugate_inner] at hw
  have hval : ⨅ x, ((⟪-u, x⟫_ℝ : ℝ) : EReal) + g (A x) = -fenchelConjugate (g ∘ A) u := by
    rw [fenchelConjugate_eq_neg_iInf, neg_neg]
    rfl
  rw [hval] at hw
  by_cases hAw : (A†) w = -u
  · right
    refine ⟨-w, by rw [map_neg, hAw, neg_neg], ?_⟩
    rw [convexIndicator_of_mem (by simpa using hAw), neg_zero, zero_sub] at hw
    exact neg_injective hw
  · left
    rw [convexIndicator_of_notMem (by simpa using hAw), EReal.neg_top, EReal.bot_sub] at hw
    rw [← neg_neg (fenchelConjugate (g ∘ A) u), ← hw, EReal.neg_bot]

/-- **Conjugate of a composition with attainment**: for convex `g` bounded above near a point
`A x₀` and `u` in the range of `A†`, some `w` with `A† w = u` has `g* w = (g ∘ A)* u`
([BC, Corollary 15.28][BC] under the condition `cont g ∩ range A ≠ ∅` of
[BC, Proposition 15.24][BC] with `f = 0`; [BC] assumes `g` proper and lower
semicontinuous). -/
theorem exists_fenchelConjugate_comp_eq {g : K → EReal} (hg : ConvexFun g) (A : H →L[ℝ] K)
    {x₀ : H} {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) {u : H} (hu : u ∈ range (A†)) :
    ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u := by
  rcases fenchelConjugate_comp_eq_top_or_exists hg A hM u with h | h
  · obtain ⟨w, rfl⟩ := hu
    refine ⟨w, rfl, ?_⟩
    rw [h]
    exact top_le_iff.1 (h ▸ fenchelConjugate_comp_adjoint_le g A w)
  · exact h

/-- **Conjugate of a composition** with a bounded linear map, `(g ∘ A)* u = ⨅ {g* w | A† w = u}`
([BC, Corollary 15.28][BC] under the condition `cont g ∩ range A ≠ ∅` of
[BC, Proposition 15.24][BC] with `f = 0`), for convex `g` bounded above near a point `A x₀`;
[BC] assumes `g` proper and lower semicontinuous. The infimum is attained when `u ∈ range A†`
(`exists_fenchelConjugate_comp_eq`), and is `⊤` otherwise. -/
theorem fenchelConjugate_comp_eq_iInf {g : K → EReal} (hg : ConvexFun g) (A : H →L[ℝ] K)
    {x₀ : H} {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), g z ≤ M) (u : H) :
    fenchelConjugate (g ∘ A) u = ⨅ (w : K) (_ : (A†) w = u), fenchelConjugate g w := by
  refine le_antisymm (le_iInf₂ fun w hw ↦ ?_) ?_
  · rw [← hw]
    exact fenchelConjugate_comp_adjoint_le g A w
  rcases fenchelConjugate_comp_eq_top_or_exists hg A hM u with h | ⟨w, hw, h⟩
  · rw [h]
    exact le_top
  · exact (iInf₂_le w hw).trans h.le

end LinearMap

end Duality

end ConvexAnalysis
