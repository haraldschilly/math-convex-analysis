/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.MoreauEnvelope
public import ConvexAnalysis.SumRule

/-!
# Calculus of proximal points and Moreau envelopes

The scaled forms of the Moreau decomposition and of Moreau's identity, the rules for the proximal
point of a translated, tilted, rescaled or isometrically transformed function as equalities of
`ConvexAnalysis.prox`, and the convergence `e_γ f x → f x` of the Moreau envelope as `γ ↓ 0`.

Throughout, `prox_{γf}` is `prox (fun y ↦ (γ : EReal) * f y)` and `e_γ f` is
`ConvexAnalysis.moreauEnvelope γ f`.

## Main statements

* `ConvexAnalysis.ConvexFun.prox_const_mul_add_smul_prox_fenchelConjugate`: the **scaled Moreau
  decomposition** `prox_{γf} x + γ prox_{γ⁻¹ f*} (γ⁻¹ x) = x` for `γ > 0`
  ([BC, Theorem 14.3 (ii)][BC]), with the pointwise form
  `ConvexAnalysis.HasSubgradientAt.prox_const_mul_add_smul_prox_fenchelConjugate` for every `f`.
* `ConvexAnalysis.ConvexFun.moreauEnvelope_add_moreauEnvelope_inv_fenchelConjugate`: the **scaled
  Moreau identity** `e_γ f x + e_{γ⁻¹} f* (γ⁻¹ x) = ‖x‖² / (2γ)` ([BC, Theorem 14.3 (i)][BC]), with
  the pointwise form
  `ConvexAnalysis.HasSubgradientAt.moreauEnvelope_add_moreauEnvelope_inv_fenchelConjugate`.
* Calculus rules as equalities ([BC, Proposition 24.8][BC]):
  `ConvexAnalysis.ConvexFun.prox_comp_sub_right` (translation,
  `prox_{f(· - z)} x = z + prox_f (x - z)`),
  `ConvexAnalysis.ConvexFun.prox_add_inner` (tilt, `prox_{f + ⟪u, ·⟫} x = prox_f (x - u)`),
  `ConvexAnalysis.prox_add_const` (adding a constant),
  `ConvexAnalysis.ConvexFun.prox_add_mul_norm_sub_sq` (quadratic perturbation,
  `prox_{f + (l/2) ‖· - a‖²} x = prox_{(l+1)⁻¹ f} ((l+1)⁻¹ (x + l a))` for `l > -1`,
  also [Beck, Theorem 6.13][Beck]),
  `ConvexAnalysis.ConvexFun.prox_comp_linearIsometryEquiv` (linear isometries,
  `prox_{f ∘ U} = U⁻¹ ∘ prox_f ∘ U`), `ConvexAnalysis.ConvexFun.prox_comp_smul_sub` and
  `ConvexAnalysis.ConvexFun.prox_comp_smul` (rescaling the argument,
  `prox_{f(μ · - z)} x = μ⁻¹ (z + prox_{μ² f} (μ x - z))`), `ConvexAnalysis.ConvexFun.prox_comp_neg`
  (reflection), `ConvexAnalysis.ConvexFun.prox_const_mul_moreauEnvelope` (the Moreau envelope,
  `prox_{γ e_μ f} x = x + γ/(γ+μ) (prox_{(γ+μ) f} x - x)`),
  `ConvexAnalysis.ConvexFun.prox_const_mul_fenchelConjugate` (the conjugate,
  `prox_{γ f*} x = x - γ prox_{γ⁻¹ f} (γ⁻¹ x)`). Translation, isometries and rescaling
  need only convexity and properness, not lower semicontinuity or completeness.
* `ConvexAnalysis.ConvexFun.prox_comp_of_comp_adjoint_eq_smul`: composition with a linear map `L`
  with `L L* = μ Id` ([BC, Proposition 24.14][BC]).
* `ConvexAnalysis.ConvexFun.tendsto_moreauEnvelope_nhdsGT_zero`: for a lower semicontinuous
  convex `f` that never takes the value `⊥`, `e_γ f x → f x` as `γ ↓ 0`
  ([BC, Proposition 12.33 (ii)][BC]); the envelope increases as `γ` decreases
  (`ConvexAnalysis.antitoneOn_moreauEnvelope`). The general
  form `ConvexAnalysis.tendsto_moreauEnvelope_nhdsGT_zero` needs only lower semicontinuity at `x`
  and `e_{γ₀} f x > ⊥` for one `γ₀ > 0`, without convexity.

## Implementation notes

`prox f x` is a choice of a proximal point, and `x` if there is none. For the rules whose two sides
correspond under a bijection `e` of the base points with `e x` the new base point (translation,
isometries, rescaling), both sides fall back to `x` together when no proximal point exists, so
uniqueness (convexity and properness) suffices. The tilt rule moves the base point to `x - u`
without moving `x`, so it also needs existence: lower semicontinuity and completeness. The
quadratic perturbation moves the base point as well, but both sides have the same set of proximal
points, from which `prox` chooses, so existence alone suffices
(`ConvexAnalysis.prox_eq_prox_of_isProxAt_iff`).

The convergence of the envelope is proved directly from the definition: near `x`, `f > c` by
lower semicontinuity; away from `x`, the quadratic term `‖y - x‖² / (2γ)` exceeds the lower bound
`m - ‖y - x‖² / (2γ₀)` of `f y` by an amount that grows like `1 / γ`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 12, 14 and 24.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorems 6.13
  and 6.15.

## Tags

proximal operator, Moreau decomposition, Moreau envelope, Moreau's identity, prox calculus,
quadratic perturbation
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] {f : H → EReal} {γ : ℝ} {x p : H}

section Decomposition

/-- If `γ⁻¹ (x - p) ∈ ∂f p` with `γ > 0`, then `prox_{γ⁻¹ f*} (γ⁻¹ x) = γ⁻¹ (x - p)`, for
every `f`. -/
theorem HasSubgradientAt.prox_inv_mul_fenchelConjugate_eq (hγ : 0 < γ)
    (h : HasSubgradientAt f (γ⁻¹ • (x - p)) p) :
    prox (fun u ↦ ((γ⁻¹ : ℝ) : EReal) * fenchelConjugate f u) (γ⁻¹ • x) = γ⁻¹ • (x - p) := by
  refine HasSubgradientAt.prox_eq ?_
  have h' := h.hasSubgradientAt_fenchelConjugate.const_mul (inv_nonneg.2 hγ.le)
  rwa [show γ⁻¹ • x - γ⁻¹ • (x - p) = γ⁻¹ • p by rw [← smul_sub, sub_sub_cancel]]

/-- **Scaled Moreau decomposition**, pointwise, for every `f`: if `γ⁻¹ (x - p) ∈ ∂f p` with
`γ > 0`, then `prox_{γf} x + γ prox_{γ⁻¹ f*} (γ⁻¹ x) = x`. -/
theorem HasSubgradientAt.prox_const_mul_add_smul_prox_fenchelConjugate (hγ : 0 < γ)
    (h : HasSubgradientAt f (γ⁻¹ • (x - p)) p) :
    prox (fun y ↦ (γ : EReal) * f y) x +
      γ • prox (fun u ↦ ((γ⁻¹ : ℝ) : EReal) * fenchelConjugate f u) (γ⁻¹ • x) = x := by
  rw [h.prox_const_mul_eq hγ, h.prox_inv_mul_fenchelConjugate_eq hγ, smul_inv_smul₀ hγ.ne',
    add_sub_cancel]

/-- **Scaled Moreau identity**, pointwise, for every `f`: if `γ⁻¹ (x - p) ∈ ∂f p` with `γ > 0`,
then `e_γ f x + e_{γ⁻¹} f* (γ⁻¹ x) = ‖x‖² / (2γ)`. -/
theorem HasSubgradientAt.moreauEnvelope_add_moreauEnvelope_inv_fenchelConjugate (hγ : 0 < γ)
    (h : HasSubgradientAt f (γ⁻¹ • (x - p)) p) :
    moreauEnvelope γ f x + moreauEnvelope γ⁻¹ (fenchelConjugate f) (γ⁻¹ • x) =
      ((‖x‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
  set q := γ⁻¹ • (x - p) with hq
  have h' : HasSubgradientAt (fenchelConjugate f) p q := h.hasSubgradientAt_fenchelConjugate
  have hp1 : IsProxAt (fun y ↦ (γ : EReal) * f y) p x := by
    have h1 := h.const_mul hγ.le
    rw [smul_inv_smul₀ hγ.ne'] at h1
    exact h1.isProxAt
  have hp2 : IsProxAt (fun u ↦ ((γ⁻¹ : ℝ) : EReal) * fenchelConjugate f u) q (γ⁻¹ • x) := by
    have h2 := h'.const_mul (inv_nonneg.2 hγ.le)
    rw [show γ⁻¹ • p = γ⁻¹ • x - q by rw [hq, ← smul_sub, sub_sub_cancel]] at h2
    exact h2.isProxAt
  have hFY := hasSubgradientAt_iff_add_fenchelConjugate_eq.1 h
  obtain ⟨r, hr⟩ := h.exists_coe
  obtain ⟨s, hs⟩ := h'.exists_coe
  rw [hp1.moreauEnvelope_eq hγ, hp2.moreauEnvelope_eq (inv_pos.2 hγ), hr, hs,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  rw [hr, hs, ← EReal.coe_add, EReal.coe_eq_coe_iff, hq, real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq] at hFY
  have e1 : q - γ⁻¹ • x = -(γ⁻¹ • p) := by rw [hq, smul_sub]; abel
  rw [e1, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le), norm_sub_sq_real]
  rw [show r = γ⁻¹ * (⟪p, x⟫_ℝ - ‖p‖ ^ 2) - s by linarith]
  field_simp
  ring

variable [CompleteSpace H]

/-- `prox_{γ⁻¹ f*} (γ⁻¹ x) = γ⁻¹ (x - prox_{γf} x)` for proper lower semicontinuous convex `f`
and `γ > 0`: [BC, Proposition 24.8 (ix)][BC] with `γ⁻¹` for `γ`, at `γ⁻¹ x`. The form of [BC] is
`ConvexAnalysis.ConvexFun.prox_const_mul_fenchelConjugate`. -/
theorem ConvexFun.prox_inv_mul_fenchelConjugate (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (hγ : 0 < γ) (x : H) :
    prox (fun u ↦ ((γ⁻¹ : ℝ) : EReal) * fenchelConjugate f u) (γ⁻¹ • x) =
      γ⁻¹ • (x - prox (fun y ↦ (γ : EReal) * f y) x) :=
  ((hf.prox_const_mul_eq_iff hlsc hp hγ).1 rfl).prox_inv_mul_fenchelConjugate_eq hγ

/-- The proximal operator of `γ f*` [BC, Proposition 24.8 (ix)][BC]:
`prox_{γ f*} x = x - γ prox_{γ⁻¹ f} (γ⁻¹ x)`, for proper lower semicontinuous convex `f` and
`γ > 0`. -/
theorem ConvexFun.prox_const_mul_fenchelConjugate (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hγ : 0 < γ) (x : H) :
    prox (fun u ↦ (γ : EReal) * fenchelConjugate f u) x =
      x - γ • prox (fun y ↦ ((γ⁻¹ : ℝ) : EReal) * f y) (γ⁻¹ • x) := by
  set p := prox (fun y ↦ ((γ⁻¹ : ℝ) : EReal) * f y) (γ⁻¹ • x)
  have h := (hf.prox_const_mul_eq_iff hlsc hp (inv_pos.2 hγ) (x := γ⁻¹ • x) (p := p)).1 rfl
  rw [inv_inv, smul_sub, smul_inv_smul₀ hγ.ne'] at h
  refine HasSubgradientAt.prox_eq ?_
  rw [sub_sub_cancel]
  exact h.hasSubgradientAt_fenchelConjugate.const_mul hγ.le

/-- **Scaled Moreau decomposition** [BC, Theorem 14.3 (ii)][BC]: for proper lower semicontinuous
convex `f` and `γ > 0`, `prox_{γf} x + γ prox_{γ⁻¹ f*} (γ⁻¹ x) = x`. The case `γ = 1` is
`ConvexAnalysis.ConvexFun.prox_add_prox_fenchelConjugate`. -/
theorem ConvexFun.prox_const_mul_add_smul_prox_fenchelConjugate (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hγ : 0 < γ) (x : H) :
    prox (fun y ↦ (γ : EReal) * f y) x +
      γ • prox (fun u ↦ ((γ⁻¹ : ℝ) : EReal) * fenchelConjugate f u) (γ⁻¹ • x) = x :=
  ((hf.prox_const_mul_eq_iff hlsc hp hγ).1 rfl).prox_const_mul_add_smul_prox_fenchelConjugate hγ

/-- **Scaled Moreau identity** [BC, Theorem 14.3 (i)][BC]: for proper lower semicontinuous convex
`f` and `γ > 0`, `e_γ f x + e_{γ⁻¹} f* (γ⁻¹ x) = ‖x‖² / (2γ)`. The case `γ = 1` is
`ConvexAnalysis.ConvexFun.moreauEnvelope_add_moreauEnvelope_fenchelConjugate`. -/
theorem ConvexFun.moreauEnvelope_add_moreauEnvelope_inv_fenchelConjugate (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hγ : 0 < γ) (x : H) :
    moreauEnvelope γ f x + moreauEnvelope γ⁻¹ (fenchelConjugate f) (γ⁻¹ • x) =
      ((‖x‖ ^ 2 / (2 * γ) : ℝ) : EReal) :=
  ((hf.prox_const_mul_eq_iff hlsc hp hγ).1 rfl
    ).moreauEnvelope_add_moreauEnvelope_inv_fenchelConjugate hγ

end Decomposition

section Calculus

omit [InnerProductSpace ℝ H] in
/-- Transfer of proximal points along a bijection `e` of the base points: if the proximal points
of `g` at `x` correspond under `e` to those of a proper convex `f` at `e x`, then
`prox g x = e⁻¹ (prox f (e x))`. -/
private theorem prox_eq_symm_of_isProxAt_iff {g : H → EReal} {f : K → EReal} (hf : ConvexFun f)
    (hp : IsProper f) (e : H ≃ K) (x : H) (h : ∀ q, IsProxAt g q x ↔ IsProxAt f (e q) (e x)) :
    prox g x = e.symm (prox f (e x)) := by
  by_cases hex : ∃ q, IsProxAt f q (e x)
  · have hq := isProxAt_prox_of_exists hex
    have hg : ∃ q, IsProxAt g q x :=
      ⟨e.symm (prox f (e x)), (h _).2 (by rwa [e.apply_symm_apply])⟩
    rw [e.eq_symm_apply]
    exact ((h _).1 (isProxAt_prox_of_exists hg)).eq hf hp hq
  · have hg : ¬∃ q, IsProxAt g q x := fun ⟨q, hq⟩ ↦ hex ⟨e q, (h q).1 hq⟩
    rw [prox_of_not_exists hg, prox_of_not_exists hex, e.symm_apply_apply]

omit [InnerProductSpace ℝ H] in
/-- Translation: `p` is a proximal point of `f (· - z)` at `x` iff `p - z` is one of `f` at
`x - z`. -/
theorem isProxAt_comp_sub_right_iff (z : H) :
    IsProxAt (fun y ↦ f (y - z)) p x ↔ IsProxAt f (p - z) (x - z) := by
  simpa only [sub_eq_add_neg] using isProxAt_comp_add_right_iff (f := f) (p := p) (x := x) (-z)

/-- **Translation** [BC, Proposition 24.8 (ii)][BC]: `prox_{f(· - z)} x = z + prox_f (x - z)`, for
proper convex `f`; [BC] states it for `γ f` with `f` proper, lower semicontinuous and convex, which
is the case of `fun y ↦ (γ : EReal) * f y` here. -/
theorem ConvexFun.prox_comp_sub_right (hf : ConvexFun f) (hp : IsProper f) (z x : H) :
    prox (fun y ↦ f (y - z)) x = z + prox f (x - z) := by
  rw [prox_eq_symm_of_isProxAt_iff hf hp (Equiv.subRight z) x fun q ↦ isProxAt_comp_sub_right_iff z,
    add_comm]
  rfl

omit [InnerProductSpace ℝ H] in
/-- Adding a constant does not change the proximal points. -/
theorem isProxAt_add_const_iff (c : ℝ) : IsProxAt (fun y ↦ f y + c) p x ↔ IsProxAt f p x := by
  simp only [IsProxAt]
  refine forall_congr' fun y ↦ ?_
  rw [add_right_comm, add_right_comm (f y)]
  simpa only [addOrderIso_apply] using
    (addOrderIso c).le_iff_le (x := f p + ((‖p - x‖ ^ 2 / 2 : ℝ) : EReal))
      (y := f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal))

omit [InnerProductSpace ℝ H] in
/-- Adding a constant does not change the proximal operator, for every `f`
([BC, Proposition 24.8 (i)][BC] with `α = 0` and `u = 0`). -/
theorem prox_add_const (f : H → EReal) (c : ℝ) : prox (fun y ↦ f y + c) = prox f := by
  have h : IsProxAt (fun y ↦ f y + c) = IsProxAt f :=
    funext fun _ ↦ funext fun _ ↦ propext (isProxAt_add_const_iff c)
  funext x
  unfold prox
  rw [h]

/-- **Tilt** [BC, Proposition 24.8 (i)][BC] (with `α = 0` and `γ = 1`):
`prox_{f + ⟪u, ·⟫} x = prox_f (x - u)` for proper lower semicontinuous convex `f`. The form with
proximal points, `ConvexAnalysis.isProxAt_add_inner_iff`, holds for every `f`. -/
theorem ConvexFun.prox_add_inner [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (u x : H) :
    prox (fun y ↦ f y + (⟪u, y⟫_ℝ : EReal)) x = prox f (x - u) := by
  have h₁ := hf.isProxAt_prox hlsc (x - u)
  have h₂ : IsProxAt (fun y ↦ f y + (⟪u, y⟫_ℝ : EReal)) (prox f (x - u)) x :=
    (isProxAt_add_inner_iff u).2 h₁
  exact ((isProxAt_add_inner_iff u).1 (isProxAt_prox_of_exists ⟨_, h₂⟩)).eq hf hp h₁

omit [InnerProductSpace ℝ H] in
/-- Two functions with the same proximal points at `x` and `x'`, one of which exists, have the same
proximal operator values: `prox g x = prox g' x'`, for every `g`, `g'` (no uniqueness needed,
since `prox` chooses from the same set). -/
theorem prox_eq_prox_of_isProxAt_iff {g g' : H → EReal} {x' : H}
    (h : ∀ q, IsProxAt g q x ↔ IsProxAt g' q x') (hex : ∃ q, IsProxAt g' q x') :
    prox g x = prox g' x' := by
  have hP : (fun q ↦ IsProxAt g q x) = fun q ↦ IsProxAt g' q x' :=
    funext fun q ↦ propext (h q)
  have hex' : ∃ q, IsProxAt g q x := hex.imp fun q hq ↦ (h q).2 hq
  have key : ∀ (P Q : H → Prop), P = Q → ∀ (hP : ∃ q, P q) (hQ : ∃ q, Q q),
      hP.choose = hQ.choose := by
    rintro P _ rfl hP hQ
    rfl
  rw [prox, prox, dite_eq_left hex', dite_eq_left hex]
  exact key _ _ hP hex' hex

/-- **Quadratic perturbation**: for `l > -1`, `p` is a proximal point of `f + (l / 2) ‖· - a‖²` at
`x` iff it is one of `(l + 1)⁻¹ f` at `(l + 1)⁻¹ (x + l a)`, for every `f`. -/
theorem isProxAt_add_mul_norm_sub_sq_iff {l : ℝ} (hl : -1 < l) (a : H) :
    IsProxAt (fun y ↦ f y + ((l / 2 * ‖y - a‖ ^ 2 : ℝ) : EReal)) p x ↔
      IsProxAt (fun y ↦ (((l + 1)⁻¹ : ℝ) : EReal) * f y) p ((l + 1)⁻¹ • (x + l • a)) := by
  have hl1 : 0 < l + 1 := by linarith
  rw [isProxAt_const_mul_iff_forall (inv_pos.2 hl1)]
  set c := (l + 1)⁻¹ • (x + l • a)
  set K := l / 2 * ‖a‖ ^ 2 + ‖x‖ ^ 2 / 2 - (l + 1) / 2 * ‖c‖ ^ 2
  have key : ∀ y : H, l / 2 * ‖y - a‖ ^ 2 + ‖y - x‖ ^ 2 / 2 =
      ‖y - c‖ ^ 2 / (2 * (l + 1)⁻¹) + K := by
    intro y
    have hc : ⟪y, c⟫_ℝ = (l + 1)⁻¹ * (⟪y, x⟫_ℝ + l * ⟪y, a⟫_ℝ) := by
      simp only [c, real_inner_smul_right, inner_add_right]
    simp only [K]
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real y c, hc]
    field_simp
    ring
  simp only [IsProxAt]
  refine forall_congr' fun y ↦ ?_
  rw [add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add, key, key, EReal.coe_add,
    EReal.coe_add, ← add_assoc, ← add_assoc]
  simpa only [addOrderIso_apply] using
    (addOrderIso K).le_iff_le (x := f p + ((‖p - c‖ ^ 2 / (2 * (l + 1)⁻¹) : ℝ) : EReal))
      (y := f y + ((‖y - c‖ ^ 2 / (2 * (l + 1)⁻¹) : ℝ) : EReal))

/-- **Proximal point of a quadratic perturbation** [BC, Proposition 24.8 (i)][BC] (with `γ = 1`,
`u = 0`, `β = 0`), [Beck, Theorem 6.13][Beck]: for a lower semicontinuous convex `f` on a
complete space and `l > -1`,
`prox_{f + (l / 2) ‖· - a‖²} x = prox_{(l + 1)⁻¹ f} ((l + 1)⁻¹ (x + l a))`. [BC] states it for
`f ∈ Γ₀(H)` and `l ≥ 0`, [Beck] in finite dimension for `l > 0`; for `-1 < l < 0` the
perturbed function need not be convex, and the rule still holds. Neither properness nor uniqueness
is needed (`ConvexAnalysis.prox_eq_prox_of_isProxAt_iff`); the form with proximal points,
`ConvexAnalysis.isProxAt_add_mul_norm_sub_sq_iff`, holds for every `f`. The tilt `⟪u, ·⟫` of
[BC] is `ConvexAnalysis.ConvexFun.prox_add_inner`. -/
theorem ConvexFun.prox_add_mul_norm_sub_sq [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) {l : ℝ} (hl : -1 < l) (a x : H) :
    prox (fun y ↦ f y + ((l / 2 * ‖y - a‖ ^ 2 : ℝ) : EReal)) x =
      prox (fun y ↦ (((l + 1)⁻¹ : ℝ) : EReal) * f y) ((l + 1)⁻¹ • (x + l • a)) := by
  have hl1 : 0 ≤ (l + 1)⁻¹ := inv_nonneg.2 (by linarith)
  exact prox_eq_prox_of_isProxAt_iff (fun q ↦ isProxAt_add_mul_norm_sub_sq_iff hl a)
    ((hf.const_mul hl1).exists_isProxAt (lowerSemicontinuous_const_mul hlsc hl1) _)

/-- Composition with a linear isometry equivalence `U`: `p` is a proximal point of `f ∘ U` at `x`
iff `U p` is one of `f` at `U x`. -/
theorem isProxAt_comp_linearIsometryEquiv_iff {f : K → EReal} (U : H ≃ₗᵢ[ℝ] K) :
    IsProxAt (f ∘ U) p x ↔ IsProxAt f (U p) (U x) := by
  simp only [IsProxAt, Function.comp_apply]
  constructor
  · intro h w
    obtain ⟨y, rfl⟩ := U.surjective w
    rw [← map_sub, ← map_sub, U.norm_map, U.norm_map]
    exact h y
  · intro h y
    have := h (U y)
    rwa [← map_sub, ← map_sub, U.norm_map, U.norm_map] at this

/-- **Composition with a linear isometry** [BC, Proposition 24.8 (iv)][BC]: for a linear isometry
equivalence `U : H ≃ K` (a unitary map, `U⁻¹ = U*`) and proper convex `f`,
`prox_{f ∘ U} x = U⁻¹ (prox_f (U x))`. [BC] states it for `H = K` and `f` proper, lower
semicontinuous and convex. -/
theorem ConvexFun.prox_comp_linearIsometryEquiv {f : K → EReal} (hf : ConvexFun f)
    (hp : IsProper f) (U : H ≃ₗᵢ[ℝ] K) (x : H) : prox (f ∘ U) x = U.symm (prox f (U x)) :=
  prox_eq_symm_of_isProxAt_iff hf hp U.toLinearEquiv.toEquiv x fun _ ↦
    isProxAt_comp_linearIsometryEquiv_iff U

/-- Rescaling the argument: for `μ ≠ 0`, `p` is a proximal point of `f (μ · - z)` at `x` iff
`μ p - z` is one of `μ² f` at `μ x - z`. -/
theorem isProxAt_comp_smul_sub_iff {μ : ℝ} (hμ : μ ≠ 0) (z : H) :
    IsProxAt (fun y ↦ f (μ • y - z)) p x ↔
      IsProxAt (fun y ↦ ((μ ^ 2 : ℝ) : EReal) * f y) (μ • p - z) (μ • x - z) := by
  rw [isProxAt_const_mul_iff_forall (by positivity)]
  have e : ∀ y : H, ‖(μ • y - z) - (μ • x - z)‖ ^ 2 / (2 * μ ^ 2) = ‖y - x‖ ^ 2 / 2 := by
    intro y
    rw [sub_sub_sub_cancel_right, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  simp only [IsProxAt]
  constructor
  · intro h w
    obtain ⟨y, rfl⟩ : ∃ y, w = μ • y - z :=
      ⟨μ⁻¹ • (w + z), by rw [smul_inv_smul₀ hμ, add_sub_cancel_right]⟩
    rw [e, e]
    exact h y
  · intro h y
    have := h (μ • y - z)
    rwa [e, e] at this

/-- **Rescaling the argument** [BC, Proposition 24.8 (v)][BC]: for `μ ≠ 0` and proper convex `f`,
`prox_{f(μ · - z)} x = μ⁻¹ (z + prox_{μ² f} (μ x - z))`. [BC] states it for `γ f` with `f` proper,
lower semicontinuous and convex, which is the case of `fun y ↦ (γ : EReal) * f y` here. -/
theorem ConvexFun.prox_comp_smul_sub (hf : ConvexFun f) (hp : IsProper f) {μ : ℝ} (hμ : μ ≠ 0)
    (z x : H) :
    prox (fun y ↦ f (μ • y - z)) x =
      μ⁻¹ • (z + prox (fun y ↦ ((μ ^ 2 : ℝ) : EReal) * f y) (μ • x - z)) := by
  let e : H ≃ H :=
    { toFun := fun y ↦ μ • y - z
      invFun := fun w ↦ μ⁻¹ • (w + z)
      left_inv := fun y ↦ by simp [hμ]
      right_inv := fun w ↦ by simp [hμ] }
  rw [prox_eq_symm_of_isProxAt_iff (hf.const_mul (by positivity)) (hp.const_mul (by positivity))
    e x fun q ↦ isProxAt_comp_smul_sub_iff hμ z, add_comm z]
  rfl

/-- **Rescaling the argument** [BC, Proposition 24.8 (v)][BC] with `z = 0`: for `μ ≠ 0` and
proper convex `f`, `prox_{f(μ ·)} x = μ⁻¹ prox_{μ² f} (μ x)`. -/
theorem ConvexFun.prox_comp_smul (hf : ConvexFun f) (hp : IsProper f) {μ : ℝ} (hμ : μ ≠ 0)
    (x : H) :
    prox (fun y ↦ f (μ • y)) x = μ⁻¹ • prox (fun y ↦ ((μ ^ 2 : ℝ) : EReal) * f y) (μ • x) := by
  simpa using hf.prox_comp_smul_sub hp hμ 0 x

/-- **Reflection** [BC, Proposition 24.8 (vi)][BC]: `prox_{f(-·)} x = -prox_f (-x)`, for proper
convex `f`; [BC] states it for `f` proper, lower semicontinuous and convex. -/
theorem ConvexFun.prox_comp_neg (hf : ConvexFun f) (hp : IsProper f) (x : H) :
    prox (fun y ↦ f (-y)) x = -prox f (-x) := by
  have h := hf.prox_comp_smul hp (μ := -1) (by norm_num) x
  simp only [neg_smul, one_smul, inv_neg, inv_one, neg_one_sq, EReal.coe_one, one_mul] at h
  exact h

/-- **Composition with a linear map `L` with `L L* = μ Id`** [BC, Proposition 24.14][BC]
(special case of [Beck, Theorem 6.15][Beck], which also allows a shift):
`prox_{f ∘ L} x = x + μ⁻¹ L* (prox_{μ f} (L x) - L x)` for proper lower semicontinuous convex `f`
and `μ > 0`. -/
theorem ConvexFun.prox_comp_of_comp_adjoint_eq_smul [CompleteSpace H] [CompleteSpace K]
    {f : K → EReal} (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hp : IsProper f)
    (L : H →L[ℝ] K) {μ : ℝ} (hμ : 0 < μ)
    (hL : ∀ y, L (ContinuousLinearMap.adjoint L y) = μ • y) (x : H) :
    prox (f ∘ L) x = x + μ⁻¹ •
      ContinuousLinearMap.adjoint L (prox (fun y ↦ (μ : EReal) * f y) (L x) - L x) := by
  have h := (hf.prox_const_mul_eq_iff hlsc hp hμ (x := L x)).1 rfl
  set q := prox (fun y ↦ (μ : EReal) * f y) (L x)
  have hq : L (x + μ⁻¹ • ContinuousLinearMap.adjoint L (q - L x)) = q := by
    rw [map_add, map_smul, hL, inv_smul_smul₀ hμ.ne', add_sub_cancel]
  refine HasSubgradientAt.prox_eq ?_
  have h2 := HasSubgradientAt.comp_continuousLinearMap L (hq.symm ▸ h)
  convert h2 using 1
  rw [sub_add_cancel_left, map_smul, ← smul_neg, ← map_neg, neg_sub, hq]

/-- The proximal point of `γ e_μ f` from a subgradient, for every `f` and `γ, μ > 0`: if
`(x - p) / (γ + μ) ∈ ∂f p`, then `prox_{γ e_μ f} x = x + γ/(γ+μ) (p - x)`. The point
`q = x + γ/(γ+μ) (p - x)` satisfies `(q - p) / μ = (x - p) / (γ + μ) = (x - q) / γ`, so `p` is the
proximal point of `μ f` at `q` and `(x - q) / γ ∈ ∂(e_μ f) q`. -/
theorem HasSubgradientAt.prox_const_mul_moreauEnvelope_eq {μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (h : HasSubgradientAt f ((γ + μ)⁻¹ • (x - p)) p) :
    prox (fun y ↦ (γ : EReal) * moreauEnvelope μ f y) x = x + (γ / (γ + μ)) • (p - x) := by
  have hγμ : γ + μ ≠ 0 := (add_pos hγ hμ).ne'
  refine HasSubgradientAt.prox_const_mul_eq hγ ?_
  have e1 : μ⁻¹ • (x + (γ / (γ + μ)) • (p - x) - p) = (γ + μ)⁻¹ • (x - p) := by
    rw [show x + (γ / (γ + μ)) • (p - x) - p = (μ / (γ + μ)) • (x - p) by
      rw [smul_sub, smul_sub, div_eq_mul_inv, div_eq_mul_inv]
      match_scalars <;> field_simp <;> ring, smul_smul]
    congr 1
    field_simp
  have e2 : γ⁻¹ • (x - (x + (γ / (γ + μ)) • (p - x))) = (γ + μ)⁻¹ • (x - p) := by
    rw [sub_add_cancel_left, ← smul_neg, neg_sub, smul_smul]
    congr 1
    field_simp
  rw [e2]
  have h' := HasSubgradientAt.hasSubgradientAt_moreauEnvelope hμ (x := x + (γ / (γ + μ)) • (p - x))
    (by rwa [e1])
  rwa [e1] at h'

/-- **The proximal operator of a Moreau envelope** [BC, Proposition 24.8 (vii)][BC]: for proper
lower semicontinuous convex `f` and `γ, μ > 0`,
`prox_{γ e_μ f} x = x + γ/(γ+μ) (prox_{(γ+μ) f} x - x)`. -/
theorem ConvexFun.prox_const_mul_moreauEnvelope [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) {μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (x : H) :
    prox (fun y ↦ (γ : EReal) * moreauEnvelope μ f y) x =
      x + (γ / (γ + μ)) • (prox (fun y ↦ ((γ + μ : ℝ) : EReal) * f y) x - x) :=
  ((hf.prox_const_mul_eq_iff hlsc hp (add_pos hγ hμ)).1 rfl).prox_const_mul_moreauEnvelope_eq hγ hμ

end Calculus

section Envelope

omit [InnerProductSpace ℝ H] in
/-- **Convergence of the Moreau envelope** as `γ ↓ 0`: `e_γ f x → f x`, for every `f` that is
lower semicontinuous at `x` and has `e_{γ₀} f x > ⊥` for some `γ₀ > 0` (that is, `f` is bounded
below by `m - ‖· - x‖² / (2γ₀)` for some real `m`). No convexity is needed;
[BC, Proposition 12.33 (ii)][BC] states it for proper lower semicontinuous convex `f` (see
`ConvexAnalysis.ConvexFun.tendsto_moreauEnvelope_nhdsGT_zero`). -/
theorem tendsto_moreauEnvelope_nhdsGT_zero {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hb : ⊥ < moreauEnvelope γ₀ f x) (hlsc : LowerSemicontinuousAt f x) :
    Tendsto (fun γ ↦ moreauEnvelope γ f x) (𝓝[>] 0) (𝓝 (f x)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_,
    fun c hc ↦ Eventually.of_forall fun γ ↦ (moreauEnvelope_le γ f x).trans_lt hc⟩
  obtain ⟨c', hcc', hc'x⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨m, -, hm⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  have hm' : ∀ y, (m : EReal) ≤ f y + ((‖y - x‖ ^ 2 / (2 * γ₀) : ℝ) : EReal) :=
    fun y ↦ hm.le.trans (moreauEnvelope_le_add γ₀ f x y)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc c' hc'x)
  set K := γ₀⁻¹ + max 0 (2 * (c' - m) / δ ^ 2)
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Ioi 0 ∧ K ≤ γ⁻¹ :=
    eventually_mem_nhdsWithin.and (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop K))
  filter_upwards [hev] with γ ⟨hγ, hK⟩
  rw [mem_Ioi] at hγ
  refine hcc'.trans_le (le_iInf fun y ↦ ?_)
  by_cases hy : dist y x < δ
  · exact (hball hy).le.trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))
  rw [not_lt, dist_eq_norm] at hy
  have hγγ : ‖y - x‖ ^ 2 / (2 * γ) =
      ‖y - x‖ ^ 2 / (2 * γ₀) + ‖y - x‖ ^ 2 * (γ⁻¹ - γ₀⁻¹) / 2 := by
    field_simp
    ring
  have hkey : c' - m ≤ ‖y - x‖ ^ 2 * (γ⁻¹ - γ₀⁻¹) / 2 := by
    have h1 : 2 * (c' - m) / δ ^ 2 ≤ γ⁻¹ - γ₀⁻¹ := by
      linarith [le_max_right 0 (2 * (c' - m) / δ ^ 2)]
    have h0 : 0 ≤ γ⁻¹ - γ₀⁻¹ := by linarith [le_max_left 0 (2 * (c' - m) / δ ^ 2)]
    have hδ2 : δ ^ 2 ≤ ‖y - x‖ ^ 2 := pow_le_pow_left₀ hδ.le hy 2
    have h2 : 2 * (c' - m) ≤ (γ⁻¹ - γ₀⁻¹) * δ ^ 2 := (div_le_iff₀ (by positivity)).1 h1
    nlinarith
  rw [hγγ, EReal.coe_add, ← add_assoc]
  calc (c' : EReal) = (m : EReal) + ((c' - m : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
    _ ≤ _ := add_le_add (hm' y) (EReal.coe_le_coe_iff.2 hkey)

/-- **Convergence of the Moreau envelope** [BC, Proposition 12.33 (ii)][BC]: for a lower
semicontinuous convex `f` that never takes the value `⊥`, `e_γ f x → f x` as `γ ↓ 0`, increasing
(`ConvexAnalysis.antitoneOn_moreauEnvelope`), at every `x`, also where `f x = ⊤`. [BC] states it
for proper `f`; here `f ≡ ⊤` is allowed. -/
theorem ConvexFun.tendsto_moreauEnvelope_nhdsGT_zero [CompleteSpace H] (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hbot : ∀ y, f y ≠ ⊥) (x : H) :
    Tendsto (fun γ ↦ moreauEnvelope γ f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨u, c, hmin⟩ := hf.exists_affine_minorant hlsc hbot
  refine ConvexAnalysis.tendsto_moreauEnvelope_nhdsGT_zero one_pos ?_ (hlsc x)
  exact (EReal.bot_lt_coe (⟪x, u⟫_ℝ - ‖u‖ ^ 2 / 2 - c)).trans_le
    (le_iInf fun y ↦ by simpa using coe_le_add_norm_sq (x := x) hmin y)

end Envelope

end ConvexAnalysis
