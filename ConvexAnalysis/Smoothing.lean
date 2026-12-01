/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.MoreauEnvelope
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Nesterov's smoothing technique

For a real valued `Φ` that is `κ`-strongly convex on a closed convex set `Q` of a real Hilbert
space `V`, the function `y ↦ sup_{u ∈ Q} (⟪y, u⟫ - Φ u)`, the Fenchel conjugate of `Φ + ι_Q`, is
differentiable, its gradient at `y` is the unique maximizer `u y`, and `u` is `κ⁻¹`-Lipschitz.
Nesterov's smoothing of the max-type function `f x = sup_{u ∈ Q} (⟪A x, u⟫ - φ u)` adds a
prox-function: `f_μ x = sup_{u ∈ Q} (⟪A x, u⟫ - φ u - μ d u)` with `d` `σ`-strongly convex on `Q`.
Then `f_μ` is convex and differentiable with gradient `A† (u_μ x)`, the gradient is
`‖A‖² / (μ σ)`-Lipschitz, and `f_μ ≤ f ≤ f_μ + μ D` if `0 ≤ d ≤ D` on `Q`. For `d = ½ ‖·‖²` the
smoothing is a Moreau envelope, and for the norm it is the Huber function. The Moreau envelope
of an `ℓ`-Lipschitz function approximates it within `ℓ² μ / 2`. The complexity of the smoothing
technique with FISTA is in `SmoothingComplexity.lean`.

## Main definitions

* `ConvexAnalysis.conjugateOn Q Φ y = ⨆ u : Q, ⟪y, u⟫ - Φ u`, the real valued conjugate of
  `Φ + ι_Q`.
* `ConvexAnalysis.nesterovSmoothing A Q φ d μ x = conjugateOn Q (φ + μ d) (A x)`, Nesterov's
  smoothing `f_μ`; `nesterovSmoothing A Q φ d 0` is the nonsmooth function `f`
  (`ConvexAnalysis.nesterovSmoothing_zero`).
* `ConvexAnalysis.huber μ x`, the Huber function: `‖x‖² / (2μ)` if `‖x‖ ≤ μ`, `‖x‖ - μ / 2`
  otherwise; `huber 0 = ‖·‖` (`ConvexAnalysis.huber_zero`).

## Main statements

For `Φ` `κ`-strongly convex on `Q` with `κ > 0`:

* `ConvexAnalysis.exists_isMaxOn_inner_sub`: the maximizer of `⟪y, ·⟫ - Φ` on `Q` exists if `V` is
  complete, `Q` is closed and nonempty and `Φ` is lower semicontinuous on `Q`; it is unique
  (`ConvexAnalysis.eq_of_isMaxOn_inner_sub`), with quadratic decay
  `ConvexAnalysis.inner_sub_add_le_of_isMaxOn`, and it attains the conjugate
  (`ConvexAnalysis.conjugateOn_eq_of_isMaxOn`).
* `ConvexAnalysis.hasGradientAt_conjugateOn`: the **conjugate of a strongly convex function is
  differentiable**, with gradient the maximizer (`ConvexAnalysis.gradient_conjugateOn`), from the
  sandwich `0 ≤ F z - F y - ⟪z - y, p⟫ ≤ ‖z - y‖² / (2κ)`
  (`ConvexAnalysis.conjugateOn_le_of_isMaxOn`, `ConvexAnalysis.le_conjugateOn_of_isMaxOn`); the
  maximizers are `κ⁻¹`-Lipschitz in `y` (`ConvexAnalysis.mul_norm_sub_le_of_isMaxOn`), so the
  gradient is `κ⁻¹`-Lipschitz (`ConvexAnalysis.norm_gradient_conjugateOn_sub_le`); the conjugate
  is convex (`ConvexAnalysis.convexOn_conjugateOn`).
* **Nesterov's smoothing theorem**: `ConvexAnalysis.exists_isMaxOn_nesterovSmoothing` (the
  maximizer `u_μ x` exists), `ConvexAnalysis.hasGradientAt_nesterovSmoothing` and
  `ConvexAnalysis.gradient_nesterovSmoothing` (`f_μ` has gradient `A† (u_μ x)`),
  `ConvexAnalysis.norm_gradient_nesterovSmoothing_sub_le` (the gradient is
  `‖A‖² / (μ σ)`-Lipschitz) and `ConvexAnalysis.convexOn_nesterovSmoothing` (`f_μ` is convex).
* `ConvexAnalysis.nesterovSmoothing_le_and_le_add`: the approximation `f_μ x ≤ f x ≤ f_μ x + μ D`,
  from `ConvexAnalysis.nesterovSmoothing_le` and `ConvexAnalysis.le_nesterovSmoothing_add`
  (stated where `f x`, `f_μ x` are finite). Its hypotheses force `Q` to be bounded:
  `σ ‖u - v‖² ≤ 8 D` on `Q` (`ConvexAnalysis.mul_norm_sub_sq_le_of_strongConvexOn`), so
  `diam Q ≤ √(8 D / σ)` (`ConvexAnalysis.diam_le_of_strongConvexOn`,
  `ConvexAnalysis.isBounded_of_strongConvexOn`). The prox-function `½ ‖·‖²` is `1`-strongly
  convex (`ConvexAnalysis.strongConvexOn_half_norm_sq`).
* `ConvexAnalysis.coe_nesterovSmoothing_eq_moreauEnvelope`: for `d = ½ ‖·‖²`,
  `f_μ x = e_μ h* (A x)` with `h = φ + ι_Q`, that is `(h + μ ‖·‖² / 2)* = e_μ (h*)`; so for
  `A = id` the smoothing is the **Moreau envelope** of `f`
  (`ConvexAnalysis.moreauEnvelope_coe_nesterovSmoothing_zero`, for `f` finite, for example for
  bounded `Q` by `ConvexAnalysis.bddAbove_inner_sub_of_isBounded`). The bridge to the Fenchel
  conjugate is `ConvexAnalysis.fenchelConjugate_coe_add_convexIndicator_eq_conjugateOn`, with
  `ConvexAnalysis.fenchelConjugate_coe_add_convexIndicator_le_iff`,
  `ConvexAnalysis.inner_sub_le_fenchelConjugate_coe_add_convexIndicator` and
  `ConvexAnalysis.fenchelConjugate_coe_add_convexIndicator_eq_of_isMaxOn`.
* `ConvexAnalysis.toReal_moreauEnvelope_le_and_le_add`: the **Moreau envelope of an
  `ℓ`-Lipschitz function** approximates it, `e_μ h ≤ h ≤ e_μ h + ℓ² μ / 2`.
* `ConvexAnalysis.nesterovSmoothing_closedBall_eq_huber`: the **Huber function is Nesterov's
  smoothing of the norm**, with `Q` the unit ball, `φ = 0`, `d = ½ ‖·‖²` and the maximizer
  `x / max ‖x‖ μ` (`ConvexAnalysis.isMaxOn_huber`); the nonsmooth function is the norm
  (`ConvexAnalysis.conjugateOn_closedBall_zero`). So `H_μ` is convex
  (`ConvexAnalysis.convexOn_huber`), has the gradient `x / max ‖x‖ μ`
  (`ConvexAnalysis.hasGradientAt_huber`, `ConvexAnalysis.gradient_huber`), which is
  `μ⁻¹`-Lipschitz (`ConvexAnalysis.norm_gradient_huber_sub_le`), and `H_μ ≤ ‖·‖ ≤ H_μ + μ / 2`
  (`ConvexAnalysis.huber_le_norm`, `ConvexAnalysis.norm_le_huber_add`); and `H_μ = e_μ ‖·‖`
  (`ConvexAnalysis.moreauEnvelope_norm`).

## Implementation notes

Nesterov works in finite dimension with arbitrary norms and their dual norms; the library states
the Euclidean (Hilbert space) case, with the norm of the inner product on both spaces, so that the
operator norm `‖A‖₁,₂` is Mathlib's `‖A‖`. Strong convexity is Mathlib's `StrongConvexOn Q σ d`.
The functions are real valued; `φ` and `d` matter on `Q` only, and `φ` need only be convex and
lower semicontinuous on `Q`, `d` lower semicontinuous on `Q` (Nesterov assumes continuity).
Nesterov assumes `Q` bounded. Here only the statements of [Nesterov, Theorem 6.1.1][Nesterov]
(the maximizer, the gradient, its Lipschitz constant, convexity) allow an unbounded `Q`. The
approximation (6.1.16) and S-FISTA (`SmoothingComplexity.lean`) assume `0 ≤ d ≤ D` on `Q`, and
with the `σ`-strong convexity of `d` this forces `diam Q ≤ √(8 D / σ)`
(`ConvexAnalysis.diam_le_of_strongConvexOn`); so boundedness is not assumed separately there.

The maximizer is a proximal point: with `ψ = Φ - κ/2 ‖·‖² + ι_Q`, which is convex and lower
semicontinuous, `p` maximizes `⟪y, ·⟫ - Φ` on `Q` iff it is the proximal point of `κ⁻¹ ψ` at
`κ⁻¹ y`. So existence comes from `ConvexAnalysis.ConvexFun.exists_isProxAt`, with no compactness.
Differentiability and the Lipschitz bound are proved directly from the quadratic decay of the
strongly concave objective at its maximizer, as in [Nesterov, Theorem 6.1.1][Nesterov].

`conjugateOn` is a real supremum, which Lean sets to `0` where it is unbounded; the Moreau envelope
is taken of an `EReal` function, so the identification with the Moreau envelope of `f` assumes the
supremum finite everywhere, while the form with the Fenchel conjugate `h*` needs no such
assumption. The identity `(h + μ ‖·‖² / 2)* = e_μ (h*)` is proved directly: the maximizer
`p = u_μ y` also maximizes `⟪y - μ p, ·⟫ - φ` on `Q`, so `y - μ p` attains the Moreau envelope.

## References

* [Yu. Nesterov, *Smooth minimization of non-smooth functions*][Nesterov2005], Math. Program. 103
  (2005), 127–152.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 6.1, Theorem 6.1.1, (6.1.16), and (6.1.43) in Section 6.1.4.2 for the Huber function.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Theorem 18.15, Proposition 14.1, Examples 13.7 and 14.5.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, (6.43), Examples 6.54, 6.62
  and 10.53, Definition 10.43, Theorem 10.51, Section 10.8.3.

## Tags

smoothing, Nesterov smoothing, prox-function, strongly convex, Fenchel conjugate, Lipschitz
gradient, Moreau envelope, Huber function
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The real valued conjugate of `Φ + ι_Q`: `conjugateOn Q Φ y = ⨆ u : Q, ⟪y, u⟫ - Φ u`. It is
meant for sets on which the supremum is finite (Lean's `sSup` of an unbounded set is `0`). -/
noncomputable def conjugateOn (Q : Set V) (Φ : V → ℝ) (y : V) : ℝ :=
  ⨆ u : Q, (⟪y, (u : V)⟫_ℝ - Φ u)

/-- **Nesterov's smoothing** `f_μ x = sup_{u ∈ Q} (⟪A x, u⟫ - φ u - μ d u)`
[Nesterov, (6.1.14)][Nesterov]; `d` is the prox-function and `μ` the smoothing parameter. For
`μ = 0` this is the nonsmooth max-type function `f x = sup_{u ∈ Q} (⟪A x, u⟫ - φ u)`. -/
noncomputable def nesterovSmoothing (A : E →L[ℝ] V) (Q : Set V) (φ d : V → ℝ) (μ : ℝ) (x : E) :
    ℝ :=
  conjugateOn Q (fun u ↦ φ u + μ * d u) (A x)

variable {Q : Set V} {Φ : V → ℝ} {κ : ℝ}

/-- Quadratic growth at a minimizer of a strongly convex function on a convex set. -/
private theorem add_le_of_isMinOn {g : V → ℝ} (hg : StrongConvexOn Q κ g) {p v : V}
    (hp : p ∈ Q) (hmin : IsMinOn g Q p) (hv : v ∈ Q) :
    g p + κ / 2 * ‖v - p‖ ^ 2 ≤ g v := by
  have key : ∀ t : ℝ, 0 < t → t < 1 → g p + (1 - t) * (κ / 2 * ‖v - p‖ ^ 2) ≤ g v := by
    intro t ht0 ht1
    have h1 := hg.2 hp hv (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
    have h2 : g p ≤ g ((1 - t) • p + t • v) :=
      hmin (hg.1 hp hv (by linarith) ht0.le (by ring))
    simp only [smul_eq_mul] at h1
    rw [norm_sub_rev] at h1
    have h3 : t * (g p + (1 - t) * (κ / 2 * ‖v - p‖ ^ 2)) ≤ t * g v := by
      linear_combination h1 + h2
    exact le_of_mul_le_mul_left h3 ht0
  have hlim : Tendsto (fun t : ℝ ↦ g p + (1 - t) * (κ / 2 * ‖v - p‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (g p + (1 - 0) * (κ / 2 * ‖v - p‖ ^ 2))) :=
    ((continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const)).tendsto
      0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g p + (1 - t) * (κ / 2 * ‖v - p‖ ^ 2) ≤ g v := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht.1 ht.2
  simpa using le_of_tendsto hlim hev

/-- Subtracting a linear function keeps strong convexity. -/
private theorem strongConvexOn_sub_inner (h : StrongConvexOn Q κ Φ) (y : V) :
    StrongConvexOn Q κ (fun u ↦ Φ u - ⟪y, u⟫_ℝ) := by
  refine ⟨h.1, fun a ha b hb s t hs ht hst ↦ ?_⟩
  have := h.2 ha hb hs ht hst
  simp only [smul_eq_mul] at this ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linear_combination this

/-- **Quadratic decay at the maximizer**: if `p` maximizes `⟪y, ·⟫ - Φ` on `Q` and `Φ` is
`κ`-strongly convex on `Q`, then `⟪y, v⟫ - Φ v + κ / 2 ‖v - p‖² ≤ ⟪y, p⟫ - Φ p` on `Q`. -/
theorem inner_sub_add_le_of_isMaxOn (hΦ : StrongConvexOn Q κ Φ) {y p v : V} (hp : p ∈ Q)
    (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) (hv : v ∈ Q) :
    ⟪y, v⟫_ℝ - Φ v + κ / 2 * ‖v - p‖ ^ 2 ≤ ⟪y, p⟫_ℝ - Φ p := by
  have hmin : IsMinOn (fun u ↦ Φ u - ⟪y, u⟫_ℝ) Q p := fun u hu ↦ by
    have := hmax hu
    simp only [mem_ofPred_eq] at this ⊢
    linarith
  have := add_le_of_isMinOn (strongConvexOn_sub_inner hΦ y) hp hmin hv
  linarith

/-- The maximizer of `⟪y, ·⟫ - Φ` on `Q` is unique for strongly convex `Φ` (`κ > 0`). -/
theorem eq_of_isMaxOn_inner_sub (hΦ : StrongConvexOn Q κ Φ) (hκ : 0 < κ) {y p q : V}
    (hp : p ∈ Q) (hpmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) (hq : q ∈ Q)
    (hqmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q q) : p = q := by
  have hs : StrictConvexOn ℝ Q (fun u ↦ Φ u - ⟪y, u⟫_ℝ) :=
    (hΦ.strictConvexOn hκ).sub_concaveOn ((innerₗ V y).concaveOn hΦ.1)
  exact hs.eq_of_isMinOn (fun u hu ↦ by have := hpmax hu; simp at this ⊢; linarith)
    (fun u hu ↦ by have := hqmax hu; simp at this ⊢; linarith) hp hq

/-- **Existence of the maximizer** of `⟪y, ·⟫ - Φ` on a nonempty closed `Q` in a complete space,
for `Φ` `κ`-strongly convex (`κ > 0`) and lower semicontinuous on `Q`. It is the proximal point of
`κ⁻¹ (Φ - κ/2 ‖·‖² + ι_Q)` at `κ⁻¹ y`. -/
theorem exists_isMaxOn_inner_sub [CompleteSpace V] (hQ : IsClosed Q) (hQne : Q.Nonempty)
    (hΦ : StrongConvexOn Q κ Φ) (hκ : 0 < κ) (hlsc : LowerSemicontinuousOn Φ Q) (y : V) :
    ∃ p ∈ Q, IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p := by
  set ψ : V → ℝ := fun u ↦ Φ u - κ / 2 * ‖u‖ ^ 2 with hψ
  set h : V → EReal := (fun u ↦ (ψ u : EReal)) + convexIndicator Q with hh
  have hc : ConvexFun h := convexFun_coe_add_convexIndicator_iff.2 (strongConvexOn_iff_convex.1 hΦ)
  have hl : LowerSemicontinuous h := by
    refine (lowerSemicontinuous_coe_add_convexIndicator_iff hQ).2 ?_
    have hc2 : LowerSemicontinuousOn (fun u : V ↦ -(κ / 2 * ‖u‖ ^ 2)) Q :=
      (Continuous.lowerSemicontinuous (by fun_prop)).lowerSemicontinuousOn Q
    simpa [hψ, sub_eq_add_neg] using hlsc.add hc2
  have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
  obtain ⟨p, hp⟩ := (hc.const_mul hκ'.le).exists_isProxAt (lowerSemicontinuous_const_mul hl hκ'.le)
    (κ⁻¹ • y)
  rw [isProxAt_const_mul_iff_forall hκ'] at hp
  obtain ⟨q, hq⟩ := hQne
  have hpQ : p ∈ Q := by
    by_contra hpQ
    have := hp q
    simp only [hh, Pi.add_apply, convexIndicator_of_notMem hpQ, convexIndicator_of_mem hq,
      add_zero, EReal.coe_add_top, EReal.top_add_coe] at this
    exact absurd this (not_le.2 (by
      rw [← EReal.coe_add]; exact EReal.coe_lt_top _))
  refine ⟨p, hpQ, fun v hv ↦ ?_⟩
  have := hp v
  simp only [hh, Pi.add_apply, convexIndicator_of_mem hpQ, convexIndicator_of_mem hv, add_zero,
    ← EReal.coe_add, EReal.coe_le_coe_iff, hψ] at this
  simp only [mem_ofPred_eq]
  have e : ∀ w : V, ‖w - κ⁻¹ • y‖ ^ 2 / (2 * κ⁻¹) =
      κ / 2 * ‖w‖ ^ 2 - ⟪y, w⟫_ℝ + ‖y‖ ^ 2 / (2 * κ) := by
    intro w
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_of_nonneg hκ'.le,
      real_inner_comm]
    field_simp
  rw [e, e] at this
  linarith

/-- The value of `conjugateOn` at `y` is attained at a maximizer. -/
theorem conjugateOn_eq_of_isMaxOn {y p : V} (hp : p ∈ Q)
    (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) :
    conjugateOn Q Φ y = ⟪y, p⟫_ℝ - Φ p := by
  have : Nonempty Q := ⟨⟨p, hp⟩⟩
  refine le_antisymm (ciSup_le fun u ↦ hmax u.2) ?_
  refine le_ciSup_of_le ⟨⟪y, p⟫_ℝ - Φ p, ?_⟩ ⟨p, hp⟩ le_rfl
  rintro _ ⟨u, rfl⟩
  exact hmax u.2

/-- The upper half of the sandwich (a descent lemma): if `p` maximizes `⟪y, ·⟫ - Φ` on `Q`, then
`conjugateOn Q Φ z ≤ conjugateOn Q Φ y + ⟪z - y, p⟫ + ‖z - y‖² / (2κ)` for every `z`. -/
theorem conjugateOn_le_of_isMaxOn (hΦ : StrongConvexOn Q κ Φ) (hκ : 0 < κ) {y p : V}
    (hp : p ∈ Q) (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) (z : V) :
    conjugateOn Q Φ z ≤ conjugateOn Q Φ y + ⟪z - y, p⟫_ℝ + ‖z - y‖ ^ 2 / (2 * κ) := by
  have : Nonempty Q := ⟨⟨p, hp⟩⟩
  rw [conjugateOn_eq_of_isMaxOn hp hmax]
  refine ciSup_le fun ⟨u, hu⟩ ↦ ?_
  have h1 := inner_sub_add_le_of_isMaxOn hΦ hp hmax hu
  have h2 := real_inner_le_norm (z - y) (u - p)
  have h3 : ‖z - y‖ * ‖u - p‖ ≤ ‖z - y‖ ^ 2 / (2 * κ) + κ / 2 * ‖u - p‖ ^ 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖z - y‖ - κ * ‖u - p‖)]
  have e : ⟪z, u⟫_ℝ = ⟪y, u⟫_ℝ + ⟪z - y, p⟫_ℝ + ⟪z - y, u - p⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  simp only
  linarith

/-- The upper half of the sandwich shows that `conjugateOn` is finite near a maximizer. -/
private theorem bddAbove_of_isMaxOn (hΦ : StrongConvexOn Q κ Φ) (hκ : 0 < κ) {y p : V}
    (hp : p ∈ Q) (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) (z : V) :
    BddAbove (range fun u : Q ↦ ⟪z, (u : V)⟫_ℝ - Φ u) := by
  refine ⟨conjugateOn Q Φ y + ⟪z - y, p⟫_ℝ + ‖z - y‖ ^ 2 / (2 * κ), ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have : Nonempty Q := ⟨⟨p, hp⟩⟩
  refine le_trans ?_ (conjugateOn_le_of_isMaxOn hΦ hκ hp hmax z)
  have hb : BddAbove (range fun u : Q ↦ ⟪z, (u : V)⟫_ℝ - Φ u) := by
    refine ⟨conjugateOn Q Φ y + ⟪z - y, p⟫_ℝ + ‖z - y‖ ^ 2 / (2 * κ), ?_⟩
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    rw [conjugateOn_eq_of_isMaxOn hp hmax]
    have h1 := inner_sub_add_le_of_isMaxOn hΦ hp hmax hw
    have h2 := real_inner_le_norm (z - y) (w - p)
    have h3 : ‖z - y‖ * ‖w - p‖ ≤ ‖z - y‖ ^ 2 / (2 * κ) + κ / 2 * ‖w - p‖ ^ 2 := by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖z - y‖ - κ * ‖w - p‖)]
    have e : ⟪z, w⟫_ℝ = ⟪y, w⟫_ℝ + ⟪z - y, p⟫_ℝ + ⟪z - y, w - p⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    simp only
    linarith
  exact le_ciSup hb ⟨u, hu⟩

/-- The lower half of the sandwich: a maximizer `p` at `y` is a subgradient,
`conjugateOn Q Φ y + ⟪z - y, p⟫ ≤ conjugateOn Q Φ z`. -/
theorem le_conjugateOn_of_isMaxOn (hΦ : StrongConvexOn Q κ Φ) (hκ : 0 < κ) {y p : V}
    (hp : p ∈ Q) (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) (z : V) :
    conjugateOn Q Φ y + ⟪z - y, p⟫_ℝ ≤ conjugateOn Q Φ z := by
  rw [conjugateOn_eq_of_isMaxOn hp hmax]
  refine le_trans (le_of_eq ?_) (le_ciSup (bddAbove_of_isMaxOn hΦ hκ hp hmax z) ⟨p, hp⟩)
  simp only [inner_sub_left]
  ring

/-- **The conjugate of a strongly convex function is differentiable**
([BC, Theorem 18.15][BC], the implication from strong convexity of `f*` to Lipschitz continuity of
`∇f`, here for `Φ + ι_Q` with real valued `Φ`): if `Φ` is `κ`-strongly convex on `Q` (`κ > 0`)
and `p` maximizes `⟪y, ·⟫ - Φ` on `Q`, then `conjugateOn Q Φ` has gradient `p` at `y`. -/
theorem hasGradientAt_conjugateOn [CompleteSpace V] (hΦ : StrongConvexOn Q κ Φ) (hκ : 0 < κ)
    {y p : V} (hp : p ∈ Q) (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) :
    HasGradientAt (conjugateOn Q Φ) p y := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : V ↦ ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (1 / (2 * κ)) (Eventually.of_forall fun h ↦ ?_)
  have hu := conjugateOn_le_of_isMaxOn hΦ hκ hp hmax (y + h)
  have hl := le_conjugateOn_of_isMaxOn hΦ hκ hp hmax (y + h)
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le, norm_pow, norm_norm]
  simp only [add_sub_cancel_left] at hl hu
  rw [real_inner_comm] at hl hu
  have h0 : 0 ≤ 1 / (2 * κ) * ‖h‖ ^ 2 := by positivity
  rw [one_div_mul_eq_div]
  rw [one_div_mul_eq_div] at h0
  constructor <;> linarith

/-- The gradient of `conjugateOn Q Φ` at `y` is the maximizer. -/
theorem gradient_conjugateOn [CompleteSpace V] (hΦ : StrongConvexOn Q κ Φ) (hκ : 0 < κ)
    {y p : V} (hp : p ∈ Q) (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) :
    gradient (conjugateOn Q Φ) y = p :=
  (hasGradientAt_conjugateOn hΦ hκ hp hmax).gradient

/-- The maximizers are `κ⁻¹`-Lipschitz: if `p` maximizes at `y` and `q` at `z`, then
`κ ‖p - q‖ ≤ ‖y - z‖` (indeed `κ ‖p - q‖² ≤ ⟪y - z, p - q⟫`). -/
theorem mul_norm_sub_le_of_isMaxOn (hΦ : StrongConvexOn Q κ Φ) {y z p q : V}
    (hp : p ∈ Q) (hpmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) (hq : q ∈ Q)
    (hqmax : IsMaxOn (fun u ↦ ⟪z, u⟫_ℝ - Φ u) Q q) : κ * ‖p - q‖ ≤ ‖y - z‖ := by
  have h1 := inner_sub_add_le_of_isMaxOn hΦ hp hpmax hq
  have h2 := inner_sub_add_le_of_isMaxOn hΦ hq hqmax hp
  have e : ⟪y - z, p - q⟫_ℝ = ⟪y, p⟫_ℝ - ⟪y, q⟫_ℝ - ⟪z, p⟫_ℝ + ⟪z, q⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have h3 := real_inner_le_norm (y - z) (p - q)
  rw [norm_sub_rev q p] at h1
  have h4 : κ * ‖p - q‖ ^ 2 ≤ ‖y - z‖ * ‖p - q‖ := by linarith
  rcases (norm_nonneg (p - q)).eq_or_lt with h5 | h5
  · rw [← h5, mul_zero]
    exact norm_nonneg _
  · nlinarith

/-- The gradient of the conjugate of a `κ`-strongly convex function is `κ⁻¹`-Lipschitz
([BC, Theorem 18.15][BC]), if the maximizers exist everywhere (`exists_isMaxOn_inner_sub`). -/
theorem norm_gradient_conjugateOn_sub_le [CompleteSpace V] (hQ : IsClosed Q) (hQne : Q.Nonempty)
    (hΦ : StrongConvexOn Q κ Φ) (hκ : 0 < κ) (hlsc : LowerSemicontinuousOn Φ Q) (y z : V) :
    ‖gradient (conjugateOn Q Φ) y - gradient (conjugateOn Q Φ) z‖ ≤ κ⁻¹ * ‖y - z‖ := by
  obtain ⟨p, hp, hpmax⟩ := exists_isMaxOn_inner_sub hQ hQne hΦ hκ hlsc y
  obtain ⟨q, hq, hqmax⟩ := exists_isMaxOn_inner_sub hQ hQne hΦ hκ hlsc z
  rw [gradient_conjugateOn hΦ hκ hp hpmax, gradient_conjugateOn hΦ hκ hq hqmax,
    inv_mul_eq_div, le_div_iff₀ hκ, mul_comm]
  exact mul_norm_sub_le_of_isMaxOn hΦ hp hpmax hq hqmax

/-- The conjugate of a `κ`-strongly convex, lower semicontinuous `Φ` on a nonempty closed `Q` is
convex. -/
theorem convexOn_conjugateOn [CompleteSpace V] (hQ : IsClosed Q) (hQne : Q.Nonempty)
    (hΦ : StrongConvexOn Q κ Φ) (hκ : 0 < κ) (hlsc : LowerSemicontinuousOn Φ Q) :
    ConvexOn ℝ univ (conjugateOn Q Φ) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
  obtain ⟨p, hp, hpmax⟩ := exists_isMaxOn_inner_sub hQ hQne hΦ hκ hlsc (a • y + b • z)
  obtain ⟨p1, hp1, hmax1⟩ := exists_isMaxOn_inner_sub hQ hQne hΦ hκ hlsc y
  obtain ⟨p2, hp2, hmax2⟩ := exists_isMaxOn_inner_sub hQ hQne hΦ hκ hlsc z
  rw [conjugateOn_eq_of_isMaxOn hp hpmax, conjugateOn_eq_of_isMaxOn hp1 hmax1,
    conjugateOn_eq_of_isMaxOn hp2 hmax2]
  have h1 : ⟪y, p⟫_ℝ - Φ p ≤ ⟪y, p1⟫_ℝ - Φ p1 := hmax1 hp
  have h2 : ⟪z, p⟫_ℝ - Φ p ≤ ⟪z, p2⟫_ℝ - Φ p2 := hmax2 hp
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  have e : Φ p = a * Φ p + b * Φ p := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-! ### Nesterov's smoothing -/

variable {A : E →L[ℝ] V} {φ d : V → ℝ} {σ μ D : ℝ}

/-- `φ + μ d` is `μ σ`-strongly convex on `Q` if `φ` is convex and `d` is `σ`-strongly convex on
`Q`, `μ ≥ 0`. -/
private theorem strongConvexOn_add_mul (hφ : ConvexOn ℝ Q φ) (hd : StrongConvexOn Q σ d)
    (hμ : 0 ≤ μ) : StrongConvexOn Q (μ * σ) (fun u ↦ φ u + μ * d u) := by
  refine ⟨hφ.1, fun a ha b hb s t hs ht hst ↦ ?_⟩
  have h1 := hφ.2 ha hb hs ht hst
  have h2 := hd.2 ha hb hs ht hst
  simp only [smul_eq_mul] at h1 h2 ⊢
  have h3 := mul_le_mul_of_nonneg_left h2 hμ
  linarith

omit [InnerProductSpace ℝ V] in
/-- A positive multiple of a lower semicontinuous function is lower semicontinuous. -/
private theorem lowerSemicontinuousOn_const_mul {f : V → ℝ} (hf : LowerSemicontinuousOn f Q)
    {c : ℝ} (hc : 0 < c) : LowerSemicontinuousOn (fun u ↦ c * f u) Q := by
  intro x hx y hy
  have : y / c < f x := by rw [div_lt_iff₀' hc]; exact hy
  filter_upwards [hf x hx _ this] with z hz
  exact (div_lt_iff₀' hc).1 hz

omit [InnerProductSpace ℝ V] in
/-- `φ + μ d` is lower semicontinuous on `Q` if `φ` and `d` are, `μ > 0`. -/
private theorem lowerSemicontinuousOn_add_mul (hφlsc : LowerSemicontinuousOn φ Q)
    (hdlsc : LowerSemicontinuousOn d Q) (hμ : 0 < μ) :
    LowerSemicontinuousOn (fun u ↦ φ u + μ * d u) Q :=
  hφlsc.add (lowerSemicontinuousOn_const_mul hdlsc hμ)

/-- For `μ = 0`, `nesterovSmoothing` is the nonsmooth function `f x = conjugateOn Q φ (A x)`. -/
@[simp] theorem nesterovSmoothing_zero (x : E) :
    nesterovSmoothing A Q φ d 0 x = conjugateOn Q φ (A x) := by
  simp [nesterovSmoothing, conjugateOn]

/-- The smoothing problem has a maximizer `u_μ x` at every `x` (unique by
`eq_of_isMaxOn_inner_sub`), for a nonempty closed `Q`, `φ` convex and lower semicontinuous on `Q`
and `d` `σ`-strongly convex and lower semicontinuous on `Q`, `σ, μ > 0`
[Nesterov, Theorem 6.1.1][Nesterov]. -/
theorem exists_isMaxOn_nesterovSmoothing [CompleteSpace V] (hQ : IsClosed Q) (hQne : Q.Nonempty)
    (hφ : ConvexOn ℝ Q φ) (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hμ : 0 < μ) (x : E) :
    ∃ p ∈ Q, IsMaxOn (fun u ↦ ⟪A x, u⟫_ℝ - (φ u + μ * d u)) Q p :=
  exists_isMaxOn_inner_sub hQ hQne (strongConvexOn_add_mul hφ hd hμ.le) (mul_pos hμ hσ)
    (lowerSemicontinuousOn_add_mul hφlsc hdlsc hμ) (A x)

/-- **Nesterov's smoothing theorem**, the gradient [Nesterov, Theorem 6.1.1][Nesterov]: if
`u_μ x = p` maximizes `⟪A x, ·⟫ - φ - μ d` on `Q`, then `f_μ` has gradient `A† p` at `x`. -/
theorem hasGradientAt_nesterovSmoothing [CompleteSpace E] [CompleteSpace V]
    (hφ : ConvexOn ℝ Q φ) (hd : StrongConvexOn Q σ d) (hσ : 0 < σ) (hμ : 0 < μ) {x : E} {p : V}
    (hp : p ∈ Q) (hmax : IsMaxOn (fun u ↦ ⟪A x, u⟫_ℝ - (φ u + μ * d u)) Q p) :
    HasGradientAt (nesterovSmoothing A Q φ d μ) (ContinuousLinearMap.adjoint A p) x := by
  have h := HasFDerivAt.comp x (hasGradientAt_conjugateOn (strongConvexOn_add_mul hφ hd hμ.le)
    (mul_pos hμ hσ) hp hmax).hasFDerivAt A.hasFDerivAt
  have e : InnerProductSpace.toDual ℝ E (ContinuousLinearMap.adjoint A p) =
      (InnerProductSpace.toDual ℝ V p).comp A := by
    ext h
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [hasGradientAt_iff_hasFDerivAt, e]
  exact h

/-- The gradient of `f_μ` at `x` is `A† (u_μ x)` ((6.1.15) in [Nesterov, Theorem 6.1.1][Nesterov]),
for the maximizer `u_μ x = p` of `⟪A x, ·⟫ - φ - μ d` on `Q`. -/
theorem gradient_nesterovSmoothing [CompleteSpace E] [CompleteSpace V]
    (hφ : ConvexOn ℝ Q φ) (hd : StrongConvexOn Q σ d) (hσ : 0 < σ) (hμ : 0 < μ) {x : E} {p : V}
    (hp : p ∈ Q) (hmax : IsMaxOn (fun u ↦ ⟪A x, u⟫_ℝ - (φ u + μ * d u)) Q p) :
    gradient (nesterovSmoothing A Q φ d μ) x = ContinuousLinearMap.adjoint A p :=
  (hasGradientAt_nesterovSmoothing hφ hd hσ hμ hp hmax).gradient

/-- **Nesterov's smoothing theorem**, the Lipschitz constant [Nesterov, Theorem 6.1.1][Nesterov]
(there with `σ = 1`; `L_μ = ‖A‖² / (μ σ)` in [Nesterov2005]): the gradient of `f_μ` is
`‖A‖² / (μ σ)`-Lipschitz. -/
theorem norm_gradient_nesterovSmoothing_sub_le [CompleteSpace E] [CompleteSpace V]
    (hQ : IsClosed Q) (hQne : Q.Nonempty) (hφ : ConvexOn ℝ Q φ)
    (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hμ : 0 < μ) (x y : E) :
    ‖gradient (nesterovSmoothing A Q φ d μ) x - gradient (nesterovSmoothing A Q φ d μ) y‖ ≤
      ‖A‖ ^ 2 / (μ * σ) * ‖x - y‖ := by
  obtain ⟨p, hp, hpmax⟩ := exists_isMaxOn_nesterovSmoothing (A := A) hQ hQne hφ hφlsc hd hdlsc
    hσ hμ x
  obtain ⟨q, hq, hqmax⟩ := exists_isMaxOn_nesterovSmoothing (A := A) hQ hQne hφ hφlsc hd hdlsc
    hσ hμ y
  rw [gradient_nesterovSmoothing hφ hd hσ hμ hp hpmax,
    gradient_nesterovSmoothing hφ hd hσ hμ hq hqmax, ← map_sub]
  have h1 := (ContinuousLinearMap.adjoint A).le_opNorm (p - q)
  rw [LinearIsometryEquiv.norm_map] at h1
  have h2 := mul_norm_sub_le_of_isMaxOn (strongConvexOn_add_mul hφ hd hμ.le) hp hpmax hq hqmax
  have h3 : ‖A x - A y‖ ≤ ‖A‖ * ‖x - y‖ := by rw [← map_sub]; exact A.le_opNorm _
  have hμσ := mul_pos hμ hσ
  rw [div_mul_eq_mul_div, le_div_iff₀ hμσ]
  have := mul_le_mul_of_nonneg_right h1 hμσ.le
  have := mul_le_mul_of_nonneg_left h2 (norm_nonneg A)
  have := mul_le_mul_of_nonneg_left h3 (norm_nonneg A)
  nlinarith

/-- `f_μ` is convex [Nesterov, Theorem 6.1.1][Nesterov]. -/
theorem convexOn_nesterovSmoothing [CompleteSpace V] (hQ : IsClosed Q) (hQne : Q.Nonempty)
    (hφ : ConvexOn ℝ Q φ) (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hμ : 0 < μ) :
    ConvexOn ℝ univ (nesterovSmoothing A Q φ d μ) := by
  have h := (convexOn_conjugateOn hQ hQne (strongConvexOn_add_mul hφ hd hμ.le) (mul_pos hμ hσ)
    (lowerSemicontinuousOn_add_mul hφlsc hdlsc hμ)).comp_linearMap A.toLinearMap
  simp only [preimage_univ] at h
  exact h

/-- The lower bound of the approximation, `f_μ x ≤ f x`, for `μ ≥ 0`, `d ≥ 0` on `Q`, at every `x`
where `f x` is finite [Nesterov, (6.1.16)][Nesterov]. -/
theorem nesterovSmoothing_le (hμ : 0 ≤ μ) (hd0 : ∀ u ∈ Q, 0 ≤ d u) (hQne : Q.Nonempty) {x : E}
    (hbdd : BddAbove (range fun u : Q ↦ ⟪A x, (u : V)⟫_ℝ - φ u)) :
    nesterovSmoothing A Q φ d μ x ≤ conjugateOn Q φ (A x) := by
  have : Nonempty Q := hQne.to_subtype
  refine ciSup_le fun u ↦ le_ciSup_of_le hbdd u ?_
  have := mul_nonneg hμ (hd0 u u.2)
  linarith

/-- The upper bound of the approximation, `f x ≤ f_μ x + μ D`, for `μ ≥ 0`, `d ≤ D` on `Q`, at
every `x` where `f_μ x` is finite [Nesterov, (6.1.16)][Nesterov]. -/
theorem le_nesterovSmoothing_add (hμ : 0 ≤ μ) (hdD : ∀ u ∈ Q, d u ≤ D) (hQne : Q.Nonempty)
    {x : E} (hbdd : BddAbove (range fun u : Q ↦ ⟪A x, (u : V)⟫_ℝ - (φ u + μ * d u))) :
    conjugateOn Q φ (A x) ≤ nesterovSmoothing A Q φ d μ x + μ * D := by
  have : Nonempty Q := hQne.to_subtype
  refine ciSup_le fun u ↦ ?_
  have h1 := le_ciSup hbdd u
  have h2 := mul_le_mul_of_nonneg_left (hdD u u.2) hμ
  simp only [nesterovSmoothing, conjugateOn] at h1 ⊢
  linarith

/-- **The smoothing approximates `f` uniformly** [Nesterov, (6.1.16)][Nesterov]: in the setting of
Nesterov's theorem, with `0 ≤ d ≤ D` on `Q`, `f_μ x ≤ f x ≤ f_μ x + μ D` at every `x`; both are
finite. -/
theorem nesterovSmoothing_le_and_le_add [CompleteSpace V] (hQ : IsClosed Q) (hQne : Q.Nonempty)
    (hφ : ConvexOn ℝ Q φ) (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hμ : 0 < μ) (hd0 : ∀ u ∈ Q, 0 ≤ d u)
    (hdD : ∀ u ∈ Q, d u ≤ D) (x : E) :
    nesterovSmoothing A Q φ d μ x ≤ conjugateOn Q φ (A x) ∧
      conjugateOn Q φ (A x) ≤ nesterovSmoothing A Q φ d μ x + μ * D := by
  obtain ⟨p, hp, hpmax⟩ := exists_isMaxOn_nesterovSmoothing (A := A) hQ hQne hφ hφlsc hd hdlsc
    hσ hμ x
  have hbμ := bddAbove_of_isMaxOn (strongConvexOn_add_mul hφ hd hμ.le) (mul_pos hμ hσ) hp hpmax
    (A x)
  refine ⟨nesterovSmoothing_le hμ.le hd0 hQne ⟨nesterovSmoothing A Q φ d μ x + μ * D, ?_⟩,
    le_nesterovSmoothing_add hμ.le hdD hQne hbμ⟩
  rintro _ ⟨u, rfl⟩
  have h1 := le_ciSup hbμ u
  have h2 := mul_le_mul_of_nonneg_left (hdD u u.2) hμ.le
  simp only [nesterovSmoothing, conjugateOn] at h1 ⊢
  linarith

/-- **A bounded strongly convex prox-function lives on a bounded set**: if `d` is `σ`-strongly
convex on `Q` and `0 ≤ d ≤ D` on `Q`, then `σ ‖u - v‖² ≤ 8 D` for all `u, v ∈ Q`, by strong
convexity at the midpoint of `u` and `v`. So the hypotheses of the approximation
`ConvexAnalysis.nesterovSmoothing_le_and_le_add` force `Q` to be bounded
(`ConvexAnalysis.diam_le_of_strongConvexOn`). -/
theorem mul_norm_sub_sq_le_of_strongConvexOn (hd : StrongConvexOn Q σ d)
    (hd0 : ∀ u ∈ Q, 0 ≤ d u) (hdD : ∀ u ∈ Q, d u ≤ D) {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) :
    σ * ‖u - v‖ ^ 2 ≤ 8 * D := by
  have h := hd.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hm := hd0 _ (hd.1 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num))
  have := hdD u hu
  have := hdD v hv
  simp only [smul_eq_mul] at h
  nlinarith

/-- For `σ > 0`, a `σ`-strongly convex `d` with `0 ≤ d ≤ D` on `Q` gives `dist u v ≤ √(8 D / σ)`
on `Q` (`ConvexAnalysis.mul_norm_sub_sq_le_of_strongConvexOn`). -/
private theorem dist_le_of_strongConvexOn (hd : StrongConvexOn Q σ d) (hσ : 0 < σ)
    (hd0 : ∀ u ∈ Q, 0 ≤ d u) (hdD : ∀ u ∈ Q, d u ≤ D) {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) :
    dist u v ≤ √(8 * D / σ) := by
  rw [dist_eq_norm]
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hσ, mul_comm]
  exact mul_norm_sub_sq_le_of_strongConvexOn hd hd0 hdD hu hv

/-- The diameter of `Q` is at most `√(8 D / σ)` if `d` is `σ`-strongly convex on `Q`, `σ > 0`,
and `0 ≤ d ≤ D` on `Q` (`ConvexAnalysis.mul_norm_sub_sq_le_of_strongConvexOn`). -/
theorem diam_le_of_strongConvexOn (hd : StrongConvexOn Q σ d) (hσ : 0 < σ)
    (hd0 : ∀ u ∈ Q, 0 ≤ d u) (hdD : ∀ u ∈ Q, d u ≤ D) : Metric.diam Q ≤ √(8 * D / σ) :=
  Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun _ hu _ hv ↦
    dist_le_of_strongConvexOn hd hσ hd0 hdD hu hv

/-- `Q` is bounded if some `σ`-strongly convex `d`, `σ > 0`, satisfies `0 ≤ d ≤ D` on `Q`
(`ConvexAnalysis.diam_le_of_strongConvexOn`). -/
theorem isBounded_of_strongConvexOn (hd : StrongConvexOn Q σ d) (hσ : 0 < σ)
    (hd0 : ∀ u ∈ Q, 0 ≤ d u) (hdD : ∀ u ∈ Q, d u ≤ D) : Bornology.IsBounded Q :=
  Metric.isBounded_iff.2 ⟨_, fun _ hu _ hv ↦ dist_le_of_strongConvexOn hd hσ hd0 hdD hu hv⟩

/-- The prox-function `½ ‖·‖²` is `1`-strongly convex on every convex set. -/
theorem strongConvexOn_half_norm_sq (hQ : Convex ℝ Q) :
    StrongConvexOn Q 1 (fun u : V ↦ ‖u‖ ^ 2 / 2) := by
  refine strongConvexOn_iff_convex.2 ?_
  have e : (fun u : V ↦ ‖u‖ ^ 2 / 2 - 1 / (2 : ℝ) * ‖u‖ ^ 2) = fun _ ↦ 0 := by
    funext u
    ring
  rw [e]
  exact convexOn_const 0 hQ

omit [InnerProductSpace ℝ V] in
/-- `½ ‖·‖²` is lower semicontinuous on every set. -/
private theorem lowerSemicontinuousOn_half_norm_sq (Q : Set V) :
    LowerSemicontinuousOn (fun u : V ↦ ‖u‖ ^ 2 / 2) Q :=
  (Continuous.lowerSemicontinuous (by fun_prop)).lowerSemicontinuousOn Q

/-! ### The Moreau envelope as a smoothing -/

/-- The Fenchel conjugate of `Φ + ι_Q` is at most `c` at `y` iff `⟪y, u⟫ - Φ u ≤ c` on `Q`. -/
theorem fenchelConjugate_coe_add_convexIndicator_le_iff {y : V} {c : ℝ} :
    fenchelConjugate ((fun u ↦ (Φ u : EReal)) + convexIndicator Q) y ≤ c ↔
      ∀ u ∈ Q, ⟪y, u⟫_ℝ - Φ u ≤ c := by
  rw [fenchelConjugate_le_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u ↦ ?_⟩
  · have := h u
    rwa [Pi.add_apply, convexIndicator_of_mem hu, add_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      real_inner_comm] at this
  · by_cases hu : u ∈ Q
    · rw [Pi.add_apply, convexIndicator_of_mem hu, add_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        real_inner_comm]
      exact h u hu
    · rw [Pi.add_apply, convexIndicator_of_notMem hu, EReal.coe_add_top, EReal.sub_top]
      exact bot_le

/-- Fenchel–Young for `Φ + ι_Q`: `⟪y, u⟫ - Φ u ≤ (Φ + ι_Q)* y` for `u ∈ Q`. -/
theorem inner_sub_le_fenchelConjugate_coe_add_convexIndicator {u : V} (hu : u ∈ Q) (y : V) :
    ((⟪y, u⟫_ℝ - Φ u : ℝ) : EReal) ≤
      fenchelConjugate ((fun u ↦ (Φ u : EReal)) + convexIndicator Q) y := by
  have := inner_sub_le_fenchelConjugate ((fun u ↦ (Φ u : EReal)) + convexIndicator Q) u y
  rwa [Pi.add_apply, convexIndicator_of_mem hu, add_zero, ← EReal.coe_sub, real_inner_comm] at this

/-- If `p` maximizes `⟪y, ·⟫ - Φ` on `Q`, the Fenchel conjugate of `Φ + ι_Q` at `y` is
`⟪y, p⟫ - Φ p`. -/
theorem fenchelConjugate_coe_add_convexIndicator_eq_of_isMaxOn {y p : V} (hp : p ∈ Q)
    (hmax : IsMaxOn (fun u ↦ ⟪y, u⟫_ℝ - Φ u) Q p) :
    fenchelConjugate ((fun u ↦ (Φ u : EReal)) + convexIndicator Q) y =
      ((⟪y, p⟫_ℝ - Φ p : ℝ) : EReal) :=
  le_antisymm (fenchelConjugate_coe_add_convexIndicator_le_iff.2 fun _ hu ↦ hmax hu)
    (inner_sub_le_fenchelConjugate_coe_add_convexIndicator hp y)

/-- Where the supremum is finite, `conjugateOn Q Φ y` is the Fenchel conjugate of `Φ + ι_Q`
at `y`, for nonempty `Q`. -/
theorem fenchelConjugate_coe_add_convexIndicator_eq_conjugateOn (hQne : Q.Nonempty) {y : V}
    (hbdd : BddAbove (range fun u : Q ↦ ⟪y, (u : V)⟫_ℝ - Φ u)) :
    fenchelConjugate ((fun u ↦ (Φ u : EReal)) + convexIndicator Q) y = conjugateOn Q Φ y := by
  have : Nonempty Q := hQne.to_subtype
  set F := fenchelConjugate ((fun u ↦ (Φ u : EReal)) + convexIndicator Q) y
  have hle : F ≤ conjugateOn Q Φ y :=
    fenchelConjugate_coe_add_convexIndicator_le_iff.2 fun u hu ↦ le_ciSup hbdd ⟨u, hu⟩
  obtain ⟨u₀, hu₀⟩ := hQne
  have hge := inner_sub_le_fenchelConjugate_coe_add_convexIndicator (Φ := Φ) hu₀ y
  have hF : ((F.toReal : ℝ) : EReal) = F :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge)
  refine le_antisymm hle ?_
  rw [← hF, EReal.coe_le_coe_iff]
  refine ciSup_le fun u ↦ ?_
  rw [← EReal.coe_le_coe_iff, hF]
  exact inner_sub_le_fenchelConjugate_coe_add_convexIndicator u.2 y

/-- On a bounded closed `Q` of a complete space, the supremum defining `conjugateOn Q φ y` is
finite at every `y`, for `φ` convex and lower semicontinuous on `Q`: `φ + ι_Q` has a continuous
affine minorant (`ConvexFun.exists_affine_minorant`). -/
theorem bddAbove_inner_sub_of_isBounded [CompleteSpace V] (hQ : IsClosed Q)
    (hQb : Bornology.IsBounded Q) (hφ : ConvexOn ℝ Q φ) (hφlsc : LowerSemicontinuousOn φ Q)
    (y : V) : BddAbove (range fun u : Q ↦ ⟪y, (u : V)⟫_ℝ - φ u) := by
  obtain ⟨a, c, hac⟩ := ConvexFun.exists_affine_minorant
    (convexFun_coe_add_convexIndicator_iff.2 hφ)
    ((lowerSemicontinuous_coe_add_convexIndicator_iff hQ).2 hφlsc) fun u ↦ by
      by_cases hu : u ∈ Q
      · simp [convexIndicator_of_mem hu]
      · simp [convexIndicator_of_notMem hu]
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hQb
  refine ⟨‖y - a‖ * R + c, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have h1 := hac u
  rw [Pi.add_apply, convexIndicator_of_mem hu, add_zero, EReal.coe_le_coe_iff] at h1
  have h2 := real_inner_le_norm (y - a) u
  have h3 := mul_le_mul_of_nonneg_left (hR u hu) (norm_nonneg (y - a))
  rw [inner_sub_left, real_inner_comm u a] at h2
  simp only
  linarith

/-- **The Moreau envelope is the smoothing with `d = ½ ‖·‖²`**: for the prox-function
`d u = ‖u‖² / 2` (`σ = 1`), `f_μ x = e_μ h* (A x)` with `h = φ + ι_Q`, that is
`(h + μ ‖·‖² / 2)* = e_μ (h*)`; for `A = id` this says that `f_μ` is the Moreau envelope of the
nonsmooth `f = h*` (`moreauEnvelope_coe_nesterovSmoothing_zero`). This is the case
`f = φ + ι_Q` of [BC, Proposition 14.1][BC], `(f + γ ‖·‖² / 2)* = e_γ (f*)` for `f ∈ Γ₀(H)`; here
`Q` is closed and nonempty, `φ` real valued, convex and lower semicontinuous on `Q`, and `V`
complete. The proof is direct: the maximizer `p = u_μ (A x)` is also the maximizer of
`⟪A x - μ p, ·⟫ - φ` on `Q`, so `A x - μ p` attains the infimum in the Moreau envelope. -/
theorem coe_nesterovSmoothing_eq_moreauEnvelope [CompleteSpace V] (hQ : IsClosed Q)
    (hQne : Q.Nonempty) (hφ : ConvexOn ℝ Q φ) (hφlsc : LowerSemicontinuousOn φ Q) (hμ : 0 < μ)
    (x : E) :
    (nesterovSmoothing A Q φ (fun u ↦ ‖u‖ ^ 2 / 2) μ x : EReal) =
      moreauEnvelope μ (fenchelConjugate ((fun u ↦ (φ u : EReal)) + convexIndicator Q)) (A x) := by
  have hΦ := strongConvexOn_add_mul hφ (strongConvexOn_half_norm_sq hφ.1) hμ.le
  rw [mul_one] at hΦ
  obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_inner_sub hQ hQne hΦ hμ
    (lowerSemicontinuousOn_add_mul hφlsc (lowerSemicontinuousOn_half_norm_sq Q) hμ) (A x)
  rw [nesterovSmoothing, conjugateOn_eq_of_isMaxOn hp hmax]
  refine le_antisymm (le_iInf fun w ↦ ?_) ?_
  · -- every `w` is above: Fenchel–Young at `p` and a completed square
    have h1 := inner_sub_le_fenchelConjugate_coe_add_convexIndicator (Φ := φ) hp w
    have h2 : ⟪A x, p⟫_ℝ - (φ p + μ * (‖p‖ ^ 2 / 2)) - ‖w - A x‖ ^ 2 / (2 * μ) ≤
        ⟪w, p⟫_ℝ - φ p := by
      have h3 := sq_nonneg ‖(w - A x) + μ • p‖
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_smul_right,
        inner_sub_left] at h3
      have h4 : 0 ≤ ‖w - A x‖ ^ 2 / (2 * μ) + (⟪w, p⟫_ℝ - ⟪A x, p⟫_ℝ) + μ * ‖p‖ ^ 2 / 2 := by
        have : ‖w - A x‖ ^ 2 / (2 * μ) + (⟪w, p⟫_ℝ - ⟪A x, p⟫_ℝ) + μ * ‖p‖ ^ 2 / 2 =
            (‖w - A x‖ ^ 2 + 2 * (μ * (⟪w, p⟫_ℝ - ⟪A x, p⟫_ℝ)) + (μ * ‖p‖) ^ 2) / (2 * μ) := by
          field_simp
        rw [this]
        exact div_nonneg (by linarith) (by positivity)
      linarith
    calc ((⟪A x, p⟫_ℝ - (φ p + μ * (‖p‖ ^ 2 / 2)) : ℝ) : EReal)
        = ((⟪A x, p⟫_ℝ - (φ p + μ * (‖p‖ ^ 2 / 2)) - ‖w - A x‖ ^ 2 / (2 * μ) : ℝ) : EReal) +
            ((‖w - A x‖ ^ 2 / (2 * μ) : ℝ) : EReal) := by rw [← EReal.coe_add, sub_add_cancel]
      _ ≤ _ := add_le_add ((EReal.coe_le_coe_iff.2 h2).trans h1) le_rfl
  · -- `w = A x - μ p` attains the value
    have hmax' : IsMaxOn (fun u ↦ ⟪A x - μ • p, u⟫_ℝ - φ u) Q p := by
      intro v hv
      have h1 := inner_sub_add_le_of_isMaxOn hΦ hp hmax hv
      rw [norm_sub_sq_real] at h1
      simp only [mem_ofPred_eq, inner_sub_left, real_inner_smul_left, real_inner_comm v p,
        real_inner_self_eq_norm_sq]
      linarith
    refine (moreauEnvelope_le_add μ _ (A x) (A x - μ • p)).trans (le_of_eq ?_)
    rw [fenchelConjugate_coe_add_convexIndicator_eq_of_isMaxOn hp hmax', ← EReal.coe_add]
    congr 1
    rw [show A x - μ • p - A x = -(μ • p) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hμ.le,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- **The Moreau envelope of the nonsmooth function is the smoothing with `d = ½ ‖·‖²`**: for
`A = id` and `d u = ‖u‖² / 2`, `f_μ = e_μ f` with `f = nesterovSmoothing id Q φ d 0` as an `EReal`
function, if the supremum defining `f` is finite everywhere (for example for bounded `Q`,
`bddAbove_inner_sub_of_isBounded`). [BC, Proposition 14.1][BC] for `φ + ι_Q`. Compare
[Beck, Section 10.8.3][Beck]: by [Beck, Theorem 10.51][Beck] the Moreau envelope of an
`ℓ`-Lipschitz convex function is a `μ⁻¹`-smooth approximation with `β = ℓ² / 2`
(`ConvexAnalysis.toReal_moreauEnvelope_le_and_le_add`); for
`Q ⊆ B(0, ℓ)`, `f` is `ℓ`-Lipschitz and the constant `D = sup_Q ‖u‖² / 2` of the smoothing is at
most `ℓ² / 2`. -/
theorem moreauEnvelope_coe_nesterovSmoothing_zero [CompleteSpace V] (hQ : IsClosed Q)
    (hQne : Q.Nonempty) (hφ : ConvexOn ℝ Q φ) (hφlsc : LowerSemicontinuousOn φ Q)
    (hbdd : ∀ y, BddAbove (range fun u : Q ↦ ⟪y, (u : V)⟫_ℝ - φ u)) (hμ : 0 < μ) (x : V) :
    moreauEnvelope μ (fun y ↦
        (nesterovSmoothing (ContinuousLinearMap.id ℝ V) Q φ (fun u ↦ ‖u‖ ^ 2 / 2) 0 y : EReal)) x =
      nesterovSmoothing (ContinuousLinearMap.id ℝ V) Q φ (fun u ↦ ‖u‖ ^ 2 / 2) μ x := by
  have e : (fun y ↦
      (nesterovSmoothing (ContinuousLinearMap.id ℝ V) Q φ (fun u ↦ ‖u‖ ^ 2 / 2) 0 y : EReal)) =
      fenchelConjugate ((fun u ↦ (φ u : EReal)) + convexIndicator Q) := by
    funext y
    rw [nesterovSmoothing_zero, ContinuousLinearMap.id_apply,
      fenchelConjugate_coe_add_convexIndicator_eq_conjugateOn hQne (hbdd y)]
  rw [e, coe_nesterovSmoothing_eq_moreauEnvelope hQ hQne hφ hφlsc hμ x,
    ContinuousLinearMap.id_apply]

omit [InnerProductSpace ℝ E] in
/-- **The Moreau envelope of a Lipschitz function approximates it uniformly**, the bounds of
[Beck, Theorem 10.51][Beck]: if `|h x - h y| ≤ ℓ ‖x - y‖` and `μ > 0`, then the envelope `e_μ h`
is finite and `e_μ h x ≤ h x ≤ e_μ h x + ℓ² μ / 2`. Beck assumes `h` convex and bounds
`h u - h x` below by a subgradient of norm at most `ℓ`; the Lipschitz bound itself suffices:
`h u + ‖u - x‖² / (2μ) ≥ h x - ℓ ‖u - x‖ + ‖u - x‖² / (2μ) ≥ h x - ℓ² μ / 2`. For convex `h` the
envelope is convex and has a `μ⁻¹`-Lipschitz gradient
(`ConvexAnalysis.ConvexFun.convexOn_moreauEnvelope`,
`ConvexAnalysis.ConvexFun.hasGradientAt_moreauEnvelope`,
`ConvexAnalysis.ConvexFun.lipschitzWith_gradient_moreauEnvelope`), so it is a `μ⁻¹`-smooth
approximation of `h` with parameters `(1, ℓ² / 2)` in the sense of
[Beck, Definition 10.43][Beck]. -/
theorem toReal_moreauEnvelope_le_and_le_add {h : E → ℝ} {ℓ : ℝ}
    (hh : ∀ x y, |h x - h y| ≤ ℓ * ‖x - y‖) (hμ : 0 < μ) (x : E) :
    (moreauEnvelope μ (fun y ↦ (h y : EReal)) x).toReal ≤ h x ∧
      h x ≤ (moreauEnvelope μ (fun y ↦ (h y : EReal)) x).toReal + ℓ ^ 2 * μ / 2 := by
  have hlow : ((h x - ℓ ^ 2 * μ / 2 : ℝ) : EReal) ≤
      moreauEnvelope μ (fun y ↦ (h y : EReal)) x := by
    unfold moreauEnvelope
    refine le_iInf fun u ↦ ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 := (le_abs_self _).trans (hh x u)
    rw [norm_sub_rev] at h1
    have e : (‖u - x‖ - ℓ * μ) ^ 2 / (2 * μ) =
        ℓ ^ 2 * μ / 2 + ‖u - x‖ ^ 2 / (2 * μ) - ℓ * ‖u - x‖ := by
      field_simp
      ring
    have : 0 ≤ (‖u - x‖ - ℓ * μ) ^ 2 / (2 * μ) := by positivity
    linarith
  have hup := moreauEnvelope_le μ (fun y ↦ (h y : EReal)) x
  set e := moreauEnvelope μ (fun y ↦ (h y : EReal)) x
  have he : ((e.toReal : ℝ) : EReal) = e :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hup)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlow)
  rw [← he, EReal.coe_le_coe_iff] at hup hlow
  constructor <;> linarith

/-! ### The Huber function -/

/-- The **Huber function** `H_μ x = ‖x‖² / (2μ)` if `‖x‖ ≤ μ` and `‖x‖ - μ / 2` otherwise
[Beck, (6.43)][Beck]; [Nesterov, (6.1.43)][Nesterov] is the scalar function `ψ_μ` with
`H_μ x = ψ_μ ‖x‖`. It is meant for `μ > 0`; for `μ = 0` it is the norm (`huber_zero`). -/
noncomputable def huber (μ : ℝ) (x : E) : ℝ :=
  if ‖x‖ ≤ μ then ‖x‖ ^ 2 / (2 * μ) else ‖x‖ - μ / 2

omit [InnerProductSpace ℝ E] in
/-- `H_0 = ‖·‖`, the nonsmooth function that `H_μ` approximates. -/
@[simp]
theorem huber_zero (x : E) : huber 0 x = ‖x‖ := by
  unfold huber
  split_ifs with h
  · have : ‖x‖ = 0 := le_antisymm h (norm_nonneg _)
    simp [this]
  · simp

/-- The norm is the support function of the unit ball: `sup_{‖u‖ ≤ 1} ⟪x, u⟫ = ‖x‖`, that is
`f = ‖·‖` for `Q` the unit ball and `φ = 0`. -/
theorem conjugateOn_closedBall_zero (x : E) : conjugateOn (closedBall (0 : E) 1) 0 x = ‖x‖ := by
  have hp : ‖x‖⁻¹ • x ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖x‖ 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have hmax : IsMaxOn (fun u ↦ ⟪x, u⟫_ℝ - (0 : E → ℝ) u) (closedBall 0 1) (‖x‖⁻¹ • x) := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    have h1 := real_inner_le_norm x v
    have h2 := mul_le_mul_of_nonneg_left hv (norm_nonneg x)
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖x‖ 0 with h | h
    · rw [h] at h1
      simp [h]
      linarith
    · rw [sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
      linarith
  rw [conjugateOn_eq_of_isMaxOn hp hmax, Pi.zero_apply, sub_zero, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- The objective `⟪x, ·⟫ - μ ‖·‖² / 2` of the smoothing of the norm is at most the Huber function
on the unit ball. -/
private theorem inner_sub_le_huber (hμ : 0 < μ) (x : E) {v : E} (hv : ‖v‖ ≤ 1) :
    ⟪x, v⟫_ℝ - μ * (‖v‖ ^ 2 / 2) ≤ huber μ x := by
  unfold huber
  split_ifs with h
  · have h1 := sq_nonneg ‖x - μ • v‖
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_of_nonneg hμ.le] at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [not_le] at h
    have h1 := real_inner_le_norm x v
    have h2 : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 h.le),
      mul_nonneg hμ.le (sq_nonneg (1 - ‖v‖))]

/-- The maximizer of the smoothing of the norm is `u_μ x = x / max ‖x‖ μ`: it lies in the unit
ball and maximizes `⟪x, ·⟫ - μ ‖·‖² / 2` there, with value `H_μ x`. -/
theorem isMaxOn_huber (hμ : 0 < μ) (x : E) :
    (max ‖x‖ μ)⁻¹ • x ∈ closedBall (0 : E) 1 ∧
      IsMaxOn (fun u ↦ ⟪x, u⟫_ℝ - ((0 : E → ℝ) u + μ * (‖u‖ ^ 2 / 2))) (closedBall 0 1)
        ((max ‖x‖ μ)⁻¹ • x) ∧
      ⟪x, (max ‖x‖ μ)⁻¹ • x⟫_ℝ - ((0 : E → ℝ) ((max ‖x‖ μ)⁻¹ • x) +
        μ * (‖(max ‖x‖ μ)⁻¹ • x‖ ^ 2 / 2)) = huber μ x := by
  have hM : 0 < max ‖x‖ μ := lt_max_of_lt_right hμ
  have hval : ⟪x, (max ‖x‖ μ)⁻¹ • x⟫_ℝ - ((0 : E → ℝ) ((max ‖x‖ μ)⁻¹ • x) +
      μ * (‖(max ‖x‖ μ)⁻¹ • x‖ ^ 2 / 2)) = huber μ x := by
    rw [Pi.zero_apply, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      norm_inv, Real.norm_of_nonneg hM.le]
    unfold huber
    split_ifs with h
    · rw [max_eq_right h]
      field_simp
      ring
    · rw [not_le] at h
      rw [max_eq_left h.le]
      have hx : ‖x‖ ≠ 0 := (hμ.trans h).ne'
      field_simp
  refine ⟨?_, fun v hv ↦ ?_, hval⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hM.le,
      inv_mul_le_one₀ hM]
    exact le_max_left _ _
  · rw [mem_closedBall_zero_iff] at hv
    simp only [mem_ofPred_eq, Pi.zero_apply, zero_add]
    rw [Pi.zero_apply, zero_add] at hval
    rw [hval]
    exact inner_sub_le_huber hμ x hv

/-- **The Huber function is Nesterov's smoothing of the norm** [Nesterov, (6.1.43)][Nesterov]
(the display before it, Section 6.1.4.2, for the Euclidean norm on `ℝⁿ`): for `μ > 0`,
`sup_{‖u‖ ≤ 1} (⟪x, u⟫ - μ ‖u‖² / 2) = H_μ x`, that is `A = id`, `Q` the unit ball, `φ = 0`
and `d = ½ ‖·‖²`. Equivalently, `(ι_{B(0, 1)} + ½ ‖·‖²)*` is the generalized Huber function
[BC, Example 13.7][BC], here scaled by `μ`. -/
theorem nesterovSmoothing_closedBall_eq_huber (hμ : 0 < μ) (x : E) :
    nesterovSmoothing (ContinuousLinearMap.id ℝ E) (closedBall 0 1) 0 (fun u ↦ ‖u‖ ^ 2 / 2) μ x =
      huber μ x := by
  obtain ⟨hp, hmax, hval⟩ := isMaxOn_huber hμ x
  rw [nesterovSmoothing, ContinuousLinearMap.id_apply, conjugateOn_eq_of_isMaxOn hp hmax, hval]

/-- The Huber function as a function: `nesterovSmoothing id (closedBall 0 1) 0 (½ ‖·‖²) μ`. -/
private theorem nesterovSmoothing_closedBall_eq_huber' (hμ : 0 < μ) :
    nesterovSmoothing (ContinuousLinearMap.id ℝ E) (closedBall 0 1) 0 (fun u ↦ ‖u‖ ^ 2 / 2) μ =
      huber μ :=
  funext (nesterovSmoothing_closedBall_eq_huber hμ)

/-- The bound `0 ≤ ½ ‖·‖² ≤ ½` on the unit ball, and the finiteness of the suprema, for the
smoothing of the norm. -/
private theorem bddAbove_huber (μ : ℝ) (hμ : 0 ≤ μ) (x : E) :
    BddAbove (range fun u : closedBall (0 : E) 1 ↦
      ⟪(ContinuousLinearMap.id ℝ E) x, (u : E)⟫_ℝ - ((0 : E → ℝ) u + μ * (‖(u : E)‖ ^ 2 / 2))) := by
  refine ⟨‖x‖, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hu
  have h1 := real_inner_le_norm x u
  have h2 := mul_le_mul_of_nonneg_left hu (norm_nonneg x)
  have h3 : 0 ≤ μ * (‖u‖ ^ 2 / 2) := by positivity
  simp only [ContinuousLinearMap.id_apply, Pi.zero_apply, zero_add]
  linarith

/-- The Huber function is below the norm, `H_μ ≤ ‖·‖`, from `f_μ ≤ f` ((6.1.16) in
[Nesterov, Section 6.1][Nesterov]); [Beck, Example 10.53][Beck]. -/
theorem huber_le_norm (hμ : 0 < μ) (x : E) : huber μ x ≤ ‖x‖ := by
  have h := nesterovSmoothing_le (A := ContinuousLinearMap.id ℝ E) (Q := closedBall 0 1)
    (φ := 0) (d := fun u ↦ ‖u‖ ^ 2 / 2) hμ.le (fun u _ ↦ by positivity)
    (nonempty_closedBall.2 zero_le_one) (x := x) (by simpa using bddAbove_huber 0 le_rfl x)
  rwa [nesterovSmoothing_closedBall_eq_huber hμ, ContinuousLinearMap.id_apply,
    conjugateOn_closedBall_zero] at h

/-- The norm is at most `H_μ + μ / 2`, from `f ≤ f_μ + μ D` with `D = 1 / 2` ((6.1.16) in
[Nesterov, Section 6.1][Nesterov]): so `H_μ` is a `μ⁻¹`-smooth approximation of the norm with
parameters `(1, 1 / 2)` in the sense of [Beck, Definition 10.43][Beck], as in
[Beck, Example 10.53][Beck]. -/
theorem norm_le_huber_add (hμ : 0 < μ) (x : E) : ‖x‖ ≤ huber μ x + μ / 2 := by
  have h := le_nesterovSmoothing_add (A := ContinuousLinearMap.id ℝ E) (Q := closedBall 0 1)
    (φ := 0) (d := fun u ↦ ‖u‖ ^ 2 / 2) (D := 1 / 2) hμ.le (fun u hu ↦ by
      rw [mem_closedBall_zero_iff] at hu
      have := pow_le_one₀ (norm_nonneg u) hu (n := 2)
      linarith)
    (nonempty_closedBall.2 zero_le_one) (bddAbove_huber μ hμ.le x)
  rwa [nesterovSmoothing_closedBall_eq_huber hμ, ContinuousLinearMap.id_apply,
    conjugateOn_closedBall_zero, mul_one_div] at h

/-- The Huber function is convex ([Nesterov, Theorem 6.1.1][Nesterov]). -/
theorem convexOn_huber [CompleteSpace E] (hμ : 0 < μ) :
    ConvexOn ℝ univ (huber μ : E → ℝ) := by
  rw [← nesterovSmoothing_closedBall_eq_huber' hμ]
  exact convexOn_nesterovSmoothing (φ := 0) isClosed_closedBall (nonempty_closedBall.2 zero_le_one)
    (convexOn_const 0 (convex_closedBall 0 1))
    ((continuous_const.lowerSemicontinuous).lowerSemicontinuousOn _)
    (strongConvexOn_half_norm_sq (convex_closedBall 0 1)) (lowerSemicontinuousOn_half_norm_sq _)
    one_pos hμ

/-- The gradient of the Huber function is `x / max ‖x‖ μ` ([Nesterov, Theorem 6.1.1][Nesterov],
with the maximizer `isMaxOn_huber`; [Beck, Example 6.62][Beck]). -/
theorem hasGradientAt_huber [CompleteSpace E] (hμ : 0 < μ) (x : E) :
    HasGradientAt (huber μ) ((max ‖x‖ μ)⁻¹ • x) x := by
  obtain ⟨hp, hmax, -⟩ := isMaxOn_huber hμ x
  have h := hasGradientAt_nesterovSmoothing (A := ContinuousLinearMap.id ℝ E) (φ := 0)
    (convexOn_const 0 (convex_closedBall 0 1))
    (strongConvexOn_half_norm_sq (convex_closedBall 0 1)) one_pos hμ hp hmax
  rwa [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    nesterovSmoothing_closedBall_eq_huber' hμ] at h

/-- The gradient of the Huber function. -/
theorem gradient_huber [CompleteSpace E] (hμ : 0 < μ) (x : E) :
    gradient (huber μ) x = (max ‖x‖ μ)⁻¹ • x :=
  (hasGradientAt_huber hμ x).gradient

/-- The gradient of the Huber function is `μ⁻¹`-Lipschitz ([Nesterov, Theorem 6.1.1][Nesterov]
with `‖id‖ ≤ 1` and `σ = 1`; [Beck, Example 6.62][Beck]). -/
theorem norm_gradient_huber_sub_le [CompleteSpace E] (hμ : 0 < μ) (x y : E) :
    ‖gradient (huber μ) x - gradient (huber μ) y‖ ≤ μ⁻¹ * ‖x - y‖ := by
  have h := norm_gradient_nesterovSmoothing_sub_le (A := ContinuousLinearMap.id ℝ E) (φ := 0)
    isClosed_closedBall (nonempty_closedBall.2 zero_le_one)
    (convexOn_const 0 (convex_closedBall 0 1))
    ((continuous_const.lowerSemicontinuous).lowerSemicontinuousOn _)
    (strongConvexOn_half_norm_sq (convex_closedBall 0 1)) (lowerSemicontinuousOn_half_norm_sq _)
    one_pos hμ x y
  rw [nesterovSmoothing_closedBall_eq_huber' hμ] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_one, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hμ.le)
    (pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le)

/-- **The Huber function is the Moreau envelope of the norm**, `H_μ = e_μ ‖·‖`
[Beck, Example 6.54][Beck]; [BC, Example 14.5][BC] computes `e₁ (ρ ‖·‖) = ρ H_ρ`, which is
`μ e_μ ‖·‖` for `ρ = μ`. Here it is the case `Q` the unit ball, `φ = 0` of
`moreauEnvelope_coe_nesterovSmoothing_zero`. -/
theorem moreauEnvelope_norm [CompleteSpace E] (hμ : 0 < μ) (x : E) :
    moreauEnvelope μ (fun y ↦ (‖y‖ : EReal)) x = huber μ x := by
  have h := moreauEnvelope_coe_nesterovSmoothing_zero (Q := closedBall (0 : E) 1) (φ := 0)
    isClosed_closedBall (nonempty_closedBall.2 zero_le_one)
    (convexOn_const 0 (convex_closedBall 0 1))
    ((continuous_const.lowerSemicontinuous).lowerSemicontinuousOn _)
    (fun y ↦ by simpa using bddAbove_huber 0 le_rfl y) hμ x
  simp only [nesterovSmoothing_zero, ContinuousLinearMap.id_apply, conjugateOn_closedBall_zero,
    nesterovSmoothing_closedBall_eq_huber hμ] at h
  exact h

end ConvexAnalysis
