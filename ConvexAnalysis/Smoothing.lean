/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Prox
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
`‖A‖² / (μ σ)`-Lipschitz, and `f_μ ≤ f ≤ f_μ + μ D` if `0 ≤ d ≤ D` on `Q`.

## Main definitions

* `ConvexAnalysis.conjugateOn Q Φ y = ⨆ u : Q, ⟪y, u⟫ - Φ u`, the real valued conjugate of
  `Φ + ι_Q`.
* `ConvexAnalysis.nesterovSmoothing A Q φ d μ x = conjugateOn Q (φ + μ d) (A x)`, Nesterov's
  smoothing `f_μ`; `nesterovSmoothing A Q φ d 0` is the nonsmooth function `f`.

## Main statements

For `Φ` `κ`-strongly convex on `Q` with `κ > 0`:

* `ConvexAnalysis.exists_isMaxOn_inner_sub`: the maximizer of `⟪y, ·⟫ - Φ` on `Q` exists if `V` is
  complete, `Q` is closed and nonempty and `Φ` is lower semicontinuous on `Q`; it is unique
  (`ConvexAnalysis.eq_of_isMaxOn_inner_sub`), with quadratic decay
  `ConvexAnalysis.inner_sub_add_le_of_isMaxOn`.
* `ConvexAnalysis.hasGradientAt_conjugateOn`: the **conjugate of a strongly convex function is
  differentiable**, with gradient the maximizer, from the sandwich
  `0 ≤ F z - F y - ⟪z - y, p⟫ ≤ ‖z - y‖² / (2κ)` (`conjugateOn_le_of_isMaxOn`,
  `le_conjugateOn_of_isMaxOn`); the maximizers are `κ⁻¹`-Lipschitz in `y`
  (`mul_norm_sub_le_of_isMaxOn`), so the gradient is `κ⁻¹`-Lipschitz
  (`norm_gradient_conjugateOn_sub_le`).
* **Nesterov's smoothing theorem**: `ConvexAnalysis.exists_isMaxOn_nesterovSmoothing` (the
  maximizer `u_μ x` exists), `ConvexAnalysis.hasGradientAt_nesterovSmoothing` (`f_μ` has gradient
  `A† (u_μ x)`), `ConvexAnalysis.norm_gradient_nesterovSmoothing_sub_le` (the gradient is
  `‖A‖² / (μ σ)`-Lipschitz) and `ConvexAnalysis.convexOn_nesterovSmoothing` (`f_μ` is convex).
* `ConvexAnalysis.nesterovSmoothing_le_and_le_add`: the approximation `f_μ x ≤ f x ≤ f_μ x + μ D`,
  from `nesterovSmoothing_le` and `le_nesterovSmoothing_add` (stated where `f x`, `f_μ x` are
  finite).

## Implementation notes

Nesterov works in finite dimension with arbitrary norms and their dual norms; the library states
the Euclidean (Hilbert space) case, with the norm of the inner product on both spaces, so that the
operator norm `‖A‖₁,₂` is Mathlib's `‖A‖`. Strong convexity is Mathlib's `StrongConvexOn Q σ d`.
The functions are real valued; `φ` and `d` matter on `Q` only, and `φ` need only be convex and
lower semicontinuous on `Q`, `d` lower semicontinuous on `Q` (Nesterov assumes continuity). `Q`
need not be bounded: the bound `d ≤ D` on `Q` is assumed where it is used.

The maximizer is a proximal point: with `ψ = Φ - κ/2 ‖·‖² + ι_Q`, which is convex and lower
semicontinuous, `p` maximizes `⟪y, ·⟫ - Φ` on `Q` iff it is the proximal point of `κ⁻¹ ψ` at
`κ⁻¹ y`. So existence comes from `ConvexAnalysis.ConvexFun.exists_isProxAt`, with no compactness.
Differentiability and the Lipschitz bound are proved directly from the quadratic decay of the
strongly concave objective at its maximizer, as in [Nesterov, Theorem 6.1.1][Nesterov].

## References

* [Yu. Nesterov, *Smooth minimization of non-smooth functions*][Nesterov2005], Math. Program. 103
  (2005), 127–152.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 6.1, Theorem 6.1.1 and (6.1.16).
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Theorem 18.15.

## Tags

smoothing, Nesterov smoothing, prox-function, strongly convex, Fenchel conjugate, Lipschitz
gradient
-/

@[expose] public section

open Set Filter Topology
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
  have h1 := inner_sub_add_le_of_isMaxOn hΦ hp hpmax hq
  have h2 : ⟪y, p⟫_ℝ - Φ p ≤ ⟪y, q⟫_ℝ - Φ q := hqmax hp
  have h3 : ‖q - p‖ ^ 2 ≤ 0 := by nlinarith
  have h4 : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm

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

/-! ### Nesterov's smoothing -/

variable {A : E →L[ℝ] V} {φ d : V → ℝ} {σ μ : ℝ}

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
  rw [(hasGradientAt_nesterovSmoothing hφ hd hσ hμ hp hpmax).gradient,
    (hasGradientAt_nesterovSmoothing hφ hd hσ hμ hq hqmax).gradient, ← map_sub]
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

end ConvexAnalysis
