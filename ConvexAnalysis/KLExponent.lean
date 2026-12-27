/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.KurdykaLojasiewicz
public import ConvexAnalysis.UniformConvexity

/-!
# Kurdyka–Łojasiewicz exponents

A function `f : H → EReal` on a real inner product space has the **Kurdyka–Łojasiewicz (KL)
exponent** `θ` at `z ∈ dom ∂_L f` if `(f x - f z) ^ θ ≤ c ‖u‖` for all limiting subgradients
`u ∈ ∂_L f x` at the points `x` near `z` with `f z < f x < f z + η`
[Li–Pong, Definition 2.3][LiPong2018]. For `θ ∈ [0, 1)` this is the KL property with the
desingularizing function `φ s = c / (1 - θ) s ^ (1 - θ)`, and `θ` decides how fast descent methods
converge (`KLRates.lean`): in finitely many steps for `θ = 0`, linearly for `θ ≤ 1 / 2` and
sublinearly for `θ > 1 / 2`. This file has the basic properties of the exponent and the elementary
ways to find one.

## Main definitions

* `ConvexAnalysis.HasKLExponentAtWith c f z θ`: `f` has the exponent `θ` at `z` with the
  constant `c`.
* `ConvexAnalysis.HasKLExponentAt f z θ`: the same for some constant.
* `ConvexAnalysis.HasKLExponent f θ`: `f` has the exponent `θ` at every point of `dom ∂_L f`.

## Main statements

* `ConvexAnalysis.hasKLExponentAt_iff_infEDist` and `ConvexAnalysis.hasKLExponentAtWith_iff_deriv`:
  the forms of the definition with `dist (0, ∂_L f x)` and with a desingularizing function.
* `ConvexAnalysis.HasKLExponentAt.hasKLPropertyAt`: **an exponent `θ ∈ [0, 1)` gives the KL
  property**; `ConvexAnalysis.hasKLPropertyAt_of_rpow_le` is the same with the inequality spelled
  out.
* `ConvexAnalysis.HasKLExponentAt.mono`: an exponent can be enlarged.
* `ConvexAnalysis.hasKLExponentAtWith_iff_frechet`,
  `ConvexAnalysis.eventually_rpow_le_iff_frechet`, `ConvexAnalysis.rpow_le_of_eventually_frechet`:
  the inequality has to be checked only for Fréchet subgradients.
* `ConvexAnalysis.hasKLExponentAt_of_not_isCriticalPoint`: **every `θ ≥ 0` is an exponent at a
  noncritical point** [Li–Pong, Lemma 2.1][LiPong2018], so only critical points matter
  (`ConvexAnalysis.hasKLExponent_iff`).
* `ConvexAnalysis.hasKLExponentAtWith_coe_iff`: for `C¹` functions the exponent is the
  **Łojasiewicz gradient inequality**; `ConvexAnalysis.hasKLExponentAtWith_iff_polyakLojasiewicz`:
  the exponent `1 / 2` is the **Polyak–Łojasiewicz inequality**.
* `ConvexAnalysis.StrongConvexFun.hasKLExponentAtWith`: a **strongly convex** function with modulus
  `μ` has the exponent `1 / 2` with the constant `1 / √(2 μ)`.
* `ConvexAnalysis.ConvexFun.hasKLExponentAtWith_of_errorBound`: a convex `f` with the **error
  bound** `dist (x, [f ≤ f z]) ≤ c (f x - f z) ^ (1 - θ)` near `z` has the exponent `θ` at `z` with
  the constant `c`, a special case of
  [Bolte et al., Theorem 5 (ii)][BolteNguyenPeypouquetSuter2017].
* `ConvexAnalysis.ConvexFun.hasKLExponentAtWith_of_growth`: a convex `f` with
  `f x ≥ f x₀ + c ‖x - x₀‖ ^ p` near `x₀`, `p > 0`, has the exponent `1 - 1 / p` at `x₀`.
* `ConvexAnalysis.hasKLExponent_const_mul_norm_rpow`: `c ‖x‖ ^ p` has the exponent `1 - 1 / p`, for
  `p ≥ 1`; `ConvexAnalysis.hasKLExponent_norm` (`0`), `ConvexAnalysis.hasKLExponent_norm_sq`
  (`1 / 2`).

## Implementation notes

The inequality is required only where `f z < f x`, so `0 ^ 0 = 1` never enters for `θ = 0`. The
definitions put no condition on `θ`; `θ ∈ [0, 1)` is a hypothesis of the results that need it. The
constant is a parameter of `ConvexAnalysis.HasKLExponentAtWith` because the rates depend on it.
[LiPong2018] puts the constant on the other side, `c (f x - f z) ^ θ ≤ dist (0, ∂_L f x)`, and
treats proper lower semicontinuous functions on `ℝⁿ`; neither is needed here. Some references, for
example [FrankelGarrigosPeypouquet2015], call `1 - θ` the exponent.

The calculus rules of [LiPong2018] for minima, compositions and block separable sums are in
`KLCalculus.lean`, the exponent `1 / 2` of polyhedral problems such as the lasso in
`KLPolyhedral.lean`, and linear convergence for them in `PolyhedralLinearRate.lean`.

Other work: PaperLib (`google-deepmind/formal-papers`, Lean 4) has the exponent of extended real
valued functions with limiting subgradients, for `θ ∈ (0, 1)` (`LojasiewiczExponent.lean`), with
monotonicity, noncritical points and the implication to the KL property. It also has the exponent of
finite minima, and classes and rules that are missing here: the quadratic coupling of [LiPong2018]
(`PointwiseMinKL.lean`), Moreau envelopes (`MoreauKL.lean`), quadratic functions on polyhedra
(`PolyhedralQuadraticKL.lean`) and real analytic functions (`AnalyticKL.lean`). Here the constant is
a parameter of the notion and `θ = 0` is allowed. Nothing is adapted from it. optlib
(`Optlib/Function/KL.lean`) has the KL property without exponents. ReasBook (branch `v4.32.2`,
`Papers/TR_LALM_theory`) defines the KL property of real valued functions through the gradient,
without exponents. Mathlib has no Łojasiewicz or Kurdyka–Łojasiewicz inequality, and no open Mathlib
pull request proposes one (searched for "Lojasiewicz", "Łojasiewicz" and "Kurdyka").

## References

* [G. Li, T. K. Pong, *Calculus of the exponent of Kurdyka–Łojasiewicz inequality and its
  applications to linear convergence of first-order methods*][LiPong2018], Found. Comput. Math. 18
  (2018), 1199–1232; results are cited with the numbers of arXiv:1602.02915v6.
* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex
  and nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494; Remark 3.4
  is cited with the numbers of the authors' public version.
* [P. Frankel, G. Garrigos, J. Peypouquet, *Splitting methods with variable metric for
  Kurdyka–Łojasiewicz functions and general convergence rates*][FrankelGarrigosPeypouquet2015],
  J. Optim. Theory Appl. 165 (2015), 874–900.

* [J. Bolte, T. P. Nguyen, J. Peypouquet, B. W. Suter, *From error bounds to the complexity of
  first-order descent methods for convex functions*][BolteNguyenPeypouquetSuter2017], Math. Program.
  165 (2017), 471–507; results are cited with the numbers of arXiv:1510.08234v3.

## Tags

Kurdyka–Łojasiewicz exponent, Łojasiewicz inequality, Łojasiewicz gradient inequality,
Polyak–Łojasiewicz inequality, KL function, growth condition, strong convexity
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace Gradient

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {z : H}
  {θ θ' c c' : ℝ}

/-! ### The exponent at a point -/

/-- `f` has the **Kurdyka–Łojasiewicz exponent** `θ` at `z` with the constant `c > 0`:
`z ∈ dom ∂_L f`, and `(f x - f z) ^ θ ≤ c ‖u‖` for `u ∈ ∂_L f x`, for `x` near `z` with
`f z < f x < f z + η`, for some `η > 0`. The constant enters the convergence rates of
`KLRates.lean`; `ConvexAnalysis.HasKLExponentAt` leaves it out. Points with `f x ≤ f z` are
excluded, so that `0 ^ 0 = 1` plays no role for `θ = 0`. -/
structure HasKLExponentAtWith (c : ℝ) (f : H → EReal) (z : H) (θ : ℝ) : Prop where
  /-- `z ∈ dom ∂_L f`; in particular `f z` is finite. -/
  nonempty : (limitingSubdifferential f z).Nonempty
  /-- The constant is positive. -/
  pos : 0 < c
  /-- The Łojasiewicz inequality near `z`, for values slightly above `f z`. -/
  exists_eventually_rpow_le : ∃ η > 0, ∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) →
    ∀ u ∈ limitingSubdifferential f x, ((f x).toReal - (f z).toReal) ^ θ ≤ c * ‖u‖

/-- `f` has the **Kurdyka–Łojasiewicz exponent** `θ` at `z`
[Li–Pong, Definition 2.3][LiPong2018]: `z ∈ dom ∂_L f`, and `(f x - f z) ^ θ ≤ c ‖u‖` for some
`c > 0` and all `u ∈ ∂_L f x`, for `x` near `z` with `f z < f x < f z + η`. The form with the
distance from `0` to `∂_L f x`, as in the reference, is
`ConvexAnalysis.hasKLExponentAt_iff_infEDist`. The reference requires `θ ∈ [0, 1)`; here this is
a hypothesis where it is needed. A smaller exponent is a stronger property
(`ConvexAnalysis.HasKLExponentAt.mono`). -/
def HasKLExponentAt (f : H → EReal) (z : H) (θ : ℝ) : Prop := ∃ c, HasKLExponentAtWith c f z θ

/-- `f` has the **Kurdyka–Łojasiewicz exponent** `θ` at every point of `dom ∂_L f`: `f` is a KL
function with exponent `θ` in the sense of [Li–Pong, Definition 2.3][LiPong2018] (there for
proper lower semicontinuous `f`). -/
def HasKLExponent (f : H → EReal) (θ : ℝ) : Prop :=
  ∀ x, (limitingSubdifferential f x).Nonempty → HasKLExponentAt f x θ

/-- The Kurdyka–Łojasiewicz exponent in terms of the distance from `0` to `∂_L f x`, in `[0, ∞]`:
`c (f x - f z) ^ θ ≤ dist (0, ∂_L f x)` near `z` for `f z < f x < f z + η`, the form of
[Li–Pong, Definition 2.3][LiPong2018]. -/
theorem hasKLExponentAt_iff_infEDist :
    HasKLExponentAt f z θ ↔ (limitingSubdifferential f z).Nonempty ∧ ∃ c > 0, ∃ η > 0,
      ∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) →
        ENNReal.ofReal (c * ((f x).toReal - (f z).toReal) ^ θ) ≤
          infEDist 0 (limitingSubdifferential f x) := by
  simp only [ofReal_le_infEDist_zero_limitingSubdifferential_iff]
  constructor
  · rintro ⟨c, hz, hc, η, hη, h⟩
    refine ⟨hz, c⁻¹, inv_pos.2 hc, η, hη, h.mono fun x hx h1 h2 u hu ↦ ?_⟩
    rw [inv_mul_le_iff₀ hc]
    exact hx h1 h2 u hu
  · rintro ⟨hz, c, hc, η, hη, h⟩
    refine ⟨c⁻¹, hz, inv_pos.2 hc, η, hη, h.mono fun x hx h1 h2 u hu ↦ ?_⟩
    rw [inv_mul_eq_div, le_div_iff₀' hc]
    exact hx h1 h2 u hu

/-- The constant of a Kurdyka–Łojasiewicz exponent can be enlarged. -/
theorem HasKLExponentAtWith.mono_const (h : HasKLExponentAtWith c f z θ) (hc : c ≤ c') :
    HasKLExponentAtWith c' f z θ := by
  obtain ⟨η, hη, hev⟩ := h.exists_eventually_rpow_le
  exact ⟨h.nonempty, h.pos.trans_le hc, η, hη, hev.mono fun x hx h1 h2 u hu ↦
    (hx h1 h2 u hu).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg u))⟩

/-- **A Kurdyka–Łojasiewicz exponent can be enlarged**, with the same constant: for
`0 < f x - f z ≤ 1` the power `(f x - f z) ^ θ` decreases in `θ`. -/
theorem HasKLExponentAtWith.mono (h : HasKLExponentAtWith c f z θ) (hθ : θ ≤ θ') :
    HasKLExponentAtWith c f z θ' := by
  obtain ⟨η, hη, hev⟩ := h.exists_eventually_rpow_le
  obtain ⟨u₀, hu₀⟩ := h.nonempty
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  refine ⟨h.nonempty, h.pos, min η 1, lt_min hη one_pos, hev.mono fun x hx h1 h2 u hu ↦ ?_⟩
  rw [hr] at h1 h2 hx ⊢
  obtain ⟨t, ht, hrt, htη⟩ := exists_coe_of_lt_of_lt h1 (by exact_mod_cast h2)
  have hx' := hx h1 (by
    rw [ht, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith [min_le_left η 1]) u hu
  rw [ht, EReal.toReal_coe, EReal.toReal_coe] at hx' ⊢
  exact (Real.rpow_le_rpow_of_exponent_ge (sub_pos.2 hrt)
    (by linarith [min_le_right η 1]) hθ).trans hx'

/-- **A Kurdyka–Łojasiewicz exponent can be enlarged**: if `f` has the exponent `θ` at `z`, then
also every `θ' ≥ θ`. -/
theorem HasKLExponentAt.mono (h : HasKLExponentAt f z θ) (hθ : θ ≤ θ') :
    HasKLExponentAt f z θ' :=
  h.imp fun _ h ↦ h.mono hθ

/-- The Kurdyka–Łojasiewicz exponent of a function can be enlarged. -/
theorem HasKLExponent.mono (h : HasKLExponent f θ) (hθ : θ ≤ θ') : HasKLExponent f θ' :=
  fun x hx ↦ (h x hx).mono hθ

/-- For `θ < 1`, the Łojasiewicz inequality with constant `c` is the Kurdyka–Łojasiewicz
inequality `φ' (f x - f z) ‖u‖ ≥ 1` for `φ s = c / (1 - θ) s ^ (1 - θ)`. So `f` has the exponent
`θ ∈ [0, 1)` at `z` iff it has the KL property there with a desingularizing function
`c' s ^ (1 - θ)`, `c' > 0` (the two forms of [Li–Pong, Definition 2.3][LiPong2018]). -/
theorem hasKLExponentAtWith_iff_deriv (hθ : θ < 1) :
    HasKLExponentAtWith c f z θ ↔ (limitingSubdifferential f z).Nonempty ∧ 0 < c ∧ ∃ η > 0,
      ∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) → ∀ u ∈ limitingSubdifferential f x,
        1 ≤ deriv (fun s : ℝ ↦ c / (1 - θ) * s ^ (1 - θ)) ((f x).toReal - (f z).toReal) *
          ‖u‖ := by
  have hθ' : 0 < 1 - θ := by linarith
  have key : (limitingSubdifferential f z).Nonempty → ∀ {η : ℝ} {x : H}, f z < f x →
      f x < f z + (η : ℝ) → ∀ u : H, (((f x).toReal - (f z).toReal) ^ θ ≤ c * ‖u‖ ↔
        1 ≤ deriv (fun s : ℝ ↦ c / (1 - θ) * s ^ (1 - θ)) ((f x).toReal - (f z).toReal) *
          ‖u‖) := by
    rintro ⟨u₀, hu₀⟩ η x h1 h2 u
    obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
    rw [hr] at h1 h2 ⊢
    obtain ⟨t, ht, hrt, htη⟩ := exists_coe_of_lt_of_lt h1 (by exact_mod_cast h2)
    rw [ht, EReal.toReal_coe, EReal.toReal_coe, deriv_const_mul_field, Real.deriv_rpow_const]
    have hs : 0 < (t - r) ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    have e : c / (1 - θ) * ((1 - θ) * (t - r) ^ (1 - θ - 1)) = c / (t - r) ^ θ := by
      rw [show 1 - θ - 1 = -θ by ring, Real.rpow_neg (by linarith)]
      field_simp
    rw [e, div_mul_eq_mul_div, le_div_iff₀ hs, one_mul]
  constructor
  · rintro ⟨hz, hc, η, hη, h⟩
    exact ⟨hz, hc, η, hη, h.mono fun x hx h1 h2 u hu ↦ (key hz h1 h2 u).1 (hx h1 h2 u hu)⟩
  · rintro ⟨hz, hc, η, hη, h⟩
    exact ⟨hz, hc, η, hη, h.mono fun x hx h1 h2 u hu ↦ (key hz h1 h2 u).2 (hx h1 h2 u hu)⟩

/-- **A Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` gives the KL property**, with the
desingularizing function `φ s = c / (1 - θ) s ^ (1 - θ)` of
[BST, Remark 3.4 (ii)][BolteSabachTeboulle2014]. -/
theorem HasKLExponentAt.hasKLPropertyAt (h : HasKLExponentAt f z θ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    HasKLPropertyAt f z := by
  obtain ⟨c, h⟩ := h
  obtain ⟨hz, hc, η, hη, hev⟩ := (hasKLExponentAtWith_iff_deriv hθ1).1 h
  exact ⟨hz, η, hη, _, isDesingularizing_const_mul_rpow (div_pos hc (by linarith)) hθ0 hθ1 η, hev⟩

/-- A function with a Kurdyka–Łojasiewicz exponent `θ ∈ [0, 1)` is a KL function. -/
theorem HasKLExponent.isKLFunction (h : HasKLExponent f θ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    IsKLFunction f :=
  fun x hx ↦ (h x hx).hasKLPropertyAt hθ0 hθ1

/-- **Łojasiewicz inequality ⇒ KL**: if `(f x - f x₀) ^ θ ≤ c ‖u‖` for `u ∈ ∂_L f x` near `x₀`
with `f x₀ < f x < f x₀ + η`, `θ ∈ [0, 1)`, then `f` has the Kurdyka–Łojasiewicz property at
`x₀`, with the desingularizing function `φ s = c / (1 - θ) s ^ (1 - θ)` of
[BST, Remark 3.4 (ii)][BolteSabachTeboulle2014]: `ConvexAnalysis.HasKLExponentAt.hasKLPropertyAt`
with the exponent spelled out. -/
theorem hasKLPropertyAt_of_rpow_le {x₀ : H} {c θ η : ℝ}
    (hx : (limitingSubdifferential f x₀).Nonempty)
    (hc : 0 < c) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hη : 0 < η)
    (h : ∀ᶠ x in 𝓝 x₀, f x₀ < f x → f x < f x₀ + η → ∀ u ∈ limitingSubdifferential f x,
      ((f x).toReal - (f x₀).toReal) ^ θ ≤ c * ‖u‖) :
    HasKLPropertyAt f x₀ :=
  HasKLExponentAt.hasKLPropertyAt ⟨c, hx, hc, η, hη, h⟩ hθ0 hθ1

/-- **At a noncritical point of `dom ∂_L f` every `θ ≥ 0` is a Kurdyka–Łojasiewicz exponent**
[Li–Pong, Lemma 2.1][LiPong2018] (there in `ℝⁿ`, for proper lower semicontinuous `f` and
`θ ∈ [0, 1)`; no hypothesis on `f` is needed). -/
theorem hasKLExponentAt_of_not_isCriticalPoint (hz : (limitingSubdifferential f z).Nonempty)
    (hc : ¬IsCriticalPoint f z) (hθ : 0 ≤ θ) : HasKLExponentAt f z θ := by
  obtain ⟨u₀, hu₀⟩ := hz
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  obtain ⟨c, hc0, δ, hδ, h⟩ := exists_le_norm_of_not_isCriticalPoint hr hc
  refine HasKLExponentAt.mono (θ := 0) ⟨c⁻¹, ⟨u₀, hu₀⟩, inv_pos.2 hc0, δ, hδ, ?_⟩ hθ
  filter_upwards [ball_mem_nhds z hδ] with x hx h1 h2 u hu
  rw [hr] at h1 h2
  obtain ⟨t, ht, hrt, htη⟩ := exists_coe_of_lt_of_lt h1 (by exact_mod_cast h2)
  rw [Real.rpow_zero, inv_mul_eq_div, one_le_div hc0]
  exact h x hx t ht (abs_lt.2 ⟨by linarith, by linarith⟩) u hu

/-- `f` has the Kurdyka–Łojasiewicz exponent `θ ≥ 0` everywhere on `dom ∂_L f` iff it has it at its
critical points. -/
theorem hasKLExponent_iff (hθ : 0 ≤ θ) :
    HasKLExponent f θ ↔ ∀ x, IsCriticalPoint f x → HasKLExponentAt f x θ :=
  ⟨fun h x hx ↦ h x ⟨0, hx⟩, fun h x hx ↦ by
    by_cases hc : IsCriticalPoint f x
    · exact h x hc
    · exact hasKLExponentAt_of_not_isCriticalPoint hx hc hθ⟩

/-- **From Fréchet to limiting subgradients at one point.** If the Łojasiewicz inequality at the
level `r`, for values in `(r, s)`, holds for the Fréchet subgradients at all points near `x`, then
it holds for the limiting subgradients at `x`: these are limits of Fréchet subgradients at nearby
points with nearby values, and the inequality is closed. The number `r` need not be a value of
`f`. -/
theorem rpow_le_of_eventually_frechet {x : H} {r : ℝ} {s : EReal}
    (h : ∀ᶠ y in 𝓝 x, (r : EReal) < f y → f y < s → ∀ u, HasFrechetSubgradientAt f u y →
      ((f y).toReal - r) ^ θ ≤ c * ‖u‖) (h1 : (r : EReal) < f x) (h2 : f x < s) {u : H}
    (hu : u ∈ limitingSubdifferential f x) : ((f x).toReal - r) ^ θ ≤ c * ‖u‖ := by
  obtain ⟨t, ht⟩ := exists_coe_of_mem_limitingSubdifferential hu
  obtain ⟨-, -, xs, us, hxs, hfx, hus, hlim⟩ := hu
  have h3 : ∀ᶠ k in atTop, ((f (xs k)).toReal - r) ^ θ ≤ c * ‖us k‖ := by
    filter_upwards [hxs.eventually h, hfx.eventually (lt_mem_nhds h1),
      hfx.eventually (gt_mem_nhds h2)] with k h4 h5 h6
    exact h4 h5 h6 _ (hus k)
  have h4 : Tendsto (fun k ↦ (f (xs k)).toReal - r) atTop (𝓝 ((f x).toReal - r)) :=
    ((EReal.tendsto_toReal (by simp [ht]) (by simp [ht])).comp hfx).sub_const _
  have h5 : (f x).toReal - r ≠ 0 := by
    rw [ht, EReal.coe_lt_coe_iff] at h1
    rw [ht, EReal.toReal_coe]
    linarith
  exact le_of_tendsto_of_tendsto (h4.rpow_const (.inl h5)) (hlim.norm.const_mul c) h3

/-- **The Łojasiewicz inequality for limiting subgradients follows from that for Fréchet
subgradients**, at a point `z` where `f` is finite. Here `f` need not have a limiting subgradient at
`z`; the form for `ConvexAnalysis.HasKLExponentAtWith` is
`ConvexAnalysis.hasKLExponentAtWith_iff_frechet`. -/
theorem eventually_rpow_le_iff_frechet {r η : ℝ} (hr : f z = r) :
    (∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) → ∀ u ∈ limitingSubdifferential f x,
        ((f x).toReal - (f z).toReal) ^ θ ≤ c * ‖u‖) ↔
      ∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) → ∀ u, HasFrechetSubgradientAt f u x →
        ((f x).toReal - (f z).toReal) ^ θ ≤ c * ‖u‖ := by
  refine ⟨fun h ↦ h.mono fun x hx h1 h2 u hu ↦ hx h1 h2 u hu.mem_limitingSubdifferential,
    fun h ↦ ?_⟩
  rw [hr, EReal.toReal_coe] at h ⊢
  filter_upwards [h.eventually_nhds] with x hx h1 h2 u hu
  exact rpow_le_of_eventually_frechet hx h1 h2 hu

/-- **The Łojasiewicz inequality has to be checked only for Fréchet subgradients**
(`ConvexAnalysis.eventually_rpow_le_iff_frechet`). This is the form in which the calculus rules of
`KLCalculus.lean` are proved. -/
theorem hasKLExponentAtWith_iff_frechet :
    HasKLExponentAtWith c f z θ ↔ (limitingSubdifferential f z).Nonempty ∧ 0 < c ∧ ∃ η > 0,
      ∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) → ∀ u, HasFrechetSubgradientAt f u x →
        ((f x).toReal - (f z).toReal) ^ θ ≤ c * ‖u‖ := by
  constructor
  · rintro ⟨hz, hc, η, hη, h⟩
    obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
    exact ⟨hz, hc, η, hη, (eventually_rpow_le_iff_frechet hr).1 h⟩
  · rintro ⟨hz, hc, η, hη, h⟩
    obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
    exact ⟨hz, hc, η, hη, (eventually_rpow_le_iff_frechet hr).2 h⟩

/-! ### Smooth functions -/

/-- **The Łojasiewicz gradient inequality**: for a real valued `f` that is `C¹` near `z`, the
Kurdyka–Łojasiewicz exponent `θ` with constant `c > 0` at `z` means
`(f x - f z) ^ θ ≤ c ‖∇f x‖` for all `x` near `z` with `f x > f z`. -/
theorem hasKLExponentAtWith_coe_iff [CompleteSpace H] {f : H → ℝ} (hf : ContDiffAt ℝ 1 f z) :
    HasKLExponentAtWith c (fun x ↦ (f x : EReal)) z θ ↔
      0 < c ∧ ∀ᶠ x in 𝓝 z, f z < f x → (f x - f z) ^ θ ≤ c * ‖∇ f x‖ := by
  have hev : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 1 f x := hf.eventually (by simp)
  constructor
  · rintro ⟨-, hc, η, hη, h⟩
    refine ⟨hc, ?_⟩
    filter_upwards [h, hev, hf.continuousAt.eventually (gt_mem_nhds (by linarith :
      f z < f z + η))] with x hx hfx hxη h1
    have := hx (EReal.coe_lt_coe_iff.2 h1)
      (by rw [← EReal.coe_add]; exact EReal.coe_lt_coe_iff.2 hxη) (∇ f x)
      (by rw [limitingSubdifferential_coe_of_contDiffAt hfx]; rfl)
    simpa only [EReal.toReal_coe] using this
  · rintro ⟨hc, h⟩
    refine ⟨by rw [limitingSubdifferential_coe_of_contDiffAt hf]; exact singleton_nonempty _, hc,
      1, one_pos, ?_⟩
    filter_upwards [h, hev] with x hx hfx h1 _ u hu
    rw [limitingSubdifferential_coe_of_contDiffAt hfx, mem_singleton_iff] at hu
    rw [hu, EReal.toReal_coe, EReal.toReal_coe]
    exact hx (EReal.coe_lt_coe_iff.1 h1)

/-- **The exponent `1 / 2` with constant `1 / √(2 μ)` is the Polyak–Łojasiewicz inequality**
`2 μ (f x - f z) ≤ ‖∇f x‖²` near `z`, for `f` that is `C¹` near `z` and `μ > 0`. Where
`f x ≤ f z` the inequality is trivial. -/
theorem hasKLExponentAtWith_iff_polyakLojasiewicz [CompleteSpace H] {f : H → ℝ}
    (hf : ContDiffAt ℝ 1 f z) {μ : ℝ} (hμ : 0 < μ) :
    HasKLExponentAtWith (√(2 * μ))⁻¹ (fun x ↦ (f x : EReal)) z (1 / 2) ↔
      ∀ᶠ x in 𝓝 z, 2 * μ * (f x - f z) ≤ ‖∇ f x‖ ^ 2 := by
  have hs : 0 < √(2 * μ) := Real.sqrt_pos.2 (by positivity)
  rw [hasKLExponentAtWith_coe_iff hf, and_iff_right (inv_pos.2 hs)]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  rw [← Real.sqrt_eq_rpow, inv_mul_eq_div, le_div_iff₀' hs, ← Real.sqrt_mul (by positivity),
    Real.sqrt_le_left (norm_nonneg _)]
  refine ⟨fun h ↦ ?_, fun h _ ↦ h⟩
  rcases lt_or_ge (f z) (f x) with h1 | h1
  · exact h h1
  · nlinarith [sq_nonneg ‖∇ f x‖]

/-! ### Strongly convex functions -/

/-- **A strongly convex function has the exponent `1 / 2`** at every point of its subdifferential's
domain, with the constant `1 / √(2 μ)` for the modulus `μ > 0`: a subgradient `u` of `f` at `x`
satisfies `2 μ (f x - f z) ≤ ‖u‖²` for all `x`, `z`. For smooth `f` this is the well-known fact that
strong convexity implies the Polyak–Łojasiewicz inequality. The constant cannot be improved for
`f = (μ / 2) ‖·‖²`. The growth `f x ≥ f z + (μ / 2) ‖x - z‖²` alone gives only the constant
`√(2 / μ)` in `ConvexAnalysis.ConvexFun.hasKLExponentAtWith_of_growth`, twice as large. -/
theorem StrongConvexFun.hasKLExponentAtWith {μ : ℝ} (hf : StrongConvexFun μ f) (hμ : 0 < μ)
    (hz : (limitingSubdifferential f z).Nonempty) :
    HasKLExponentAtWith (√(2 * μ))⁻¹ f z (1 / 2) := by
  have hs : 0 < √(2 * μ) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨u₀, hu₀⟩ := hz
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  refine ⟨⟨u₀, hu₀⟩, inv_pos.2 hs, 1, one_pos, Eventually.of_forall fun x h1 h2 u hu ↦ ?_⟩
  rw [(hf.convexFun hμ.le).limitingSubdifferential_eq, mem_subdifferential] at hu
  rw [hr] at h1 h2 ⊢
  obtain ⟨t, ht, -, -⟩ := exists_coe_of_lt_of_lt h1 (by exact_mod_cast h2)
  have h3 := hf.add_inner_add_le hu z
  rw [ht, hr] at h3
  rw [ht, EReal.toReal_coe, EReal.toReal_coe, ← Real.sqrt_eq_rpow, inv_mul_eq_div,
    le_div_iff₀' hs, ← Real.sqrt_mul (by positivity), Real.sqrt_le_left (norm_nonneg _)]
  have h4 : t + (⟪z - x, u⟫_ℝ + μ / 2 * ‖z - x‖ ^ 2) ≤ r := by exact_mod_cast h3
  have h5 := neg_le_of_abs_le (abs_real_inner_le_norm (z - x) u)
  nlinarith [sq_nonneg (μ * ‖z - x‖ - ‖u‖)]

/-! ### Convex functions with error bounds or power growth -/

/-- A subgradient `u` of `f` at `x` is large if `f x` is large compared with the distance from `x`
to a set `S` on which `f ≤ m`: `f x - m ≤ dist (x, S) ‖u‖`. This is the estimate behind
[Bolte et al., Theorem 5 (ii)][BolteNguyenPeypouquetSuter2017]. -/
theorem HasSubgradientAt.sub_le_infDist_mul_norm {S : Set H} {m : ℝ} {x u : H}
    (hu : HasSubgradientAt f u x) (hS : S.Nonempty) (hm : ∀ y ∈ S, f y ≤ m) :
    (f x).toReal - m ≤ infDist x S * ‖u‖ := by
  obtain ⟨t, ht⟩ := hu.exists_coe
  have h1 : ∀ y ∈ S, t - m ≤ dist x y * ‖u‖ := fun y hy ↦ by
    have h := ((hasSubgradientAt_iff_of_eq_coe ht).1 hu y).trans (hm y hy)
    rw [EReal.coe_le_coe_iff] at h
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (y - x) u)
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  rw [ht, EReal.toReal_coe]
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · obtain ⟨y, hy⟩ := hS
    simpa [← h0] using h1 y hy
  · rw [← div_le_iff₀ h0]
    exact (le_infDist hS).2 fun _ hy ↦ (div_le_iff₀ h0).2 (h1 _ hy)

/-- **An error bound gives a Kurdyka–Łojasiewicz exponent for convex functions**: if `f` is convex
and `dist (x, [f ≤ f z]) ≤ c (f x - f z) ^ (1 - θ)` near `z` where `f z < f x < f z + η`, then `f`
has the exponent `θ` at `z` with the constant `c`. For `θ ∈ [0, 1)` this is the case
`φ s = c s ^ (1 - θ)` of [Bolte et al., Theorem 5 (ii)][BolteNguyenPeypouquetSuter2017] (there at a
minimizer, for lower semicontinuous `f`), with the same constant; here every real `θ` is allowed.
For general `φ` see `ConvexAnalysis.ConvexFun.hasKLPropertyAt_of_errorBound`. If `z` is a minimizer,
the sublevel set `[f ≤ f z]` is the set of minimizers. -/
theorem ConvexFun.hasKLExponentAtWith_of_errorBound (hf : ConvexFun f)
    (hz : (limitingSubdifferential f z).Nonempty) (hc : 0 < c) {η : ℝ} (hη : 0 < η)
    (h : ∀ᶠ x in 𝓝 z, f z < f x → f x < f z + (η : ℝ) →
      infDist x {y | f y ≤ f z} ≤ c * ((f x).toReal - (f z).toReal) ^ (1 - θ)) :
    HasKLExponentAtWith c f z θ := by
  refine ⟨hz, hc, η, hη, ?_⟩
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hz.choose_spec
  filter_upwards [h] with x hx h1 h2 u hu
  have hx := hx h1 h2
  rw [hf.limitingSubdifferential_eq, mem_subdifferential] at hu
  have h3 := hu.sub_le_infDist_mul_norm (S := {y | f y ≤ (r : EReal)}) (m := r) ⟨z, hr.le⟩
    fun y hy ↦ hy
  obtain ⟨t, ht, hrt, htη⟩ := exists_coe_of_lt_of_lt (hr ▸ h1) (by rw [hr] at h2; exact_mod_cast h2)
  rw [ht, hr, EReal.toReal_coe, EReal.toReal_coe] at hx ⊢
  rw [ht, EReal.toReal_coe] at h3
  have hs : 0 < t - r := by linarith
  have hsp : 0 < (t - r) ^ (1 - θ) := Real.rpow_pos_of_pos hs _
  refine le_of_mul_le_mul_left ?_ hsp
  calc (t - r) ^ (1 - θ) * (t - r) ^ θ = t - r := by
        rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
    _ ≤ c * (t - r) ^ (1 - θ) * ‖u‖ := h3.trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg u))
    _ = _ := by ring

/-- **Growth gives a Kurdyka–Łojasiewicz exponent for convex functions** (an elementary
argument): if `f` is convex, `f x₀ = r` and `f x ≥ r + c ‖x - x₀‖ ^ p` near `x₀` with `c > 0`,
`p > 0`, then `f` has the exponent `1 - 1 / p` at `x₀`, with the constant `c ^ (-1 / p)`. The case
of interest is `p ≥ 1`: for `p < 1` convexity forces `f = ⊤` at all points other than `x₀`, and at
such an isolated point of the domain every exponent and constant is trivial. For strongly convex `f`
the constant of `ConvexAnalysis.StrongConvexFun.hasKLExponentAtWith` is better. -/
theorem ConvexFun.hasKLExponentAtWith_of_growth {x₀ : H} (hf : ConvexFun f) {r c p : ℝ}
    (hr : f x₀ = r) (hc : 0 < c) (hp0 : 0 < p)
    (h : ∀ᶠ x in 𝓝 x₀, ((r + c * ‖x - x₀‖ ^ p : ℝ) : EReal) ≤ f x) :
    HasKLExponentAtWith (c ^ (1 / p))⁻¹ f x₀ (1 - 1 / p) := by
  have hmin : IsLocalMin f x₀ := by
    filter_upwards [h] with x hx
    rw [hr]
    exact le_trans (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right
      (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) p)))) hx
  have hdom : x₀ ∈ effectiveDomain f := by
    rw [mem_effectiveDomain, hr]
    exact EReal.coe_lt_top r
  have hcrit := IsLocalMin.isCriticalPoint hmin hdom (by rw [hr]; exact EReal.bot_lt_coe r)
  refine hf.hasKLExponentAtWith_of_errorBound ⟨0, hcrit⟩ (inv_pos.2 (Real.rpow_pos_of_pos hc _))
    one_pos ?_
  filter_upwards [h] with x hx h1 h2
  rw [hr] at h1 h2
  obtain ⟨t, ht, hrt, -⟩ := exists_coe_of_lt_of_lt h1 (by exact_mod_cast h2)
  rw [ht, EReal.coe_le_coe_iff] at hx
  rw [ht, hr, EReal.toReal_coe, EReal.toReal_coe, sub_sub_cancel, inv_mul_eq_div,
    ← Real.div_rpow (by linarith) hc.le]
  calc infDist x {y | f y ≤ r} ≤ ‖x - x₀‖ :=
        (infDist_le_dist_of_mem (show f x₀ ≤ r from hr.le)).trans_eq (dist_eq_norm x x₀)
    _ = (‖x - x₀‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ ((t - r) / c) ^ (1 / p) := by
        refine Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) ?_ (by positivity)
        rw [le_div_iff₀ hc]
        linarith

/-- **Growth implies the KL property for convex functions**: if `f` is convex, `f x₀ = r` and
`f x ≥ r + c ‖x - x₀‖ ^ p` near `x₀` with `c > 0`, `p > 0`, then `f` has the
Kurdyka–Łojasiewicz property at `x₀`, with the exponent `max (1 - 1 / p) 0`; see
`ConvexAnalysis.ConvexFun.hasKLExponentAtWith_of_growth`, also for the degenerate case `p < 1`. -/
theorem ConvexFun.hasKLPropertyAt_of_growth {x₀ : H} (hf : ConvexFun f) {r c p : ℝ}
    (hr : f x₀ = r) (hc : 0 < c) (hp : 0 < p)
    (h : ∀ᶠ x in 𝓝 x₀, ((r + c * ‖x - x₀‖ ^ p : ℝ) : EReal) ≤ f x) :
    HasKLPropertyAt f x₀ :=
  HasKLExponentAt.hasKLPropertyAt (θ := max (1 - 1 / p) 0)
    ⟨_, (hf.hasKLExponentAtWith_of_growth hr hc hp h).mono (le_max_left _ _)⟩ (le_max_right _ _)
    (max_lt (by have : 0 < 1 / p := by positivity
                linarith) one_pos)

/-- **Powers of the norm**: `c ‖x‖ ^ p`, `c > 0`, `p ≥ 1`, has the Kurdyka–Łojasiewicz exponent
`1 - 1 / p` on the whole space. -/
theorem hasKLExponent_const_mul_norm_rpow {c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) :
    HasKLExponent (fun x : H ↦ ((c * ‖x‖ ^ p : ℝ) : EReal)) (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hconv : ConvexFun fun x : H ↦ ((c * ‖x‖ ^ p : ℝ) : EReal) := by
    refine convexFun_coe_iff.2 (ConvexOn.smul hc.le (ConvexOn.comp
      ((convexOn_rpow hp).subset ?_ ?_) (convexOn_norm convex_univ) ?_))
    · rintro _ ⟨x, -, rfl⟩
      exact norm_nonneg x
    · refine (Real.convex_iff_isPreconnected).2 ((convex_univ.isPreconnected).image _
        continuous_norm.continuousOn)
    · rintro _ ⟨x, -, rfl⟩ _ - hxy
      exact Real.rpow_le_rpow (norm_nonneg x) hxy hp0.le
  refine (hasKLExponent_iff (by rw [sub_nonneg, div_le_one hp0]; exact hp)).2 fun x hx ↦ ?_
  rw [hconv.isCriticalPoint_iff, hasSubgradientAt_coe_iff] at hx
  have h0 := hx 0
  simp only [inner_zero_right, add_zero, norm_zero, Real.zero_rpow hp0.ne', mul_zero] at h0
  obtain rfl : x = 0 := by
    by_contra hne
    have := Real.rpow_pos_of_pos (norm_pos_iff.2 hne) p
    exact absurd h0 (not_le.2 (by positivity))
  exact ⟨_, hconv.hasKLExponentAtWith_of_growth (r := 0) (by simp [Real.zero_rpow hp0.ne']) hc hp0
    (Eventually.of_forall fun y ↦ by simp)⟩

/-- The norm `‖·‖` has the Kurdyka–Łojasiewicz exponent `0`. -/
theorem hasKLExponent_norm : HasKLExponent (fun x : H ↦ ((‖x‖ : ℝ) : EReal)) 0 := by
  simpa using hasKLExponent_const_mul_norm_rpow (H := H) one_pos le_rfl

/-- `‖·‖² / 2` has the Kurdyka–Łojasiewicz exponent `1 / 2`. -/
theorem hasKLExponent_norm_sq :
    HasKLExponent (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) (1 / 2) := by
  have h := hasKLExponent_const_mul_norm_rpow (H := H) (c := 1 / 2) (p := 2) (by norm_num)
    one_le_two
  simp only [Real.rpow_two, one_div_mul_eq_div] at h
  convert h using 1
  norm_num

/-- The norm `‖·‖` is a KL function, with the Łojasiewicz exponent `0` at its minimizer `0`. -/
theorem isKLFunction_norm : IsKLFunction fun x : H ↦ ((‖x‖ : ℝ) : EReal) :=
  hasKLExponent_norm.isKLFunction le_rfl one_pos

/-- `‖·‖² / 2` is a KL function, with the Łojasiewicz exponent `1 / 2` at its minimizer `0`. -/
theorem isKLFunction_norm_sq : IsKLFunction fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) :=
  hasKLExponent_norm_sq.isKLFunction (by norm_num) (by norm_num)

end ConvexAnalysis
