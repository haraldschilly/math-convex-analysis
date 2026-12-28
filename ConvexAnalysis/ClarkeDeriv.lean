/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Order.Rolle

/-!
# Clarke's generalized directional derivative

For a function `f : E → ℝ` on a real normed space, Clarke's generalized directional derivative is
`f°(x; v) = limsup_{y → x, t → 0⁺} (f (y + t • v) - f y) / t`.
For `f` Lipschitz near `x` it is finite, positively homogeneous and subadditive in `v`, hence a
convex function of `v`, and Lipschitz with the constant of `f`. This file proves its calculus:
scaling, the sum and chain rules as inequalities, the strictly differentiable and convex cases,
upper semicontinuity in `x`, and Lebourg's mean value theorem in terms of `f°`. Only a normed
space is needed; Clarke's generalized gradient, built from `f°`, is in `ClarkeBanach.lean` (in
the dual space) and in `Clarke.lean` (in a real inner product space).

## Main definitions

* `ConvexAnalysis.clarkeDeriv f x v`: Clarke's generalized directional derivative `f°(x; v)`,
  with values in `EReal`.

## Main statements

* `ConvexAnalysis.clarkeDeriv_le`, `ConvexAnalysis.neg_le_clarkeDeriv`,
  `ConvexAnalysis.coe_toReal_clarkeDeriv`: `|f°(x; v)| ≤ K ‖v‖` for `f` Lipschitz with constant
  `K` near `x`, so `f°(x; v)` is a real number.
* `ConvexAnalysis.clarkeDeriv_smul`, `ConvexAnalysis.clarkeDeriv_add_le_add`: positive
  homogeneity and subadditivity; `ConvexAnalysis.convexFun_clarkeDeriv`: `f°(x; ·)` is convex;
  `ConvexAnalysis.lipschitzWith_toReal_clarkeDeriv`: it is Lipschitz with constant `K`.
* `ConvexAnalysis.clarkeDeriv_neg`, `ConvexAnalysis.clarkeDeriv_const_smul`:
  `(-f)°(x; v) = f°(x; -v)` and `(c f)°(x; v) = c f°(x; v)` for `c ≥ 0`.
* `ConvexAnalysis.clarkeDeriv_nonneg_of_isLocalMin`: Fermat's rule, `f°(x; v) ≥ 0` at a local
  minimum.
* `ConvexAnalysis.clarkeDeriv_add_le`, `ConvexAnalysis.clarkeDeriv_add_of_hasStrictFDerivAt`: the
  sum rule `(f + g)°(x; v) ≤ f°(x; v) + g°(x; v)`, with equality if `g` is strictly
  differentiable.
* `ConvexAnalysis.le_clarkeDeriv_of_hasFDerivAt`,
  `ConvexAnalysis.clarkeDeriv_eq_of_hasStrictFDerivAt`: `f' v ≤ f°(x; v)` for a Fréchet
  derivative `f'`, with equality for a strict one.
* `ConvexAnalysis.clarkeDeriv_comp_le_of_hasStrictFDerivAt`,
  `ConvexAnalysis.clarkeDeriv_comp_eq_of_surjective`: the chain rule
  `(f ∘ G)°(x; v) ≤ f°(G x; G' v)` for a strictly differentiable `G`, with equality if `G'` is
  surjective (Banach spaces); `ConvexAnalysis.clarkeDeriv_comp_continuousLinearMap_le`: the
  linear case, with no hypothesis.
* `ConvexAnalysis.clarkeDeriv_le_sub_of_convexOn`,
  `ConvexAnalysis.tendsto_clarkeDeriv_of_convexOn`: for a convex `f` continuous at `x`,
  `f°(x; v) ≤ f (x + v) - f x`, and `f°(x; v)` is the one-sided directional derivative.
* `ConvexAnalysis.upperSemicontinuous_clarkeDeriv`: `y ↦ f°(y; v)` is upper semicontinuous, for
  every `f`.
* `ConvexAnalysis.exists_mem_openSegment_le_clarkeDeriv`: **Lebourg's mean value theorem** in
  terms of `f°`.

## Implementation notes

`f°(x; v)` is the upper limit in `EReal` along the filter `𝓝 x ×ˢ 𝓝[>] 0`, so it is defined for
every `f`, with no junk value: an upper limit in `ℝ` would take a junk value for unbounded
quotients.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Chapter 2.
* [F. H. Clarke, *Nonsmooth analysis and optimization*][Clarke1980], Proceedings of the
  International Congress of Mathematicians (Helsinki, 1978), Acad. Sci. Fennica, 1980, 847–853,
  Section 2 (the definition of `f°(x; v)`).
* [G. Lebourg, *Valeur moyenne pour gradient généralisé*][Lebourg1975], C. R. Acad. Sci. Paris Sér.
  A 281 (1975), 795–797.

## Tags

Clarke generalized directional derivative, locally Lipschitz function, nonsmooth analysis,
Lebourg's mean value theorem, chain rule
-/

@[expose] public section

open Set Filter Topology Function
open scoped NNReal

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Clarke's generalized directional derivative** `f°(x; v)`: the upper limit of the difference
quotients `(f (y + t • v) - f y) / t` as `y → x` and `t → 0⁺` [Clarke, Chapter 2][Clarke],
[Clarke1980, Section 2][Clarke1980]. Clarke defines it for `f` locally Lipschitz; here it is
defined for every `f`, with values in `EReal`, and for `f` Lipschitz near `x` it is finite
(`coe_toReal_clarkeDeriv`). -/
noncomputable def clarkeDeriv (f : E → ℝ) (x v : E) : EReal :=
  limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal)) (𝓝 x ×ˢ 𝓝[>] 0)

/-- The difference quotient in Clarke's directional derivative. -/
private noncomputable def dq (f : E → ℝ) (v : E) (p : E × ℝ) : EReal :=
  (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal)

private theorem clarkeDeriv_eq_limsup_dq (f : E → ℝ) (x v : E) :
    clarkeDeriv f x v = limsup (dq f v) (𝓝 x ×ˢ 𝓝[>] 0) :=
  rfl

variable {f g : E → ℝ} {x v w : E} {K : ℝ≥0} {U : Set E}

/-! ### The filter `(y, t) → (x, 0⁺)` -/

omit [NormedSpace ℝ E] in
/-- The filter `(y, t) → (x, 0⁺)` of Clarke's directional derivative is finer than `𝓝 (x, 0)`. -/
theorem prod_nhdsGT_le_nhds (x : E) : 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (x, 0) := by
  rw [nhds_prod_eq]
  exact prod_mono le_rfl nhdsWithin_le_nhds

/-- As `(y, t) → (x, 0⁺)`, the points `y + t • v` of the difference quotients tend to `x`. -/
theorem tendsto_add_smul (x v : E) :
    Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hc : Continuous fun p : E × ℝ ↦ p.1 + p.2 • v := by fun_prop
  simpa using (hc.tendsto (x, 0)).mono_left (prod_nhdsGT_le_nhds x)

private theorem tendsto_shift (x w : E) :
    Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • w, p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
  (tendsto_add_smul x w).prodMk tendsto_snd

omit [NormedSpace ℝ E] in
private theorem tendsto_scale (x : E) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : E × ℝ ↦ (p.1, c * p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
  have h : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) := fun _ hs ↦
    eventually_nhdsGT_zero_mul_left hc hs
  exact tendsto_fst.prodMk (h.comp tendsto_snd)

private theorem map_shift (x w : E) :
    map (fun p : E × ℝ ↦ (p.1 + p.2 • w, p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) = 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) :=
  map_eq_of_inverse _ (funext fun p ↦ by simp) (tendsto_shift x w) (tendsto_shift x (-w))

omit [NormedSpace ℝ E] in
private theorem map_scale (x : E) {c : ℝ} (hc : 0 < c) :
    map (fun p : E × ℝ ↦ (p.1, c * p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) = 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) :=
  map_eq_of_inverse _ (funext fun p ↦ by simp [hc.ne']) (tendsto_scale x hc)
    (tendsto_scale x (inv_pos.2 hc))

/-- Near `(x, 0⁺)` the difference quotients of a function Lipschitz near `x` are bounded by
`K ‖v‖`. -/
private theorem eventually_abs_le (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), |(f (p.1 + p.2 • v) - f p.1) / p.2| ≤ K * ‖v‖ := by
  filter_upwards [tendsto_fst.eventually hU, (tendsto_add_smul x v).eventually hU,
    tendsto_snd.eventually self_mem_nhdsWithin] with p h1 h2 h3
  have h3' : 0 < p.2 := h3
  have h := hf.dist_le_mul _ h2 _ h1
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg h3'.le] at h
  rw [abs_div, abs_of_pos h3', div_le_iff₀ h3']
  exact h.trans_eq (by ring)

/-! ### Basic properties of `f°` -/

/-- `f°(x; 0) = 0`. -/
@[simp]
theorem clarkeDeriv_zero (f : E → ℝ) (x : E) : clarkeDeriv f x 0 = 0 := by
  simp [clarkeDeriv]

/-- The directional derivative of a constant function is `0`. -/
@[simp]
theorem clarkeDeriv_const (c : ℝ) (x v : E) : clarkeDeriv (fun _ ↦ c) x v = 0 := by
  simp [clarkeDeriv]

/-- The upper bound `f°(x; v) ≤ K ‖v‖` for `f` Lipschitz with constant `K` near `x`. -/
theorem clarkeDeriv_le (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    clarkeDeriv f x v ≤ ((K * ‖v‖ : ℝ) : EReal) :=
  limsup_le_of_le (h := (eventually_abs_le hU hf v).mono fun _ hp ↦
    EReal.coe_le_coe_iff.2 (abs_le.1 hp).2)

/-- The lower bound `-(K ‖v‖) ≤ f°(x; v)` for `f` Lipschitz with constant `K` near `x`. -/
theorem neg_le_clarkeDeriv (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    ((-(K * ‖v‖) : ℝ) : EReal) ≤ clarkeDeriv f x v :=
  le_limsup_of_frequently_le ((eventually_abs_le hU hf v).mono fun _ hp ↦
    EReal.coe_le_coe_iff.2 (abs_le.1 hp).1).frequently

/-- For `f` Lipschitz near `x`, `f°(x; v) ≠ ⊤`. -/
theorem clarkeDeriv_ne_top (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    clarkeDeriv f x v ≠ ⊤ :=
  ((clarkeDeriv_le hU hf v).trans_lt (EReal.coe_lt_top _)).ne

/-- For `f` Lipschitz near `x`, `f°(x; v) ≠ ⊥`. -/
theorem clarkeDeriv_ne_bot (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    clarkeDeriv f x v ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (neg_le_clarkeDeriv hU hf v)).ne'

/-- For `f` Lipschitz near `x`, `f°(x; v)` is a real number
([Clarke1980, Section 2][Clarke1980]). -/
theorem coe_toReal_clarkeDeriv (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    ((clarkeDeriv f x v).toReal : EReal) = clarkeDeriv f x v :=
  EReal.coe_toReal (clarkeDeriv_ne_top hU hf v) (clarkeDeriv_ne_bot hU hf v)

/-- For `f` Lipschitz with constant `K` near `x`, `|f°(x; v)| ≤ K ‖v‖`. -/
theorem abs_toReal_clarkeDeriv_le (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    |(clarkeDeriv f x v).toReal| ≤ K * ‖v‖ := by
  have h1 := clarkeDeriv_le hU hf v
  have h2 := neg_le_clarkeDeriv hU hf v
  rw [← coe_toReal_clarkeDeriv hU hf v, EReal.coe_le_coe_iff] at h1 h2
  exact abs_le.2 ⟨h2, h1⟩

/-- **Positive homogeneity**: `f°(x; c • v) = c f°(x; v)` for `c ≥ 0`
([Clarke1980, Section 2][Clarke1980]). No hypothesis on `f` is needed. -/
theorem clarkeDeriv_smul (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 ≤ c) :
    clarkeDeriv f x (c • v) = c * clarkeDeriv f x v := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have key : dq f (c • v) = (fun p ↦ mulOrderIso hc (dq f v p)) ∘ fun p ↦ (p.1, c * p.2) := by
    funext p
    simp only [dq, comp_apply, mulOrderIso_apply, ← EReal.coe_mul, smul_smul, mul_comm p.2 c]
    rcases eq_or_ne p.2 0 with h | h
    · simp [h]
    · congr 1
      field_simp
  rw [clarkeDeriv_eq_limsup_dq, key, limsup_comp, map_scale x hc,
    ← (mulOrderIso hc).limsup_apply]
  rfl

/-- `(-f)°(x; v) = f°(x; -v)`. No hypothesis on `f` is needed. -/
theorem clarkeDeriv_neg (f : E → ℝ) (x v : E) : clarkeDeriv (-f) x v = clarkeDeriv f x (-v) := by
  have key : dq (-f) v = dq f (-v) ∘ fun p ↦ (p.1 + p.2 • v, p.2) := by
    funext p
    simp only [dq, comp_apply, Pi.neg_apply, smul_neg, add_neg_cancel_right]
    congr 1
    ring
  rw [clarkeDeriv_eq_limsup_dq, key, limsup_comp, map_shift]
  rfl

/-- **Subadditivity**: `f°(x; v + w) ≤ f°(x; v) + f°(x; w)` for `f` Lipschitz near `x`
([Clarke1980, Section 2][Clarke1980]). -/
theorem clarkeDeriv_add_le_add (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v w : E) :
    clarkeDeriv f x (v + w) ≤ clarkeDeriv f x v + clarkeDeriv f x w := by
  have key : dq f (v + w) = (dq f v ∘ fun p ↦ (p.1 + p.2 • w, p.2)) + dq f w := by
    funext p
    simp only [dq, comp_apply, Pi.add_apply, ← EReal.coe_add]
    congr 1
    rw [smul_add, ← add_assoc, add_right_comm, ← add_div, sub_add_sub_cancel]
  have htop : limsup (dq f w) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ≠ ⊤ := clarkeDeriv_ne_top hU hf w
  have hbot : limsup (dq f w) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ≠ ⊥ := clarkeDeriv_ne_bot hU hf w
  have hv : limsup (dq f v ∘ fun p ↦ (p.1 + p.2 • w, p.2)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) =
      clarkeDeriv f x v := by
    rw [limsup_comp, map_shift]
    rfl
  rw [clarkeDeriv_eq_limsup_dq f x (v + w), key, ← hv, clarkeDeriv_eq_limsup_dq f x w]
  exact EReal.limsup_add_le (.inr htop) (.inr hbot)

/-- `v ↦ f°(x; v)` is the real valued function `v ↦ (f°(x; v)).toReal`, for `f` Lipschitz near
`x`. -/
theorem clarkeDeriv_eq_coe_toReal (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    clarkeDeriv f x = fun v ↦ (((clarkeDeriv f x v).toReal : ℝ) : EReal) :=
  funext fun v ↦ (coe_toReal_clarkeDeriv hU hf v).symm

/-- For `f` Lipschitz near `x`, `v ↦ f°(x; v)` is convex: it is positively homogeneous and
subadditive [Clarke, Chapter 2][Clarke], [Clarke1980, Section 2][Clarke1980]. -/
theorem convexFun_clarkeDeriv (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    ConvexFun (clarkeDeriv f x) := by
  rw [clarkeDeriv_eq_coe_toReal hU hf, convexFun_coe_iff]
  refine ⟨convex_univ, fun v _ w _ a b ha hb _ ↦ ?_⟩
  have h := clarkeDeriv_add_le_add hU hf (a • v) (b • w)
  rw [clarkeDeriv_smul f x v ha, clarkeDeriv_smul f x w hb, ← coe_toReal_clarkeDeriv hU hf v,
    ← coe_toReal_clarkeDeriv hU hf w, ← coe_toReal_clarkeDeriv hU hf (a • v + b • w),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  simpa only [smul_eq_mul] using h

/-- `f°(x; v) ≤ f°(x; w) + K ‖v - w‖` for `f` Lipschitz with constant `K` near `x`. -/
theorem clarkeDeriv_le_add (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v w : E) :
    clarkeDeriv f x v ≤ clarkeDeriv f x w + ((K * ‖v - w‖ : ℝ) : EReal) :=
  calc clarkeDeriv f x v = clarkeDeriv f x (w + (v - w)) := by rw [add_sub_cancel]
    _ ≤ clarkeDeriv f x w + clarkeDeriv f x (v - w) := clarkeDeriv_add_le_add hU hf _ _
    _ ≤ _ := add_le_add le_rfl (clarkeDeriv_le hU hf _)

/-- For `f` Lipschitz with constant `K` near `x`, `v ↦ f°(x; v)` is Lipschitz with constant
`K`. -/
theorem lipschitzWith_toReal_clarkeDeriv (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    LipschitzWith K fun v ↦ (clarkeDeriv f x v).toReal := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  have h1 := clarkeDeriv_le_add hU hf v w
  have h2 := clarkeDeriv_le_add hU hf w v
  rw [← coe_toReal_clarkeDeriv hU hf v, ← coe_toReal_clarkeDeriv hU hf w, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h1 h2
  rw [norm_sub_rev] at h2
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  constructor <;> linarith

/-- For `f` Lipschitz near `x`, `v ↦ f°(x; v)` is continuous. -/
theorem continuous_clarkeDeriv (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    Continuous (clarkeDeriv f x) := by
  rw [clarkeDeriv_eq_coe_toReal hU hf]
  exact continuous_coe_real_ereal.comp (lipschitzWith_toReal_clarkeDeriv hU hf).continuous

/-- `f°(x; v)` depends only on the values of `f` near `x`. -/
theorem clarkeDeriv_congr (h : f =ᶠ[𝓝 x] g) (v : E) : clarkeDeriv f x v = clarkeDeriv g x v := by
  refine limsup_congr ?_
  filter_upwards [(tendsto_add_smul x v).eventually h, tendsto_fst.eventually h] with p h1 h2
  rw [h1, h2]

/-- The upper Dini derivative `limsup_{t → 0⁺} (f (x + t • v) - f x) / t` is at most
`f°(x; v)`. -/
theorem limsup_le_clarkeDeriv (f : E → ℝ) (x v : E) :
    limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0) ≤
      clarkeDeriv f x v :=
  (tendsto_const_nhds.prodMk tendsto_id : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] 0)
    (𝓝 x ×ˢ 𝓝[>] 0)).limsup_comp_le_limsup (u := dq f v)

/-- At a local minimum, `f°(x; v) ≥ 0` for every `v`. -/
theorem clarkeDeriv_nonneg_of_isLocalMin (h : IsLocalMin f x) (v : E) : 0 ≤ clarkeDeriv f x v := by
  refine le_trans ?_ (limsup_le_clarkeDeriv f x v)
  refine le_limsup_of_frequently_le (Eventually.frequently ?_)
  have hline : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
    (tendsto_add_smul x v).comp (tendsto_const_nhds.prodMk tendsto_id)
  filter_upwards [hline.eventually h, self_mem_nhdsWithin] with t ht ht0
  exact EReal.coe_nonneg.2 (div_nonneg (sub_nonneg.2 ht) (le_of_lt ht0))

/-- `(c f)°(x; v) = c f°(x; v)` for `c ≥ 0`. No hypothesis on `f` is needed; for `c = 0` both
sides are `0`, since `0 * ⊤ = 0 * ⊥ = 0` in `EReal`. -/
theorem clarkeDeriv_const_smul (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 ≤ c) :
    clarkeDeriv (c • f) x v = c * clarkeDeriv f x v := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul, Pi.zero_def, clarkeDeriv_const, EReal.coe_zero, zero_mul]
  have key : dq (c • f) v = fun p ↦ mulOrderIso hc (dq f v p) := by
    funext p
    simp only [dq, Pi.smul_apply, smul_eq_mul, mulOrderIso_apply, ← EReal.coe_mul]
    congr 1
    ring
  rw [clarkeDeriv_eq_limsup_dq, key, ← (mulOrderIso hc).limsup_apply]
  rfl

/-- `(f + g)°(x; v) ≤ f°(x; v) + g°(x; v)` if `g` is Lipschitz near `x`; nothing is assumed on
`f`. -/
theorem clarkeDeriv_add_le (hU : U ∈ 𝓝 x) (hg : LipschitzOnWith K g U) (v : E) :
    clarkeDeriv (f + g) x v ≤ clarkeDeriv f x v + clarkeDeriv g x v := by
  have key : dq (f + g) v = dq f v + dq g v := by
    funext p
    simp only [dq, Pi.add_apply, ← EReal.coe_add]
    congr 1
    ring
  rw [clarkeDeriv_eq_limsup_dq, key]
  exact EReal.limsup_add_le (.inr (clarkeDeriv_ne_top hU hg v)) (.inr (clarkeDeriv_ne_bot hU hg v))

/-- A Fréchet derivative is below Clarke's directional derivative (no Lipschitz hypothesis). -/
theorem le_clarkeDeriv_of_hasFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (v : E) : ((f' v : ℝ) : EReal) ≤ clarkeDeriv f x v := by
  have h' : Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((f' v : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((hf.hasLineDerivAt v).tendsto_slope_zero_right.congr fun t ↦ by
        rw [smul_eq_mul, div_eq_inv_mul])
  exact h'.limsup_eq.ge.trans (limsup_le_clarkeDeriv f x v)

/-- For `G` strictly differentiable at `x` and `f` Lipschitz near `G x`, replacing
`f (G (y + t • v))` by `f (G y + t • G' v)` in the difference quotients of `f ∘ G` changes them by
a term that tends to `0` as `(y, t) → (x, 0⁺)`. -/
theorem tendsto_comp_sub_div_of_hasStrictFDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : F → ℝ} {G : E → F} {G' : E →L[ℝ] F} {x : E}
    (hG : HasStrictFDerivAt G G' x) {U : Set F} {K : ℝ≥0} (hU : U ∈ 𝓝 (G x))
    (hf : LipschitzOnWith K f U) (v : E) :
    Tendsto (fun p : E × ℝ ↦ (f (G (p.1 + p.2 • v)) - f (G p.1 + p.2 • G' v)) / p.2)
      (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 0) := by
  have hy : Tendsto (fun p : E × ℝ ↦ p.1) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x) := tendsto_fst
  have ht0 : Tendsto (fun p : E × ℝ ↦ p.2) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, 0 < p.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have hyt : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x) :=
    tendsto_add_smul x v
  have hGc := hG.continuousAt
  have h1 : Tendsto (fun p : E × ℝ ↦ G (p.1 + p.2 • v)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (G x)) :=
    hGc.tendsto.comp hyt
  have h2 : Tendsto (fun p : E × ℝ ↦ G p.1 + p.2 • G' v) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (G x)) := by
    simpa using (hGc.tendsto.comp hy).add (ht0.smul_const (G' v))
  -- the remainder of the linearization is `o(t)`
  set r : E × ℝ → F := fun p ↦ G (p.1 + p.2 • v) - G p.1 - G' (p.2 • v) with hr
  have hφ : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (x, x)) :=
    hyt.prodMk_nhds hy
  have hr1 : r =o[𝓝 x ×ˢ 𝓝[>] 0] fun p ↦ (p.1 + p.2 • v) - p.1 := by
    have := hG.isLittleO.comp_tendsto hφ
    simpa [r, Function.comp_def] using this
  have hr2 : (fun p : E × ℝ ↦ p.1 + p.2 • v - p.1) =O[𝓝 x ×ˢ 𝓝[>] 0] fun p ↦ p.2 :=
    Asymptotics.IsBigO.of_bound ‖v‖ (Eventually.of_forall fun p ↦ by simp [norm_smul, mul_comm])
  have hr3 : Tendsto (fun p ↦ ‖r p‖ / p.2) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 0) :=
    (hr1.trans_isBigO hr2).norm_left.tendsto_div_nhds_zero
  have hK : Tendsto (fun p ↦ (K : ℝ) * (‖r p‖ / p.2)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 0) := by
    simpa using hr3.const_mul (K : ℝ)
  refine squeeze_zero_norm' ?_ hK
  filter_upwards [h1.eventually hU, h2.eventually hU, hpos] with p hp1 hp2 hp
  have h := hf.dist_le_mul _ hp1 _ hp2
  have e : dist (G (p.1 + p.2 • v)) (G p.1 + p.2 • G' v) = ‖r p‖ := by
    rw [dist_eq_norm, hr]
    simp only [map_smul, sub_sub]
  rw [Real.dist_eq, e] at h
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, mul_div_assoc']
  exact (div_le_div_iff_of_pos_right hp).2 h

/-- Adding a real function that tends to `0` does not change an upper limit in `EReal`. -/
private theorem limsup_add_coe_eq {α : Type*} {l : Filter α} [l.NeBot] (u : α → EReal)
    {b : α → ℝ} (hb : Tendsto b l (𝓝 0)) :
    limsup (fun a ↦ u a + ((b a : ℝ) : EReal)) l = limsup u l := by
  have h0 : ∀ {c : α → ℝ}, Tendsto c l (𝓝 0) → limsup (fun a ↦ ((c a : ℝ) : EReal)) l = 0 :=
    fun hc ↦ by
      have h := ((continuous_coe_real_ereal.tendsto _).comp hc).limsup_eq
      rw [EReal.coe_zero] at h
      exact h
  have hb' : Tendsto (fun a ↦ -b a) l (𝓝 0) := by simpa using hb.neg
  refine le_antisymm ?_ ?_
  · calc _ ≤ limsup u l + limsup (fun a ↦ ((b a : ℝ) : EReal)) l :=
          EReal.limsup_add_le (.inr (by rw [h0 hb]; simp)) (.inr (by rw [h0 hb]; simp))
      _ = limsup u l := by rw [h0 hb, add_zero]
  · calc limsup u l = limsup (fun a ↦ (u a + ((b a : ℝ) : EReal)) + ((-b a : ℝ) : EReal)) l := by
          congr 1
          funext a
          rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
      _ ≤ limsup (fun a ↦ u a + ((b a : ℝ) : EReal)) l +
            limsup (fun a ↦ ((-b a : ℝ) : EReal)) l :=
          EReal.limsup_add_le (.inr (by rw [h0 hb']; simp)) (.inr (by rw [h0 hb']; simp))
      _ = _ := by rw [h0 hb', add_zero]

/-- `(f ∘ G)°(x; v)` is the upper limit of `(f (G y + t • G' v) - f (G y)) / t` as
`(y, t) → (x, 0⁺)`, for `G` strictly differentiable at `x` and `f` Lipschitz near `G x`. -/
theorem clarkeDeriv_comp_eq_limsup_of_hasStrictFDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : F → ℝ} {G : E → F} {G' : E →L[ℝ] F} {x : E}
    (hG : HasStrictFDerivAt G G' x) {U : Set F} {K : ℝ≥0} (hU : U ∈ 𝓝 (G x))
    (hf : LipschitzOnWith K f U) (v : E) :
    clarkeDeriv (f ∘ G) x v = limsup (fun p : E × ℝ ↦
      (((f (G p.1 + p.2 • G' v) - f (G p.1)) / p.2 : ℝ) : EReal)) (𝓝 x ×ˢ 𝓝[>] 0) := by
  rw [← limsup_add_coe_eq _ (tendsto_comp_sub_div_of_hasStrictFDerivAt hG hU hf v)]
  unfold clarkeDeriv
  congr 1
  funext p
  rw [← EReal.coe_add, comp_apply, comp_apply]
  congr 1
  ring

/-- `(f ∘ G)°(x; v) ≤ f°(G x; G' v)` for `G` strictly differentiable at `x` and `f` Lipschitz
near `G x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeDeriv_comp_le_of_hasStrictFDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : F → ℝ} {G : E → F} {G' : E →L[ℝ] F} {x : E}
    (hG : HasStrictFDerivAt G G' x) {U : Set F} {K : ℝ≥0} (hU : U ∈ 𝓝 (G x))
    (hf : LipschitzOnWith K f U) (v : E) :
    clarkeDeriv (f ∘ G) x v ≤ clarkeDeriv f (G x) (G' v) := by
  rw [clarkeDeriv_comp_eq_limsup_of_hasStrictFDerivAt hG hU hf v]
  have ht : Tendsto (fun p : E × ℝ ↦ (G p.1, p.2)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (G x) ×ˢ 𝓝[>] 0) :=
    (hG.continuousAt.tendsto.comp tendsto_fst).prodMk tendsto_snd
  exact ht.limsup_comp_le_limsup
    (u := fun q : F × ℝ ↦ (((f (q.1 + q.2 • G' v) - f q.1) / q.2 : ℝ) : EReal))

/-- **Chain rule with equality** for a strictly differentiable `G` with surjective derivative
[Clarke, Chapter 2][Clarke]: `(f ∘ G)°(x; v) = f°(G x; G' v)` for `f` Lipschitz near `G x`, in
Banach spaces. Here `G` maps the neighbourhoods of `x` onto neighbourhoods of `G x`
(`HasStrictFDerivAt.map_nhds_eq_of_surj`), so the points `G y` exhaust a neighbourhood of `G x`. -/
theorem clarkeDeriv_comp_eq_of_surjective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] {f : F → ℝ} {G : E → F} {G' : E →L[ℝ] F} {x : E}
    (hG : HasStrictFDerivAt G G' x) (hG' : Surjective G') {U : Set F} {K : ℝ≥0}
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith K f U) (v : E) :
    clarkeDeriv (f ∘ G) x v = clarkeDeriv f (G x) (G' v) := by
  have hmap : map (fun p : E × ℝ ↦ (G p.1, p.2)) (𝓝 x ×ˢ 𝓝[>] 0) = 𝓝 (G x) ×ˢ 𝓝[>] 0 := by
    rw [← HasStrictFDerivAt.map_nhds_eq_of_surj hG (LinearMap.range_eq_top.2 hG'),
      ← map_id (f := 𝓝[>] (0 : ℝ)), prod_map_map_eq]
    rfl
  rw [clarkeDeriv_comp_eq_limsup_of_hasStrictFDerivAt hG hU hf v, clarkeDeriv, ← hmap,
    ← limsup_comp]
  rfl

/-- The directional derivative of the identity of `ℝ`. -/
private theorem clarkeDeriv_id (y w : ℝ) : clarkeDeriv id y w = w := by
  refine (tendsto_const_nhds.congr' ?_).limsup_eq
  filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p (hp : 0 < p.2)
  simp [hp.ne']

/-- For a strictly differentiable `f`, `f°(x; v) = f' v` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeDeriv_eq_of_hasStrictFDerivAt {f' : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' x)
    (v : E) : clarkeDeriv f x v = f' v :=
  le_antisymm ((clarkeDeriv_comp_le_of_hasStrictFDerivAt (f := id) hf univ_mem
    LipschitzWith.id.lipschitzOnWith v).trans_eq (clarkeDeriv_id _ _))
    (le_clarkeDeriv_of_hasFDerivAt hf.hasFDerivAt v)

/-- `(f + g)°(x; v) = f°(x; v) + g' v` for `g` strictly differentiable at `x`; nothing is assumed
on `f`. -/
theorem clarkeDeriv_add_of_hasStrictFDerivAt {g' : E →L[ℝ] ℝ} (hg : HasStrictFDerivAt g g' x)
    (v : E) : clarkeDeriv (f + g) x v = clarkeDeriv f x v + g' v := by
  obtain ⟨K, U, hU, hgL⟩ := hg.exists_lipschitzOnWith
  refine le_antisymm ((clarkeDeriv_add_le hU hgL v).trans_eq (by
    rw [clarkeDeriv_eq_of_hasStrictFDerivAt hg v])) ?_
  -- `f = (f + g) + (-g)`
  have hng : HasStrictFDerivAt (-g) (-g') x := hg.neg
  obtain ⟨K', U', hU', hngL⟩ := hng.exists_lipschitzOnWith
  have h := clarkeDeriv_add_le (f := f + g) hU' hngL v
  rw [show f + g + -g = f by ext; simp, clarkeDeriv_eq_of_hasStrictFDerivAt hng v,
    neg_apply] at h
  calc clarkeDeriv f x v + g' v ≤ clarkeDeriv (f + g) x v + ((-g' v : ℝ) : EReal) + g' v :=
        add_le_add h le_rfl
    _ = clarkeDeriv (f + g) x v := by
      rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]

/-- A function that is convex on a neighborhood of `x` and continuous at `x` is Lipschitz near `x`.
In finite dimension Mathlib has `ConvexOn.locallyLipschitz`, without the continuity. -/
theorem ConvexOn.exists_lipschitzOnWith {s : Set E} (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x)
    (hfc : ContinuousAt f x) : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U := by
  have hx : x ∈ interior s := mem_interior_iff_mem_nhds.2 hs
  have htfae := ((hf.subset interior_subset hf.1.interior).continuousOn_tfae isOpen_interior
    ⟨x, hx⟩).out 3 1
  have hloc : LocallyLipschitzOn (interior s) f := htfae.1 ⟨x, hx, hfc⟩
  simpa only [isOpen_interior.nhdsWithin_eq hx] using hloc hx

/-- For a convex `f : E → ℝ` continuous at `x`, `f°(x; v) ≤ f (x + v) - f x`: by convexity the
difference quotients `(f (y + t • v) - f y) / t` are at most `f (y + v) - f y` for `t ≤ 1`, and
`f` is continuous. -/
theorem clarkeDeriv_le_sub_of_convexOn (hf : ConvexOn ℝ univ f) (hfc : ContinuousAt f x) (v : E) :
    clarkeDeriv f x v ≤ ((f (x + v) - f x : ℝ) : EReal) := by
  have htfae := (hf.continuousOn_tfae isOpen_univ univ_nonempty).out 3 2
  have hcont : Continuous f := continuousOn_univ.1 (htfae.1 ⟨x, mem_univ x, hfc⟩)
  have hmono : ∀ y (t : ℝ), 0 < t → t ≤ 1 → (f (y + t • v) - f y) / t ≤ f (y + v) - f y := by
    intro y t ht ht1
    have h := hf.2 (mem_univ y) (mem_univ (y + v)) (sub_nonneg.2 ht1) ht.le (sub_add_cancel 1 t)
    have e : (1 - t) • y + t • (y + v) = y + t • v := by
      rw [smul_add, sub_smul, one_smul]
      abel
    rw [e, smul_eq_mul, smul_eq_mul] at h
    rw [div_le_iff₀ ht]
    linarith
  have hlim : Tendsto (fun p : E × ℝ ↦ f (p.1 + v) - f p.1) (𝓝 x ×ˢ 𝓝[>] 0)
      (𝓝 (f (x + v) - f x)) := by
    have : Continuous fun y ↦ f (y + v) - f y := by fun_prop
    exact (this.tendsto x).comp tendsto_fst
  calc clarkeDeriv f x v
      ≤ limsup (fun p : E × ℝ ↦ ((f (p.1 + v) - f p.1 : ℝ) : EReal)) (𝓝 x ×ˢ 𝓝[>] 0) := by
        refine limsup_le_limsup ?_
        filter_upwards [tendsto_snd.eventually (Ioc_mem_nhdsGT one_pos)] with p hp
        exact EReal.coe_le_coe_iff.2 (hmono p.1 p.2 hp.1 hp.2)
    _ = _ := ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq

/-- **Lebourg's mean value theorem** in terms of `f°` ([Lebourg][Lebourg1975];
[Clarke, Chapter 2][Clarke]): if `f` is Lipschitz near every point of the segment `[x, y]`, then at
some point `z` of the open segment `f y - f x ≤ f°(z; y - x)` and `f x - f y ≤ f°(z; x - y)`. The
proof applies Fermat's rule to `t ↦ f (x + t • (y - x)) + t (f x - f y)` at an extremum in `(0, 1)`,
and the chain rule along the line. -/
theorem exists_mem_openSegment_le_clarkeDeriv {x y : E}
    (hf : ∀ z ∈ segment ℝ x y, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K f U) :
    ∃ z ∈ openSegment ℝ x y, ((f y - f x : ℝ) : EReal) ≤ clarkeDeriv f z (y - x) ∧
      ((f x - f y : ℝ) : EReal) ≤ clarkeDeriv f z (x - y) := by
  set φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x)) with hφ
  set ℓ : ℝ → ℝ := fun t ↦ t * (f x - f y) with hℓ
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ segment ℝ x y := fun t ht ↦ by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hcont : ContinuousOn (φ + ℓ) (Icc 0 1) := by
    intro t ht
    obtain ⟨K, U, hU, hL⟩ := hf _ (hseg t ht)
    have hfc : ContinuousAt f (x + t • (y - x)) := hL.continuousOn.continuousAt hU
    have hline : ContinuousAt (fun s : ℝ ↦ x + s • (y - x)) t := by fun_prop
    exact ((hfc.comp (f := fun s : ℝ ↦ x + s • (y - x)) hline).add
      (by fun_prop : ContinuousAt ℓ t)).continuousWithinAt
  have hends : (φ + ℓ) 0 = (φ + ℓ) 1 := by
    simp only [Pi.add_apply, hφ, hℓ, zero_smul, add_zero, zero_mul, one_smul, one_mul,
      add_sub_cancel]
  obtain ⟨t₀, ht₀, hext⟩ := exists_isLocalExtr_Ioo zero_lt_one hcont hends
  -- Fermat's rule at the extremum `t₀`
  have h0 : ∀ s : ℝ, 0 ≤ clarkeDeriv (φ + ℓ) t₀ s := by
    rcases hext with h | h
    · exact clarkeDeriv_nonneg_of_isLocalMin h
    · intro s
      have h' := clarkeDeriv_nonneg_of_isLocalMin (f := -(φ + ℓ)) h.neg (-s)
      rwa [clarkeDeriv_neg, neg_neg] at h'
  set z := x + t₀ • (y - x) with hz
  have hzmem : z ∈ openSegment ℝ x y := by
    rw [openSegment_eq_image']
    exact ⟨t₀, ht₀, rfl⟩
  obtain ⟨K, U, hU, hL⟩ := hf z (openSegment_subset_segment ℝ x y hzmem)
  have hℓd : HasStrictFDerivAt ℓ ((1 : ℝ →L[ℝ] ℝ).smulRight (1 * (f x - f y))) t₀ :=
    ((hasStrictDerivAt_id t₀).mul_const (f x - f y)).hasStrictFDerivAt
  -- `φ°(t₀; s) ≤ f°(z; s • (y - x))`: the chain rule along the line
  have hline : ∀ s : ℝ, clarkeDeriv φ t₀ s ≤ clarkeDeriv f z (s • (y - x)) := fun s ↦ by
    have hG := (((hasStrictDerivAt_id t₀).smul_const (y - x)).const_add x).hasStrictFDerivAt
    simpa [Function.comp_def] using clarkeDeriv_comp_le_of_hasStrictFDerivAt hG hU hL s
  -- `-(s (f x - f y)) ≤ f°(z; s • (y - x))`
  have hle : ∀ s : ℝ, ((-(s * (f x - f y)) : ℝ) : EReal) ≤ clarkeDeriv f z (s • (y - x)) := by
    intro s
    have h1 := h0 s
    rw [clarkeDeriv_add_of_hasStrictFDerivAt hℓd] at h1
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_mul,
      smul_eq_mul] at h1
    have h2 := (EReal.coe_sub _ _).trans_le (EReal.sub_le_of_le_add h1)
    rw [zero_sub] at h2
    exact h2.trans (hline s)
  refine ⟨z, hzmem, ?_, ?_⟩
  · have h := hle 1
    rwa [one_smul, one_mul, neg_sub] at h
  · have h := hle (-1)
    rwa [neg_one_smul, neg_sub, neg_one_mul, neg_neg] at h

/-! ### Semicontinuity, convex functions and linear maps -/

/-- `y ↦ f°(y; v)` is upper semicontinuous, for every `f` and `v` [Clarke, Chapter 2][Clarke]. -/
theorem upperSemicontinuous_clarkeDeriv (f : E → ℝ) (v : E) :
    UpperSemicontinuous fun y ↦ clarkeDeriv f y v := by
  intro x c hc
  obtain ⟨c', hc', hc'c⟩ := exists_between hc
  have h : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) < c' :=
    eventually_lt_of_limsup_lt hc'
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_prod_iff.1 h
  filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy
  refine lt_of_le_of_lt ?_ hc'c
  exact limsup_le_of_le (h := eventually_of_mem (prod_mem_prod hy hT) fun p hp ↦ (hUT hp).le)

/-- A convex function continuous at `x` is regular: the one-sided directional derivative exists
and equals `f°(x; v)` [Clarke, Chapter 2][Clarke]. -/
theorem tendsto_clarkeDeriv_of_convexOn {f : E → ℝ} {x : E} (hf : ConvexOn ℝ univ f)
    (hfc : ContinuousAt f x) (v : E) :
    Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (clarkeDeriv f x v)) := by
  have hup : ∀ t : ℝ, 0 < t →
      clarkeDeriv f x v ≤ (((f (x + t • v) - f x) / t : ℝ) : EReal) := by
    intro t ht
    have h := clarkeDeriv_le_sub_of_convexOn hf hfc (t • v)
    rw [clarkeDeriv_smul f x v ht.le] at h
    rw [← coe_mul_le_coe_mul_iff ht, ← EReal.coe_mul, mul_div_cancel₀ _ ht.ne']
    exact h
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_le_clarkeDeriv f x v)
  exact le_liminf_of_le (h := eventually_nhdsWithin_of_forall fun t ht ↦ hup t ht)

/-- Composition with a bounded linear map: `(f ∘ A)°(x; v) ≤ f°(A x; A v)`, no hypothesis. -/
theorem clarkeDeriv_comp_continuousLinearMap_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : F → ℝ) (A : E →L[ℝ] F) (x v : E) :
    clarkeDeriv (f ∘ A) x v ≤ clarkeDeriv f (A x) (A v) := by
  have ht : Tendsto (fun p : E × ℝ ↦ (A p.1, p.2)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (A x) ×ˢ 𝓝[>] 0) :=
    ((A.continuous.tendsto x).comp tendsto_fst).prodMk tendsto_snd
  have key : (fun p : E × ℝ ↦ ((((f ∘ A) (p.1 + p.2 • v) - (f ∘ A) p.1) / p.2 : ℝ) : EReal)) =
      (fun q : F × ℝ ↦ (((f (q.1 + q.2 • A v) - f q.1) / q.2 : ℝ) : EReal)) ∘
        fun p ↦ (A p.1, p.2) := by
    funext p
    simp
  unfold clarkeDeriv
  rw [key]
  exact ht.limsup_comp_le_limsup

end ConvexAnalysis
