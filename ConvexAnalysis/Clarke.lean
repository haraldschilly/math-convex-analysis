/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Conjugate
public import ConvexAnalysis.SumRule
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Clarke's generalized gradient

For a function `f : E → ℝ` that is Lipschitz near `x`, Clarke's generalized directional
derivative is
`f°(x; v) = limsup_{y → x, t → 0⁺} (f (y + t • v) - f y) / t`.
It is finite, positively homogeneous and subadditive in `v`, hence a convex function of `v`, and
Lipschitz with the constant of `f`. In a real inner product space `H`, Clarke's generalized gradient
`∂_C f x` is the set of `u` with `⟪v, u⟫ ≤ f°(x; v)` for all `v`: the subdifferential at `0` of the
convex function `f°(x; ·)`. So the convex theory of the library applies to it: `∂_C f x` is
convex, closed and bounded by the Lipschitz constant, and, in a complete space, nonempty, with
`f°(x; v)` the largest value of `⟪v, u⟫` over `u ∈ ∂_C f x` (the max formula).

## Main definitions

* `ConvexAnalysis.clarkeDeriv f x v`: Clarke's generalized directional derivative `f°(x; v)`,
  with values in `EReal`.
* `ConvexAnalysis.clarkeSubdifferential f x`: Clarke's generalized gradient `∂_C f x`.

## Main statements

* `ConvexAnalysis.clarkeDeriv_le`, `ConvexAnalysis.neg_le_clarkeDeriv`: `|f°(x; v)| ≤ K ‖v‖` for
  `f` Lipschitz with constant `K` near `x`.
* `ConvexAnalysis.clarkeDeriv_smul`, `ConvexAnalysis.clarkeDeriv_add_le_add`: positive
  homogeneity and subadditivity; `ConvexAnalysis.convexFun_clarkeDeriv`: `f°(x; ·)` is convex;
  `ConvexAnalysis.lipschitzWith_toReal_clarkeDeriv`: it is Lipschitz with constant `K`.
* `ConvexAnalysis.clarkeDeriv_neg`: `(-f)°(x; v) = f°(x; -v)`.
* `ConvexAnalysis.hasSubgradientAt_clarkeDeriv_iff`: `u ∈ ∂_C f x` iff `u` is a subgradient of
  `f°(x; ·)` at `0`.
* `ConvexAnalysis.norm_le_of_mem_clarkeSubdifferential`,
  `ConvexAnalysis.nonempty_clarkeSubdifferential`, `ConvexAnalysis.convex_clarkeSubdifferential`,
  `ConvexAnalysis.isClosed_clarkeSubdifferential`: basic properties of `∂_C f x`.
* `ConvexAnalysis.exists_mem_clarkeSubdifferential_inner_eq`: the max formula.
* `ConvexAnalysis.zero_mem_clarkeSubdifferential_of_isLocalMin`,
  `ConvexAnalysis.zero_mem_clarkeSubdifferential_of_isLocalMax`: Fermat's rule.
* `ConvexAnalysis.clarkeSubdifferential_neg`,
  `ConvexAnalysis.clarkeSubdifferential_const_smul_of_pos`,
  `ConvexAnalysis.clarkeSubdifferential_const_smul`: `∂_C (-f) x = -∂_C f x` and
  `∂_C (c f) x = c ∂_C f x`.
* `ConvexAnalysis.clarkeDeriv_eq_of_hasStrictFDerivAt`,
  `ConvexAnalysis.clarkeSubdifferential_eq_singleton_of_hasStrictFDerivAt`,
  `ConvexAnalysis.clarkeSubdifferential_eq_singleton_of_contDiffAt`: for strictly differentiable
  `f`, `f°(x; v) = f' v` and `∂_C f x = {∇f x}`.
* `ConvexAnalysis.clarkeDeriv_add_le`, `ConvexAnalysis.clarkeSubdifferential_add_subset`: the
  sum rule `∂_C (f + g) x ⊆ ∂_C f x + ∂_C g x`, through the convex sum rule applied to `f° + g°`;
  `ConvexAnalysis.clarkeSubdifferential_add_eq_of_hasStrictFDerivAt`: equality if `g` is strictly
  differentiable.
* `ConvexAnalysis.clarkeSubdifferential_eq_subdifferential_coe`: for a convex `f` continuous at
  `x`, Clarke's generalized gradient is the subdifferential of convex analysis.
* `ConvexAnalysis.exists_mem_clarkeSubdifferential_sub_eq_inner`: Lebourg's mean value theorem;
  `ConvexAnalysis.exists_mem_openSegment_le_clarkeDeriv`: its form with `f°` in a normed space.
* `ConvexAnalysis.clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt`: the chain rule
  `∂_C (f ∘ G) x ⊆ G'† (∂_C f (G x))` for a strictly differentiable `G`, and the linear case
  `ConvexAnalysis.clarkeSubdifferential_comp_continuousLinearMap_subset`;
  `ConvexAnalysis.clarkeDeriv_comp_eq_of_surjective`,
  `ConvexAnalysis.clarkeSubdifferential_comp_eq_of_surjective`: equality if `G'` is surjective.
* `ConvexAnalysis.upperSemicontinuous_clarkeDeriv` and
  `ConvexAnalysis.isClosed_graph_clarkeSubdifferential`: `y ↦ f°(y; v)` is upper semicontinuous
  and `∂_C f` has a closed graph, for every `f`; `ConvexAnalysis.clarkeDeriv_eq_supportFunction`:
  `f°(x; ·)` is the support function of `∂_C f x`.

Clarke regularity, equality in the sum rule and the chain rule, and the max rule are in
`ClarkeRegular.lean`; the characterization of `∂_C f x` in finite dimension as the convex hull of
limits of gradients, through Rademacher's theorem, is in `ClarkeGradientLimits.lean`; Clarke's
generalized gradient in the dual of a normed space is in `ClarkeBanach.lean`.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Chapter 2.
* [F. H. Clarke, *Nonsmooth analysis and optimization*][Clarke1980], Proceedings of the
  International Congress of Mathematicians (Helsinki, 1978), Acad. Sci. Fennica, 1980, 847–853,
  Section 2 (the definitions of `f°(x; v)` and `∂_C f x`).
* [G. Lebourg, *Valeur moyenne pour gradient généralisé*][Lebourg1975], C. R. Acad. Sci. Paris Sér.
  A 281 (1975), 795–797.

## Tags

Clarke generalized gradient, generalized directional derivative, locally Lipschitz function,
nonsmooth analysis, Lebourg's mean value theorem, chain rule
-/

@[expose] public section

open Set Filter Topology Function
open scoped InnerProductSpace Pointwise NNReal Gradient

namespace ConvexAnalysis

section Deriv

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

/-- `(c f)°(x; v) = c f°(x; v)` for `c > 0`. No hypothesis on `f` is needed. -/
theorem clarkeDeriv_const_smul (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 < c) :
    clarkeDeriv (c • f) x v = c * clarkeDeriv f x v := by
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

end Deriv

section Subdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → ℝ} {x u : H} {K L : ℝ≥0} {U V : Set H}

/-- **Clarke's generalized gradient** `∂_C f x`: the vectors `u` with `⟪v, u⟫ ≤ f°(x; v)` for
every direction `v` [Clarke, Chapter 2][Clarke], [Clarke1980, Section 2][Clarke1980] (there as a
subset of the dual space, here through the Riesz map; see `ConvexAnalysis.clarkeSubdifferentialDual`
for the dual form). It is the subdifferential at `0` of `f°(x; ·)`
(`clarkeSubdifferential_eq_subdifferential`), a convex function when `f` is Lipschitz near `x`.
The set is Clarke's generalized gradient only for `f` Lipschitz near `x`; for other `f`, Clarke's
general definition through the normal cone to the epigraph gives a set contained in this one. -/
def clarkeSubdifferential (f : H → ℝ) (x : H) : Set H :=
  {u | ∀ v, (⟪v, u⟫_ℝ : EReal) ≤ clarkeDeriv f x v}

/-- Membership in `∂_C f x`, unfolded. -/
@[simp]
theorem mem_clarkeSubdifferential :
    u ∈ clarkeSubdifferential f x ↔ ∀ v, (⟪v, u⟫_ℝ : EReal) ≤ clarkeDeriv f x v :=
  Iff.rfl

/-- Clarke's generalized gradient of a constant function is `{0}`. -/
@[simp]
theorem clarkeSubdifferential_const (c : ℝ) (x : H) :
    clarkeSubdifferential (fun _ ↦ c) x = {0} := by
  ext u
  simp only [mem_clarkeSubdifferential, clarkeDeriv_const, EReal.coe_nonpos, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ by simp [h]⟩
  have := h u
  rwa [real_inner_self_nonpos] at this

/-- `u ∈ ∂_C f x` iff `u` is a subgradient of the convex function `f°(x; ·)` at `0`. -/
theorem hasSubgradientAt_clarkeDeriv_iff :
    HasSubgradientAt (clarkeDeriv f x) u 0 ↔ u ∈ clarkeSubdifferential f x := by
  rw [hasSubgradientAt_iff_of_eq_coe (r := 0) (by simp)]
  simp

/-- Clarke's generalized gradient is the subdifferential of `f°(x; ·)` at `0`. -/
theorem clarkeSubdifferential_eq_subdifferential (f : H → ℝ) (x : H) :
    clarkeSubdifferential f x = subdifferential (clarkeDeriv f x) 0 := by
  ext u
  exact hasSubgradientAt_clarkeDeriv_iff.symm

/-- `∂_C f x` is convex, for every `f`. -/
theorem convex_clarkeSubdifferential (f : H → ℝ) (x : H) :
    Convex ℝ (clarkeSubdifferential f x) := by
  rw [clarkeSubdifferential_eq_subdifferential]
  exact convex_subdifferential _ _

/-- `∂_C f x` is closed, for every `f`. -/
theorem isClosed_clarkeSubdifferential (f : H → ℝ) (x : H) :
    IsClosed (clarkeSubdifferential f x) := by
  rw [clarkeSubdifferential_eq_subdifferential]
  exact isClosed_subdifferential _ _

/-- The elements of `∂_C f x` have norm at most the Lipschitz constant of `f` near `x`. -/
theorem norm_le_of_mem_clarkeSubdifferential (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hu : u ∈ clarkeSubdifferential f x) : ‖u‖ ≤ K := by
  have h := (hu u).trans (clarkeDeriv_le hU hf u)
  rw [EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq, pow_two] at h
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]
    exact K.2
  · exact le_of_mul_le_mul_right h h0

/-- For `f` Lipschitz near `x`, `∂_C f x` is bounded. -/
theorem isBounded_clarkeSubdifferential (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    Bornology.IsBounded (clarkeSubdifferential f x) :=
  isBounded_iff_forall_norm_le.2 ⟨K, fun _ hu ↦ norm_le_of_mem_clarkeSubdifferential hU hf hu⟩

/-- **Fermat's rule** for Clarke's generalized gradient: `0 ∈ ∂_C f x` at a local minimum. -/
theorem zero_mem_clarkeSubdifferential_of_isLocalMin (h : IsLocalMin f x) :
    (0 : H) ∈ clarkeSubdifferential f x := fun v ↦ by
  simpa using clarkeDeriv_nonneg_of_isLocalMin h v

/-- `∂_C (-f) x = -∂_C f x`. No hypothesis on `f` is needed. -/
theorem clarkeSubdifferential_neg (f : H → ℝ) (x : H) :
    clarkeSubdifferential (-f) x = -clarkeSubdifferential f x := by
  ext u
  simp only [Set.mem_neg, mem_clarkeSubdifferential, clarkeDeriv_neg]
  constructor <;> intro h v <;> simpa [inner_neg_left, inner_neg_right] using h (-v)

/-- **Fermat's rule** for Clarke's generalized gradient: `0 ∈ ∂_C f x` at a local maximum. -/
theorem zero_mem_clarkeSubdifferential_of_isLocalMax (h : IsLocalMax f x) :
    (0 : H) ∈ clarkeSubdifferential f x := by
  have h' : (0 : H) ∈ clarkeSubdifferential (-f) x :=
    zero_mem_clarkeSubdifferential_of_isLocalMin h.neg
  rw [clarkeSubdifferential_neg] at h'
  simpa using h'

/-- `∂_C (c f) x = c ∂_C f x` for `c > 0`. No hypothesis on `f` is needed. -/
theorem clarkeSubdifferential_const_smul_of_pos (f : H → ℝ) (x : H) {c : ℝ} (hc : 0 < c) :
    clarkeSubdifferential (c • f) x = c • clarkeSubdifferential f x := by
  ext u
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_clarkeSubdifferential, mem_clarkeSubdifferential]
  refine forall_congr' fun v ↦ ?_
  rw [clarkeDeriv_const_smul f x v hc,
    ← coe_mul_le_coe_mul_iff hc (a := ((⟪v, c⁻¹ • u⟫_ℝ : ℝ) : EReal)), ← EReal.coe_mul,
    real_inner_smul_right, mul_inv_cancel_left₀ hc.ne']

/-- Every subgradient of convex analysis is in Clarke's generalized gradient; no convexity is
needed. -/
theorem subdifferential_coe_subset_clarkeSubdifferential (f : H → ℝ) (x : H) :
    subdifferential (fun y ↦ (f y : EReal)) x ⊆ clarkeSubdifferential f x := by
  intro u hu v
  rw [mem_subdifferential, hasSubgradientAt_coe_iff] at hu
  refine le_trans ?_ (limsup_le_clarkeDeriv f x v)
  refine le_limsup_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h := hu (x + t • v)
  rw [add_sub_cancel_left, real_inner_smul_left] at h
  rw [EReal.coe_le_coe_iff, le_div_iff₀ ht]
  linarith

/-- For a convex `f : H → ℝ` continuous at `x`, Clarke's generalized gradient is the
subdifferential of convex analysis [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_eq_subdifferential_coe (hf : ConvexOn ℝ univ f)
    (hfc : ContinuousAt f x) :
    clarkeSubdifferential f x = subdifferential (fun y ↦ (f y : EReal)) x := by
  refine subset_antisymm (fun u hu ↦ ?_) (subdifferential_coe_subset_clarkeSubdifferential f x)
  rw [mem_subdifferential, hasSubgradientAt_coe_iff]
  intro y
  have h := (hu (y - x)).trans (clarkeDeriv_le_sub_of_convexOn hf hfc (y - x))
  rw [add_sub_cancel, EReal.coe_le_coe_iff] at h
  linarith

/-- In finite dimension, Clarke's generalized gradient of a convex `f : H → ℝ` is its
subdifferential of convex analysis. -/
theorem clarkeSubdifferential_eq_subdifferential_coe_of_finiteDimensional [FiniteDimensional ℝ H]
    (hf : ConvexOn ℝ univ f) (x : H) :
    clarkeSubdifferential f x = subdifferential (fun y ↦ (f y : EReal)) x :=
  clarkeSubdifferential_eq_subdifferential_coe hf
    ((hf.continuousOn isOpen_univ).continuousAt univ_mem)

section Complete

variable [CompleteSpace H]

/-- **Max formula** for Clarke's generalized gradient: for `f` Lipschitz near `x`, some
`u ∈ ∂_C f x` has `⟪v, u⟫ = f°(x; v)`; so `f°(x; v)` is the largest value of `⟪v, ·⟫` on
`∂_C f x` [Clarke, Chapter 2][Clarke]. It is the max formula of convex analysis
(`ConvexFun.exists_mem_subdifferential_le_inner`) for `f°(x; ·)` at `0`. -/
theorem exists_mem_clarkeSubdifferential_inner_eq (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v : H) : ∃ u ∈ clarkeSubdifferential f x, (⟪v, u⟫_ℝ : EReal) = clarkeDeriv f x v := by
  have hM : ∀ᶠ y in 𝓝 (0 : H), clarkeDeriv f x y ≤ ((K : ℝ) : EReal) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : H) one_pos] with y hy
    refine (clarkeDeriv_le hU hf y).trans (EReal.coe_le_coe_iff.2 ?_)
    rw [mem_closedBall_zero_iff] at hy
    exact mul_le_of_le_one_right K.2 hy
  have hα := (coe_toReal_clarkeDeriv hU hf v).symm
  obtain ⟨u, hu, hle⟩ := (convexFun_clarkeDeriv hU hf).exists_mem_subdifferential_le_inner
    (x := 0) (by simp) hM (d := v) (α := (clarkeDeriv f x v).toReal) fun t ht ↦ by
      simp only [clarkeDeriv_zero, zero_add]
      rw [clarkeDeriv_smul f x v ht.le, EReal.coe_mul, coe_toReal_clarkeDeriv hU hf v]
  rw [← clarkeSubdifferential_eq_subdifferential] at hu
  refine ⟨u, hu, le_antisymm (hu v) ?_⟩
  rw [hα]
  exact EReal.coe_le_coe_iff.2 hle

/-- For `f` Lipschitz near `x`, Clarke's generalized gradient is nonempty. -/
theorem nonempty_clarkeSubdifferential (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    (clarkeSubdifferential f x).Nonempty :=
  let ⟨u, hu, _⟩ := exists_mem_clarkeSubdifferential_inner_eq hU hf 0
  ⟨u, hu⟩

/-- `∂_C (c f) x = c ∂_C f x` for every real `c`, for `f` Lipschitz near `x`. For `c = 0` this
uses that `∂_C f x` is nonempty. -/
theorem clarkeSubdifferential_const_smul (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (c : ℝ) :
    clarkeSubdifferential (c • f) x = c • clarkeSubdifferential f x := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have e : c • f = -((-c) • f) := by rw [neg_smul, neg_neg]
    rw [e, clarkeSubdifferential_neg, clarkeSubdifferential_const_smul_of_pos f x (neg_pos.2 hc),
      neg_smul_set, neg_neg]
  · rw [zero_smul_set (nonempty_clarkeSubdifferential hU hf), zero_smul]
    exact clarkeSubdifferential_const 0 x
  · exact clarkeSubdifferential_const_smul_of_pos f x hc

/-- **Sum rule** for Clarke's generalized gradient: `∂_C (f + g) x ⊆ ∂_C f x + ∂_C g x` for `f`
and `g` Lipschitz near `x` [Clarke, Chapter 2][Clarke]. The proof applies the sum rule of convex
analysis (`subdifferential_add`) to `f°(x; ·) + g°(x; ·)` at `0`; no weak compactness is
needed. -/
theorem clarkeSubdifferential_add_subset (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V) :
    clarkeSubdifferential (f + g) x ⊆ clarkeSubdifferential f x + clarkeSubdifferential g x := by
  intro u hu
  have hsub : u ∈ subdifferential (clarkeDeriv f x + clarkeDeriv g x) 0 := by
    rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe (r := 0) (by simp)]
    intro v
    simpa using (hu v).trans (clarkeDeriv_add_le hV hg v)
  rw [subdifferential_add (convexFun_clarkeDeriv hU hf) (convexFun_clarkeDeriv hV hg)
    (x₀ := 0) (by simp) (by simp) (continuous_clarkeDeriv hU hf).continuousAt 0] at hsub
  rwa [clarkeSubdifferential_eq_subdifferential, clarkeSubdifferential_eq_subdifferential]

/-- `∂_C (f + g) x = ∂_C f x + {∇g x}` for `g` strictly differentiable at `x`; nothing is
assumed on `f`. -/
theorem clarkeSubdifferential_add_eq_of_hasStrictFDerivAt {g' : H →L[ℝ] ℝ}
    (hg : HasStrictFDerivAt g g' x) :
    clarkeSubdifferential (f + g) x =
      clarkeSubdifferential f x + {(InnerProductSpace.toDual ℝ H).symm g'} := by
  set w := (InnerProductSpace.toDual ℝ H).symm g'
  have hw : ∀ v, g' v = ⟪v, w⟫_ℝ := fun v ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  ext u
  rw [Set.add_singleton, Set.image_add_right, mem_preimage, mem_clarkeSubdifferential,
    mem_clarkeSubdifferential]
  refine forall_congr' fun v ↦ ?_
  rw [clarkeDeriv_add_of_hasStrictFDerivAt hg, hw, inner_add_right, inner_neg_right,
    ← sub_eq_add_neg, EReal.coe_sub,
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]

/-- For a strictly differentiable `f`, Clarke's generalized gradient is the gradient:
`∂_C f x = {∇f x}` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_eq_singleton_of_hasStrictFDerivAt {f' : H →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f f' x) :
    clarkeSubdifferential f x = {(InnerProductSpace.toDual ℝ H).symm f'} := by
  have h := clarkeSubdifferential_add_eq_of_hasStrictFDerivAt (f := fun _ ↦ 0) hf
  rwa [clarkeSubdifferential_const, singleton_add_singleton, zero_add,
    show (fun _ ↦ (0 : ℝ)) + f = f from zero_add f] at h

/-- For `f` continuously differentiable near `x`, Clarke's generalized gradient is
`{∇f x}`. -/
theorem clarkeSubdifferential_eq_singleton_of_contDiffAt (hf : ContDiffAt ℝ 1 f x) :
    clarkeSubdifferential f x = {∇ f x} :=
  clarkeSubdifferential_eq_singleton_of_hasStrictFDerivAt
    (hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)

/-- **Lebourg's mean value theorem** ([Lebourg][Lebourg1975]; [Clarke, Chapter 2][Clarke]): if `f`
is Lipschitz near every point of the segment `[x, y]`, then `f y - f x = ⟪y - x, u⟫` for some
`u ∈ ∂_C f z` at a point `z` of the open segment. The proof combines
`exists_mem_openSegment_le_clarkeDeriv` with the max formula at `z`. -/
theorem exists_mem_clarkeSubdifferential_sub_eq_inner {x y : H}
    (hf : ∀ z ∈ segment ℝ x y, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K f U) :
    ∃ z ∈ openSegment ℝ x y, ∃ u ∈ clarkeSubdifferential f z, f y - f x = ⟪y - x, u⟫_ℝ := by
  obtain ⟨z, hzmem, hle₁, hle₂⟩ := exists_mem_openSegment_le_clarkeDeriv hf
  obtain ⟨K, U, hU, hL⟩ := hf z (openSegment_subset_segment ℝ x y hzmem)
  -- the values of `⟪y - x, ·⟫` on `∂_C f z` form an interval that contains `f y - f x`
  obtain ⟨u₁, hu₁, he₁⟩ := exists_mem_clarkeSubdifferential_inner_eq hU hL (y - x)
  obtain ⟨u₂, hu₂, he₂⟩ := exists_mem_clarkeSubdifferential_inner_eq hU hL (x - y)
  have hb₁ : f y - f x ≤ ⟪y - x, u₁⟫_ℝ := by
    rwa [← he₁, EReal.coe_le_coe_iff] at hle₁
  have hb₂ : ⟪y - x, u₂⟫_ℝ ≤ f y - f x := by
    rw [← he₂, EReal.coe_le_coe_iff, ← neg_sub y x, inner_neg_left] at hle₂
    linarith
  have hconv := ((convex_clarkeSubdifferential f z).linear_image
    (innerSL ℝ (y - x)).toLinearMap).ordConnected
  have hmem : f y - f x ∈ (innerSL ℝ (y - x)).toLinearMap '' clarkeSubdifferential f z := by
    refine hconv.out ⟨u₂, hu₂, rfl⟩ ⟨u₁, hu₁, rfl⟩ ⟨?_, ?_⟩
    · simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] using hb₂
    · simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] using hb₁
  obtain ⟨u, hu, hue⟩ := hmem
  refine ⟨z, hzmem, u, hu, ?_⟩
  simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] using hue.symm

end Complete

end Subdifferential

/-! ### Semicontinuity, Fréchet derivatives, support function and linear maps -/

section DerivMore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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

end DerivMore

section SubdifferentialMore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Closed graph** of `∂_C f`, for every `f`, even along weakly convergent `uᵢ`
[Clarke, Chapter 2][Clarke]. -/
theorem mem_clarkeSubdifferential_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : H → ℝ} {xs us : ι → H} {x u : H} (hx : Tendsto xs l (𝓝 x))
    (hu : ∀ v, Tendsto (fun i ↦ ⟪v, us i⟫_ℝ) l (𝓝 ⟪v, u⟫_ℝ))
    (hmem : ∀ᶠ i in l, us i ∈ clarkeSubdifferential f (xs i)) :
    u ∈ clarkeSubdifferential f x := by
  intro v
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have h1 : ∀ᶠ i in l, clarkeDeriv f (xs i) v < c :=
    hx.eventually (upperSemicontinuous_clarkeDeriv f v x c hc)
  have h2 : Tendsto (fun i ↦ ((⟪v, us i⟫_ℝ : ℝ) : EReal)) l (𝓝 ((⟪v, u⟫_ℝ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (hu v)
  refine le_of_tendsto h2 ?_
  filter_upwards [h1, hmem] with i hi hmi
  exact ((hmi v).trans_lt hi).le

/-- The graph of `∂_C f` is closed, for every `f` [Clarke, Chapter 2][Clarke]. -/
theorem isClosed_graph_clarkeSubdifferential (f : H → ℝ) :
    IsClosed {p : H × H | p.2 ∈ clarkeSubdifferential f p.1} := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  rw [mem_closure_iff_clusterPt] at hp
  have := hp.neBot
  refine mem_clarkeSubdifferential_of_tendsto
    (l := 𝓝 p ⊓ 𝓟 {p : H × H | p.2 ∈ clarkeSubdifferential f p.1}) (xs := Prod.fst) (us := Prod.snd)
    ((continuous_fst.tendsto p).mono_left inf_le_left) (fun v ↦ ?_)
    (eventually_inf_principal.2 (Eventually.of_forall fun q hq ↦ hq))
  have : Continuous fun q : H × H ↦ ⟪v, q.2⟫_ℝ := by fun_prop
  exact (this.tendsto p).mono_left inf_le_left

/-- Finite dimension: `∂_C f x` is compact. -/
theorem isCompact_clarkeSubdifferential [FiniteDimensional ℝ H] {f : H → ℝ} {x : H}
    {K : ℝ≥0} {U : Set H} (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    IsCompact (clarkeSubdifferential f x) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_clarkeSubdifferential f x)
    (isBounded_clarkeSubdifferential hU hf)

variable [CompleteSpace H]

/-- The Fréchet derivative, as a vector, lies in `∂_C f x` [Clarke, Chapter 2][Clarke]; no Lipschitz
hypothesis is needed. -/
theorem toDual_symm_mem_clarkeSubdifferential_of_hasFDerivAt {f : H → ℝ} {f' : H →L[ℝ] ℝ}
    {x : H} (hf : HasFDerivAt f f' x) :
    (InnerProductSpace.toDual ℝ H).symm f' ∈ clarkeSubdifferential f x := fun v ↦ by
  have h := le_clarkeDeriv_of_hasFDerivAt hf v
  rwa [← InnerProductSpace.toDual_symm_apply, real_inner_comm] at h

/-- The gradient of a function differentiable at `x` lies in `∂_C f x`; no Lipschitz hypothesis
is needed. -/
theorem gradient_mem_clarkeSubdifferential {f : H → ℝ} {x : H} (hf : DifferentiableAt ℝ f x) :
    ∇ f x ∈ clarkeSubdifferential f x :=
  toDual_symm_mem_clarkeSubdifferential_of_hasFDerivAt hf.hasFDerivAt

/-- `f°(x; ·)` is the support function of `∂_C f x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeDeriv_eq_supportFunction {f : H → ℝ} {x : H} {K : ℝ≥0} {U : Set H}
    (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    clarkeDeriv f x = supportFunction (clarkeSubdifferential f x) := by
  funext v
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ ?_)
  · obtain ⟨u, hu, he⟩ := exists_mem_clarkeSubdifferential_inner_eq hU hf v
    rw [← he, real_inner_comm]
    exact inner_le_supportFunction hu v
  · rw [real_inner_comm]
    exact hu v

end SubdifferentialMore

/-! ### Chain rule with a strictly differentiable inner map -/

section ChainRule

open Asymptotics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable {H K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K']

/-- **Chain rule** [Clarke, Chapter 2][Clarke]: `∂_C (f ∘ G) x ⊆ G'† (∂_C f (G x))` for `G` strictly
differentiable at `x` and `f` Lipschitz near `G x`. -/
theorem clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt {f : K' → ℝ} {G : H → K'}
    {G' : H →L[ℝ] K'} {x : H} (hG : HasStrictFDerivAt G G' x) {U : Set K'} {L : ℝ≥0}
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) :
    clarkeSubdifferential (f ∘ G) x ⊆
      (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) := by
  intro u hu
  have hsub : u ∈ subdifferential (clarkeDeriv f (G x) ∘ G') 0 := by
    rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe (r := 0) (by simp)]
    intro v
    simpa using (hu v).trans (clarkeDeriv_comp_le_of_hasStrictFDerivAt hG hU hf v)
  rw [subdifferential_comp_continuousLinearMap (convexFun_clarkeDeriv hU hf) G' (x₀ := 0)
    (by simp [mem_effectiveDomain]) (continuous_clarkeDeriv hU hf).continuousAt 0] at hsub
  rwa [map_zero, ← clarkeSubdifferential_eq_subdifferential] at hsub

/-- **Chain rule** with a bounded linear inner map:
`∂_C (f ∘ A) x ⊆ A† (∂_C f (A x))` for `f` Lipschitz near `A x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_comp_continuousLinearMap_subset {f : K' → ℝ} (A : H →L[ℝ] K')
    {x : H} {U : Set K'} {L : ℝ≥0} (hU : U ∈ 𝓝 (A x)) (hf : LipschitzOnWith L f U) :
    clarkeSubdifferential (f ∘ A) x ⊆
      (ContinuousLinearMap.adjoint A) '' clarkeSubdifferential f (A x) :=
  clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt A.hasStrictFDerivAt hU hf

/-- If `f°(G x; G' v) ≤ (f ∘ G)°(x; v)` in every direction `v`, then
`G'† (∂_C f (G x)) ⊆ ∂_C (f ∘ G) x`; with the chain rule this gives equality. -/
theorem image_adjoint_subset_clarkeSubdifferential_comp {f : K' → ℝ} {G : H → K'}
    {G' : H →L[ℝ] K'} {x : H} (h : ∀ v, clarkeDeriv f (G x) (G' v) ≤ clarkeDeriv (f ∘ G) x v) :
    (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) ⊆
      clarkeSubdifferential (f ∘ G) x := by
  rintro _ ⟨w, hw, rfl⟩ v
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (hw (G' v)).trans (h v)

/-- **Chain rule with equality** for a strictly differentiable `G` with surjective derivative
[Clarke, Chapter 2][Clarke]: `∂_C (f ∘ G) x = G'† (∂_C f (G x))` for `f` Lipschitz near `G x`; no
regularity is needed. -/
theorem clarkeSubdifferential_comp_eq_of_surjective {f : K' → ℝ} {G : H → K'}
    {G' : H →L[ℝ] K'} {x : H} (hG : HasStrictFDerivAt G G' x) (hG' : Surjective G')
    {U : Set K'} {L : ℝ≥0} (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) :
    clarkeSubdifferential (f ∘ G) x =
      (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) :=
  (clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt hG hU hf).antisymm
    (image_adjoint_subset_clarkeSubdifferential_comp fun v ↦
      (clarkeDeriv_comp_eq_of_surjective hG hG' hU hf v).ge)

end ChainRule

end ConvexAnalysis
