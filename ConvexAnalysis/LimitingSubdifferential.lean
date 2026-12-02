/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ClarkeGradientLimits
public import ConvexAnalysis.Prox
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Fréchet and limiting subdifferentials

Subgradients of nonconvex functions `f : H → EReal` on a real inner product space
[RW, Chapter 8][RW]: the **Fréchet** (regular) subdifferential `∂̂f x`, the **limiting** (general,
or Mordukhovich) subdifferential `∂_L f x`, which closes the graph of `∂̂f` along `f`-attentive
convergence `x k → x`, `f (x k) → f x`, and the critical points `0 ∈ ∂_L f x`. For convex `f` both
are the subdifferential `∂f` of convex analysis, where `f` is differentiable `∂̂f x = {∇f x}`, and
where `f` is strictly differentiable `∂_L f x = {∇f x}`; for `f` Lipschitz near `x` in finite
dimension, Clarke's generalized gradient is the convex hull of `∂_L f x`. For a lower
semicontinuous, possibly nonconvex `f` that is prox-bounded, `f ≥ a - b ‖·‖²`, and `2 γ b < 1`,
the proximal points of `γ f` exist in finite dimension and form a compact set, and every proximal
point `p` of `γ f` at `x` satisfies `(x - p) / γ ∈ ∂̂f p`. This is the setting of the
Kurdyka–Łojasiewicz analysis and of the PALM method
[BST, Definition 2.1, Propositions 2.1, 2.2][BolteSabachTeboulle2014].

## Main definitions

* `ConvexAnalysis.HasFrechetSubgradientAt f u x`: `f x` is finite and for every `ε > 0`,
  `f x + ⟪y - x, u⟫ - ε ‖y - x‖ ≤ f y` for `y` near `x`.
* `ConvexAnalysis.frechetSubdifferential f x`: the set `∂̂f x` of Fréchet subgradients.
* `ConvexAnalysis.limitingSubdifferential f x`: the set `∂_L f x` of limits of Fréchet subgradients
  `u k ∈ ∂̂f (x k)` with `x k → x` and `f (x k) → f x`, `f x` finite.
* `ConvexAnalysis.IsCriticalPoint f x`: `0 ∈ ∂_L f x`.

## Main statements

* `ConvexAnalysis.hasFrechetSubgradientAt_iff_le_liminf`: the definition as a lower limit,
  `liminf_{y → x, y ≠ x} (f y - f x - ⟪y - x, u⟫) / ‖y - x‖ ≥ 0` [RW, Definition 8.3][RW].
* `ConvexAnalysis.isClosed_frechetSubdifferential`, `ConvexAnalysis.convex_frechetSubdifferential`,
  `ConvexAnalysis.frechetSubdifferential_subset_limitingSubdifferential`,
  `ConvexAnalysis.isClosed_limitingSubdifferential` [RW, Theorem 8.6][RW] (there in `ℝⁿ`).
* `ConvexAnalysis.mem_limitingSubdifferential_of_tendsto`: the **closed graph** of `∂_L f` along
  `f`-attentive convergence [RW, Proposition 8.7][RW], [BST, Remark 2.1][BolteSabachTeboulle2014]
  (there in `ℝⁿ`), for any filter;
  `ConvexAnalysis.isCriticalPoint_iff_infEDist_eq_zero`: `x` is critical iff the distance from `0`
  to `∂_L f x` is `0`, and `ConvexAnalysis.ofReal_le_infEDist_zero_limitingSubdifferential_iff`.
* `ConvexAnalysis.ConvexFun.frechetSubdifferential_eq`,
  `ConvexAnalysis.ConvexFun.limitingSubdifferential_eq`: `∂̂f = ∂_L f = ∂f` for convex `f`
  [RW, Proposition 8.12][RW] (there for proper `f`).
* `ConvexAnalysis.frechetSubdifferential_coe_of_hasGradientAt`: `∂̂φ x = {∇φ x}` where `φ` is
  differentiable; `ConvexAnalysis.hasGradientAt_iff_hasFrechetSubgradientAt`: `φ` is differentiable
  with gradient `u` iff `u ∈ ∂̂φ x` and `-u ∈ ∂̂(-φ) x`;
  `ConvexAnalysis.limitingSubdifferential_coe_of_hasStrictFDerivAt`,
  `ConvexAnalysis.limitingSubdifferential_coe_of_contDiffAt`: `∂_L φ x = {∇φ x}` where `φ` is
  strictly differentiable [RW, Theorem 9.18][RW] or `C¹` [RW, Exercise 8.8][RW].
* **Fermat's rule** `ConvexAnalysis.IsLocalMin.hasFrechetSubgradientAt_zero`,
  `ConvexAnalysis.IsLocalMin.isCriticalPoint` [RW, Theorem 10.1][RW] (there for proper `f`; here
  `f x` finite).
* Scaling: `ConvexAnalysis.frechetSubdifferential_const_mul`,
  `ConvexAnalysis.limitingSubdifferential_const_mul`, `∂(c f) x = c • ∂f x` for `c > 0`.
* Sum rules: `ConvexAnalysis.HasFrechetSubgradientAt.add` (`∂̂f + ∂̂g ⊆ ∂̂(f + g)`),
  `ConvexAnalysis.frechetSubdifferential_add_coe_of_hasGradientAt` (`∂̂(f + φ) = ∂̂f + ∇φ` for
  `φ` differentiable at `x`), `ConvexAnalysis.limitingSubdifferential_add_coe_of_hasGradientAt`
  and `ConvexAnalysis.limitingSubdifferential_add_coe_of_contDiffAt` (`∂_L(f + φ) = ∂_L f + ∇φ` for
  `φ` with a gradient near `x` continuous at `x`, so `C¹` `φ`) [RW, Exercise 8.8][RW] (there for
  `φ` smooth near `x`).
* **Separable sums** on the Hilbert product `WithLp 2 (H × K)` [RW, Proposition 10.5][RW]:
  `ConvexAnalysis.hasFrechetSubgradientAt_prod_iff` (`∂̂(f ⊕ g) = ∂̂f × ∂̂g`, for every `f`, `g`)
  and `ConvexAnalysis.mem_limitingSubdifferential_prod_iff` (`∂_L(f ⊕ g) = ∂_L f × ∂_L g` for `f`,
  `g` lower semicontinuous at the point); with a coupling term `Φ`,
  `ConvexAnalysis.mem_limitingSubdifferential_prod_add_iff`
  (`∂_L(f ⊕ g + Φ) z = (∂_L f + ∇_x Φ) × (∂_L g + ∇_y Φ)` for `C¹` `Φ`)
  [BST, Proposition 2.1][BolteSabachTeboulle2014], and its Fréchet form; the blocks of `∇Φ` are the
  partial gradients (`ConvexAnalysis.gradient_comp_toLp_fst`). The instance
  `ConvexAnalysis.instProperSpaceWithLpProd` makes `WithLp p (H × K)` proper for proper `H`, `K`.
* Clarke's generalized gradient:
  `ConvexAnalysis.limitingSubdifferential_coe_subset_clarkeSubdifferential` (`∂_L f ⊆ ∂_C f` for
  every real valued `f`, where for `f` not Lipschitz near `x` the library's `∂_C f x`, the
  subgradients of `f°(x; ·)`, can be larger than Clarke's set) and
  `ConvexAnalysis.clarkeSubdifferential_eq_convexHull_limitingSubdifferential`
  (`∂_C f x = conv ∂_L f x` for `f` Lipschitz near `x` in finite dimension) [RW, Theorem 9.61][RW];
  then `∂_L f x` is nonempty, compact and bounded by the Lipschitz constant
  (`ConvexAnalysis.nonempty_limitingSubdifferential`,
  `ConvexAnalysis.isCompact_limitingSubdifferential`).
* Proximal points: `ConvexAnalysis.IsProxAt.add_inner_sub_le` (the proximal subgradient
  inequality, for every `f`), `ConvexAnalysis.IsProxAt.hasFrechetSubgradientAt_const_mul`
  (`(x - p) / γ ∈ ∂̂f p`), and for lower semicontinuous `f ≥ a - b ‖·‖²` with `2 γ b < 1` in finite
  dimension `ConvexAnalysis.LowerSemicontinuous.exists_isProxAt_const_mul` and
  `ConvexAnalysis.LowerSemicontinuous.isCompact_setOf_isProxAt_const_mul`: the proximal points of
  `γ f` at `x` form a nonempty compact set [RW, Theorem 1.25][RW],
  [BST, Proposition 2.2][BolteSabachTeboulle2014].

## Implementation notes

The definition of Fréchet subgradients is the `ε`-form of the `o(‖y - x‖)` inequality, which needs
no division in `EReal`; the lower-limit form of [RW] is
`ConvexAnalysis.hasFrechetSubgradientAt_iff_le_liminf`. As for
`ConvexAnalysis.HasSubgradientAt`, the definitions record that `f x` is finite, so `∂̂f x` and
`∂_L f x` are empty where `f x = ±∞` ([RW] defines them only where `f x` is finite).

[RW] works in `ℝⁿ`; in finite dimension `limitingSubdifferential` is its general subdifferential.
In an infinite-dimensional Hilbert space the definition (norm limits of exact Fréchet
subgradients) is the strong limiting subdifferential, which is contained in Mordukhovich's
limiting subdifferential with weak* limits; the results here that need no finite dimension hold
for the strong one.

The limiting subdifferential is defined with sequences, as in [RW] and [BST]. Equivalently
(`ConvexAnalysis.mem_limitingSubdifferential_iff_mem_closure`), `(x, f x, u)` lies in the closure
of `{(y, f y, w) | w ∈ ∂̂f y}` in `H × EReal × H`; this gives the closed graph along any filter and
the closedness of `∂_L f x`.

Gradients are Mathlib's `HasGradientAt`, which needs a complete space (the Riesz map); the results
with gradients assume `[CompleteSpace H]`. The link to Clarke's generalized gradient is for real
valued `f`, the setting of `ConvexAnalysis.clarkeSubdifferential`; the inclusion `∂_L f ⊆ ∂_C f`
needs no Lipschitz hypothesis, since Fréchet subgradients lie in `∂_C f` and its graph is closed.
For `f` not Lipschitz near `x`, `ConvexAnalysis.clarkeSubdifferential f x` is the set of `u` with
`⟪v, u⟫ ≤ f°(x; v)` for all `v`, which can be larger than Clarke's generalized gradient (for
`√|x|` at `0` it is all of `ℝ`); for general `f` [RW, Theorem 8.49][RW] relates `∂_L f` to
Clarke's set. Strict differentiability at `x` alone gives `∂_L f x = {∇f x}`, through this
inclusion.

The inclusion `∂_L(f ⊕ g) (x, y) ⊆ ∂_L f x × ∂_L g y` needs lower semicontinuity: it splits
`f (x k) + g (y k) → f x + g y` into `f (x k) → f x` and `g (y k) → g y`. [RW, Proposition 10.5][RW]
assumes `f`, `g` lsc everywhere and `df (x̄)(0) = 0`; here lower semicontinuity at the point
suffices, and the Fréchet rule needs no hypothesis. It cannot be dropped: let `f = -|·|` and
`g = |·|`, changed to the constants `1` and `-1` on small pairwise disjoint closed intervals around
the points `1 / k`. Then `f` is lower semicontinuous at `0` and `g` is not, and
`(0, 0) ∈ ∂_L(f ⊕ g) (0, 0)` but `0 ∉ ∂_L f 0 = {-1, 1}`.

The hypothesis `f ≥ a - b ‖·‖²` with `2 γ b < 1` for proximal points is prox-boundedness with
threshold at least `1 / (2b)` [RW, Exercise 1.24][RW], and `γ` below the threshold as in
[RW, Theorem 1.25][RW]; for `f` bounded below take `b = 0`. The proximal points are those of
`ConvexAnalysis.IsProxAt` for `γ f`, which needs no convexity.

optlib (`Optlib/Differential/Subdifferential.lean`, `Optlib/Function/Proximal.lean`) has the
Fréchet and limiting subdifferentials, the sum rule with a smooth function and proximal points of
nonconvex functions for real valued `f`, with existence for `f` bounded below; here `f` takes
values in `EReal`, so constraints are covered, and the proofs are written anew. Mathlib has neither
subdifferential, and no open pull request proposes one (the open ones, #45868 and #39168, are on
convex subgradients).

## References

* [R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*][RW], Springer, 1998, Chapters 1, 8,
  9 and 10.
* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex
  and nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494; results
  are cited with the numbers of the authors' public version (Definition 2.1, Remark 2.1,
  Propositions 2.1 and 2.2).

## Tags

Fréchet subdifferential, regular subgradient, limiting subdifferential, general subgradient,
critical point, Fermat's rule, separable sum, proximal point, nonconvex optimization
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace Pointwise Gradient NNReal ENNReal

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Definitions -/

/-- `u` is a **Fréchet subgradient** (regular subgradient) of `f` at `x`
[RW, Definition 8.3][RW]: `f x` is finite and `f y ≥ f x + ⟪y - x, u⟫ + o(‖y - x‖)` as `y → x`,
in the form: for every `ε > 0`, `f x + ⟪y - x, u⟫ - ε ‖y - x‖ ≤ f y` for all `y` near `x`. The
form with a lower limit of difference quotients is `hasFrechetSubgradientAt_iff_le_liminf`. -/
@[mk_iff]
structure HasFrechetSubgradientAt (f : H → EReal) (u x : H) : Prop where
  /-- The value at the base point is less than `⊤`. -/
  mem_effectiveDomain : x ∈ effectiveDomain f
  /-- The value at the base point is greater than `⊥`. -/
  bot_lt : ⊥ < f x
  /-- The subgradient inequality up to `ε ‖y - x‖` near `x`. -/
  eventually_le : ∀ ε > 0, ∀ᶠ y in 𝓝 x,
    f x + ((⟪y - x, u⟫_ℝ - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y

/-- `u` is a Fréchet subgradient of `f` at `x` iff `f x` is finite and for every `ε > 0`,
`f x + ⟪y - x, u⟫ - ε ‖y - x‖ ≤ f y` near `x`. -/
add_decl_doc hasFrechetSubgradientAt_iff

/-- The **Fréchet subdifferential** `∂̂f x` (regular subdifferential): the set of Fréchet
subgradients of `f` at `x`. -/
def frechetSubdifferential (f : H → EReal) (x : H) : Set H := {u | HasFrechetSubgradientAt f u x}

/-- The **limiting subdifferential** `∂_L f x` (general, or Mordukhovich, subdifferential)
[RW, Definition 8.3][RW], [BST, Definition 2.1][BolteSabachTeboulle2014]: `f x` is finite and `u`
is a limit of Fréchet subgradients `u k ∈ ∂̂f (x k)` at points `x k → x` with `f (x k) → f x`
(`f`-attentive convergence). In infinite dimension this is the strong limiting subdifferential
(norm limits). -/
def limitingSubdifferential (f : H → EReal) (x : H) : Set H :=
  {u | x ∈ effectiveDomain f ∧ ⊥ < f x ∧ ∃ xs us : ℕ → H, Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k ↦ f (xs k)) atTop (𝓝 (f x)) ∧
    (∀ k, HasFrechetSubgradientAt f (us k) (xs k)) ∧ Tendsto us atTop (𝓝 u)}

/-- `x` is a (limiting) **critical point** of `f`: `0 ∈ ∂_L f x`. -/
def IsCriticalPoint (f : H → EReal) (x : H) : Prop := 0 ∈ limitingSubdifferential f x

variable {f g : H → EReal} {u v x y : H}

/-- Membership in the Fréchet subdifferential. -/
@[simp]
theorem mem_frechetSubdifferential :
    u ∈ frechetSubdifferential f x ↔ HasFrechetSubgradientAt f u x :=
  Iff.rfl

/-- Membership in the limiting subdifferential, unfolded. -/
theorem mem_limitingSubdifferential :
    u ∈ limitingSubdifferential f x ↔ x ∈ effectiveDomain f ∧ ⊥ < f x ∧
      ∃ xs us : ℕ → H, Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun k ↦ f (xs k)) atTop (𝓝 (f x)) ∧
        (∀ k, HasFrechetSubgradientAt f (us k) (xs k)) ∧ Tendsto us atTop (𝓝 u) :=
  Iff.rfl

/-! ### Auxiliary facts on `EReal` -/

/-- If `a - ε c ≤ z` for every `ε > 0`, then `a ≤ z`. -/
private theorem coe_le_of_forall_sub_mul_le {a c : ℝ} {z : EReal}
    (h : ∀ ε > 0, ((a - ε * c : ℝ) : EReal) ≤ z) : (a : EReal) ≤ z := by
  have ht : Tendsto (fun ε : ℝ ↦ ((a - ε * c : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (a : EReal)) := by
    refine EReal.tendsto_coe.2 ?_
    have : Tendsto (fun ε : ℝ ↦ a - ε * c) (𝓝 0) (𝓝 (a - 0 * c)) :=
      (continuous_const.sub (continuous_id.mul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall h)

/-- Addition of a real sequence to an `EReal` sequence is continuous. -/
private theorem tendsto_add_coe {ι : Type*} {l : Filter ι} {a : ι → EReal} {b : ι → ℝ}
    {A : EReal} {B : ℝ} (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    Tendsto (fun i ↦ a i + (b i : EReal)) l (𝓝 (A + B)) :=
  (EReal.continuousAt_add (p := (A, (B : EReal))) (.inr (EReal.coe_ne_bot B))
    (.inr (EReal.coe_ne_top B))).tendsto.comp (ha.prodMk_nhds (EReal.tendsto_coe.2 hb))

/-! ### Fréchet subgradients -/

/-- At a point with a Fréchet subgradient, the value of `f` is a real number. -/
theorem HasFrechetSubgradientAt.exists_coe (h : HasFrechetSubgradientAt f u x) :
    ∃ r : ℝ, f x = r :=
  ⟨(f x).toReal, (EReal.coe_toReal h.mem_effectiveDomain.ne h.bot_lt.ne').symm⟩

/-- The Fréchet subgradient inequality when `f x` is the real number `r`. -/
theorem hasFrechetSubgradientAt_iff_of_eq_coe {r : ℝ} (hr : f x = r) :
    HasFrechetSubgradientAt f u x ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, ((r + ⟪y - x, u⟫_ℝ - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := by
  simp only [hasFrechetSubgradientAt_iff, hr, mem_effectiveDomain, EReal.coe_lt_top,
    EReal.bot_lt_coe, true_and, ← EReal.coe_add, add_sub_assoc]

/-- Fréchet subgradients of a real valued function. -/
theorem hasFrechetSubgradientAt_coe_iff {f : H → ℝ} :
    HasFrechetSubgradientAt (fun y ↦ (f y : EReal)) u x ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, f x + ⟪y - x, u⟫_ℝ - ε * ‖y - x‖ ≤ f y := by
  rw [hasFrechetSubgradientAt_iff_of_eq_coe (f := fun y ↦ (f y : EReal)) rfl]
  simp only [EReal.coe_le_coe_iff]

/-- The Fréchet inequality at one point `y ≠ x`, as a bound on the difference quotient. -/
private theorem coe_sub_le_iff_le_div {z : EReal} {r i ε c : ℝ} (hc : 0 < c) :
    ((r + i - ε * c : ℝ) : EReal) ≤ z ↔ ((-ε : ℝ) : EReal) ≤ (z - r - i) / c := by
  have hc' : (0 : EReal) < c := EReal.coe_pos.2 hc
  induction z using EReal.rec with
  | bot =>
    simp only [EReal.bot_sub, EReal.bot_div_of_pos_ne_top hc' (EReal.coe_ne_top c), le_bot_iff,
      EReal.coe_ne_bot]
  | top => simp [EReal.top_div_of_pos_ne_top hc' (EReal.coe_ne_top c)]
  | coe z =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff, le_div_iff₀ hc]
    constructor <;> intro h <;> linarith

/-- The Fréchet subgradient inequality as a lower limit of difference quotients, the form 8(4) of
[RW, Definition 8.3][RW]: `liminf_{y → x, y ≠ x} (f y - f x - ⟪y - x, u⟫) / ‖y - x‖ ≥ 0`. -/
theorem hasFrechetSubgradientAt_iff_le_liminf :
    HasFrechetSubgradientAt f u x ↔ x ∈ effectiveDomain f ∧ ⊥ < f x ∧
      0 ≤ liminf (fun y ↦ (f y - f x - ((⟪y - x, u⟫_ℝ : ℝ) : EReal)) / ((‖y - x‖ : ℝ) : EReal))
        (𝓝[≠] x) := by
  refine ⟨fun h ↦ ⟨h.mem_effectiveDomain, h.bot_lt, ?_⟩, fun ⟨hx, hb, h⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := h.exists_coe
    rw [hasFrechetSubgradientAt_iff_of_eq_coe hr] at h
    rw [le_liminf_iff]
    intro y' hy'
    obtain ⟨t, hyt, ht0⟩ := EReal.lt_iff_exists_real_btwn.1 hy'
    have ht0' : t < 0 := EReal.coe_lt_coe_iff.1 ht0
    filter_upwards [nhdsWithin_le_nhds (h (-t / 2) (by linarith)), self_mem_nhdsWithin]
      with y hy hyx
    have hc : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    rw [hr]
    refine hyt.trans_le (le_trans (EReal.coe_le_coe_iff.2 (by linarith : t ≤ -(-t / 2)))
      ((coe_sub_le_iff_le_div hc).1 hy))
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨_, (EReal.coe_toReal hx.ne hb.ne').symm⟩
    rw [hasFrechetSubgradientAt_iff_of_eq_coe hr]
    intro ε hε
    have h' := (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).1 h ((-ε : ℝ) : EReal)
      (EReal.coe_lt_coe_iff.2 (by linarith))
    rw [eventually_nhdsWithin_iff] at h'
    filter_upwards [h'] with y hy
    by_cases hyx : y = x
    · subst hyx
      simp [hr]
    · have hc : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      have hy' := (hy hyx).le
      rw [hr] at hy'
      exact (coe_sub_le_iff_le_div hc).2 hy'

/-- A (convex) subgradient is a Fréchet subgradient, for every `f`. -/
theorem HasSubgradientAt.hasFrechetSubgradientAt (h : HasSubgradientAt f u x) :
    HasFrechetSubgradientAt f u x := by
  refine ⟨h.mem_effectiveDomain, h.bot_lt, fun ε hε ↦ Eventually.of_forall fun y ↦ ?_⟩
  refine le_trans ?_ (h.le y)
  gcongr
  exact sub_le_self _ (by positivity)

/-- The Fréchet subdifferential contains the subdifferential of convex analysis. -/
theorem subdifferential_subset_frechetSubdifferential (f : H → EReal) (x : H) :
    subdifferential f x ⊆ frechetSubdifferential f x :=
  fun _ h ↦ HasSubgradientAt.hasFrechetSubgradientAt h

/-- **Fermat's rule** [RW, Theorem 10.1][RW]: at a local minimum where `f` is finite,
`0 ∈ ∂̂f x` (there for proper `f`; here only `f x` needs to be finite). -/
theorem IsLocalMin.hasFrechetSubgradientAt_zero (h : IsLocalMin f x)
    (hx : x ∈ effectiveDomain f) (hbot : ⊥ < f x) : HasFrechetSubgradientAt f 0 x := by
  refine ⟨hx, hbot, fun ε hε ↦ h.mono fun y hy ↦ le_trans ?_ hy⟩
  refine add_le_of_nonpos_right ?_
  rw [inner_zero_right, zero_sub, EReal.coe_nonpos, neg_nonpos]
  positivity

/-- If `⟪y - x, w⟫ ≤ ε ‖y - x‖` near `x` for every `ε > 0`, then `w = 0`. -/
private theorem eq_zero_of_forall_eventually_inner_le {w : H}
    (h : ∀ ε > 0, ∀ᶠ y in 𝓝 x, ⟪y - x, w⟫_ℝ ≤ ε * ‖y - x‖) : w = 0 := by
  by_contra hw
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hline : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) :=
    (tendsto_add_smul x w).comp (tendsto_const_nhds.prodMk tendsto_id)
  obtain ⟨t, ht, ht0⟩ :=
    ((hline.eventually (h (‖w‖ / 2) (half_pos hpos))).and
      self_mem_nhdsWithin).exists
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (le_of_lt ht0)] at ht
  have : t * ‖w‖ ^ 2 > 0 := by positivity
  nlinarith

/-- The only Fréchet subgradient of a constant function is `0`. -/
@[simp]
theorem frechetSubdifferential_const (c : ℝ) (x : H) :
    frechetSubdifferential (fun _ ↦ (c : EReal)) x = {0} := by
  ext w
  rw [mem_frechetSubdifferential,
    hasFrechetSubgradientAt_iff_of_eq_coe (f := fun _ ↦ (c : EReal)) rfl, mem_singleton_iff]
  constructor
  · intro h
    refine eq_zero_of_forall_eventually_inner_le fun ε hε ↦ (h ε hε).mono fun y hy ↦ ?_
    rw [EReal.coe_le_coe_iff] at hy
    linarith
  · rintro rfl ε hε
    refine Eventually.of_forall fun y ↦ EReal.coe_le_coe_iff.2 ?_
    rw [inner_zero_right, add_zero]
    exact sub_le_self _ (by positivity)

/-- **Sum rule** for Fréchet subgradients: `∂̂f x + ∂̂g x ⊆ ∂̂(f + g) x`, for every `f`, `g`. -/
theorem HasFrechetSubgradientAt.add (hf : HasFrechetSubgradientAt f u x)
    (hg : HasFrechetSubgradientAt g v x) :
    HasFrechetSubgradientAt (fun y ↦ f y + g y) (u + v) x := by
  obtain ⟨r, hr⟩ := hf.exists_coe
  obtain ⟨s, hs⟩ := hg.exists_coe
  rw [hasFrechetSubgradientAt_iff_of_eq_coe hr] at hf
  rw [hasFrechetSubgradientAt_iff_of_eq_coe hs] at hg
  rw [hasFrechetSubgradientAt_iff_of_eq_coe (r := r + s) (by rw [hr, hs, EReal.coe_add])]
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with y hfy hgy
  refine le_trans (le_of_eq ?_) (add_le_add hfy hgy)
  rw [← EReal.coe_add, inner_add_right]
  congr 1
  ring

/-- A Fréchet subgradient `u` of `φ` and a Fréchet subgradient `v` of `-φ` at the same point
satisfy `v = -u`, for real valued `φ`. -/
theorem HasFrechetSubgradientAt.eq_neg_of_neg {φ : H → ℝ}
    (hu : HasFrechetSubgradientAt (fun y ↦ (φ y : EReal)) u x)
    (hv : HasFrechetSubgradientAt (fun y ↦ ((-φ y : ℝ) : EReal)) v x) : v = -u := by
  have h := hu.add hv
  have e : (fun y ↦ (φ y : EReal) + ((-φ y : ℝ) : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) := by
    funext y
    rw [← EReal.coe_add, add_neg_cancel]
  rw [e, ← mem_frechetSubdifferential, frechetSubdifferential_const, mem_singleton_iff] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, h]

/-- The **closedness** of the Fréchet subdifferential [RW, Theorem 8.6][RW] (there in `ℝⁿ`). -/
theorem isClosed_frechetSubdifferential (f : H → EReal) (x : H) :
    IsClosed (frechetSubdifferential f x) := by
  refine isClosed_of_closure_subset fun u hu ↦ ?_
  obtain ⟨w₀, hw₀, -⟩ := Metric.mem_closure_iff.1 hu 1 one_pos
  obtain ⟨r, hr⟩ := HasFrechetSubgradientAt.exists_coe hw₀
  rw [mem_frechetSubdifferential, hasFrechetSubgradientAt_iff_of_eq_coe hr]
  intro ε hε
  obtain ⟨w, hw, hwu⟩ := Metric.mem_closure_iff.1 hu (ε / 2) (half_pos hε)
  rw [mem_frechetSubdifferential, hasFrechetSubgradientAt_iff_of_eq_coe hr] at hw
  filter_upwards [hw (ε / 2) (half_pos hε)] with y hy
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hy
  have h1 : ⟪y - x, u - w⟫_ℝ ≤ ‖y - x‖ * (ε / 2) := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    exact hwu.le
  rw [inner_sub_right] at h1
  linarith

/-- The **convexity** of the Fréchet subdifferential [RW, Theorem 8.6][RW] (there in `ℝⁿ`). -/
theorem convex_frechetSubdifferential (f : H → EReal) (x : H) :
    Convex ℝ (frechetSubdifferential f x) := by
  intro u hu w hw a b ha hb hab
  obtain ⟨r, hr⟩ := HasFrechetSubgradientAt.exists_coe hu
  rw [mem_frechetSubdifferential, hasFrechetSubgradientAt_iff_of_eq_coe hr] at hu hw ⊢
  intro ε hε
  filter_upwards [hu ε hε, hw ε hε] with y huy hwy
  refine le_trans ?_ (max_le huy hwy)
  rw [← Monotone.map_max EReal.coe_strictMono.monotone, EReal.coe_le_coe_iff]
  set A := r + ⟪y - x, u⟫_ℝ - ε * ‖y - x‖
  set B := r + ⟪y - x, w⟫_ℝ - ε * ‖y - x‖
  have e : r + ⟪y - x, a • u + b • w⟫_ℝ - ε * ‖y - x‖ = a * A + b * B := by
    simp only [A, B, inner_add_right, real_inner_smul_right]
    linear_combination (r - ε * ‖y - x‖) * hab.symm
  rw [e]
  calc a * A + b * B ≤ a * max A B + b * max A B := by gcongr <;> simp
    _ = max A B := by rw [← add_mul, hab, one_mul]

/-! ### The limiting subdifferential -/

/-- The graph of `∂̂f` together with the values of `f`, the set whose closure gives `∂_L f`. -/
private def frechetGraph (f : H → EReal) : Set (H × EReal × H) :=
  {p | p.2.1 = f p.1 ∧ HasFrechetSubgradientAt f p.2.2 p.1}

/-- The limiting subdifferential as a closure: `u ∈ ∂_L f x` iff `f x` is finite and
`(x, f x, u)` lies in the closure of `{(y, f y, w) | w ∈ ∂̂f y}` in `H × EReal × H`. -/
theorem mem_limitingSubdifferential_iff_mem_closure :
    u ∈ limitingSubdifferential f x ↔ x ∈ effectiveDomain f ∧ ⊥ < f x ∧
      (x, f x, u) ∈ closure {p : H × EReal × H | p.2.1 = f p.1 ∧
        HasFrechetSubgradientAt f p.2.2 p.1} := by
  change _ ↔ _ ∧ _ ∧ (x, f x, u) ∈ closure (frechetGraph f)
  rw [mem_limitingSubdifferential, mem_closure_iff_seq_limit]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, us, hx, hfx, hu, hlim⟩
    exact ⟨fun k ↦ (xs k, f (xs k), us k), fun k ↦ ⟨rfl, hu k⟩,
      hx.prodMk_nhds (hfx.prodMk_nhds hlim)⟩
  · rintro ⟨p, hp, hlim⟩
    refine ⟨fun k ↦ (p k).1, fun k ↦ (p k).2.2, (continuous_fst.tendsto _).comp hlim, ?_,
      fun k ↦ (hp k).2, (continuous_snd.snd.tendsto _).comp hlim⟩
    have h := (continuous_snd.fst.tendsto _).comp hlim
    refine h.congr fun k ↦ ?_
    exact (hp k).1

/-- `∂̂f x ⊆ ∂_L f x` [RW, Theorem 8.6][RW]. -/
theorem HasFrechetSubgradientAt.mem_limitingSubdifferential (h : HasFrechetSubgradientAt f u x) :
    u ∈ limitingSubdifferential f x :=
  ⟨h.mem_effectiveDomain, h.bot_lt, fun _ ↦ x, fun _ ↦ u, tendsto_const_nhds, tendsto_const_nhds,
    fun _ ↦ h, tendsto_const_nhds⟩

/-- `∂̂f x ⊆ ∂_L f x` [RW, Theorem 8.6][RW]. -/
theorem frechetSubdifferential_subset_limitingSubdifferential (f : H → EReal) (x : H) :
    frechetSubdifferential f x ⊆ limitingSubdifferential f x :=
  fun _ h ↦ HasFrechetSubgradientAt.mem_limitingSubdifferential h

/-- At a point with a limiting subgradient, the value of `f` is a real number. -/
theorem exists_coe_of_mem_limitingSubdifferential (h : u ∈ limitingSubdifferential f x) :
    ∃ r : ℝ, f x = r :=
  ⟨(f x).toReal, (EReal.coe_toReal h.1.ne h.2.1.ne').symm⟩

/-- **Closed graph of `∂_L f` along `f`-attentive convergence** [RW, Proposition 8.7][RW]: if
`x i → x`, `f (x i) → f x`, `u i ∈ ∂_L f (x i)` and `u i → u`, and `f x` is finite, then
`u ∈ ∂_L f x` ([BST, Remark 2.1][BolteSabachTeboulle2014]; there in `ℝⁿ`, here in a real inner
product space). Any filter is allowed, so this applies to sequences and to subsequences. -/
theorem mem_limitingSubdifferential_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {xs us : ι → H} (hx : x ∈ effectiveDomain f) (hbot : ⊥ < f x)
    (hxs : Tendsto xs l (𝓝 x)) (hfx : Tendsto (fun i ↦ f (xs i)) l (𝓝 (f x)))
    (hus : Tendsto us l (𝓝 u)) (hmem : ∀ᶠ i in l, us i ∈ limitingSubdifferential f (xs i)) :
    u ∈ limitingSubdifferential f x := by
  simp only [mem_limitingSubdifferential_iff_mem_closure] at hmem ⊢
  refine ⟨hx, hbot, isClosed_closure.mem_of_tendsto (hxs.prodMk_nhds (hfx.prodMk_nhds hus)) ?_⟩
  exact hmem.mono fun i hi ↦ closure_closure (s := frechetGraph f) ▸ hi.2.2

/-- The closed graph of `∂_L f` along `f`-attentive convergence
(`ConvexAnalysis.mem_limitingSubdifferential_of_tendsto`), with `f x = r` real as hypothesis. -/
theorem mem_limitingSubdifferential_of_tendsto_of_eq_coe {ι : Type*} {l : Filter ι} [l.NeBot]
    {xs us : ι → H} {r : ℝ} (hr : f x = r) (hxs : Tendsto xs l (𝓝 x))
    (hfx : Tendsto (fun i ↦ f (xs i)) l (𝓝 (r : EReal))) (hus : Tendsto us l (𝓝 u))
    (hmem : ∀ᶠ i in l, us i ∈ limitingSubdifferential f (xs i)) :
    u ∈ limitingSubdifferential f x :=
  mem_limitingSubdifferential_of_tendsto (by rw [mem_effectiveDomain, hr]; exact EReal.coe_lt_top r)
    (by rw [hr]; exact EReal.bot_lt_coe r) hxs (hr ▸ hfx) hus hmem

/-- The Fréchet form of the closed graph: limits of Fréchet subgradients along `f`-attentive
convergence are limiting subgradients. -/
theorem mem_limitingSubdifferential_of_tendsto_of_frechet {ι : Type*} {l : Filter ι} [l.NeBot]
    {xs us : ι → H} (hx : x ∈ effectiveDomain f) (hbot : ⊥ < f x)
    (hxs : Tendsto xs l (𝓝 x)) (hfx : Tendsto (fun i ↦ f (xs i)) l (𝓝 (f x)))
    (hus : Tendsto us l (𝓝 u)) (hmem : ∀ᶠ i in l, HasFrechetSubgradientAt f (us i) (xs i)) :
    u ∈ limitingSubdifferential f x :=
  mem_limitingSubdifferential_of_tendsto hx hbot hxs hfx hus
    (hmem.mono fun _ h ↦ h.mem_limitingSubdifferential)

/-- The limiting subdifferential is closed [RW, Theorem 8.6][RW] (there in `ℝⁿ`). -/
theorem isClosed_limitingSubdifferential (f : H → EReal) (x : H) :
    IsClosed (limitingSubdifferential f x) := by
  by_cases hfin : x ∈ effectiveDomain f ∧ ⊥ < f x
  · have e : limitingSubdifferential f x = (fun u ↦ (x, f x, u)) ⁻¹' closure (frechetGraph f) := by
      ext u
      rw [mem_limitingSubdifferential_iff_mem_closure, mem_preimage]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hfin.1, hfin.2, h⟩⟩
    rw [e]
    exact isClosed_closure.preimage
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  · convert isClosed_empty
    exact eq_empty_iff_forall_notMem.2 fun u hu ↦ hfin ⟨hu.1, hu.2.1⟩

/-- **Fermat's rule** [RW, Theorem 10.1][RW]: a local minimum where `f` is finite is a critical
point (there for proper `f`; here only `f x` needs to be finite). -/
theorem IsLocalMin.isCriticalPoint (h : IsLocalMin f x) (hx : x ∈ effectiveDomain f)
    (hbot : ⊥ < f x) : IsCriticalPoint f x :=
  (IsLocalMin.hasFrechetSubgradientAt_zero h hx hbot).mem_limitingSubdifferential

/-- The distance from `0` to `∂_L f x` (`⊤` if `∂_L f x = ∅`) is at most the norm of any limiting
subgradient. -/
theorem infEDist_zero_limitingSubdifferential_le (h : u ∈ limitingSubdifferential f x) :
    infEDist 0 (limitingSubdifferential f x) ≤ ‖u‖ₑ := by
  simpa [eDist_eq_eNorm_sub] using infEDist_le_edist_of_mem (x := (0 : H)) h

/-- `x` is a critical point iff the distance from `0` to `∂_L f x` is `0`, because `∂_L f x` is
closed. -/
theorem isCriticalPoint_iff_infEDist_eq_zero :
    IsCriticalPoint f x ↔ infEDist 0 (limitingSubdifferential f x) = 0 := by
  rw [IsCriticalPoint, ← mem_closure_iff_infEDist_zero,
    (isClosed_limitingSubdifferential f x).closure_eq]

/-- The distance from `0` to `∂_L f x` is at least `r` iff every limiting subgradient has norm at
least `r`. -/
theorem ofReal_le_infEDist_zero_limitingSubdifferential_iff {r : ℝ} :
    ENNReal.ofReal r ≤ infEDist 0 (limitingSubdifferential f x) ↔
      ∀ u ∈ limitingSubdifferential f x, r ≤ ‖u‖ := by
  rw [le_infEDist]
  refine forall₂_congr fun u _ ↦ ?_
  rw [edist_comm, edist_zero_right, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)

/-! ### Convex functions -/

/-- For a convex `f`, the Fréchet subgradients are the subgradients of convex analysis
[RW, Proposition 8.12][RW]. -/
theorem ConvexFun.hasFrechetSubgradientAt_iff (hf : ConvexFun f) :
    HasFrechetSubgradientAt f u x ↔ HasSubgradientAt f u x := by
  refine ⟨fun h ↦ ?_, HasSubgradientAt.hasFrechetSubgradientAt⟩
  obtain ⟨r, hr⟩ := h.exists_coe
  refine (hasSubgradientAt_iff_of_eq_coe hr).2 fun y ↦ ?_
  refine coe_le_of_forall_sub_mul_le (c := ‖y - x‖) fun ε hε ↦ ?_
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f x + ((t * (⟪y - x, u⟫_ℝ - ε * ‖y - x‖) : ℝ) : EReal) ≤
      f (x + t • (y - x)) := by
    have hline : Tendsto (fun t : ℝ ↦ x + t • (y - x)) (𝓝[>] 0) (𝓝 x) :=
      (tendsto_add_smul x (y - x)).comp (tendsto_const_nhds.prodMk tendsto_id)
    filter_upwards [hline.eventually (h.eventually_le ε hε),
      self_mem_nhdsWithin] with t ht ht0
    refine le_trans (le_of_eq ?_) ht
    rw [add_sub_cancel_left, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg (le_of_lt ht0)]
    congr 2
    ring
  have h1 := hf.forall_le_of_eventually_le h.mem_effectiveDomain hev 1 one_pos
  rw [one_smul, add_sub_cancel, one_mul, hr, ← EReal.coe_add] at h1
  rwa [add_sub_assoc]

/-- For a convex `f`, `∂̂f x = ∂f x` [RW, Proposition 8.12][RW] (there for proper `f`; here no
further hypothesis is needed). -/
theorem ConvexFun.frechetSubdifferential_eq (hf : ConvexFun f) (x : H) :
    frechetSubdifferential f x = subdifferential f x := by
  ext u
  exact hf.hasFrechetSubgradientAt_iff

/-- For a convex `f`, `∂_L f x = ∂f x` [RW, Proposition 8.12][RW] (there for proper `f`; here no
hypothesis is needed). -/
theorem ConvexFun.limitingSubdifferential_eq (hf : ConvexFun f) (x : H) :
    limitingSubdifferential f x = subdifferential f x := by
  refine Subset.antisymm (fun u hu ↦ ?_) fun u hu ↦
    (HasSubgradientAt.hasFrechetSubgradientAt hu).mem_limitingSubdifferential
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu
  obtain ⟨-, -, xs, us, hxs, hfx, hus, hlim⟩ := hu
  refine (hasSubgradientAt_iff_of_eq_coe hr).2 fun y ↦ ?_
  have hlim' : Tendsto (fun k ↦ f (xs k) + ((⟪y - xs k, us k⟫_ℝ : ℝ) : EReal)) atTop
      (𝓝 (f x + ((⟪y - x, u⟫_ℝ : ℝ) : EReal))) :=
    tendsto_add_coe hfx (((tendsto_const_nhds.sub hxs).inner hlim))
  rw [hr, ← EReal.coe_add] at hlim'
  exact le_of_tendsto' hlim' fun k ↦ (hf.hasFrechetSubgradientAt_iff.1 (hus k)).le y

/-- For a convex `f`, the critical points are the points with `0 ∈ ∂f x`, so the minimizers
where `f` is finite (`ConvexAnalysis.hasSubgradientAt_zero_iff`). -/
theorem ConvexFun.isCriticalPoint_iff (hf : ConvexFun f) :
    IsCriticalPoint f x ↔ HasSubgradientAt f 0 x := by
  rw [IsCriticalPoint, hf.limitingSubdifferential_eq, mem_subdifferential]

/-! ### Scaling -/

/-- Fréchet subgradients of `c f` for `c > 0`: `c u ∈ ∂̂(c f) x ↔ u ∈ ∂̂f x`. -/
theorem hasFrechetSubgradientAt_const_mul_iff {c : ℝ} (hc : 0 < c) :
    HasFrechetSubgradientAt (fun y ↦ (c : EReal) * f y) (c • u) x ↔
      HasFrechetSubgradientAt f u x := by
  constructor
  · intro h
    have hx : x ∈ effectiveDomain f := (coe_mul_lt_top_iff hc).1 h.mem_effectiveDomain
    have hb : ⊥ < f x := (bot_lt_coe_mul_iff hc).1 h.bot_lt
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨_, (EReal.coe_toReal hx.ne hb.ne').symm⟩
    have hr' : (c : EReal) * f x = ((c * r : ℝ) : EReal) := by rw [hr, EReal.coe_mul]
    rw [hasFrechetSubgradientAt_iff_of_eq_coe (f := fun y ↦ (c : EReal) * f y) hr'] at h
    rw [hasFrechetSubgradientAt_iff_of_eq_coe hr]
    intro ε hε
    filter_upwards [h (c * ε) (mul_pos hc hε)] with y hy
    rw [← coe_mul_le_coe_mul_iff hc, ← EReal.coe_mul]
    refine le_trans (le_of_eq ?_) hy
    rw [real_inner_smul_right]
    congr 1
    ring
  · intro h
    obtain ⟨r, hr⟩ := h.exists_coe
    have hr' : (c : EReal) * f x = ((c * r : ℝ) : EReal) := by rw [hr, EReal.coe_mul]
    rw [hasFrechetSubgradientAt_iff_of_eq_coe (f := fun y ↦ (c : EReal) * f y) hr']
    rw [hasFrechetSubgradientAt_iff_of_eq_coe hr] at h
    intro ε hε
    filter_upwards [h (ε / c) (div_pos hε hc)] with y hy
    refine le_trans (le_of_eq ?_) ((coe_mul_le_coe_mul_iff hc).2 hy)
    rw [← EReal.coe_mul, real_inner_smul_right]
    congr 1
    field_simp

/-- **Scaling** of the Fréchet subdifferential: `∂̂(c f) x = c • ∂̂f x` for `c > 0`. -/
theorem frechetSubdifferential_const_mul {c : ℝ} (hc : 0 < c) (f : H → EReal) (x : H) :
    frechetSubdifferential (fun y ↦ (c : EReal) * f y) x = c • frechetSubdifferential f x := by
  ext u
  rw [mem_smul_set]
  constructor
  · intro h
    refine ⟨c⁻¹ • u, ?_, smul_inv_smul₀ hc.ne' u⟩
    rw [mem_frechetSubdifferential, ← hasFrechetSubgradientAt_const_mul_iff hc,
      smul_inv_smul₀ hc.ne']
    exact h
  · rintro ⟨v, hv, rfl⟩
    exact (hasFrechetSubgradientAt_const_mul_iff hc).2 hv

/-- `c u ∈ ∂_L(c f) x` for `u ∈ ∂_L f x` and `c > 0`. -/
theorem smul_mem_limitingSubdifferential_const_mul {c : ℝ} (hc : 0 < c)
    (hu : u ∈ limitingSubdifferential f x) :
    c • u ∈ limitingSubdifferential (fun y ↦ (c : EReal) * f y) x := by
  obtain ⟨hx, hb, xs, us, hxs, hfx, hus, hlim⟩ := hu
  refine ⟨(coe_mul_lt_top_iff hc).2 hx, (bot_lt_coe_mul_iff hc).2 hb, xs, fun k ↦ c • us k, hxs,
    ?_, fun k ↦ (hasFrechetSubgradientAt_const_mul_iff hc).2 (hus k), hlim.const_smul c⟩
  have := ((mulOrderIso hc).continuous.tendsto (f x)).comp hfx
  simpa [Function.comp_def, mulOrderIso_apply] using this

/-- **Scaling** of the limiting subdifferential: `∂_L(c f) x = c • ∂_L f x` for `c > 0`. -/
theorem limitingSubdifferential_const_mul {c : ℝ} (hc : 0 < c) (f : H → EReal) (x : H) :
    limitingSubdifferential (fun y ↦ (c : EReal) * f y) x = c • limitingSubdifferential f x := by
  ext u
  rw [mem_smul_set]
  constructor
  · intro h
    refine ⟨c⁻¹ • u, ?_, smul_inv_smul₀ hc.ne' u⟩
    have h2 := smul_mem_limitingSubdifferential_const_mul (inv_pos.2 hc) h
    have e : (fun y ↦ ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * f y)) = f := by
      funext y
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
    rwa [e] at h2
  · rintro ⟨v, hv, rfl⟩
    exact smul_mem_limitingSubdifferential_const_mul hc hv

/-! ### Sums with smooth functions -/

section Smooth

variable [CompleteSpace H] {φ : H → ℝ} {φ' : H}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- `f + φ - φ = f` for a real valued `φ`. -/
private theorem add_coe_add_neg_eq (f : H → EReal) (φ : H → ℝ) :
    (fun y ↦ (f y + (φ y : EReal)) + ((-φ y : ℝ) : EReal)) = f := by
  funext y
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

/-- The gradient of `-φ`. -/
private theorem hasGradientAt_neg' (h : HasGradientAt φ φ' x) :
    HasGradientAt (fun y ↦ -φ y) (-φ') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.1 h).neg

/-- The gradient of a function differentiable at `x` is a Fréchet subgradient
[RW, Exercise 8.8][RW]. -/
theorem HasGradientAt.hasFrechetSubgradientAt (hφ : HasGradientAt φ φ' x) :
    HasFrechetSubgradientAt (fun y ↦ (φ y : EReal)) φ' x := by
  rw [hasFrechetSubgradientAt_coe_iff]
  intro ε hε
  filter_upwards [(hasGradientAt_iff_isLittleO.1 hφ).def hε] with y hy
  rw [Real.norm_eq_abs, real_inner_comm] at hy
  have := neg_abs_le (φ y - φ x - ⟪y - x, φ'⟫_ℝ)
  linarith

/-- `φ` has the gradient `φ'` at `x` iff `φ'` is a Fréchet subgradient of `φ` and `-φ'` one of
`-φ` (a regular lower and upper subgradient, [RW, Chapter 8][RW], after Proposition 8.7). -/
theorem hasGradientAt_iff_hasFrechetSubgradientAt :
    HasGradientAt φ φ' x ↔ HasFrechetSubgradientAt (fun y ↦ (φ y : EReal)) φ' x ∧
      HasFrechetSubgradientAt (fun y ↦ ((-φ y : ℝ) : EReal)) (-φ') x := by
  refine ⟨fun h ↦ ⟨HasGradientAt.hasFrechetSubgradientAt h,
    HasGradientAt.hasFrechetSubgradientAt (hasGradientAt_neg' h)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [hasFrechetSubgradientAt_coe_iff] at h1
  rw [hasFrechetSubgradientAt_iff_of_eq_coe (f := fun y ↦ ((-φ y : ℝ) : EReal)) rfl] at h2
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h1 c hc, h2 c hc] with y hy1 hy2
  rw [EReal.coe_le_coe_iff, inner_neg_right] at hy2
  rw [Real.norm_eq_abs, abs_le, real_inner_comm]
  constructor <;> linarith

/-- **Sum rule with a differentiable function** [RW, Exercise 8.8][RW]:
`∂̂(f + φ) x = ∂̂f x + ∇φ x` for `φ` differentiable at `x`, for every `f` (there for `φ` smooth
near `x`; here differentiability at `x` suffices). -/
theorem frechetSubdifferential_add_coe_of_hasGradientAt (f : H → EReal)
    (hφ : HasGradientAt φ φ' x) :
    frechetSubdifferential (fun y ↦ f y + φ y) x = frechetSubdifferential f x + {φ'} := by
  ext u
  rw [add_singleton, mem_image]
  constructor
  · intro h
    refine ⟨u - φ', ?_, sub_add_cancel u φ'⟩
    have h2 := HasFrechetSubgradientAt.add h
      (HasGradientAt.hasFrechetSubgradientAt (hasGradientAt_neg' hφ))
    rwa [add_coe_add_neg_eq, ← sub_eq_add_neg] at h2
  · rintro ⟨v, hv, rfl⟩
    exact HasFrechetSubgradientAt.add hv (HasGradientAt.hasFrechetSubgradientAt hφ)

/-- Where `φ` is differentiable, `∂̂φ x = {∇φ x}` [RW, Exercise 8.8][RW]. -/
theorem frechetSubdifferential_coe_of_hasGradientAt (hφ : HasGradientAt φ φ' x) :
    frechetSubdifferential (fun y ↦ (φ y : EReal)) x = {φ'} := by
  have h := frechetSubdifferential_add_coe_of_hasGradientAt (fun _ ↦ ((0 : ℝ) : EReal)) hφ
  have e : (fun y ↦ ((0 : ℝ) : EReal) + (φ y : EReal)) = fun y ↦ (φ y : EReal) := by
    funext y
    rw [EReal.coe_zero, zero_add]
  rwa [e, frechetSubdifferential_const, singleton_add_singleton, zero_add] at h

/-- Where `φ` is differentiable, `∂̂φ x = {∇φ x}` [RW, Exercise 8.8][RW]. -/
theorem frechetSubdifferential_coe_of_differentiableAt (hφ : DifferentiableAt ℝ φ x) :
    frechetSubdifferential (fun y ↦ (φ y : EReal)) x = {∇ φ x} :=
  frechetSubdifferential_coe_of_hasGradientAt hφ.hasGradientAt

/-- `u + ∇φ x ∈ ∂_L(f + φ) x` for `u ∈ ∂_L f x`, if `φ` has a gradient near `x` that is
continuous at `x`. -/
theorem add_mem_limitingSubdifferential_add_coe {φ' : H → H}
    (hφ : ∀ᶠ y in 𝓝 x, HasGradientAt φ (φ' y) y) (hφ' : ContinuousAt φ' x)
    (hu : u ∈ limitingSubdifferential f x) :
    u + φ' x ∈ limitingSubdifferential (fun y ↦ f y + φ y) x := by
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu
  obtain ⟨-, -, xs, us, hxs, hfx, hus, hlim⟩ := hu
  have hfin : f x + (φ x : EReal) = ((r + φ x : ℝ) : EReal) := by rw [hr, EReal.coe_add]
  refine mem_limitingSubdifferential_of_tendsto_of_frechet (xs := xs)
    (us := fun k ↦ us k + φ' (xs k)) ?_ ?_ hxs ?_ (hlim.add (hφ'.tendsto.comp hxs)) ?_
  · change f x + (φ x : EReal) < ⊤
    rw [hfin]
    exact EReal.coe_lt_top _
  · rw [hfin]
    exact EReal.bot_lt_coe _
  · exact tendsto_add_coe hfx (hφ.self_of_nhds.continuousAt.tendsto.comp hxs)
  · filter_upwards [hxs.eventually hφ] with k hk
    exact (hus k).add (HasGradientAt.hasFrechetSubgradientAt hk)

/-- **Sum rule with a `C¹` function** [RW, Exercise 8.8][RW]: `∂_L(f + φ) x = ∂_L f x + ∇φ x`
if `φ` has a gradient `φ'` near `x` that is continuous at `x`, for every `f` (there for `φ` smooth
near `x`). -/
theorem limitingSubdifferential_add_coe_of_hasGradientAt (f : H → EReal) {φ' : H → H}
    (hφ : ∀ᶠ y in 𝓝 x, HasGradientAt φ (φ' y) y) (hφ' : ContinuousAt φ' x) :
    limitingSubdifferential (fun y ↦ f y + φ y) x = limitingSubdifferential f x + {φ' x} := by
  ext u
  rw [add_singleton, mem_image]
  constructor
  · intro h
    refine ⟨u - φ' x, ?_, sub_add_cancel u (φ' x)⟩
    have h2 := add_mem_limitingSubdifferential_add_coe (φ := fun y ↦ -φ y) (φ' := fun y ↦ -φ' y)
      (hφ.mono fun y hy ↦ hasGradientAt_neg' hy) hφ'.neg h
    rwa [add_coe_add_neg_eq, ← sub_eq_add_neg] at h2
  · rintro ⟨v, hv, rfl⟩
    exact add_mem_limitingSubdifferential_add_coe hφ hφ' hv

/-- **Sum rule with a `C¹` function** [RW, Exercise 8.8][RW]:
`∂_L(f + φ) x = ∂_L f x + ∇φ x` for `φ` continuously differentiable near `x`. -/
theorem limitingSubdifferential_add_coe_of_contDiffAt (f : H → EReal) (hφ : ContDiffAt ℝ 1 φ x) :
    limitingSubdifferential (fun y ↦ f y + φ y) x = limitingSubdifferential f x + {∇ φ x} :=
  limitingSubdifferential_add_coe_of_hasGradientAt f
    ((hφ.eventually (by simp)).mono fun _ hy ↦ (hy.differentiableAt one_ne_zero).hasGradientAt)
    ((InnerProductSpace.toDual ℝ H).symm.continuous.continuousAt.comp
      (hφ.continuousAt_fderiv one_ne_zero))

end Smooth

/-! ### Clarke's generalized gradient -/

/-- A Fréchet subgradient of a real valued `f` lies in Clarke's generalized gradient; no Lipschitz
hypothesis is needed. -/
theorem HasFrechetSubgradientAt.mem_clarkeSubdifferential {f : H → ℝ}
    (h : HasFrechetSubgradientAt (fun y ↦ (f y : EReal)) u x) :
    u ∈ clarkeSubdifferential f x := by
  rw [hasFrechetSubgradientAt_coe_iff] at h
  intro v
  refine le_trans ?_ (limsup_le_clarkeDeriv f x v)
  refine coe_le_of_forall_sub_mul_le (c := ‖v‖) fun ε hε ↦ ?_
  refine le_limsup_of_frequently_le (Eventually.frequently ?_)
  have hline : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
    (tendsto_add_smul x v).comp (tendsto_const_nhds.prodMk tendsto_id)
  filter_upwards [hline.eventually (h ε hε), self_mem_nhdsWithin]
    with t ht ht0
  rw [add_sub_cancel_left, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
    at ht
  rw [EReal.coe_le_coe_iff, le_div_iff₀ ht0]
  linarith

/-- **Limiting subgradients are Clarke subgradients**: `∂_L f x ⊆ ∂_C f x` for every real valued
`f` ([RW, Theorem 9.61][RW] for `f` Lipschitz near `x`, [RW, Theorem 8.49][RW] for general `f`).
The proof needs no Lipschitz hypothesis: Fréchet subgradients lie in `∂_C`, whose graph is closed.
For `f` not Lipschitz near `x`, `ConvexAnalysis.clarkeSubdifferential f x` is the set of `u` with
`⟪v, u⟫ ≤ f°(x; v)`, which contains Clarke's generalized gradient and can be larger (it is all of
`ℝ` at `0` for `√|x|`). -/
theorem limitingSubdifferential_coe_subset_clarkeSubdifferential (f : H → ℝ) (x : H) :
    limitingSubdifferential (fun y ↦ (f y : EReal)) x ⊆ clarkeSubdifferential f x := by
  rintro u ⟨-, -, xs, us, hxs, -, hus, hlim⟩
  exact mem_clarkeSubdifferential_of_tendsto hxs
    (fun _ ↦ ((continuous_const.inner continuous_id).tendsto u).comp hlim)
    (Eventually.of_forall fun k ↦ HasFrechetSubgradientAt.mem_clarkeSubdifferential (hus k))

/-- For a strictly differentiable `f`, `∂_L f x = {∇f x}` [RW, Theorem 9.18][RW]. -/
theorem limitingSubdifferential_coe_of_hasStrictFDerivAt [CompleteSpace H] {f : H → ℝ}
    {f' : H →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' x) :
    limitingSubdifferential (fun y ↦ (f y : EReal)) x =
      {(InnerProductSpace.toDual ℝ H).symm f'} := by
  refine Subset.antisymm ((limitingSubdifferential_coe_subset_clarkeSubdifferential f x).trans
    (clarkeSubdifferential_eq_singleton_of_hasStrictFDerivAt hf).subset) ?_
  rw [singleton_subset_iff]
  refine HasFrechetSubgradientAt.mem_limitingSubdifferential
    (HasGradientAt.hasFrechetSubgradientAt ?_)
  rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact hf.hasFDerivAt

/-- For `f` continuously differentiable near `x`, `∂_L f x = {∇f x}` [RW, Exercise 8.8][RW]. -/
theorem limitingSubdifferential_coe_of_contDiffAt [CompleteSpace H] {f : H → ℝ}
    (hf : ContDiffAt ℝ 1 f x) :
    limitingSubdifferential (fun y ↦ (f y : EReal)) x = {∇ f x} :=
  limitingSubdifferential_coe_of_hasStrictFDerivAt
    (hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)

/-- Limits of gradients at points `x k → x` are limiting subgradients, for `f` continuous at
`x`. -/
theorem gradientLimits_subset_limitingSubdifferential [CompleteSpace H] {f : H → ℝ}
    (hf : ContinuousAt f x) (S : Set H) :
    gradientLimits f x S ⊆ limitingSubdifferential (fun y ↦ (f y : EReal)) x := by
  rintro u ⟨xs, hxs, hd, hlim⟩
  exact mem_limitingSubdifferential_of_tendsto_of_frechet (EReal.coe_lt_top _)
    (EReal.bot_lt_coe _) hxs (EReal.tendsto_coe.2 (hf.tendsto.comp hxs)) hlim
    (Eventually.of_forall fun k ↦ HasGradientAt.hasFrechetSubgradientAt (hd k).2.hasGradientAt)

/-- **Clarke's generalized gradient is the convex hull of the limiting subdifferential**:
`∂_C f x = conv ∂_L f x` for `f` Lipschitz near `x` in finite dimension
[RW, Theorem 9.61][RW], from Clarke's theorem on limits of gradients
(`ConvexAnalysis.clarkeSubdifferential_eq_convexHull_gradientLimits`). -/
theorem clarkeSubdifferential_eq_convexHull_limitingSubdifferential [FiniteDimensional ℝ H]
    {f : H → ℝ} {K : ℝ≥0} {U : Set H} (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    clarkeSubdifferential f x =
      convexHull ℝ (limitingSubdifferential (fun y ↦ (f y : EReal)) x) := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  refine Subset.antisymm ?_ (convexHull_min
    (limitingSubdifferential_coe_subset_clarkeSubdifferential f x)
    (convex_clarkeSubdifferential f x))
  rw [clarkeSubdifferential_eq_convexHull_gradientLimits (μ := MeasureTheory.Measure.addHaar) hU hf
    (S := ∅) MeasureTheory.measure_empty]
  exact convexHull_mono
    (gradientLimits_subset_limitingSubdifferential (hf.continuousOn.continuousAt hU) ∅)

/-- For `f` Lipschitz with constant `K` near `x`, every limiting subgradient has norm at most
`K` (through `∂_L f ⊆ ∂_C f`). -/
theorem norm_le_of_mem_limitingSubdifferential {f : H → ℝ} {K : ℝ≥0} {U : Set H} (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hu : u ∈ limitingSubdifferential (fun y ↦ (f y : EReal)) x) :
    ‖u‖ ≤ K :=
  norm_le_of_mem_clarkeSubdifferential hU hf
    (limitingSubdifferential_coe_subset_clarkeSubdifferential f x hu)

/-- For `f` Lipschitz near `x` in finite dimension, `∂_L f x` is nonempty, since its convex hull
is Clarke's generalized gradient. -/
theorem nonempty_limitingSubdifferential [FiniteDimensional ℝ H] {f : H → ℝ} {K : ℝ≥0}
    {U : Set H} (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    (limitingSubdifferential (fun y ↦ (f y : EReal)) x).Nonempty := by
  have h := nonempty_clarkeSubdifferential hU hf
  rwa [clarkeSubdifferential_eq_convexHull_limitingSubdifferential hU hf,
    convexHull_nonempty_iff] at h

/-- For `f` Lipschitz near `x` in finite dimension, `∂_L f x` is compact. -/
theorem isCompact_limitingSubdifferential [FiniteDimensional ℝ H] {f : H → ℝ} {K : ℝ≥0}
    {U : Set H} (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    IsCompact (limitingSubdifferential (fun y ↦ (f y : EReal)) x) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_limitingSubdifferential _ x)
    (isBounded_iff_forall_norm_le.2 ⟨K, fun _ hu ↦ norm_le_of_mem_limitingSubdifferential hU hf hu⟩)

/-! ### Separable sums on products -/

section Product

open WithLp

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The `Lᵖ` product of two proper real normed spaces is proper, so that finite dimension can be
written `[ProperSpace H] [ProperSpace K]` for the Hilbert product `WithLp 2 (H × K)` too: both
factors are finite dimensional, hence so is the product. Mathlib has the instance for `H × K` but
not for `WithLp p (H × K)`. -/
instance instProperSpaceWithLpProd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace E] [ProperSpace F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] : ProperSpace (WithLp p (E × F)) := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := F)
  exact FiniteDimensional.proper ℝ _

/-- A sum of two values in `EReal` is finite only if both are. -/
private theorem finite_of_add_finite {a b : EReal} (h1 : a + b < ⊤) (h2 : ⊥ < a + b) :
    (a < ⊤ ∧ ⊥ < a) ∧ (b < ⊤ ∧ ⊥ < b) := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all

/-- If `a` and `b` are bounded below in the limit and `a + b → A + B`, then `a → A`. -/
private theorem tendsto_of_tendsto_add {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {A B : ℝ}
    (ha : ∀ a' < A, ∀ᶠ i in l, a' < a i) (hb : ∀ b' < B, ∀ᶠ i in l, b' < b i)
    (hab : Tendsto (fun i ↦ a i + b i) l (𝓝 (A + B))) : Tendsto a l (𝓝 A) := by
  refine tendsto_order.2 ⟨ha, fun a' ha' ↦ ?_⟩
  filter_upwards [hb (B - (a' - A) / 2) (by linarith),
    (tendsto_order.1 hab).2 (A + B + (a' - A) / 2) (by linarith)] with i h1 h2
  linarith

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] in
/-- The point `(y, z.snd)` of the product tends to `z` as `y → z.fst`. -/
private theorem tendsto_toLp_fst (z : WithLp 2 (H × K)) :
    Tendsto (fun y : H ↦ toLp 2 (y, z.snd)) (𝓝 z.fst) (𝓝 z) := by
  have : Continuous fun y : H ↦ toLp 2 (y, z.snd) :=
    (prod_continuous_toLp 2 H K).comp (continuous_id.prodMk continuous_const)
  exact this.tendsto z.fst

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] in
/-- The point `(z.fst, y)` of the product tends to `z` as `y → z.snd`. -/
private theorem tendsto_toLp_snd (z : WithLp 2 (H × K)) :
    Tendsto (fun y : K ↦ toLp 2 (z.fst, y)) (𝓝 z.snd) (𝓝 z) := by
  have : Continuous fun y : K ↦ toLp 2 (z.fst, y) :=
    (prod_continuous_toLp 2 H K).comp (continuous_const.prodMk continuous_id)
  exact this.tendsto z.snd

/-- Moving only the first component: `⟪(y, z.snd) - z, w⟫ = ⟪y - z.fst, w.fst⟫`, and the same
for the norm. -/
private theorem inner_norm_toLp_fst_sub (z w : WithLp 2 (H × K)) (y : H) :
    ⟪toLp 2 (y, z.snd) - z, w⟫_ℝ = ⟪y - z.fst, w.fst⟫_ℝ ∧
      ‖toLp 2 (y, z.snd) - z‖ = ‖y - z.fst‖ := by
  refine ⟨by simp [prod_inner_apply], ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), prod_norm_sq_eq_of_L2]
  simp

/-- Moving only the second component. -/
private theorem inner_norm_toLp_snd_sub (z w : WithLp 2 (H × K)) (y : K) :
    ⟪toLp 2 (z.fst, y) - z, w⟫_ℝ = ⟪y - z.snd, w.snd⟫_ℝ ∧
      ‖toLp 2 (z.fst, y) - z‖ = ‖y - z.snd‖ := by
  refine ⟨by simp [prod_inner_apply], ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), prod_norm_sq_eq_of_L2]
  simp

/-- **Fréchet subgradients of a separable sum** `(x, y) ↦ f x + g y` on the Hilbert product
`WithLp 2 (H × K)`: `∂̂(f ⊕ g) (x, y) = ∂̂f x × ∂̂g y` [RW, Proposition 10.5][RW], for every `f`,
`g` (there for lsc `f`, `g` with `df (x̄)(0) = 0`). -/
theorem hasFrechetSubgradientAt_prod_iff {f : H → EReal} {g : K → EReal}
    {z w : WithLp 2 (H × K)} :
    HasFrechetSubgradientAt (fun z : WithLp 2 (H × K) ↦ f z.fst + g z.snd) w z ↔
      HasFrechetSubgradientAt f w.fst z.fst ∧ HasFrechetSubgradientAt g w.snd z.snd := by
  constructor
  · intro h
    obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := finite_of_add_finite h.mem_effectiveDomain h.bot_lt
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f z.fst = r := ⟨_, (EReal.coe_toReal hf1.ne hf2.ne').symm⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, g z.snd = s := ⟨_, (EReal.coe_toReal hg1.ne hg2.ne').symm⟩
    have hrs : f z.fst + g z.snd = ((r + s : ℝ) : EReal) := by rw [hr, hs, EReal.coe_add]
    rw [hasFrechetSubgradientAt_iff_of_eq_coe
      (f := fun z : WithLp 2 (H × K) ↦ f z.fst + g z.snd) hrs] at h
    rw [hasFrechetSubgradientAt_iff_of_eq_coe hr, hasFrechetSubgradientAt_iff_of_eq_coe hs]
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · filter_upwards [(tendsto_toLp_fst z).eventually (h ε hε)] with y hy
      obtain ⟨e1, e2⟩ := inner_norm_toLp_fst_sub z w y
      simp only [e1, e2, toLp_fst, toLp_snd] at hy
      rw [hs] at hy
      rw [← (addOrderIso s).le_iff_le, addOrderIso_apply, addOrderIso_apply, ← EReal.coe_add]
      refine le_trans (le_of_eq ?_) hy
      congr 1
      ring
    · filter_upwards [(tendsto_toLp_snd z).eventually (h ε hε)] with y hy
      obtain ⟨e1, e2⟩ := inner_norm_toLp_snd_sub z w y
      simp only [e1, e2, toLp_fst, toLp_snd] at hy
      rw [hr, add_comm (r : EReal)] at hy
      rw [← (addOrderIso r).le_iff_le, addOrderIso_apply, addOrderIso_apply, ← EReal.coe_add]
      refine le_trans (le_of_eq ?_) hy
      congr 1
      ring
  · rintro ⟨hf, hg⟩
    obtain ⟨r, hr⟩ := hf.exists_coe
    obtain ⟨s, hs⟩ := hg.exists_coe
    have hrs : f z.fst + g z.snd = ((r + s : ℝ) : EReal) := by rw [hr, hs, EReal.coe_add]
    rw [hasFrechetSubgradientAt_iff_of_eq_coe hr] at hf
    rw [hasFrechetSubgradientAt_iff_of_eq_coe hs] at hg
    rw [hasFrechetSubgradientAt_iff_of_eq_coe
      (f := fun z : WithLp 2 (H × K) ↦ f z.fst + g z.snd) hrs]
    intro ε hε
    filter_upwards [((WithLp.continuous_fst 2 H K).tendsto z).eventually (hf (ε / 2) (half_pos hε)),
      ((WithLp.continuous_snd 2 H K).tendsto z).eventually (hg (ε / 2) (half_pos hε))]
      with y hfy hgy
    refine le_trans ?_ (add_le_add hfy hgy)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, prod_inner_apply]
    have h1 : ‖y.fst - z.fst‖ ≤ ‖y - z‖ := by simpa using WithLp.norm_fst_le H (y - z)
    have h2 : ‖y.snd - z.snd‖ ≤ ‖y - z‖ := by simpa using WithLp.norm_snd_le H (y - z)
    simp only [ofLp_fst, ofLp_snd, sub_fst, sub_snd]
    nlinarith

/-- **Limiting subgradients of a separable sum**, the easy inclusion
`∂_L f x × ∂_L g y ⊆ ∂_L(f ⊕ g) (x, y)`, for every `f`, `g`. -/
theorem mem_limitingSubdifferential_prod {f : H → EReal} {g : K → EReal}
    {z w : WithLp 2 (H × K)} (hf : w.fst ∈ limitingSubdifferential f z.fst)
    (hg : w.snd ∈ limitingSubdifferential g z.snd) :
    w ∈ limitingSubdifferential (fun z : WithLp 2 (H × K) ↦ f z.fst + g z.snd) z := by
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hf
  obtain ⟨s, hs⟩ := exists_coe_of_mem_limitingSubdifferential hg
  obtain ⟨-, -, xs, us, hxs, hfx, hus, hu⟩ := hf
  obtain ⟨-, -, ys, vs, hys, hgy, hvs, hv⟩ := hg
  have hrs : f z.fst + g z.snd = ((r + s : ℝ) : EReal) := by rw [hr, hs, EReal.coe_add]
  have hcont := prod_continuous_toLp 2 H K
  refine mem_limitingSubdifferential_of_tendsto_of_frechet (l := atTop)
    (xs := fun k ↦ toLp 2 (xs k, ys k)) (us := fun k ↦ toLp 2 (us k, vs k)) ?_ ?_ ?_ ?_ ?_
    (Eventually.of_forall fun k ↦ hasFrechetSubgradientAt_prod_iff.2 ⟨by simpa using hus k,
      by simpa using hvs k⟩)
  · change f z.fst + g z.snd < ⊤
    rw [hrs]
    exact EReal.coe_lt_top _
  · rw [hrs]
    exact EReal.bot_lt_coe _
  · exact (hcont.tendsto (z.fst, z.snd)).comp (hxs.prodMk_nhds hys)
  · simp only [toLp_fst, toLp_snd]
    rw [hr] at hfx
    rw [hs] at hgy
    rw [hrs, EReal.coe_add]
    exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _))).tendsto.comp (hfx.prodMk_nhds hgy)
  · exact (hcont.tendsto (w.fst, w.snd)).comp (hu.prodMk_nhds hv)

/-- **Limiting subgradients of a separable sum** [RW, Proposition 10.5][RW]:
`∂_L(f ⊕ g) (x, y) = ∂_L f x × ∂_L g y` on the Hilbert product `WithLp 2 (H × K)`, if `f` and `g`
are lower semicontinuous at `x` and `y` (there for `f`, `g` lsc everywhere with
`df (x̄)(0) = 0`, on `ℝⁿ`). Lower semicontinuity at the point cannot be dropped (see the module
docstring). It makes the convergence `f (x k) + g (y k) → f x + g y` split into
`f (x k) → f x` and `g (y k) → g y`. -/
theorem mem_limitingSubdifferential_prod_iff {f : H → EReal} {g : K → EReal}
    {z w : WithLp 2 (H × K)} (hf : LowerSemicontinuousAt f z.fst)
    (hg : LowerSemicontinuousAt g z.snd) :
    w ∈ limitingSubdifferential (fun z : WithLp 2 (H × K) ↦ f z.fst + g z.snd) z ↔
      w.fst ∈ limitingSubdifferential f z.fst ∧ w.snd ∈ limitingSubdifferential g z.snd := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_limitingSubdifferential_prod h.1 h.2⟩
  obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := finite_of_add_finite h.1 h.2.1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f z.fst = r := ⟨_, (EReal.coe_toReal hf1.ne hf2.ne').symm⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, g z.snd = s := ⟨_, (EReal.coe_toReal hg1.ne hg2.ne').symm⟩
  obtain ⟨-, -, zs, ws, hzs, hFz, hws, hw⟩ := h
  have hfr := fun k ↦ (hasFrechetSubgradientAt_prod_iff.1 (hws k)).1
  have hgr := fun k ↦ (hasFrechetSubgradientAt_prod_iff.1 (hws k)).2
  choose a ha using fun k ↦ (hfr k).exists_coe
  choose b hb using fun k ↦ (hgr k).exists_coe
  have hx := ((WithLp.continuous_fst 2 H K).tendsto z).comp hzs
  have hy := ((WithLp.continuous_snd 2 H K).tendsto z).comp hzs
  have hla : ∀ a' < r, ∀ᶠ k in atTop, a' < a k := fun a' h' ↦
    (hx.eventually (hf a' (show (a' : EReal) < f z.fst by
      rw [hr]; exact EReal.coe_lt_coe_iff.2 h'))).mono fun k hk ↦ by
      simpa [ha k] using hk
  have hlb : ∀ b' < s, ∀ᶠ k in atTop, b' < b k := fun b' h' ↦
    (hy.eventually (hg b' (show (b' : EReal) < g z.snd by
      rw [hs]; exact EReal.coe_lt_coe_iff.2 h'))).mono fun k hk ↦ by
      simpa [hb k] using hk
  have hab : Tendsto (fun k ↦ a k + b k) atTop (𝓝 (r + s)) := by
    rw [← EReal.tendsto_coe]
    convert hFz using 1
    · funext k
      simp [ha k, hb k, EReal.coe_add]
    · simp only [hr, hs, EReal.coe_add]
  have hta := tendsto_of_tendsto_add hla hlb hab
  have htb := tendsto_of_tendsto_add hlb hla (by simpa only [add_comm] using hab)
  refine ⟨⟨hf1, hf2, fun k ↦ (zs k).fst, fun k ↦ (ws k).fst, hx, ?_, hfr,
    ((WithLp.continuous_fst 2 H K).tendsto w).comp hw⟩,
    ⟨hg1, hg2, fun k ↦ (zs k).snd, fun k ↦ (ws k).snd, hy, ?_, hgr,
    ((WithLp.continuous_snd 2 H K).tendsto w).comp hw⟩⟩
  · simpa [ha, hr] using EReal.tendsto_coe.2 hta
  · simpa [hb, hs] using EReal.tendsto_coe.2 htb

/-! #### Coupling terms -/

section Coupling

variable [CompleteSpace H] [CompleteSpace K] {Φ : WithLp 2 (H × K) → ℝ} {Φ' : WithLp 2 (H × K)}

/-- The partial gradient in the first block: if `Φ` has the gradient `Φ'` at `z`, then
`y ↦ Φ (y, z.snd)` has the gradient `Φ'.fst` at `z.fst`. -/
theorem HasGradientAt.comp_toLp_fst {z : WithLp 2 (H × K)} (h : HasGradientAt Φ Φ' z) :
    HasGradientAt (fun y ↦ Φ (toLp 2 (y, z.snd))) Φ'.fst z.fst := by
  rw [hasGradientAt_iff_isLittleO] at h ⊢
  refine ((h.comp_tendsto (tendsto_toLp_fst z)).congr_left fun y ↦ ?_).trans_isBigO
    (Asymptotics.isBigO_of_le _ fun y ↦ le_of_eq ?_)
  · simp only [Function.comp_apply]
    rw [real_inner_comm, (inner_norm_toLp_fst_sub z Φ' y).1, real_inner_comm]
    rfl
  · simp only [Function.comp_apply]
    rw [(inner_norm_toLp_fst_sub z Φ' y).2]

/-- The partial gradient in the second block: if `Φ` has the gradient `Φ'` at `z`, then
`y ↦ Φ (z.fst, y)` has the gradient `Φ'.snd` at `z.snd`. -/
theorem HasGradientAt.comp_toLp_snd {z : WithLp 2 (H × K)} (h : HasGradientAt Φ Φ' z) :
    HasGradientAt (fun y ↦ Φ (toLp 2 (z.fst, y))) Φ'.snd z.snd := by
  rw [hasGradientAt_iff_isLittleO] at h ⊢
  refine ((h.comp_tendsto (tendsto_toLp_snd z)).congr_left fun y ↦ ?_).trans_isBigO
    (Asymptotics.isBigO_of_le _ fun y ↦ le_of_eq ?_)
  · simp only [Function.comp_apply]
    rw [real_inner_comm, (inner_norm_toLp_snd_sub z Φ' y).1, real_inner_comm]
    rfl
  · simp only [Function.comp_apply]
    rw [(inner_norm_toLp_snd_sub z Φ' y).2]

/-- The blocks of the gradient are the partial gradients: `(∇Φ z).fst = ∇_x Φ z`. -/
theorem gradient_comp_toLp_fst {z : WithLp 2 (H × K)} (h : DifferentiableAt ℝ Φ z) :
    ∇ (fun y ↦ Φ (toLp 2 (y, z.snd))) z.fst = (∇ Φ z).fst :=
  (HasGradientAt.comp_toLp_fst h.hasGradientAt).gradient

/-- The blocks of the gradient are the partial gradients: `(∇Φ z).snd = ∇_y Φ z`. -/
theorem gradient_comp_toLp_snd {z : WithLp 2 (H × K)} (h : DifferentiableAt ℝ Φ z) :
    ∇ (fun y ↦ Φ (toLp 2 (z.fst, y))) z.snd = (∇ Φ z).snd :=
  (HasGradientAt.comp_toLp_snd h.hasGradientAt).gradient

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] [CompleteSpace H] [CompleteSpace K] in
/-- `w ∈ S + {a} ↔ w - a ∈ S`. -/
private theorem mem_add_singleton_iff_sub_mem {S : Set (WithLp 2 (H × K))}
    {a w : WithLp 2 (H × K)} :
    w ∈ S + {a} ↔ w - a ∈ S := by
  rw [add_singleton, image_add_right, mem_preimage, ← sub_eq_add_neg]

/-- **Fréchet subgradients of a separable sum with a coupling term**, the Fréchet form of
[BST, Proposition 2.1][BolteSabachTeboulle2014]: for `Ψ (x, y) = f x + g y + Φ (x, y)` with `Φ`
differentiable at `z`, `w ∈ ∂̂Ψ z` iff `w.fst - (∇Φ z).fst ∈ ∂̂f z.fst` and
`w.snd - (∇Φ z).snd ∈ ∂̂g z.snd`, for every `f`, `g`. -/
theorem hasFrechetSubgradientAt_prod_add_iff {f : H → EReal} {g : K → EReal}
    {z w : WithLp 2 (H × K)} (hΦ : HasGradientAt Φ Φ' z) :
    HasFrechetSubgradientAt (fun z : WithLp 2 (H × K) ↦ f z.fst + g z.snd + Φ z) w z ↔
      HasFrechetSubgradientAt f (w.fst - Φ'.fst) z.fst ∧
        HasFrechetSubgradientAt g (w.snd - Φ'.snd) z.snd := by
  rw [← mem_frechetSubdifferential, frechetSubdifferential_add_coe_of_hasGradientAt _ hΦ,
    mem_add_singleton_iff_sub_mem, mem_frechetSubdifferential, hasFrechetSubgradientAt_prod_iff,
    sub_fst, sub_snd]

/-- **Limiting subgradients of a separable sum with a coupling term**
[BST, Proposition 2.1][BolteSabachTeboulle2014]: for `Ψ (x, y) = f x + g y + Φ (x, y)` with `Φ`
`C¹` near `z` and `f`, `g` lower semicontinuous at `z.fst`, `z.snd`,
`w ∈ ∂_L Ψ z` iff `w.fst - (∇Φ z).fst ∈ ∂_L f z.fst` and `w.snd - (∇Φ z).snd ∈ ∂_L g z.snd`
(there for proper lsc `f`, `g` on `ℝⁿ`, `ℝᵐ`). The blocks of `∇Φ z` are the partial gradients
(`ConvexAnalysis.gradient_comp_toLp_fst`). -/
theorem mem_limitingSubdifferential_prod_add_iff {f : H → EReal} {g : K → EReal}
    {z w : WithLp 2 (H × K)} (hf : LowerSemicontinuousAt f z.fst)
    (hg : LowerSemicontinuousAt g z.snd) (hΦ : ContDiffAt ℝ 1 Φ z) :
    w ∈ limitingSubdifferential (fun z : WithLp 2 (H × K) ↦ f z.fst + g z.snd + Φ z) z ↔
      w.fst - (∇ Φ z).fst ∈ limitingSubdifferential f z.fst ∧
        w.snd - (∇ Φ z).snd ∈ limitingSubdifferential g z.snd := by
  rw [limitingSubdifferential_add_coe_of_contDiffAt _ hΦ, mem_add_singleton_iff_sub_mem,
    mem_limitingSubdifferential_prod_iff hf hg, sub_fst, sub_snd]

end Coupling

end Product

/-! ### Proximal points of nonconvex functions -/

section Prox

variable {p : H} {γ : ℝ}

/-- The **proximal subgradient inequality**: at a proximal point `p` of `f` at `x`,
`f p + ⟪y - p, x - p⟫ - ‖y - p‖² / 2 ≤ f y` for every `y`, for every `f`. -/
theorem IsProxAt.add_inner_sub_le (h : IsProxAt f p x) (y : H) :
    f p + ((⟪y - p, x - p⟫_ℝ - ‖y - p‖ ^ 2 / 2 : ℝ) : EReal) ≤ f y := by
  have hy := h y
  have e : ‖p - x‖ ^ 2 / 2 = (⟪y - p, x - p⟫_ℝ - ‖y - p‖ ^ 2 / 2) + ‖y - x‖ ^ 2 / 2 := by
    rw [show y - x = (y - p) + (p - x) by abel, norm_add_sq_real,
      show x - p = -(p - x) by abel, inner_neg_right]
    ring
  rw [e, EReal.coe_add, ← add_assoc] at hy
  exact (addOrderIso _).le_iff_le.1 hy

/-- At a proximal point `p` of `f` at `x`, `x - p ∈ ∂̂f p`, if `f p > ⊥` and `dom f ≠ ∅`. -/
theorem IsProxAt.hasFrechetSubgradientAt (hdom : (effectiveDomain f).Nonempty) (hbot : ⊥ < f p)
    (h : IsProxAt f p x) : HasFrechetSubgradientAt f (x - p) p := by
  refine ⟨h.lt_top hdom, hbot, fun ε hε ↦ ?_⟩
  filter_upwards [ball_mem_nhds p (mul_pos two_pos hε)] with y hy
  refine le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_)) (h.add_inner_sub_le y)
  rw [mem_ball, dist_eq_norm] at hy
  nlinarith [norm_nonneg (y - p)]

/-- At a proximal point `p` of `γ f` at `x`, `γ > 0`, `(x - p) / γ ∈ ∂̂f p`, if `dom f ≠ ∅` and
`f p > ⊥` (`ConvexAnalysis.isProxAt_const_mul_iff_hasSubgradientAt` is the convex form). -/
theorem IsProxAt.hasFrechetSubgradientAt_const_mul (hdom : (effectiveDomain f).Nonempty)
    (hbot : ⊥ < f p) (hγ : 0 < γ) (h : IsProxAt (fun y ↦ (γ : EReal) * f y) p x) :
    HasFrechetSubgradientAt f (γ⁻¹ • (x - p)) p := by
  rw [← hasFrechetSubgradientAt_const_mul_iff hγ, smul_inv_smul₀ hγ.ne']
  exact h.hasFrechetSubgradientAt ((effectiveDomain_const_mul hγ).symm ▸ hdom)
    ((bot_lt_coe_mul_iff hγ).2 hbot)

omit [InnerProductSpace ℝ H] in
/-- The objective `f y + ‖y - x‖² / 2` of the proximal problem is lower semicontinuous with `f`. -/
private theorem lowerSemicontinuous_add_norm_sub_sq (hlsc : LowerSemicontinuous f) (x : H) :
    LowerSemicontinuous fun y ↦ f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal) :=
  hlsc.add' (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
    fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

omit [InnerProductSpace ℝ H] in
/-- If `a - b ‖y‖² + ‖y - x‖² / 2 ≤ m` with `2 b < 1`, then `‖y - x‖` is bounded in terms of `a`,
`b`, `m` and `‖x‖`. -/
private theorem norm_sub_le_of_add_norm_sub_sq_le {a b m : ℝ} (hb : 2 * b < 1) {y : H}
    (h : a - b * ‖y‖ ^ 2 + ‖y - x‖ ^ 2 / 2 ≤ m) :
    ‖y - x‖ ≤ max ((2 * max b 0 * ‖x‖ + 1) / (1 / 2 - max b 0)) (m - a + max b 0 * ‖x‖ ^ 2) := by
  set β := max b 0
  set t := ‖y - x‖
  set n := ‖x‖
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hk : 0 < 1 / 2 - β := by
    have : β < 1 / 2 := max_lt (by linarith) (by norm_num)
    linarith
  have ht0 : 0 ≤ t := norm_nonneg _
  have hn0 : 0 ≤ n := norm_nonneg _
  have hy : ‖y‖ ≤ t + n := by
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ t + n := norm_add_le _ _
  have h1 : b * ‖y‖ ^ 2 ≤ β * (t + n) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hβ0)
  have h2 : (1 / 2 - β) * t ^ 2 - 2 * β * n * t ≤ m - a + β * n ^ 2 := by nlinarith
  by_cases ht : t ≤ (2 * β * n + 1) / (1 / 2 - β)
  · exact le_max_of_le_left ht
  · refine le_max_of_le_right ?_
    rw [not_le, div_lt_iff₀ hk] at ht
    nlinarith [mul_le_mul_of_nonneg_left ht.le ht0]

omit [InnerProductSpace ℝ H] in
/-- The sublevel sets of `f y + ‖y - x‖² / 2` are compact if `f ≥ a - b ‖·‖²` with `2 b < 1` and
`f` is lower semicontinuous, in finite dimension. -/
private theorem isCompact_setOf_add_norm_sub_sq_le [ProperSpace H] (hlsc : LowerSemicontinuous f)
    {a b : ℝ} (hb : ∀ y, ((a - b * ‖y‖ ^ 2 : ℝ) : EReal) ≤ f y) (hb1 : 2 * b < 1) (x : H)
    (m : ℝ) : IsCompact {y | f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal) ≤ m} := by
  refine (isCompact_closedBall x (max ((2 * max b 0 * ‖x‖ + 1) / (1 / 2 - max b 0))
    (m - a + max b 0 * ‖x‖ ^ 2))).of_isClosed_subset
    ((lowerSemicontinuous_add_norm_sub_sq hlsc x).isClosed_preimage m) fun y hy ↦ ?_
  rw [mem_closedBall, dist_eq_norm]
  refine norm_sub_le_of_add_norm_sub_sq_le hb1 (a := a) ?_
  have := (add_le_add (hb y) le_rfl).trans hy
  rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at this

omit [InnerProductSpace ℝ H] in
/-- At a point of `dom f` above a real bound, `f y₀ + ‖y₀ - x‖² / 2` is a real number. -/
private theorem exists_add_norm_sub_sq_eq_coe {a : ℝ} {y₀ : H} (hy₀ : y₀ ∈ effectiveDomain f)
    (hb : (a : EReal) ≤ f y₀) (x : H) :
    ∃ m : ℝ, f y₀ + ((‖y₀ - x‖ ^ 2 / 2 : ℝ) : EReal) = m :=
  ⟨(f y₀).toReal + ‖y₀ - x‖ ^ 2 / 2, by
    rw [EReal.coe_add, EReal.coe_toReal hy₀.ne ((EReal.bot_lt_coe a).trans_le hb).ne']⟩

omit [InnerProductSpace ℝ H] in
/-- **Existence of proximal points of nonconvex functions**: a lower semicontinuous
`f : H → EReal` with `dom f ≠ ∅` and `f ≥ a - b ‖·‖²`, `2 b < 1`, has a proximal point at every
`x`, in finite dimension [RW, Theorem 1.25][RW]; for `f` bounded below take `b = 0`. -/
theorem LowerSemicontinuous.exists_isProxAt [ProperSpace H] (hlsc : LowerSemicontinuous f)
    (hdom : (effectiveDomain f).Nonempty) {a b : ℝ}
    (hb : ∀ y, ((a - b * ‖y‖ ^ 2 : ℝ) : EReal) ≤ f y) (hb1 : 2 * b < 1) (x : H) :
    ∃ p, IsProxAt f p x := by
  obtain ⟨y₀, hy₀⟩ := hdom
  obtain ⟨m, hm⟩ := exists_add_norm_sub_sq_eq_coe hy₀ (hb y₀) x
  obtain ⟨p, hpS, hpmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨y₀, hm.le⟩
    (isCompact_setOf_add_norm_sub_sq_le hlsc hb hb1 x m)
    ((lowerSemicontinuous_add_norm_sub_sq hlsc x).lowerSemicontinuousOn _)
  refine ⟨p, fun y ↦ ?_⟩
  by_cases hy : f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal) ≤ m
  · exact hpmin hy
  · exact hpS.trans (not_le.1 hy).le

omit [InnerProductSpace ℝ H] in
/-- **Compactness of the set of proximal points** of a lower semicontinuous `f : H → EReal` with
`dom f ≠ ∅` and `f ≥ a - b ‖·‖²`, `2 b < 1`, in finite dimension [RW, Theorem 1.25][RW]. -/
theorem LowerSemicontinuous.isCompact_setOf_isProxAt [ProperSpace H] (hlsc : LowerSemicontinuous f)
    (hdom : (effectiveDomain f).Nonempty) {a b : ℝ}
    (hb : ∀ y, ((a - b * ‖y‖ ^ 2 : ℝ) : EReal) ≤ f y) (hb1 : 2 * b < 1) (x : H) :
    IsCompact {p | IsProxAt f p x} := by
  obtain ⟨y₀, hy₀⟩ := hdom
  obtain ⟨m, hm⟩ := exists_add_norm_sub_sq_eq_coe hy₀ (hb y₀) x
  refine (isCompact_setOf_add_norm_sub_sq_le hlsc hb hb1 x m).of_isClosed_subset ?_
    fun p hp ↦ (hp y₀).trans hm.le
  have e : {p | IsProxAt f p x} =
      ⋂ y, (fun q ↦ f q + ((‖q - x‖ ^ 2 / 2 : ℝ) : EReal)) ⁻¹'
        Iic (f y + ((‖y - x‖ ^ 2 / 2 : ℝ) : EReal)) := by
    ext q
    simp [IsProxAt]
  rw [e]
  exact isClosed_iInter fun y ↦ (lowerSemicontinuous_add_norm_sub_sq hlsc x).isClosed_preimage _

omit [InnerProductSpace ℝ H] in
/-- The hypotheses of the existence theorem pass from `f` to `γ f`. -/
private theorem const_mul_bound {a b : ℝ} (hb : ∀ y, ((a - b * ‖y‖ ^ 2 : ℝ) : EReal) ≤ f y)
    (hγ : 0 < γ) (y : H) :
    ((γ * a - γ * b * ‖y‖ ^ 2 : ℝ) : EReal) ≤ (γ : EReal) * f y := by
  have := (coe_mul_le_coe_mul_iff hγ).2 (hb y)
  rw [← EReal.coe_mul] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  ring

omit [InnerProductSpace ℝ H] in
/-- **Existence of proximal points of nonconvex functions**
[BST, Proposition 2.2][BolteSabachTeboulle2014], [RW, Theorem 1.25][RW]: for a lower semicontinuous
`f : H → EReal` with `dom f ≠ ∅` and `f ≥ a - b ‖·‖²`, the set of proximal points of `γ f` at
`x` is nonempty for `0 < γ`, `2 γ b < 1`, in finite dimension ([BST] assumes `f` bounded below,
the case `b = 0`). -/
theorem LowerSemicontinuous.exists_isProxAt_const_mul [ProperSpace H]
    (hlsc : LowerSemicontinuous f) (hdom : (effectiveDomain f).Nonempty) {a b : ℝ}
    (hb : ∀ y, ((a - b * ‖y‖ ^ 2 : ℝ) : EReal) ≤ f y) (hγ : 0 < γ) (hγb : 2 * γ * b < 1)
    (x : H) : ∃ p, IsProxAt (fun y ↦ (γ : EReal) * f y) p x :=
  LowerSemicontinuous.exists_isProxAt (lowerSemicontinuous_const_mul hlsc hγ.le)
    ((effectiveDomain_const_mul hγ).symm ▸ hdom) (const_mul_bound hb hγ)
    (by rw [← mul_assoc]; exact hγb) x

omit [InnerProductSpace ℝ H] in
/-- **Compactness of the set of proximal points** of `γ f`
[BST, Proposition 2.2][BolteSabachTeboulle2014], [RW, Theorem 1.25][RW], under the hypotheses of
`ConvexAnalysis.LowerSemicontinuous.exists_isProxAt_const_mul`. -/
theorem LowerSemicontinuous.isCompact_setOf_isProxAt_const_mul [ProperSpace H]
    (hlsc : LowerSemicontinuous f) (hdom : (effectiveDomain f).Nonempty) {a b : ℝ}
    (hb : ∀ y, ((a - b * ‖y‖ ^ 2 : ℝ) : EReal) ≤ f y) (hγ : 0 < γ) (hγb : 2 * γ * b < 1)
    (x : H) : IsCompact {p | IsProxAt (fun y ↦ (γ : EReal) * f y) p x} :=
  LowerSemicontinuous.isCompact_setOf_isProxAt (lowerSemicontinuous_const_mul hlsc hγ.le)
    ((effectiveDomain_const_mul hγ).symm ▸ hdom) (const_mul_bound hb hγ)
    (by rw [← mul_assoc]; exact hγb) x

end Prox

end ConvexAnalysis
