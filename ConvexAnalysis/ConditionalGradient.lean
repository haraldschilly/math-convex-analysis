/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ProjectedSubgradient

/-!
# The conditional gradient (Frank–Wolfe) method

The generalized conditional gradient method minimizes `F = f + g` over a convex set `C`, for `f`
with an `L`-Lipschitz gradient `f'` on `C` and `g` convex on `C`, by the steps
`p k ∈ argmin_{q ∈ C} ⟪f' (x k), q⟫ + g q` (a linear minimization step when `g = 0`) and
`x (k + 1) = x k + t k (p k - x k)` with `t k ∈ [0, 1]` [Beck, Chapter 13][Beck]. The classical
conditional gradient method of Frank and Wolfe is the case `g = 0`. This file proves the
properties of the conditional gradient norm (the Frank–Wolfe gap), the fundamental inequality,
the convergence to stationary points without convexity, the `O(1 / k)` rates for convex `f`, and
the linear rate over strongly convex sets.

## Main definitions

* `ConvexAnalysis.condGradGap f' g C x`: the **conditional gradient norm**
  `S x = sup_{q ∈ C} ⟪f' x, x - q⟫ + g x - g q` [Beck, Definition 13.2][Beck].
* `ConvexAnalysis.IsStronglyConvexSet σ C`: `C` contains, with `x, y` and `a ∈ [0, 1]`, the
  closed ball around `a x + (1 - a) y` of radius `σ / 2 · a (1 - a) ‖x - y‖²`
  [Beck, Definition 13.22][Beck].

## Main statements

Throughout, `x 0 ∈ C`, `p k ∈ C` minimizes `⟪f' (x k), ·⟫ + g` on `C`, and
`x (k + 1) = x k + t k (p k - x k)`. The step sizes are, at each iteration, the predefined
`2 / (k + 2)`, the adaptive step `min 1 (S (x k) / (L ‖p k - x k‖²))` or an exact line search step
in `[0, 1]` [Beck, Section 13.2.3][Beck]; `Ω` bounds the diameter of `C`.

* The conditional gradient norm: its value `⟪f' x, x - p⟫ + g x - g p` at a linear minimization
  step (`ConvexAnalysis.condGradGap_eq`), `S ≥ 0` on `C` (`ConvexAnalysis.condGradGap_nonneg`),
  `S x = 0` iff `x` is stationary, `-f' x ∈ ∂(g + ι_C) x`
  (`ConvexAnalysis.condGradGap_eq_zero_iff`, [Beck, Theorem 13.6][Beck]), and for convex `f` the
  bound `F x - F y ≤ S x` for all `y ∈ C` (`ConvexAnalysis.sub_le_condGradGap`,
  [Beck, Lemma 13.12][Beck]). Steps exist on compact `C` for `g` lower semicontinuous on `C`
  (`ConvexAnalysis.exists_isMinOn_inner_add`).
* `ConvexAnalysis.condGrad_add_le`: the **fundamental inequality**
  `F (x + t (p - x)) ≤ F x - t S x + t² L / 2 ‖p - x‖²` [Beck, Lemma 13.7][Beck], with the form
  for the adaptive and exact line search steps (`ConvexAnalysis.condGrad_add_le_of_adaptive`,
  `ConvexAnalysis.condGrad_add_le_of_isMinOn`) and the **sufficient decrease**
  `F x - F x⁺ ≥ min (S x) (S x² / (L Ω²)) / 2` (`ConvexAnalysis.condGrad_sufficient_decrease`,
  [Beck, Lemma 13.8][Beck]). The descent lemma on a convex set,
  `ConvexAnalysis.Convex.descent_lemma`, is in `ConvexAnalysis.Algorithms`.
* **Without convexity of `f`**, for adaptive or exact line search steps [Beck, Theorem 13.9][Beck]:
  the values decrease (`ConvexAnalysis.condGrad_antitone`), strictly at non-stationary points
  (`ConvexAnalysis.condGrad_lt_of_not_hasSubgradientAt`); for `F ≥ m` on `C`, `S (x k) → 0`
  (`ConvexAnalysis.condGrad_tendsto_condGradGap`), some `n ≤ k` has
  `S (x n) ≤ max (2 (F (x 0) - m) / (k + 1)) (√(2 L Ω² (F (x 0) - m)) / √(k + 1))`
  (`ConvexAnalysis.condGrad_exists_condGradGap_le`), and every cluster point of the iterates is
  stationary for closed `C` and `g` lower semicontinuous on `C`
  (`ConvexAnalysis.condGrad_hasSubgradientAt_of_mapClusterPt`).
* **For convex `f`** and any of the three step rules [Beck, Theorem 13.14][Beck]:
  `F (x k) - F y ≤ 2 L Ω² / k` for all `y ∈ C` and `k ≥ 1` (`ConvexAnalysis.condGrad_rate`), and
  for `k ≥ 3` some `n` with `⌊k / 2⌋ + 2 ≤ n ≤ k` has `S (x n) ≤ 8 L Ω² / (k - 2)`
  (`ConvexAnalysis.condGrad_exists_condGradGap_le_of_convexOn`), from the recursion lemmas
  `ConvexAnalysis.le_two_mul_div_of_le_sub_mul_add` and
  `ConvexAnalysis.exists_le_eight_mul_div_of_le_sub_mul_add` ([Beck, Lemma 13.13][Beck] for
  `p = 1`).
* **Strongly convex sets** [Beck, Section 13.3.2][Beck]: closed balls of radius `r` are
  `1 / r`-strongly convex (`ConvexAnalysis.isStronglyConvexSet_closedBall`,
  [Beck, Example 13.24][Beck]), linear minimization over a ball
  (`ConvexAnalysis.isMinOn_inner_closedBall`, [Beck, Example 13.10][Beck]), the bound
  `σ ‖u‖ / 4 · ‖x - p‖² ≤ ⟪u, x - p⟫`
  (`ConvexAnalysis.IsStronglyConvexSet.mul_norm_sub_sq_le_inner`, [Beck, Lemma 13.26][Beck]), and for `g = 0`, `f` convex and `‖f'‖ ≥ δ` on a `σ`-strongly convex
  `C` the **linear rate** `f (x k) - f y ≤ (1 - λ)ᵏ (f (x 0) - f y)` with
  `λ = min (σ δ / (8 L)) (1 / 2)` (`ConvexAnalysis.condGrad_sub_le_mul_of_isStronglyConvexSet`,
  `ConvexAnalysis.condGrad_sub_le_pow_mul_of_isStronglyConvexSet`, [Beck, Theorem 13.27][Beck]).

## Implementation notes

**Setting.** [Beck] works in Euclidean spaces with a proper closed convex
`g : E → (-∞, ∞]` with compact domain and `f` `L`-smooth on an open convex set containing
`dom g`. Here `H` is a real inner product space (complete where gradients are used), the domain
of `g` is the convex set `C` and `g : H → ℝ` is convex on `C` (only its values on `C` matter; an
extended-valued `g` with `dom g = C` enters through any real function equal to it on `C`, and
`g = 0` is the classical method over `C`). The gradient is a hypothesis
`HasGradientWithinAt f (f' x) C x` with `f'` `L`-Lipschitz on `C`, through the descent lemma on
convex sets. Compactness of `C` is used by [Beck] for the existence of the linear minimization
steps and of a minimizer; here the steps are hypotheses (`p k ∈ C` and an `IsMinOn` statement,
like the `IsProxAt` steps of `ConvexAnalysis.ProjectedSubgradient`), the diameter bound `Ω` is a
hypothesis `‖x - y‖ ≤ Ω` on `C`, and the bounds hold against every `y ∈ C` or a lower bound `m`
of `F` on `C` in place of `F_opt` where the proof allows it. Closedness of `C` and lower
semicontinuity of `g` are needed only for the stationarity of cluster points.

**The conditional gradient norm.** [Beck] defines `S x` through a chosen minimizer `p (x)` and
notes that it is the maximum (13.4). Here `S` is the real supremum over `C`, so that it does not
depend on a choice; where no linear minimization step exists the terms may be unbounded above and
Lean's `iSup` is then `0`, but all statements about `S` other than `S ≥ 0` assume a step at the
point. [Beck] sets
`S x = ∞` outside `dom g`; this plays no role, since the iterates stay in `C`
(`ConvexAnalysis.condGrad_mem`).

**Step sizes.** The step rules are hypotheses on `t k` as a disjunction, so that the rule may
change from step to step; [Beck] fixes one rule. The adaptive step needs `L > 0` (for `L = 0`,
Lean's `S / 0 = 0` would give the step `0`). Where `p k = x k`, the adaptive step is
`min 1 (0 / 0) = 0` and `S (x k) = 0`, so nothing is lost.

**Not formalized:** the negative result of Canon and Cullum that the method with exact line
search is not linearly convergent for strongly convex quadratics over polytopes
[Beck, Theorem 13.20][Beck], whose proof needs the convergence of the iterates and Lemmas 13.15,
13.16 on series; the strong convexity of level sets of smooth strongly convex functions
[Beck, Theorem 13.23][Beck] (closed balls are proved directly); the power method as a conditional
gradient method [Beck, Example 13.11][Beck]; the randomized generalized block conditional gradient
method [Beck, Section 13.4][Beck], which needs the probabilistic setting of
`ConvexAnalysis.StochasticGradient`; and [Beck, Lemma 13.13][Beck] for block counts `p > 1`.
[Nesterov, Section 6.4][Nesterov] analyzes the method for Hölder continuous gradients by
estimating sequences [Nesterov, Theorem 6.4.1][Nesterov], a different proof not formalized here.

**Mathlib.** Mathlib has no conditional gradient method, no Frank–Wolfe gap and no strongly
convex sets; no open Mathlib PR proposes them (searched on 2026-12-03 for Frank-Wolfe, Frank
Wolfe, conditional gradient, linear minimization oracle, strongly convex set, duality gap; the
only hit, #39030 on `Tendsto.rpow_const_nhds_zero`, is unrelated). optlib and ReasBook have no
conditional gradient method. No proof was adapted from either.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 13 (Definitions
  13.2, 13.22, Remark 13.4, Lemmas 13.7, 13.8, 13.12, 13.13, 13.26, Theorems 13.6, 13.9, 13.14,
  13.27, Examples 13.10, 13.24). Beck works in finite-dimensional Euclidean spaces, the library in
  real inner product spaces.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 6.4.

## Tags

conditional gradient method, Frank–Wolfe algorithm, linear minimization oracle, Frank–Wolfe gap,
duality gap, strongly convex set, rate of convergence, projection-free method
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Gap

variable {f : H → ℝ} {f' : H → H} {g : H → ℝ} {C : Set H} {x p y : H}

/-- The **conditional gradient norm** [Beck, Definition 13.2][Beck], also called the Frank–Wolfe
gap, of `f + g` on `C` at `x`, where `f'` is the gradient of `f`:
`S x = sup_{q ∈ C} ⟪f' x, x - q⟫ + g x - g q`. It is real valued: where the terms are unbounded
above, Lean's `iSup` is the junk value `0`. At every point where `⟪f' x, ·⟫ + g` has a minimizer
`p` on `C` it is `⟪f' x, x - p⟫ + g x - g p` (`ConvexAnalysis.condGradGap_eq`), [Beck]'s
definition through `p (x)`. -/
noncomputable def condGradGap (f' : H → H) (g : H → ℝ) (C : Set H) (x : H) : ℝ :=
  ⨆ q : C, (⟪f' x, x - q⟫_ℝ + g x - g q)

/-- At a minimizer `p ∈ C` of `⟪f' x, ·⟫ + g` on `C` (a linear minimization step), the conditional
gradient norm is `⟪f' x, x - p⟫ + g x - g p` ([Beck, Definition 13.2 and Remark 13.4][Beck]). -/
theorem condGradGap_eq (hpC : p ∈ C) (hp : IsMinOn (fun q ↦ ⟪f' x, q⟫_ℝ + g q) C p) :
    condGradGap f' g C x = ⟪f' x, x - p⟫_ℝ + g x - g p := by
  have hle : ∀ q : C, ⟪f' x, x - q⟫_ℝ + g x - g q ≤ ⟪f' x, x - p⟫_ℝ + g x - g p := fun q ↦ by
    have := isMinOn_iff.1 hp q q.2
    simp only [inner_sub_right]
    linarith
  have : Nonempty C := ⟨⟨p, hpC⟩⟩
  have hb : BddAbove (range fun q : C ↦ ⟪f' x, x - q⟫_ℝ + g x - g q) := by
    refine ⟨⟪f' x, x - p⟫_ℝ + g x - g p, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hle q
  exact le_antisymm (ciSup_le hle) (le_ciSup_of_le hb ⟨p, hpC⟩ le_rfl)

/-- The conditional gradient norm is nonnegative on `C` [Beck, Theorem 13.6 (a)][Beck]. -/
theorem condGradGap_nonneg (hx : x ∈ C) : 0 ≤ condGradGap f' g C x := by
  by_cases hb : BddAbove (range fun q : C ↦ ⟪f' x, x - q⟫_ℝ + g x - g q)
  · exact le_ciSup_of_le hb ⟨x, hx⟩ (by simp)
  · simp only [condGradGap, Real.iSup_of_not_bddAbove hb, le_refl]

/-- Each `q ∈ C` bounds the conditional gradient norm from below, `⟪f' x, x - q⟫ + g x - g q ≤ S x`,
when a linear minimization step `p` exists. -/
theorem le_condGradGap (hpC : p ∈ C) (hp : IsMinOn (fun q ↦ ⟪f' x, q⟫_ℝ + g q) C p) (hy : y ∈ C) :
    ⟪f' x, x - y⟫_ℝ + g x - g y ≤ condGradGap f' g C x := by
  rw [condGradGap_eq hpC hp]
  have := isMinOn_iff.1 hp y hy
  simp only [inner_sub_right]
  linarith

/-- **The conditional gradient norm as an optimality measure** [Beck, Theorem 13.6 (b)][Beck]:
for `x ∈ C`, when a linear minimization step exists, `S x = 0` iff `x` is a stationary point
of `f + g` on `C`, `-f' x ∈ ∂(g + ι_C) x`. -/
theorem condGradGap_eq_zero_iff (hx : x ∈ C) (hpC : p ∈ C)
    (hp : IsMinOn (fun q ↦ ⟪f' x, q⟫_ℝ + g q) C p) :
    condGradGap f' g C x = 0 ↔
      HasSubgradientAt ((fun y ↦ (g y : EReal)) + convexIndicator C) (-f' x) x := by
  rw [hasSubgradientAt_coe_add_convexIndicator_iff_forall]
  constructor
  · intro h
    refine ⟨hx, fun y hy ↦ ?_⟩
    have := le_condGradGap hpC hp hy
    rw [h] at this
    simp only [inner_neg_right, inner_sub_left, inner_sub_right, real_inner_comm] at this ⊢
    linarith
  · rintro ⟨-, h⟩
    refine le_antisymm ?_ (condGradGap_nonneg hx)
    rw [condGradGap_eq hpC hp]
    have := h p hpC
    simp only [inner_neg_right, inner_sub_left, inner_sub_right, real_inner_comm] at this ⊢
    linarith

/-- **The conditional gradient norm bounds the optimality gap** [Beck, Lemma 13.12][Beck]: for `f`
convex on `C` with the gradient `f' x` within `C` at `x ∈ C`,
`f x + g x - (f y + g y) ≤ S x` for every `y ∈ C` (not only for minimizers). -/
theorem sub_le_condGradGap [CompleteSpace H] (hf : ConvexOn ℝ C f)
    (hf' : HasGradientWithinAt f (f' x) C x)
    (hx : x ∈ C) (hpC : p ∈ C) (hp : IsMinOn (fun q ↦ ⟪f' x, q⟫_ℝ + g q) C p) (hy : y ∈ C) :
    f x + g x - (f y + g y) ≤ condGradGap f' g C x := by
  have h1 := le_condGradGap hpC hp hy
  have h2 := ConvexOn.add_hasGradientWithinAt_le hf hx hy hf'
  simp only [inner_sub_right] at h1 h2
  linarith

/-- A point of `C` with conditional gradient norm `0` minimizes `f + g` on `C` for convex `f`
([Beck, Lemma 13.12][Beck]). -/
theorem isMinOn_of_condGradGap_eq_zero [CompleteSpace H] (hf : ConvexOn ℝ C f)
    (hf' : HasGradientWithinAt f (f' x) C x) (hx : x ∈ C) (hpC : p ∈ C)
    (hp : IsMinOn (fun q ↦ ⟪f' x, q⟫_ℝ + g q) C p) (h0 : condGradGap f' g C x = 0) :
    IsMinOn (fun y ↦ f y + g y) C x :=
  isMinOn_iff.2 fun y hy ↦ by
    have := sub_le_condGradGap hf hf' hx hpC hp hy
    linarith

/-- **Linear minimization steps exist** on a nonempty compact set `C` for `g` lower
semicontinuous on `C`: some `p ∈ C` minimizes `⟪u, ·⟫ + g` on `C`. -/
theorem exists_isMinOn_inner_add (hC : IsCompact C) (hne : C.Nonempty)
    (hg : LowerSemicontinuousOn g C) (u : H) : ∃ p ∈ C, IsMinOn (fun q ↦ ⟪u, q⟫_ℝ + g q) C p :=
  LowerSemicontinuousOn.exists_isMinOn hne hC
    (((continuous_const.inner continuous_id).continuousOn.lowerSemicontinuousOn).add hg)

end Gap

section Step

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {g : H → ℝ} {C : Set H} {L : ℝ} {x p : H}

/-- **Fundamental inequality of the generalized conditional gradient method**
[Beck, Lemma 13.7][Beck]: for `f` with an `L`-Lipschitz gradient on the convex set `C`, `g` convex
on `C`, `x ∈ C`, a linear minimization step `p` and `t ∈ [0, 1]`,
`F (x + t (p - x)) ≤ F x - t S x + t² L / 2 ‖p - x‖²` for `F = f + g`. No convexity of `f` is
needed. -/
theorem condGrad_add_le (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hx : x ∈ C) (hpC : p ∈ C)
    (hp : IsMinOn (fun q ↦ ⟪f' x, q⟫_ℝ + g q) C p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f (x + t • (p - x)) + g (x + t • (p - x)) ≤
      f x + g x - t * condGradGap f' g C x + t ^ 2 * L / 2 * ‖p - x‖ ^ 2 := by
  have hz := hC.add_smul_sub_mem hx hpC ht
  have h1 := Convex.descent_lemma hC hf' hL hx hz
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1,
    mul_pow] at h1
  have h2 : g (x + t • (p - x)) ≤ (1 - t) * g x + t * g p := by
    have := hg.2 hx hpC (sub_nonneg.2 ht.2) ht.1 (by ring)
    rwa [show (1 - t) • x + t • p = x + t • (p - x) by module, smul_eq_mul, smul_eq_mul] at this
  rw [condGradGap_eq hpC hp, inner_sub_right]
  rw [inner_sub_right] at h1
  linear_combination h1 + h2

/-- The real inequality behind the adaptive step: `s = min 1 (S / a)` minimizes
`-r S + r² a / 2` over `r ∈ [0, 1]`, for `a ≥ 0` and `S = 0` when `a = 0`. -/
private theorem adaptive_le {S a r : ℝ} (ha : 0 ≤ a) (hSa : a = 0 → S = 0)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    -(min 1 (S / a) * S) + min 1 (S / a) ^ 2 * a / 2 ≤ -(r * S) + r ^ 2 * a / 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [hSa rfl]
  rcases le_or_gt a S with haS | hSa'
  · have h1 : min 1 (S / a) = 1 := min_eq_left ((one_le_div ha).2 haS)
    rw [h1]
    have h2 : 0 ≤ S - (1 + r) * a / 2 := by nlinarith [hr.2]
    nlinarith [mul_nonneg (sub_nonneg.2 hr.2) h2]
  · have h1 : min 1 (S / a) = S / a := min_eq_right ((div_le_one ha).2 hSa'.le)
    rw [h1]
    set s := S / a
    have hs : S = s * a := by simp only [s]; field_simp
    rw [hs]
    nlinarith [mul_nonneg ha.le (sq_nonneg (r - s))]

/-- The **adaptive step** `s = min 1 (S x / (L ‖p - x‖²))` of [Beck, Section 13.2.3][Beck]
minimizes the right side of the fundamental inequality over `[0, 1]`: the step to
`x + s (p - x)` satisfies `F (x + s (p - x)) ≤ F x - r S x + r² L / 2 ‖p - x‖²` for every
`r ∈ [0, 1]`. -/
theorem condGrad_add_le_of_adaptive (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (hx : x ∈ C)
    (hpC : p ∈ C) (hp : IsMinOn (fun q ↦ ⟪f' x, q⟫_ℝ + g q) C p) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    f (x + min 1 (condGradGap f' g C x / (L * ‖p - x‖ ^ 2)) • (p - x)) +
        g (x + min 1 (condGradGap f' g C x / (L * ‖p - x‖ ^ 2)) • (p - x)) ≤
      f x + g x - r * condGradGap f' g C x + r ^ 2 * L / 2 * ‖p - x‖ ^ 2 := by
  have hS := condGradGap_nonneg (f' := f') (g := g) hx
  have hs : min 1 (condGradGap f' g C x / (L * ‖p - x‖ ^ 2)) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hS (by positivity)), min_le_left _ _⟩
  have h1 := condGrad_add_le hC hg hf' hL hx hpC hp hs
  have hSa : L * ‖p - x‖ ^ 2 = 0 → condGradGap f' g C x = 0 := fun h0 ↦ by
    have h0 := (mul_eq_zero.1 h0).resolve_left hL0.ne'
    have : p = x := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))
    rw [condGradGap_eq hpC hp, this]
    simp
  have h2 := adaptive_le (by positivity) hSa hr
  have e : ∀ t : ℝ, t ^ 2 * L / 2 * ‖p - x‖ ^ 2 = t ^ 2 * (L * ‖p - x‖ ^ 2) / 2 := fun t ↦ by
    ring
  rw [e] at h1 ⊢
  linarith

/-- An **exact line search step** `t ∈ argmin_{s ∈ [0, 1]} F (x + s (p - x))`
[Beck, Section 13.2.3][Beck] satisfies `F (x + t (p - x)) ≤ F x - r S x + r² L / 2 ‖p - x‖²` for
every `r ∈ [0, 1]`. -/
theorem condGrad_add_le_of_isMinOn (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hx : x ∈ C) (hpC : p ∈ C)
    (hp : IsMinOn (fun q ↦ ⟪f' x, q⟫_ℝ + g q) C p) {t r : ℝ}
    (ht : IsMinOn (fun s ↦ f (x + s • (p - x)) + g (x + s • (p - x))) (Icc 0 1) t)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    f (x + t • (p - x)) + g (x + t • (p - x)) ≤
      f x + g x - r * condGradGap f' g C x + r ^ 2 * L / 2 * ‖p - x‖ ^ 2 :=
  (isMinOn_iff.1 ht r hr).trans (condGrad_add_le hC hg hf' hL hx hpC hp hr)

end Step

/-- **Sufficient decrease** [Beck, Lemma 13.8][Beck]: if `x ∈ C`, `‖p - x‖ ≤ Ω` and the next
point `x'` satisfies `F x' ≤ F x - r S x + r² L / 2 ‖p - x‖²` for every `r ∈ [0, 1]` (as the
adaptive and the exact line search steps do, `ConvexAnalysis.condGrad_add_le_of_adaptive` and
`ConvexAnalysis.condGrad_add_le_of_isMinOn`), then
`F x - F x' ≥ min (S x) (S x² / (L Ω²)) / 2`. -/
theorem condGrad_sufficient_decrease {f : H → ℝ} {f' : H → H} {g : H → ℝ} {C : Set H}
    {L Ω : ℝ} {x p x' : H} (hL0 : 0 < L) (hx : x ∈ C) (hΩ : ‖p - x‖ ≤ Ω)
    (hx' : ∀ r ∈ Icc (0 : ℝ) 1, f x' + g x' ≤
      f x + g x - r * condGradGap f' g C x + r ^ 2 * L / 2 * ‖p - x‖ ^ 2) :
    min (condGradGap f' g C x) (condGradGap f' g C x ^ 2 / (L * Ω ^ 2)) / 2 ≤
      f x + g x - (f x' + g x') := by
  set S := condGradGap f' g C x
  have hS : 0 ≤ S := condGradGap_nonneg hx
  set D := ‖p - x‖
  rcases le_or_gt (L * D ^ 2) S with hLS | hLS
  · have := hx' 1 ⟨zero_le_one, le_rfl⟩
    have := min_le_left S (S ^ 2 / (L * Ω ^ 2))
    nlinarith
  · have hD : 0 < D ^ 2 := by
      by_contra h
      have : D ^ 2 = 0 := le_antisymm (not_lt.1 h) (sq_nonneg D)
      rw [this, mul_zero] at hLS
      linarith
    have ha : 0 < L * D ^ 2 := mul_pos hL0 hD
    have hr : S / (L * D ^ 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hS ha.le, (div_le_one ha).2 hLS.le⟩
    have h1 := hx' _ hr
    have e : S / (L * D ^ 2) * S - (S / (L * D ^ 2)) ^ 2 * L / 2 * D ^ 2 =
        S ^ 2 / (L * D ^ 2) / 2 := by
      field_simp
      ring
    have h2 : S ^ 2 / (L * Ω ^ 2) ≤ S ^ 2 / (L * D ^ 2) := by
      apply div_le_div_of_nonneg_left (sq_nonneg S) ha
      have : D ^ 2 ≤ Ω ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΩ 2
      nlinarith
    have := min_le_right S (S ^ 2 / (L * Ω ^ 2))
    linarith

section Run

variable {f : H → ℝ} {f' : H → H} {g : H → ℝ} {C : Set H} {L Ω m : ℝ} {x p : ℕ → H}
  {t : ℕ → ℝ}

/-- The iterates `x (k + 1) = x k + t k (p k - x k)` of the conditional gradient method stay in
the convex set `C` if `x 0 ∈ C`, `p k ∈ C` and `t k ∈ [0, 1]` (needed only while `x k ∈ C`). -/
theorem condGrad_mem (hC : Convex ℝ C) (hx0 : x 0 ∈ C) (hpC : ∀ k, p k ∈ C)
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, x k ∈ C → t k ∈ Icc (0 : ℝ) 1) (k : ℕ) : x k ∈ C := by
  induction k with
  | zero => exact hx0
  | succ k ih =>
    rw [hx k]
    exact hC.add_smul_sub_mem ih (hpC k) (ht k ih)

/-- The **adaptive and the exact line search steps** of [Beck, Section 13.2.3][Beck]: if each
`t k` is the adaptive step `min 1 (S (x k) / (L ‖p k - x k‖²))` or an exact line search step in
`[0, 1]` (the rule may change from step to step), then the iterates stay in `C` and
`F (x (k + 1)) ≤ F (x k) - r S (x k) + r² L / 2 ‖p k - x k‖²` for every `r ∈ [0, 1]`. -/
theorem condGrad_le_of_adaptive_or_isMinOn [CompleteSpace H] (hC : Convex ℝ C)
    (hg : ConvexOn ℝ C g) (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k))
    (k : ℕ) :
    x k ∈ C ∧ ∀ r ∈ Icc (0 : ℝ) 1, f (x (k + 1)) + g (x (k + 1)) ≤
      f (x k) + g (x k) - r * condGradGap f' g C (x k) + r ^ 2 * L / 2 * ‖p k - x k‖ ^ 2 := by
  have hmem := condGrad_mem hC hx0 hpC hx (fun k hk ↦ by
    rcases ht k with h | h
    · rw [h]
      exact ⟨le_min zero_le_one (div_nonneg (condGradGap_nonneg hk) (by positivity)),
        min_le_left _ _⟩
    · exact h.1) k
  refine ⟨hmem, fun r hr ↦ ?_⟩
  rw [hx k]
  rcases ht k with h | h
  · rw [h]
    exact condGrad_add_le_of_adaptive hC hg hf' hL hL0 hmem (hpC k) (hp k) hr
  · exact condGrad_add_le_of_isMinOn hC hg hf' hL hmem (hpC k) (hp k) h.2 hr

/-- **Monotonicity of the values** [Beck, Theorem 13.9 (a)][Beck]: with adaptive or exact line
search steps, `F (x k)` is nonincreasing; no convexity of `f` is needed. -/
theorem condGrad_antitone [CompleteSpace H] (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k)) :
    Antitone fun k ↦ f (x k) + g (x k) :=
  antitone_nat_of_succ_le fun k ↦ by
    have := (condGrad_le_of_adaptive_or_isMinOn hC hg hf' hL hL0 hx0 hpC hp hx ht k).2 0
      ⟨le_rfl, zero_le_one⟩
    simpa using this

/-- **Strict decrease at non-stationary points** [Beck, Theorem 13.9 (a)][Beck]: with adaptive or
exact line search steps, `F (x (k + 1)) < F (x k)` unless `x k` is a stationary point,
`-f' (x k) ∈ ∂(g + ι_C) (x k)`. -/
theorem condGrad_lt_of_not_hasSubgradientAt [CompleteSpace H] (hC : Convex ℝ C)
    (hg : ConvexOn ℝ C g) (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k))
    {k : ℕ}
    (hk : ¬ HasSubgradientAt ((fun y ↦ (g y : EReal)) + convexIndicator C) (-f' (x k)) (x k)) :
    f (x (k + 1)) + g (x (k + 1)) < f (x k) + g (x k) := by
  obtain ⟨hmem, hle⟩ := condGrad_le_of_adaptive_or_isMinOn hC hg hf' hL hL0 hx0 hpC hp hx ht k
  have hS : 0 < condGradGap f' g C (x k) :=
    (condGradGap_nonneg hmem).lt_of_ne fun h ↦ hk ((condGradGap_eq_zero_iff hmem (hpC k)
      (hp k)).1 h.symm)
  have hd := condGrad_sufficient_decrease hL0 hmem le_rfl hle
  have hD : 0 < ‖p k - x k‖ := by
    refine norm_pos_iff.2 fun h ↦ hS.ne' ?_
    rw [condGradGap_eq (hpC k) (hp k), sub_eq_zero.1 h]
    simp
  have : 0 < min (condGradGap f' g C (x k))
      (condGradGap f' g C (x k) ^ 2 / (L * ‖p k - x k‖ ^ 2)) := lt_min hS (by positivity)
  linarith

/-- `S ≤ max c √(A c)` from `min S (S² / A) ≤ c`, for `c, A ≥ 0` and `S = 0` when `A = 0`. -/
private theorem le_max_sqrt_of_min_le {S c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hA0 : A = 0 → S = 0) (h : min S (S ^ 2 / A) ≤ c) : S ≤ max c √(A * c) := by
  rcases min_le_iff.1 h with h | h
  · exact le_max_of_le_left h
  rcases hA.eq_or_lt with rfl | hA'
  · rw [hA0 rfl]
    exact le_max_of_le_left hc
  rw [div_le_iff₀ hA'] at h
  exact le_max_of_le_right ((le_abs_self S).trans (Real.abs_le_sqrt (by linarith)))

/-- With `Ω = 0` the steps do not move: the conditional gradient norm is `0`. -/
private theorem condGradGap_eq_zero_of_mul_sq_eq_zero (hL0 : 0 < L)
    (hΩ : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ Ω) {y q : H} (hy : y ∈ C) (hqC : q ∈ C)
    (hq : IsMinOn (fun z ↦ ⟪f' y, z⟫_ℝ + g z) C q) (h0 : L * Ω ^ 2 = 0) :
    condGradGap f' g C y = 0 := by
  have hΩ0 : Ω = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h0).resolve_left hL0.ne')
  have := hΩ q hqC y hy
  rw [hΩ0] at this
  rw [condGradGap_eq hqC hq, sub_eq_zero.1 (norm_le_zero_iff.1 this)]
  simp

/-- The sufficient decrease summed along the run: the terms
`e n = min (S (x n)) (S (x n)² / (L Ω²)) / 2` are nonnegative, `e n ≤ F (x n) - F (x (n + 1))`
and their partial sums are bounded by `F (x 0) - m`. -/
private theorem condGrad_sum_le [CompleteSpace H] (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L)
    (hΩ : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ Ω) (hm : ∀ y ∈ C, m ≤ f y + g y) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k))
    (N : ℕ) :
    ∑ n ∈ Finset.range N, min (condGradGap f' g C (x n))
      (condGradGap f' g C (x n) ^ 2 / (L * Ω ^ 2)) / 2 ≤ f (x 0) + g (x 0) - m := by
  have hstep := condGrad_le_of_adaptive_or_isMinOn hC hg hf' hL hL0 hx0 hpC hp hx ht
  calc _ ≤ ∑ n ∈ Finset.range N, (f (x n) + g (x n) - (f (x (n + 1)) + g (x (n + 1)))) :=
        Finset.sum_le_sum fun n _ ↦ condGrad_sufficient_decrease hL0 (hstep n).1
          (hΩ _ (hpC n) _ (hstep n).1) (hstep n).2
    _ = f (x 0) + g (x 0) - (f (x N) + g (x N)) :=
        Finset.sum_range_sub' (fun n ↦ f (x n) + g (x n)) N
    _ ≤ f (x 0) + g (x 0) - m := by linarith [hm _ (hstep N).1]

/-- **Rate of the conditional gradient norm without convexity** [Beck, Theorem 13.9 (c)][Beck]:
for `f` with an `L`-Lipschitz gradient on `C` (not necessarily convex), `g` convex on `C`,
`Ω` a bound on the diameter of `C`, `m` a lower bound of `F = f + g` on `C` and adaptive or exact
line search steps, some `n ≤ k` has
`S (x n) ≤ max (2 (F (x 0) - m) / (k + 1)) (√(2 L Ω² (F (x 0) - m)) / √(k + 1))`. [Beck] takes
`m = F_opt`. -/
theorem condGrad_exists_condGradGap_le [CompleteSpace H] (hC : Convex ℝ C)
    (hg : ConvexOn ℝ C g) (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L)
    (hΩ : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ Ω) (hm : ∀ y ∈ C, m ≤ f y + g y) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k))
    (k : ℕ) :
    ∃ n ≤ k, condGradGap f' g C (x n) ≤ max (2 * (f (x 0) + g (x 0) - m) / (k + 1))
      (√(2 * L * Ω ^ 2 * (f (x 0) + g (x 0) - m)) / √(k + 1)) := by
  have hstep := condGrad_le_of_adaptive_or_isMinOn hC hg hf' hL hL0 hx0 hpC hp hx ht
  have hsum := condGrad_sum_le hC hg hf' hL hL0 hΩ hm hx0 hpC hp hx ht (k + 1)
  set e : ℕ → ℝ := fun n ↦ min (condGradGap f' g C (x n))
    (condGradGap f' g C (x n) ^ 2 / (L * Ω ^ 2)) / 2
  obtain ⟨n, hn, hmin⟩ := exists_forall_le_of_pos (e := e) (Nat.succ_pos k)
  have h1 : ((k : ℝ) + 1) * e n ≤ f (x 0) + g (x 0) - m := by
    have := Finset.card_nsmul_le_sum (Finset.range (k + 1)) e (e n)
      fun i hi ↦ hmin i (Finset.mem_range.1 hi)
    rw [Finset.card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have hF0 : 0 ≤ f (x 0) + g (x 0) - m := by linarith [hm _ hx0]
  have hc : min (condGradGap f' g C (x n)) (condGradGap f' g C (x n) ^ 2 / (L * Ω ^ 2)) ≤
      2 * (f (x 0) + g (x 0) - m) / (k + 1) := by
    rw [le_div_iff₀ (by positivity)]
    simp only [e] at h1
    linarith
  refine ⟨n, Nat.lt_succ_iff.1 hn, ?_⟩
  have h2 := le_max_sqrt_of_min_le (by positivity) (by positivity)
    (condGradGap_eq_zero_of_mul_sq_eq_zero hL0 hΩ (hstep n).1 (hpC n) (hp n)) hc
  convert h2 using 2
  rw [← Real.sqrt_div' _ (by positivity)]
  congr 1
  ring

/-- **The conditional gradient norm tends to `0`** [Beck, Theorem 13.9 (b)][Beck], for adaptive
or exact line search steps and `F = f + g` bounded below on `C`; no convexity of `f` is needed. -/
theorem condGrad_tendsto_condGradGap [CompleteSpace H] (hC : Convex ℝ C)
    (hg : ConvexOn ℝ C g) (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L)
    (hΩ : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ Ω) (hm : ∀ y ∈ C, m ≤ f y + g y) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k)) :
    Tendsto (fun k ↦ condGradGap f' g C (x k)) atTop (𝓝 0) := by
  have hstep := condGrad_le_of_adaptive_or_isMinOn hC hg hf' hL hL0 hx0 hpC hp hx ht
  set e : ℕ → ℝ := fun n ↦ min (condGradGap f' g C (x n))
    (condGradGap f' g C (x n) ^ 2 / (L * Ω ^ 2)) / 2
  have he : ∀ n, 0 ≤ e n := fun n ↦
    div_nonneg (le_min (condGradGap_nonneg (hstep n).1) (by positivity)) zero_le_two
  have hsum : Summable e := summable_of_sum_range_le he
    (condGrad_sum_le hC hg hf' hL hL0 hΩ hm hx0 hpC hp hx ht)
  have he0 := hsum.tendsto_atTop_zero
  have hbound : ∀ n, condGradGap f' g C (x n) ≤ max (2 * e n) √(L * Ω ^ 2 * (2 * e n)) :=
    fun n ↦ le_max_sqrt_of_min_le (by linarith [he n]) (by positivity)
      (condGradGap_eq_zero_of_mul_sq_eq_zero hL0 hΩ (hstep n).1 (hpC n) (hp n))
      (by simp only [e]; linarith)
  have hlim : Tendsto (fun n ↦ max (2 * e n) √(L * Ω ^ 2 * (2 * e n))) atTop (𝓝 0) := by
    simpa using (he0.const_mul 2).max ((he0.const_mul 2).const_mul (L * Ω ^ 2)).sqrt
  exact squeeze_zero (fun n ↦ condGradGap_nonneg (hstep n).1) hbound hlim

/-- **Limit points are stationary** [Beck, Theorem 13.9 (d)][Beck]: for a closed `C`, `g` lower
semicontinuous on `C`, `F` bounded below on `C` and adaptive or exact line search steps, every
cluster point `z` of the iterates is a stationary point, `-f' z ∈ ∂(g + ι_C) z`. No convexity of
`f` and no compactness of `C` are needed. -/
theorem condGrad_hasSubgradientAt_of_mapClusterPt [CompleteSpace H] (hC : Convex ℝ C)
    (hCc : IsClosed C) (hg : ConvexOn ℝ C g) (hgl : LowerSemicontinuousOn g C)
    (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L)
    (hΩ : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ Ω) (hm : ∀ y ∈ C, m ≤ f y + g y) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k))
    {z : H} (hz : MapClusterPt z atTop x) :
    HasSubgradientAt ((fun y ↦ (g y : EReal)) + convexIndicator C) (-f' z) z := by
  have hstep := condGrad_le_of_adaptive_or_isMinOn hC hg hf' hL hL0 hx0 hpC hp hx ht
  have hS := condGrad_tendsto_condGradGap hC hg hf' hL hL0 hΩ hm hx0 hpC hp hx ht
  have hzC : z ∈ C := hCc.closure_subset (mem_closure_iff_nhds.2 fun U hU ↦
    let ⟨k, hk⟩ := (hz.frequently hU).exists
    ⟨x k, hk, (hstep k).1⟩)
  have hlip : LipschitzOnWith (Real.toNNReal L) f' C :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (hL a ha b hb).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))
  rw [hasSubgradientAt_coe_add_convexIndicator_iff_forall]
  refine ⟨hzC, fun v hv ↦ ?_⟩
  by_contra! hlt
  set ψ : H → ℝ := fun y ↦ ⟪f' y, y - v⟫_ℝ + g y
  have hψz : g v < ψ z := by
    simp only [ψ, inner_neg_right, inner_sub_left, inner_sub_right, real_inner_comm] at hlt ⊢
    linarith
  set c := (ψ z - g v) / 2
  have hc : 0 < c := by simp only [c]; linarith
  have hψ : LowerSemicontinuousWithinAt ψ C z :=
    (((hlip.continuousOn z hzC).inner (continuousWithinAt_id.sub
      continuousWithinAt_const)).lowerSemicontinuousWithinAt).add (hgl z hzC)
  have h1 : ∀ᶠ y in 𝓝 z, y ∈ C → g v + c < ψ y :=
    eventually_nhdsWithin_iff.1 (hψ _ (by simp only [c]; linarith))
  have h2 : ∀ᶠ k in atTop, condGradGap f' g C (x k) < c := hS (Iio_mem_nhds hc)
  obtain ⟨k, hk1, hk2⟩ := ((hz.frequently h1).and_eventually h2).exists
  have h3 := le_condGradGap (hpC k) (hp k) hv
  have h4 := hk1 (hstep k).1
  simp only [ψ] at h4
  linarith

end Run

section Convex

/-- **A recursion for `O(1 / k)` rates** [Beck, Lemma 13.13 (a)][Beck] for `p = 1` (an
extension of a lemma of Bach): if `a k ≤ b k`, `A ≥ 0` and
`a (k + 1) ≤ a k - γ k b k + A / 2 γ k²` with `γ k = 2 / (k + 2)`, then `a k ≤ 2 A / k` for
`k ≥ 1`. No sign condition on `a` or `b` is needed. -/
theorem le_two_mul_div_of_le_sub_mul_add {a b : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hab : ∀ k, a k ≤ b k)
    (h : ∀ k : ℕ, a (k + 1) ≤ a k - 2 / (k + 2) * b k + A / 2 * (2 / (k + 2)) ^ 2) {k : ℕ}
    (hk : 1 ≤ k) : a k ≤ 2 * A / k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 := h 0
    have h2 := hab 0
    norm_num at h1 ⊢
    linarith
  | succ k hk ih =>
    have h1 := h k
    have h2 := hab k
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hγ : 0 ≤ 2 / ((k : ℝ) + 2) := by positivity
    have h3 : (1 - 2 / ((k : ℝ) + 2)) * a k ≤ (1 - 2 / ((k : ℝ) + 2)) * (2 * A / k) :=
      mul_le_mul_of_nonneg_left ih (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)
    have e : (1 - 2 / ((k : ℝ) + 2)) * (2 * A / k) + A / 2 * (2 / ((k : ℝ) + 2)) ^ 2 =
        2 * A * (k + 3) / (k + 2) ^ 2 := by
      field_simp
      ring
    have h4 : 2 * A * ((k : ℝ) + 3) / (k + 2) ^ 2 ≤ 2 * A / (k + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hγ]

/-- **The best value of `b` in the second half** [Beck, Lemma 13.13 (b)][Beck] for `p = 1`: under
the recursion of `ConvexAnalysis.le_two_mul_div_of_le_sub_mul_add` with `a ≥ 0`, for `k ≥ 3` some
`n` with `⌊k / 2⌋ + 2 ≤ n ≤ k` has `b n ≤ 8 A / (k - 2)`. -/
theorem exists_le_eight_mul_div_of_le_sub_mul_add {a b : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hab : ∀ k, a k ≤ b k) (ha : ∀ k, 0 ≤ a k)
    (h : ∀ k : ℕ, a (k + 1) ≤ a k - 2 / (k + 2) * b k + A / 2 * (2 / (k + 2)) ^ 2) {k : ℕ}
    (hk : 3 ≤ k) : ∃ n, k / 2 + 2 ≤ n ∧ n ≤ k ∧ b n ≤ 8 * A / (k - 2) := by
  set j := k / 2 + 2 with hj
  have hj1 : 1 ≤ j := by omega
  have hjk : j ≤ k := by omega
  obtain ⟨n, hn, hmin⟩ := (Finset.Icc j k).exists_min_image b ⟨j, Finset.mem_Icc.2 ⟨le_rfl, hjk⟩⟩
  rw [Finset.mem_Icc] at hn
  refine ⟨n, hn.1, hn.2, ?_⟩
  -- the recursion summed from `j` to `m - 1`
  have tel : ∀ m, j ≤ m → ∑ i ∈ Finset.Ico j m, 2 / ((i : ℝ) + 2) * b i ≤
      a j - a m + 2 * A * (1 / ((j : ℝ) + 1) - 1 / ((m : ℝ) + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm]
      have h1 := h m
      have e : A / 2 * (2 / ((m : ℝ) + 2)) ^ 2 ≤
          2 * A * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
        have e1 : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
          field_simp
          ring
        have e2 : A / 2 * (2 / ((m : ℝ) + 2)) ^ 2 = 2 * A / (((m : ℝ) + 2) * ((m : ℝ) + 2)) := by
          field_simp
        rw [e1, e2, mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      push_cast
      rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
      linarith
  have hsum := tel (k + 1) (by omega)
  have hbn : 0 ≤ b n := (ha n).trans (hab n)
  have h1 : b n * ∑ i ∈ Finset.Ico j (k + 1), 2 / ((i : ℝ) + 2) ≤
      ∑ i ∈ Finset.Ico j (k + 1), 2 / ((i : ℝ) + 2) * b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (hmin i (Finset.mem_Icc.2
        ⟨(Finset.mem_Ico.1 hi).1, by have := (Finset.mem_Ico.1 hi).2; omega⟩))
      (by positivity)
  have h2 : ((k + 1 - j : ℕ) : ℝ) * (2 / ((k : ℝ) + 2)) ≤
      ∑ i ∈ Finset.Ico j (k + 1), 2 / ((i : ℝ) + 2) := by
    have := Finset.card_nsmul_le_sum (Finset.Ico j (k + 1)) (fun i ↦ 2 / ((i : ℝ) + 2))
      (2 / ((k : ℝ) + 2)) fun i hi ↦ by
        have hik : (i : ℝ) ≤ k := by exact_mod_cast (by have := (Finset.mem_Ico.1 hi).2; omega)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    rwa [Nat.card_Ico, nsmul_eq_mul] at this
  have haj := le_two_mul_div_of_le_sub_mul_add hA hab h hj1
  have hak := ha (k + 1)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have h3 : 2 * A * (1 / ((j : ℝ) + 1) - 1 / ((k + 1 : ℕ) + 1)) ≤ 2 * A / j := by
    have : 1 / ((j : ℝ) + 1) - 1 / ((k + 1 : ℕ) + 1) ≤ 1 / j := by
      have : 0 ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
      have : 1 / ((j : ℝ) + 1) ≤ 1 / j := one_div_le_one_div_of_le hj0 (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * A)
    rwa [mul_one_div] at this
  -- `b n ∑ γ ≤ 4 A / j`
  set m : ℝ := ((k + 1 - j : ℕ) : ℝ)
  have h4 : b n * (m * (2 / ((k : ℝ) + 2))) * j ≤ 4 * A := by
    have h5 : b n * (m * (2 / ((k : ℝ) + 2))) ≤ 4 * A / j := by
      have := mul_le_mul_of_nonneg_left h2 hbn
      have e : 2 * A / j + 2 * A / j = 4 * A / j := by ring
      linarith
    rwa [le_div_iff₀ hj0] at h5
  have hk2 : (0 : ℝ) < k + 2 := by positivity
  have hjm : ((k : ℝ) - 2) * (k + 2) ≤ 4 * j * m := by
    obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' k
    · have hjq : j = q + 2 := by omega
      have hm : k + 1 - j = q - 1 := by omega
      have hq2 : 2 ≤ q := by omega
      have hm' : m = ((q - 1 : ℕ) : ℝ) := by simp only [m, hm]
      rw [hm', Nat.cast_sub (by omega), hjq, hq]
      push_cast
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      nlinarith
    · have hjq : j = q + 2 := by omega
      have hm : k + 1 - j = q := by omega
      have hm' : m = q := by simp only [m, hm]
      rw [hm', hjq, hq]
      push_cast
      nlinarith
  have h6 : b n * (m * (2 / ((k : ℝ) + 2))) * j * (k + 2) = 2 * b n * (j * m) := by
    field_simp
  have hk3 : (0 : ℝ) < k - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hk3]
  have h7 := mul_le_mul_of_nonneg_right h4 hk2.le
  rw [h6] at h7
  nlinarith [mul_le_mul_of_nonneg_left hjm hbn]

variable {f : H → ℝ} {f' : H → H} {g : H → ℝ} {C : Set H} {L Ω : ℝ} {x p : ℕ → H}
  {t : ℕ → ℝ}

/-- The three step size rules of [Beck, Section 13.2.3][Beck] give the recursion of
[Beck, (13.25)–(13.28)][Beck] with `α k = 2 / (k + 2)`:
`F (x (k + 1)) ≤ F (x k) - α k S (x k) + α k² L Ω² / 2`, and the iterates stay in `C`. -/
private theorem condGrad_le_two_div [CompleteSpace H] (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L)
    (hΩ : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ Ω) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = 2 / (k + 2) ∨
      t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k))
    (k : ℕ) :
    x k ∈ C ∧ f (x (k + 1)) + g (x (k + 1)) ≤ f (x k) + g (x k) -
      2 / (k + 2) * condGradGap f' g C (x k) + L * Ω ^ 2 / 2 * (2 / (k + 2)) ^ 2 := by
  have hα : ∀ k : ℕ, 2 / ((k : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hmem := condGrad_mem hC hx0 hpC hx (fun k hk ↦ by
    rcases ht k with h | h | h
    · exact h ▸ hα k
    · rw [h]
      exact ⟨le_min zero_le_one (div_nonneg (condGradGap_nonneg hk) (by positivity)),
        min_le_left _ _⟩
    · exact h.1) k
  refine ⟨hmem, ?_⟩
  have h1 : f (x (k + 1)) + g (x (k + 1)) ≤ f (x k) + g (x k) -
      2 / (k + 2) * condGradGap f' g C (x k) + (2 / (k + 2)) ^ 2 * L / 2 * ‖p k - x k‖ ^ 2 := by
    rw [hx k]
    rcases ht k with h | h | h
    · rw [h]
      exact condGrad_add_le hC hg hf' hL hmem (hpC k) (hp k) (hα k)
    · rw [h]
      exact condGrad_add_le_of_adaptive hC hg hf' hL hL0 hmem (hpC k) (hp k) (hα k)
    · exact condGrad_add_le_of_isMinOn hC hg hf' hL hmem (hpC k) (hp k) h.2 (hα k)
  have h2 : ‖p k - x k‖ ^ 2 ≤ Ω ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hΩ _ (hpC k) _ hmem) 2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 / ((k : ℝ) + 2)) ^ 2 * L / 2)
  linarith

/-- **`O(1 / k)` rate of the generalized conditional gradient method**
[Beck, Theorem 13.14 (a)][Beck]:
for `f` convex with an `L`-Lipschitz gradient on `C`, `g` convex on `C`, `Ω` a bound on the
diameter of `C`, and steps that are at each iteration the predefined `2 / (k + 2)`, the adaptive
step or an exact line search step, `F (x k) - F y ≤ 2 L Ω² / k` for every `y ∈ C` and `k ≥ 1`.
[Beck] states it for `y` a minimizer and one rule for all steps. -/
theorem condGrad_rate [CompleteSpace H] (hC : Convex ℝ C) (hg : ConvexOn ℝ C g)
    (hf : ConvexOn ℝ C f) (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L)
    (hΩ : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ Ω) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = 2 / (k + 2) ∨
      t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k))
    {y : H} (hy : y ∈ C) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) + g (x k) - (f y + g y) ≤ 2 * L * Ω ^ 2 / k := by
  have hstep := condGrad_le_two_div hC hg hf' hL hL0 hΩ hx0 hpC hp hx ht
  have := le_two_mul_div_of_le_sub_mul_add (a := fun n ↦ f (x n) + g (x n) - (f y + g y))
    (b := fun n ↦ condGradGap f' g C (x n)) (A := L * Ω ^ 2) (by positivity)
    (fun n ↦ sub_le_condGradGap hf (hf' _ (hstep n).1) (hstep n).1 (hpC n) (hp n) hy)
    (fun n ↦ by have := (hstep n).2; linarith) hk
  simpa [mul_assoc] using this

/-- **`O(1 / k)` rate of the conditional gradient norm** [Beck, Theorem 13.14 (b)][Beck]: under
the hypotheses of `ConvexAnalysis.condGrad_rate` and if `F` has a minimizer on `C`, for `k ≥ 3`
some `n` with `⌊k / 2⌋ + 2 ≤ n ≤ k` has `S (x n) ≤ 8 L Ω² / (k - 2)`. -/
theorem condGrad_exists_condGradGap_le_of_convexOn [CompleteSpace H] (hC : Convex ℝ C)
    (hg : ConvexOn ℝ C g) (hf : ConvexOn ℝ C f) (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L)
    (hΩ : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ Ω) (hx0 : x 0 ∈ C)
    (hpC : ∀ k, p k ∈ C) (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + g q) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = 2 / (k + 2) ∨
      t k = min 1 (condGradGap f' g C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧
        IsMinOn (fun s ↦ f (x k + s • (p k - x k)) + g (x k + s • (p k - x k))) (Icc 0 1) (t k))
    {y : H} (hy : y ∈ C) (hmin : IsMinOn (fun y ↦ f y + g y) C y) {k : ℕ} (hk : 3 ≤ k) :
    ∃ n, k / 2 + 2 ≤ n ∧ n ≤ k ∧ condGradGap f' g C (x n) ≤ 8 * L * Ω ^ 2 / (k - 2) := by
  have hstep := condGrad_le_two_div hC hg hf' hL hL0 hΩ hx0 hpC hp hx ht
  have := exists_le_eight_mul_div_of_le_sub_mul_add
    (a := fun n ↦ f (x n) + g (x n) - (f y + g y))
    (b := fun n ↦ condGradGap f' g C (x n)) (A := L * Ω ^ 2) (by positivity)
    (fun n ↦ sub_le_condGradGap hf (hf' _ (hstep n).1) (hstep n).1 (hpC n) (hp n) hy)
    (fun n ↦ sub_nonneg.2 (isMinOn_iff.1 hmin _ (hstep n).1))
    (fun n ↦ by have := (hstep n).2; linarith) hk
  simpa [mul_assoc] using this

end Convex

section StronglyConvexSet

/-- A set `C` is **`σ`-strongly convex** [Beck, Definition 13.22][Beck] if for all `x, y ∈ C`
and `a ∈ [0, 1]` it contains the closed ball around `a x + (1 - a) y` of radius
`σ / 2 · a (1 - a) ‖x - y‖²`. For `σ = 0` this is convexity
(`ConvexAnalysis.isStronglyConvexSet_zero_iff`), and for `σ < 0` every set satisfies it (the
balls are empty or the points of `C` themselves); [Beck] requires `σ > 0` and `C` nonempty. -/
def IsStronglyConvexSet (σ : ℝ) (C : Set H) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ a ∈ Icc (0 : ℝ) 1,
    Metric.closedBall (a • x + (1 - a) • y) (σ / 2 * (a * (1 - a)) * ‖x - y‖ ^ 2) ⊆ C

variable {σ τ : ℝ} {C : Set H}

/-- A `σ`-strongly convex set with `σ ≥ 0` is convex. -/
theorem IsStronglyConvexSet.convex (h : IsStronglyConvexSet σ C) (hσ : 0 ≤ σ) :
    Convex ℝ C := by
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have ha1 : 0 ≤ a * (1 - a) := mul_nonneg ha hb
  exact h x hx y hy a ⟨ha, by linarith⟩ (Metric.mem_closedBall_self (by positivity))

/-- Strong convexity of sets is monotone in the modulus. -/
theorem IsStronglyConvexSet.mono (h : IsStronglyConvexSet σ C) (hτ : τ ≤ σ) :
    IsStronglyConvexSet τ C := fun x hx y hy a ha ↦ by
  refine (Metric.closedBall_subset_closedBall ?_).trans (h x hx y hy a ha)
  have ha1 : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (sub_nonneg.2 ha.2)
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ (zero_le_two (α := ℝ))) ha1
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- `0`-strongly convex sets are the convex sets. -/
theorem isStronglyConvexSet_zero_iff : IsStronglyConvexSet 0 C ↔ Convex ℝ C := by
  refine ⟨fun h ↦ h.convex le_rfl, fun hC x hx y hy a ha ↦ ?_⟩
  simp only [zero_div, zero_mul, Metric.closedBall_zero, singleton_subset_iff]
  exact hC hx hy ha.1 (sub_nonneg.2 ha.2) (by ring)

/-- **Closed balls are strongly convex** [Beck, Example 13.24][Beck]: the closed ball of radius
`r > 0` is `1 / r`-strongly convex. [Beck] derives it from [Beck, Theorem 13.23][Beck]; the
proof here uses the identity `‖a u + (1 - a) v‖² = a ‖u‖² + (1 - a) ‖v‖² - a (1 - a) ‖u - v‖²`. -/
theorem isStronglyConvexSet_closedBall (c : H) {r : ℝ} (hr : 0 < r) :
    IsStronglyConvexSet r⁻¹ (Metric.closedBall c r) := by
  intro x hx y hy a ha z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy hz ⊢
  set w := a • x + (1 - a) • y
  have hwc : w - c = a • (x - c) + (1 - a) • (y - c) := by
    simp only [w]
    module
  have key := mul_norm_sq_add_mul_norm_sq (add_sub_cancel a 1) (x - c) (y - c)
  rw [← hwc, sub_sub_sub_cancel_right] at key
  set D := a * (1 - a) * ‖x - y‖ ^ 2
  have ha1 : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (sub_nonneg.2 ha.2)
  have hD0 : 0 ≤ D := by positivity
  have hxy : ‖x - y‖ ≤ 2 * r := by
    have := norm_sub_le_norm_sub_add_norm_sub x c y
    rw [norm_sub_rev c y] at this
    linarith
  have hDr : D ≤ r ^ 2 := by
    have h1 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
    have h2 : ‖x - y‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
    calc D ≤ 1 / 4 * (2 * r) ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
      _ = r ^ 2 := by ring
  have hwr : ‖w - c‖ ^ 2 ≤ r ^ 2 - D := by
    have h1 : a * ‖x - c‖ ^ 2 ≤ a * r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) ha.1
    have h2 : (1 - a) * ‖y - c‖ ^ 2 ≤ (1 - a) * r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sub_nonneg.2 ha.2)
    simp only [D]
    nlinarith
  have hR : 0 ≤ r - D / (2 * r) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have hw : ‖w - c‖ ≤ r - D / (2 * r) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1 ?_
    have : (r - D / (2 * r)) ^ 2 = r ^ 2 - D + (D / (2 * r)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (D / (2 * r))]
  have hzw : ‖z - w‖ ≤ D / (2 * r) := by
    convert hz using 1
    simp only [D]
    field_simp
  calc ‖z - c‖ = ‖(z - w) + (w - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖z - w‖ + ‖w - c‖ := norm_add_le _ _
    _ ≤ r := by linarith

/-- **Linear minimization over a ball** [Beck, Example 13.10][Beck]: `c - (r / ‖u‖) u` minimizes
`⟪u, ·⟫` on the closed ball of radius `r` around `c` (for `u = 0` this point is `c`). -/
theorem isMinOn_inner_closedBall (c : H) (r : ℝ) (u : H) :
    IsMinOn (fun q ↦ ⟪u, q⟫_ℝ) (Metric.closedBall c r) (c - (r / ‖u‖) • u) := by
  refine isMinOn_iff.2 fun q hq ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hq
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have h1 := neg_le_of_abs_le (abs_real_inner_le_norm u (q - c))
  have h2 : ‖u‖ * ‖q - c‖ ≤ ‖u‖ * r := mul_le_mul_of_nonneg_left hq (norm_nonneg u)
  have e : ⟪u, c - (r / ‖u‖) • u⟫_ℝ = ⟪u, c⟫_ℝ - r * ‖u‖ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [inner_sub_right] at h1
  simp only [e]
  linarith

/-- **Linear minimization over a strongly convex set** [Beck, Lemma 13.26][Beck]: if `C` is
`σ`-strongly convex, `x ∈ C` and `p ∈ C` minimizes `⟪u, ·⟫` on `C`, then
`σ ‖u‖ / 4 · ‖x - p‖² ≤ ⟪u, x - p⟫`. [Beck] states it with a lower bound `δ ≤ ‖u‖`. -/
theorem IsStronglyConvexSet.mul_norm_sub_sq_le_inner (h : IsStronglyConvexSet σ C) {x p u : H}
    (hx : x ∈ C) (hpC : p ∈ C) (hp : IsMinOn (fun q ↦ ⟪u, q⟫_ℝ) C p) :
    σ * ‖u‖ / 4 * ‖x - p‖ ^ 2 ≤ ⟪u, x - p⟫_ℝ := by
  have h0 : 0 ≤ ⟪u, x - p⟫_ℝ := by
    have := isMinOn_iff.1 hp x hx
    rw [inner_sub_right]
    linarith
  rcases lt_or_ge σ 0 with hσ | hσ
  · have : σ * ‖u‖ / 4 * ‖x - p‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hσ.le (norm_nonneg u)) (by norm_num)) (sq_nonneg _)
    linarith
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  set ρ := σ / 8 * ‖x - p‖ ^ 2
  set z := (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • p - (ρ / ‖u‖) • u
  have hz : z ∈ C := by
    refine h x hx p hpC (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [z, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ρ / ‖u‖)]
    rw [div_mul_cancel₀ _ hu0.ne']
    simp only [ρ]
    ring_nf
    rfl
  have h1 := isMinOn_iff.1 hp z hz
  simp only [z, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h1
  have e : ρ / ‖u‖ * ‖u‖ ^ 2 = ρ * ‖u‖ := by
    field_simp
  rw [e] at h1
  rw [inner_sub_right]
  simp only [ρ] at h1
  nlinarith

/-- A decrease of at least `min (c / (2 L)) (1 / 2) S` from the majorization at every `r ∈ [0, 1]`
when `c ‖p - x‖² ≤ S` (the two cases of the proof of [Beck, Theorem 13.27][Beck]). -/
private theorem min_mul_le_of_forall {S D L c Δ : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (hc0 : 0 ≤ c)
    (hc : c * D ≤ S) (h : ∀ r ∈ Icc (0 : ℝ) 1, r * S - r ^ 2 * L / 2 * D ≤ Δ) :
    min (c / (2 * L)) (1 / 2) * S ≤ Δ := by
  have hS : 0 ≤ S := (mul_nonneg hc0 hD).trans hc
  rcases le_or_gt (L * D) S with hLS | hLS
  · have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (c / (2 * L)) (1 / 2)) hS
    nlinarith
  · have hD' : 0 < D := by
      by_contra h0
      have : D = 0 := le_antisymm (not_lt.1 h0) hD
      rw [this, mul_zero] at hLS
      linarith
    have ha : 0 < L * D := mul_pos hL hD'
    have h1 := h (S / (L * D)) ⟨div_nonneg hS ha.le, (div_le_one ha).2 hLS.le⟩
    have e : S / (L * D) * S - (S / (L * D)) ^ 2 * L / 2 * D = S ^ 2 / (2 * L * D) := by
      field_simp
      ring
    have h2 : c / (2 * L) * S ≤ S ^ 2 / (2 * L * D) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hc hS]
    have h3 := mul_le_mul_of_nonneg_right (min_le_left (c / (2 * L)) (1 / 2)) hS
    linarith

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {L δ : ℝ} {x p : ℕ → H} {t : ℕ → ℝ}

/-- **Linear decrease over strongly convex sets** [Beck, Theorem 13.27 (a)][Beck]: the
conditional gradient method on a `σ`-strongly convex set `C`, for `f` convex with an
`L`-Lipschitz gradient on `C` and `‖f' x‖ ≥ δ` on `C`, with adaptive or exact line search steps,
satisfies `f (x (k + 1)) - f y ≤ (1 - λ) (f (x k) - f y)` with
`λ = min (σ δ / (8 L)) (1 / 2)`, for every `y ∈ C`. [Beck] assumes `C` compact and `y` a
minimizer; compactness is used there only for the existence of the steps, which are hypotheses
here. -/
theorem condGrad_sub_le_mul_of_isStronglyConvexSet (hC : IsStronglyConvexSet σ C)
    (hσ : 0 ≤ σ) (hf : ConvexOn ℝ C f) (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ C, δ ≤ ‖f' x‖) (hx0 : x 0 ∈ C) (hpC : ∀ k, p k ∈ C)
    (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = min 1 (condGradGap f' 0 C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fun s ↦ f (x k + s • (p k - x k))) (Icc 0 1) (t k))
    {y : H} (hy : y ∈ C) (k : ℕ) :
    f (x (k + 1)) - f y ≤ (1 - min (σ * δ / (8 * L)) (1 / 2)) * (f (x k) - f y) := by
  have hCc := hC.convex hσ
  have hg0 : ConvexOn ℝ C (0 : H → ℝ) := convexOn_const 0 hCc
  have hp' : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ + (0 : H → ℝ) q) C (p k) := by
    simpa using hp
  have ht' : ∀ k, t k = min 1 (condGradGap f' 0 C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fun s ↦ f (x k + s • (p k - x k)) +
        (0 : H → ℝ) (x k + s • (p k - x k))) (Icc 0 1) (t k) := by
    simpa using ht
  obtain ⟨hmem, hle⟩ := condGrad_le_of_adaptive_or_isMinOn hCc hg0 hf' hL hL0 hx0 hpC hp' hx ht' k
  have hSeq : condGradGap f' 0 C (x k) = ⟪f' (x k), x k - p k⟫_ℝ := by
    rw [condGradGap_eq (hpC k) (hp' k)]
    simp
  have hcD : σ * δ / 4 * ‖p k - x k‖ ^ 2 ≤ condGradGap f' 0 C (x k) := by
    have := hC.mul_norm_sub_sq_le_inner hmem (hpC k) (hp k)
    rw [norm_sub_rev] at this
    rw [hSeq]
    refine le_trans ?_ this
    have := hδ _ hmem
    gcongr
  have hdec := min_mul_le_of_forall (Δ := f (x k) - f (x (k + 1))) hL0 (sq_nonneg _)
    (by positivity) hcD fun r hr ↦ by
    have := hle r hr
    simp only [Pi.zero_apply, add_zero] at this
    linarith
  have hgap := sub_le_condGradGap hf (hf' _ hmem) hmem (hpC k) (hp' k) hy
  simp only [Pi.zero_apply, add_zero] at hgap
  have e : σ * δ / (8 * L) = σ * δ / 4 / (2 * L) := by
    field_simp
    ring
  rw [e]
  have hlam : 0 ≤ min (σ * δ / 4 / (2 * L)) (1 / 2) := le_min (by positivity) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hgap hlam]

/-- **Linear convergence over strongly convex sets** [Beck, Theorem 13.27 (b)][Beck]: under the
hypotheses of `ConvexAnalysis.condGrad_sub_le_mul_of_isStronglyConvexSet`,
`f (x k) - f y ≤ (1 - λ)ᵏ (f (x 0) - f y)` with `λ = min (σ δ / (8 L)) (1 / 2)`. -/
theorem condGrad_sub_le_pow_mul_of_isStronglyConvexSet (hC : IsStronglyConvexSet σ C)
    (hσ : 0 ≤ σ) (hf : ConvexOn ℝ C f) (hf' : ∀ x ∈ C, HasGradientWithinAt f (f' x) C x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL0 : 0 < L) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x ∈ C, δ ≤ ‖f' x‖) (hx0 : x 0 ∈ C) (hpC : ∀ k, p k ∈ C)
    (hp : ∀ k, IsMinOn (fun q ↦ ⟪f' (x k), q⟫_ℝ) C (p k))
    (hx : ∀ k, x (k + 1) = x k + t k • (p k - x k))
    (ht : ∀ k, t k = min 1 (condGradGap f' 0 C (x k) / (L * ‖p k - x k‖ ^ 2)) ∨
      t k ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fun s ↦ f (x k + s • (p k - x k))) (Icc 0 1) (t k))
    {y : H} (hy : y ∈ C) (k : ℕ) :
    f (x k) - f y ≤ (1 - min (σ * δ / (8 * L)) (1 / 2)) ^ k * (f (x 0) - f y) := by
  have hlam : 0 ≤ 1 - min (σ * δ / (8 * L)) (1 / 2) := by
    linarith [min_le_right (σ * δ / (8 * L)) (1 / 2)]
  induction k with
  | zero => simp
  | succ k ih =>
    have := condGrad_sub_le_mul_of_isStronglyConvexSet hC hσ hf hf' hL hL0 hδ0 hδ hx0 hpC hp hx
      ht hy k
    rw [pow_succ']
    calc _ ≤ _ := this
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hlam

end StronglyConvexSet

end ConvexAnalysis
