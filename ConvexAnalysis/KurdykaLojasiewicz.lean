/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ClusterPoints
public import ConvexAnalysis.LimitingSubdifferential
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# The Kurdyka–Łojasiewicz property

The **Kurdyka–Łojasiewicz (KL) property** of a function `f : H → EReal` on a real inner product
space at a point `x₀ ∈ dom ∂_L f`: up to a concave reparametrization `φ` of the values, the
limiting subgradients near `x₀` are bounded away from `0`,
`φ' (f x - f x₀) ‖u‖ ≥ 1` for `u ∈ ∂_L f x`, `x` near `x₀` and `f x₀ < f x < f x₀ + η`
[ABS, Definition 2.4][AttouchBolteSvaiter2013], [BST, Definition 2.3][BolteSabachTeboulle2014].
It holds at every noncritical point, for the Łojasiewicz functions `φ s = c s ^ (1 - θ)` under
the Łojasiewicz inequality, for convex functions with power growth, and uniformly on compact sets
on which `f` is constant. The **abstract convergence theorem** of Attouch, Bolte and Svaiter
[ABS, Theorem 2.9][AttouchBolteSvaiter2013] turns it into convergence of descent methods: a
sequence with sufficient decrease (H1), a relative error bound for a limiting subgradient (H2),
and a convergent subsequence along which the values converge (H3) has finite length and converges
to a critical point, if `f` has the KL property at the cluster point. As an application, bounded
iterates of the proximal point method for a nonconvex lower semicontinuous KL function converge to
a critical point.

## Main definitions

* `ConvexAnalysis.IsDesingularizing η φ`: `φ` is a desingularizing function on `[0, η)`, the
  class `Φ_η` of [BST, Section 2.4][BolteSabachTeboulle2014]: continuous and concave on `[0, η)`,
  `φ 0 = 0`, `C¹` with `φ' > 0` on `(0, η)`.
* `ConvexAnalysis.HasKLPropertyAt f x₀`: the Kurdyka–Łojasiewicz property at `x₀ ∈ dom ∂_L f`.
* `ConvexAnalysis.IsKLFunction f`: `f` has the KL property at every point of `dom ∂_L f`.

## Main statements

* `ConvexAnalysis.hasKLPropertyAt_iff_infEDist`: the definition in the form of the references,
  with `dist (0, ∂_L f x) ∈ [0, ∞]`.
* `ConvexAnalysis.hasKLPropertyAt_of_not_isCriticalPoint`: **KL holds at every noncritical point
  of `dom ∂_L f`** [ABS, Remark 2.5 (a)][AttouchBolteSvaiter2013], for every `f`; so
  `ConvexAnalysis.isKLFunction_iff`: `f` is a KL function iff it has the KL property at its
  critical points.
* `ConvexAnalysis.isDesingularizing_const_mul_rpow`: the Łojasiewicz desingularizing functions
  `c s ^ (1 - θ)`, `θ ∈ [0, 1)` [BST, Remark 3.4 (ii)][BolteSabachTeboulle2014], and
  `ConvexAnalysis.hasKLPropertyAt_of_rpow_le`: the Łojasiewicz inequality
  `(f x - f x₀) ^ θ ≤ c ‖u‖` implies the KL property.
* `ConvexAnalysis.ConvexFun.hasKLPropertyAt_of_growth`: a convex `f` with
  `f x ≥ f x₀ + c ‖x - x₀‖ ^ p` near `x₀`, `p ≥ 1`, has the KL property at `x₀`, with the
  Łojasiewicz exponent `1 - 1 / p` (an elementary argument); examples
  `ConvexAnalysis.isKLFunction_norm` (`θ = 0`) and `ConvexAnalysis.isKLFunction_norm_sq`
  (`θ = 1 / 2`).
* `ConvexAnalysis.IsCompact.exists_isDesingularizing_of_hasKLPropertyAt`: the **uniformized KL
  property** on a compact set on which `f` is constant [BST, Lemma 3.6][BolteSabachTeboulle2014].
* The **abstract convergence theorem** [ABS, Theorem 2.9][AttouchBolteSvaiter2013]:
  `ConvexAnalysis.HasKLPropertyAt.summable_norm_sub_of_descent` (finite length),
  `ConvexAnalysis.HasKLPropertyAt.tendsto_of_descent` (convergence to the cluster point) and
  `ConvexAnalysis.HasKLPropertyAt.isCriticalPoint_of_descent` (the limit is critical), with
  `ConvexAnalysis.tendsto_apply_of_descent` (`f (x k) → f z`,
  [ABS, Lemma 2.6][AttouchBolteSvaiter2013]);
  `ConvexAnalysis.IsKLFunction.exists_tendsto_of_descent`: **bounded sequences** with (H1), (H2)
  and convergent values along convergent subsequences converge to a critical point of a KL
  function, in finite dimension (the abstract form of the argument of
  [BST, Theorem 3.1][BolteSabachTeboulle2014] and [ABS, Theorem 4.2][AttouchBolteSvaiter2013]).
* Tools for the hypotheses of descent methods: `ConvexAnalysis.antitone_of_descent`,
  `ConvexAnalysis.summable_norm_sub_sq_of_descent` and `ConvexAnalysis.tendsto_norm_sub_of_descent`
  (square-summable steps under (H1) with values bounded below),
  `ConvexAnalysis.LowerSemicontinuousAt.exists_tendsto_of_descent` (real limit of the values,
  steps `→ 0` and `x (ψ j + 1) → z` at a point of lower semicontinuity),
  `ConvexAnalysis.Antitone.tendsto_of_tendsto_comp`;
  `ConvexAnalysis.isCriticalPoint_of_tendsto_of_descent` (cluster points with convergent values are
  critical, no KL property needed) and `ConvexAnalysis.exists_forall_mapClusterPt_eq_of_descent`
  (`f` is finite and constant on the cluster points of a bounded sequence), the abstract forms of
  [BST, Lemma 3.5 (i), (iv)][BolteSabachTeboulle2014].
* `ConvexAnalysis.hasKLPropertyAt_of_eventually_eq_top`: **KL at isolated points of the domain**,
  for example for smooth functions plus indicators of discrete sets.
* Proximal steps on a linearization: `ConvexAnalysis.IsProxAt.add_inner_add_norm_sq_le` (a
  proximal point of `s f` at `x - s v` minimizes `f y + ⟪y - x, v⟫ + ‖y - x‖² / (2 s)`) and
  `ConvexAnalysis.tendsto_apply_of_isProxAt` (convergence of the values along proximal steps at a
  point of lower semicontinuity), used for the proximal point method here and for PALM and the
  proximal gradient method in `PALM.lean`.
* The **proximal point method** for nonconvex `f` [ABS, Section 4][AttouchBolteSvaiter2013]:
  `ConvexAnalysis.IsProxAt.add_norm_sub_sq_div_le` (sufficient decrease of a step),
  `ConvexAnalysis.proximalPoint_tendsto_apply_of_tendsto` (H3 for lower semicontinuous `f`, the
  case `v = 0` of `ConvexAnalysis.tendsto_apply_of_isProxAt`),
  `ConvexAnalysis.proximalPoint_exists_tendsto_of_isKLFunction` (bounded iterates with steps
  `γ k ∈ [γ₀, γ₁]` converge to a critical point) and
  `ConvexAnalysis.proximalPoint_tendsto_of_hasKLPropertyAt`.

## Implementation notes

The KL inequality is stated with real values, `1 ≤ φ' (f x - f x₀) ‖u‖` for all `u ∈ ∂_L f x`,
which is the form the proofs use; `ConvexAnalysis.hasKLPropertyAt_iff_infEDist` relates it to the
form `φ' (f x - f x₀) dist (0, ∂_L f x) ≥ 1` of the references through
`ConvexAnalysis.ofReal_le_infEDist_zero_limitingSubdifferential_iff`. Where `f x₀ < f x < f x₀ + η`,
both values are real, and `f x - f x₀` is written `(f x).toReal - (f x₀).toReal`. The references
allow `η = ∞`; a desingularizing function on `[0, ∞)` is one on every `[0, η)`
(`ConvexAnalysis.IsDesingularizing.mono`), so the KL property is the same with `η` real. The
neighbourhood `U` is a filter condition `∀ᶠ x in 𝓝 x₀`. `dom ∂_L f` is written
`(limitingSubdifferential f x).Nonempty`; it makes `f x₀` finite. The references define KL
functions as proper lower semicontinuous functions with the KL property; here properness and lower
semicontinuity are separate hypotheses where a result needs them. A concave function that is
differentiable on `(0, η)` is automatically `C¹` there, so the `C¹` condition of `Φ_η` is no
restriction; it is kept as in the references.

The abstract convergence theorem is stated with the hypotheses (H1)–(H3) of
[ABS, Section 2.3][AttouchBolteSvaiter2013] as they are, with `f (x k)` in `EReal` (so `f (x 0)`
may be `⊤`), so that the nonconvex proximal gradient method and PALM
[BST, Lemmas 3.3, 3.4, 3.5][BolteSabachTeboulle2014] can instantiate it. It needs no lower
semicontinuity, no completeness and no finite dimension: (H3) provides the cluster point and the
convergence of the values, the Cauchy sequence converges to its cluster point, and the closed graph
of `∂_L f` along `f`-attentive sequences (`ConvexAnalysis.mem_limitingSubdifferential_of_tendsto`)
gives criticality. The proof follows [ABS, Lemma 2.6][AttouchBolteSvaiter2013]: the KL inequality,
concavity of `φ` and (H1), (H2) give `2 ‖x (k + 1) - x k‖ ≤ ‖x k - x (k - 1)‖ + (b / a) (φ (f (x k)
- f z) - φ (f (x (k + 1)) - f z))` as long as `x k` stays in the KL neighbourhood, and an
induction from an index where `x k` is close to `z`, the step is small and `φ (f (x k) - f z)` is
small keeps the sequence there. The bounded form needs (H3) along every convergent subsequence,
which is what [BST, Lemma 3.5][BolteSabachTeboulle2014] proves for PALM; it uses the KL property
only at one cluster point, so the uniformized KL property is not needed for convergence.

For the proximal point method the iterates are hypotheses `IsProxAt (γ k f) (x (k + 1)) (x k)`;
they exist for lower semicontinuous `f` bounded below in finite dimension
(`ConvexAnalysis.LowerSemicontinuous.exists_isProxAt_const_mul`). [ABS, Theorem 4.2]
[AttouchBolteSvaiter2013] treats an inexact method and assumes `f` continuous on its domain; for
exact steps lower semicontinuity suffices, by the argument of
[ABS, Remark 5.2 (a)][AttouchBolteSvaiter2013], and `f` need not be bounded below: it is bounded
below along the iterates because the values converge along a subsequence.

Not formalized: the convergence rates under a Łojasiewicz exponent (finite convergence for
`θ = 0`, linear for `θ ∈ (0, 1/2]`, sublinear for `θ ∈ (1/2, 1)`, [AttouchBolte2009],
[BST, Remark 3.4][BolteSabachTeboulle2014]); the KL property of semi-algebraic and tame functions;
the local convergence results [ABS, Theorems 2.10, 2.12][AttouchBolteSvaiter2013] and the inexact
methods of [ABS, Sections 3–6][AttouchBolteSvaiter2013].

optlib (`Optlib/Function/KL.lean`) defines desingularizing functions, the KL property for real
valued `f` with optlib's limiting subdifferential, KL at noncritical points and the uniformized KL
property, and proves the convergence of its block coordinate descent method directly; its
`KL_property_with_regularization` (a definition only, the KL inequality in chain-rule form) is not
formalized here. Here `f` takes values in `EReal`, the abstract theorem of [ABS] is proved once
for all methods, and the proofs are written anew. Mathlib has no Kurdyka–Łojasiewicz or Łojasiewicz
inequality, and no open Mathlib pull request proposes one (searched for "Kurdyka", "Lojasiewicz",
"Łojasiewicz", "KL property" and "desingularizing").

## References

* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and
  tame problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129; results are cited with
  the numbers of the authors' public version (HAL hal-00790042): Definition 2.4, Remark 2.5,
  Lemma 2.6, Theorem 2.9, Theorem 4.2, Remark 5.2.
* [J. Bolte, S. Sabach, M. Teboulle, *Proximal alternating linearized minimization for nonconvex
  and nonsmooth problems*][BolteSabachTeboulle2014], Math. Program. 146 (2014), 459–494; results
  are cited with the numbers of the authors' public version (Section 2.4, Definition 2.3,
  Lemmas 3.3–3.6, Theorem 3.1, Remark 3.4).
* [H. Attouch, J. Bolte, *On the convergence of the proximal algorithm for nonsmooth functions
  involving analytic features*][AttouchBolte2009], Math. Program. 116 (2009), 5–16.

## Tags

Kurdyka–Łojasiewicz property, Łojasiewicz inequality, desingularizing function, KL function,
finite length, descent method, sufficient decrease, relative error, proximal point method,
nonconvex optimization
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Desingularizing functions -/

/-- `φ` is a **desingularizing function** on `[0, η)`: `φ` belongs to the class `Φ_η` of
[BST, Section 2.4][BolteSabachTeboulle2014] and [ABS, Definition 2.4][AttouchBolteSvaiter2013].
It is continuous and concave on `[0, η)`, `φ 0 = 0`, `C¹` on `(0, η)`, and `φ' > 0` there. The
values of `φ` outside `[0, η)` play no role. -/
structure IsDesingularizing (η : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- `φ 0 = 0`. -/
  map_zero : φ 0 = 0
  /-- `φ` is continuous on `[0, η)`. -/
  continuousOn : ContinuousOn φ (Ico 0 η)
  /-- `φ` is concave on `[0, η)`. -/
  concaveOn : ConcaveOn ℝ (Ico 0 η) φ
  /-- `φ` is continuously differentiable on `(0, η)`. -/
  contDiffOn : ContDiffOn ℝ 1 φ (Ioo 0 η)
  /-- The derivative of `φ` is positive on `(0, η)`. -/
  deriv_pos : ∀ s ∈ Ioo 0 η, 0 < deriv φ s

namespace IsDesingularizing

variable {η η' : ℝ} {φ ψ : ℝ → ℝ}

/-- A desingularizing function is differentiable on `(0, η)`. -/
theorem differentiableAt (h : IsDesingularizing η φ) {s : ℝ} (hs : s ∈ Ioo 0 η) :
    DifferentiableAt ℝ φ s :=
  (h.contDiffOn.differentiableOn one_ne_zero s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)

/-- A desingularizing function is strictly increasing on `[0, η)`. -/
theorem strictMonoOn (h : IsDesingularizing η φ) : StrictMonoOn φ (Ico 0 η) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 η) h.continuousOn fun s hs ↦
    h.deriv_pos s (by simpa using hs)

/-- A desingularizing function is nonnegative on `[0, η)`. -/
theorem nonneg (h : IsDesingularizing η φ) {s : ℝ} (hs : s ∈ Ico 0 η) : 0 ≤ φ s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [h.map_zero]
  · rw [← h.map_zero]
    exact (h.strictMonoOn ⟨le_rfl, hs.1.trans_lt hs.2⟩ hs hs0).le

/-- The concavity inequality `φ' (s) (s - t) ≤ φ s - φ t` for `0 ≤ t ≤ s < η`, `0 < s`. -/
theorem deriv_mul_sub_le (h : IsDesingularizing η φ) {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hs : s < η) (hs0 : 0 < s) : deriv φ s * (s - t) ≤ φ s - φ t := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · simp
  have := h.concaveOn.deriv_le_slope ⟨ht, hlt.trans hs⟩ ⟨hs0.le, hs⟩ hlt
    (h.differentiableAt ⟨hs0, hs⟩)
  rwa [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at this

/-- A desingularizing function on `[0, η)` is one on `[0, η')` for `η' ≤ η`. -/
theorem mono (h : IsDesingularizing η φ) (hη : η' ≤ η) : IsDesingularizing η' φ where
  map_zero := h.map_zero
  continuousOn := h.continuousOn.mono (Ico_subset_Ico_right hη)
  concaveOn := h.concaveOn.subset (Ico_subset_Ico_right hη) (convex_Ico 0 η')
  contDiffOn := h.contDiffOn.mono (Ioo_subset_Ioo_right hη)
  deriv_pos s hs := h.deriv_pos s (Ioo_subset_Ioo_right hη hs)

/-- The sum of two desingularizing functions is desingularizing. -/
theorem add (hφ : IsDesingularizing η φ) (hψ : IsDesingularizing η ψ) :
    IsDesingularizing η (φ + ψ) where
  map_zero := by simp [hφ.map_zero, hψ.map_zero]
  continuousOn := hφ.continuousOn.add hψ.continuousOn
  concaveOn := hφ.concaveOn.add hψ.concaveOn
  contDiffOn := hφ.contDiffOn.add hψ.contDiffOn
  deriv_pos s hs := by
    rw [deriv_add (hφ.differentiableAt hs) (hψ.differentiableAt hs)]
    exact add_pos (hφ.deriv_pos s hs) (hψ.deriv_pos s hs)

end IsDesingularizing

/-- The derivative of `s ↦ c s ^ p`. -/
private theorem deriv_const_mul_rpow (c p s : ℝ) :
    deriv (fun s : ℝ ↦ c * s ^ p) s = c * (p * s ^ (p - 1)) := by
  rw [deriv_const_mul_field, Real.deriv_rpow_const]

/-- The **Łojasiewicz desingularizing functions** `φ s = c s ^ (1 - θ)`, `c > 0`, `θ ∈ [0, 1)`,
on every interval `[0, η)` [BST, Remark 3.4 (ii)][BolteSabachTeboulle2014]. -/
theorem isDesingularizing_const_mul_rpow {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (η : ℝ) : IsDesingularizing η fun s ↦ c * s ^ (1 - θ) where
  map_zero := by rw [Real.zero_rpow (by linarith), mul_zero]
  continuousOn := (continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousOn
  concaveOn := by
    have h := ((Real.concaveOn_rpow (p := 1 - θ) (by linarith) (by linarith)).subset
      Ico_subset_Ici_self (convex_Ico 0 η)).smul hc.le
    simpa only [smul_eq_mul] using h
  contDiffOn s hs :=
    (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hs.1.ne')).contDiffWithinAt
  deriv_pos s hs := by
    rw [deriv_const_mul_rpow]
    have := Real.rpow_pos_of_pos hs.1 (1 - θ - 1)
    have : 0 < 1 - θ := by linarith
    positivity

/-- Linear desingularizing functions `φ s = c s`, `c > 0` (the Łojasiewicz exponent `θ = 0`). -/
theorem isDesingularizing_const_mul {c : ℝ} (hc : 0 < c) (η : ℝ) :
    IsDesingularizing η fun s ↦ c * s := by
  simpa using isDesingularizing_const_mul_rpow hc le_rfl one_pos η

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The Kurdyka–Łojasiewicz property -/

/-- `f` has the **Kurdyka–Łojasiewicz property** at `x₀`
[ABS, Definition 2.4][AttouchBolteSvaiter2013], [BST, Definition 2.3][BolteSabachTeboulle2014]:
`x₀ ∈ dom ∂_L f`, and there are `η > 0`, a desingularizing function `φ` on `[0, η)` and a
neighbourhood `U` of `x₀` such that `φ' (f x - f x₀) ‖u‖ ≥ 1` for all `x ∈ U` with
`f x₀ < f x < f x₀ + η` and all `u ∈ ∂_L f x`. The form with the distance from `0` to `∂_L f x`,
as in the references, is `ConvexAnalysis.hasKLPropertyAt_iff_infEDist`. -/
def HasKLPropertyAt (f : H → EReal) (x₀ : H) : Prop :=
  (limitingSubdifferential f x₀).Nonempty ∧ ∃ η > 0, ∃ φ : ℝ → ℝ, IsDesingularizing η φ ∧
    ∀ᶠ x in 𝓝 x₀, f x₀ < f x → f x < f x₀ + η →
      ∀ u ∈ limitingSubdifferential f x, 1 ≤ deriv φ ((f x).toReal - (f x₀).toReal) * ‖u‖

/-- `f` is a **KL function** [ABS, Definition 2.4][AttouchBolteSvaiter2013],
[BST, Definition 2.3][BolteSabachTeboulle2014]: `f` has the Kurdyka–Łojasiewicz property at every
point of `dom ∂_L f`. The references also require `f` to be proper and lower semicontinuous;
here these are separate hypotheses where they are needed. -/
def IsKLFunction (f : H → EReal) : Prop :=
  ∀ x, (limitingSubdifferential f x).Nonempty → HasKLPropertyAt f x

variable {f : H → EReal} {x₀ : H}

/-- A value strictly between `r` and `r + η` is a real number. -/
private theorem exists_coe_of_lt_of_lt {e : EReal} {r η : ℝ} (h1 : (r : EReal) < e)
    (h2 : e < (r : EReal) + η) : ∃ t : ℝ, e = t ∧ r < t ∧ t < r + η := by
  induction e using EReal.rec with
  | bot => exact absurd h1 not_lt_bot
  | top => exact absurd h2 (by rw [← EReal.coe_add]; exact not_lt_of_ge le_top)
  | coe t =>
    rw [← EReal.coe_add] at h2
    exact ⟨t, rfl, EReal.coe_lt_coe_iff.1 h1, EReal.coe_lt_coe_iff.1 h2⟩

omit [InnerProductSpace ℝ H] in
/-- `p ‖u‖ ≥ 1` for all `u ∈ S` iff `p dist (0, S) ≥ 1`, for `p > 0`. -/
theorem one_le_ofReal_mul_infEDist_iff {S : Set H} {p : ℝ} (hp : 0 < p) :
    1 ≤ ENNReal.ofReal p * infEDist 0 S ↔ ∀ u ∈ S, 1 ≤ p * ‖u‖ := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  rw [← ENNReal.inv_le_iff_le_mul (fun _ ↦ hp') (fun h ↦ absurd h ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_inv_of_pos hp, le_infEDist]
  refine forall₂_congr fun u _ ↦ ?_
  rw [edist_comm, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
    inv_le_iff_one_le_mul₀' hp]

/-- The Kurdyka–Łojasiewicz property in the form of the references,
`φ' (f x - f x₀) dist (0, ∂_L f x) ≥ 1` with the distance in `[0, ∞]`. -/
theorem hasKLPropertyAt_iff_infEDist :
    HasKLPropertyAt f x₀ ↔ (limitingSubdifferential f x₀).Nonempty ∧ ∃ η > 0, ∃ φ : ℝ → ℝ,
      IsDesingularizing η φ ∧ ∀ᶠ x in 𝓝 x₀, f x₀ < f x → f x < f x₀ + η →
        1 ≤ ENNReal.ofReal (deriv φ ((f x).toReal - (f x₀).toReal)) *
          infEDist 0 (limitingSubdifferential f x) := by
  refine and_congr_right fun ⟨u₀, hu₀⟩ ↦ ?_
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  refine exists_congr fun η ↦ and_congr_right fun _ ↦ exists_congr fun φ ↦
    and_congr_right fun hφ ↦ eventually_congr (Eventually.of_forall fun x ↦ ?_)
  refine imp_congr_right fun h1 ↦ imp_congr_right fun h2 ↦ ?_
  rw [hr] at h1 h2 ⊢
  obtain ⟨t, ht, hrt, htη⟩ := exists_coe_of_lt_of_lt h1 h2
  rw [ht, EReal.toReal_coe, EReal.toReal_coe]
  exact (one_le_ofReal_mul_infEDist_iff (hφ.deriv_pos _ ⟨by linarith, by linarith⟩)).symm

/-! ### Basic results -/

/-- Near a noncritical point `x₀` with `f x₀ = r` finite, the limiting subgradients are bounded
away from `0` along `f`-attentive neighbourhoods. -/
theorem exists_le_norm_of_not_isCriticalPoint {r : ℝ} (hr : f x₀ = r)
    (hc : ¬IsCriticalPoint f x₀) :
    ∃ c > 0, ∃ δ > 0, ∀ x, dist x x₀ < δ → ∀ t : ℝ, f x = t → |t - r| < δ →
      ∀ u ∈ limitingSubdifferential f x, c ≤ ‖u‖ := by
  by_contra hne
  push Not at hne
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  choose xs hxs ts hts htr us hus hun using fun n : ℕ ↦ hne _ (hpos n) _ (hpos n)
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine hc (mem_limitingSubdifferential_of_tendsto_of_eq_coe (l := atTop) hr ?_ ?_ ?_
    (Eventually.of_forall hus))
  · exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ (hxs n).le) hlim)
  · rw [show (fun n ↦ f (xs n)) = fun n ↦ ((ts n : ℝ) : EReal) from funext hts]
    refine EReal.tendsto_coe.2 (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) hlim))
    rw [Real.dist_eq]
    exact (htr n).le
  · exact squeeze_zero_norm (fun n ↦ (hun n).le) hlim

/-- **The Kurdyka–Łojasiewicz property holds at every noncritical point of `dom ∂_L f`**, with a
linear desingularizing function [ABS, Remark 2.5 (a)][AttouchBolteSvaiter2013] (there for proper
lower semicontinuous `f`; no hypothesis on `f` is needed). -/
theorem hasKLPropertyAt_of_not_isCriticalPoint (hx : (limitingSubdifferential f x₀).Nonempty)
    (hc : ¬IsCriticalPoint f x₀) : HasKLPropertyAt f x₀ := by
  obtain ⟨u₀, hu₀⟩ := hx
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  obtain ⟨c, hc0, δ, hδ, h⟩ := exists_le_norm_of_not_isCriticalPoint hr hc
  refine ⟨⟨u₀, hu₀⟩, δ, hδ, fun s ↦ c⁻¹ * s, isDesingularizing_const_mul (inv_pos.2 hc0) δ, ?_⟩
  filter_upwards [ball_mem_nhds x₀ hδ] with x hx h1 h2 u hu
  rw [hr] at h1 h2
  obtain ⟨t, ht, hrt, htη⟩ := exists_coe_of_lt_of_lt h1 h2
  have := h x hx t ht (abs_lt.2 ⟨by linarith, by linarith⟩) u hu
  have hd : ∀ s, deriv (fun s ↦ c⁻¹ * s) s = c⁻¹ := fun s ↦ by simp
  rw [hd, inv_mul_eq_div, one_le_div hc0]
  exact this

/-- `f` is a KL function iff it has the Kurdyka–Łojasiewicz property at each of its critical
points, since the property holds at the noncritical points of `dom ∂_L f`. -/
theorem isKLFunction_iff : IsKLFunction f ↔ ∀ x, IsCriticalPoint f x → HasKLPropertyAt f x :=
  ⟨fun h x hx ↦ h x ⟨0, hx⟩, fun h x hx ↦ by
    by_cases hc : IsCriticalPoint f x
    · exact h x hc
    · exact hasKLPropertyAt_of_not_isCriticalPoint hx hc⟩

/-- **KL at isolated points of the domain**: if `f x₀` is finite and `f = ⊤` at all other points
near `x₀`, then `f` has the Kurdyka–Łojasiewicz property at `x₀`, with any desingularizing
function: the KL inequality is vacuous near `x₀`, and `x₀` is a local minimum, hence critical.
This covers sums of smooth functions and indicators of discrete sets. -/
theorem hasKLPropertyAt_of_eventually_eq_top (h0 : x₀ ∈ effectiveDomain f) (h1 : ⊥ < f x₀)
    (h : ∀ᶠ y in 𝓝 x₀, y ≠ x₀ → f y = ⊤) : HasKLPropertyAt f x₀ := by
  have hmin : IsLocalMin f x₀ := h.mono fun y hy ↦ by
    by_cases hyx : y = x₀
    · rw [hyx]
    · rw [hy hyx]; exact le_top
  refine ⟨⟨0, IsLocalMin.isCriticalPoint hmin h0 h1⟩, 1, one_pos, _,
    isDesingularizing_const_mul one_pos 1, h.mono fun y hy hlt hlt' ↦ ?_⟩
  by_cases hyx : y = x₀
  · rw [hyx] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [hy hyx] at hlt'
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r := ⟨_, (EReal.coe_toReal h0.ne h1.ne').symm⟩
    rw [hr, ← EReal.coe_add] at hlt'
    exact absurd hlt' (not_lt.2 le_top)

/-- **Łojasiewicz inequality ⇒ KL**: if `(f x - f x₀) ^ θ ≤ c ‖u‖` for `u ∈ ∂_L f x` near `x₀`
with `f x₀ < f x < f x₀ + η`, `θ ∈ [0, 1)`, then `f` has the Kurdyka–Łojasiewicz property at
`x₀`, with the desingularizing function `φ s = c / (1 - θ) s ^ (1 - θ)` of
[BST, Remark 3.4 (ii)][BolteSabachTeboulle2014]. -/
theorem hasKLPropertyAt_of_rpow_le {c θ η : ℝ} (hx : (limitingSubdifferential f x₀).Nonempty)
    (hc : 0 < c) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hη : 0 < η)
    (h : ∀ᶠ x in 𝓝 x₀, f x₀ < f x → f x < f x₀ + η → ∀ u ∈ limitingSubdifferential f x,
      ((f x).toReal - (f x₀).toReal) ^ θ ≤ c * ‖u‖) :
    HasKLPropertyAt f x₀ := by
  have hθ : 0 < 1 - θ := by linarith
  refine ⟨hx, η, hη, fun s ↦ c / (1 - θ) * s ^ (1 - θ),
    isDesingularizing_const_mul_rpow (div_pos hc hθ) hθ0 hθ1 η, ?_⟩
  obtain ⟨u₀, hu₀⟩ := hx
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  filter_upwards [h] with x hx h1 h2 u hu
  have hle := hx h1 h2 u hu
  rw [hr] at h1 h2
  obtain ⟨t, ht, hrt, htη⟩ := exists_coe_of_lt_of_lt h1 h2
  rw [hr, ht, EReal.toReal_coe, EReal.toReal_coe] at hle ⊢
  have hs : 0 < (t - r) ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have key : c / (1 - θ) * ((1 - θ) * (t - r) ^ (1 - θ - 1)) = c / (t - r) ^ θ := by
    rw [show 1 - θ - 1 = -θ by ring, Real.rpow_neg (by linarith)]
    field_simp
  rw [deriv_const_mul_rpow, key, div_mul_eq_mul_div, le_div_iff₀ hs, one_mul]
  exact hle

/-- Finitely many desingularizing functions `φ i` on `[0, η i)` have a common majorant of their
derivatives: a desingularizing `ψ` on `[0, η₀)`, `η₀ ≤ η i`, with `φ i' ≤ ψ'` on `(0, η₀)`. -/
private theorem exists_isDesingularizing_forall_deriv_le {ι : Type*} (t : Finset ι)
    (η : ι → ℝ) (φ : ι → ℝ → ℝ) (hη : ∀ i ∈ t, 0 < η i)
    (hφ : ∀ i ∈ t, IsDesingularizing (η i) (φ i)) :
    ∃ η₀ > 0, ∃ ψ : ℝ → ℝ, IsDesingularizing η₀ ψ ∧
      ∀ i ∈ t, η₀ ≤ η i ∧ ∀ s ∈ Ioo 0 η₀, deriv (φ i) s ≤ deriv ψ s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun s ↦ s, by simpa using isDesingularizing_const_mul one_pos 1,
      by simp⟩
  | insert a t ha ih =>
    obtain ⟨η₀, hη₀, ψ, hψ, h⟩ := ih (fun i hi ↦ hη i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))
    have ha' := hφ a (Finset.mem_insert_self a t)
    have hψ' := hψ.mono (min_le_left η₀ (η a))
    have ha'' := ha'.mono (min_le_right η₀ (η a))
    refine ⟨min η₀ (η a), lt_min hη₀ (hη a (Finset.mem_insert_self a t)), φ a + ψ,
      ha''.add hψ', fun i hi ↦ ?_⟩
    have hderiv : ∀ s ∈ Ioo 0 (min η₀ (η a)),
        deriv (φ a + ψ) s = deriv (φ a) s + deriv ψ s := fun s hs ↦
      deriv_add (ha''.differentiableAt hs) (hψ'.differentiableAt hs)
    rcases Finset.mem_insert.1 hi with rfl | hi
    · refine ⟨min_le_right _ _, fun s hs ↦ ?_⟩
      rw [hderiv s hs]
      linarith [hψ'.deriv_pos s hs]
    · obtain ⟨hi1, hi2⟩ := h i hi
      refine ⟨(min_le_left _ _).trans hi1, fun s hs ↦ ?_⟩
      rw [hderiv s hs]
      linarith [ha''.deriv_pos s hs, hi2 s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩]

/-- **Uniformized Kurdyka–Łojasiewicz property** [BST, Lemma 3.6][BolteSabachTeboulle2014]: if
`f` has the KL property at every point of a compact set `Ω` on which `f` has the constant value
`μ`, then one `ε > 0`, `η > 0` and desingularizing `φ` serve for all points within distance `ε`
of `Ω`: `φ' (f x - μ) ‖u‖ ≥ 1` for `x ∈ thickening ε Ω`, `μ < f x < μ + η` and `u ∈ ∂_L f x`
(there in `ℝⁿ` for proper lower semicontinuous `f`; here in a real inner product space for any
`f`). -/
theorem IsCompact.exists_isDesingularizing_of_hasKLPropertyAt {Ω : Set H} (hΩ : IsCompact Ω)
    {μ : ℝ} (hμ : ∀ x ∈ Ω, f x = μ) (hKL : ∀ x ∈ Ω, HasKLPropertyAt f x) :
    ∃ ε > 0, ∃ η > 0, ∃ φ : ℝ → ℝ, IsDesingularizing η φ ∧ ∀ x ∈ thickening ε Ω,
      (μ : EReal) < f x → f x < (μ : EReal) + η →
        ∀ u ∈ limitingSubdifferential f x, 1 ≤ deriv φ ((f x).toReal - μ) * ‖u‖ := by
  choose! η hη φ hφ hU using fun x (hx : x ∈ Ω) ↦ (hKL x hx).2
  obtain ⟨t, htΩ, hcover⟩ := hΩ.elim_nhds_subcover _ fun x hx ↦ interior_mem_nhds.2 (hU x hx)
  obtain ⟨ε, hε, hεsub⟩ := hΩ.exists_thickening_subset_open
    (isOpen_biUnion fun _ _ ↦ isOpen_interior) hcover
  obtain ⟨η₀, hη₀, ψ, hψ, hle⟩ := exists_isDesingularizing_forall_deriv_le t η φ
    (fun i hi ↦ hη i (htΩ i hi)) (fun i hi ↦ hφ i (htΩ i hi))
  refine ⟨ε, hε, η₀, hη₀, ψ, hψ, fun x hx h1 h2 u hu ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hεsub hx)
  have hP := interior_subset hxi
  obtain ⟨hηi, hderiv⟩ := hle i hi
  obtain ⟨s, hs, hμs, hsη⟩ := exists_coe_of_lt_of_lt h1 h2
  have hfi := hμ i (htΩ i hi)
  have h2' : f x < f i + η i := by
    rw [hfi, hs, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  have := hP (by rw [hfi]; exact h1) h2' u hu
  rw [hfi, EReal.toReal_coe] at this
  rw [hs, EReal.toReal_coe] at this ⊢
  exact this.trans (mul_le_mul_of_nonneg_right (hderiv _ ⟨by linarith, by linarith⟩)
    (norm_nonneg u))

/-- **Growth implies the Łojasiewicz inequality for convex functions** (an elementary argument):
if `f` is convex, `f x₀ = r` and `f x ≥ r + c ‖x - x₀‖ ^ p` near `x₀` with `c > 0`, `p ≥ 1`,
then `f` has the Kurdyka–Łojasiewicz property at `x₀`, with the Łojasiewicz exponent
`θ = 1 - 1 / p`. The desingularizing function is `φ s = c ^ (-1 / p) / (1 - θ) s ^ (1 - θ)`.
The bound `p ≥ 1` is needed only for this exponent form, `θ ∈ [0, 1)`: for `0 < p < 1` the same
argument bounds the subgradients away from `0` near `x₀`, and a linear `φ` serves. -/
theorem ConvexFun.hasKLPropertyAt_of_growth (hf : ConvexFun f) {r c p : ℝ} (hr : f x₀ = r)
    (hc : 0 < c) (hp : 1 ≤ p) (h : ∀ᶠ x in 𝓝 x₀, ((r + c * ‖x - x₀‖ ^ p : ℝ) : EReal) ≤ f x) :
    HasKLPropertyAt f x₀ := by
  have hp0 : 0 < p := by linarith
  have hmin : IsLocalMin f x₀ := by
    filter_upwards [h] with x hx
    rw [hr]
    exact le_trans (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right
      (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) p)))) hx
  have hdom : x₀ ∈ effectiveDomain f := by
    rw [mem_effectiveDomain, hr]
    exact EReal.coe_lt_top r
  have hcrit := IsLocalMin.isCriticalPoint hmin hdom (by rw [hr]; exact EReal.bot_lt_coe r)
  have hcp : 0 < c ^ (1 / p) := Real.rpow_pos_of_pos hc _
  refine hasKLPropertyAt_of_rpow_le (c := (c ^ (1 / p))⁻¹) (θ := 1 - 1 / p) (η := 1) ⟨0, hcrit⟩
    (inv_pos.2 hcp) (by rw [sub_nonneg, div_le_one hp0]; exact hp)
    (by have : 0 < 1 / p := by positivity
        linarith) one_pos ?_
  filter_upwards [h] with x hx h1 h2 u hu
  rw [hf.limitingSubdifferential_eq, mem_subdifferential] at hu
  rw [hr] at h1 h2 ⊢
  obtain ⟨t, ht, hrt, -⟩ := exists_coe_of_lt_of_lt h1 h2
  rw [ht, EReal.toReal_coe, EReal.toReal_coe]
  rw [ht, EReal.coe_le_coe_iff] at hx
  have hsub := hu.le x₀
  rw [ht, hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
  set s := t - r with hs_def
  have hs : 0 < s := by linarith
  set n := ‖x - x₀‖
  have hinner : s ≤ n * ‖u‖ := by
    have := real_inner_le_norm (x - x₀) u
    rw [show x₀ - x = -(x - x₀) by abel, inner_neg_left] at hsub
    linarith
  have hn : n ≤ (s / c) ^ (1 / p) := by
    have h1 : n ^ p ≤ s / c := by
      rw [le_div_iff₀ hc]
      linarith
    calc n = (n ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (s / c) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h1 (by positivity)
  have hs1 : s = s ^ (1 / p) * s ^ (1 - 1 / p) := by
    rw [← Real.rpow_add hs, add_sub_cancel, Real.rpow_one]
  have hsp : 0 < s ^ (1 / p) := Real.rpow_pos_of_pos hs _
  rw [Real.div_rpow hs.le hc.le] at hn
  have key : s ^ (1 / p) * s ^ (1 - 1 / p) ≤ s ^ (1 / p) * ((c ^ (1 / p))⁻¹ * ‖u‖) := by
    rw [← hs1]
    calc s ≤ n * ‖u‖ := hinner
      _ ≤ s ^ (1 / p) / c ^ (1 / p) * ‖u‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg u)
      _ = s ^ (1 / p) * ((c ^ (1 / p))⁻¹ * ‖u‖) := by ring
  exact le_of_mul_le_mul_left key hsp

/-- The norm `‖·‖` is a KL function, with the Łojasiewicz exponent `0` at its minimizer `0`. -/
theorem isKLFunction_norm : IsKLFunction fun x : H ↦ ((‖x‖ : ℝ) : EReal) := by
  have hconv : ConvexFun fun x : H ↦ ((‖x‖ : ℝ) : EReal) :=
    convexFun_coe_iff.2 (convexOn_norm convex_univ)
  refine isKLFunction_iff.2 fun x hc ↦ ?_
  rw [hconv.isCriticalPoint_iff, hasSubgradientAt_coe_iff] at hc
  have h0 := hc 0
  simp only [inner_zero_right, add_zero, norm_zero] at h0
  obtain rfl : x = 0 := norm_le_zero_iff.1 h0
  refine hconv.hasKLPropertyAt_of_growth (r := 0) (c := 1) (p := 1) (by simp) one_pos le_rfl
    (Eventually.of_forall fun y ↦ ?_)
  simp

/-- `‖·‖² / 2` is a KL function, with the Łojasiewicz exponent `1 / 2` at its minimizer `0`. -/
theorem isKLFunction_norm_sq : IsKLFunction fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
  have hconv : ConvexFun fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
    refine convexFun_coe_iff.2 ?_
    have := ((convexOn_norm (E := H) convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine this.congr fun y _ ↦ ?_
    simp only [smul_eq_mul, Pi.pow_apply]
    ring
  refine isKLFunction_iff.2 fun x hc ↦ ?_
  rw [hconv.isCriticalPoint_iff, hasSubgradientAt_coe_iff] at hc
  have h0 := hc 0
  simp only [inner_zero_right, add_zero, norm_zero] at h0
  obtain rfl : x = 0 := by
    have : ‖x‖ ^ 2 ≤ 0 := by linarith
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
  refine hconv.hasKLPropertyAt_of_growth (r := 0) (c := 1 / 2) (p := 2) (by simp) (by norm_num)
    one_le_two (Eventually.of_forall fun y ↦ ?_)
  rw [sub_zero, Real.rpow_two, zero_add, EReal.coe_le_coe_iff]
  linarith

/-! ### The abstract convergence theorem of Attouch–Bolte–Svaiter -/

section Descent

/-- The step inequality of [ABS, Lemma 2.6][AttouchBolteSvaiter2013], inequality (9): with the
values `v₁ ≥ v₂ ≥ r` of two successive iterates, the steps `d₀`, `d₁` before and after the first
of them, sufficient decrease `v₂ + a d₁² ≤ v₁` and the KL inequality combined with the relative
error, `1 ≤ φ' (v₁ - r) b d₀`, one has `2 d₁ ≤ d₀ + (b / a) (φ (v₁ - r) - φ (v₂ - r))`. -/
private theorem two_mul_le_of_kl {η : ℝ} {φ : ℝ → ℝ} (hφ : IsDesingularizing η φ)
    {a b r v₁ v₂ d₀ d₁ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd₀ : 0 ≤ d₀)
    (h12 : v₂ + a * d₁ ^ 2 ≤ v₁) (hr : r ≤ v₂) (hη : v₁ < r + η)
    (hkl : r < v₁ → 1 ≤ deriv φ (v₁ - r) * (b * d₀)) :
    2 * d₁ ≤ d₀ + b / a * (φ (v₁ - r) - φ (v₂ - r)) := by
  have had : 0 ≤ a * d₁ ^ 2 := by positivity
  rcases eq_or_lt_of_le (hr.trans (by linarith) : r ≤ v₁) with h | h
  · have hv : v₂ = r := by linarith
    have hd : d₁ = 0 := by
      have : a * d₁ ^ 2 ≤ 0 := by linarith
      have : d₁ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right this ha) (sq_nonneg _)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [hd, hv, ← h]
    simpa using hd₀
  · have hp := hφ.deriv_pos (v₁ - r) ⟨sub_pos.2 h, by linarith⟩
    have hD := hφ.deriv_mul_sub_le (s := v₁ - r) (t := v₂ - r) (sub_nonneg.2 hr)
      (by linarith) (by linarith) (sub_pos.2 h)
    have hk := hkl h
    set p := deriv φ (v₁ - r)
    set D := φ (v₁ - r) - φ (v₂ - r)
    have hDnn : 0 ≤ D := le_trans (mul_nonneg hp.le (by linarith)) hD
    have h1 : p * (a * d₁ ^ 2) ≤ D :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hp.le) hD
    have h2 : a * d₁ ^ 2 ≤ D * (b * d₀) := by
      calc a * d₁ ^ 2 ≤ a * d₁ ^ 2 * (p * (b * d₀)) := le_mul_of_one_le_right had hk
        _ = p * (a * d₁ ^ 2) * (b * d₀) := by ring
        _ ≤ D * (b * d₀) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hE : 0 ≤ b / a * D := by positivity
    have h3 : d₁ ^ 2 ≤ b / a * D * d₀ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith
    nlinarith [sq_nonneg (d₀ - b / a * D)]

/-- The squared steps of a sequence with sufficient decrease and convergent values tend to `0`. -/
private theorem tendsto_norm_sub_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {v : ℕ → ℝ} {a r : ℝ} (ha : 0 < a)
    (h1 : ∀ k, v (k + 2) + a * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ v (k + 1))
    (hv : Tendsto v atTop (𝓝 r)) : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hdiff : Tendsto (fun k ↦ (v (k + 1) - v (k + 2)) / a) atTop (𝓝 0) := by
    have := ((hv.comp (tendsto_add_atTop_nat 1)).sub
      (hv.comp (tendsto_add_atTop_nat 2))).div_const a
    simpa using this
  have hsq : Tendsto (fun k ↦ ‖x (k + 1 + 1) - x (k + 1)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by
      rw [le_div_iff₀ ha]
      linarith [h1 k]) hdiff
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- The core of [ABS, Lemma 2.6 and Theorem 2.9][AttouchBolteSvaiter2013] for real values
`v k = f (x k)`, `k ≥ 1`: sufficient decrease, values `v k ↓ r`, the KL inequality combined with
the relative error in the ball `B(z, δ)`, and a cluster point `z` give finite length. -/
private theorem summable_of_kl {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E} {v : ℕ → ℝ}
    {z : E} {r a b η δ : ℝ} {φ : ℝ → ℝ} (hφ : IsDesingularizing η φ) (hη : 0 < η) (ha : 0 < a)
    (hb : 0 ≤ b) (hδ : 0 < δ)
    (h1 : ∀ k, v (k + 2) + a * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ v (k + 1))
    (hr : ∀ k, r ≤ v (k + 1)) (hv : Tendsto v atTop (𝓝 r))
    (hkl : ∀ k, dist (x (k + 1)) z < δ → r < v (k + 1) → v (k + 1) < r + η →
      1 ≤ deriv φ (v (k + 1) - r) * (b * ‖x (k + 1) - x k‖))
    (hz : MapClusterPt z atTop x) : Summable fun k ↦ ‖x (k + 1) - x k‖ := by
  set d := fun k ↦ ‖x (k + 1) - x k‖ with hd_def
  set c := b / a
  have hc : 0 ≤ c := div_nonneg hb ha.le
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_norm_sub_of_tendsto ha h1 hv
  have hvη : ∀ᶠ k in atTop, v k < r + η := hv.eventually (gt_mem_nhds (by linarith))
  have hψ0 : Tendsto (fun k ↦ c * φ (v k - r)) atTop (𝓝 0) := by
    rw [← mul_zero c, ← hφ.map_zero]
    refine ((hφ.continuousOn 0 ⟨le_rfl, hη⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨by simpa using hv.sub_const r, ?_⟩)).const_mul c
    filter_upwards [eventually_ge_atTop 1, hvη] with k hk hk'
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨sub_nonneg.2 (hr j), by linarith⟩
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hd0.eventually (gt_mem_nhds hδ3)).and
    ((hψ0.eventually (gt_mem_nhds hδ3)).and hvη))
  obtain ⟨k, hk, hxk⟩ := frequently_atTop.1 (hz.frequently (ball_mem_nhds z hδ3)) (N + 1)
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hKN : N ≤ K := by omega
  have hdK := (hN K hKN).1
  have hψK := (hN (K + 1) (by omega)).2.1
  have hvK : ∀ m, K ≤ m → v m < r + η := fun m hm ↦ (hN m (by omega)).2.2
  have hψnn : ∀ m, K ≤ m → 0 ≤ c * φ (v (m + 1) - r) := fun m hm ↦
    mul_nonneg hc (hφ.nonneg ⟨sub_nonneg.2 (hr m), by linarith [hvK (m + 1) (by omega)]⟩)
  have key : ∀ n, dist (x (K + n + 1)) z < δ ∧
      ∑ i ∈ Finset.range n, d (K + i + 1) + d (K + n) ≤
        d K + c * (φ (v (K + 1) - r) - φ (v (K + n + 1) - r)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa using (mem_ball.1 hxk).trans (by linarith), by simp⟩
    | succ n ih =>
      have hstep := two_mul_le_of_kl hφ ha hb (norm_nonneg _) (h1 (K + n))
        (hr (K + n + 1)) (hvK (K + n + 1) (by omega))
        (fun h ↦ hkl (K + n) ih.1 h (hvK (K + n + 1) (by omega)))
      have hsum : ∑ i ∈ Finset.range (n + 1), d (K + i + 1) + d (K + (n + 1)) ≤
          d K + c * (φ (v (K + 1) - r) - φ (v (K + (n + 1) + 1) - r)) := by
        rw [Finset.sum_range_succ]
        have e1 : d (K + (n + 1)) = ‖x (K + n + 2) - x (K + n + 1)‖ := rfl
        have e2 : d (K + n + 1) = ‖x (K + n + 2) - x (K + n + 1)‖ := rfl
        have e3 : d (K + n) = ‖x (K + n + 1) - x (K + n)‖ := rfl
        have e4 : K + (n + 1) + 1 = K + n + 2 := by omega
        rw [e1, e2, e4]
        rw [e3] at ih
        have ih2 := ih.2
        change _ + ‖x (K + n + 1) - x (K + n)‖ ≤ _ at ih2
        linarith
      refine ⟨?_, hsum⟩
      have htri := dist_le_range_sum_dist (fun i ↦ x (K + 1 + i)) (n + 1)
      have hsd : ∀ i, dist (x (K + 1 + i)) (x (K + 1 + (i + 1))) = d (K + i + 1) := fun i ↦ by
        rw [dist_comm, dist_eq_norm, show K + 1 + (i + 1) = K + i + 1 + 1 by omega,
          show K + 1 + i = K + i + 1 by omega]
      simp only [hsd, add_zero] at htri
      have hψ' := hψnn (K + (n + 1)) (by omega)
      have hdnn : 0 ≤ d (K + (n + 1)) := norm_nonneg _
      calc dist (x (K + (n + 1) + 1)) z
          ≤ dist (x (K + (n + 1) + 1)) (x (K + 1)) + dist (x (K + 1)) z := dist_triangle _ _ _
        _ < δ := by
          rw [dist_comm, show K + (n + 1) + 1 = K + 1 + (n + 1) by omega]
          have := mem_ball.1 hxk
          linarith
  have hS : ∀ n, ∑ i ∈ Finset.range n, d (i + (K + 1)) ≤ d K + c * φ (v (K + 1) - r) := by
    intro n
    have h := (key n).2
    have hψ' := hψnn (K + n) (by omega)
    have hdnn : 0 ≤ d (K + n) := norm_nonneg _
    have e : ∑ i ∈ Finset.range n, d (i + (K + 1)) = ∑ i ∈ Finset.range n, d (K + i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
    rw [e]
    linarith
  exact (summable_nat_add_iff (K + 1)).1
    (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hS)

variable {x : ℕ → H} {z : H} {a b : ℝ}

/-- An antitone sequence in a complete linear order converges to the limit of any of its
subsequences. -/
theorem Antitone.tendsto_of_tendsto_comp {α : Type*} [CompleteLinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {u : ℕ → α} {ψ : ℕ → ℕ} {L : α} (hu : Antitone u) (hψ : StrictMono ψ)
    (h : Tendsto (fun j ↦ u (ψ j)) atTop (𝓝 L)) : Tendsto u atTop (𝓝 L) := by
  have h' := tendsto_atTop_iInf hu
  rwa [tendsto_nhds_unique (h'.comp hψ.tendsto_atTop) h] at h'

omit [InnerProductSpace ℝ H] in
/-- Sufficient decrease (H1) makes the values `f (x k)` antitone. -/
theorem antitone_of_descent (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k)) :
    Antitone fun k ↦ f (x k) :=
  antitone_nat_of_succ_le fun k ↦
    le_trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))) (h1 k)

omit [InnerProductSpace ℝ H] in
/-- Under sufficient decrease (H1), the values converge to `f z` if they do along a subsequence
(H3) [ABS, Lemma 2.6][AttouchBolteSvaiter2013]. -/
theorem tendsto_apply_of_descent (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (h3 : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 z) ∧
      Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z))) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f z)) :=
  let ⟨_, hψ, _, hfψ⟩ := h3
  Antitone.tendsto_of_tendsto_comp (antitone_of_descent ha h1) hψ hfψ

omit [InnerProductSpace ℝ H] in
/-- Under sufficient decrease, if the values `f (x k)`, `k ≥ 1`, are below `⊤` and converge to a
real `r`, then they are real, decrease to `r`, and satisfy sufficient decrease as reals. -/
private theorem descent_real (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (hfin : ∀ k, f (x (k + 1)) < ⊤) {r : ℝ}
    (hlim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (r : EReal))) :
    (∀ k, f (x (k + 1)) = ((f (x (k + 1))).toReal : EReal)) ∧
      Tendsto (fun k ↦ (f (x k)).toReal) atTop (𝓝 r) ∧ (∀ k, r ≤ (f (x (k + 1))).toReal) ∧
      ∀ k, (f (x (k + 2))).toReal + a * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ (f (x (k + 1))).toReal := by
  have hle : ∀ k, (r : EReal) ≤ f (x k) := (antitone_of_descent ha h1).le_of_tendsto hlim
  have hfx : ∀ k, f (x (k + 1)) = ((f (x (k + 1))).toReal : EReal) := fun k ↦
    (EReal.coe_toReal (hfin k).ne ((EReal.bot_lt_coe r).trans_le (hle _)).ne').symm
  refine ⟨hfx, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine EReal.tendsto_coe.1 ?_
    rw [show (fun k ↦ (((f (x (k + 1))).toReal : ℝ) : EReal)) = fun k ↦ f (x (k + 1)) from
      funext fun k ↦ (hfx k).symm]
    exact (tendsto_add_atTop_iff_nat 1).2 hlim
  · have := hle (k + 1)
    rw [hfx k] at this
    exact EReal.coe_le_coe_iff.1 this
  · have := h1 (k + 1)
    rw [hfx (k + 1), hfx k, ← EReal.coe_add, EReal.coe_le_coe_iff] at this
    exact this

omit [InnerProductSpace ℝ H] in
/-- **Square-summable steps**: under sufficient decrease (H1), if `f (x 1) < ⊤` and the values are
bounded below, then `∑ ‖x (k + 1) - x k‖² < ∞`. -/
theorem summable_norm_sub_sq_of_descent (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (htop : f (x 1) < ⊤) {m : ℝ} (hm : ∀ k, (m : EReal) ≤ f (x k)) :
    Summable fun k ↦ ‖x (k + 1) - x k‖ ^ 2 := by
  have hanti := antitone_of_descent ha h1
  have hfin : ∀ k, f (x (k + 1)) < ⊤ := fun k ↦ lt_of_le_of_lt (hanti (Nat.le_add_left 1 k)) htop
  have hinf := tendsto_atTop_iInf hanti
  have hmL : (m : EReal) ≤ ⨅ k, f (x k) := le_iInf hm
  have hLtop : ⨅ k, f (x k) < ⊤ := lt_of_le_of_lt (iInf_le _ 1) htop
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ⨅ k, f (x k) = ℓ :=
    ⟨_, (EReal.coe_toReal hLtop.ne ((EReal.bot_lt_coe m).trans_le hmL).ne').symm⟩
  rw [hℓ] at hinf
  obtain ⟨-, -, hrv, h1v⟩ := descent_real ha h1 hfin hinf
  have htel : ∀ n, a * ∑ k ∈ Finset.range n, ‖x (k + 1 + 1) - x (k + 1)‖ ^ 2 ≤
      (f (x 1)).toReal - (f (x (n + 1))).toReal := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h := h1v n
      change (f (x (n + 1 + 1))).toReal + a * ‖x (n + 1 + 1) - x (n + 1)‖ ^ 2 ≤ _ at h
      linarith
  refine (summable_nat_add_iff 1).1 (summable_of_sum_range_le
    (c := ((f (x 1)).toReal - ℓ) / a) (fun _ ↦ sq_nonneg _) fun n ↦ ?_)
  rw [le_div_iff₀ ha, mul_comm]
  linarith [htel n, hrv n]

omit [InnerProductSpace ℝ H] in
/-- **The steps tend to `0`** under sufficient decrease (H1), if `f (x 1) < ⊤` and the values are
bounded below. -/
theorem tendsto_norm_sub_of_descent (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (htop : f (x 1) < ⊤) {m : ℝ} (hm : ∀ k, (m : EReal) ≤ f (x k)) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have := (summable_norm_sub_sq_of_descent ha h1 htop hm).tendsto_atTop_zero.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

omit [InnerProductSpace ℝ H] in
/-- If the steps tend to `0` and `x (ψ j) → z`, then also `x (ψ j + 1) → z`. -/
theorem tendsto_add_one_of_tendsto_norm_sub {ψ : ℕ → ℕ}
    (hd : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) (hψ : Tendsto ψ atTop atTop)
    (hxψ : Tendsto (x ∘ ψ) atTop (𝓝 z)) : Tendsto (fun j ↦ x (ψ j + 1)) atTop (𝓝 z) := by
  have : Tendsto (fun j ↦ x (ψ j) + (x (ψ j + 1) - x (ψ j))) atTop (𝓝 (z + 0)) :=
    hxψ.add (tendsto_zero_iff_norm_tendsto_zero.2 (hd.comp hψ))
  simpa using this

omit [InnerProductSpace ℝ H] in
/-- **Descent sequences at a point of lower semicontinuity**: under sufficient decrease (H1), if
`f (x 1) < ⊤`, a subsequence `x (ψ j)` converges to `z`, `f` is lower semicontinuous at `z` and
`f z > ⊥`, then the values converge to a real number `ℓ ≥ f z`, the steps tend to `0`, and
`x (ψ j + 1) → z`. This is the common first part of the proofs of (H3) for proximal methods
[ABS, Remark 5.2 (a)][AttouchBolteSvaiter2013], [BST, Lemma 3.5][BolteSabachTeboulle2014]. -/
theorem LowerSemicontinuousAt.exists_tendsto_of_descent (hlsc : LowerSemicontinuousAt f z)
    (hz : ⊥ < f z) (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (htop : f (x 1) < ⊤) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hxψ : Tendsto (x ∘ ψ) atTop (𝓝 z)) :
    ∃ ℓ : ℝ, f z ≤ ℓ ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (ℓ : EReal)) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ x (ψ j + 1)) atTop (𝓝 z) := by
  have hanti := antitone_of_descent ha h1
  obtain ⟨m, -, hmz⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  have hev : ∀ᶠ j in atTop, (m : EReal) < f (x (ψ j)) := hxψ.eventually (hlsc m hmz)
  have hinf := tendsto_atTop_iInf hanti
  have hmL : (m : EReal) ≤ ⨅ k, f (x k) :=
    ge_of_tendsto (hinf.comp hψ.tendsto_atTop) (hev.mono fun _ h ↦ h.le)
  have hLtop : ⨅ k, f (x k) < ⊤ := lt_of_le_of_lt (iInf_le _ 1) htop
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ⨅ k, f (x k) = ℓ :=
    ⟨_, (EReal.coe_toReal hLtop.ne ((EReal.bot_lt_coe m).trans_le hmL).ne').symm⟩
  rw [hℓ] at hinf
  have hd := tendsto_norm_sub_of_descent ha h1 htop (hanti.le_of_tendsto hinf)
  refine ⟨ℓ, ?_, hinf, hd, tendsto_add_one_of_tendsto_norm_sub hd hψ.tendsto_atTop hxψ⟩
  by_contra h
  push Not at h
  obtain ⟨y, hℓy, hyz⟩ := exists_between h
  have := ge_of_tendsto (hinf.comp hψ.tendsto_atTop)
    ((hxψ.eventually (hlsc y hyz)).mono fun _ h ↦ h.le)
  exact absurd this (not_le.2 hℓy)

/-- The proof of [ABS, Theorem 2.9][AttouchBolteSvaiter2013], with its three conclusions. -/
private theorem descent_core (hKL : HasKLPropertyAt f z) (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (h2 : ∀ k, ∃ w ∈ limitingSubdifferential f (x (k + 1)), ‖w‖ ≤ b * ‖x (k + 1) - x k‖)
    (h3 : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 z) ∧
      Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z))) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 z) ∧ IsCriticalPoint f z := by
  obtain ⟨⟨u₀, hu₀⟩, η, hη, φ, hφ, hev⟩ := hKL
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hlim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f z)) := tendsto_apply_of_descent ha h1 h3
  obtain ⟨ψ, hψ, hxψ, -⟩ := h3
  have h2' : ∀ k, ∃ w ∈ limitingSubdifferential f (x (k + 1)),
      ‖w‖ ≤ max b 0 * ‖x (k + 1) - x k‖ := fun k ↦ by
    obtain ⟨w, hw, hwb⟩ := h2 k
    exact ⟨w, hw, hwb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  have hfin : ∀ k, f (x (k + 1)) < ⊤ := fun k ↦ by
    obtain ⟨w, hw, -⟩ := h2 k
    exact hw.1
  rw [hr] at hlim
  obtain ⟨hfx, hv, hrv, h1v⟩ := descent_real ha h1 hfin hlim
  have hkl : ∀ k, dist (x (k + 1)) z < δ → r < (f (x (k + 1))).toReal →
      (f (x (k + 1))).toReal < r + η →
        1 ≤ deriv φ ((f (x (k + 1))).toReal - r) * (max b 0 * ‖x (k + 1) - x k‖) := by
    intro k hk hrk hkη
    obtain ⟨w, hw, hwb⟩ := h2' k
    have hp := hφ.deriv_pos _ ⟨sub_pos.2 hrk, by linarith⟩
    have := hball hk (by rw [hr, hfx k]; exact EReal.coe_lt_coe_iff.2 hrk)
      (by rw [hr, hfx k, ← EReal.coe_add]; exact EReal.coe_lt_coe_iff.2 hkη) w hw
    rw [hr, EReal.toReal_coe] at this
    exact this.trans (mul_le_mul_of_nonneg_left hwb hp.le)
  have hcl : MapClusterPt z atTop x := MapClusterPt.of_comp hψ.tendsto_atTop hxψ.mapClusterPt
  have hsum := summable_of_kl (v := fun k ↦ (f (x k)).toReal) hφ hη ha (le_max_right b 0) hδ
    h1v hrv hv hkl hcl
  have hcauchy : CauchySeq x :=
    cauchySeq_of_summable_dist (hsum.congr fun n ↦ by rw [dist_eq_norm, norm_sub_rev])
  have htend : Tendsto x atTop (𝓝 z) := le_nhds_of_cauchy_adhp hcauchy hcl
  refine ⟨hsum, htend, ?_⟩
  choose w hw hwb using h2'
  refine mem_limitingSubdifferential_of_tendsto_of_eq_coe (l := atTop)
    (xs := fun k ↦ x (k + 1)) hr ((tendsto_add_atTop_iff_nat 1).2 htend)
    ((tendsto_add_atTop_iff_nat 1).2 hlim) ?_ (Eventually.of_forall hw)
  exact squeeze_zero_norm hwb (by simpa using hsum.tendsto_atTop_zero.const_mul (max b 0))

/-- **Finite length** in the **abstract convergence theorem**
[ABS, Theorem 2.9][AttouchBolteSvaiter2013]: a sequence with
* (H1) sufficient decrease `f (x (k + 1)) + a ‖x (k + 1) - x k‖² ≤ f (x k)`, `a > 0`,
* (H2) relative error: some `w ∈ ∂_L f (x (k + 1))` with `‖w‖ ≤ b ‖x (k + 1) - x k‖`,
* (H3) continuity: a subsequence `x (ψ j) → z` with `f (x (ψ j)) → f z`,

has finite length `∑ ‖x (k + 1) - x k‖ < ∞` if `f` has the Kurdyka–Łojasiewicz property at `z`
(there in `ℝⁿ` for proper lower semicontinuous `f`; here in a real inner product space, with no
hypothesis on `f` and no sign condition on `b`). -/
theorem HasKLPropertyAt.summable_norm_sub_of_descent (hKL : HasKLPropertyAt f z) (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (h2 : ∀ k, ∃ w ∈ limitingSubdifferential f (x (k + 1)), ‖w‖ ≤ b * ‖x (k + 1) - x k‖)
    (h3 : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 z) ∧
      Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z))) :
    Summable fun k ↦ ‖x (k + 1) - x k‖ :=
  (descent_core hKL ha h1 h2 h3).1

/-- **Convergence** in the **abstract convergence theorem**
[ABS, Theorem 2.9][AttouchBolteSvaiter2013]: under (H1)–(H3) of
`ConvexAnalysis.HasKLPropertyAt.summable_norm_sub_of_descent` and the Kurdyka–Łojasiewicz
property at the cluster point `z` of (H3), the whole sequence converges to `z`. No completeness
is needed, since `z` is given. -/
theorem HasKLPropertyAt.tendsto_of_descent (hKL : HasKLPropertyAt f z) (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (h2 : ∀ k, ∃ w ∈ limitingSubdifferential f (x (k + 1)), ‖w‖ ≤ b * ‖x (k + 1) - x k‖)
    (h3 : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 z) ∧
      Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z))) :
    Tendsto x atTop (𝓝 z) :=
  (descent_core hKL ha h1 h2 h3).2.1

/-- **The limit is critical** in the **abstract convergence theorem**
[ABS, Theorem 2.9][AttouchBolteSvaiter2013]: under (H1)–(H3) of
`ConvexAnalysis.HasKLPropertyAt.summable_norm_sub_of_descent` and the Kurdyka–Łojasiewicz
property at `z`, `0 ∈ ∂_L f z`. -/
theorem HasKLPropertyAt.isCriticalPoint_of_descent (hKL : HasKLPropertyAt f z) (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (h2 : ∀ k, ∃ w ∈ limitingSubdifferential f (x (k + 1)), ‖w‖ ≤ b * ‖x (k + 1) - x k‖)
    (h3 : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ ψ) atTop (𝓝 z) ∧
      Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z))) :
    IsCriticalPoint f z :=
  (descent_core hKL ha h1 h2 h3).2.2

/-- **Cluster points of descent sequences are critical**: under (H1) and (H2) of
`ConvexAnalysis.HasKLPropertyAt.summable_norm_sub_of_descent`, if `x (ψ j) → z`,
`f (x (ψ j)) → f z` and `f z > ⊥`, then `0 ∈ ∂_L f z`, for every `f` in any real inner product
space (the closedness argument of [BST, Lemma 3.5 (i)][BolteSabachTeboulle2014]); no KL property
is needed. -/
theorem isCriticalPoint_of_tendsto_of_descent (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (h2 : ∀ k, ∃ w ∈ limitingSubdifferential f (x (k + 1)), ‖w‖ ≤ b * ‖x (k + 1) - x k‖)
    (hbot : ⊥ < f z) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hxψ : Tendsto (x ∘ ψ) atTop (𝓝 z))
    (h3 : Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z))) : IsCriticalPoint f z := by
  have hanti := antitone_of_descent ha h1
  have hlim := tendsto_apply_of_descent ha h1 ⟨ψ, hψ, hxψ, h3⟩
  have htop : f (x 1) < ⊤ := by
    obtain ⟨w, hw, -⟩ := h2 0
    exact hw.1
  have hztop : f z < ⊤ := lt_of_le_of_lt (hanti.le_of_tendsto hlim 1) htop
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f z = r := ⟨(f z).toReal, (EReal.coe_toReal hztop.ne hbot.ne').symm⟩
  rw [hr] at hlim
  have hd := tendsto_norm_sub_of_descent ha h1 htop (hanti.le_of_tendsto hlim)
  choose w hw hwb using h2
  refine mem_limitingSubdifferential_of_tendsto_of_eq_coe (l := atTop)
    (xs := fun j ↦ x (ψ j + 1)) (us := fun j ↦ w (ψ j)) hr
    (tendsto_add_one_of_tendsto_norm_sub hd hψ.tendsto_atTop hxψ)
    (hlim.comp ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop)) ?_
    (Eventually.of_forall fun j ↦ hw (ψ j))
  exact squeeze_zero_norm (fun j ↦ hwb (ψ j))
    (by simpa using (hd.comp hψ.tendsto_atTop).const_mul b)

omit [InnerProductSpace ℝ H] in
/-- **A descent sequence has finite and constant values on its cluster points**
(the abstract form of [BST, Lemma 3.5 (iv)][BolteSabachTeboulle2014]): under (H1), if
`f (x 1) < ⊤`, `x` is bounded in finite dimension, `f > ⊥` at its cluster points, and the values
converge along every convergent subsequence, `x (ψ j) → z ⇒ f (x (ψ j)) → f z`, then the values
`f (x k)` converge to a real `ℓ` and `f w = ℓ` at every cluster point `w`. -/
theorem exists_forall_mapClusterPt_eq_of_descent [ProperSpace H] (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (htop : f (x 1) < ⊤) (hbdd : Bornology.IsBounded (range x))
    (hbot : ∀ w, MapClusterPt w atTop x → ⊥ < f w)
    (h3 : ∀ (z : H) (ψ : ℕ → ℕ), StrictMono ψ → Tendsto (x ∘ ψ) atTop (𝓝 z) →
      Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z))) :
    ∃ ℓ : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 (ℓ : EReal)) ∧
      ∀ w, MapClusterPt w atTop x → f w = ℓ := by
  have hlim : ∀ w, MapClusterPt w atTop x → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f w)) :=
    fun w hw ↦
      let ⟨ψ, hψ, hxψ⟩ := hw.tendsto_subseq
      tendsto_apply_of_descent ha h1 ⟨ψ, hψ, hxψ, h3 w ψ hψ hxψ⟩
  obtain ⟨w₀, hw₀⟩ := nonempty_setOf_mapClusterPt hbdd
  have hw₀top : f w₀ < ⊤ :=
    lt_of_le_of_lt ((antitone_of_descent ha h1).le_of_tendsto (hlim w₀ hw₀) 1) htop
  have he := EReal.coe_toReal hw₀top.ne (hbot w₀ hw₀).ne'
  refine ⟨(f w₀).toReal, he ▸ hlim w₀ hw₀, fun w hw ↦ ?_⟩
  rw [he]
  exact tendsto_nhds_unique (hlim w hw) (hlim w₀ hw₀)

/-- **Bounded sequences of KL functions converge**: if `f` is a KL function that never takes the
value `⊥`, `x` is bounded and satisfies (H1) and (H2) of
`ConvexAnalysis.HasKLPropertyAt.summable_norm_sub_of_descent`, and the values converge along every
convergent subsequence, `x (ψ j) → z ⇒ f (x (ψ j)) → f z`, then `x` has finite length and
converges to a critical point of `f`, in finite dimension. This is the abstract form of the
argument of [BST, Theorem 3.1][BolteSabachTeboulle2014] and
[ABS, Theorem 4.2][AttouchBolteSvaiter2013] (there for PALM and the inexact proximal method),
through [ABS, Theorem 2.9][AttouchBolteSvaiter2013]. -/
theorem IsKLFunction.exists_tendsto_of_descent [ProperSpace H] (hKL : IsKLFunction f)
    (ha : 0 < a)
    (h1 : ∀ k, f (x (k + 1)) + ((a * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k))
    (h2 : ∀ k, ∃ w ∈ limitingSubdifferential f (x (k + 1)), ‖w‖ ≤ b * ‖x (k + 1) - x k‖)
    (hbot : ∀ y, ⊥ < f y) (hbdd : Bornology.IsBounded (range x))
    (h3 : ∀ (z : H) (ψ : ℕ → ℕ), StrictMono ψ → Tendsto (x ∘ ψ) atTop (𝓝 z) →
      Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z))) :
    ∃ z, IsCriticalPoint f z ∧ Tendsto x atTop (𝓝 z) ∧ Summable fun k ↦ ‖x (k + 1) - x k‖ := by
  obtain ⟨z, -, ψ, hψ, hxψ⟩ := tendsto_subseq_of_bounded hbdd fun n ↦ mem_range_self n
  have hfψ := h3 z ψ hψ hxψ
  have hcrit := isCriticalPoint_of_tendsto_of_descent ha h1 h2 (hbot z) hψ hxψ hfψ
  obtain ⟨hs, ht, hc⟩ := descent_core (hKL z ⟨0, hcrit⟩) ha h1 h2 ⟨ψ, hψ, hxψ, hfψ⟩
  exact ⟨z, hc, ht, hs⟩

end Descent

/-! ### The proximal point method for nonconvex functions -/

section ProximalPoint

variable {x : ℕ → H} {z : H}

omit [InnerProductSpace ℝ H] in
/-- Cancelling a positive factor in `EReal`: `s A + (s a + c) ≤ s B + (s b + c)` with `s > 0`
gives `A + a ≤ B + b`. -/
private theorem add_le_add_of_coe_mul_add_le {s a b c : ℝ} (hs : 0 < s) {A B : EReal}
    (h : (s : EReal) * A + ((s * a + c : ℝ) : EReal) ≤
      (s : EReal) * B + ((s * b + c : ℝ) : EReal)) :
    A + a ≤ B + b := by
  induction A using EReal.rec with
  | bot => simp
  | top =>
    rw [EReal.coe_mul_top_of_pos hs, EReal.top_add_coe] at h
    induction B using EReal.rec with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hs, EReal.bot_add] at h
      exact absurd h (by simp)
    | top => simp
    | coe B =>
      rw [← EReal.coe_mul, ← EReal.coe_add] at h
      exact absurd h (not_le.2 (EReal.coe_lt_top _))
  | coe A =>
    induction B using EReal.rec with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hs, EReal.bot_add, ← EReal.coe_mul, ← EReal.coe_add] at h
      exact absurd h (not_le.2 (EReal.bot_lt_coe _))
    | top => simp
    | coe B =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_mul_le_mul_left ?_ hs
      linarith

omit [InnerProductSpace ℝ H] in
/-- **Sufficient decrease of a proximal step**: at a proximal point `p` of `γ f` at `x`, `γ > 0`,
`f p + ‖p - x‖² / (2 γ) ≤ f x`, for every `f`. -/
theorem IsProxAt.add_norm_sub_sq_div_le {γ : ℝ} {p y : H} (hγ : 0 < γ)
    (h : IsProxAt (fun y ↦ (γ : EReal) * f y) p y) :
    f p + ((‖p - y‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤ f y := by
  have hy := h y
  have e1 : ‖p - y‖ ^ 2 / 2 = γ * (‖p - y‖ ^ 2 / (2 * γ)) + 0 := by field_simp; ring
  have e2 : ‖y - y‖ ^ 2 / 2 = γ * 0 + 0 := by simp
  rw [e1, e2] at hy
  have := add_le_add_of_coe_mul_add_le hγ hy
  rwa [EReal.coe_zero, add_zero] at this

/-- **The proximal inequality of a linearized step**: if `p` is a proximal point of `s f` at
`x - s v`, `s > 0`, then `p` minimizes `y ↦ f y + ⟪y - x, v⟫ + ‖y - x‖² / (2 s)`, for every `f`.
This is the step of the proximal gradient method and of PALM written as the minimization of the
linearized objective [BST, Section 3.1][BolteSabachTeboulle2014]. -/
theorem IsProxAt.add_inner_add_norm_sq_le {s : ℝ} (hs : 0 < s) {p y v : H}
    (h : IsProxAt (fun y ↦ (s : EReal) * f y) p (y - s • v)) (q : H) :
    f p + ((⟪p - y, v⟫_ℝ + ‖p - y‖ ^ 2 / (2 * s) : ℝ) : EReal) ≤
      f q + ((⟪q - y, v⟫_ℝ + ‖q - y‖ ^ 2 / (2 * s) : ℝ) : EReal) := by
  have hq := h q
  have e : ∀ r : H, ‖r - (y - s • v)‖ ^ 2 / 2 =
      s * (⟪r - y, v⟫_ℝ + ‖r - y‖ ^ 2 / (2 * s)) + s ^ 2 * ‖v‖ ^ 2 / 2 := by
    intro r
    rw [show r - (y - s • v) = (r - y) + s • v by abel, norm_add_sq_real, inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    field_simp
    ring
  rw [e p, e q] at hq
  exact add_le_add_of_coe_mul_add_le hs hq

/-- **Convergence of the values along proximal steps** (the argument of
[ABS, Remark 5.2 (a)][AttouchBolteSvaiter2013] and [BST, Lemma 3.5 (i)][BolteSabachTeboulle2014]):
if `p i` is a proximal point of `s i f` at `x i - s i v i` with `s i ≥ s₀ > 0`, `p i → z`,
`x i → z` and `v i → w`, and `f` is lower semicontinuous at `z`, then `f (p i) → f z`, for every
`f` and any filter. -/
theorem tendsto_apply_of_isProxAt {ι : Type*} {l : Filter ι} {p x v : ι → H} {s : ι → ℝ}
    {s₀ : ℝ} {z w : H} (hs₀ : 0 < s₀) (hs : ∀ i, s₀ ≤ s i) (hlsc : LowerSemicontinuousAt f z)
    (hp : Tendsto p l (𝓝 z)) (hx : Tendsto x l (𝓝 z)) (hv : Tendsto v l (𝓝 w))
    (h : ∀ i, IsProxAt (fun y ↦ (s i : EReal) * f y) (p i) (x i - s i • v i)) :
    Tendsto (fun i ↦ f (p i)) l (𝓝 (f z)) := by
  have hspos : ∀ i, 0 < s i := fun i ↦ hs₀.trans_le (hs i)
  -- the real terms of the linearized objective tend to `0` at `p i` and at `z`
  have hterm : ∀ q : ι → H, Tendsto q l (𝓝 z) →
      Tendsto (fun i ↦ ⟪q i - x i, v i⟫_ℝ + ‖q i - x i‖ ^ 2 / (2 * s i)) l (𝓝 0) := by
    intro q hq
    have hqx : Tendsto (fun i ↦ q i - x i) l (𝓝 0) := by simpa using hq.sub hx
    have h1 : Tendsto (fun i ↦ ⟪q i - x i, v i⟫_ℝ) l (𝓝 0) := by
      simpa using hqx.inner hv
    have hn : Tendsto (fun i ↦ ‖q i - x i‖ ^ 2 / (2 * s₀)) l (𝓝 0) := by
      simpa using ((continuous_norm.tendsto 0).comp hqx).pow 2 |>.div_const (2 * s₀)
    have h2 : Tendsto (fun i ↦ ‖q i - x i‖ ^ 2 / (2 * s i)) l (𝓝 0) :=
      squeeze_zero (fun i ↦ div_nonneg (sq_nonneg _) (by linarith [hspos i]))
        (fun i ↦ div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (hs i) zero_le_two)) hn
    simpa using h1.add h2
  have hA := hterm p hp
  have hB := hterm (fun _ ↦ z) tendsto_const_nhds
  set A := fun i ↦ ⟪p i - x i, v i⟫_ℝ + ‖p i - x i‖ ^ 2 / (2 * s i)
  set B := fun i ↦ ⟪z - x i, v i⟫_ℝ + ‖z - x i‖ ^ 2 / (2 * s i)
  have hle : ∀ i, f (p i) ≤ f z + ((B i - A i : ℝ) : EReal) := by
    intro i
    have := (h i).add_inner_add_norm_sq_le (hspos i) z
    refine (EReal.addLECancellable_coe (A i)).add_le_add_iff_right.1 ?_
    rwa [add_assoc, ← EReal.coe_add, sub_add_cancel]
  have hup : Tendsto (fun i ↦ f z + ((B i - A i : ℝ) : EReal)) l (𝓝 (f z)) := by
    have hc : ContinuousAt (fun q : EReal × EReal ↦ q.1 + q.2) (f z, ((0 : ℝ) : EReal)) :=
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0)) (.inr (EReal.coe_ne_top 0))
    have hBA : Tendsto (fun i ↦ B i - A i) l (𝓝 0) := by simpa using hB.sub hA
    have := hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.2 hBA))
    simp only [EReal.coe_zero, add_zero] at this
    exact this
  refine tendsto_order.2 ⟨fun y hy ↦ hp.eventually (hlsc y hy), fun y hy ↦ ?_⟩
  filter_upwards [(tendsto_order.1 hup).2 y hy] with i hi
  exact (hle i).trans_lt hi

omit [InnerProductSpace ℝ H] in
/-- (H1) for the proximal point method with steps `γ k ≤ γ₁`. -/
private theorem proximalPoint_descent {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k)) (k : ℕ) :
    f (x (k + 1)) + ((1 / (2 * γ₁) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤ f (x k) := by
  have hγk := hγ₀.trans_le (hγ k).1
  refine le_trans (add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _)
    ((hx k).add_norm_sub_sq_div_le hγk)
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (hγ k).2 zero_le_two)

/-- (H2) for the proximal point method with steps `γ k ≥ γ₀`: `(x k - x (k + 1)) / γ k` is a
Fréchet, hence limiting, subgradient at `x (k + 1)`. -/
private theorem proximalPoint_relError {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hbot : ∀ y, ⊥ < f y) (hdom : (effectiveDomain f).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k)) (k : ℕ) :
    ∃ w ∈ limitingSubdifferential f (x (k + 1)), ‖w‖ ≤ 1 / γ₀ * ‖x (k + 1) - x k‖ := by
  have hγk := hγ₀.trans_le (hγ k).1
  refine ⟨(γ k)⁻¹ • (x k - x (k + 1)), ((hx k).hasFrechetSubgradientAt_const_mul hdom (hbot _)
    hγk).mem_limitingSubdifferential, ?_⟩
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hγk, norm_sub_rev, one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hγ₀ (hγ k).1) (norm_nonneg _)

omit [InnerProductSpace ℝ H] in
/-- The iterates of the proximal point method lie in `dom f` from the first step on. -/
private theorem proximalPoint_lt_top {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (hdom : (effectiveDomain f).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k)) (k : ℕ) :
    f (x (k + 1)) < ⊤ := by
  have hlt : (γ k : EReal) * f (x (k + 1)) < ⊤ :=
    IsProxAt.lt_top (f := fun y ↦ (γ k : EReal) * f y)
      (by rw [effectiveDomain_const_mul (hγ k)]; exact hdom) (hx k)
  exact (coe_mul_lt_top_iff (hγ k)).1 hlt

/-- (H3) for the proximal point method: if `f` is lower semicontinuous at `z` and `f z > ⊥`, the
values converge to `f z` along every subsequence of the iterates that converges to `z`
[ABS, Remark 5.2 (a)][AttouchBolteSvaiter2013] (there for forward–backward steps); the case
`v = 0` of `ConvexAnalysis.tendsto_apply_of_isProxAt`. -/
theorem proximalPoint_tendsto_apply_of_tendsto {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁) (hlsc : LowerSemicontinuousAt f z) (hz : ⊥ < f z)
    (hdom : (effectiveDomain f).Nonempty)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k)) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hxψ : Tendsto (x ∘ ψ) atTop (𝓝 z)) :
    Tendsto (fun j ↦ f (x (ψ j))) atTop (𝓝 (f z)) := by
  have hγpos : ∀ k, 0 < γ k := fun k ↦ hγ₀.trans_le (hγ k).1
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  have ha : 0 < 1 / (2 * γ₁) := by positivity
  have h1 := proximalPoint_descent hγ₀ hγ hx
  obtain ⟨-, -, -, -, hxψ1⟩ := LowerSemicontinuousAt.exists_tendsto_of_descent hlsc hz ha h1
    (proximalPoint_lt_top hγpos hdom hx 0) hψ hxψ
  have hf1 : Tendsto (fun j ↦ f (x (ψ j + 1))) atTop (𝓝 (f z)) :=
    tendsto_apply_of_isProxAt (v := fun _ ↦ 0) hγ₀ (fun j ↦ (hγ (ψ j)).1) hlsc hxψ1 hxψ
      tendsto_const_nhds fun j ↦ by simpa using hx (ψ j)
  have hψ1 : StrictMono fun j ↦ ψ j + 1 := fun i j hij ↦ Nat.add_lt_add_right (hψ hij) 1
  exact (Antitone.tendsto_of_tendsto_comp (antitone_of_descent ha h1) hψ1 hf1).comp
    hψ.tendsto_atTop

/-- **Convergence of the proximal point method for nonconvex KL functions**: for a lower
semicontinuous KL function `f` that never takes the value `⊥` and is finite somewhere, iterates
`x (k + 1) ∈ prox_{γ k f} (x k)` with `γ k ∈ [γ₀, γ₁]`, `γ₀ > 0`, that are bounded have finite
length and converge to a critical point of `f`, in finite dimension
[ABS, Theorem 4.2][AttouchBolteSvaiter2013] (there for an inexact method and `f` continuous on its
domain; exact steps need only lower semicontinuity, as in
[ABS, Remark 5.2 (a)][AttouchBolteSvaiter2013]). -/
theorem proximalPoint_exists_tendsto_of_isKLFunction [ProperSpace H] (hKL : IsKLFunction f)
    (hlsc : LowerSemicontinuous f) (hbot : ∀ y, ⊥ < f y) (hdom : (effectiveDomain f).Nonempty)
    {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k))
    (hbdd : Bornology.IsBounded (range x)) :
    ∃ z, IsCriticalPoint f z ∧ Tendsto x atTop (𝓝 z) ∧ Summable fun k ↦ ‖x (k + 1) - x k‖ := by
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  exact hKL.exists_tendsto_of_descent (by positivity) (proximalPoint_descent hγ₀ hγ hx)
    (proximalPoint_relError hγ₀ hγ hbot hdom hx) hbot hbdd fun z _ hψ hxψ ↦
      proximalPoint_tendsto_apply_of_tendsto hγ₀ hγ (hlsc z) (hbot z) hdom hx hψ hxψ

/-- **Convergence of the proximal point method at a KL cluster point**: for lower semicontinuous
`f`, if a subsequence of the iterates `x (k + 1) ∈ prox_{γ k f} (x k)`, `γ k ∈ [γ₀, γ₁]`,
`γ₀ > 0`, converges to `z` and `f` has the Kurdyka–Łojasiewicz property at `z`, then the iterates
have finite length and converge to `z`, which is critical, in any real inner product space.
That `f` is finite somewhere and never takes the value `⊥` follows from the hypotheses. -/
theorem proximalPoint_tendsto_of_hasKLPropertyAt (hKL : HasKLPropertyAt f z)
    (hlsc : LowerSemicontinuous f) {γ : ℕ → ℝ} {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀)
    (hγ : ∀ k, γ k ∈ Icc γ₀ γ₁)
    (hx : ∀ k, IsProxAt (fun y ↦ (γ k : EReal) * f y) (x (k + 1)) (x k)) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hxψ : Tendsto (x ∘ ψ) atTop (𝓝 z)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧ Tendsto x atTop (𝓝 z) ∧ IsCriticalPoint f z := by
  have hγpos : ∀ k, 0 < γ k := fun k ↦ hγ₀.trans_le (hγ k).1
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le ((hγ 0).1.trans (hγ 0).2)
  obtain ⟨u₀, hu₀⟩ := hKL.1
  obtain ⟨r, hr⟩ := exists_coe_of_mem_limitingSubdifferential hu₀
  have hdom : (effectiveDomain f).Nonempty := ⟨z, hu₀.1⟩
  -- if `f y₀ = ⊥`, every proximal step has value `⊥`, against lower semicontinuity at `z`
  have hbot : ∀ y, ⊥ < f y := by
    by_contra h
    push Not at h
    obtain ⟨y₀, hy₀⟩ := h
    have hall : ∀ k, f (x (k + 1)) = ⊥ := fun k ↦ by
      have h' := hx k y₀
      beta_reduce at h'
      rw [le_bot_iff.1 hy₀, EReal.coe_mul_bot_of_pos (hγpos k), EReal.bot_add, le_bot_iff,
        EReal.add_eq_bot_iff] at h'
      rcases h' with h3 | h3
      · by_contra hne
        exact ((bot_lt_coe_mul_iff (hγpos k)).2 (bot_lt_iff_ne_bot.2 hne)).ne' h3
      · exact absurd h3 (EReal.coe_ne_bot _)
    have hev := hxψ.eventually
      (hlsc z (r - 1 : ℝ) (show ((r - 1 : ℝ) : EReal) < f z by
        rw [hr]; exact EReal.coe_lt_coe_iff.2 (by linarith)))
    obtain ⟨j, hj, hj1⟩ := (hev.and (hψ.tendsto_atTop.eventually_ge_atTop 1)).exists
    obtain ⟨m, hm⟩ : ∃ m, ψ j = m + 1 := ⟨ψ j - 1, by omega⟩
    change ((r - 1 : ℝ) : EReal) < f (x (ψ j)) at hj
    rw [hm, hall m] at hj
    exact not_lt_bot hj
  exact descent_core hKL (by positivity) (proximalPoint_descent hγ₀ hγ hx)
    (proximalPoint_relError hγ₀ hγ hbot hdom hx)
    ⟨ψ, hψ, hxψ, proximalPoint_tendsto_apply_of_tendsto hγ₀ hγ (hlsc z) (hbot z) hdom hx hψ hxψ⟩

end ProximalPoint

end ConvexAnalysis
