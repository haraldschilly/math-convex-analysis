/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.UniformConvexity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Martingale.Convergence

/-!
# Stochastic gradient methods

The stochastic (sub)gradient method `x (k + 1) = x k - α k • g k` on a real inner product space
`H`, with random directions `g k` on a probability space `(Ω, P)` with a filtration `ℱ`: rates
in expectation for convex objectives with averaging [NJLS][NemirovskiJuditskyLanShapiro2009], for
objectives with the Polyak–Łojasiewicz inequality (strongly convex ones) and for nonconvex
objectives with a Lipschitz gradient [BCN, Section 4][BottouCurtisNocedal2018], the
Robbins–Siegmund lemma [RobbinsSiegmund1971], and almost sure convergence of the iterates.

## Main definitions

* `ConvexAnalysis.IsSGDSeq ℱ P α x g`: `x` is a run of the stochastic gradient method with steps
  `α` and directions `g`: `x (k + 1) = x k - α k • g k`, `x 0` is `ℱ 0`-measurable, `g k` is
  `ℱ (k + 1)`-measurable, and `x 0`, `g k` are square integrable.

## Main statements

* `ConvexAnalysis.ae_tendsto_and_summable_of_condExp_le`: the **Robbins–Siegmund lemma** for
  deterministic `a k`, `b k`: nonnegative adapted `V k`, `c k`, `V k` integrable, with
  `E[V (k + 1) | ℱ k] ≤ (1 + a k) V k + b k - c k`, `∑ a k < ∞` and `∑ b k < ∞`; almost surely
  `V k` converges and `∑ c k < ∞`.
* **Convex objectives** (`ConvexAnalysis.IsSGDSeq.two_mul_sum_mul_integral_sub_le`, the stochastic
  version of `ConvexAnalysis.subgradientMethod_le` in `ProjectedSubgradient.lean`): for subgradients
  `u k ∈ ∂f (x k)`, directions unbiased in the scalar form
  `⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]` and total second
  moments `E ‖g k‖² ≤ G²`,
  `2 ∑_{k < N} α k (E f (x k) - f x⋆) ≤ E ‖x 0 - x⋆‖² + G² ∑_{k < N} α k²`; the best iterate
  (`ConvexAnalysis.IsSGDSeq.exists_integral_sub_le`) and the weighted average
  `x̄ N = (∑ α k)⁻¹ ∑ α k x k` (`ConvexAnalysis.IsSGDSeq.integral_average_sub_le`) satisfy
  `E f - f x⋆ ≤ (E ‖x 0 - x⋆‖² + G² ∑ α k²) / (2 ∑ α k)`. For `m`-strongly convex `f` and steps
  `β / (γ + k)`, `E ‖x k - x⋆‖² = O(1 / k)`
  (`ConvexAnalysis.IsSGDSeq.integral_norm_sub_sq_le_div_of_strongConvexOn`, NJLS (2.8)–(2.10)).
* **The basic step inequality** [BCN, Lemma 4.4][BottouCurtisNocedal2018] for `f` with an
  `L`-Lipschitz gradient, in conditional expectation
  (`ConvexAnalysis.IsSGDSeq.condExp_comp_succ_le`) and in expectation
  (`ConvexAnalysis.IsSGDSeq.integral_comp_succ_le`), under BCN's conditions
  `μ ‖∇f (x k)‖² ≤ E[⟪∇f (x k), g k⟫ | ℱ k]` and `E[‖g k‖² | ℱ k] ≤ M + M_G ‖∇f (x k)‖²`.
* **Strongly convex objectives** [BCN, Theorems 4.6, 4.7][BottouCurtisNocedal2018], under the
  Polyak–Łojasiewicz inequality `2 c (f x - f⋆) ≤ ‖∇f x‖²`
  (`ConvexAnalysis.two_mul_mul_sub_le_norm_sq_of_strongConvexOn` gives it for `c`-strongly convex
  `f`) and a step condition `α c μ ≤ 1`: with a fixed step, `E f (x k) - f⋆` converges linearly
  to a noise floor (`ConvexAnalysis.IsSGDSeq.integral_sub_le_of_polyakLojasiewicz_of_const`); with
  steps `β / (γ + k)` it is `O(1 / k)`
  (`ConvexAnalysis.IsSGDSeq.integral_sub_le_div_of_polyakLojasiewicz`). In BCN's form, with
  strong convexity and `μ² ≤ M_G`, which give `α c μ ≤ 1`:
  `ConvexAnalysis.IsSGDSeq.integral_sub_le_of_strongConvexOn_of_const`,
  `ConvexAnalysis.IsSGDSeq.integral_sub_le_div_of_strongConvexOn`.
* **Nonconvex objectives** [BCN, Theorems 4.8–4.10][BottouCurtisNocedal2018]: the bound on
  `∑_{k < N} α k E ‖∇f (x k)‖²` (`ConvexAnalysis.IsSGDSeq.sum_mul_integral_norm_sq_le`), for a fixed
  step (`ConvexAnalysis.IsSGDSeq.sum_integral_norm_sq_le_of_const`), and for `∑ α k = ∞`,
  `∑ α k² < ∞`: `∑ α k E ‖∇f (x k)‖² < ∞` (`ConvexAnalysis.IsSGDSeq.summable_mul_integral_norm_sq`),
  the weighted average tends to `0` (`ConvexAnalysis.IsSGDSeq.tendsto_sum_mul_integral_norm_sq_div`)
  and `E ‖∇f (x k)‖² < ε` infinitely often
  (`ConvexAnalysis.IsSGDSeq.frequently_integral_norm_sq_lt`, `liminf = 0`).
* **Almost sure convergence** for `∑ α k² < ∞` and `E[‖g k‖² | ℱ k] ≤ A ‖x k - x⋆‖² + B`:
  `‖x k - x⋆‖` converges and `∑ α k (f (x k) - f x⋆) < ∞` almost surely for convex `f`
  (`ConvexAnalysis.IsSGDSeq.ae_tendsto_norm_sub_of_hasSubgradientAt`; with `∑ α k = ∞` the values
  come arbitrarily close to `f x⋆`, `ConvexAnalysis.IsSGDSeq.ae_frequently_lt_of_hasSubgradientAt`),
  and `x k → x⋆` almost surely for strongly convex `f` and `∑ α k = ∞`
  (`ConvexAnalysis.IsSGDSeq.ae_tendsto_of_strongConvexOn`); the general forms
  `ConvexAnalysis.IsSGDSeq.ae_tendsto_norm_sub_and_summable` and
  `ConvexAnalysis.IsSGDSeq.ae_tendsto_of_mul_norm_sq_le` need only the inequalities along the
  iterates.
* The vector form of unbiasedness gives the scalar forms
  (`ConvexAnalysis.condExp_inner_ae_eq_of_condExp_ae_eq`,
  `ConvexAnalysis.IsSGDSeq.condExp_inner_sub_ae_eq`,
  `ConvexAnalysis.IsSGDSeq.condExp_inner_gradient_ae_eq`).

## Implementation notes

**Unbiasedness.** Mathlib's conditional expectation `P[g | m]` is defined for functions into a
complete normed space, so the vector form `E[g k | ℱ k] = ∇f (x k)` can be stated for a Hilbert
space `H`. The theorems assume instead the scalar inequalities their proofs use:
`⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]` (convex and almost sure results) and BCN's
`μ ‖∇f (x k)‖² ≤ E[⟪∇f (x k), g k⟫ | ℱ k]` ((4.7a), smooth results). These are weaker: they need
the conditional mean only in one direction and only as an inequality, and the convex and almost
sure results then need no completeness of `H`; the form (4.7a) also admits BCN's scaled or
Newton-like directions with `μ ≠ 1`. The vector form gives them by the pull-out property of the
bilinear inner product
(Mathlib's `MeasureTheory.condExp_bilin_of_stronglyMeasurable_right`):
`ConvexAnalysis.IsSGDSeq.condExp_inner_sub_ae_eq` and
`ConvexAnalysis.IsSGDSeq.condExp_inner_gradient_ae_eq` (the latter with `μ = 1`), with
equality.

**Moments and integrability.** `ConvexAnalysis.IsSGDSeq` asks for square integrable `x 0` and
`g k` (Mathlib's conditional expectation of a non-integrable function is `0`, so the moment
hypotheses would say nothing without integrability); then all `x k` are square integrable and
adapted, and the other integrability facts are derived: `f (x k)` for convex `f` with a minimizer
(it lies between `f x⋆` and the integrable `E[⟪g k, x k - x⋆⟫ | ℱ k]`), and for `f` with a
Lipschitz gradient by quadratic growth
(`ConvexAnalysis.abs_le_of_lipschitz_gradient`). The convex rates use the total second moment
`E ‖g k‖² ≤ G²`, which NJLS's bound `E ‖G (x, ξ)‖² ≤ M²` for all `x` implies; the almost sure
results use the conditional bound `E[‖g k‖² | ℱ k] ≤ A ‖x k - x⋆‖² + B`, which covers bounded
second moments (`A = 0`) and BCN's (4.9) for a Lipschitz gradient with `∇f x⋆ = 0`
(`‖∇f x‖ ≤ L ‖x - x⋆‖`). The convex rates in the values assume `f` measurable (for Borel `H`),
for the measurability of `f (x k)`; convex `f : H → ℝ` is continuous in finite dimension. The
hypotheses on subgradients, lower bounds and the Polyak–Łojasiewicz inequality are needed only
along the iterates and only almost surely.

**Robbins–Siegmund.** The lemma is proved for deterministic `a k`, `b k`, by Mathlib's
convergence theorem for `L¹`-bounded submartingales
(`MeasureTheory.Submartingale.exists_ae_tendsto_of_bdd`) applied to the nonnegative
supermartingale `V k / π k + ∑_{j < k} c j / π (j + 1) + ∑_{j ≥ k} b j / π (j + 1)`,
`π k = ∏_{j < k} (1 + a j)`; the integrability of `c k` follows from the hypotheses. The
original lemma allows adapted random `a k`, `b k` with `∑ a k < ∞` and `∑ b k < ∞` almost
surely; that form needs a localization (stopping at the first time the partial sums exceed a
bound) and is not formalized. The applications to SGD need only deterministic `a k = A α k²` and
`b k = B α k²`. The application of the lemma to stochastic approximation is the classical one of
Robbins and Siegmund [RobbinsSiegmund1971]; BCN prove results in expectation only and refer to
the stochastic approximation literature for almost sure convergence (their Inset 4.2).

**Relation to BCN.** BCN's `E_{ξ_k}` (the expectation over the sample of step `k` given `w_k`) is
the conditional expectation given `ℱ k` here, the setting of BCN's footnote 4 (adapted samples).
BCN's Assumption 4.3 (a) is `f_inf ≤ f (x k ω)` along the iterates, and (4.7b), (4.8) enter only
through (4.9), which BCN note suffices. The strongly convex results assume the
Polyak–Łojasiewicz inequality (4.12), which strong convexity gives, and the hypothesis
`α c μ ≤ 1`, which cannot be dropped (a counterexample is in the docstring of
`ConvexAnalysis.IsSGDSeq.integral_sub_le_of_polyakLojasiewicz_of_const`) and which BCN derive in
(4.16) from `M_G ≥ μ²` and `c ≤ L` (`ConvexAnalysis.mul_mul_le_one_of_mul_mul_le`,
`ConvexAnalysis.le_of_strongConvexOn_of_lipschitz`). The iterates are numbered
from `0` (BCN: from `1`), so BCN's `γ + 1` in (4.22) is `γ` here. In Theorem 4.10 BCN assume
`α k L M_G ≤ μ` "without loss of generality"; the explicit bound
`ConvexAnalysis.IsSGDSeq.sum_mul_integral_norm_sq_le` assumes it for all `k`, the summability
uses that it holds eventually. BCN's Lemma 4.2 is the step inequality before (4.7a) and (4.9)
are used; here it is part of the proof of `ConvexAnalysis.IsSGDSeq.condExp_comp_succ_le`.

**Not formalized:** the Robbins–Siegmund lemma with random `a k`, `b k`; mirror descent and the
constant-step and `1 / √N` step policies of NJLS (they are the bounds above with specific
`α k`); NJLS's (2.13) for smooth strongly convex `f` (it follows from the distance bound and
`f x ≤ f x⋆ + L / 2 ‖x - x⋆‖²`); the rates of averaged iterates for strongly convex objectives;
almost sure convergence of the iterates to a (random) minimizer for convex `f` with several
minimizers in finite dimension (it needs the distances to converge for all points of a countable
dense subset of the minimizers simultaneously); BCN's Corollaries 4.11, 4.12 and the mini-batch
and second-order variants; and convergence of the iterates of SGD for nonconvex objectives.

Mathlib has conditional expectations of Banach-valued functions with the pull-out property,
supermartingales and the almost sure martingale convergence theorem, but no Robbins–Siegmund
lemma and no stochastic approximation. No open Mathlib PR proposes them (searched on 2026-12-02
for Robbins, Siegmund, Robbins-Monro, almost supermartingale, supermartingale convergence,
nonnegative supermartingale, stochastic approximation, stochastic gradient, SGD; the open PRs
on nonnegative supermartingales, such as #45429 on Ville's inequality, are not needed here).
optlib has no stochastic methods. ReasBook (branch `v4.30.0`) proves the convergence and the rate in
expectation of the stochastic projected subgradient method ([Beck, Theorem 8.35][Beck]) in finite
dimension, and in its formalization of a paper on an augmented Lagrangian method complexity bounds
with stochastic gradients (branch `v4.32.2`); a text search of its version branches (2026-12-26)
found no Robbins–Siegmund lemma and no almost sure convergence of such a method. Nothing is adapted.

## References

* [L. Bottou, F. E. Curtis, J. Nocedal, *Optimization methods for large-scale machine
  learning*][BottouCurtisNocedal2018], SIAM Review 60 (2018), cited with the numbers of arXiv
  version 3: Lemmas 4.2, 4.4, Theorems 4.6–4.10, (4.7a), (4.9), (4.10b), (4.12), (4.16), (4.22),
  (4.28a), (4.30a), (4.30b).
* [A. Nemirovski, A. Juditsky, G. Lan, A. Shapiro, *Robust stochastic approximation approach to
  stochastic programming*][NemirovskiJuditskyLanShapiro2009], SIAM J. Optim. 19 (2009),
  (2.8)–(2.10), Section 2.2, (2.14)–(2.16), (2.18).
* [H. Robbins, D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*][RobbinsSiegmund1971], in *Optimizing Methods in Statistics*, Academic Press,
  1971.

## Tags

stochastic gradient method, stochastic subgradient method, stochastic approximation,
Robbins–Monro, Robbins–Siegmund lemma, almost supermartingale, Polyak–Łojasiewicz inequality,
averaging, almost sure convergence, rate in expectation
-/

@[expose] public section

open Set Filter Topology Finset MeasureTheory
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {Ω H : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Preliminaries

/-- The inner product of two square integrable random vectors is integrable. -/
theorem integrable_inner_of_integrable_norm_sq {a b : Ω → H} (ha : AEStronglyMeasurable a P)
    (hb : AEStronglyMeasurable b P) (ha2 : Integrable (fun ω ↦ ‖a ω‖ ^ 2) P)
    (hb2 : Integrable (fun ω ↦ ‖b ω‖ ^ 2) P) : Integrable (fun ω ↦ ⟪a ω, b ω⟫_ℝ) P := by
  refine (ha2.add hb2).mono' (ha.inner hb) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h := abs_real_inner_le_norm (a ω) (b ω)
  nlinarith [sq_nonneg (‖a ω‖ - ‖b ω‖), norm_nonneg (a ω), norm_nonneg (b ω)]

/-- **Unbiasedness in scalar form.** If the conditional expectation of `g` given `m` is `u`
(the vector form `E[g | m] = u`), then `E[⟪g, z⟫ | m] = ⟪u, z⟫` for every `m`-measurable `z`
with `⟪g, z⟫` integrable (the pull-out property, Mathlib's
`MeasureTheory.condExp_bilin_of_stronglyMeasurable_right`). -/
theorem condExp_inner_ae_eq_of_condExp_ae_eq [CompleteSpace H] {m : MeasurableSpace Ω}
    {g u z : Ω → H} (hz : StronglyMeasurable[m] z) (hg : Integrable g P)
    (hgz : Integrable (fun ω ↦ ⟪g ω, z ω⟫_ℝ) P) (hu : P[g | m] =ᵐ[P] u) :
    P[fun ω ↦ ⟪g ω, z ω⟫_ℝ | m] =ᵐ[P] fun ω ↦ ⟪u ω, z ω⟫_ℝ := by
  have h := condExp_bilin_of_stronglyMeasurable_right (μ := P) (m := m) (f := g)
    (innerSL ℝ (E := H)) hz hgz hg
  filter_upwards [h, hu] with ω h1 h2
  exact h1.trans (by rw [h2]; rfl)

/-- For `α k ≥ 0` with `∑ α k = ∞` and `∑ α k v k < ∞`, `v k < ε` infinitely often, for every
`ε > 0`. -/
theorem frequently_lt_of_summable_mul {α v : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hα1 : ¬Summable α)
    (hs : Summable fun k ↦ α k * v k) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ k in atTop, v k < ε := by
  by_contra h
  rw [not_frequently] at h
  refine hα1 (Summable.of_norm_bounded_eventually (hs.mul_left ε⁻¹) ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with k hk
  rw [not_lt] at hk
  rw [Real.norm_of_nonneg (hα k), ← mul_assoc, mul_comm ε⁻¹, mul_assoc]
  calc α k = α k * (ε⁻¹ * ε) := by rw [inv_mul_cancel₀ hε.ne', mul_one]
    _ ≤ α k * (ε⁻¹ * v k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (inv_nonneg.2 hε.le)) (hα k)

/-- The recursion of a fixed step: `e (k + 1) ≤ (1 - q) e k + q D` with `q ≤ 1` gives
`e k ≤ D + (1 - q)ᵏ (e 0 - D)`. -/
theorem le_add_pow_mul_of_le_mul_add {e : ℕ → ℝ} {q D : ℝ} (hq1 : q ≤ 1)
    (h : ∀ k, e (k + 1) ≤ (1 - q) * e k + q * D) (k : ℕ) :
    e k ≤ D + (1 - q) ^ k * (e 0 - D) := by
  have := le_geom (u := fun k ↦ e k - D) (sub_nonneg.2 hq1) k fun j _ ↦ by nlinarith [h j]
  linarith

/-- The recursion of diminishing steps [BCN, proof of Theorem 4.7][BottouCurtisNocedal2018]:
`e (k + 1) ≤ (1 - α k κ) e k + α k² K` with `α k = β / (γ + k)`, `α k κ ≤ 1`, `γ > 0`,
`β κ > 1`, `K ≥ 0`, gives `e k ≤ ν / (γ + k)` for every `ν ≥ β² K / (β κ - 1)` with
`ν ≥ γ e 0`. -/
theorem le_div_of_le_mul_add {e α : ℕ → ℝ} {β γ κ K ν : ℝ} (hγ : 0 < γ) (hβκ : 1 < β * κ)
    (hα : ∀ k, α k = β / (γ + k)) (hακ : ∀ k, α k * κ ≤ 1) (hK : 0 ≤ K)
    (h : ∀ k, e (k + 1) ≤ (1 - α k * κ) * e k + α k ^ 2 * K)
    (hν1 : β ^ 2 * K / (β * κ - 1) ≤ ν) (hν2 : γ * e 0 ≤ ν) (k : ℕ) : e k ≤ ν / (γ + k) := by
  have hb1 : 0 < β * κ - 1 := by linarith
  have hν0 : 0 ≤ ν := le_trans (by positivity) hν1
  have hν1' : β ^ 2 * K ≤ ν * (β * κ - 1) := by rwa [div_le_iff₀ hb1] at hν1
  induction k with
  | zero => rw [Nat.cast_zero, add_zero, le_div_iff₀ hγ]; linarith
  | succ k ih =>
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = γ + k := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; positivity
    rw [← ht] at ih
    have hαk : α k = β / t := by rw [hα k, ht]
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (hακ k))
    have h2 : (1 - α k * κ) * (ν / t) + α k ^ 2 * K ≤ ν / (t + 1) := by
      have e1 : (1 - α k * κ) * (ν / t) + α k ^ 2 * K =
          ((t - β * κ) * ν + β ^ 2 * K) / t ^ 2 := by
        rw [hαk]; field_simp
      rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hν1' (by positivity : (0 : ℝ) ≤ t + 1)]
    have : (γ + ((k + 1 : ℕ) : ℝ)) = t + 1 := by rw [ht]; push_cast; ring
    rw [this]
    linarith [h k]

/-- **Strong monotonicity of the subdifferential at a minimizer**: for an `m`-strongly convex `f`
with a minimizer `x⋆` and `u ∈ ∂f x`, `m ‖x - x⋆‖² ≤ ⟪u, x - x⋆⟫` (the subgradient inequality at
`x` and the quadratic growth at `x⋆`, where `0 ∈ ∂f x⋆`). -/
theorem mul_norm_sub_sq_le_inner_of_strongConvexOn {f : H → ℝ} {m : ℝ}
    (hf : StrongConvexOn univ m f) {u x xs : H} (hu : HasSubgradientAt (fun y ↦ (f y : EReal)) u x)
    (hxs : IsMinOn f univ xs) : m * ‖x - xs‖ ^ 2 ≤ ⟪u, x - xs⟫_ℝ := by
  have h0 : HasSubgradientAt (fun y ↦ (f y : EReal)) 0 xs :=
    hasSubgradientAt_coe_iff.2 fun y ↦ by simpa using isMinOn_univ_iff.1 hxs y
  simpa [real_inner_comm] using
    StrongConvexFun.isStronglyMonotone_subdifferential (strongConvexFun_coe_iff.2 hf) hu h0

/-- The step condition `a c μ ≤ 1` of [BCN, Theorem 4.6][BottouCurtisNocedal2018] from
`a L M_G ≤ μ`, `μ² ≤ M_G` and `c ≤ L` ([BCN, (4.16)][BottouCurtisNocedal2018]). -/
theorem mul_mul_le_one_of_mul_mul_le {a c L μ MG : ℝ} (ha : 0 ≤ a) (hμ : 0 < μ) (hL : 0 < L)
    (hcL : c ≤ L) (hμMG : μ ^ 2 ≤ MG) (haL : a * L * MG ≤ μ) : a * c * μ ≤ 1 := by
  have h1 : a * L * μ ^ 2 ≤ a * L * MG := mul_le_mul_of_nonneg_left hμMG (by positivity)
  have h2 : a * L * μ * μ ≤ 1 * μ := by nlinarith
  have h3 : a * L * μ ≤ 1 := le_of_mul_le_mul_right h2 hμ
  have h4 : a * c * μ ≤ a * L * μ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcL ha) hμ.le
  linarith

end Preliminaries

/-! ### The stochastic gradient method -/

/-- `IsSGDSeq ℱ P α x g`: `x` is a run of the **stochastic gradient method** with steps `α` and
stochastic directions `g` on the probability space `(Ω, P)` with filtration `ℱ`:
`x (k + 1) = x k - α k • g k`, the start `x 0` is `ℱ 0`-measurable, the direction `g k` is
`ℱ (k + 1)`-measurable (it may use the randomness of step `k`), and `x 0` and all `g k` are square
integrable. Then `x k` is `ℱ k`-measurable and square integrable
(`ConvexAnalysis.IsSGDSeq.stronglyAdapted`, `ConvexAnalysis.IsSGDSeq.memLp`). The relation of
`g k` to the objective (unbiasedness, moment bounds) is a separate hypothesis of each theorem. -/
structure IsSGDSeq (ℱ : Filtration ℕ m0) (P : Measure Ω) (α : ℕ → ℝ) (x g : ℕ → Ω → H) :
    Prop where
  /-- The step `x (k + 1) = x k - α k • g k`. -/
  step : ∀ k, x (k + 1) = x k - α k • g k
  /-- The start is `ℱ 0`-measurable. -/
  stronglyMeasurable_zero : StronglyMeasurable[ℱ 0] (x 0)
  /-- The direction of step `k` is `ℱ (k + 1)`-measurable. -/
  stronglyMeasurable_dir_succ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)
  /-- The start is square integrable. -/
  memLp_zero : MemLp (x 0) 2 P
  /-- The directions are square integrable. -/
  memLp_dir : ∀ k, MemLp (g k) 2 P

namespace IsSGDSeq

variable {ℱ : Filtration ℕ m0} {α : ℕ → ℝ} {x g : ℕ → Ω → H}

/-- The step at a sample point: `x (k + 1) ω = x k ω - α k • g k ω`. -/
theorem apply_succ (hS : IsSGDSeq ℱ P α x g) (k : ℕ) (ω : Ω) :
    x (k + 1) ω = x k ω - α k • g k ω := by
  rw [hS.step k]; rfl

/-- The iterates are adapted: `x k` is `ℱ k`-measurable. -/
theorem stronglyAdapted (hS : IsSGDSeq ℱ P α x g) : StronglyAdapted ℱ x := by
  intro k
  induction k with
  | zero => exact hS.stronglyMeasurable_zero
  | succ k ih =>
    rw [hS.step k]
    exact (ih.mono (ℱ.mono k.le_succ)).sub ((hS.stronglyMeasurable_dir_succ k).const_smul _)

/-- The iterates are measurable. -/
theorem stronglyMeasurable (hS : IsSGDSeq ℱ P α x g) (k : ℕ) : StronglyMeasurable (x k) :=
  (hS.stronglyAdapted k).mono (ℱ.le k)

/-- The directions are measurable. -/
theorem stronglyMeasurable_dir (hS : IsSGDSeq ℱ P α x g) (k : ℕ) : StronglyMeasurable (g k) :=
  (hS.stronglyMeasurable_dir_succ k).mono (ℱ.le _)

/-- The iterates are square integrable. -/
theorem memLp (hS : IsSGDSeq ℱ P α x g) (k : ℕ) : MemLp (x k) 2 P := by
  induction k with
  | zero => exact hS.memLp_zero
  | succ k ih => rw [hS.step k]; exact ih.sub ((hS.memLp_dir k).const_smul _)

/-- `‖x k - y‖²` is integrable. -/
theorem integrable_norm_sub_sq [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g) (y : H) (k : ℕ) :
    Integrable (fun ω ↦ ‖x k ω - y‖ ^ 2) P :=
  ((hS.memLp k).sub (memLp_const y)).norm.integrable_sq

/-- `‖g k‖²` is integrable. -/
theorem integrable_norm_dir_sq (hS : IsSGDSeq ℱ P α x g) (k : ℕ) :
    Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P :=
  (hS.memLp_dir k).norm.integrable_sq

/-- `⟪g k, x k - y⟫` is integrable. -/
theorem integrable_inner_dir [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g) (y : H) (k : ℕ) :
    Integrable (fun ω ↦ ⟪g k ω, x k ω - y⟫_ℝ) P :=
  integrable_inner_of_integrable_norm_sq (hS.stronglyMeasurable_dir k).aestronglyMeasurable
    ((hS.stronglyMeasurable k).sub stronglyMeasurable_const).aestronglyMeasurable
    (hS.integrable_norm_dir_sq k) (hS.integrable_norm_sub_sq y k)

/-- **The vector form of unbiasedness gives the scalar form** that the theorems of this file
assume: if `E[g k | ℱ k] = u`, then `E[⟪g k, x k - y⟫ | ℱ k] = ⟪u, x k - y⟫` for every `y`
(the theorems need only `⟪u, x k - y⟫ ≤ E[⟪g k, x k - y⟫ | ℱ k]`). -/
theorem condExp_inner_sub_ae_eq [CompleteSpace H] [IsFiniteMeasure P]
    (hS : IsSGDSeq ℱ P α x g) (y : H) {k : ℕ} {u : Ω → H} (hu : P[g k | ℱ k] =ᵐ[P] u) :
    P[fun ω ↦ ⟪g k ω, x k ω - y⟫_ℝ | ℱ k] =ᵐ[P] fun ω ↦ ⟪u ω, x k ω - y⟫_ℝ :=
  condExp_inner_ae_eq_of_condExp_ae_eq ((hS.stronglyAdapted k).sub stronglyMeasurable_const)
    ((hS.memLp_dir k).integrable one_le_two) (hS.integrable_inner_dir y k) hu

/-- The pathwise identity of a step:
`‖x (k + 1) - y‖² = ‖x k - y‖² - 2 α k ⟪g k, x k - y⟫ + α k² ‖g k‖²`. -/
theorem norm_sub_sq_succ (hS : IsSGDSeq ℱ P α x g) (y : H) (k : ℕ) (ω : Ω) :
    ‖x (k + 1) ω - y‖ ^ 2 =
      ‖x k ω - y‖ ^ 2 - 2 * α k * ⟪g k ω, x k ω - y⟫_ℝ + α k ^ 2 * ‖g k ω‖ ^ 2 := by
  rw [hS.apply_succ, show x k ω - α k • g k ω - y = (x k ω - y) - α k • g k ω by abel,
    norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  ring

/-- The step identity in conditional expectation:
`E[‖x (k + 1) - y‖² | ℱ k] = ‖x k - y‖² - 2 α k E[⟪g k, x k - y⟫ | ℱ k] + α k² E[‖g k‖² | ℱ k]`. -/
theorem condExp_norm_sub_sq_succ [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g) (y : H)
    (k : ℕ) :
    P[fun ω ↦ ‖x (k + 1) ω - y‖ ^ 2 | ℱ k] =ᵐ[P] fun ω ↦ ‖x k ω - y‖ ^ 2 -
      2 * α k * P[fun ω ↦ ⟪g k ω, x k ω - y⟫_ℝ | ℱ k] ω +
        α k ^ 2 * P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω := by
  have e : (fun ω ↦ ‖x (k + 1) ω - y‖ ^ 2) = (fun ω ↦ ‖x k ω - y‖ ^ 2) -
      (2 * α k) • (fun ω ↦ ⟪g k ω, x k ω - y⟫_ℝ) + (α k ^ 2) • fun ω ↦ ‖g k ω‖ ^ 2 := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact hS.norm_sub_sq_succ y k ω
  have h1 := hS.integrable_norm_sub_sq y k
  have h2 := (hS.integrable_inner_dir y k).smul (2 * α k)
  have h3 := (hS.integrable_norm_dir_sq k).smul (α k ^ 2)
  have hV : P[fun ω ↦ ‖x k ω - y‖ ^ 2 | ℱ k] = fun ω ↦ ‖x k ω - y‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le k)
      (((hS.stronglyAdapted k).sub stronglyMeasurable_const).norm.pow 2) h1
  rw [e]
  filter_upwards [condExp_add (h1.sub h2) h3 (ℱ k), condExp_sub h1 h2 (ℱ k),
    condExp_smul (2 * α k) (fun ω ↦ ⟪g k ω, x k ω - y⟫_ℝ) (ℱ k),
    condExp_smul (α k ^ 2) (fun ω ↦ ‖g k ω‖ ^ 2) (ℱ k)] with ω e1 e2 e3 e4
  rw [e1, Pi.add_apply, e2, Pi.sub_apply, e3, e4, hV]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- The step identity in expectation:
`E ‖x (k + 1) - y‖² = E ‖x k - y‖² - 2 α k E ⟪g k, x k - y⟫ + α k² E ‖g k‖²`. -/
theorem integral_norm_sub_sq_succ [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g) (y : H)
    (k : ℕ) :
    ∫ ω, ‖x (k + 1) ω - y‖ ^ 2 ∂P = ∫ ω, ‖x k ω - y‖ ^ 2 ∂P -
      2 * α k * ∫ ω, ⟪g k ω, x k ω - y⟫_ℝ ∂P + α k ^ 2 * ∫ ω, ‖g k ω‖ ^ 2 ∂P := by
  have i1 := hS.integrable_norm_sub_sq y k
  have i2 := (hS.integrable_inner_dir y k).const_mul (2 * α k)
  have i3 := (hS.integrable_norm_dir_sq k).const_mul (α k ^ 2)
  simp_rw [hS.norm_sub_sq_succ y k]
  rw [integral_add (f := fun ω ↦ ‖x k ω - y‖ ^ 2 - 2 * α k * ⟪g k ω, x k ω - y⟫_ℝ) (i1.sub i2) i3,
    integral_sub i1 i2, integral_const_mul, integral_const_mul]

section Convex

variable {u : ℕ → Ω → H} {xs : H}

/-- One step of the stochastic subgradient method in expectation: for a measurable `f`, a
minimizer `x⋆`, a subgradient `u k ω ∈ ∂f (x k ω)` and a direction with
`⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]` (unbiasedness in scalar form, as an inequality),
`f (x k)` is integrable and `E f (x k) - f x⋆ ≤ E ⟪g k, x k - x⋆⟫`. -/
theorem integrable_comp_and_integral_sub_le [MeasurableSpace H] [BorelSpace H]
    [IsProbabilityMeasure P] (hS : IsSGDSeq ℱ P α x g) {f : H → ℝ} (hf : Measurable f) {k : ℕ}
    (hu : ∀ᵐ ω ∂P, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k ω) (x k ω))
    (hxs : IsMinOn f univ xs)
    (hunb : ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω) :
    Integrable (fun ω ↦ f (x k ω)) P ∧
      ∫ ω, f (x k ω) ∂P - f xs ≤ ∫ ω, ⟪g k ω, x k ω - xs⟫_ℝ ∂P := by
  have hle : (fun ω ↦ f (x k ω) - f xs) ≤ᵐ[P] P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] := by
    filter_upwards [hu, hunb] with ω h1 h2
    exact (sub_le_inner_of_hasSubgradientAt h1 xs).trans h2
  have h0 : ∀ ω, 0 ≤ f (x k ω) - f xs := fun ω ↦ sub_nonneg.2 (isMinOn_univ_iff.1 hxs _)
  have hm : AEStronglyMeasurable (fun ω ↦ f (x k ω)) P :=
    (hf.comp (hS.stronglyMeasurable k).measurable).aestronglyMeasurable
  have hI2 : Integrable (fun ω ↦ f (x k ω) - f xs) P :=
    integrable_condExp.mono' (hm.sub aestronglyMeasurable_const) (by
      filter_upwards [hle] with ω h
      rwa [Real.norm_of_nonneg (h0 ω)])
  have hfi : Integrable (fun ω ↦ f (x k ω)) P :=
    (hI2.add (integrable_const (f xs))).congr (ae_of_all _ fun ω ↦ by simp)
  refine ⟨hfi, ?_⟩
  calc ∫ ω, f (x k ω) ∂P - f xs = ∫ ω, (f (x k ω) - f xs) ∂P := by
        rw [integral_sub hfi (integrable_const _)]; simp
    _ ≤ ∫ ω, P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω ∂P :=
        integral_mono_ae hI2 integrable_condExp hle
    _ = _ := integral_condExp (ℱ.le k)

/-- **The stochastic subgradient method in expectation**, the stochastic version of
`ConvexAnalysis.subgradientMethod_le` in `ProjectedSubgradient.lean`
([NJLS, (2.14)][NemirovskiJuditskyLanShapiro2009] with `i = 1`, there for the projected method on
a compact set): for a measurable `f` with a minimizer `x⋆`, steps `α k ≥ 0`, subgradients
`u k ω ∈ ∂f (x k ω)`, directions with
`⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]` and total second moments `E ‖g k‖² ≤ G²`,
`2 ∑_{k < N} α k (E f (x k) - f x⋆) ≤ E ‖x 0 - x⋆‖² + G² ∑_{k < N} α k²`. -/
theorem two_mul_sum_mul_integral_sub_le [MeasurableSpace H] [BorelSpace H]
    [IsProbabilityMeasure P] (hS : IsSGDSeq ℱ P α x g) (hα : ∀ k, 0 ≤ α k) {f : H → ℝ}
    (hf : Measurable f)
    (hu : ∀ k, ∀ᵐ ω ∂P, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k ω) (x k ω))
    (hxs : IsMinOn f univ xs)
    (hunb : ∀ k, ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    {G : ℝ} (hG : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ G ^ 2) (N : ℕ) :
    2 * ∑ k ∈ range N, α k * (∫ ω, f (x k ω) ∂P - f xs) ≤
      ∫ ω, ‖x 0 ω - xs‖ ^ 2 ∂P + G ^ 2 * ∑ k ∈ range N, α k ^ 2 := by
  set D : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xs‖ ^ 2 ∂P with hD
  have hstep : ∀ k, 2 * (α k * (∫ ω, f (x k ω) ∂P - f xs)) ≤
      D k - D (k + 1) + G ^ 2 * α k ^ 2 := by
    intro k
    have h1 := hS.integral_norm_sub_sq_succ xs k
    have h2 := (hS.integrable_comp_and_integral_sub_le hf (hu k) hxs (hunb k)).2
    have h3 := mul_le_mul_of_nonneg_left h2 (hα k)
    have h4 := mul_le_mul_of_nonneg_left (hG k) (sq_nonneg (α k))
    simp only [hD]
    linarith
  have hDN : 0 ≤ D N := integral_nonneg fun ω ↦ sq_nonneg _
  have h := sum_le_sum fun k (_ : k ∈ range N) ↦ hstep k
  rw [← mul_sum, sum_add_distrib, sum_range_sub', ← mul_sum] at h
  linarith

/-- The best iterate of the stochastic subgradient method: some `k < N` has
`E f (x k) - f x⋆ ≤ (E ‖x 0 - x⋆‖² + G² ∑ α k²) / (2 ∑ α k)`. -/
theorem exists_integral_sub_le [MeasurableSpace H] [BorelSpace H] [IsProbabilityMeasure P]
    (hS : IsSGDSeq ℱ P α x g) (hα : ∀ k, 0 ≤ α k) {f : H → ℝ} (hf : Measurable f)
    (hu : ∀ k, ∀ᵐ ω ∂P, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k ω) (x k ω))
    (hxs : IsMinOn f univ xs)
    (hunb : ∀ k, ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    {G : ℝ} (hG : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ G ^ 2) {N : ℕ} (hN : 0 < ∑ k ∈ range N, α k) :
    ∃ k < N, ∫ ω, f (x k ω) ∂P - f xs ≤
      (∫ ω, ‖x 0 ω - xs‖ ^ 2 ∂P + G ^ 2 * ∑ k ∈ range N, α k ^ 2) /
        (2 * ∑ k ∈ range N, α k) :=
  exists_le_div_of_two_mul_sum_mul_le (e := fun k ↦ ∫ ω, f (x k ω) ∂P - f xs) hα hN
    (hS.two_mul_sum_mul_integral_sub_le hα hf hu hxs hunb hG N)

/-- **The averaged stochastic subgradient method**
[NJLS, (2.15), (2.16)][NemirovskiJuditskyLanShapiro2009] (with `i = 1`, there for the projected
method on a compact set; their (2.18) (a) bounds `E ‖x 0 - x⋆‖²` by the squared diameter): for a
convex measurable `f` with a minimizer `x⋆`, the weighted average
`x̄ N = (∑_{k < N} α k)⁻¹ ∑_{k < N} α k x k` satisfies
`E f (x̄ N) - f x⋆ ≤ (E ‖x 0 - x⋆‖² + G² ∑ α k²) / (2 ∑ α k)`. -/
theorem integral_average_sub_le [MeasurableSpace H] [BorelSpace H] [IsProbabilityMeasure P]
    (hS : IsSGDSeq ℱ P α x g) (hα : ∀ k, 0 ≤ α k) {f : H → ℝ} (hfc : ConvexOn ℝ univ f)
    (hf : Measurable f)
    (hu : ∀ k, ∀ᵐ ω ∂P, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k ω) (x k ω))
    (hxs : IsMinOn f univ xs)
    (hunb : ∀ k, ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    {G : ℝ} (hG : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ G ^ 2) {N : ℕ} (hN : 0 < ∑ k ∈ range N, α k) :
    ∫ ω, f ((∑ k ∈ range N, α k)⁻¹ • ∑ k ∈ range N, α k • x k ω) ∂P - f xs ≤
      (∫ ω, ‖x 0 ω - xs‖ ^ 2 ∂P + G ^ 2 * ∑ k ∈ range N, α k ^ 2) /
        (2 * ∑ k ∈ range N, α k) := by
  set A := ∑ k ∈ range N, α k with hA
  have hfi := fun k ↦ (hS.integrable_comp_and_integral_sub_le hf (hu k) hxs (hunb k)).1
  -- Jensen's inequality along each path
  have hJ : ∀ ω, f (A⁻¹ • ∑ k ∈ range N, α k • x k ω) ≤
      A⁻¹ * ∑ k ∈ range N, α k * f (x k ω) := by
    intro ω
    have e1 : A⁻¹ • ∑ k ∈ range N, α k • x k ω = ∑ k ∈ range N, (A⁻¹ * α k) • x k ω := by
      rw [smul_sum]; simp_rw [smul_smul]
    have e2 : A⁻¹ * ∑ k ∈ range N, α k * f (x k ω) =
        ∑ k ∈ range N, (A⁻¹ * α k) • f (x k ω) := by
      rw [mul_sum]; simp_rw [smul_eq_mul, mul_assoc]
    rw [e1, e2]
    refine hfc.map_sum_le (fun k _ ↦ mul_nonneg (inv_nonneg.2 hN.le) (hα k)) ?_
      (fun _ _ ↦ mem_univ _)
    rw [← mul_sum, inv_mul_cancel₀ hN.ne']
  have hR : Integrable (fun ω ↦ A⁻¹ * ∑ k ∈ range N, α k * f (x k ω)) P :=
    (integrable_finsetSum _ fun k _ ↦ (hfi k).const_mul (α k)).const_mul _
  have hm : AEStronglyMeasurable (fun ω ↦ f (A⁻¹ • ∑ k ∈ range N, α k • x k ω)) P := by
    refine (hf.comp (StronglyMeasurable.measurable ?_)).aestronglyMeasurable
    refine StronglyMeasurable.const_smul ?_ _
    exact Finset.stronglyMeasurable_fun_sum (range N)
      (fun k _ ↦ (hS.stronglyMeasurable k).const_smul (α k))
  have h0 : ∀ ω, 0 ≤ f (A⁻¹ • ∑ k ∈ range N, α k • x k ω) - f xs :=
    fun ω ↦ sub_nonneg.2 (isMinOn_univ_iff.1 hxs _)
  have hI2 : Integrable (fun ω ↦ f (A⁻¹ • ∑ k ∈ range N, α k • x k ω) - f xs) P :=
    (hR.sub (integrable_const (f xs))).mono' (hm.sub aestronglyMeasurable_const)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (h0 ω)]; exact sub_le_sub_right (hJ ω) _)
  have hfi' : Integrable (fun ω ↦ f (A⁻¹ • ∑ k ∈ range N, α k • x k ω)) P :=
    (hI2.add (integrable_const (f xs))).congr (ae_of_all _ fun ω ↦ by simp)
  have h1 := hS.two_mul_sum_mul_integral_sub_le hα hf hu hxs hunb hG N
  have h2 : ∫ ω, f (A⁻¹ • ∑ k ∈ range N, α k • x k ω) ∂P - f xs ≤
      A⁻¹ * ∑ k ∈ range N, α k * (∫ ω, f (x k ω) ∂P - f xs) := by
    have e : A⁻¹ * ∑ k ∈ range N, α k * (∫ ω, f (x k ω) ∂P - f xs) =
        ∫ ω, A⁻¹ * ∑ k ∈ range N, α k * f (x k ω) ∂P - f xs := by
      rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hfi k).const_mul (α k)]
      simp_rw [integral_const_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← hA, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
    rw [e]
    exact sub_le_sub_right (integral_mono hfi' hR hJ) _
  rw [le_div_iff₀ (by positivity)]
  have h3 : A * (A⁻¹ * ∑ k ∈ range N, α k * (∫ ω, f (x k ω) ∂P - f xs)) =
      ∑ k ∈ range N, α k * (∫ ω, f (x k ω) ∂P - f xs) := by
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 hN.le]

/-- **The stochastic subgradient method for a strongly convex objective**
[NJLS, (2.8)–(2.10)][NemirovskiJuditskyLanShapiro2009] (there for the projected method on a
compact set, with `γ = 1`): for an `m`-strongly convex `f`, `m > 0`, with minimizer `x⋆`,
subgradients `u k ω ∈ ∂f (x k ω)`, directions with `⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]`,
`E ‖g k‖² ≤ G²` and steps `α k = β / (γ + k)` with `γ > 0`, `2 m β > 1` and `2 m α 0 ≤ 1`,
`E ‖x k - x⋆‖² ≤ max (β² G² / (2 m β - 1)) (γ E ‖x 0 - x⋆‖²) / (γ + k)`. No smoothness and no
measurability of `f` is needed. The induction uses `1 - 2 m α k ≥ 0`, which the hypothesis
`2 m α 0 ≤ 1` gives. -/
theorem integral_norm_sub_sq_le_div_of_strongConvexOn [IsProbabilityMeasure P]
    (hS : IsSGDSeq ℱ P α x g) {f : H → ℝ} {m : ℝ} (hf : StrongConvexOn univ m f) (hm : 0 < m)
    (hu : ∀ k, ∀ᵐ ω ∂P, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k ω) (x k ω))
    (hxs : IsMinOn f univ xs)
    (hunb : ∀ k, ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    {G : ℝ} (hG : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ G ^ 2) {β γ : ℝ}
    (hαβ : ∀ k, α k = β / (γ + k)) (hγ : 0 < γ) (hβ : 1 < 2 * m * β)
    (hα0 : 2 * m * (β / γ) ≤ 1) (k : ℕ) :
    ∫ ω, ‖x k ω - xs‖ ^ 2 ∂P ≤
      max (β ^ 2 * G ^ 2 / (2 * m * β - 1)) (γ * ∫ ω, ‖x 0 ω - xs‖ ^ 2 ∂P) / (γ + k) := by
  have hβ0 : 0 < β := by
    by_contra h
    nlinarith [mul_nonneg hm.le (le_of_not_gt h |> neg_nonneg.2)]
  have hα : ∀ k, 0 ≤ α k := fun k ↦ by rw [hαβ]; positivity
  have hαle : ∀ k, α k ≤ β / γ := fun k ↦ by
    rw [hαβ]; exact div_le_div_of_nonneg_left hβ0.le hγ (by simp)
  refine le_div_of_le_mul_add (e := fun k ↦ ∫ ω, ‖x k ω - xs‖ ^ 2 ∂P) (κ := 2 * m)
    (K := G ^ 2) hγ (by linarith) hαβ (fun k ↦ ?_) (sq_nonneg G) (fun k ↦ ?_) ?_
    (le_max_right _ _) k
  · calc α k * (2 * m) ≤ β / γ * (2 * m) := mul_le_mul_of_nonneg_right (hαle k) (by positivity)
      _ ≤ 1 := by linarith
  · have h1 := hS.integral_norm_sub_sq_succ xs k
    have h2 : m * ∫ ω, ‖x k ω - xs‖ ^ 2 ∂P ≤ ∫ ω, ⟪g k ω, x k ω - xs⟫_ℝ ∂P := by
      calc m * ∫ ω, ‖x k ω - xs‖ ^ 2 ∂P = ∫ ω, m * ‖x k ω - xs‖ ^ 2 ∂P :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ ω, P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω ∂P := by
            refine integral_mono_ae ((hS.integrable_norm_sub_sq xs k).const_mul m)
              integrable_condExp ?_
            filter_upwards [hu k, hunb k] with ω h1 h2
            exact (mul_norm_sub_sq_le_inner_of_strongConvexOn hf h1 hxs).trans h2
        _ = _ := integral_condExp (ℱ.le k)
    have h3 := mul_le_mul_of_nonneg_left (hG k) (sq_nonneg (α k))
    have h4 := mul_le_mul_of_nonneg_left h2 (hα k)
    nlinarith
  · exact le_trans (le_of_eq (by rw [show β * (2 * m) = 2 * m * β by ring])) (le_max_left _ _)

end Convex

end IsSGDSeq

/-! ### The Robbins–Siegmund lemma -/

section RobbinsSiegmund

/-- The deterministic part of the Robbins–Siegmund lemma: if
`v k / π k + ∑_{j < k} c j / π (j + 1) + T k` converges, with `v, c, T ≥ 0`, `T k → 0` and `π`
increasing between `1` and `p`, then `v k` converges and `∑ c k < ∞`. -/
private theorem exists_tendsto_and_summable_of_tendsto {v c π T : ℕ → ℝ} {s p : ℝ}
    (hv : ∀ k, 0 ≤ v k) (hc : ∀ k, 0 ≤ c k) (hπ1 : ∀ k, 1 ≤ π k) (hπmono : Monotone π)
    (hπle : ∀ k, π k ≤ p) (hT0 : ∀ k, 0 ≤ T k) (hT : Tendsto T atTop (𝓝 0))
    (hs : Tendsto (fun k ↦ v k / π k + ∑ j ∈ range k, c j / π (j + 1) + T k) atTop (𝓝 s)) :
    (∃ w, Tendsto v atTop (𝓝 w)) ∧ Summable c := by
  have hπ0 : ∀ k, 0 < π k := fun k ↦ one_pos.trans_le (hπ1 k)
  obtain ⟨B, hB⟩ := hs.bddAbove_range
  have hCle : ∀ n, ∑ j ∈ range n, c j / π (j + 1) ≤ B := fun n ↦ by
    have := hB (Set.mem_range_self n)
    have h1 : 0 ≤ v n / π n := div_nonneg (hv n) (hπ0 n).le
    linarith [hT0 n]
  have hsum : Summable fun j ↦ c j / π (j + 1) :=
    summable_of_sum_range_le (fun j ↦ div_nonneg (hc j) (hπ0 _).le) hCle
  refine ⟨?_, (hsum.mul_left p).of_nonneg_of_le hc fun j ↦ ?_⟩
  · have hπt := tendsto_atTop_ciSup hπmono ⟨p, by rintro _ ⟨k, rfl⟩; exact hπle k⟩
    have hq : Tendsto (fun k ↦ v k / π k) atTop (𝓝 (s - ∑' j, c j / π (j + 1) - 0)) :=
      ((hs.sub hsum.hasSum.tendsto_sum_nat).sub hT).congr fun k ↦ by ring
    exact ⟨_, (hq.mul hπt).congr fun k ↦ div_mul_cancel₀ _ (hπ0 k).ne'⟩
  · calc c j = π (j + 1) * (c j / π (j + 1)) := (mul_div_cancel₀ _ (hπ0 _).ne').symm
      _ ≤ p * (c j / π (j + 1)) :=
        mul_le_mul_of_nonneg_right (hπle _) (div_nonneg (hc j) (hπ0 _).le)

/-- **The Robbins–Siegmund lemma** [RobbinsSiegmund1971] for deterministic `a k`, `b k`: let `V k`
and `c k` be nonnegative processes adapted to `ℱ`, `V k` integrable, `a k, b k ≥ 0` summable, and
`E[V (k + 1) | ℱ k] ≤ (1 + a k) V k + b k - c k` almost surely. Then almost surely `V k`
converges and `∑ c k < ∞`. The proof applies Mathlib's martingale convergence theorem
(`MeasureTheory.Submartingale.exists_ae_tendsto_of_bdd`) to the nonnegative supermartingale
`V k / π k + ∑_{j < k} c j / π (j + 1) + ∑_{j ≥ k} b j / π (j + 1)`,
`π k = ∏_{j < k} (1 + a j)`. The integrability of `c k` follows from the hypotheses. -/
theorem ae_tendsto_and_summable_of_condExp_le [IsFiniteMeasure P] {ℱ : Filtration ℕ m0}
    {V c : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (hV : StronglyAdapted ℱ V) (hc : StronglyAdapted ℱ c)
    (hVi : ∀ k, Integrable (V k) P) (hV0 : ∀ k, 0 ≤ᵐ[P] V k) (hc0 : ∀ k, 0 ≤ᵐ[P] c k)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hsa : Summable a) (hsb : Summable b)
    (hle : ∀ k, P[V (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ (1 + a k) * V k ω + b k - c k ω) :
    ∀ᵐ ω ∂P, (∃ v, Tendsto (fun k ↦ V k ω) atTop (𝓝 v)) ∧ Summable fun k ↦ c k ω := by
  set π : ℕ → ℝ := fun k ↦ ∏ j ∈ range k, (1 + a j) with hπ
  have hπsucc : ∀ k, π (k + 1) = π k * (1 + a k) := fun k ↦ prod_range_succ _ _
  have hπ1 : ∀ k, 1 ≤ π k := by
    intro k
    induction k with
    | zero => simp [hπ]
    | succ k ih => rw [hπsucc]; nlinarith [ha k]
  have hπ0 : ∀ k, 0 < π k := fun k ↦ one_pos.trans_le (hπ1 k)
  have hπmono : Monotone π := monotone_nat_of_le_succ fun k ↦ by
    rw [hπsucc]; nlinarith [hπ1 k, ha k]
  have hπle : ∀ k, π k ≤ Real.exp (∑' j, a j) := by
    intro k
    calc π k ≤ ∏ j ∈ range k, Real.exp (a j) :=
          prod_le_prod₀ (fun j _ ↦ by linarith [ha j]) fun j _ ↦ by
            linarith [Real.add_one_le_exp (a j)]
      _ = Real.exp (∑ j ∈ range k, a j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' j, a j) := Real.exp_le_exp.2 (hsa.sum_le_tsum _ fun j _ ↦ ha j)
  -- the tails `T k = ∑_{j ≥ k} b j / π (j + 1)`
  set β : ℕ → ℝ := fun j ↦ b j / π (j + 1) with hβ
  have hβ0 : ∀ j, 0 ≤ β j := fun j ↦ div_nonneg (hb j) (hπ0 _).le
  have hβs : Summable β :=
    hsb.of_nonneg_of_le hβ0 fun j ↦ div_le_self (hb j) (hπ1 _)
  set T : ℕ → ℝ := fun k ↦ ∑' j, β j - ∑ j ∈ range k, β j with hT
  have hTsucc : ∀ k, T k = β k + T (k + 1) := fun k ↦ by simp only [hT, sum_range_succ]; ring
  have hT0 : ∀ k, 0 ≤ T k := fun k ↦ sub_nonneg.2 (hβs.sum_le_tsum _ fun j _ ↦ hβ0 j)
  have hTlim : Tendsto T atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := ∑' j, β j)).sub hβs.hasSum.tendsto_sum_nat
    rwa [sub_self] at this
  -- the integrability of `c k`
  have hci : ∀ k, Integrable (c k) P := by
    intro k
    refine Integrable.mono' (((hVi k).const_mul (1 + a k)).add (integrable_const (b k)))
      ((hc k).mono (ℱ.le k)).aestronglyMeasurable ?_
    filter_upwards [hle k, hc0 k, condExp_nonneg (m := ℱ k) (hV0 (k + 1))] with ω h1 h2 h3
    rw [Real.norm_of_nonneg h2]
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    linarith
  -- the supermartingale
  set S : ℕ → Ω → ℝ := fun k ω ↦ V k ω / π k + ∑ j ∈ range k, c j ω / π (j + 1) + T k with hS
  have hsumm : ∀ k n, k ≤ n + 1 →
      StronglyMeasurable[ℱ n] fun ω ↦ ∑ j ∈ range k, c j ω / π (j + 1) := by
    intro k n hkn
    refine (Finset.measurable_sum _ fun j hj ↦ ?_).stronglyMeasurable
    exact (((hc j).mono (ℱ.mono (by have := mem_range.1 hj; omega))).measurable).div_const _
  have hSad : StronglyAdapted ℱ S := fun k ↦
    ((((hV k).measurable.div_const _).stronglyMeasurable.add (hsumm k k (by omega))).add
      stronglyMeasurable_const)
  have hsumi : ∀ k, Integrable (fun ω ↦ ∑ j ∈ range k, c j ω / π (j + 1)) P :=
    fun k ↦ integrable_finsetSum _ fun j _ ↦ (hci j).div_const _
  have hSi : ∀ k, Integrable (S k) P := fun k ↦
    (((hVi k).div_const _).add (hsumi k)).add (integrable_const _)
  have hsup : ∀ k, P[S (k + 1) | ℱ k] ≤ᵐ[P] S k := by
    intro k
    set R : Ω → ℝ := fun ω ↦ ∑ j ∈ range (k + 1), c j ω / π (j + 1) + T (k + 1) with hR
    have eS : S (k + 1) = (π (k + 1))⁻¹ • V (k + 1) + R := by
      funext ω; simp only [hS, hR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hRm : StronglyMeasurable[ℱ k] R := (hsumm (k + 1) k le_rfl).add stronglyMeasurable_const
    have hRi : Integrable R P := (hsumi (k + 1)).add (integrable_const _)
    filter_upwards [condExp_add ((hVi (k + 1)).smul (π (k + 1))⁻¹) hRi (ℱ k),
      condExp_smul (π (k + 1))⁻¹ (V (k + 1)) (ℱ k), hle k, hc0 k] with ω h1 h2 h3 h4
    rw [eS, h1, Pi.add_apply, h2, condExp_of_stronglyMeasurable (ℱ.le k) hRm hRi]
    simp only [Pi.smul_apply, smul_eq_mul, hS, hR]
    rw [sum_range_succ, hTsucc k]
    have hp := hπ0 (k + 1)
    have h5 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hp.le)
    have e1 : (π (k + 1))⁻¹ * ((1 + a k) * V k ω + b k - c k ω) =
        V k ω / π k + β k - c k ω / π (k + 1) := by
      have hak : 1 + a k ≠ 0 := by linarith [ha k]
      have hπk := (hπ0 k).ne'
      simp only [hβ]; rw [hπsucc]; field_simp
    rw [e1] at h5
    simp only [Pi.zero_apply] at h4
    linarith
  have hsm : Supermartingale S ℱ P := supermartingale_nat hSad hSi hsup
  -- nonnegativity and the `L¹` bound
  have hcall : ∀ᵐ ω ∂P, ∀ j, 0 ≤ c j ω := ae_all_iff.2 hc0
  have hVall : ∀ᵐ ω ∂P, ∀ j, 0 ≤ V j ω := ae_all_iff.2 hV0
  have hS0 : ∀ k, 0 ≤ᵐ[P] S k := fun k ↦ by
    filter_upwards [hVall, hcall] with ω h1 h2
    exact add_nonneg (add_nonneg (div_nonneg (h1 k) (hπ0 k).le)
      (sum_nonneg fun j _ ↦ div_nonneg (h2 j) (hπ0 _).le)) (hT0 k)
  have hbdd : ⨆ n, eLpNorm ((-S) n) 1 P < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := ∫ ω, S 0 ω ∂P))
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hSi n).aestronglyMeasurable]
    calc ∫⁻ ω, ‖S n ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (S n ω) ∂P :=
          lintegral_congr_ae (by filter_upwards [hS0 n] with ω h; exact Real.eNorm_of_nonneg h)
      _ = ENNReal.ofReal (∫ ω, S n ω ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (hSi n) (hS0 n)).symm
      _ ≤ ENNReal.ofReal (∫ ω, S 0 ω ∂P) := ENNReal.ofReal_le_ofReal (by
          simpa using hsm.setIntegral_le (Nat.zero_le n) MeasurableSet.univ)
  filter_upwards [hsm.neg.exists_ae_tendsto_of_bdd hbdd, hVall, hcall] with ω ⟨s, hs⟩ h1 h2
  refine exists_tendsto_and_summable_of_tendsto h1 h2 hπ1 hπmono hπle hT0 hTlim
    (s := -s) ?_
  simpa [hS] using hs.neg

end RobbinsSiegmund

namespace IsSGDSeq

variable {ℱ : Filtration ℕ m0} {α : ℕ → ℝ} {x g : ℕ → Ω → H}

/-! ### Almost sure convergence -/

section AlmostSure

variable {u : ℕ → Ω → H} {xs : H}

/-- **Almost sure convergence of the distances** (Robbins–Monro type, through the Robbins–Siegmund
lemma `ConvexAnalysis.ae_tendsto_and_summable_of_condExp_le`): for steps `α k ≥ 0` with
`∑ α k² < ∞`, directions with `⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]` and
`⟪u k, x k - x⋆⟫ ≥ 0` almost surely (for instance `u k ∈ ∂f (x k)` and `x⋆` a minimizer of
`f`), and conditional second moments `E[‖g k‖² | ℱ k] ≤ A ‖x k - x⋆‖² + B`, almost surely
`‖x k - x⋆‖` converges and `∑ α k ⟪u k, x k - x⋆⟫ < ∞`. -/
theorem ae_tendsto_norm_sub_and_summable [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hα : ∀ k, 0 ≤ α k) (hα2 : Summable fun k ↦ α k ^ 2) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmono : ∀ k, ∀ᵐ ω ∂P, 0 ≤ ⟪u k ω, x k ω - xs⟫_ℝ)
    (hunb : ∀ k, ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ A * ‖x k ω - xs‖ ^ 2 + B) :
    ∀ᵐ ω ∂P, (∃ r, Tendsto (fun k ↦ ‖x k ω - xs‖) atTop (𝓝 r)) ∧
      Summable fun k ↦ α k * ⟪u k ω, x k ω - xs⟫_ℝ := by
  have hRS := ae_tendsto_and_summable_of_condExp_le (P := P) (ℱ := ℱ)
    (V := fun k ω ↦ ‖x k ω - xs‖ ^ 2)
    (c := fun k ω ↦ 2 * α k * P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    (a := fun k ↦ α k ^ 2 * A) (b := fun k ↦ α k ^ 2 * B)
    (fun k ↦ ((hS.stronglyAdapted k).sub stronglyMeasurable_const).norm.pow 2)
    (fun k ↦ stronglyMeasurable_condExp.const_mul (2 * α k))
    (fun k ↦ hS.integrable_norm_sub_sq xs k) (fun k ↦ ae_of_all _ fun ω ↦ sq_nonneg _)
    (fun k ↦ by
      filter_upwards [hunb k, hmono k] with ω h h0
      exact mul_nonneg (mul_nonneg two_pos.le (hα k)) (h0.trans h))
    (fun k ↦ mul_nonneg (sq_nonneg _) hA) (fun k ↦ mul_nonneg (sq_nonneg _) hB)
    (hα2.mul_right A) (hα2.mul_right B) (fun k ↦ by
      filter_upwards [hS.condExp_norm_sub_sq_succ xs k, hmom k] with ω h1 h2
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (α k))])
  filter_upwards [hRS, ae_all_iff.2 hunb, ae_all_iff.2 hmono] with ω ⟨⟨v, hv⟩, hsum⟩ h h0
  refine ⟨⟨√v, hv.sqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)⟩, ?_⟩
  refine ((hsum.mul_left (1 / 2)).of_nonneg_of_le (fun k ↦ mul_nonneg (hα k) (h0 k)) fun k ↦ ?_)
  have := mul_le_mul_of_nonneg_left (h k) (hα k)
  linarith

/-- **Almost sure convergence of the iterates** for strongly monotone directions: under the
hypotheses of `ConvexAnalysis.IsSGDSeq.ae_tendsto_norm_sub_and_summable` with
`m ‖x k - x⋆‖² ≤ ⟪u k, x k - x⋆⟫` almost surely, `m > 0`, and with `∑ α k = ∞`, almost surely
`x k → x⋆`. -/
theorem ae_tendsto_of_mul_norm_sq_le [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hα : ∀ k, 0 ≤ α k) (hα2 : Summable fun k ↦ α k ^ 2) (hα1 : ¬Summable α) {m A B : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmono : ∀ k, ∀ᵐ ω ∂P, m * ‖x k ω - xs‖ ^ 2 ≤ ⟪u k ω, x k ω - xs⟫_ℝ)
    (hunb : ∀ k, ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ A * ‖x k ω - xs‖ ^ 2 + B) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ x k ω) atTop (𝓝 xs) := by
  filter_upwards [hS.ae_tendsto_norm_sub_and_summable hα hα2 hA hB
    (fun k ↦ (hmono k).mono fun _ h ↦ le_trans (by positivity) h) hunb hmom,
    ae_all_iff.2 hmono] with ω ⟨⟨r, hr⟩, hsum⟩ hmono
  have hr0 : r = 0 := by
    have hr0' : 0 ≤ r := ge_of_tendsto' hr fun k ↦ norm_nonneg _
    by_contra hne
    have hpos : 0 < r := lt_of_le_of_ne hr0' (Ne.symm hne)
    have hs2 : Summable fun k ↦ α k * (m * ‖x k ω - xs‖ ^ 2) :=
      hsum.of_nonneg_of_le (fun k ↦ mul_nonneg (hα k) (by positivity))
        fun k ↦ mul_le_mul_of_nonneg_left (hmono k) (hα k)
    have hfr := frequently_lt_of_summable_mul hα hα1 hs2 (ε := m * (r / 2) ^ 2) (by positivity)
    have hev : ∀ᶠ k in atTop, r / 2 < ‖x k ω - xs‖ := hr.eventually (lt_mem_nhds (by linarith))
    obtain ⟨k, hk1, hk2⟩ := (hfr.and_eventually hev).exists
    have h3 : (r / 2) ^ 2 < ‖x k ω - xs‖ ^ 2 := pow_lt_pow_left₀ hk2 (by positivity) two_ne_zero
    nlinarith
  rw [hr0] at hr
  exact tendsto_iff_norm_sub_tendsto_zero.2 hr

/-- **The stochastic subgradient method converges almost surely in distance**: for a function
`f` with a minimizer `x⋆`, subgradients `u k ω ∈ ∂f (x k ω)` almost surely, steps `α k ≥ 0`
with `∑ α k² < ∞`, directions with `⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]` and
`E[‖g k‖² | ℱ k] ≤ A ‖x k - x⋆‖² + B`, almost surely `‖x k - x⋆‖` converges and
`∑ α k (f (x k) - f x⋆) < ∞`; with `∑ α k = ∞`, `f (x k) < f x⋆ + ε` infinitely often for every
`ε > 0` (`ConvexAnalysis.IsSGDSeq.ae_frequently_lt_of_hasSubgradientAt`). -/
theorem ae_tendsto_norm_sub_of_hasSubgradientAt [IsFiniteMeasure P]
    (hS : IsSGDSeq ℱ P α x g) (hα : ∀ k, 0 ≤ α k) (hα2 : Summable fun k ↦ α k ^ 2) {f : H → ℝ}
    (hu : ∀ k, ∀ᵐ ω ∂P, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k ω) (x k ω))
    (hxs : IsMinOn f univ xs) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hunb : ∀ k, ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ A * ‖x k ω - xs‖ ^ 2 + B) :
    ∀ᵐ ω ∂P, (∃ r, Tendsto (fun k ↦ ‖x k ω - xs‖) atTop (𝓝 r)) ∧
      Summable fun k ↦ α k * (f (x k ω) - f xs) := by
  have h0 : ∀ k ω, 0 ≤ f (x k ω) - f xs := fun k ω ↦ sub_nonneg.2 (isMinOn_univ_iff.1 hxs _)
  filter_upwards [hS.ae_tendsto_norm_sub_and_summable hα hα2 hA hB
    (fun k ↦ (hu k).mono fun ω h ↦ (h0 k ω).trans (sub_le_inner_of_hasSubgradientAt h xs))
    hunb hmom, ae_all_iff.2 hu] with ω ⟨hr, hsum⟩ hu
  exact ⟨hr, hsum.of_nonneg_of_le (fun k ↦ mul_nonneg (hα k) (h0 k ω))
    fun k ↦ mul_le_mul_of_nonneg_left (sub_le_inner_of_hasSubgradientAt (hu k) xs) (hα k)⟩

/-- The values of the stochastic subgradient method come arbitrarily close to the optimal value:
under the hypotheses of `ConvexAnalysis.IsSGDSeq.ae_tendsto_norm_sub_of_hasSubgradientAt` and
`∑ α k = ∞`, almost surely `f (x k) < f x⋆ + ε` infinitely often for every `ε > 0` (so
`liminf f (x k) = f x⋆`). -/
theorem ae_frequently_lt_of_hasSubgradientAt [IsFiniteMeasure P]
    (hS : IsSGDSeq ℱ P α x g) (hα : ∀ k, 0 ≤ α k) (hα2 : Summable fun k ↦ α k ^ 2)
    (hα1 : ¬Summable α) {f : H → ℝ}
    (hu : ∀ k, ∀ᵐ ω ∂P, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k ω) (x k ω))
    (hxs : IsMinOn f univ xs) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hunb : ∀ k, ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ A * ‖x k ω - xs‖ ^ 2 + B) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ᶠ k in atTop, f (x k ω) < f xs + ε := by
  filter_upwards [hS.ae_tendsto_norm_sub_of_hasSubgradientAt hα hα2 hu hxs hA hB hunb hmom]
    with ω ⟨_, hsum⟩ ε hε
  exact (frequently_lt_of_summable_mul hα hα1 hsum hε).mono fun k hk ↦ by linarith

/-- **The stochastic subgradient method converges almost surely for strongly convex `f`**: for
an `m`-strongly convex `f`, `m > 0`, with minimizer `x⋆`, subgradients `u k ω ∈ ∂f (x k ω)`
almost surely, steps `α k ≥ 0` with `∑ α k = ∞` and `∑ α k² < ∞`, directions with
`⟪u k, x k - x⋆⟫ ≤ E[⟪g k, x k - x⋆⟫ | ℱ k]` and `E[‖g k‖² | ℱ k] ≤ A ‖x k - x⋆‖² + B`, almost
surely `x k → x⋆`. -/
theorem ae_tendsto_of_strongConvexOn [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hα : ∀ k, 0 ≤ α k) (hα2 : Summable fun k ↦ α k ^ 2) (hα1 : ¬Summable α) {f : H → ℝ}
    {m : ℝ} (hf : StrongConvexOn univ m f) (hm : 0 < m)
    (hu : ∀ k, ∀ᵐ ω ∂P, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k ω) (x k ω))
    (hxs : IsMinOn f univ xs) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hunb : ∀ k, ∀ᵐ ω ∂P, ⟪u k ω, x k ω - xs⟫_ℝ ≤ P[fun ω ↦ ⟪g k ω, x k ω - xs⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ A * ‖x k ω - xs‖ ^ 2 + B) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ x k ω) atTop (𝓝 xs) :=
  hS.ae_tendsto_of_mul_norm_sq_le hα hα2 hα1 hm hA hB
    (fun k ↦ (hu k).mono fun _ h ↦ mul_norm_sub_sq_le_inner_of_strongConvexOn hf h hxs) hunb hmom

end AlmostSure

end IsSGDSeq

/-! ### Smooth objectives -/

namespace IsSGDSeq

variable {ℱ : Filtration ℕ m0} {α : ℕ → ℝ} {x g : ℕ → Ω → H}

section Smooth

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {L : ℝ}

/-- A `c`-strongly convex function with an `L`-Lipschitz gradient on a nontrivial space has
`c ≤ L` (BCN note this after (4.12) of [BottouCurtisNocedal2018]). -/
theorem _root_.ConvexAnalysis.le_of_strongConvexOn_of_lipschitz [Nontrivial H] {c : ℝ}
    (hf : StrongConvexOn univ c f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) : c ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h1 := StrongConvexOn.mul_norm_sub_sq_le_inner_of_hasGradientWithinAt hf (mem_univ v)
    (mem_univ 0) (hasGradientWithinAt_univ.2 (hf' v)) (hasGradientWithinAt_univ.2 (hf' 0))
  have h2 := real_inner_le_norm (v - 0) (f' v - f' 0)
  have h3 := hL v 0
  rw [sub_zero] at h1 h2 h3
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h4 : c * ‖v‖ ^ 2 ≤ L * ‖v‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hv'.le]
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- For `f` with an `L`-Lipschitz gradient, `f (x k)` is integrable (quadratic growth,
`ConvexAnalysis.abs_le_of_lipschitz_gradient`). -/
theorem integrable_comp_of_lipschitz [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (k : ℕ) :
    Integrable (fun ω ↦ f (x k ω)) P := by
  have hfc : Continuous f :=
    continuous_iff_continuousAt.2 fun y ↦ (hf' y).hasFDerivAt.continuousAt
  have hn1 : Integrable (fun ω ↦ ‖x k ω‖) P := (hS.memLp k).norm.integrable one_le_two
  have hn2 : Integrable (fun ω ↦ ‖x k ω‖ ^ 2) P := (hS.memLp k).norm.integrable_sq
  refine Integrable.mono' (((integrable_const |f 0|).add (hn1.const_mul ‖f' 0‖)).add
    (hn2.const_mul (L / 2)))
    (hfc.comp_stronglyMeasurable (hS.stronglyMeasurable k)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le_of_lipschitz_gradient hf' (fun z ↦ by simpa using hL z 0) (x k ω)

omit [CompleteSpace H] in
/-- For an `L`-Lipschitz gradient `f'`, `f' (x k)` is square integrable. -/
theorem memLp_gradient [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (k : ℕ) :
    MemLp (fun ω ↦ f' (x k ω)) 2 P := by
  refine MemLp.of_le ((memLp_const ‖f' 0‖).add ((hS.memLp k).norm.const_mul L))
    ((continuous_of_lipschitz_gradient hL).comp_stronglyMeasurable
      (hS.stronglyMeasurable k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  have := hL (x k ω) 0
  rw [sub_zero] at this
  linarith [norm_sub_norm_le (f' (x k ω)) (f' 0)]

omit [CompleteSpace H] in
/-- For an `L`-Lipschitz gradient `f'`, `‖f' (x k)‖²` is integrable. -/
theorem integrable_norm_gradient_sq [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hL0 : 0 ≤ L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (k : ℕ) :
    Integrable (fun ω ↦ ‖f' (x k ω)‖ ^ 2) P :=
  (hS.memLp_gradient hL0 hL k).norm.integrable_sq

omit [CompleteSpace H] in
/-- For an `L`-Lipschitz gradient `f'`, `⟪f' (x k), g k⟫` is integrable. -/
theorem integrable_inner_gradient_dir [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hL0 : 0 ≤ L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (k : ℕ) :
    Integrable (fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ) P :=
  integrable_inner_of_integrable_norm_sq (hS.memLp_gradient hL0 hL k).aestronglyMeasurable
    (hS.stronglyMeasurable_dir k).aestronglyMeasurable (hS.integrable_norm_gradient_sq hL0 hL k)
    (hS.integrable_norm_dir_sq k)

/-- **Unbiased stochastic gradients satisfy [BCN, (4.7a)][BottouCurtisNocedal2018] with `μ = 1`**,
with equality: if `E[g k | ℱ k] = f' (x k)`, then `E[⟪f' (x k), g k⟫ | ℱ k] = ‖f' (x k)‖²`. -/
theorem condExp_inner_gradient_ae_eq [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hL0 : 0 ≤ L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {k : ℕ}
    (hu : P[g k | ℱ k] =ᵐ[P] fun ω ↦ f' (x k ω)) :
    P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] =ᵐ[P] fun ω ↦ ‖f' (x k ω)‖ ^ 2 := by
  have hI := hS.integrable_inner_gradient_dir hL0 hL k
  have e : (fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ) = fun ω ↦ ⟪g k ω, f' (x k ω)⟫_ℝ :=
    funext fun ω ↦ real_inner_comm _ _
  rw [e] at hI ⊢
  filter_upwards [condExp_inner_ae_eq_of_condExp_ae_eq
    ((continuous_of_lipschitz_gradient hL).comp_stronglyMeasurable (hS.stronglyAdapted k))
    ((hS.memLp_dir k).integrable one_le_two) hI hu] with ω h
  rw [h, real_inner_self_eq_norm_sq]

/-- **The basic step inequality of SGD** [BCN, Lemmas 4.2 and 4.4][BottouCurtisNocedal2018], in
conditional expectation: for `f` with an `L`-Lipschitz gradient `f'`, a step `α k ≥ 0`, and
directions with `μ ‖f' (x k)‖² ≤ E[⟪f' (x k), g k⟫ | ℱ k]` ([BCN, (4.7a)][BottouCurtisNocedal2018])
and `E[‖g k‖² | ℱ k] ≤ M + M_G ‖f' (x k)‖²` ([BCN, (4.9)][BottouCurtisNocedal2018]),
`E[f (x (k + 1)) | ℱ k] ≤ f (x k) - (μ - α k L M_G / 2) α k ‖f' (x k)‖² + α k² L M / 2`
([BCN, (4.10b)][BottouCurtisNocedal2018]). -/
theorem condExp_comp_succ_le [IsFiniteMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {k : ℕ} (hα : 0 ≤ α k) {μ M MG : ℝ}
    (hdesc : ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2) :
    P[fun ω ↦ f (x (k + 1) ω) | ℱ k] ≤ᵐ[P] fun ω ↦
      f (x k ω) - (μ - α k * L * MG / 2) * α k * ‖f' (x k ω)‖ ^ 2 + α k ^ 2 * L * M / 2 := by
  have hfc : Continuous f :=
    continuous_iff_continuousAt.2 fun y ↦ (hf' y).hasFDerivAt.continuousAt
  have hF := hS.integrable_comp_of_lipschitz hf' hL k
  have hF1 := hS.integrable_comp_of_lipschitz hf' hL (k + 1)
  have hI := (hS.integrable_inner_gradient_dir hL0 hL k).smul (-α k)
  have hN := (hS.integrable_norm_dir_sq k).smul (α k ^ 2 * L / 2)
  have hpath : (fun ω ↦ f (x (k + 1) ω)) ≤ᵐ[P] (fun ω ↦ f (x k ω)) +
      (-α k) • (fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ) + (α k ^ 2 * L / 2) • fun ω ↦ ‖g k ω‖ ^ 2 :=
    ae_of_all _ fun ω ↦ by
      have h := descent_lemma hf' hL (x k ω) (x (k + 1) ω)
      rw [hS.apply_succ, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hS.apply_succ]
      linarith
  have hFm : StronglyMeasurable[ℱ k] fun ω ↦ f (x k ω) :=
    hfc.comp_stronglyMeasurable (hS.stronglyAdapted k)
  filter_upwards [condExp_mono hF1 ((hF.add hI).add hN) hpath, condExp_add (hF.add hI) hN (ℱ k),
    condExp_add hF hI (ℱ k), condExp_smul (-α k) (fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ) (ℱ k),
    condExp_smul (α k ^ 2 * L / 2) (fun ω ↦ ‖g k ω‖ ^ 2) (ℱ k), hdesc, hmom]
    with ω h1 h2 h3 h4 h5 h6 h7
  rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, h5,
    condExp_of_stronglyMeasurable (ℱ.le k) hFm hF] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  nlinarith [mul_le_mul_of_nonneg_left h6 hα,
    mul_le_mul_of_nonneg_left h7 (show 0 ≤ α k ^ 2 * L / 2 by positivity)]

/-- The basic step inequality of SGD in total expectation [BCN, (4.10b)][BottouCurtisNocedal2018]:
`E f (x (k + 1)) ≤ E f (x k) - (μ - α k L M_G / 2) α k E ‖f' (x k)‖² + α k² L M / 2`. -/
theorem integral_comp_succ_le [IsProbabilityMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {k : ℕ} (hα : 0 ≤ α k) {μ M MG : ℝ}
    (hdesc : ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2) :
    ∫ ω, f (x (k + 1) ω) ∂P ≤ ∫ ω, f (x k ω) ∂P -
      (μ - α k * L * MG / 2) * α k * ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P + α k ^ 2 * L * M / 2 := by
  have h := hS.condExp_comp_succ_le hf' hL0 hL hα hdesc hmom
  have hF := hS.integrable_comp_of_lipschitz hf' hL k
  have hG := (hS.integrable_norm_gradient_sq hL0 hL k).const_mul ((μ - α k * L * MG / 2) * α k)
  calc ∫ ω, f (x (k + 1) ω) ∂P = ∫ ω, P[fun ω ↦ f (x (k + 1) ω) | ℱ k] ω ∂P :=
        (integral_condExp (ℱ.le k)).symm
    _ ≤ ∫ ω, (f (x k ω) - (μ - α k * L * MG / 2) * α k * ‖f' (x k ω)‖ ^ 2 +
          α k ^ 2 * L * M / 2) ∂P :=
        integral_mono_ae integrable_condExp ((hF.sub hG).add (integrable_const _)) h
    _ = _ := by
        rw [integral_add (f := fun ω ↦ f (x k ω) - (μ - α k * L * MG / 2) * α k *
          ‖f' (x k ω)‖ ^ 2) (hF.sub hG) (integrable_const _), integral_sub hF hG,
          integral_const_mul]
        simp

/-- The one-step contraction of SGD in expectation under the Polyak–Łojasiewicz inequality
`2 c (f (x k) - f⋆) ≤ ‖f' (x k)‖²` almost surely ([BCN, (4.12)][BottouCurtisNocedal2018], given
by strong convexity,
`ConvexAnalysis.two_mul_mul_sub_le_norm_sq_of_strongConvexOn`) and `α k L M_G ≤ μ`:
`E f (x (k + 1)) - f⋆ ≤ (1 - α k c μ) (E f (x k) - f⋆) + α k² L M / 2`
([BCN, proof of Theorem 4.6][BottouCurtisNocedal2018]). -/
theorem integral_sub_le_mul_add_of_polyakLojasiewicz [IsProbabilityMeasure P]
    (hS : IsSGDSeq ℱ P α x g) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {c fs : ℝ} {k : ℕ}
    (hpl : ∀ᵐ ω ∂P, 2 * c * (f (x k ω) - fs) ≤ ‖f' (x k ω)‖ ^ 2) {μ M MG : ℝ} (hμ : 0 ≤ μ)
    (hα : 0 ≤ α k) (hαL : α k * L * MG ≤ μ)
    (hdesc : ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2) :
    ∫ ω, f (x (k + 1) ω) ∂P - fs ≤
      (1 - α k * c * μ) * (∫ ω, f (x k ω) ∂P - fs) + α k ^ 2 * L * M / 2 := by
  have h := hS.integral_comp_succ_le hf' hL0 hL hα hdesc hmom
  have hF := hS.integrable_comp_of_lipschitz hf' hL k
  have hGi := hS.integrable_norm_gradient_sq hL0 hL k
  have hG0 : 0 ≤ ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hGpl : 2 * c * (∫ ω, f (x k ω) ∂P - fs) ≤ ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P := by
    have hsub : Integrable (fun ω ↦ f (x k ω) - fs) P := hF.sub (integrable_const fs)
    have := integral_mono_ae (hsub.const_mul (2 * c)) hGi hpl
    rw [integral_const_mul, integral_sub hF (integrable_const fs)] at this
    simpa using this
  nlinarith [mul_le_mul_of_nonneg_left hGpl (mul_nonneg hμ hα),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hαL) hα) hG0]

/-- **SGD for a strongly convex objective with a fixed step**
[BCN, Theorem 4.6][BottouCurtisNocedal2018], under the Polyak–Łojasiewicz inequality
`2 c (f y - f⋆) ≤ ‖f' y‖²` (which strong convexity gives,
`ConvexAnalysis.two_mul_mul_sub_le_norm_sq_of_strongConvexOn`): for `f` with an `L`-Lipschitz
gradient, directions with `μ ‖f' (x k)‖² ≤ E[⟪f' (x k), g k⟫ | ℱ k]` and
`E[‖g k‖² | ℱ k] ≤ M + M_G ‖f' (x k)‖²`, and a fixed step `a ≥ 0` with `a L M_G ≤ μ` and
`a c μ ≤ 1`, the expected values converge linearly to a noise floor:
`E f (x k) - f⋆ ≤ a L M / (2 c μ) + (1 - a c μ)ᵏ (E f (x 0) - f⋆ - a L M / (2 c μ))`. The
inequality is needed only along the iterates. BCN derive `a c μ ≤ 1` from `M_G ≥ μ²` and `c ≤ L`
([BCN, (4.16)][BottouCurtisNocedal2018]; `ConvexAnalysis.mul_mul_le_one_of_mul_mul_le`, and
`ConvexAnalysis.IsSGDSeq.integral_sub_le_of_strongConvexOn_of_const` is the theorem in BCN's
form). Here it is a hypothesis, and it cannot be dropped: for `f = 0`, `f' = 0`, `g = 0`, `L = 1`,
`M > 0`, `M_G = 0`, every `c` satisfies the Polyak–Łojasiewicz inequality with `f⋆ = 0`, and for
`a c μ = 3` the bound at `k = 2` is `-3 a L M / (2 c μ) < 0`. BCN number the iterates from `1`. -/
theorem integral_sub_le_of_polyakLojasiewicz_of_const [IsProbabilityMeasure P] {a : ℝ}
    (hS : IsSGDSeq ℱ P (fun _ ↦ a) x g) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {c fs : ℝ} (hc : 0 < c)
    (hpl : ∀ k, ∀ᵐ ω ∂P, 2 * c * (f (x k ω) - fs) ≤ ‖f' (x k ω)‖ ^ 2) {μ M MG : ℝ} (hμ : 0 < μ)
    (hdesc : ∀ k, ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2)
    (ha : 0 ≤ a) (haL : a * L * MG ≤ μ) (hac : a * c * μ ≤ 1) (k : ℕ) :
    ∫ ω, f (x k ω) ∂P - fs ≤ a * L * M / (2 * c * μ) +
      (1 - a * c * μ) ^ k * (∫ ω, f (x 0 ω) ∂P - fs - a * L * M / (2 * c * μ)) := by
  refine le_add_pow_mul_of_le_mul_add (e := fun k ↦ ∫ ω, f (x k ω) ∂P - fs) hac
    (fun k ↦ ?_) k
  have h := hS.integral_sub_le_mul_add_of_polyakLojasiewicz hf' hL0 hL (hpl k) hμ.le ha haL
    (hdesc k) (hmom k)
  have e : a * c * μ * (a * L * M / (2 * c * μ)) = a ^ 2 * L * M / 2 := by
    field_simp
  rw [e]
  exact h

/-- **SGD for a strongly convex objective with diminishing steps**
[BCN, Theorem 4.7][BottouCurtisNocedal2018], under the Polyak–Łojasiewicz inequality: with steps
`α k = β / (γ + k)`, `γ > 0`, `β c μ > 1`, `α 0 L M_G ≤ μ` and `α 0 c μ ≤ 1`, `M ≥ 0`,
`E f (x k) - f⋆ ≤ max (β² L M / (2 (β c μ - 1))) (γ (E f (x 0) - f⋆)) / (γ + k)`. BCN number the
iterates from `1` (their `γ + 1` is `γ` here) and derive `α 0 c μ ≤ 1` from `M_G ≥ μ²` and `c ≤ L`
(`ConvexAnalysis.IsSGDSeq.integral_sub_le_div_of_strongConvexOn` is the theorem in BCN's form).
-/
theorem integral_sub_le_div_of_polyakLojasiewicz [IsProbabilityMeasure P]
    (hS : IsSGDSeq ℱ P α x g) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {c fs : ℝ} (hc : 0 < c)
    (hpl : ∀ k, ∀ᵐ ω ∂P, 2 * c * (f (x k ω) - fs) ≤ ‖f' (x k ω)‖ ^ 2) {μ M MG : ℝ} (hμ : 0 < μ)
    (hM : 0 ≤ M)
    (hdesc : ∀ k, ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2)
    {β γ : ℝ} (hαβ : ∀ k, α k = β / (γ + k)) (hγ : 0 < γ) (hβ : 1 < β * c * μ)
    (hαL : β / γ * L * MG ≤ μ) (hαc : β / γ * c * μ ≤ 1) (k : ℕ) :
    ∫ ω, f (x k ω) ∂P - fs ≤
      max (β ^ 2 * L * M / (2 * (β * c * μ - 1))) (γ * (∫ ω, f (x 0 ω) ∂P - fs)) / (γ + k) := by
  have hβ0 : 0 < β := by
    by_contra h
    have : β * c * μ ≤ 0 := by
      have := mul_nonneg (mul_nonneg (le_of_not_gt h |> neg_nonneg.2) hc.le) hμ.le
      linarith
    linarith
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ by rw [hαβ]; positivity
  have hαle : ∀ k, α k ≤ β / γ := fun k ↦ by
    rw [hαβ]; exact div_le_div_of_nonneg_left hβ0.le hγ (by simp)
  have hαL' : ∀ k, α k * L * MG ≤ μ := fun k ↦ by
    rcases le_total 0 (L * MG) with h | h
    · calc α k * L * MG = α k * (L * MG) := by ring
        _ ≤ β / γ * (L * MG) := mul_le_mul_of_nonneg_right (hαle k) h
        _ = β / γ * L * MG := by ring
        _ ≤ μ := hαL
    · nlinarith [hα0 k]
  have hαc' : ∀ k, α k * (c * μ) ≤ 1 := fun k ↦ by
    calc α k * (c * μ) ≤ β / γ * (c * μ) := mul_le_mul_of_nonneg_right (hαle k) (by positivity)
      _ ≤ 1 := by rw [← mul_assoc]; exact hαc
  refine le_div_of_le_mul_add (e := fun k ↦ ∫ ω, f (x k ω) ∂P - fs) (κ := c * μ)
    (K := L * M / 2) hγ (by rwa [← mul_assoc]) hαβ hαc' (by positivity) (fun k ↦ ?_) ?_
    (le_max_right _ _) k
  · have h := hS.integral_sub_le_mul_add_of_polyakLojasiewicz hf' hL0 hL (hpl k) hμ.le (hα0 k)
      (hαL' k) (hdesc k) (hmom k)
    rw [← mul_assoc, show α k ^ 2 * (L * M / 2) = α k ^ 2 * L * M / 2 by ring]
    exact h
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    have : β * c * μ - 1 ≠ 0 := by linarith
    field_simp

/-- **[BCN, Theorem 4.6][BottouCurtisNocedal2018] in BCN's form**: for a `c`-strongly convex `f`,
`c > 0`, with an `L`-Lipschitz gradient on a nontrivial space, directions with (4.7a) and (4.9),
`μ > 0`, `μ² ≤ M_G`, and a fixed step `a ≥ 0` with `a L M_G ≤ μ`, the bound of
`ConvexAnalysis.IsSGDSeq.integral_sub_le_of_polyakLojasiewicz_of_const` holds with `f⋆ = f x⋆`
for every `x⋆` (BCN: the minimizer); `a c μ ≤ 1` follows ((4.16)). -/
theorem integral_sub_le_of_strongConvexOn_of_const [Nontrivial H] [IsProbabilityMeasure P]
    {a : ℝ} (hS : IsSGDSeq ℱ P (fun _ ↦ a) x g) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {c : ℝ} (hf : StrongConvexOn univ c f) (hc : 0 < c)
    (xs : H) {μ M MG : ℝ} (hμ : 0 < μ) (hμMG : μ ^ 2 ≤ MG)
    (hdesc : ∀ k, ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2)
    (ha : 0 ≤ a) (haL : a * L * MG ≤ μ) (k : ℕ) :
    ∫ ω, f (x k ω) ∂P - f xs ≤ a * L * M / (2 * c * μ) +
      (1 - a * c * μ) ^ k * (∫ ω, f (x 0 ω) ∂P - f xs - a * L * M / (2 * c * μ)) := by
  have hcL := le_of_strongConvexOn_of_lipschitz hf hf' hL
  exact hS.integral_sub_le_of_polyakLojasiewicz_of_const hf' (hc.le.trans hcL) hL hc
    (fun k ↦ ae_of_all _ fun ω ↦
      two_mul_mul_sub_le_norm_sq_of_strongConvexOn hf hc.le hf' (x k ω) xs) hμ hdesc hmom ha haL
    (mul_mul_le_one_of_mul_mul_le ha hμ (hc.trans_le hcL) hcL hμMG haL) k

/-- **[BCN, Theorem 4.7][BottouCurtisNocedal2018] in BCN's form**: for a `c`-strongly convex `f`,
`c > 0`, with an `L`-Lipschitz gradient on a nontrivial space, directions with (4.7a) and (4.9),
`μ > 0`, `μ² ≤ M_G`, `M ≥ 0`, and steps `α k = β / (γ + k)` with `γ > 0`, `β c μ > 1` and
`α 0 L M_G ≤ μ`, the bound of `ConvexAnalysis.IsSGDSeq.integral_sub_le_div_of_polyakLojasiewicz`
holds with `f⋆ = f x⋆` for every `x⋆` (BCN: the minimizer). -/
theorem integral_sub_le_div_of_strongConvexOn [Nontrivial H] [IsProbabilityMeasure P]
    (hS : IsSGDSeq ℱ P α x g) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {c : ℝ} (hf : StrongConvexOn univ c f) (hc : 0 < c)
    (xs : H) {μ M MG : ℝ} (hμ : 0 < μ) (hμMG : μ ^ 2 ≤ MG) (hM : 0 ≤ M)
    (hdesc : ∀ k, ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2)
    {β γ : ℝ} (hαβ : ∀ k, α k = β / (γ + k)) (hγ : 0 < γ) (hβ : 1 < β * c * μ)
    (hαL : β / γ * L * MG ≤ μ) (k : ℕ) :
    ∫ ω, f (x k ω) ∂P - f xs ≤
      max (β ^ 2 * L * M / (2 * (β * c * μ - 1))) (γ * (∫ ω, f (x 0 ω) ∂P - f xs)) / (γ + k) := by
  have hcL := le_of_strongConvexOn_of_lipschitz hf hf' hL
  have hβ0 : 0 ≤ β := by
    by_contra h
    nlinarith [mul_pos hc hμ, mul_nonneg (le_of_not_ge h |> neg_nonneg.2) (mul_pos hc hμ).le]
  exact hS.integral_sub_le_div_of_polyakLojasiewicz hf' (hc.le.trans hcL) hL hc
    (fun k ↦ ae_of_all _ fun ω ↦
      two_mul_mul_sub_le_norm_sq_of_strongConvexOn hf hc.le hf' (x k ω) xs) hμ hM hdesc hmom
    hαβ hγ hβ hαL (mul_mul_le_one_of_mul_mul_le (by positivity) hμ (hc.trans_le hcL) hcL hμMG hαL)
    k

/-- **The sum of the expected squared gradients of SGD for a nonconvex objective**
[BCN, proof of Theorem 4.10][BottouCurtisNocedal2018]: for `f` with an `L`-Lipschitz gradient,
values bounded below by `f_inf` along the iterates, directions with
`μ ‖f' (x k)‖² ≤ E[⟪f' (x k), g k⟫ | ℱ k]`, `μ > 0`, and `E[‖g k‖² | ℱ k] ≤ M + M_G ‖f' (x k)‖²`,
and steps `α k ≥ 0` with `α k L M_G ≤ μ`,
`∑_{k < N} α k E ‖f' (x k)‖² ≤ 2 (E f (x 0) - f_inf) / μ + L M / μ ∑_{k < N} α k²`. -/
theorem sum_mul_integral_norm_sq_le [IsProbabilityMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {finf : ℝ}
    (hfinf : ∀ k, ∀ᵐ ω ∂P, finf ≤ f (x k ω))
    {μ M MG : ℝ} (hμ : 0 < μ)
    (hdesc : ∀ k, ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2)
    (hα : ∀ k, 0 ≤ α k) (hαL : ∀ k, α k * L * MG ≤ μ) (N : ℕ) :
    ∑ k ∈ range N, α k * ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P ≤
      2 * (∫ ω, f (x 0 ω) ∂P - finf) / μ + L * M / μ * ∑ k ∈ range N, α k ^ 2 := by
  have hstep : ∀ k, μ / 2 * (α k * ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P) ≤
      (fun k ↦ ∫ ω, f (x k ω) ∂P) k - (fun k ↦ ∫ ω, f (x k ω) ∂P) (k + 1) +
        L * M / 2 * α k ^ 2 := fun k ↦ by
    have h := hS.integral_comp_succ_le hf' hL0 hL (hα k) (hdesc k) (hmom k)
    have hG0 : 0 ≤ ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hαL k)) (hα k)) hG0]
  have hFN : finf ≤ ∫ ω, f (x N ω) ∂P := by
    have := integral_mono_ae (integrable_const finf) (hS.integrable_comp_of_lipschitz hf' hL N)
      (hfinf N)
    simpa using this
  have h := sum_le_sum fun k (_ : k ∈ range N) ↦ hstep k
  rw [← mul_sum, sum_add_distrib, sum_range_sub' (fun k ↦ ∫ ω, f (x k ω) ∂P), ← mul_sum] at h
  have hμ' := hμ.ne'
  have e : 2 * (∫ ω, f (x 0 ω) ∂P - finf) / μ + L * M / μ * ∑ k ∈ range N, α k ^ 2 =
      (∫ ω, f (x 0 ω) ∂P - finf + L * M / 2 * ∑ k ∈ range N, α k ^ 2) / (μ / 2) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- **SGD for a nonconvex objective with a fixed step** [BCN, Theorem 4.8][BottouCurtisNocedal2018]:
with a fixed step `a > 0`, `a L M_G ≤ μ`, the sum of the expected squared gradients satisfies
`∑_{k < N} E ‖f' (x k)‖² ≤ N a L M / μ + 2 (E f (x 0) - f_inf) / (μ a)`
([BCN, (4.28a)][BottouCurtisNocedal2018]; dividing by `N` gives (4.28b)). -/
theorem sum_integral_norm_sq_le_of_const [IsProbabilityMeasure P] {a : ℝ}
    (hS : IsSGDSeq ℱ P (fun _ ↦ a) x g) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {finf : ℝ}
    (hfinf : ∀ k, ∀ᵐ ω ∂P, finf ≤ f (x k ω))
    {μ M MG : ℝ} (hμ : 0 < μ)
    (hdesc : ∀ k, ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2)
    (ha : 0 < a) (haL : a * L * MG ≤ μ) (N : ℕ) :
    ∑ k ∈ range N, ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P ≤
      N * a * L * M / μ + 2 * (∫ ω, f (x 0 ω) ∂P - finf) / (μ * a) := by
  have h := hS.sum_mul_integral_norm_sq_le hf' hL0 hL hfinf hμ hdesc hmom (fun _ ↦ ha.le)
    (fun _ ↦ haL) N
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h
  rw [← mul_le_mul_iff_of_pos_left ha]
  calc a * ∑ k ∈ range N, ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P ≤
        2 * (∫ ω, f (x 0 ω) ∂P - finf) / μ + L * M / μ * (N * a ^ 2) := h
    _ = a * (N * a * L * M / μ + 2 * (∫ ω, f (x 0 ω) ∂P - finf) / (μ * a)) := by
        field_simp; ring

/-- **SGD for a nonconvex objective with diminishing steps**
[BCN, (4.30a)][BottouCurtisNocedal2018]: for steps `α k ≥ 0` with `∑ α k² < ∞` (and the other
hypotheses of `ConvexAnalysis.IsSGDSeq.sum_mul_integral_norm_sq_le` except `α k L M_G ≤ μ`, which
holds eventually), `∑ α k E ‖f' (x k)‖² < ∞`. -/
theorem summable_mul_integral_norm_sq [IsProbabilityMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {finf : ℝ}
    (hfinf : ∀ k, ∀ᵐ ω ∂P, finf ≤ f (x k ω))
    {μ M MG : ℝ} (hμ : 0 < μ)
    (hdesc : ∀ k, ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2)
    (hα : ∀ k, 0 ≤ α k) (hα2 : Summable fun k ↦ α k ^ 2) :
    Summable fun k ↦ α k * ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P := by
  -- `M` may be replaced by `max M 0`
  replace hmom : ∀ k, ∀ᵐ ω ∂P,
      P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ max M 0 + MG * ‖f' (x k ω)‖ ^ 2 := fun k ↦
    (hmom k).mono fun _ h ↦ h.trans (by gcongr; exact le_max_left _ _)
  have hM : 0 ≤ max M 0 := le_max_right _ _
  generalize max M 0 = M at hmom hM
  set G : ℕ → ℝ := fun k ↦ ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P with hG
  set F : ℕ → ℝ := fun k ↦ ∫ ω, f (x k ω) ∂P with hF
  have hG0 : ∀ k, 0 ≤ G k := fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _
  -- eventually `α k L M_G ≤ μ`
  set δ := μ / (|L * MG| + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hev : ∀ᶠ k in atTop, α k * L * MG ≤ μ := by
    have h1 : ∀ᶠ k in atTop, α k ^ 2 < δ ^ 2 :=
      hα2.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1] with k hk
    have hk' : α k < δ := (pow_lt_pow_iff_left₀ (hα k) hδ0.le two_ne_zero).1 hk
    have h2 : α k * L * MG ≤ α k * |L * MG| := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (hα k)
    have h3 : δ * |L * MG| ≤ μ := by
      rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (L * MG)]
    nlinarith [mul_le_mul_of_nonneg_right hk'.le (abs_nonneg (L * MG))]
  obtain ⟨n, hn⟩ := eventually_atTop.1 hev
  have hstep : ∀ j, μ / 2 * (α (j + n) * G (j + n)) ≤
      F (j + n) - F (j + 1 + n) + L * M / 2 * α (j + n) ^ 2 := fun j ↦ by
    have h := hS.integral_comp_succ_le hf' hL0 hL (hα (j + n)) (hdesc (j + n)) (hmom (j + n))
    have hαL := hn (j + n) (by omega)
    simp only [hF, hG, show j + 1 + n = j + n + 1 by ring]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hαL) (hα (j + n))) (hG0 (j + n))]
  have hα2' : Summable fun j ↦ α (j + n) ^ 2 := (summable_nat_add_iff n).2 hα2
  have hFN : ∀ N, finf ≤ F N := fun N ↦ by
    have := integral_mono_ae (integrable_const finf) (hS.integrable_comp_of_lipschitz hf' hL N)
      (hfinf N)
    simpa using this
  refine (summable_nat_add_iff n).1 (summable_of_sum_range_le
    (c := 2 / μ * (F n - finf + L * M / 2 * ∑' j, α (j + n) ^ 2))
    (fun j ↦ mul_nonneg (hα _) (hG0 _)) fun N ↦ ?_)
  have h := sum_le_sum fun j (_ : j ∈ range N) ↦ hstep j
  rw [← mul_sum, sum_add_distrib, sum_range_sub' (fun j ↦ F (j + n)), ← mul_sum] at h
  have h1 : ∑ j ∈ range N, α (j + n) ^ 2 ≤ ∑' j, α (j + n) ^ 2 :=
    hα2'.sum_le_tsum _ fun j _ ↦ sq_nonneg _
  have h2 := hFN (N + n)
  simp only [zero_add] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L * M / 2)]

/-- **The weighted average of the expected squared gradients tends to `0`**
[BCN, (4.30b)][BottouCurtisNocedal2018]: with `∑ α k = ∞` and `∑ α k² < ∞`,
`(∑_{k < N} α k E ‖f' (x k)‖²) / (∑_{k < N} α k) → 0`. -/
theorem tendsto_sum_mul_integral_norm_sq_div [IsProbabilityMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {finf : ℝ}
    (hfinf : ∀ k, ∀ᵐ ω ∂P, finf ≤ f (x k ω))
    {μ M MG : ℝ} (hμ : 0 < μ)
    (hdesc : ∀ k, ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2)
    (hα : ∀ k, 0 ≤ α k) (hα2 : Summable fun k ↦ α k ^ 2) (hα1 : ¬Summable α) :
    Tendsto (fun N ↦ (∑ k ∈ range N, α k * ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P) / ∑ k ∈ range N, α k)
      atTop (𝓝 0) :=
  (hS.summable_mul_integral_norm_sq hf' hL0 hL hfinf hμ hdesc hmom hα
    hα2).hasSum.tendsto_sum_nat.div_atTop
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hα).1 hα1)

/-- **The expected squared gradients of SGD come arbitrarily close to `0`**
[BCN, Theorem 4.9][BottouCurtisNocedal2018]: with `∑ α k = ∞` and `∑ α k² < ∞`, `E ‖f' (x k)‖² < ε`
infinitely often, for every `ε > 0` (so `liminf E ‖f' (x k)‖² = 0`). -/
theorem frequently_integral_norm_sq_lt [IsProbabilityMeasure P] (hS : IsSGDSeq ℱ P α x g)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {finf : ℝ}
    (hfinf : ∀ k, ∀ᵐ ω ∂P, finf ≤ f (x k ω))
    {μ M MG : ℝ} (hμ : 0 < μ)
    (hdesc : ∀ k, ∀ᵐ ω ∂P, μ * ‖f' (x k ω)‖ ^ 2 ≤ P[fun ω ↦ ⟪f' (x k ω), g k ω⟫_ℝ | ℱ k] ω)
    (hmom : ∀ k, ∀ᵐ ω ∂P, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ω ≤ M + MG * ‖f' (x k ω)‖ ^ 2)
    (hα : ∀ k, 0 ≤ α k) (hα2 : Summable fun k ↦ α k ^ 2) (hα1 : ¬Summable α) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ k in atTop, ∫ ω, ‖f' (x k ω)‖ ^ 2 ∂P < ε :=
  frequently_lt_of_summable_mul hα hα1
    (hS.summable_mul_integral_norm_sq hf' hL0 hL hfinf hμ hdesc hmom hα hα2) hε

end Smooth

end IsSGDSeq

end ConvexAnalysis
