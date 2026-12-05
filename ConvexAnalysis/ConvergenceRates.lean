/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Rates of convergence

A common vocabulary for the local rates of iterative methods, after
[Ortega–Rheinboldt, Chapter 9][OrtegaRheinboldt1970]. For a sequence `x : ℕ → E` in a seminormed
group and a point `x⋆`, the predicates below bound the errors `‖x k - x⋆‖` in the forms in which
convergence theorems state them: by quotients of successive errors (Q-rates) or by a comparison
sequence (R-rates). Every predicate implies `x k → x⋆`.

## Main definitions

* `ConvexAnalysis.ConvergesQLinearly q x x⋆`: `q < 1` and eventually
  `‖x (k + 1) - x⋆‖ ≤ q ‖x k - x⋆‖`.
* `ConvexAnalysis.ConvergesQSuperlinearly x x⋆`: `x (k + 1) - x⋆ = o(x k - x⋆)`.
* `ConvexAnalysis.ConvergesWithQOrder p x x⋆`: `x k → x⋆` and eventually
  `‖x (k + 1) - x⋆‖ ≤ C ‖x k - x⋆‖ ^ p` for some `C` (real `p`).
* `ConvexAnalysis.ConvergesQQuadratically x x⋆`: the same with the exponent `2` (a natural power).
* `ConvexAnalysis.ConvergesRLinearly q x x⋆`: `q < 1` and eventually `‖x k - x⋆‖ ≤ C q ^ k`.
* `ConvexAnalysis.ConvergesRSuperlinearly x x⋆`: for every `q > 0`, eventually
  `‖x k - x⋆‖ ≤ C q ^ k`.
* `ConvexAnalysis.ConvergesRQuadratically x x⋆`: eventually `‖x k - x⋆‖ ≤ C q ^ 2 ^ k` for some
  `q ∈ [0, 1)`.

## Main statements

* `ConvexAnalysis.ConvergesQLinearly.convergesRLinearly`: **Q-linear with factor `q` implies
  R-linear with factor `q`**, the predicate form of [Ortega–Rheinboldt, 9.3.1][OrtegaRheinboldt1970]
  (`R₁ ≤ Q₁`); `ConvexAnalysis.exists_convergesRLinearly_not_convergesQLinearly`: the converse
  fails.
* `ConvexAnalysis.convergesQSuperlinearly_iff_forall_convergesQLinearly`: Q-superlinear means
  Q-linear with every factor `q ∈ (0, 1)`;
  `ConvexAnalysis.ConvergesWithQOrder.convergesQSuperlinearly` (order `p > 1`),
  `ConvexAnalysis.ConvergesQQuadratically.convergesQSuperlinearly`,
  `ConvexAnalysis.ConvergesWithQOrder.mono` (order `p` implies order `p' ∈ (0, p]`).
* `ConvexAnalysis.ConvergesQSuperlinearly.convergesRSuperlinearly`,
  `ConvexAnalysis.ConvergesQQuadratically.convergesRQuadratically` (the first step of the proof of
  [Ortega–Rheinboldt, 9.3.2][OrtegaRheinboldt1970] for `p = 2`),
  `ConvexAnalysis.ConvergesRQuadratically.convergesRSuperlinearly`,
  `ConvexAnalysis.ConvergesRSuperlinearly.convergesRLinearly`.
* `ConvexAnalysis.ConvergesQSuperlinearly.isEquivalent_norm_sub`,
  `ConvexAnalysis.ConvergesQSuperlinearly.tendsto_norm_sub_div`: along a Q-superlinear sequence
  the steps and the errors are asymptotically equal, `‖x (k + 1) - x k‖ / ‖x k - x⋆‖ → 1`
  (a lemma of [Dennis–Moré][DennisMore1974]).
* Norm independence: the R-rates are preserved by every continuous linear map
  (`ConvexAnalysis.ConvergesRLinearly.map`, …), Q-superlinear convergence and the Q-orders by
  continuous linear equivalences (`ConvexAnalysis.ConvergesQSuperlinearly.map_equiv`, …), as in
  [Ortega–Rheinboldt, 9.1.6 and 9.2.2][OrtegaRheinboldt1970]; on a finite-dimensional space
  every two norms are related by such an equivalence. The factor of Q-linear convergence depends
  on the norm: `ConvexAnalysis.exists_convergesQLinearly_not_convergesQLinearly_map`.

## Implementation notes

* The predicates are bounds, not exact rates: `ConvergesQLinearly q x x⋆` says that the
  Q-factor `Q₁ = limsup ‖x (k + 1) - x⋆‖ / ‖x k - x⋆‖` of Ortega–Rheinboldt is at most `q` (it
  follows from `Q₁ < q` and implies `Q₁ ≤ q`), and it includes superlinear convergence, whereas
  Ortega–Rheinboldt call a sequence Q-linear if `0 < Q₁ < 1`. Likewise `ConvergesWithQOrder p`
  is `Q_p < ∞` (Q-order at least `p`, [Ortega–Rheinboldt, 9.1.8][OrtegaRheinboldt1970]),
  `ConvergesRLinearly q` is `R₁ ≤ q`, `ConvergesRSuperlinearly` is `R₁ = 0` and
  `ConvergesRQuadratically` is `R₂ < 1`. These are the forms in which convergence theorems
  state rates. The factors `Q_p`, `R_p` themselves are not defined.
* `ConvergesQSuperlinearly` is the form `(fun k ↦ x (k + 1) - x⋆) =o[atTop] fun k ↦ x k - x⋆`
  that the library uses throughout (DESIGN.md), so the superlinear theorems of the library are
  statements in this vocabulary by definition. It agrees with Ortega–Rheinboldt's `Q₁ = 0`,
  including their conventions for errors that vanish.
* `ConvergesRSuperlinearly` is Ortega–Rheinboldt's root form `R₁ = 0`, written as a bound by
  `C q ^ k` for every `q > 0`, which is the form proofs produce and use. Nocedal–Wright
  [NW, Appendix A.2][NW] define the R-rates by domination of the errors by a Q-linear,
  Q-superlinear or Q-quadratic sequence of reals; their forms imply ours
  (`ConvexAnalysis.ConvergesQLinearly.convergesRLinearly`,
  `ConvexAnalysis.ConvergesQSuperlinearly.convergesRSuperlinearly`,
  `ConvexAnalysis.ConvergesQQuadratically.convergesRQuadratically` with the `of_norm_le_mul`
  lemmas), and for R-linear and R-quadratic convergence the converse holds since `C q ^ k` and
  `C q ^ 2 ^ k` are themselves Q-linear and Q-quadratic. For R-superlinear convergence the
  converse also holds (a dominating Q-superlinear sequence can be built from
  `sup_{j ≥ k} ‖x j - x⋆‖ ^ (1 / j)`), but it is not formalized.
* No predicate asserts a lower bound on the rate, and none fixes the constant `C`; theorems with
  explicit constants keep their own statements, and the bridges of `ConvergenceRateBridges.lean`
  derive the qualitative rates from them.
* `ConvergesWithQOrder` and `ConvergesQQuadratically` contain `x k → x⋆` because the bound
  `‖x (k + 1) - x⋆‖ ≤ C ‖x k - x⋆‖ ^ p` alone does not imply it; the other predicates imply it.
* Mathlib (master, 2026-12-05) has no notion of a rate of convergence of a sequence (searched for
  rate of convergence, Q-linear, superlinear, quadratic convergence, order of convergence), and no
  open Mathlib PR proposes one. optlib has none. ReasBook's formalization of
  [Sun–Yuan, Section 1.5][SunYuan2006] (branch `book/sun-yuan-optimization-theory-methods-v4.30.0`)
  defines Q-orders by limits of error quotients and the R-factors by `limsup`, with
  characterizations by majorant sequences; its definitions differ from these, and nothing is
  adapted from it.

## References

* [J. M. Ortega, W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*][OrtegaRheinboldt1970], Academic Press, 1970, Chapter 9.
* [J. E. Dennis, J. J. Moré, *A characterization of superlinear convergence and its application
  to quasi-Newton methods*][DennisMore1974], Math. Comp. 28 (1974), 549–560.
* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006,
  Appendix A.2 ("Rates of Convergence").

## Tags

rate of convergence, Q-linear, Q-superlinear, Q-quadratic, Q-order, R-linear, R-superlinear,
R-quadratic, Ortega–Rheinboldt
-/

@[expose] public section

open Set Filter Topology Asymptotics

namespace ConvexAnalysis

section Defs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Q-linear convergence with factor `q`**: `q < 1` and eventually
`‖x (k + 1) - x⋆‖ ≤ q ‖x k - x⋆‖`. This bounds Ortega–Rheinboldt's Q-factor `Q₁` by `q`
([Ortega–Rheinboldt, Section 9.1][OrtegaRheinboldt1970]); it includes superlinear convergence. -/
def ConvergesQLinearly (q : ℝ) (x : ℕ → E) (xs : E) : Prop :=
  q < 1 ∧ ∀ᶠ k in atTop, ‖x (k + 1) - xs‖ ≤ q * ‖x k - xs‖

/-- **Q-superlinear convergence**: `x (k + 1) - x⋆ = o(x k - x⋆)`, Ortega–Rheinboldt's
`Q₁ = 0` ([Ortega–Rheinboldt, Section 9.1][OrtegaRheinboldt1970]). -/
def ConvergesQSuperlinearly (x : ℕ → E) (xs : E) : Prop :=
  (fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs

/-- **Convergence with Q-order (at least) `p`**: `x k → x⋆` and eventually
`‖x (k + 1) - x⋆‖ ≤ C ‖x k - x⋆‖ ^ p` for some `C`, Ortega–Rheinboldt's `Q_p < ∞`
([Ortega–Rheinboldt, 9.1.1 and 9.1.8][OrtegaRheinboldt1970]). -/
def ConvergesWithQOrder (p : ℝ) (x : ℕ → E) (xs : E) : Prop :=
  Tendsto x atTop (𝓝 xs) ∧ ∃ C, ∀ᶠ k in atTop, ‖x (k + 1) - xs‖ ≤ C * ‖x k - xs‖ ^ p

/-- **Q-quadratic convergence**: `x k → x⋆` and eventually `‖x (k + 1) - x⋆‖ ≤ C ‖x k - x⋆‖ ^ 2`
for some `C`; `ConvergesWithQOrder 2` with a natural power
(`ConvexAnalysis.convergesQQuadratically_iff_convergesWithQOrder_two`). -/
def ConvergesQQuadratically (x : ℕ → E) (xs : E) : Prop :=
  Tendsto x atTop (𝓝 xs) ∧ ∃ C, ∀ᶠ k in atTop, ‖x (k + 1) - xs‖ ≤ C * ‖x k - xs‖ ^ 2

/-- **R-linear convergence with factor `q`**: `q < 1` and eventually `‖x k - x⋆‖ ≤ C q ^ k` for
some `C`. This bounds Ortega–Rheinboldt's R-factor `R₁ = limsup ‖x k - x⋆‖ ^ (1 / k)` by `q`
([Ortega–Rheinboldt, Section 9.2][OrtegaRheinboldt1970]). -/
def ConvergesRLinearly (q : ℝ) (x : ℕ → E) (xs : E) : Prop :=
  q < 1 ∧ ∃ C, ∀ᶠ k in atTop, ‖x k - xs‖ ≤ C * q ^ k

/-- **R-superlinear convergence**: for every `q > 0`, eventually `‖x k - x⋆‖ ≤ C q ^ k` for some
`C`; Ortega–Rheinboldt's `R₁ = 0` ([Ortega–Rheinboldt, Section 9.2][OrtegaRheinboldt1970]). -/
def ConvergesRSuperlinearly (x : ℕ → E) (xs : E) : Prop :=
  ∀ q > 0, ∃ C, ∀ᶠ k in atTop, ‖x k - xs‖ ≤ C * q ^ k

/-- **R-quadratic convergence**: eventually `‖x k - x⋆‖ ≤ C q ^ 2 ^ k` for some `q ∈ [0, 1)` and
`C`; Ortega–Rheinboldt's `R₂ = limsup ‖x k - x⋆‖ ^ (1 / 2 ^ k) < 1`
([Ortega–Rheinboldt, Section 9.2][OrtegaRheinboldt1970]). -/
def ConvergesRQuadratically (x : ℕ → E) (xs : E) : Prop :=
  ∃ q ∈ Ico (0 : ℝ) 1, ∃ C, ∀ᶠ k in atTop, ‖x k - xs‖ ≤ C * q ^ 2 ^ k

end Defs

section Basic

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {x : ℕ → E} {xs : E} {y : ℕ → F} {ys : F} {q q' p p' : ℝ}

/-! ### R-linear convergence -/

/-- An R-linear bound with a negative factor forces the errors to vanish eventually, so it holds
with the factor `max q 0`. -/
theorem ConvergesRLinearly.max_zero (h : ConvergesRLinearly q x xs) :
    ConvergesRLinearly (max q 0) x xs := by
  obtain ⟨hq1, C, hC⟩ := h
  refine ⟨max_lt hq1 one_pos, ?_⟩
  rcases le_or_gt 0 q with hq0 | hq0
  · exact ⟨C, by simpa [max_eq_left hq0] using hC⟩
  refine ⟨0, ?_⟩
  filter_upwards [hC, (tendsto_add_atTop_nat 1).eventually hC] with k h0 h1
  have hb0 : 0 ≤ C * q ^ k := (norm_nonneg _).trans h0
  have hb1 : 0 ≤ C * q ^ (k + 1) := (norm_nonneg _).trans h1
  have hb : C * q ^ (k + 1) = q * (C * q ^ k) := by ring
  have hz : C * q ^ k = 0 := by
    rw [hb] at hb1
    nlinarith
  simpa [hz] using h0

/-- R-linear convergence implies convergence. -/
theorem ConvergesRLinearly.tendsto (h : ConvergesRLinearly q x xs) : Tendsto x atTop (𝓝 xs) := by
  obtain ⟨hq1, C, hC⟩ := h.max_zero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) hC ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right q 0) hq1).const_mul C

/-- An R-linear bound with a nonnegative factor `q` gives a bound by `C q' ^ k` for every
`q' ≥ q`, also for `q' ≥ 1`. -/
theorem ConvergesRLinearly.exists_le_mul_pow (h : ConvergesRLinearly q x xs) (hq : 0 ≤ q)
    (hqq' : q ≤ q') : ∃ C, ∀ᶠ k in atTop, ‖x k - xs‖ ≤ C * q' ^ k := by
  obtain ⟨-, C, hC⟩ := h
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC] with k hk
  calc ‖x k - xs‖ ≤ C * q ^ k := hk
    _ ≤ max C 0 * q ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * q' ^ k := by gcongr

/-- A smaller nonnegative factor gives a larger one. -/
theorem ConvergesRLinearly.mono (h : ConvergesRLinearly q x xs) (hq : 0 ≤ q) (hqq' : q ≤ q')
    (hq' : q' < 1) : ConvergesRLinearly q' x xs :=
  ⟨hq', h.exists_le_mul_pow hq hqq'⟩

/-- **R-linear convergence passes to dominated errors**: if eventually
`‖y k - y⋆‖ ≤ K ‖x k - x⋆‖`, then `y` converges R-linearly with the factor of `x`. -/
theorem ConvergesRLinearly.of_norm_le_mul (h : ConvergesRLinearly q x xs) {K : ℝ}
    (hle : ∀ᶠ k in atTop, ‖y k - ys‖ ≤ K * ‖x k - xs‖) : ConvergesRLinearly q y ys := by
  obtain ⟨hq1, C, hC⟩ := h.max_zero
  refine ⟨h.1, ?_⟩
  rcases le_or_gt 0 q with hq0 | hq0
  · refine ⟨max K 0 * C, ?_⟩
    filter_upwards [hC, hle] with k hk hk'
    rw [max_eq_left hq0] at hk
    calc ‖y k - ys‖ ≤ K * ‖x k - xs‖ := hk'
      _ ≤ max K 0 * ‖x k - xs‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max K 0 * (C * q ^ k) := mul_le_mul_of_nonneg_left hk (le_max_right _ _)
      _ = max K 0 * C * q ^ k := by ring
  · refine ⟨0, ?_⟩
    filter_upwards [hC, hle, eventually_gt_atTop 0] with k hk hk' hk0
    rw [max_eq_right hq0.le, zero_pow hk0.ne', mul_zero] at hk
    have : ‖x k - xs‖ = 0 := le_antisymm hk (norm_nonneg _)
    rw [this, mul_zero] at hk'
    simpa using hk'

/-! ### Q-linear convergence -/

/-- **Q-linear convergence implies R-linear convergence with the same factor**, the predicate
form of [Ortega–Rheinboldt, 9.3.1][OrtegaRheinboldt1970], `R₁ ≤ Q₁` in every norm. -/
theorem ConvergesQLinearly.convergesRLinearly (h : ConvergesQLinearly q x xs) :
    ConvergesRLinearly q x xs := by
  obtain ⟨hq1, h⟩ := h
  refine ⟨hq1, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  rcases le_or_gt q 0 with hq0 | hq0
  · refine ⟨0, eventually_atTop.2 ⟨K + 1, fun k hk ↦ ?_⟩⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 := hK (K + j) (Nat.le_add_right K j)
    rw [show K + j + 1 = K + 1 + j by ring] at h1
    have : q * ‖x (K + j) - xs‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq0 (norm_nonneg _)
    simpa using h1.trans this
  · refine ⟨‖x K - xs‖ / q ^ K, eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hg : ‖x (K + n) - xs‖ ≤ q ^ n * ‖x (K + 0) - xs‖ :=
      le_geom (u := fun n ↦ ‖x (K + n) - xs‖) hq0.le n fun j _ ↦ by
        simpa [add_assoc] using hK (K + j) (Nat.le_add_right K j)
    calc ‖x (K + n) - xs‖ ≤ q ^ n * ‖x K - xs‖ := by simpa using hg
      _ = ‖x K - xs‖ / q ^ K * q ^ (K + n) := by
        rw [pow_add]
        field_simp

/-- Q-linear convergence implies convergence. -/
theorem ConvergesQLinearly.tendsto (h : ConvergesQLinearly q x xs) : Tendsto x atTop (𝓝 xs) :=
  h.convergesRLinearly.tendsto

/-- A smaller factor gives a larger one. -/
theorem ConvergesQLinearly.mono (h : ConvergesQLinearly q x xs) (hqq' : q ≤ q') (hq' : q' < 1) :
    ConvergesQLinearly q' x xs :=
  ⟨hq', h.2.mono fun _ hk ↦ hk.trans (mul_le_mul_of_nonneg_right hqq' (norm_nonneg _))⟩

/-! ### Q-superlinear convergence -/

/-- Q-superlinear convergence implies Q-linear convergence with every factor `q ∈ (0, 1)`. -/
theorem ConvergesQSuperlinearly.convergesQLinearly (h : ConvergesQSuperlinearly x xs)
    (hq : 0 < q) (hq1 : q < 1) : ConvergesQLinearly q x xs :=
  ⟨hq1, h.def hq⟩

/-- **Q-superlinear convergence is Q-linear convergence with every factor `q ∈ (0, 1)`**,
Ortega–Rheinboldt's `Q₁ = 0`. -/
theorem convergesQSuperlinearly_iff_forall_convergesQLinearly :
    ConvergesQSuperlinearly x xs ↔ ∀ q, 0 < q → q < 1 → ConvergesQLinearly q x xs := by
  refine ⟨fun h q hq hq1 ↦ h.convergesQLinearly hq hq1, fun h ↦ ?_⟩
  refine isLittleO_iff.2 fun c hc ↦ ?_
  rcases lt_or_ge c 1 with hc1 | hc1
  · exact (h c hc hc1).2
  · exact (h (1 / 2) (by norm_num) (by norm_num)).2.mono fun k hk ↦
      hk.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Q-superlinear convergence implies convergence. -/
theorem ConvergesQSuperlinearly.tendsto (h : ConvergesQSuperlinearly x xs) :
    Tendsto x atTop (𝓝 xs) :=
  (h.convergesQLinearly (q := 1 / 2) (by norm_num) (by norm_num)).tendsto

/-! ### R-superlinear convergence -/

/-- R-superlinear convergence implies R-linear convergence with every factor `q ∈ (0, 1)`. -/
theorem ConvergesRSuperlinearly.convergesRLinearly (h : ConvergesRSuperlinearly x xs)
    (hq : 0 < q) (hq1 : q < 1) : ConvergesRLinearly q x xs :=
  ⟨hq1, h q hq⟩

/-- R-superlinear convergence implies convergence. -/
theorem ConvergesRSuperlinearly.tendsto (h : ConvergesRSuperlinearly x xs) :
    Tendsto x atTop (𝓝 xs) :=
  (h.convergesRLinearly (q := 1 / 2) (by norm_num) (by norm_num)).tendsto

/-- **R-superlinear convergence passes to dominated errors**: if eventually
`‖y k - y⋆‖ ≤ K ‖x k - x⋆‖`, then `y` converges R-superlinearly if `x` does. With `x` a
Q-superlinear sequence of reals this is Nocedal–Wright's definition of R-superlinear
convergence. -/
theorem ConvergesRSuperlinearly.of_norm_le_mul (h : ConvergesRSuperlinearly x xs) {K : ℝ}
    (hle : ∀ᶠ k in atTop, ‖y k - ys‖ ≤ K * ‖x k - xs‖) : ConvergesRSuperlinearly y ys := by
  intro q hq
  rcases lt_or_ge q 1 with hq1 | hq1
  · exact ((h.convergesRLinearly hq hq1).of_norm_le_mul hle).2
  · exact ((h.convergesRLinearly (q := 1 / 2) (by norm_num) (by norm_num)).of_norm_le_mul
      hle).exists_le_mul_pow (by norm_num) (by linarith)

/-- Q-superlinear convergence implies R-superlinear convergence. -/
theorem ConvergesQSuperlinearly.convergesRSuperlinearly (h : ConvergesQSuperlinearly x xs) :
    ConvergesRSuperlinearly x xs := by
  intro q hq
  rcases lt_or_ge q 1 with hq1 | hq1
  · exact (h.convergesQLinearly hq hq1).convergesRLinearly.2
  · exact (h.convergesQLinearly (q := 1 / 2) (by norm_num)
      (by norm_num)).convergesRLinearly.exists_le_mul_pow (by norm_num) (by linarith)

/-! ### Q-orders -/

/-- Convergence with a Q-order implies convergence. -/
theorem ConvergesWithQOrder.tendsto (h : ConvergesWithQOrder p x xs) : Tendsto x atTop (𝓝 xs) :=
  h.1

/-- **A Q-order `p` gives every Q-order `p' ∈ (0, p]`**: eventually `‖x k - x⋆‖ ≤ 1`, so
`‖x k - x⋆‖ ^ p ≤ ‖x k - x⋆‖ ^ p'`. -/
theorem ConvergesWithQOrder.mono (h : ConvergesWithQOrder p x xs) (hp' : 0 < p')
    (hpp' : p' ≤ p) : ConvergesWithQOrder p' x xs := by
  obtain ⟨hlim, C, hC⟩ := h
  refine ⟨hlim, max C 0, ?_⟩
  have h1 : ∀ᶠ k in atTop, ‖x k - xs‖ ≤ 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (ge_mem_nhds one_pos)
  filter_upwards [hC, h1] with k hk hk1
  calc ‖x (k + 1) - xs‖ ≤ C * ‖x k - xs‖ ^ p := hk
    _ ≤ max C 0 * ‖x k - xs‖ ^ p :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ‖x k - xs‖ ^ p' :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hk1 hp'.le
        hpp') (le_max_right _ _)

/-- **A Q-order `p > 1` implies Q-superlinear convergence**: `C ‖x k - x⋆‖ ^ (p - 1) → 0`. -/
theorem ConvergesWithQOrder.convergesQSuperlinearly (h : ConvergesWithQOrder p x xs)
    (hp : 1 < p) : ConvergesQSuperlinearly x xs := by
  obtain ⟨hlim, C, hC⟩ := h
  have he := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hpow : Tendsto (fun k ↦ C * ‖x k - xs‖ ^ (p - 1)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (by linarith))).tendsto.comp
      he).const_mul C
    simpa [Function.comp_def, Real.zero_rpow (by linarith : p - 1 ≠ 0)] using this
  refine isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [hC, hpow.eventually (ge_mem_nhds hc)] with k hk hk'
  calc ‖x (k + 1) - xs‖ ≤ C * ‖x k - xs‖ ^ p := hk
    _ = C * ‖x k - xs‖ ^ (p - 1) * ‖x k - xs‖ := by
      rw [mul_assoc, ← Real.rpow_add_one' (norm_nonneg _) (by linarith)]
      ring_nf
    _ ≤ c * ‖x k - xs‖ := mul_le_mul_of_nonneg_right hk' (norm_nonneg _)

/-- Q-quadratic convergence is convergence with Q-order `2`. -/
theorem convergesQQuadratically_iff_convergesWithQOrder_two :
    ConvergesQQuadratically x xs ↔ ConvergesWithQOrder 2 x xs := by
  simp only [ConvergesQQuadratically, ConvergesWithQOrder, Real.rpow_two]

/-- Q-quadratic convergence implies convergence. -/
theorem ConvergesQQuadratically.tendsto (h : ConvergesQQuadratically x xs) :
    Tendsto x atTop (𝓝 xs) :=
  h.1

/-- **Q-quadratic convergence implies Q-superlinear convergence.** -/
theorem ConvergesQQuadratically.convergesQSuperlinearly (h : ConvergesQQuadratically x xs) :
    ConvergesQSuperlinearly x xs :=
  (convergesQQuadratically_iff_convergesWithQOrder_two.1 h).convergesQSuperlinearly one_lt_two

/-! ### R-quadratic convergence -/

/-- **The squares of a sequence converging to `0` converge Q-superlinearly**: the comparison
sequence `q ^ 2 ^ k` of R-quadratic convergence is Q-superlinear for `|q| < 1`. -/
theorem convergesQSuperlinearly_pow_two_pow {q : ℝ} (hq : |q| < 1) :
    ConvergesQSuperlinearly (fun k ↦ q ^ 2 ^ k) 0 := by
  have hlim : Tendsto (fun k : ℕ ↦ q ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine isLittleO_iff.2 fun c hc ↦ ?_
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (ge_mem_nhds hc)]
    with k hk
  simp only [sub_zero] at hk ⊢
  rw [pow_succ, pow_mul, sq, norm_mul]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

/-- **R-quadratic convergence implies R-superlinear convergence.** -/
theorem ConvergesRQuadratically.convergesRSuperlinearly (h : ConvergesRQuadratically x xs) :
    ConvergesRSuperlinearly x xs := by
  obtain ⟨q, ⟨hq0, hq1⟩, C, hC⟩ := h
  refine (convergesQSuperlinearly_pow_two_pow (q := q) (by rwa [abs_of_nonneg hq0])
    ).convergesRSuperlinearly.of_norm_le_mul (K := C) ?_
  filter_upwards [hC] with k hk
  rwa [sub_zero, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 _)]

/-- R-quadratic convergence implies convergence. -/
theorem ConvergesRQuadratically.tendsto (h : ConvergesRQuadratically x xs) :
    Tendsto x atTop (𝓝 xs) :=
  h.convergesRSuperlinearly.tendsto

/-- **R-quadratic convergence passes to dominated errors.** -/
theorem ConvergesRQuadratically.of_norm_le_mul (h : ConvergesRQuadratically x xs) {K : ℝ}
    (hle : ∀ᶠ k in atTop, ‖y k - ys‖ ≤ K * ‖x k - xs‖) : ConvergesRQuadratically y ys := by
  obtain ⟨q, hq, C, hC⟩ := h
  refine ⟨q, hq, max K 0 * C, ?_⟩
  filter_upwards [hC, hle] with k hk hk'
  calc ‖y k - ys‖ ≤ K * ‖x k - xs‖ := hk'
    _ ≤ max K 0 * ‖x k - xs‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max K 0 * (C * q ^ 2 ^ k) := mul_le_mul_of_nonneg_left hk (le_max_right _ _)
    _ = max K 0 * C * q ^ 2 ^ k := by ring

/-- **R-quadratic convergence from a bound on a tail**: if `‖x (K + j) - x⋆‖ ≤ C q ^ 2 ^ j` for
all `j` with `q ∈ [0, 1)`, then `x` converges R-quadratically: `q ^ 2 ^ j = q' ^ 2 ^ (K + j)` for
`q' = q ^ (1 / 2 ^ K)`. -/
theorem convergesRQuadratically_of_forall_le {K : ℕ} {C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖x (K + j) - xs‖ ≤ C * q ^ 2 ^ j) : ConvergesRQuadratically x xs := by
  set q' : ℝ := q ^ ((1 : ℝ) / 2 ^ K)
  have hq'0 : 0 ≤ q' := by positivity
  have hq'1 : q' < 1 := Real.rpow_lt_one hq0 hq1 (by positivity)
  refine ⟨q', ⟨hq'0, hq'1⟩, C, eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hexp : (1 / 2 ^ K : ℝ) * ((2 ^ (K + j) : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
  have hqk : q' ^ 2 ^ (K + j) = q ^ 2 ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, hexp, Real.rpow_natCast]
  rw [hqk]
  exact h j

/-- **Q-quadratic convergence implies R-quadratic convergence**, the first step of the proof of
[Ortega–Rheinboldt, 9.3.2][OrtegaRheinboldt1970] for `p = 2`: with `D = max C 1`, the numbers
`a k = D ‖x k - x⋆‖` satisfy `a (k + 1) ≤ a k ^ 2` eventually, so `a (K + j) ≤ (1/2) ^ 2 ^ j` once
`a K ≤ 1/2`. -/
theorem ConvergesQQuadratically.convergesRQuadratically (h : ConvergesQQuadratically x xs) :
    ConvergesRQuadratically x xs := by
  obtain ⟨hlim, C, hC⟩ := h
  set D := max C 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have he := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hsmall : ∀ᶠ k in atTop, D * ‖x k - xs‖ ≤ 1 / 2 := by
    have h' : Tendsto (fun k ↦ D * ‖x k - xs‖) atTop (𝓝 0) := by simpa using he.const_mul D
    exact h'.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hC.and hsmall)
  have hstep : ∀ k ≥ K, D * ‖x (k + 1) - xs‖ ≤ (D * ‖x k - xs‖) ^ 2 := fun k hk ↦ by
    have h1 := (hK k hk).1
    have h2 : C * ‖x k - xs‖ ^ 2 ≤ D * ‖x k - xs‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith : (0 : ℝ) ≤ D)
    nlinarith
  have hj : ∀ j, D * ‖x (K + j) - xs‖ ≤ (1 / 2) ^ 2 ^ j := by
    intro j
    induction j with
    | zero => simpa using (hK K le_rfl).2
    | succ j ih =>
      calc D * ‖x (K + (j + 1)) - xs‖ ≤ (D * ‖x (K + j) - xs‖) ^ 2 := hstep (K + j) (by omega)
        _ ≤ ((1 / 2) ^ 2 ^ j) ^ 2 := by gcongr
        _ = (1 / 2) ^ 2 ^ (j + 1) := by rw [← pow_mul, pow_succ]
  refine convergesRQuadratically_of_forall_le (q := 1 / 2) (K := K) (C := 1) (by norm_num)
    (by norm_num) fun j ↦ ?_
  rw [one_mul]
  exact (le_mul_of_one_le_left (norm_nonneg _) hD1).trans (hj j)

/-! ### Steps and errors -/

/-- **Along a Q-superlinear sequence the steps are asymptotically equal to the errors**,
`‖x (k + 1) - x k‖ ~ ‖x k - x⋆‖` (a lemma of [Dennis–Moré][DennisMore1974]): the difference is at
most `‖x (k + 1) - x⋆‖ = o(‖x k - x⋆‖)`. -/
theorem ConvergesQSuperlinearly.isEquivalent_norm_sub (h : ConvergesQSuperlinearly x xs) :
    (fun k ↦ ‖x (k + 1) - x k‖) ~[atTop] fun k ↦ ‖x k - xs‖ := by
  refine (IsBigO.trans_isLittleO (g := fun k ↦ x (k + 1) - xs) ?_ h).trans_isBigO
    (isBigO_norm_right.2 (isBigO_refl _ _))
  refine IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ ?_)
  rw [one_mul, Pi.sub_apply, Real.norm_eq_abs]
  have e : x (k + 1) - xs = (x (k + 1) - x k) - -(x k - xs) := by abel
  rw [e, ← norm_neg (x k - xs)]
  exact abs_norm_sub_norm_le _ _

/-- **The step–error ratio tends to `1`** along a Q-superlinear sequence with `x k ≠ x⋆`
eventually: `‖x (k + 1) - x k‖ / ‖x k - x⋆‖ → 1` ([Dennis–Moré][DennisMore1974], used
for the necessity part of the Dennis–Moré characterization,
`ConvexAnalysis.dennisMore_of_isLittleO_sub`). -/
theorem ConvergesQSuperlinearly.tendsto_norm_sub_div {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {xs : E} (h : ConvergesQSuperlinearly x xs) (hne : ∀ᶠ k in atTop, x k ≠ xs) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖ / ‖x k - xs‖) atTop (𝓝 1) :=
  (isEquivalent_iff_tendsto_one (hne.mono fun _ hk ↦ norm_ne_zero_iff.2 (sub_ne_zero.2 hk))).1
    h.isEquivalent_norm_sub

/-! ### Comparable errors and norm independence -/

/-- **Q-superlinear convergence passes to comparable errors**: if eventually
`‖x k - x⋆‖ ≤ c ‖y k - y⋆‖` and `‖y k - y⋆‖ ≤ d ‖x k - x⋆‖`, then `y` converges Q-superlinearly
if `x` does. -/
theorem ConvergesQSuperlinearly.of_norm_le_mul (h : ConvergesQSuperlinearly x xs) {c d : ℝ}
    (hxy : ∀ᶠ k in atTop, ‖x k - xs‖ ≤ c * ‖y k - ys‖)
    (hyx : ∀ᶠ k in atTop, ‖y k - ys‖ ≤ d * ‖x k - xs‖) : ConvergesQSuperlinearly y ys := by
  have h1 : (fun k ↦ y (k + 1) - ys) =O[atTop] fun k ↦ x (k + 1) - xs :=
    IsBigO.of_bound d ((tendsto_add_atTop_nat 1).eventually hyx)
  exact h1.trans_isLittleO (h.trans_isBigO (IsBigO.of_bound c hxy))

/-- **A Q-order passes to comparable errors**: if eventually `‖x k - x⋆‖ ≤ c ‖y k - y⋆‖` and
`‖y k - y⋆‖ ≤ d ‖x k - x⋆‖`, then `y` converges with Q-order `p ≥ 0` if `x` does (with another
constant). -/
theorem ConvergesWithQOrder.of_norm_le_mul (h : ConvergesWithQOrder p x xs) (hp : 0 ≤ p)
    {c d : ℝ} (hxy : ∀ᶠ k in atTop, ‖x k - xs‖ ≤ c * ‖y k - ys‖)
    (hyx : ∀ᶠ k in atTop, ‖y k - ys‖ ≤ d * ‖x k - xs‖) : ConvergesWithQOrder p y ys := by
  obtain ⟨hlim, C, hC⟩ := h
  have hd : ∀ᶠ k in atTop, ‖y k - ys‖ ≤ max d 0 * ‖x k - xs‖ := hyx.mono fun k hk ↦
    hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨?_, max d 0 * max C 0 * max c 0 ^ p, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) hd ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul (max d 0)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hd, hC, hxy] with k h1 h2 h3
  have h3' : ‖x k - xs‖ ≤ max c 0 * ‖y k - ys‖ :=
    h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  calc ‖y (k + 1) - ys‖ ≤ max d 0 * ‖x (k + 1) - xs‖ := h1
    _ ≤ max d 0 * (max C 0 * ‖x k - xs‖ ^ p) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity))) (le_max_right _ _)
    _ ≤ max d 0 * (max C 0 * (max c 0 * ‖y k - ys‖) ^ p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) h3' hp) (le_max_right _ _)) (le_max_right _ _)
    _ = max d 0 * max C 0 * max c 0 ^ p * ‖y k - ys‖ ^ p := by
      rw [Real.mul_rpow (le_max_right _ _) (norm_nonneg _)]
      ring

/-- **Q-quadratic convergence passes to comparable errors.** -/
theorem ConvergesQQuadratically.of_norm_le_mul (h : ConvergesQQuadratically x xs) {c d : ℝ}
    (hxy : ∀ᶠ k in atTop, ‖x k - xs‖ ≤ c * ‖y k - ys‖)
    (hyx : ∀ᶠ k in atTop, ‖y k - ys‖ ≤ d * ‖x k - xs‖) : ConvergesQQuadratically y ys :=
  convergesQQuadratically_iff_convergesWithQOrder_two.2
    ((convergesQQuadratically_iff_convergesWithQOrder_two.1 h).of_norm_le_mul zero_le_two hxy hyx)

section Map

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- `‖f a - f b‖ ≤ ‖f‖ ‖a - b‖`, eventually along a sequence. -/
private theorem eventually_norm_map_sub_le (f : E →L[𝕜] F) :
    ∀ᶠ k in atTop, ‖f (x k) - f xs‖ ≤ ‖f‖ * ‖x k - xs‖ :=
  Eventually.of_forall fun k ↦ by
    rw [← map_sub]
    exact f.le_opNorm _

/-- `‖a - b‖ ≤ ‖e⁻¹‖ ‖e a - e b‖`, eventually along a sequence. -/
private theorem eventually_norm_sub_le_map (e : E ≃L[𝕜] F) :
    ∀ᶠ k in atTop, ‖x k - xs‖ ≤ ‖(e.symm : F →L[𝕜] E)‖ * ‖e (x k) - e xs‖ :=
  Eventually.of_forall fun k ↦ by
    have := (e.symm : F →L[𝕜] E).le_opNorm (e (x k) - e xs)
    rwa [ContinuousLinearEquiv.coe_coe, map_sub, e.symm_apply_apply, e.symm_apply_apply] at this

/-- **R-linear convergence is preserved by continuous linear maps**, with the same factor; in
particular it does not depend on the norm of a finite-dimensional space
([Ortega–Rheinboldt, 9.2.2][OrtegaRheinboldt1970]). -/
theorem ConvergesRLinearly.map (h : ConvergesRLinearly q x xs) (f : E →L[𝕜] F) :
    ConvergesRLinearly q (fun k ↦ f (x k)) (f xs) :=
  h.of_norm_le_mul (eventually_norm_map_sub_le f)

/-- **R-superlinear convergence is preserved by continuous linear maps.** -/
theorem ConvergesRSuperlinearly.map (h : ConvergesRSuperlinearly x xs) (f : E →L[𝕜] F) :
    ConvergesRSuperlinearly (fun k ↦ f (x k)) (f xs) :=
  h.of_norm_le_mul (eventually_norm_map_sub_le f)

/-- **R-quadratic convergence is preserved by continuous linear maps.** -/
theorem ConvergesRQuadratically.map (h : ConvergesRQuadratically x xs) (f : E →L[𝕜] F) :
    ConvergesRQuadratically (fun k ↦ f (x k)) (f xs) :=
  h.of_norm_le_mul (eventually_norm_map_sub_le f)

/-- **Q-superlinear convergence is preserved by continuous linear equivalences**; in particular
it does not depend on the norm of a finite-dimensional space
([Ortega–Rheinboldt, 9.1.6][OrtegaRheinboldt1970]). -/
theorem ConvergesQSuperlinearly.map_equiv (h : ConvergesQSuperlinearly x xs) (e : E ≃L[𝕜] F) :
    ConvergesQSuperlinearly (fun k ↦ e (x k)) (e xs) :=
  h.of_norm_le_mul (eventually_norm_sub_le_map e) (eventually_norm_map_sub_le (e : E →L[𝕜] F))

/-- **Q-orders are preserved by continuous linear equivalences**
([Ortega–Rheinboldt, 9.1.6][OrtegaRheinboldt1970]). -/
theorem ConvergesWithQOrder.map_equiv (h : ConvergesWithQOrder p x xs) (hp : 0 ≤ p)
    (e : E ≃L[𝕜] F) : ConvergesWithQOrder p (fun k ↦ e (x k)) (e xs) :=
  h.of_norm_le_mul hp (eventually_norm_sub_le_map e) (eventually_norm_map_sub_le (e : E →L[𝕜] F))

/-- **Q-quadratic convergence is preserved by continuous linear equivalences.** -/
theorem ConvergesQQuadratically.map_equiv (h : ConvergesQQuadratically x xs) (e : E ≃L[𝕜] F) :
    ConvergesQQuadratically (fun k ↦ e (x k)) (e xs) :=
  h.of_norm_le_mul (eventually_norm_sub_le_map e) (eventually_norm_map_sub_le (e : E →L[𝕜] F))

end Map

end Basic

/-! ### Counterexamples -/

/-- **R-linear convergence does not imply Q-linear convergence**: `x k = 2⁻ᵏ` for even `k` and
`x k = 4⁻ᵏ` for odd `k` converges R-linearly to `0` with factor `1/2`, but
`x (k + 1) / x k = 2 ^ (k - 1)` for odd `k`, so it converges Q-linearly with no factor. -/
theorem exists_convergesRLinearly_not_convergesQLinearly :
    ∃ x : ℕ → ℝ, ConvergesRLinearly (1 / 2) x 0 ∧ ∀ q, ¬ConvergesQLinearly q x 0 := by
  refine ⟨fun k ↦ if Even k then (1 / 2) ^ k else (1 / 4) ^ k,
    ⟨by norm_num, 1, Eventually.of_forall fun k ↦ ?_⟩, fun q hq ↦ ?_⟩
  · dsimp only
    split_ifs
    · simp
    · rw [sub_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  obtain ⟨hq1, h⟩ := hq
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  have hk := hK (2 * K + 1) (by omega)
  have hodd : ¬Even (2 * K + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one K)
  have heven : Even (2 * K + 1 + 1) := ⟨K + 1, by ring⟩
  simp only [hodd, heven, ↓reduceIte, sub_zero, Real.norm_eq_abs] at hk
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hk
  have e1 : ((1 : ℝ) / 2) ^ (2 * K + 1 + 1) = (1 / 4) ^ (K + 1) := by
    rw [show 2 * K + 1 + 1 = 2 * (K + 1) by ring, pow_mul]
    norm_num
  have e2 : ((1 : ℝ) / 4) ^ (2 * K + 1) = (1 / 4) ^ (K + 1) * (1 / 4) ^ K := by
    rw [← pow_add]
    ring_nf
  rw [e1, e2] at hk
  have ha : (0 : ℝ) < (1 / 4) ^ (K + 1) := by positivity
  have hb0 : (0 : ℝ) < (1 / 4) ^ K := by positivity
  have hb1 : ((1 : ℝ) / 4) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rcases le_or_gt q 0 with hq0 | hq0
  · nlinarith [mul_pos ha hb0]
  · nlinarith [mul_le_mul_of_nonneg_left hb1 (mul_pos hq0 ha).le]

/-- **The factor of Q-linear convergence depends on the norm** (compare
[Ortega–Rheinboldt, E 9.1-2][OrtegaRheinboldt1970]): in `ℝ × ℝ` with the maximum norm, the
sequence `x k = 2⁻ᵏ (1, 0)` for even `k`, `2⁻ᵏ (1, 1)` for odd `k` converges Q-linearly to `0`
with factor `1/2`, while its image under the linear isomorphism `(a, b) ↦ (a, 4 b)` (equivalently,
`x` in the norm `‖(a, b)‖' = max |a| (4 |b|)`) converges Q-linearly with no factor: at even `k`
the error doubles. -/
theorem exists_convergesQLinearly_not_convergesQLinearly_map :
    ∃ (x : ℕ → ℝ × ℝ) (e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ),
      ConvergesQLinearly (1 / 2) x 0 ∧ ∀ q, ¬ConvergesQLinearly q (fun k ↦ e (x k)) (e 0) := by
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 4 four_ne_zero))
  set x : ℕ → ℝ × ℝ := fun k ↦ ((1 / 2) ^ k, if Even k then 0 else (1 / 2) ^ k)
  have hx : ∀ k, ‖x k - 0‖ = (1 / 2) ^ k := fun k ↦ by
    simp only [x, sub_zero, Prod.norm_def, Real.norm_eq_abs]
    split_ifs <;> simp
  have hex : ∀ k, ‖e (x k) - e 0‖ = if Even k then (1 / 2) ^ k else 4 * (1 / 2) ^ k := fun k ↦ by
    simp only [e, x, map_zero, sub_zero, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0,
      Prod.norm_def, Real.norm_eq_abs]
    split_ifs
    · simp
    · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_comm]
      exact max_eq_right (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k])
  refine ⟨x, e, ⟨by norm_num, Eventually.of_forall fun k ↦ ?_⟩, fun q hq ↦ ?_⟩
  · rw [hx, hx, pow_succ]
    linarith
  obtain ⟨hq1, h⟩ := hq
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  have hk := hK (2 * K) (by omega)
  have heven : Even (2 * K) := even_two_mul K
  have hodd : ¬Even (2 * K + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one K)
  simp only [hex, hodd, heven, ↓reduceIte] at hk
  rw [pow_succ] at hk
  have ha : (0 : ℝ) < (1 / 2) ^ (2 * K) := by positivity
  nlinarith

end ConvexAnalysis
