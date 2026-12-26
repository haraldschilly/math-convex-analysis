/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.BregmanProx
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Mirror descent

Mirror descent minimizes `f` over a convex set `C` of a real normed space by mirror steps
(`ConvexAnalysis.IsMirrorStep`): `x (k + 1)` minimizes `t k g k y + B(y, x k)` over `y ∈ C`, where
`g k` is a subgradient of `f` at `x k` in the dual space and `B` the Bregman distance of a function
`w` that is `σ`-strongly convex on `C` for the given norm. This file proves its fundamental
inequality and the `O(1 / √N)` and `O(log N / √N)` rates, for the best value and for the weighted
average of the iterates, and the same for the composite problem `f + h`, where `h` is kept in the
step.

## Main statements

Throughout, `w` is `σ`-strongly convex on `C`, `σ > 0`, `w' (x k)` is its derivative within `C` at
the iterates `x k`, `x 0 ∈ C`, and `u` is **any point of `C`**, not only a minimizer. The conditions
are required only up to the horizon: for the plain method (`h = 0`) at `x 0, …, x N`, for the
composite method at `x 0, …, x (N + 1)`.

* `ConvexAnalysis.IsMirrorStep.mul_le`: the **fundamental inequality** of one step,
  `t (g (x - u) + h x' - h u) ≤ B(u, x) - B(u, x') + t² ‖g‖² / (2 σ)`, for any functional `g` and
  any `t` [Beck, Lemma 9.13][Beck], and its sum `ConvexAnalysis.mirrorDescent_sum_le`, a **regret
  bound**: the `g k` need not be subgradients of one function. For `h = 0` the step after the last
  `g k` is not needed (`ConvexAnalysis.mirrorDescent_sum_mul_le`).
* `ConvexAnalysis.mirrorDescent_bestValue_sub_le`: with subgradients `g k` of `f` on `C`,
  `‖g k‖ ≤ L` and `t k ≥ 0`, not all `0`, the best value among `f (x 0), …, f (x N)` is at most
  `(B(u, x 0) + L² / (2 σ) ∑ t k²) / ∑ t k` above `f u` [Beck, Lemma 9.14][Beck]; the same for `f`
  at the weighted average `∑ t k x k / ∑ t k` if `f` is convex on `C`
  (`ConvexAnalysis.mirrorDescent_centerMass_sub_le`).
* `ConvexAnalysis.mirrorDescent_bestValue_sub_le_of_const`: with the constant steps
  `√(2 Θ σ) / (L √(N + 1))`, `Θ ≥ B(u, x 0)`, the bound is `√(2 Θ) L / (√σ √(N + 1))`
  [Beck, Theorem 9.16][Beck]; for the average and `f` convex on `C`
  `ConvexAnalysis.mirrorDescent_average_sub_le_of_const`. These steps are optimal for the
  general bound (`ConvexAnalysis.two_mul_sqrt_le_add_mul_sum_sq_div`, [Beck, Lemma 9.15][Beck]).
* `ConvexAnalysis.mirrorDescent_bestValue_sub_le_of_dynamic`: steps with
  `√(2 σ) / (L √(k + 1)) ≤ t k` and `t k ‖g k‖ ≤ √(2 σ) / √(k + 1)`, among them both rules of
  [Beck, Theorem 9.18 (b)][Beck], give `L (B(u, x 0) + 1 + log (N + 1)) / (√(2 σ) √(N + 1))`; for
  the average and `f` convex on `C` `ConvexAnalysis.mirrorDescent_centerMass_sub_le_of_dynamic`.
* `ConvexAnalysis.mirrorDescent_tendsto_bestValue`: the best value converges to the infimum of `f`
  on `C` if `∑_{k < N} t k² / ∑_{k < N} t k → 0`, `t k ≥ 0` not all `0` and `‖g k‖ ≤ L`
  [Beck, Theorem 9.18 (a)][Beck].
* **The composite problem `f + h`** (mirror-C, [Beck, Section 9.3][Beck]), for nonincreasing steps
  and `h ≥ m` at the iterates `x 0, …, x (N + 1)`:
  `ConvexAnalysis.mirrorDescent_bestValue_add_sub_le` ([Beck, Lemma 9.25][Beck]), with constant
  steps and `h (x 0) ≤ h (x k)` `ConvexAnalysis.mirrorDescent_bestValue_add_sub_le_of_const`
  ([Beck, Theorem 9.26][Beck]), with the steps `√(2 σ) / (L √(k + 1))`
  `ConvexAnalysis.mirrorDescent_bestValue_add_sub_le_of_dynamic` ([Beck, Theorem 9.27][Beck]).

## Implementation notes

**Runs.** A run is given by its steps, `IsMirrorStep C h w' (t k) (g k) (x k) (x (k + 1))` for
`k < N` or `k ≤ N`, that is by variational inequalities; that they come from minimization problems
is `ConvexAnalysis.isMirrorStep_iff_isMinOn`, and existence of runs is in `BregmanProx.lean`. So the
theorems hold in every normed space, for every set `C` (its convexity is part of strong convexity).
The names with `average` are about the mean of the iterates, those with `centerMass` about the
weighted average.

**The last step.** Bounds on `x 0, …, x N` for the plain method use the steps between these points
and derivatives there: `ConvexAnalysis.mul_le_bregmanDist_add` bounds the term with `g N` by the
lower bound of the Bregman distance alone. In the composite case the step from `x N` to `x (N + 1)`
and the derivative at `x (N + 1)` are assumed as well: `h (x (N + 1))` enters the sum, and the proof
drops the term `B(u, x (N + 1)) ≥ 0`. So the index ranges of the two cases differ by one.

**Comparison with Beck.** Beck assumes `f` closed and convex with a minimizer and `C ⊆ int dom f`.
The bounds here need only the subgradient inequality `f (x k) + g k (y - x k) ≤ f y` for `y ∈ C` at
the iterates; convexity of `f` is needed for the average. `Θ` need only bound `B(u, x 0)` for the
given `u`, so `B(·, x 0)` may be unbounded on `C`. In the composite case Beck's `h ≥ 0` becomes a
lower bound `m` at the iterates, and the start value enters as `h (x 0) - m`; his condition
`h (x 0) = 0` for constant steps becomes `h (x 0) ≤ h (x k)`. The bounds are for
the points `x 0, …, x N` and the step sizes `t 0, …, t N`, also where Beck stops at `N - 1`
(Theorem 9.26).

**Relation to `ProjectedSubgradient.lean`.** For `w = ‖·‖² / 2` a mirror step is a projected
subgradient step (`ConvexAnalysis.isMirrorStep_zero_innerSL_iff`), and the basic bound is the one
there. The theorems of that file are not derived from this one: their proofs are as short as the
translation would be, and they include a strongly convex objective, for which the one-step
inequality has an additional term.

**Not formalized**: that the constant steps of [Beck, Lemma 9.15][Beck] are the only optimal ones;
strongly convex objectives; stochastic subgradients.

**Mathlib** has no mirror descent, and no pull request proposes it (searched on 2026-12-26 for
mirror descent, Bregman, multiplicative weights). **ReasBook** (branch `v4.30.0`) proves
[Beck, Lemmas 9.13–9.15 and 9.25, Theorems 9.16, 9.18, 9.26 and 9.27][Beck] for the best value, for
minimizers as comparison points and in Beck's finite-dimensional setting. Nothing is adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Sections 9.2 and 9.3.

## Tags

mirror descent, Bregman distance, subgradient method, regret, rate of convergence, mirror-C method,
composite optimization
-/

@[expose] public section

open Set Filter Topology Finset

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Step

variable {C : Set E} {h w : E → ℝ} {w' : E → StrongDual ℝ E} {t σ : ℝ} {g : StrongDual ℝ E}
  {u x x' : E}

/-- `t g (x - y) ≤ t² ‖g‖² / (2 σ) + σ / 2 ‖y - x‖²`, by completing the square. -/
private theorem mul_le_sq_div_add (hσ : 0 < σ) (x y : E) :
    t * g (x - y) ≤ t ^ 2 * ‖g‖ ^ 2 / (2 * σ) + σ / 2 * ‖y - x‖ ^ 2 := by
  have h5 : t * g (x - y) ≤ |t| * (‖g‖ * ‖y - x‖) := by
    rw [norm_sub_rev]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (g.le_opNorm _) (abs_nonneg t)
  refine h5.trans ?_
  have h6 : t ^ 2 * ‖g‖ ^ 2 / (2 * σ) + σ / 2 * ‖y - x‖ ^ 2 - |t| * (‖g‖ * ‖y - x‖) =
      (|t| * ‖g‖ - σ * ‖y - x‖) ^ 2 / (2 * σ) := by
    rw [← sq_abs t]
    field_simp
    ring
  have : 0 ≤ (|t| * ‖g‖ - σ * ‖y - x‖) ^ 2 / (2 * σ) := by positivity
  linarith

/-- The **fundamental inequality of mirror descent** [Beck, Lemma 9.13][Beck], in the composite form
of the proof of [Beck, Lemma 9.25][Beck]: let `w` be `σ`-strongly convex on `C`, `σ > 0`, with
derivative `w' x` within `C` at `x ∈ C`, and `x'` a mirror step from `x`. Then
`t (g (x - u) + h x' - h u) ≤ B(u, x) - B(u, x') + t² ‖g‖² / (2 σ)` for every `u ∈ C`. The
functional `g` is arbitrary, and so are the sign of `t` and the function `h`. -/
theorem IsMirrorStep.mul_le (hs : IsMirrorStep C h w' t g x x') (hw : StrongConvexOn C σ w)
    (hσ : 0 < σ) (hx : x ∈ C) (hw' : HasFDerivWithinAt w (w' x) C x) (hu : u ∈ C) :
    t * (g (x - u) + h x' - h u) ≤
      bregmanDist w w' u x - bregmanDist w w' u x' + t ^ 2 * ‖g‖ ^ 2 / (2 * σ) := by
  have h1 := hs.2 u hu
  have h2 := bregmanDist_add_bregmanDist_sub w w' x' x u
  have h3 := StrongConvexOn.le_bregmanDist hw hs.1 hx hw'
  have h4 := mul_le_sq_div_add (g := g) (t := t) hσ x x'
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at h1 h2
  have h7 : g (x - u) = g (x - x') - g (u - x') := by
    rw [← map_sub]
    congr 1
    abel
  rw [h7]
  linarith

/-- **The fundamental inequality without the step**: for `w` `σ`-strongly convex on `C`, `σ > 0`,
with derivative `w' x` within `C` at `x ∈ C`, any functional `g`, any `t` and `u ∈ C`,
`t g (x - u) ≤ B(u, x) + t² ‖g‖² / (2 σ)`. For `h = 0` it replaces the inequality of the last step,
so that step need not be taken. -/
theorem mul_le_bregmanDist_add (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hx : x ∈ C)
    (hw' : HasFDerivWithinAt w (w' x) C x) (hu : u ∈ C) (t : ℝ) (g : StrongDual ℝ E) :
    t * g (x - u) ≤ bregmanDist w w' u x + t ^ 2 * ‖g‖ ^ 2 / (2 * σ) := by
  have h1 := StrongConvexOn.le_bregmanDist hw hu hx hw'
  linarith [mul_le_sq_div_add (g := g) (t := t) hσ x u]

/-- For strongly convex `w`, `B(u, x) ≤ 0` forces `u = x`. -/
private theorem eq_of_bregmanDist_le_zero (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hu : u ∈ C)
    (hx : x ∈ C) (hw' : HasFDerivWithinAt w (w' x) C x) (h : bregmanDist w w' u x ≤ 0) : u = x :=
  (StrongConvexOn.bregmanDist_eq_zero_iff hw hσ hu hx hw').1
    (h.antisymm (ConvexOn.bregmanDist_nonneg (hw.strictConvexOn hσ).convexOn hu hx hw'))

/-- **A step of size `0` returns the same point**, if `w` is strongly convex on `C` and has the
derivatives `w' x` and `w' x'` within `C` at both points. -/
theorem IsMirrorStep.eq_of_zero (hs : IsMirrorStep C h w' 0 g x x') (hw : StrongConvexOn C σ w)
    (hσ : 0 < σ) (hx : x ∈ C) (hwx : HasFDerivWithinAt w (w' x) C x)
    (hwx' : HasFDerivWithinAt w (w' x') C x') : x' = x := by
  have h1 := hs.mul_le hw hσ hx hwx hx
  exact (eq_of_bregmanDist_le_zero hw hσ hx hs.1 hwx' (by simpa using h1)).symm

end Step

section Sum

variable {C : Set E} {f h w : E → ℝ} {w' : E → StrongDual ℝ E} {t : ℕ → ℝ} {σ L m : ℝ}
  {g : ℕ → StrongDual ℝ E} {u : E} {x : ℕ → E} {N : ℕ}

/-- The iterates of mirror descent stay in `C`. -/
theorem mem_of_forall_isMirrorStep (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C h w' (t k) (g k) (x k) (x (k + 1))) : ∀ k ≤ N, x k ∈ C
  | 0, _ => hx0
  | k + 1, hk => (hx k hk).mem

/-- The **regret bound of mirror descent**, the sum of the fundamental inequalities
`ConvexAnalysis.IsMirrorStep.mul_le`: for `N` mirror steps from `x 0 ∈ C` with arbitrary functionals
`g k` and any `u ∈ C`,
`∑_{k < N} t k (g k (x k - u) + h (x (k + 1)) - h u)` is at most
`B(u, x 0) - B(u, x N) + ∑_{k < N} t k² ‖g k‖² / (2 σ)`.
-/
theorem mirrorDescent_sum_le (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C h w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k < N, HasFDerivWithinAt w (w' (x k)) C (x k)) (hu : u ∈ C) :
    ∑ k ∈ range N, t k * (g k (x k - u) + h (x (k + 1)) - h u) ≤
      bregmanDist w w' u (x 0) - bregmanDist w w' u (x N) +
        ∑ k ∈ range N, t k ^ 2 * ‖g k‖ ^ 2 / (2 * σ) := by
  rw [← sum_range_sub' (fun k ↦ bregmanDist w w' u (x k)) N, ← sum_add_distrib]
  refine sum_le_sum fun k hk ↦ ?_
  have hk := mem_range.1 hk
  exact (hx k hk).mul_le hw hσ (mem_of_forall_isMirrorStep hx0 hx k hk.le) (hw' k hk) hu

/-- **The sum of the errors of the composite method**: if the `g k` are subgradients of `f` on `C`
at the iterates and `t k ≥ 0`, `k ≤ N`, then
`∑_{k ≤ N} t k (f (x k) + h (x (k + 1)) - (f u + h u)) ≤ B(u, x 0) + ∑_{k ≤ N} t k² ‖g k‖² / (2 σ)`
for `u ∈ C` (from the proof of [Beck, Lemma 9.25][Beck]). -/
theorem mirrorDescent_sum_add_sub_le (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hx0 : x 0 ∈ C)
    (hx : ∀ k ≤ N, IsMirrorStep C h w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N + 1, HasFDerivWithinAt w (w' (x k)) C (x k)) (ht : ∀ k ≤ N, 0 ≤ t k)
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C) :
    ∑ k ∈ range (N + 1), t k * (f (x k) + h (x (k + 1)) - (f u + h u)) ≤
      bregmanDist w w' u (x 0) + ∑ k ∈ range (N + 1), t k ^ 2 * ‖g k‖ ^ 2 / (2 * σ) := by
  have hx' : ∀ k < N + 1, IsMirrorStep C h w' (t k) (g k) (x k) (x (k + 1)) :=
    fun k hk ↦ hx k (Nat.lt_succ_iff.1 hk)
  have h1 := mirrorDescent_sum_le hw hσ hx0 hx' (fun k hk ↦ hw' k hk.le) hu
  have h2 := ConvexOn.bregmanDist_nonneg (hw.strictConvexOn hσ).convexOn hu
    (mem_of_forall_isMirrorStep hx0 hx' (N + 1) le_rfl) (hw' (N + 1) le_rfl)
  refine le_trans (sum_le_sum fun k hk ↦ ?_) (h1.trans (by linarith))
  have hk := Nat.lt_succ_iff.1 (mem_range.1 hk)
  refine mul_le_mul_of_nonneg_left ?_ (ht k hk)
  have h3 := hg k hk u hu
  rw [← neg_sub, map_neg] at h3
  linarith

/-- **The regret bound of the plain method**: for the points `x 0, …, x N` of `N` mirror steps
without `h`, arbitrary functionals `g 0, …, g N` and any `u ∈ C`,
`∑_{k ≤ N} t k g k (x k - u) ≤ B(u, x 0) + ∑_{k ≤ N} t k² ‖g k‖² / (2 σ)`. The step with `g N` is
not needed, since `ConvexAnalysis.mul_le_bregmanDist_add` bounds the last term. -/
theorem mirrorDescent_sum_mul_le (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C 0 w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (hu : u ∈ C) :
    ∑ k ∈ range (N + 1), t k * g k (x k - u) ≤
      bregmanDist w w' u (x 0) + ∑ k ∈ range (N + 1), t k ^ 2 * ‖g k‖ ^ 2 / (2 * σ) := by
  have h1 := mirrorDescent_sum_le hw hσ hx0 hx (fun k hk ↦ hw' k hk.le) hu
  have h2 := mul_le_bregmanDist_add hw hσ (mem_of_forall_isMirrorStep hx0 hx N le_rfl)
    (hw' N le_rfl) hu (t N) (g N)
  simp only [Pi.zero_apply, add_zero, sub_zero] at h1
  rw [sum_range_succ, sum_range_succ]
  linarith

/-- **The sum of the errors of mirror descent** (from the proof of [Beck, Lemma 9.14][Beck]):
`∑_{k ≤ N} t k (f (x k) - f u) ≤ B(u, x 0) + ∑_{k ≤ N} t k² ‖g k‖² / (2 σ)` for every `u ∈ C`, if
`t k ≥ 0` and the `g k` are subgradients of `f` on `C` at the iterates. -/
theorem mirrorDescent_sum_sub_le (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C 0 w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (ht : ∀ k ≤ N, 0 ≤ t k)
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C) :
    ∑ k ∈ range (N + 1), t k * (f (x k) - f u) ≤
      bregmanDist w w' u (x 0) + ∑ k ∈ range (N + 1), t k ^ 2 * ‖g k‖ ^ 2 / (2 * σ) := by
  refine le_trans (sum_le_sum fun k hk ↦ ?_) (mirrorDescent_sum_mul_le hw hσ hx0 hx hw' hu)
  have hk := Nat.lt_succ_iff.1 (mem_range.1 hk)
  refine mul_le_mul_of_nonneg_left ?_ (ht k hk)
  have h3 := hg k hk u hu
  rw [← neg_sub, map_neg] at h3
  linarith

/-- Bounding the subgradient norms by `L` in the sums above. -/
private theorem sum_sq_mul_div_le (hσ : 0 < σ) (hL : ∀ k ≤ N, ‖g k‖ ≤ L) :
    ∑ k ∈ range (N + 1), t k ^ 2 * ‖g k‖ ^ 2 / (2 * σ) ≤
      L ^ 2 / (2 * σ) * ∑ k ∈ range (N + 1), t k ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hL k (Nat.lt_succ_iff.1 (mem_range.1 hk))) 2
  rw [div_mul_eq_mul_div, mul_comm (L ^ 2)]
  gcongr

/-- **The best value of mirror descent** [Beck, Lemma 9.14][Beck]: for mirror steps
`x 0, …, x N` with subgradients `g k` of `f` on `C`, `‖g k‖ ≤ L`, and `t k ≥ 0`, not all `0`,
the least of `f (x 0), …, f (x N)` satisfies `best - f u ≤ (B(u, x 0) + L² / (2 σ) ∑ t k²) / ∑ t k`
for every `u ∈ C`. [Beck] has a minimizer `u` and a bound of `B(·, x 0)` on `C` in place of
`B(u, x 0)`. -/
theorem mirrorDescent_bestValue_sub_le (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C 0 w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (ht : ∀ k ≤ N, 0 ≤ t k)
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C)
    (hL : ∀ k ≤ N, ‖g k‖ ≤ L) (hpos : 0 < ∑ k ∈ range (N + 1), t k) :
    bestValue f x N - f u ≤
      (bregmanDist w w' u (x 0) + L ^ 2 / (2 * σ) * ∑ k ∈ range (N + 1), t k ^ 2) /
        ∑ k ∈ range (N + 1), t k :=
  bestValue_sub_le_div ht hpos ((mirrorDescent_sum_sub_le hw hσ hx0 hx hw' ht hg hu).trans
    (add_le_add le_rfl (sum_sq_mul_div_le hσ hL)))

/-- **The value at the average of the iterates**: if a weighted sum of errors is at most `R`, then
so is the error at the average, times the sum of the weights. -/
private theorem centerMass_sub_le_div (hf : ConvexOn ℝ C f) {R : ℝ} {y : E}
    (ht : ∀ k ≤ N, 0 ≤ t k) (hxC : ∀ k ≤ N, x k ∈ C) (hpos : 0 < ∑ k ∈ range (N + 1), t k)
    (hR : ∑ k ∈ range (N + 1), t k * (f (x k) - f y) ≤ R) :
    f ((range (N + 1)).centerMass t x) - f y ≤ R / ∑ k ∈ range (N + 1), t k := by
  rw [le_div_iff₀' hpos]
  exact (ConvexOn.sum_mul_sub_le_of_centerMass hf
    (fun k hk ↦ ht k (Nat.lt_succ_iff.1 (mem_range.1 hk))) hpos
    (fun k hk ↦ hxC k (Nat.lt_succ_iff.1 (mem_range.1 hk))) y).trans hR

/-- **The average of the iterates of mirror descent**: for `f` convex on `C`, the bound of
`ConvexAnalysis.mirrorDescent_bestValue_sub_le` holds also for the value of `f` at the weighted
average `∑ t k x k / ∑ t k` of `x 0, …, x N` (`Finset.centerMass`). -/
theorem mirrorDescent_centerMass_sub_le (hf : ConvexOn ℝ C f) (hw : StrongConvexOn C σ w)
    (hσ : 0 < σ) (hx0 : x 0 ∈ C) (hx : ∀ k < N, IsMirrorStep C 0 w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k)) (ht : ∀ k ≤ N, 0 ≤ t k)
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C)
    (hL : ∀ k ≤ N, ‖g k‖ ≤ L) (hpos : 0 < ∑ k ∈ range (N + 1), t k) :
    f ((range (N + 1)).centerMass t x) - f u ≤
      (bregmanDist w w' u (x 0) + L ^ 2 / (2 * σ) * ∑ k ∈ range (N + 1), t k ^ 2) /
        ∑ k ∈ range (N + 1), t k :=
  centerMass_sub_le_div hf ht
    (mem_of_forall_isMirrorStep hx0 hx) hpos
    ((mirrorDescent_sum_sub_le hw hσ hx0 hx hw' ht hg hu).trans
      (add_le_add le_rfl (sum_sq_mul_div_le hσ hL)))

/-- Summation by parts for nonincreasing weights `t k ≥ 0` and `H k ≥ 0`:
`∑_{k ≤ N} t k H k ≤ t 0 H 0 + ∑_{k ≤ N} t k H (k + 1)`. -/
private theorem sum_mul_le_add_sum_mul_succ {H : ℕ → ℝ} (ht : ∀ k ≤ N, 0 ≤ t k)
    (hanti : ∀ k < N, t (k + 1) ≤ t k) (hH : ∀ k ≤ N + 1, 0 ≤ H k) :
    ∑ k ∈ range (N + 1), t k * H k ≤ t 0 * H 0 + ∑ k ∈ range (N + 1), t k * H (k + 1) := by
  rw [sum_range_succ', sum_range_succ (fun k ↦ t k * H (k + 1)), add_comm]
  have h1 : ∑ k ∈ range N, t (k + 1) * H (k + 1) ≤ ∑ k ∈ range N, t k * H (k + 1) :=
    sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hanti k (mem_range.1 hk))
      (hH _ (Nat.succ_le_succ (mem_range.1 hk).le))
  have h2 := mul_nonneg (ht N le_rfl) (hH (N + 1) le_rfl)
  linarith

/-- **The best value of the composite method** (mirror-C) [Beck, Lemma 9.25][Beck]: for mirror steps
with the additional term `h`, subgradients `g k` of `f` on `C` with `‖g k‖ ≤ L`, nonincreasing
`t k ≥ 0`, not all `0`, and `h ≥ m` at `x 0, …, x (N + 1)`, the least value of `f + h` at
`x 0, …, x N` satisfies
`best - (f u + h u) ≤ (B(u, x 0) + t 0 (h (x 0) - m) + L² / (2 σ) ∑ t k²) / ∑ t k` for every
`u ∈ C`. [Beck] has `h ≥ 0` and `m = 0`. -/
theorem mirrorDescent_bestValue_add_sub_le (hw : StrongConvexOn C σ w) (hσ : 0 < σ)
    (hx0 : x 0 ∈ C) (hx : ∀ k ≤ N, IsMirrorStep C h w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N + 1, HasFDerivWithinAt w (w' (x k)) C (x k)) (ht : ∀ k ≤ N, 0 ≤ t k)
    (hanti : ∀ k < N, t (k + 1) ≤ t k)
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C)
    (hL : ∀ k ≤ N, ‖g k‖ ≤ L) (hm : ∀ k ≤ N + 1, m ≤ h (x k))
    (hpos : 0 < ∑ k ∈ range (N + 1), t k) :
    bestValue (fun y ↦ f y + h y) x N - (f u + h u) ≤
      (bregmanDist w w' u (x 0) + t 0 * (h (x 0) - m) +
        L ^ 2 / (2 * σ) * ∑ k ∈ range (N + 1), t k ^ 2) / ∑ k ∈ range (N + 1), t k := by
  refine bestValue_sub_le_div ht hpos ?_
  have h1 := (mirrorDescent_sum_add_sub_le hw hσ hx0 hx hw' ht hg hu).trans
    (add_le_add le_rfl (sum_sq_mul_div_le (t := t) hσ hL))
  have h2 := sum_mul_le_add_sum_mul_succ (H := fun k ↦ h (x k) - m) ht hanti
    fun k hk ↦ sub_nonneg.2 (hm k hk)
  have h3 : ∑ k ∈ range (N + 1), t k * (f (x k) + h (x k) - (f u + h u)) =
      ∑ k ∈ range (N + 1), t k * (f (x k) + h (x (k + 1)) - (f u + h u)) +
        (∑ k ∈ range (N + 1), t k * (h (x k) - m) -
          ∑ k ∈ range (N + 1), t k * (h (x (k + 1)) - m)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h3]
  linarith

end Sum

section Constant

/-! ### Constant steps for a fixed horizon -/

/-- **The best steps for a fixed horizon** [Beck, Lemma 9.15][Beck]: for `α ≥ 0`, `β > 0` and
`∑_{k < n} t k > 0`, `2 √(α β / n) ≤ (α + β ∑_{k < n} t k²) / ∑_{k < n} t k`. The signs of the
single `t k` do not matter. Equality holds for `α > 0` and `t k = √(α / (β n))`
(`ConvexAnalysis.add_mul_sum_sq_div_of_const`). -/
theorem two_mul_sqrt_le_add_mul_sum_sq_div {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) {n : ℕ} {t : ℕ → ℝ}
    (hpos : 0 < ∑ k ∈ range n, t k) :
    2 * √(α * β / n) ≤ (α + β * ∑ k ∈ range n, t k ^ 2) / ∑ k ∈ range n, t k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast pos_of_sum_range_pos hpos
  rw [le_div_iff₀ hpos]
  set S := ∑ k ∈ range n, t k
  have h1 : S ^ 2 / n ≤ ∑ k ∈ range n, t k ^ 2 := by
    rw [div_le_iff₀ hn, mul_comm]
    simpa using sq_sum_le_card_mul_sum_sq (s := range n) (f := t)
  have h2 : 2 * √(α * β / n) * S ≤ α + β * (S ^ 2 / n) := by
    have e : √(α * β / n) = √α * √(β / n) := by rw [mul_div_assoc, Real.sqrt_mul hα]
    have h3 := sq_nonneg (√α - √(β / n) * S)
    have h4 := Real.sq_sqrt hα
    have h5 := Real.sq_sqrt (show 0 ≤ β / n by positivity)
    have e2 : β * (S ^ 2 / n) = β / n * S ^ 2 := by ring
    rw [e, e2]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left h1 hβ.le]

/-- For the constant steps `t = √(α / (β n))`, `α, β, n > 0`, the bound
`(α + β ∑_{k < n} t²) / ∑_{k < n} t` is `2 √(α β / n)` [Beck, Lemma 9.15][Beck]. -/
theorem add_mul_sum_sq_div_of_const {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {n : ℕ} (hn : 0 < n) :
    (α + β * ∑ _k ∈ range n, √(α / (β * n)) ^ 2) / ∑ _k ∈ range n, √(α / (β * n)) =
      2 * √(α * β / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : √(α * β / n) = β * √(α / (β * n)) := by
    rw [show α * β / n = β ^ 2 * (α / (β * n)) by field_simp, Real.sqrt_mul (sq_nonneg β),
      Real.sqrt_sq hβ.le]
  have h2 : 0 < √(α / (β * n)) := Real.sqrt_pos.2 (by positivity)
  have h3 := Real.sq_sqrt (show 0 ≤ α / (β * n) by positivity)
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [h1, div_eq_iff (by positivity)]
  have h4 : β * (n * √(α / (β * n)) ^ 2) = α := by
    rw [h3]
    field_simp
  linear_combination -h4

/-- The bound with the constant steps of [Beck, Theorem 9.16][Beck]. -/
private theorem add_mul_sum_sq_div_le {D Θ L σ : ℝ} (hσ : 0 < σ) (hL : 0 < L) (hΘ : 0 < Θ)
    (hD : D ≤ Θ) (N : ℕ) :
    (D + L ^ 2 / (2 * σ) * ∑ _k ∈ range (N + 1), (√(2 * Θ * σ) / (L * √(N + 1))) ^ 2) /
        ∑ _k ∈ range (N + 1), √(2 * Θ * σ) / (L * √(N + 1)) ≤
      √(2 * Θ) * L / (√σ * √(N + 1)) := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hβ : 0 < L ^ 2 / (2 * σ) := by positivity
  have e1 : √(2 * Θ * σ) / (L * √(N + 1)) = √(Θ / (L ^ 2 / (2 * σ) * ((N + 1 : ℕ) : ℝ))) := by
    rw [show Θ / (L ^ 2 / (2 * σ) * ((N + 1 : ℕ) : ℝ)) = 2 * Θ * σ / (L ^ 2 * (N + 1)) by
      push_cast
      field_simp, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
  have e2 : √(2 * Θ) * L / (√σ * √(N + 1)) = 2 * √(Θ * (L ^ 2 / (2 * σ)) / ((N + 1 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_mul hσ.le, show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq two_pos.le).symm,
      ← Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_sq two_pos.le]
    rw [show (2 : ℝ) ^ 2 * (Θ * (L ^ 2 / (2 * σ)) / ((N + 1 : ℕ) : ℝ)) =
      2 * Θ * L ^ 2 / (σ * (N + 1)) by
        push_cast
        field_simp, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity) (L ^ 2),
      Real.sqrt_sq hL.le]
  rw [e1, e2, ← add_mul_sum_sq_div_of_const hΘ hβ N.succ_pos]
  gcongr

variable {C : Set E} {f h w : E → ℝ} {w' : E → StrongDual ℝ E} {σ L Θ : ℝ}
  {g : ℕ → StrongDual ℝ E} {u : E} {x : ℕ → E} {N : ℕ}

/-- **The `O(1 / √N)` rate of the composite method** (mirror-C) **with constant steps**
[Beck, Theorem 9.26][Beck]: for the steps `√(2 Θ σ) / (L √(N + 1))`, where `Θ ≥ B(u, x 0)`,
`‖g k‖ ≤ L`, `L > 0`, and `h (x 0) ≤ h (x k)` for `k ≤ N + 1`, the least value of `f + h` at
`x 0, …, x N` is at most `√(2 Θ) L / (√σ √(N + 1))` above `f u + h u`, for `u ∈ C`. [Beck] has
`h ≥ 0 = h (x 0)`, and `N` steps. -/
theorem mirrorDescent_bestValue_add_sub_le_of_const (hw : StrongConvexOn C σ w) (hσ : 0 < σ)
    (hx0 : x 0 ∈ C)
    (hx : ∀ k ≤ N, IsMirrorStep C h w' (√(2 * Θ * σ) / (L * √(N + 1))) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N + 1, HasFDerivWithinAt w (w' (x k)) C (x k))
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C) (hL0 : 0 < L)
    (hL : ∀ k ≤ N, ‖g k‖ ≤ L) (hm : ∀ k ≤ N + 1, h (x 0) ≤ h (x k))
    (hΘ : bregmanDist w w' u (x 0) ≤ Θ) :
    bestValue (fun y ↦ f y + h y) x N - (f u + h u) ≤ √(2 * Θ) * L / (√σ * √(N + 1)) := by
  have hB := ConvexOn.bregmanDist_nonneg (hw.strictConvexOn hσ).convexOn hu hx0 (hw' 0 (by omega))
  rcases (hB.trans hΘ).eq_or_lt with h0 | h0
  · -- `Θ = 0` forces `u = x 0`
    have h1 := eq_of_bregmanDist_le_zero hw hσ hu hx0 (hw' 0 (by omega)) (h0 ▸ hΘ)
    have h2 := bestValue_le (f := fun y ↦ f y + h y) (x := x) N.zero_le
    rw [h1]
    exact (sub_nonpos.2 h2).trans (by positivity)
  · have hpos : 0 < ∑ _k ∈ range (N + 1), √(2 * Θ * σ) / (L * √(N + 1)) :=
      sum_pos (fun _ _ ↦ by positivity) nonempty_range_add_one
    refine (mirrorDescent_bestValue_add_sub_le (t := fun _ ↦ √(2 * Θ * σ) / (L * √(N + 1))) hw hσ
      hx0 hx hw' (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl) hg hu hL hm hpos).trans ?_
    simpa using add_mul_sum_sq_div_le hσ hL0 h0 hΘ N

/-- **The `O(1 / √N)` rate of mirror descent with constant steps** [Beck, Theorem 9.16][Beck]: for
the steps `√(2 Θ σ) / (L √(N + 1))`, where `Θ ≥ B(u, x 0)` and `‖g k‖ ≤ L` for `k ≤ N`, the least of
`f (x 0), …, f (x N)` is at most `√(2 Θ) L / (√σ √(N + 1))` above `f u`, for `u ∈ C`. For `L = 0`
the steps are `0` (division by `0`), `x 0` is a minimizer and the bound still holds. [Beck] has a
minimizer `u` and `Θ ≥ B(y, x 0)` for all `y ∈ C`. -/
theorem mirrorDescent_bestValue_sub_le_of_const (hw : StrongConvexOn C σ w) (hσ : 0 < σ)
    (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C 0 w' (√(2 * Θ * σ) / (L * √(N + 1))) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k))
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C)
    (hL : ∀ k ≤ N, ‖g k‖ ≤ L) (hΘ : bregmanDist w w' u (x 0) ≤ Θ) :
    bestValue f x N - f u ≤ √(2 * Θ) * L / (√σ * √(N + 1)) := by
  rcases ((norm_nonneg _).trans (hL 0 N.zero_le)).eq_or_lt with h0 | h0
  · have h1 : g 0 = 0 := norm_le_zero_iff.1 (h0 ▸ hL 0 N.zero_le)
    have h2 := hg 0 N.zero_le u hu
    rw [h1, zero_apply, add_zero] at h2
    rw [← h0, mul_zero, zero_div]
    exact sub_nonpos.2 ((bestValue_le N.zero_le).trans h2)
  have hB := ConvexOn.bregmanDist_nonneg (hw.strictConvexOn hσ).convexOn hu hx0 (hw' 0 N.zero_le)
  rcases (hB.trans hΘ).eq_or_lt with h1 | h1
  · rw [eq_of_bregmanDist_le_zero hw hσ hu hx0 (hw' 0 N.zero_le) (h1 ▸ hΘ)]
    exact (sub_nonpos.2 (bestValue_le N.zero_le)).trans (by positivity)
  · have hpos : 0 < ∑ _k ∈ range (N + 1), √(2 * Θ * σ) / (L * √(N + 1)) :=
      sum_pos (fun _ _ ↦ by positivity) nonempty_range_add_one
    exact (mirrorDescent_bestValue_sub_le (t := fun _ ↦ √(2 * Θ * σ) / (L * √(N + 1))) hw hσ hx0 hx
      hw' (fun _ _ ↦ by positivity) hg hu hL hpos).trans (add_mul_sum_sq_div_le hσ h0 h1 hΘ N)

/-- **The `O(1 / √N)` rate for the average of the iterates**: for `f` convex on `C` and the constant
steps of `ConvexAnalysis.mirrorDescent_bestValue_sub_le_of_const`, the value of `f` at the mean
`(N + 1)⁻¹ ∑_{k ≤ N} x k` satisfies the same bound. For `Θ = 0` or `L = 0` the steps are `0` and the
mean is `x 0`. -/
theorem mirrorDescent_average_sub_le_of_const (hf : ConvexOn ℝ C f) (hw : StrongConvexOn C σ w)
    (hσ : 0 < σ) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C 0 w' (√(2 * Θ * σ) / (L * √(N + 1))) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k))
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C)
    (hL : ∀ k ≤ N, ‖g k‖ ≤ L) (hΘ : bregmanDist w w' u (x 0) ≤ Θ) :
    f ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x k) - f u ≤ √(2 * Θ) * L / (√σ * √(N + 1)) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 N.zero_le)
  have hB := ConvexOn.bregmanDist_nonneg (hw.strictConvexOn hσ).convexOn hu hx0 (hw' 0 N.zero_le)
  have hΘ0 := hB.trans hΘ
  by_cases hτ : √(2 * Θ * σ) / (L * √(N + 1)) = 0
  · -- the run stays at `x 0`
    have hxk : ∀ k ≤ N, x k = x 0 := fun k ↦ by
      induction k with
      | zero => exact fun _ ↦ rfl
      | succ k ih =>
        intro hk
        have hs := hx k hk
        rw [hτ] at hs
        rw [← ih (Nat.le_of_succ_le hk)]
        exact hs.eq_of_zero hw hσ (mem_of_forall_isMirrorStep hx0 hx k (Nat.le_of_succ_le hk))
          (hw' k (Nat.le_of_succ_le hk)) (hw' (k + 1) hk)
    have e : (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x k = x 0 := by
      rw [sum_congr rfl fun k hk ↦ hxk k (Nat.lt_succ_iff.1 (mem_range.1 hk)), sum_const,
        card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ (by positivity), one_smul]
    rw [e]
    refine le_trans (sub_nonpos.2 ?_) (by positivity)
    rcases hL0.eq_or_lt with h0 | h0
    · have h2 := hg 0 N.zero_le u hu
      have h3 : g 0 = 0 := norm_le_zero_iff.1 (h0 ▸ hL 0 N.zero_le)
      rwa [h3, zero_apply, add_zero] at h2
    · have h1 : Θ ≤ 0 := by
        by_contra h1
        have := not_le.1 h1
        exact hτ.not_gt (by positivity)
      rw [eq_of_bregmanDist_le_zero hw hσ hu hx0 (hw' 0 N.zero_le) (hΘ.trans h1)]
  have hL0' : 0 < L := hL0.lt_of_ne fun h ↦ hτ (by rw [← h]; simp)
  have hΘ' : 0 < Θ := hΘ0.lt_of_ne fun h ↦ hτ (by rw [← h]; simp)
  have hτ : 0 < √(2 * Θ * σ) / (L * √(N + 1)) := by positivity
  have hpos : 0 < ∑ _k ∈ range (N + 1), √(2 * Θ * σ) / (L * √(N + 1)) :=
    sum_pos (fun _ _ ↦ hτ) nonempty_range_add_one
  have h1 := (mirrorDescent_centerMass_sub_le (t := fun _ ↦ √(2 * Θ * σ) / (L * √(N + 1))) hf hw hσ
    hx0 hx hw' (fun _ _ ↦ hτ.le) hg hu hL hpos).trans (add_mul_sum_sq_div_le hσ hL0' hΘ' hΘ N)
  have e : (range (N + 1)).centerMass (fun _ ↦ √(2 * Θ * σ) / (L * √(N + 1))) x =
      (N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x k := by
    rw [centerMass, ← smul_sum, smul_smul, sum_const, card_range, nsmul_eq_mul]
    congr 1
    push_cast
    field_simp
  rwa [e] at h1

end Constant

section Dynamic

/-! ### Dynamic steps -/

variable {C : Set E} {f h w : E → ℝ} {w' : E → StrongDual ℝ E} {t : ℕ → ℝ} {σ L m : ℝ}
  {g : ℕ → StrongDual ℝ E} {u : E} {x : ℕ → E} {N : ℕ}

/-- **The step rules of [Beck, Theorem 9.18 (b)][Beck]** satisfy the two conditions of the dynamic
rates: if `‖g‖ ≤ L`, `L > 0`, and `t` is `√(2 σ) / (L √(k + 1))` (the predefined rule, and
the adaptive rule for `g = 0`) or `√(2 σ) / (‖g‖ √(k + 1))` with `g ≠ 0` (the adaptive rule), then
`√(2 σ) / (L √(k + 1)) ≤ t` and `t ‖g‖ ≤ √(2 σ) / √(k + 1)`. The rule may change from step to step.
-/
theorem dynamicStep_conditions {t : ℝ} {g : StrongDual ℝ E} {k : ℕ} (hL0 : 0 < L) (hL : ‖g‖ ≤ L)
    (ht : t = √(2 * σ) / (L * √(k + 1)) ∨ g ≠ 0 ∧ t = √(2 * σ) / (‖g‖ * √(k + 1))) :
    √(2 * σ) / (L * √(k + 1)) ≤ t ∧ t * ‖g‖ ≤ √(2 * σ) / √(k + 1) := by
  have hk : (0 : ℝ) < √(k + 1) := Real.sqrt_pos.2 (by positivity)
  rcases ht with rfl | ⟨hg, rfl⟩
  · refine ⟨le_rfl, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hk]
    have := mul_le_mul_of_nonneg_left hL (mul_nonneg (Real.sqrt_nonneg (2 * σ)) hk.le)
    linarith
  · have hg0 := norm_pos_iff.2 hg
    refine ⟨by gcongr, le_of_eq ?_⟩
    field_simp

/-- The arithmetic of the dynamic step rules: with `√(2 σ) / (L √(k + 1)) ≤ t k`, the bound
`(D + ∑_{k ≤ N} 1 / (k + 1)) / ∑_{k ≤ N} t k` is at most
`L (D + 1 + log (N + 1)) / (√(2 σ) √(N + 1))`. -/
private theorem add_sum_div_le_of_dynamic (hσ : 0 < σ) (hL : 0 < L) {D : ℝ} (hD : 0 ≤ D)
    (ht : ∀ k ≤ N, √(2 * σ) / (L * √(k + 1)) ≤ t k) :
    (D + ∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 1)) / ∑ k ∈ range (N + 1), t k ≤
      L * (D + 1 + Real.log (N + 1)) / (√(2 * σ) * √(N + 1)) := by
  have hs : 0 < √(2 * σ) := Real.sqrt_pos.2 (by positivity)
  have hS : 0 < ∑ k ∈ range (N + 1), 1 / √((k : ℝ) + 1) :=
    sum_pos (fun k _ ↦ by positivity) nonempty_range_add_one
  have h1 := mul_add_sum_div_le_of_inv_sqrt (G := 2 * (L / √(2 * σ))) hD (by positivity) N.succ_pos
  have h2 : ∑ k ∈ range (N + 1), (1 / √((k : ℝ) + 1)) ^ 2 =
      ∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 1) :=
    sum_congr rfl fun k _ ↦ by rw [div_pow, Real.sq_sqrt (by positivity), one_pow]
  have h3 : √(2 * σ) / L * ∑ k ∈ range (N + 1), 1 / √((k : ℝ) + 1) ≤ ∑ k ∈ range (N + 1), t k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ le_of_eq_of_le ?_ (ht k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    field_simp
  have h4 : 0 ≤ D + ∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 1) :=
    add_nonneg hD (sum_nonneg fun k _ ↦ by positivity)
  rw [h2] at h1
  push_cast at h1
  calc (D + ∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 1)) / ∑ k ∈ range (N + 1), t k
      ≤ (D + ∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 1)) /
          (√(2 * σ) / L * ∑ k ∈ range (N + 1), 1 / √((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_left h4 (by positivity) h3
    _ = 2 * (L / √(2 * σ)) * (D + ∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 1)) /
          (2 * ∑ k ∈ range (N + 1), 1 / √((k : ℝ) + 1)) := by field_simp
    _ ≤ _ := h1
    _ = _ := by field_simp

/-- The sum of the squared step lengths for the dynamic rules. -/
private theorem sum_sq_mul_div_le_of_dynamic (hσ : 0 < σ) (ht0 : ∀ k ≤ N, 0 ≤ t k)
    (htg : ∀ k ≤ N, t k * ‖g k‖ ≤ √(2 * σ) / √(k + 1)) :
    ∑ k ∈ range (N + 1), t k ^ 2 * ‖g k‖ ^ 2 / (2 * σ) ≤
      ∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 1) := by
  refine sum_le_sum fun k hk ↦ ?_
  have hk := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have h1 := pow_le_pow_left₀ (mul_nonneg (ht0 k hk) (norm_nonneg _)) (htg k hk) 2
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  exact h1.trans_eq (by ring)

/-- The sum of the steps of a dynamic rule is positive. -/
private theorem pos_of_dynamic (hσ : 0 < σ) (hL0 : 0 < L)
    (ht : ∀ k ≤ N, √(2 * σ) / (L * √(k + 1)) ≤ t k) :
    (∀ k ≤ N, 0 ≤ t k) ∧ 0 < ∑ k ∈ range (N + 1), t k := by
  have h : ∀ k ≤ N, 0 < t k := fun k hk ↦ lt_of_lt_of_le (by positivity) (ht k hk)
  exact ⟨fun k hk ↦ (h k hk).le,
    sum_pos (fun k hk ↦ h k (Nat.lt_succ_iff.1 (mem_range.1 hk))) nonempty_range_add_one⟩

/-- **The rate of mirror descent with dynamic steps** [Beck, Theorem 9.18 (b)][Beck]: if
`√(2 σ) / (L √(k + 1)) ≤ t k` and `t k ‖g k‖ ≤ √(2 σ) / √(k + 1)` for `k ≤ N`, `L > 0`, then the
least of `f (x 0), …, f (x N)` is at most `L (B(u, x 0) + 1 + log (N + 1)) / (√(2 σ) √(N + 1))`
above `f u`, for every `u ∈ C`. Both step rules of [Beck] satisfy the conditions
(`ConvexAnalysis.dynamicStep_conditions`); they do not depend on the horizon. Beck states the bound
for `N ≥ 1`; it holds for `N = 0` too. -/
theorem mirrorDescent_bestValue_sub_le_of_dynamic (hw : StrongConvexOn C σ w) (hσ : 0 < σ)
    (hx0 : x 0 ∈ C) (hx : ∀ k < N, IsMirrorStep C 0 w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k))
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C) (hL0 : 0 < L)
    (ht : ∀ k ≤ N, √(2 * σ) / (L * √(k + 1)) ≤ t k)
    (htg : ∀ k ≤ N, t k * ‖g k‖ ≤ √(2 * σ) / √(k + 1)) :
    bestValue f x N - f u ≤
      L * (bregmanDist w w' u (x 0) + 1 + Real.log (N + 1)) / (√(2 * σ) * √(N + 1)) := by
  obtain ⟨ht0, hpos⟩ := pos_of_dynamic hσ hL0 ht
  exact (bestValue_sub_le_div ht0 hpos ((mirrorDescent_sum_sub_le hw hσ hx0 hx hw' ht0 hg hu).trans
    (add_le_add le_rfl (sum_sq_mul_div_le_of_dynamic hσ ht0 htg)))).trans
    (add_sum_div_le_of_dynamic hσ hL0 (ConvexOn.bregmanDist_nonneg
      (hw.strictConvexOn hσ).convexOn hu hx0 (hw' 0 N.zero_le)) ht)

/-- **The rate for the weighted average with dynamic steps**: for `f` convex on `C`, the bound of
`ConvexAnalysis.mirrorDescent_bestValue_sub_le_of_dynamic` holds for the value of `f` at
`∑ t k x k / ∑ t k` (`Finset.centerMass`). -/
theorem mirrorDescent_centerMass_sub_le_of_dynamic (hf : ConvexOn ℝ C f)
    (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hx0 : x 0 ∈ C)
    (hx : ∀ k < N, IsMirrorStep C 0 w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N, HasFDerivWithinAt w (w' (x k)) C (x k))
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C) (hL0 : 0 < L)
    (ht : ∀ k ≤ N, √(2 * σ) / (L * √(k + 1)) ≤ t k)
    (htg : ∀ k ≤ N, t k * ‖g k‖ ≤ √(2 * σ) / √(k + 1)) :
    f ((range (N + 1)).centerMass t x) - f u ≤
      L * (bregmanDist w w' u (x 0) + 1 + Real.log (N + 1)) / (√(2 * σ) * √(N + 1)) := by
  obtain ⟨ht0, hpos⟩ := pos_of_dynamic hσ hL0 ht
  exact (centerMass_sub_le_div hf ht0
    (mem_of_forall_isMirrorStep hx0 hx) hpos
    ((mirrorDescent_sum_sub_le hw hσ hx0 hx hw' ht0 hg hu).trans
      (add_le_add le_rfl (sum_sq_mul_div_le_of_dynamic hσ ht0 htg)))).trans
    (add_sum_div_le_of_dynamic hσ hL0 (ConvexOn.bregmanDist_nonneg
      (hw.strictConvexOn hσ).convexOn hu hx0 (hw' 0 N.zero_le)) ht)

/-- **The rate of the composite method** (mirror-C) **with dynamic steps**
[Beck, Theorem 9.27][Beck]: for the steps `t k = √(2 σ) / (L √(k + 1))`, `‖g k‖ ≤ L`, `L > 0`, and
`h ≥ m` at `x 0, …, x (N + 1)`, the least value of `f + h` at `x 0, …, x N` is at most
`L (B(u, x 0) + √(2 σ) / L (h (x 0) - m) + 1 + log (N + 1)) / (√(2 σ) √(N + 1))` above `f u + h u`,
for `u ∈ C`. [Beck] has `h ≥ 0` and `m = 0`. -/
theorem mirrorDescent_bestValue_add_sub_le_of_dynamic (hw : StrongConvexOn C σ w) (hσ : 0 < σ)
    (hx0 : x 0 ∈ C)
    (hx : ∀ k ≤ N, IsMirrorStep C h w' (√(2 * σ) / (L * √(k + 1))) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k ≤ N + 1, HasFDerivWithinAt w (w' (x k)) C (x k))
    (hg : ∀ k ≤ N, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hu : u ∈ C) (hL0 : 0 < L)
    (hL : ∀ k ≤ N, ‖g k‖ ≤ L) (hm : ∀ k ≤ N + 1, m ≤ h (x k)) :
    bestValue (fun y ↦ f y + h y) x N - (f u + h u) ≤
      L * (bregmanDist w w' u (x 0) + √(2 * σ) / L * (h (x 0) - m) + 1 + Real.log (N + 1)) /
        (√(2 * σ) * √(N + 1)) := by
  set t : ℕ → ℝ := fun k ↦ √(2 * σ) / (L * √(k + 1)) with ht
  obtain ⟨ht0, hpos⟩ := pos_of_dynamic (t := t) (N := N) hσ hL0 fun _ _ ↦ le_rfl
  have hB := ConvexOn.bregmanDist_nonneg (hw.strictConvexOn hσ).convexOn hu hx0 (hw' 0 (by omega))
  have h1 := mirrorDescent_bestValue_add_sub_le (t := t) hw hσ hx0 hx hw' ht0 (fun k _ ↦ by
    simp only [ht]
    gcongr
    simp) hg hu hL hm hpos
  have h2 : L ^ 2 / (2 * σ) * ∑ k ∈ range (N + 1), t k ^ 2 =
      ∑ k ∈ range (N + 1), 1 / ((k : ℝ) + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [ht, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have h3 : t 0 = √(2 * σ) / L := by simp [ht]
  rw [h2, h3] at h1
  exact h1.trans (add_sum_div_le_of_dynamic hσ hL0 (add_nonneg hB (mul_nonneg (by positivity)
    (sub_nonneg.2 (hm 0 (by omega))))) fun _ _ ↦ le_rfl)

/-- **Convergence of the best value of mirror descent** [Beck, Theorem 9.18 (a)][Beck]: for an
infinite run with `‖g k‖ ≤ L`, `t k ≥ 0`, not all `0`, and `∑_{k < N} t k² / ∑_{k < N} t k → 0`, the
least of `f (x 0), …, f (x N)` converges to the infimum `m` of `f` on `C`, if `f` is bounded below
on `C`; a minimizer need not exist. [Beck] assumes positive steps and a minimizer. -/
theorem mirrorDescent_tendsto_bestValue (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hx0 : x 0 ∈ C)
    (hx : ∀ k, IsMirrorStep C 0 w' (t k) (g k) (x k) (x (k + 1)))
    (hw' : ∀ k, HasFDerivWithinAt w (w' (x k)) C (x k)) (ht : ∀ k, 0 ≤ t k)
    (hg : ∀ k, ∀ y ∈ C, f (x k) + g k (y - x k) ≤ f y) (hL : ∀ k, ‖g k‖ ≤ L)
    (hm : IsGLB (f '' C) m) (htk : ∃ k, 0 < t k)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0)) :
    Tendsto (bestValue f x) atTop (𝓝 m) := by
  have hxC : ∀ k, x k ∈ C := fun k ↦
    mem_of_forall_isMirrorStep (N := k) hx0 (fun j _ ↦ hx j) k le_rfl
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun N ↦
    hb.trans_le (le_bestValue (fun y hy ↦ hm.1 (mem_image_of_mem f hy)) hxC N), fun b hb ↦ ?_⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hub⟩ := (isGLB_lt_iff hm).1 hb
  have hsum := tendsto_sum_atTop_of_tendsto_sum_sq_div ht htk hdiv
  have h1 : Tendsto (fun N ↦ (bregmanDist w w' u (x 0) + L ^ 2 / (2 * σ) * ∑ k ∈ range N, t k ^ 2) /
      ∑ k ∈ range N, t k) atTop (𝓝 0) := by
    have h2 := (tendsto_const_nhds (x := bregmanDist w w' u (x 0))).div_atTop hsum
    have h3 := h2.add (hdiv.const_mul (L ^ 2 / (2 * σ)))
    rw [mul_zero, add_zero] at h3
    exact h3.congr fun N ↦ by ring
  filter_upwards [((tendsto_add_atTop_iff_nat 1).2 h1).eventually (gt_mem_nhds (sub_pos.2 hub)),
    ((tendsto_add_atTop_iff_nat 1).2 hsum).eventually_gt_atTop 0] with N hN hpos
  have h4 := mirrorDescent_bestValue_sub_le (N := N) hw hσ hx0 (fun k _ ↦ hx k) (fun k _ ↦ hw' k)
    (fun k _ ↦ ht k) (fun k _ ↦ hg k) hu (fun k _ ↦ hL k) hpos
  linarith

end Dynamic

end ConvexAnalysis
