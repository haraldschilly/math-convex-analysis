/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BestValue
public import ConvexAnalysis.Fejer
public import ConvexAnalysis.UniformConvexity
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The projected subgradient method

The projected subgradient method minimizes `f` on a convex set `C` by the steps
`x (k + 1) = P_C (x k - t k u k)` with subgradients `u k` at `x k` [Beck, Section 8.2][Beck].
This file proves its fundamental inequality, the rates and the convergence of the iterates with
Polyak's step size, the `O(log k / √k)` rates of the best value and of the ergodic average with
dynamic steps, the `O(1 / k)` rates for strongly convex `f`, and the classical step size rules
(constant, diminishing, normalized). The unconstrained subgradient method
`x (k + 1) = x k - t k u k` is the case `C = H`, and its theorems (`subgradientMethod_*`) are
derived here from the projected ones.

## Main statements

Throughout, `f : H → ℝ`, `C` is convex, `u k ∈ ∂(f + ι_C) (x k)` (so `x k ∈ C`), `x (k + 1)` is
the nearest point of `C` to `x k - t k u k`, `t k ≥ 0` and `‖u k‖ ≤ G` (for the finite-horizon
bounds only up to the horizon, [Beck, Remark 8.14][Beck]). The bounds on the best value hold for
every best iterate `x m` among the first `N`, that is with `f (x m) ≤ f (x k)` for all `k < N`.

* `ConvexAnalysis.projectedSubgradient_norm_sub_sq_le`: the **fundamental inequality**
  `‖x (k + 1) - y‖² ≤ ‖x k - y‖² - 2 t k (f (x k) - f y) + t k² ‖u k‖²` for all `y ∈ C`
  [Beck, Lemma 8.11][Beck], summed in `ConvexAnalysis.projectedSubgradient_le_of_norm` and
  `ConvexAnalysis.projectedSubgradient_le` ([Beck, Lemma 8.24][Beck] and the proof of
  [Beck, Theorem 8.25][Beck]); with the `σ`-strongly convex
  form `ConvexAnalysis.projectedSubgradient_norm_sub_sq_le_of_strongConvexOn`.
* **Polyak's step size** `t k = (f (x k) - f x⋆) / ‖u k‖²` for `u k ≠ 0` (any `t k` for `u k = 0`,
  where `x k` is already a minimizer): the iterates are **Fejér monotone** with respect to the
  minimizers of `f` on `C` (`ConvexAnalysis.projectedSubgradient_polyak_fejerMonotone`),
  `f (x k) → f x⋆` (`ConvexAnalysis.projectedSubgradient_polyak_tendsto`) and the best value
  satisfies `f (x m) - f x⋆ ≤ G d(x 0, X⋆) / √N`
  (`ConvexAnalysis.projectedSubgradient_polyak_best_le`), [Beck, Theorem 8.13][Beck]; the
  iterates **converge to a minimizer** in a proper space for `f` lower semicontinuous on a closed
  `C` (`ConvexAnalysis.projectedSubgradient_polyak_exists_tendsto`, [Beck, Theorem 8.17][Beck]),
  and weakly in a Hilbert space for `f` moreover convex on `C`
  (`ConvexAnalysis.projectedSubgradient_polyak_exists_tendsto_toWeakSpace`).
* **Dynamic steps** `t k = 1 / (‖u k‖ √(k + 1))`: the best value satisfies
  `f (x m) - f y ≤ G (‖x 0 - y‖² + 1 + log N) / (2 √N)`
  (`ConvexAnalysis.projectedSubgradient_best_le_of_mul_norm_eq_inv_sqrt`), and for convex `f` so
  does the weighted average `∑ t k x k / ∑ t k`
  (`ConvexAnalysis.projectedSubgradient_centerMass_le_of_mul_norm_eq_inv_sqrt`),
  [Beck, Theorem 8.28][Beck]; these come from the bounds for normalized steps
  `t k ‖u k‖ = h k` (`ConvexAnalysis.projectedSubgradient_best_le_of_mul_norm_eq`, a variant of
  [Nesterov, Theorem 3.2.2][Nesterov], and
  `ConvexAnalysis.projectedSubgradient_centerMass_le_of_mul_norm_eq`) and for general weights
  (`ConvexAnalysis.projectedSubgradient_centerMass_le_of_norm`).
* **Bounded `C`**: the best value within `G √(2 Θ) (1 + log 3) / √(k + 1)` for
  `‖a - y‖² ≤ 2 Θ` on `C`, without the logarithm of `k`
  (`ConvexAnalysis.projectedSubgradient_bestValue_sub_le_of_bounded`, sharper than
  [Beck, Theorem 8.30][Beck]). It rests on `ConvexAnalysis.add_sum_Ico_half_div_le`, a corrected and
  sharper form of [Beck, Lemma 8.27 (b)][Beck], through a scalar statement that the incremental
  method uses as well (`ConvexAnalysis.le_div_sqrt_of_forall_le_sub`); the lemma as printed, for
  every real `D`, fails (`ConvexAnalysis.exists_lt_add_sum_Ico_half_div`).
* **Strongly convex `f`** with `t k = 2 / (σ (k + 1))`: every best iterate `x m` among
  `x 0, …, x k` has `f (x m) - f x⋆ ≤ 2 G² / (σ (k + 1))` and `‖x m - x⋆‖ ≤ 2 G / (σ √(k + 1))`,
  and so does the
  average with weights `n` (`ConvexAnalysis.projectedSubgradient_best_le_of_strongConvexOn`,
  `ConvexAnalysis.projectedSubgradient_best_le_and_norm_sub_le_of_strongConvexOn`,
  `ConvexAnalysis.projectedSubgradient_centerMass_le_of_strongConvexOn`,
  `ConvexAnalysis.norm_projectedSubgradient_centerMass_sub_le_of_strongConvexOn`),
  [Beck, Theorem 8.31][Beck].
* Classical steps on `C`: the best value for general steps
  (`ConvexAnalysis.projectedSubgradient_best_le`), constant steps
  (`ConvexAnalysis.projectedSubgradient_best_le_of_const`), convergence of the best value to the
  minimum under (8.28) of [Beck, Theorem 8.25][Beck]
  (`ConvexAnalysis.projectedSubgradient_tendsto_inf'_of_tendsto_div`, and with Beck's hypotheses
  `ConvexAnalysis.projectedSubgradient_tendsto_inf'_of_tendsto_div_of_pos`), for `t k → 0`,
  `∑ t k = ∞`, and for square-summable steps; steps of fixed length
  (`ConvexAnalysis.projectedSubgradient_best_le_of_mul_norm_eq_const`).
* The **subgradient method** `x (k + 1) = x k - t k u k` with `u k ∈ ∂f (x k)`: the same results
  for `C = H` (`ConvexAnalysis.subgradientMethod_le`, `ConvexAnalysis.exists_subgradientMethod_le`,
  `ConvexAnalysis.subgradientMethod_tendsto_inf'_of_tendsto_div`,
  `ConvexAnalysis.exists_subgradientMethod_le_of_mul_norm_eq` and the others).

## Implementation notes

**Setting.** [Beck] takes a proper closed convex `f : E → (-∞, ∞]` on a Euclidean space with
`C ⊆ int (dom f)`, a closed `C`, subgradients in `∂f (x k)` and a bound `L_f` on all subgradients
on `C`. Here `f` is real valued, only its values on `C` matter, and the subgradients are taken in
`∂(f + ι_C) (x k)`, which contains `∂f (x k)`
(`ConvexAnalysis.HasSubgradientAt.coe_add_convexIndicator`): an extended-valued `f` that is
finite on `C` enters through any real function equal to it on `C`, and its subgradients at points
of `C` are subgradients of that function plus `ι_C`. Convexity of `f` is not assumed where the
subgradient inequality suffices; the bound `G` is needed only along the iterates, and in the
finite-horizon bounds only up to the horizon ([Beck, Remark 8.14][Beck]).

**Best iterates.** The finite-horizon bounds are stated for every best iterate: a hypothesis
`∀ k < N, f (x m) ≤ f (x k)` on `m` (not even `m < N` is needed), so that they apply to whatever
minimizer of `f (x 0), …, f (x (N - 1))` an implementation keeps. Mathlib's
`Finset.exists_min_image` (through `ConvexAnalysis.exists_forall_le_of_pos`) gives one, which is how
the `∃ k < N` forms of the unconstrained method follow; the asymptotic forms use the running
minimum `ConvexAnalysis.bestValue f x N`.

**Projections.** The step is the hypothesis
`IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)`: `x (k + 1)` is a nearest point of
`C`. For convex `C` this needs no completeness and no closedness, and for `C = H` it holds for the
plain subgradient step (`ConvexAnalysis.isProxAt_convexIndicator_univ`), so that the theorems of
the unconstrained method follow with their hypotheses unchanged. For a closed convex `C` in a
Hilbert space the projection `prox (convexIndicator C)` is such a point: for iterates
`x (k + 1) = prox (convexIndicator C) (x k - t k • u k)` the hypothesis is
`fun k ↦ hx k ▸ Convex.isProxAt_prox_convexIndicator hC hCc _`
(`ConvexAnalysis.Convex.isProxAt_prox_convexIndicator`). The one-step inequality uses the
convexity of `C` (the nearest point satisfies the variational inequality), as `PALM.lean` and the
nonconvex proximal gradient results use `IsProxAt` for nearest and proximal points.

**One dimension.** In `ℝ`, Polyak's step never leaves `C`: by the subgradient inequality at `x⋆`,
`f (x) - f x⋆ ≤ u (x - x⋆)`, so the step `(f (x) - f x⋆) / u` moves from `x` towards `x⋆` by at
most `|x - x⋆|` and stays in the segment `[x, x⋆] ⊆ C`. The witness in `verify/NonVacuity.lean`
with an active projection under Polyak's step is therefore two-dimensional.

**Zero subgradients.** If `u k = 0`, then `x k` minimizes `f` on `C` and `x (k + 1) = x k`
([Beck, Remark 8.10][Beck]); Polyak's step is then any number (Lean's `a / 0 = 0` would give
`t k = 0`, [Beck] takes `1`), and the dynamic steps are any `t k ≥ 0` for the best value and
`t k ≥ 1 / (G √(k + 1))` for the ergodic average.

**Indices.** Beck's iteration counter `k` (bounds after `k + 1` iterates) is `N = k + 1` in the
best-value results with `range N`; the strongly convex results keep Beck's `k`. The bound
`∑_{k < N} 1 / √(k + 1) ≥ √N` holds for all `N ≥ 1`, so the dynamic rates hold also for `N = 1`
([Beck] needs `k ≥ 1`), and the ergodic strongly convex results need `k ≥ 1`, where the weights
`2 n / (k (k + 1))` are defined.

**Bounded sets.** The rate for bounded `C` sums the basic inequality over the last half of the
iterates only, where the squared steps have a bounded sum. For a horizon `N` fixed in advance, the
constant step `R / (G √N)` gives `R G / √N` from
`ConvexAnalysis.projectedSubgradient_best_le_of_const`.

**Not formalized:** the complexity form
[Beck, Theorem 8.18][Beck], a rewriting of the rate; the convex feasibility problem and the
greedy projection algorithm [Beck, Section 8.2.3][Beck], which need the subdifferential of
`max_i d_{S_i}` (the alternating projections are in `BestApproximation.lean`).

**Mathlib.** Mathlib has no subgradients and no subgradient method; no open Mathlib PR proposes a
projected subgradient method, Polyak's step size or the projected gradient method (searched on
2026-12-03 for subgradient method, projected subgradient, Polyak step, projected gradient,
subgradient). optlib's `SubgradientMethod.lean` treats the unconstrained method only (covered
here). ReasBook (branch `v4.30.0`) formalizes [Beck, Chapter 8][Beck] in finite dimension, with the
projected subgradient method (found on 2026-12-26). No proof was adapted from either.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Section 8.2 (Lemmas 8.11,
  8.24, 8.27, Remarks 8.10, 8.14, Theorems 8.13, 8.17, 8.25, 8.28, 8.30, 8.31). Beck works in
  finite-dimensional Euclidean spaces, the library in real inner product spaces.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Theorem 3.2.2.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Theorem 5.5.

## Tags

projected subgradient method, subgradient method, Polyak step size, dynamic step size, ergodic
average, strongly convex, Fejér monotone, rate of convergence
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Preliminaries

variable {f : H → ℝ} {C : Set H} {u x y p z : H}

/-- A subgradient of `f` at a point of `C` is a subgradient of `f + ι_C` there. [Beck] takes the
subgradients of the projected subgradient method in `∂f (x k)`; the results below need only
`u k ∈ ∂(f + ι_C) (x k)`. -/
theorem HasSubgradientAt.coe_add_convexIndicator
    (hu : HasSubgradientAt (fun y ↦ (f y : EReal)) u x) (hx : x ∈ C) :
    HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) u x :=
  hasSubgradientAt_coe_add_convexIndicator_iff_forall.2
    ⟨hx, fun y _ ↦ hasSubgradientAt_coe_iff.1 hu y⟩

/-- For `C = H`, `∂(f + ι_C) = ∂f`. -/
theorem hasSubgradientAt_coe_add_convexIndicator_univ_iff :
    HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator univ) u x ↔
      HasSubgradientAt (fun y ↦ (f y : EReal)) u x := by
  rw [convexIndicator_univ, add_zero]

/-- The subgradient inequality of `f + ι_C` in the form `f x - f y ≤ ⟪u, x - y⟫` for `y ∈ C`. -/
theorem sub_le_inner_of_hasSubgradientAt_coe_add_convexIndicator
    (hu : HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) u x) (hy : y ∈ C) :
    f x - f y ≤ ⟪u, x - y⟫_ℝ := by
  have h := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 hu).2 y hy
  rw [real_inner_comm, ← neg_sub x y, inner_neg_right] at h
  linarith

/-- `0 ∈ ∂(f + ι_C) x` iff `x ∈ C` minimizes `f` on `C` (Fermat's rule for `f + ι_C`). -/
theorem hasSubgradientAt_coe_add_convexIndicator_zero_iff :
    HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) 0 x ↔ x ∈ C ∧ IsMinOn f C x := by
  rw [hasSubgradientAt_coe_add_convexIndicator_iff_forall, isMinOn_iff]
  simp

/-- The subgradient inequality of a `σ`-strongly convex function on `C`:
`f x - f y + σ / 2 ‖x - y‖² ≤ ⟪u, x - y⟫` for `u ∈ ∂(f + ι_C) x` and `y ∈ C`. -/
theorem StrongConvexOn.sub_add_le_inner_of_hasSubgradientAt {σ : ℝ} (hf : StrongConvexOn C σ f)
    (hu : HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) u x) (hy : y ∈ C) :
    f x - f y + σ / 2 * ‖x - y‖ ^ 2 ≤ ⟪u, x - y⟫_ℝ := by
  have hxC := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 hu).1
  have h := StrongConvexFun.add_inner_add_le (strongConvexFun_coe_add_convexIndicator_iff.2 hf)
    hu y
  simp only [convexIndicator_of_mem hxC, convexIndicator_of_mem hy, add_zero, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  have e : ⟪y - x, u⟫_ℝ = -⟪u, x - y⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub x y, inner_neg_right]
  rw [e, norm_sub_rev y x] at h
  linarith

/-- A nearest point `p` of a convex set `C` to `z` satisfies `‖p - y‖² + ‖p - z‖² ≤ ‖z - y‖²` for
all `y ∈ C` (the projection is firmly quasinonexpansive); no completeness is needed. -/
theorem IsProxAt.norm_sub_sq_add_norm_sub_sq_le_of_convex (hC : Convex ℝ C)
    (hp : IsProxAt (convexIndicator C) p z) (hy : y ∈ C) :
    ‖p - y‖ ^ 2 + ‖p - z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
  have h := (isProxAt_convexIndicator_iff_mem_normalCone hC ⟨y, hy⟩).1 hp
  exact (norm_sub_sq_add_norm_sub_sq_le_iff_inner_le z y p).2 ((mem_normalCone.1 h).2 y hy)

omit [InnerProductSpace ℝ H] in
/-- A point of `C` is its own nearest point in `C`. -/
theorem IsProxAt.eq_of_mem_convexIndicator (hp : IsProxAt (convexIndicator C) p z) (hz : z ∈ C) :
    p = z := by
  have := ((isProxAt_convexIndicator_iff ⟨z, hz⟩).1 hp).2 z hz
  rw [sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

omit [InnerProductSpace ℝ H] in
/-- Every point is its own nearest point in the whole space. -/
theorem isProxAt_convexIndicator_univ (z : H) : IsProxAt (convexIndicator univ) z z :=
  (isProxAt_convexIndicator_iff Set.univ_nonempty).2 ⟨mem_univ z, fun y _ ↦ by simp⟩

/-- The one-step inequality behind the convex and the strongly convex case. -/
private theorem norm_sub_sq_le_of_isProxAt_of_le_inner {σ t : ℝ} {x' : H} (hC : Convex ℝ C)
    (hx : IsProxAt (convexIndicator C) x' (x - t • u)) (ht : 0 ≤ t) (hy : y ∈ C)
    (h : f x - f y + σ / 2 * ‖x - y‖ ^ 2 ≤ ⟪u, x - y⟫_ℝ) :
    ‖x' - y‖ ^ 2 ≤ (1 - σ * t) * ‖x - y‖ ^ 2 - 2 * t * (f x - f y) + t ^ 2 * ‖u‖ ^ 2 := by
  have h1 := IsProxAt.norm_sub_sq_add_norm_sub_sq_le_of_convex hC hx hy
  rw [show x - t • u - y = (x - y) - t • u by abel, norm_sub_sq_real (x - y), real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht, mul_pow, real_inner_comm] at h1
  have := mul_le_mul_of_nonneg_left h ht
  nlinarith [sq_nonneg ‖x' - (x - t • u)‖]

/-- The **fundamental inequality of the projected subgradient method**
[Beck, Lemma 8.11][Beck]: if `x'` is the nearest point of the convex set `C` to `x - t u`, with
`u ∈ ∂(f + ι_C) x` and `t ≥ 0`, then
`‖x' - y‖² ≤ ‖x - y‖² - 2 t (f x - f y) + t² ‖u‖²` for every `y ∈ C`. [Beck] states it for a
minimizer `y`, a subgradient `u ∈ ∂f x` and closed `C`. -/
theorem projectedSubgradient_norm_sub_sq_le {t : ℝ} {x' : H} (hC : Convex ℝ C)
    (hu : HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) u x)
    (hx : IsProxAt (convexIndicator C) x' (x - t • u)) (ht : 0 ≤ t) (hy : y ∈ C) :
    ‖x' - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - 2 * t * (f x - f y) + t ^ 2 * ‖u‖ ^ 2 := by
  have := norm_sub_sq_le_of_isProxAt_of_le_inner (σ := 0) hC hx ht hy
    (by simpa using sub_le_inner_of_hasSubgradientAt_coe_add_convexIndicator hu hy)
  simpa using this

/-- The **fundamental inequality for a strongly convex function** (from the proof of
[Beck, Theorem 8.31][Beck]): if `f` is `σ`-strongly convex on `C`, then
`‖x' - y‖² ≤ (1 - σ t) ‖x - y‖² - 2 t (f x - f y) + t² ‖u‖²` for every `y ∈ C`. -/
theorem projectedSubgradient_norm_sub_sq_le_of_strongConvexOn {σ t : ℝ} {x' : H}
    (hf : StrongConvexOn C σ f)
    (hu : HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) u x)
    (hx : IsProxAt (convexIndicator C) x' (x - t • u)) (ht : 0 ≤ t) (hy : y ∈ C) :
    ‖x' - y‖ ^ 2 ≤ (1 - σ * t) * ‖x - y‖ ^ 2 - 2 * t * (f x - f y) + t ^ 2 * ‖u‖ ^ 2 :=
  norm_sub_sq_le_of_isProxAt_of_le_inner hf.1 hx ht hy
    (StrongConvexOn.sub_add_le_inner_of_hasSubgradientAt hf hu hy)

end Preliminaries

section Method

variable {f : H → ℝ} {C : Set H} {x u : ℕ → H} {t : ℕ → ℝ} {G : ℝ} {y : H}

/-- The **basic inequality of the projected subgradient method** with the subgradient norms
[Beck, Lemma 8.24][Beck] (there for a minimizer `y`): for `x (k + 1)` the nearest point of the
convex set `C` to `x k - t k u k`, with `u k ∈ ∂(f + ι_C) (x k)` and `t k ≥ 0`,
`2 ∑_{k < N} t k (f (x k) - f y) ≤ ‖x 0 - y‖² + ∑_{k < N} t k² ‖u k‖²` for every `y ∈ C`. -/
theorem projectedSubgradient_le_of_norm (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hy : y ∈ C) (N : ℕ) :
    2 * ∑ k ∈ range N, t k * (f (x k) - f y) ≤
      ‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, t k ^ 2 * ‖u k‖ ^ 2 := by
  have hstep k := projectedSubgradient_norm_sub_sq_le hC (hu k) (hx k) (ht k) hy
  have key : 2 * ∑ k ∈ range N, t k * (f (x k) - f y) - ∑ k ∈ range N, t k ^ 2 * ‖u k‖ ^ 2 ≤
      ‖x 0 - y‖ ^ 2 - ‖x N - y‖ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact (sum_le_sum fun k _ ↦ by linarith [hstep k]).trans_eq
      (sum_range_sub' (fun k ↦ ‖x k - y‖ ^ 2) N)
  linarith [sq_nonneg ‖x N - y‖]

/-- The basic inequality of the projected subgradient method with a bound `‖u k‖ ≤ G` on the
first `N` subgradients (from the proof of [Beck, Theorem 8.25][Beck], with `G = L_f`; a bound
along the iterates suffices by [Beck, Remark 8.14][Beck]):
`2 ∑_{k < N} t k (f (x k) - f y) ≤ ‖x 0 - y‖² + G² ∑_{k < N} t k²` for every `y ∈ C`. -/
theorem projectedSubgradient_le (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hy : y ∈ C) (N : ℕ) (hG : ∀ k < N, ‖u k‖ ≤ G) :
    2 * ∑ k ∈ range N, t k * (f (x k) - f y) ≤ ‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2 := by
  refine (projectedSubgradient_le_of_norm hC hu hx ht hy N).trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  exact sum_le_sum fun k hk ↦ by
    rw [mul_comm (G ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hG k (mem_range.1 hk)) 2) (sq_nonneg _)

/-- The **best value** of the projected subgradient method (from the proof of
[Beck, Theorem 8.25][Beck]): every best iterate `x m` among the first `N`, that is
`f (x m) ≤ f (x k)` for all `k < N`, satisfies
`f (x m) - f y ≤ (‖x 0 - y‖² + G² ∑ t k²) / (2 ∑ t k)`, for every `y ∈ C`. -/
theorem projectedSubgradient_best_le (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hy : y ∈ C) {N : ℕ} (hG : ∀ k < N, ‖u k‖ ≤ G) (htN : 0 < ∑ k ∈ range N, t k) {m : ℕ}
    (hm : ∀ k < N, f (x m) ≤ f (x k)) :
    f (x m) - f y ≤
      (‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2) / (2 * ∑ k ∈ range N, t k) :=
  le_div_of_two_mul_sum_mul_le (e := fun k ↦ f (x k) - f y) ht htN
    (projectedSubgradient_le hC hu hx ht hy N hG) fun k hk ↦ by linarith [hm k hk]

/-- The projected subgradient method with a **constant step** `τ > 0`: for `N > 0`, every best
iterate `x m` among the first `N` satisfies `f (x m) - f y ≤ ‖x 0 - y‖² / (2 τ N) + G² τ / 2`, for
every `y ∈ C`. -/
theorem projectedSubgradient_best_le_of_const (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    {τ : ℝ} (hτ : 0 < τ) (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - τ • u k))
    (hy : y ∈ C) {N : ℕ} (hN : 0 < N) (hG : ∀ k < N, ‖u k‖ ≤ G) {m : ℕ}
    (hm : ∀ k < N, f (x m) ≤ f (x k)) :
    f (x m) - f y ≤ ‖x 0 - y‖ ^ 2 / (2 * τ * N) + G ^ 2 * τ / 2 := by
  have htN : 0 < ∑ k ∈ range N, (fun _ ↦ τ) k := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    positivity
  refine (projectedSubgradient_best_le (t := fun _ ↦ τ) hC hu hx (fun _ ↦ hτ.le) hy hG htN
    hm).trans (le_of_eq ?_)
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Convergence of the projected subgradient method** [Beck, Theorem 8.25][Beck]: if
`∑ t k = ∞` and `∑_{k < N} t k² / ∑_{k < N} t k → 0`, then for every `y ∈ C` and `ε > 0` some
iterate has `f (x k) - f y < ε`; for a minimizer `y` on `C` the best value converges to the
minimum (`ConvexAnalysis.projectedSubgradient_tendsto_inf'_of_tendsto_div`). [Beck] assumes
positive steps, which give `∑ t k = ∞`
(`ConvexAnalysis.exists_projectedSubgradient_lt_of_tendsto_div_of_pos`); here steps may
vanish. -/
theorem exists_projectedSubgradient_lt_of_tendsto_div (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hG : ∀ k, ‖u k‖ ≤ G) (hy : y ∈ C)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε := by
  have h1 : Tendsto (fun N ↦ ‖x 0 - y‖ ^ 2 / (2 * ∑ k ∈ range N, t k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsum.const_mul_atTop two_pos)
  have h2 : Tendsto (fun N ↦ G ^ 2 / 2 * ((∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k))
      atTop (𝓝 0) := by
    simpa using hdiv.const_mul (G ^ 2 / 2)
  obtain ⟨N, hN1, hN2, hN3⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
    ((h2.eventually (gt_mem_nhds (half_pos hε))).and (hsum.eventually_gt_atTop 0))).exists
  obtain ⟨k, -, hkmin⟩ :=
    exists_forall_le_of_pos (e := fun k ↦ f (x k)) (pos_of_sum_range_pos hN3)
  have hk := projectedSubgradient_best_le hC hu hx ht hy (fun k _ ↦ hG k) hN3 hkmin
  refine ⟨k, hk.trans_lt ?_⟩
  have e : (‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2) / (2 * ∑ k ∈ range N, t k) =
      ‖x 0 - y‖ ^ 2 / (2 * ∑ k ∈ range N, t k) +
        G ^ 2 / 2 * ((∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) := by
    field_simp
  rw [e]
  linarith

/-- **Convergence of the projected subgradient method** under the hypotheses of
[Beck, Theorem 8.25][Beck]: steps `t k ≥ 0`, not all `0` (Beck: all positive), with
`∑_{k < N} t k² / ∑_{k < N} t k → 0`; then for every `y ∈ C` and `ε > 0` some iterate has
`f (x k) - f y < ε`. -/
theorem exists_projectedSubgradient_lt_of_tendsto_div_of_pos (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hG : ∀ k, ‖u k‖ ≤ G) (hy : y ∈ C) (htk : ∃ k, 0 < t k)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε :=
  exists_projectedSubgradient_lt_of_tendsto_div hC hu hx ht hG hy
    (tendsto_sum_atTop_of_tendsto_sum_sq_div ht htk hdiv) hdiv hε

/-- If `m ≤ a k` for all `k` and for every `ε > 0` some `a k < m + ε`, then the running minimum
`min_{k ≤ N} a k` converges to `m`. -/
theorem tendsto_inf'_range_of_forall_le_of_exists_lt {a : ℕ → ℝ} {m : ℝ} (hm : ∀ k, m ≤ a k)
    (h : ∀ ε > 0, ∃ k, a k - m < ε) :
    Tendsto (fun N ↦ (range (N + 1)).inf' nonempty_range_add_one a) atTop (𝓝 m) := by
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun N ↦
    hb.trans_le ((le_inf'_iff _ _).2 fun k _ ↦ hm k), fun b hb ↦ ?_⟩
  obtain ⟨k, hk⟩ := h _ (sub_pos.2 hb)
  filter_upwards [eventually_ge_atTop k] with N hN
  exact (inf'_le _ (mem_range.2 (Nat.lt_succ_of_le hN))).trans_lt (by linarith)

/-- **The best value of the projected subgradient method converges to the minimum**
[Beck, Theorem 8.25][Beck]: if `∑ t k = ∞` and `∑_{k < N} t k² / ∑_{k < N} t k → 0`, then for a
minimizer `y ∈ C` of `f` on `C`, `min_{k ≤ N} f (x k) → f y`. -/
theorem projectedSubgradient_tendsto_inf'_of_tendsto_div (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hG : ∀ k, ‖u k‖ ≤ G) (hy : y ∈ C) (hmin : IsMinOn f C y)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0)) :
    Tendsto (bestValue f x) atTop
      (𝓝 (f y)) :=
  tendsto_inf'_range_of_forall_le_of_exists_lt (a := fun k ↦ f (x k))
    (fun k ↦ hmin ((hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu k)).1))
    fun _ hε ↦ exists_projectedSubgradient_lt_of_tendsto_div hC hu hx ht hG hy hsum hdiv hε

/-- **The best value of the projected subgradient method converges to the minimum** under the
hypotheses of [Beck, Theorem 8.25][Beck]: steps `t k ≥ 0`, not all `0` (Beck: all positive), with
`∑_{k < N} t k² / ∑_{k < N} t k → 0`; for a minimizer `y ∈ C` of `f` on `C`,
`min_{k ≤ N} f (x k) → f y`. -/
theorem projectedSubgradient_tendsto_inf'_of_tendsto_div_of_pos (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hG : ∀ k, ‖u k‖ ≤ G) (hy : y ∈ C) (hmin : IsMinOn f C y) (htk : ∃ k, 0 < t k)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0)) :
    Tendsto (bestValue f x) atTop
      (𝓝 (f y)) :=
  projectedSubgradient_tendsto_inf'_of_tendsto_div hC hu hx ht hG hy hmin
    (tendsto_sum_atTop_of_tendsto_sum_sq_div ht htk hdiv) hdiv

/-- The projected subgradient method with **steps `t k → 0` and `∑ t k = ∞`**
[Beck, Theorem 8.25][Beck], whose condition (8.28) these steps satisfy
(`ConvexAnalysis.tendsto_sum_sq_div_sum_of_tendsto_zero`): for every `y ∈ C` and `ε > 0` some
iterate has `f (x k) - f y < ε`. -/
theorem exists_projectedSubgradient_lt_of_tendsto_zero (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hG : ∀ k, ‖u k‖ ≤ G) (hy : y ∈ C) (h0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, f (x k) - f y < ε :=
  exists_projectedSubgradient_lt_of_tendsto_div hC hu hx ht hG hy hsum
    (tendsto_sum_sq_div_sum_of_tendsto_zero ht h0 hsum) hε

/-- **The best value of the projected subgradient method converges to the minimum** for steps
`t k → 0`, `∑ t k = ∞` [Beck, Theorem 8.25][Beck]: for a minimizer `y ∈ C` of `f` on `C`,
`min_{k ≤ N} f (x k) → f y`. -/
theorem projectedSubgradient_tendsto_inf'_of_tendsto_zero (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hG : ∀ k, ‖u k‖ ≤ G) (hy : y ∈ C) (hmin : IsMinOn f C y) (h0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop) :
    Tendsto (bestValue f x) atTop
      (𝓝 (f y)) :=
  projectedSubgradient_tendsto_inf'_of_tendsto_div hC hu hx ht hG hy hmin hsum
    (tendsto_sum_sq_div_sum_of_tendsto_zero ht h0 hsum)

/-- The projected subgradient method with **square-summable steps**: if `∑ t k = ∞` and
`∑ t k² < ∞`, then for every `y ∈ C` and `ε > 0` some iterate has `f (x k) - f y < ε`.
Square-summable steps tend to `0`, so this is a case of
`ConvexAnalysis.exists_projectedSubgradient_lt_of_tendsto_zero`. -/
theorem exists_projectedSubgradient_lt_of_diminishing (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hG : ∀ k, ‖u k‖ ≤ G) (hy : y ∈ C)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    {B : ℝ} (hsq : ∀ N, ∑ k ∈ range N, t k ^ 2 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, f (x k) - f y < ε := by
  have h2 : Tendsto (fun k ↦ t k ^ 2) atTop (𝓝 0) :=
    (summable_of_sum_range_le (fun k ↦ sq_nonneg (t k)) hsq).tendsto_atTop_zero
  have e : (fun k ↦ √(t k ^ 2)) = t := funext fun k ↦ Real.sqrt_sq (ht k)
  have h0 : Tendsto t atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    rwa [Real.sqrt_zero, Function.comp_def, e] at this
  exact exists_projectedSubgradient_lt_of_tendsto_zero hC hu hx ht hG hy h0 hsum hε

/-- The projected subgradient method with **normalized steps**, a variant of
[Nesterov, Theorem 3.2.2][Nesterov]: for `u k ∈ ∂(f + ι_C) (x k)` with `‖u k‖ ≤ G` for `k < N`,
`t k ≥ 0` and step lengths `h k` with `t k ‖u k‖ = h k` whenever `u k ≠ 0`, every best iterate
`x m` among the first `N` satisfies
`f (x m) - f y ≤ G (‖x 0 - y‖² + ∑_{k < N} h k²) / (2 ∑_{k < N} h k)`, for every `y ∈ C` and `N`
with `∑_{k < N} h k > 0`. If some `u k = 0`, `k < N`, then `x k` minimizes `f` on `C`
([Beck, Remark 8.10][Beck]) and so does `x m`. [Nesterov] takes `t k = h k / ‖u k‖` and, for `G`,
the Lipschitz constant of `f` on a ball `B(x⋆, R)` around a minimizer with `R ≥ ‖x 0 - x⋆‖`; here
`G` bounds the subgradients along the iterates. -/
theorem projectedSubgradient_best_le_of_mul_norm_eq (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    {h : ℕ → ℝ} (hh : ∀ k, u k ≠ 0 → t k * ‖u k‖ = h k) (hy : y ∈ C) {N : ℕ}
    (hG : ∀ k < N, ‖u k‖ ≤ G) (hN : 0 < ∑ k ∈ range N, h k) {m : ℕ}
    (hm : ∀ k < N, f (x m) ≤ f (x k)) :
    f (x m) - f y ≤
      G * (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) / (2 * ∑ k ∈ range N, h k) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 (pos_of_sum_range_pos hN))
  have hR : 0 ≤ G * (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) / (2 * ∑ k ∈ range N, h k) := by
    positivity
  -- a vanishing subgradient before `N` gives a minimizer on `C`
  by_cases h0 : ∃ k < N, u k = 0
  · obtain ⟨k, hk, hk0⟩ := h0
    refine le_trans ?_ hR
    have := sub_le_inner_of_hasSubgradientAt_coe_add_convexIndicator (hu k) hy
    rw [hk0, inner_zero_left] at this
    linarith [hm k hk]
  push Not at h0
  have hh' : ∀ j ∈ range N, t j * ‖u j‖ = h j := fun j hj ↦ hh j (h0 j (mem_range.1 hj))
  have h1 := projectedSubgradient_le_of_norm hC hu hx ht hy N
  have e : ∑ j ∈ range N, t j ^ 2 * ‖u j‖ ^ 2 = ∑ j ∈ range N, h j ^ 2 :=
    sum_congr rfl fun j hj ↦ by rw [← hh' j hj, mul_pow]
  rw [e] at h1
  rcases le_or_gt (f (x m) - f y) 0 with hm0 | hm0
  · exact hm0.trans hR
  rw [le_div_iff₀ (by positivity)]
  -- `h j d ≤ G t j (f (x j) - f y)` with `d = f (x m) - f y > 0`
  have h2 : (f (x m) - f y) * ∑ j ∈ range N, h j ≤ G * ∑ j ∈ range N, t j * (f (x j) - f y) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hj1 : h j ≤ t j * G :=
      hh' j hj ▸ mul_le_mul_of_nonneg_left (hG j (mem_range.1 hj)) (ht j)
    have hj2 : f (x m) - f y ≤ f (x j) - f y := by linarith [hm j (mem_range.1 hj)]
    calc (f (x m) - f y) * h j ≤ (f (x m) - f y) * (t j * G) :=
          mul_le_mul_of_nonneg_left hj1 hm0.le
      _ ≤ G * (t j * (f (x j) - f y)) := by
          nlinarith [mul_nonneg (ht j) hG0, mul_le_mul_of_nonneg_left hj2 (mul_nonneg (ht j) hG0)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hG0]

/-- The projected subgradient method with **steps of fixed length** `t k ‖u k‖ = s > 0`
whenever `u k ≠ 0` (the case `h k = s` of
`ConvexAnalysis.projectedSubgradient_best_le_of_mul_norm_eq`): for `N > 0`, every best iterate
`x m` among the first `N` satisfies `f (x m) - f y ≤ G ‖x 0 - y‖² / (2 N s) + G s / 2`, for every
`y ∈ C`. -/
theorem projectedSubgradient_best_le_of_mul_norm_eq_const (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    {s : ℝ} (hs : 0 < s) (hts : ∀ k, u k ≠ 0 → t k * ‖u k‖ = s) (hy : y ∈ C) {N : ℕ}
    (hN : 0 < N) (hG : ∀ k < N, ‖u k‖ ≤ G) {m : ℕ} (hm : ∀ k < N, f (x m) ≤ f (x k)) :
    f (x m) - f y ≤ G * ‖x 0 - y‖ ^ 2 / (2 * N * s) + G * s / 2 := by
  have hNs : 0 < ∑ k ∈ range N, (fun _ ↦ s) k := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    positivity
  refine (projectedSubgradient_best_le_of_mul_norm_eq (h := fun _ ↦ s) hC hu hx ht hts hy hG hNs
    hm).trans (le_of_eq ?_)
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- The projected subgradient method with **normalized steps** `t k ‖u k‖ = h k` (whenever
`u k ≠ 0`), `h k → 0` and `∑ h k = ∞`, the step lengths (3.2.14) of
[Nesterov, Theorem 3.2.2][Nesterov] in the variant
`ConvexAnalysis.projectedSubgradient_best_le_of_mul_norm_eq`: for every `y ∈ C` and `ε > 0`
some iterate has `f (x k) - f y < ε`. -/
theorem exists_projectedSubgradient_lt_of_mul_norm_eq_of_tendsto_zero (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    {h : ℕ → ℝ} (hh0 : ∀ k, 0 ≤ h k) (hh : ∀ k, u k ≠ 0 → t k * ‖u k‖ = h k)
    (hG : ∀ k, ‖u k‖ ≤ G) (hy : y ∈ C) (h0 : Tendsto h atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, h k) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, f (x k) - f y < ε := by
  have hdiv := tendsto_sum_sq_div_sum_of_tendsto_zero hh0 h0 hsum
  have h1 : Tendsto (fun N ↦ G * ‖x 0 - y‖ ^ 2 / (2 * ∑ k ∈ range N, h k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsum.const_mul_atTop two_pos)
  have h2 : Tendsto (fun N ↦ G / 2 * ((∑ k ∈ range N, h k ^ 2) / ∑ k ∈ range N, h k))
      atTop (𝓝 0) := by
    simpa using hdiv.const_mul (G / 2)
  obtain ⟨N, hN1, hN2, hN3⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
    ((h2.eventually (gt_mem_nhds (half_pos hε))).and (hsum.eventually_gt_atTop 0))).exists
  obtain ⟨k, -, hkmin⟩ :=
    exists_forall_le_of_pos (e := fun k ↦ f (x k)) (pos_of_sum_range_pos hN3)
  have hk := projectedSubgradient_best_le_of_mul_norm_eq hC hu hx ht hh hy (fun k _ ↦ hG k) hN3
    hkmin
  refine ⟨k, hk.trans_lt ?_⟩
  have e : G * (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) / (2 * ∑ k ∈ range N, h k) =
      G * ‖x 0 - y‖ ^ 2 / (2 * ∑ k ∈ range N, h k) +
        G / 2 * ((∑ k ∈ range N, h k ^ 2) / ∑ k ∈ range N, h k) := by
    field_simp
  rw [e]
  linarith

end Method

section Unconstrained

/-! ### The subgradient method: the case `C = H`

The unconstrained method `x (k + 1) = x k - t k • u k` with `u k ∈ ∂f (x k)` is the projected
method for `C = H`, so its results are those of the previous section with `C = univ`. -/

variable {f : H → ℝ} {x u : ℕ → H} {t : ℕ → ℝ} {G : ℝ}

private theorem hasSubgradientAt_univ_of_forall
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k)) (k : ℕ) :
    HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator univ) (u k) (x k) :=
  hasSubgradientAt_coe_add_convexIndicator_univ_iff.2 (hu k)

private theorem isProxAt_univ_of_forall (hx : ∀ k, x (k + 1) = x k - t k • u k) (k : ℕ) :
    IsProxAt (convexIndicator univ) (x (k + 1)) (x k - t k • u k) :=
  hx k ▸ isProxAt_convexIndicator_univ _

/-- The **basic inequality of the subgradient method** with the subgradient norms: for
`x (k + 1) = x k - t k • u k` with `u k ∈ ∂f (x k)` and `t k ≥ 0`,
`2 ∑_{k < N} t k (f (x k) - f y) ≤ ‖x 0 - y‖² + ∑_{k < N} t k² ‖u k‖²` for every `y`
([Beck, Lemma 8.24][Beck] before bounding `‖u k‖`; the case `C = H` of
`ConvexAnalysis.projectedSubgradient_le_of_norm`). -/
theorem subgradientMethod_le_of_norm
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (y : H) (N : ℕ) :
    2 * ∑ k ∈ range N, t k * (f (x k) - f y) ≤
      ‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, t k ^ 2 * ‖u k‖ ^ 2 :=
  projectedSubgradient_le_of_norm convex_univ (hasSubgradientAt_univ_of_forall hu)
    (isProxAt_univ_of_forall hx) ht (mem_univ y) N

/-- **Subgradient method** [Beck, Lemma 8.24][Beck] (there with a constraint set and a
minimizer `y`, `ConvexAnalysis.projectedSubgradient_le`): for `x (k + 1) = x k - t k • u k` with
`u k ∈ ∂f (x k)`, `‖u k‖ ≤ G` and `t k ≥ 0`,
`2 ∑_{k < N} t k (f (x k) - f y) ≤ ‖x 0 - y‖² + G² ∑_{k < N} t k²` for every `y`. -/
theorem subgradientMethod_le (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (N : ℕ) :
    2 * ∑ k ∈ range N, t k * (f (x k) - f y) ≤ ‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2 :=
  projectedSubgradient_le convex_univ (hasSubgradientAt_univ_of_forall hu)
    (isProxAt_univ_of_forall hx) ht (mem_univ y) N fun k _ ↦ hG k

/-- The best iterate of the subgradient method: some `k < N` has
`f (x k) - f y ≤ (‖x 0 - y‖² + G² ∑ t k²) / (2 ∑ t k)`. -/
theorem exists_subgradientMethod_le (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    {N : ℕ} (htN : 0 < ∑ k ∈ range N, t k) :
    ∃ k < N, f (x k) - f y ≤
      (‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2) / (2 * ∑ k ∈ range N, t k) :=
  let ⟨m, hm, hmin⟩ := exists_forall_le_of_pos (e := fun k ↦ f (x k)) (pos_of_sum_range_pos htN)
  ⟨m, hm, projectedSubgradient_best_le convex_univ (hasSubgradientAt_univ_of_forall hu)
    (isProxAt_univ_of_forall hx) ht (mem_univ y) (fun k _ ↦ hG k) htN hmin⟩

/-- The subgradient method with a **constant step** `τ > 0`: some `k < N`, `N > 0`, has
`f (x k) - f y ≤ ‖x 0 - y‖² / (2 τ N) + G² τ / 2`. -/
theorem exists_subgradientMethod_le_of_const
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k)) {τ : ℝ} (hτ : 0 < τ)
    (hx : ∀ k, x (k + 1) = x k - τ • u k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H) {N : ℕ} (hN : 0 < N) :
    ∃ k < N, f (x k) - f y ≤ ‖x 0 - y‖ ^ 2 / (2 * τ * N) + G ^ 2 * τ / 2 :=
  let ⟨m, hm, hmin⟩ := exists_forall_le_of_pos (e := fun k ↦ f (x k)) hN
  ⟨m, hm, projectedSubgradient_best_le_of_const convex_univ (hasSubgradientAt_univ_of_forall hu)
    hτ (isProxAt_univ_of_forall (t := fun _ ↦ τ) hx) (mem_univ y) hN (fun k _ ↦ hG k) hmin⟩

/-- **Convergence of the subgradient method** [Beck, Theorem 8.25][Beck], the unconstrained case
(`C = H`): if `∑ t k = ∞` and `∑_{k < N} t k² / ∑_{k < N} t k → 0`, then for every `y` and
`ε > 0` some iterate has `f (x k) - f y < ε`; for a minimizer `y` the best value converges to the
minimum (`ConvexAnalysis.subgradientMethod_tendsto_inf'_of_tendsto_div`). [Beck] assumes
positive steps, which give `∑ t k = ∞`
(`ConvexAnalysis.exists_subgradientMethod_lt_of_tendsto_div_of_pos`); here steps may vanish. -/
theorem exists_subgradientMethod_lt_of_tendsto_div
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε :=
  exists_projectedSubgradient_lt_of_tendsto_div convex_univ (hasSubgradientAt_univ_of_forall hu)
    (isProxAt_univ_of_forall hx) ht hG (mem_univ y) hsum hdiv hε

/-- **Convergence of the subgradient method** under the hypotheses of
[Beck, Theorem 8.25][Beck], the unconstrained case (`C = H`): steps `t k ≥ 0`, not all `0` (Beck:
all positive), with `∑_{k < N} t k² / ∑_{k < N} t k → 0`; then for every `y` and `ε > 0` some
iterate has `f (x k) - f y < ε`. -/
theorem exists_subgradientMethod_lt_of_tendsto_div_of_pos
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (htk : ∃ k, 0 < t k)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε :=
  exists_projectedSubgradient_lt_of_tendsto_div_of_pos convex_univ
    (hasSubgradientAt_univ_of_forall hu) (isProxAt_univ_of_forall hx) ht hG (mem_univ y) htk
    hdiv hε

/-- **The best value of the subgradient method converges to the minimum**
[Beck, Theorem 8.25][Beck], the unconstrained case (`C = H`): if `∑ t k = ∞` and
`∑_{k < N} t k² / ∑_{k < N} t k → 0`, then for a minimizer `y` of `f`,
`min_{k ≤ N} f (x k) → f y`. -/
theorem subgradientMethod_tendsto_inf'_of_tendsto_div
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) {y : H}
    (hy : IsMinOn f univ y) (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0)) :
    Tendsto (bestValue f x) atTop
      (𝓝 (f y)) :=
  projectedSubgradient_tendsto_inf'_of_tendsto_div convex_univ
    (hasSubgradientAt_univ_of_forall hu) (isProxAt_univ_of_forall hx) ht hG (mem_univ y) hy hsum
    hdiv

/-- **The best value of the subgradient method converges to the minimum** under the hypotheses of
[Beck, Theorem 8.25][Beck], the unconstrained case (`C = H`): steps `t k ≥ 0`, not all `0`, with
`∑_{k < N} t k² / ∑_{k < N} t k → 0`; for a minimizer `y` of `f`, `min_{k ≤ N} f (x k) → f y`. -/
theorem subgradientMethod_tendsto_inf'_of_tendsto_div_of_pos
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) {y : H}
    (hy : IsMinOn f univ y) (htk : ∃ k, 0 < t k)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0)) :
    Tendsto (bestValue f x) atTop
      (𝓝 (f y)) :=
  projectedSubgradient_tendsto_inf'_of_tendsto_div_of_pos convex_univ
    (hasSubgradientAt_univ_of_forall hu) (isProxAt_univ_of_forall hx) ht hG (mem_univ y) hy htk
    hdiv

/-- The subgradient method with **steps `t k → 0` and `∑ t k = ∞`** [Beck, Theorem 8.25][Beck],
the unconstrained case (`C = H`), whose condition (8.28) these steps satisfy
(`ConvexAnalysis.tendsto_sum_sq_div_sum_of_tendsto_zero`): for every `y` and `ε > 0` some
iterate has `f (x k) - f y < ε`. -/
theorem exists_subgradientMethod_lt_of_tendsto_zero
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (h0 : Tendsto t atTop (𝓝 0)) (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε :=
  exists_projectedSubgradient_lt_of_tendsto_zero convex_univ (hasSubgradientAt_univ_of_forall hu)
    (isProxAt_univ_of_forall hx) ht hG (mem_univ y) h0 hsum hε

/-- **The best value of the subgradient method converges to the minimum** for steps `t k → 0`,
`∑ t k = ∞` [Beck, Theorem 8.25][Beck], the unconstrained case (`C = H`): for a minimizer `y` of
`f`, `min_{k ≤ N} f (x k) → f y`. -/
theorem subgradientMethod_tendsto_inf'_of_tendsto_zero
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) {y : H}
    (hy : IsMinOn f univ y) (h0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop) :
    Tendsto (bestValue f x) atTop
      (𝓝 (f y)) :=
  projectedSubgradient_tendsto_inf'_of_tendsto_zero convex_univ
    (hasSubgradientAt_univ_of_forall hu) (isProxAt_univ_of_forall hx) ht hG (mem_univ y) hy h0
    hsum

/-- The subgradient method with **diminishing steps**: if `∑ t k = ∞` and `∑ t k² < ∞`, then for
every `y` and `ε > 0` some iterate has `f (x k) - f y < ε`. For a minimizer `y` this says that the
best value converges to the minimum. Square-summable steps tend to `0`, so this is a case of
`ConvexAnalysis.exists_subgradientMethod_lt_of_tendsto_zero`. -/
theorem exists_subgradientMethod_lt_of_diminishing
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    {C : ℝ} (hsq : ∀ N, ∑ k ∈ range N, t k ^ 2 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, f (x k) - f y < ε :=
  exists_projectedSubgradient_lt_of_diminishing convex_univ (hasSubgradientAt_univ_of_forall hu)
    (isProxAt_univ_of_forall hx) ht hG (mem_univ y) hsum hsq hε

/-- The subgradient method with **normalized steps**, a variant of
[Nesterov, Theorem 3.2.2][Nesterov]: for `x (k + 1) = x k - t k • u k` with `u k ∈ ∂f (x k)`,
`‖u k‖ ≤ G`, `t k ≥ 0` and step lengths `h k` with `t k ‖u k‖ = h k` whenever `u k ≠ 0`, some
`k < N` has `f (x k) - f y ≤ G (‖x 0 - y‖² + ∑_{k < N} h k²) / (2 ∑_{k < N} h k)`, for every `y`
and `N` with `∑_{k < N} h k > 0`. If `u k = 0`, then `x k` is a minimizer and the bound holds at
`k`. [Nesterov] takes `t k = h k / ‖u k‖`, a constraint set and, for `G`, the Lipschitz constant
of `f` on a ball `B(x⋆, R)` around a minimizer with `R ≥ ‖x 0 - x⋆‖`; here `G` bounds the
subgradients along the iterates. -/
theorem exists_subgradientMethod_le_of_mul_norm_eq
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) {h : ℕ → ℝ}
    (hh : ∀ k, u k ≠ 0 → t k * ‖u k‖ = h k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H) {N : ℕ}
    (hN : 0 < ∑ k ∈ range N, h k) :
    ∃ k < N, f (x k) - f y ≤
      G * (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) / (2 * ∑ k ∈ range N, h k) :=
  let ⟨m, hm, hmin⟩ := exists_forall_le_of_pos (e := fun k ↦ f (x k)) (pos_of_sum_range_pos hN)
  ⟨m, hm, projectedSubgradient_best_le_of_mul_norm_eq convex_univ
    (hasSubgradientAt_univ_of_forall hu) (isProxAt_univ_of_forall hx) ht hh (mem_univ y)
    (fun k _ ↦ hG k) hN hmin⟩

/-- The subgradient method with **steps of fixed length** `t k ‖u k‖ = s > 0` whenever
`u k ≠ 0` (so `‖x (k + 1) - x k‖ = s` until a minimizer is reached; the case `h k = s` of the
variant `ConvexAnalysis.exists_subgradientMethod_le_of_mul_norm_eq` of
[Nesterov, Theorem 3.2.2][Nesterov]): some `k < N`, `N > 0`, has
`f (x k) - f y ≤ G ‖x 0 - y‖² / (2 N s) + G s / 2`. -/
theorem exists_subgradientMethod_le_of_mul_norm_eq_const
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) {s : ℝ} (hs : 0 < s)
    (hts : ∀ k, u k ≠ 0 → t k * ‖u k‖ = s) (hG : ∀ k, ‖u k‖ ≤ G) (y : H) {N : ℕ} (hN : 0 < N) :
    ∃ k < N, f (x k) - f y ≤ G * ‖x 0 - y‖ ^ 2 / (2 * N * s) + G * s / 2 :=
  let ⟨m, hm, hmin⟩ := exists_forall_le_of_pos (e := fun k ↦ f (x k)) hN
  ⟨m, hm, projectedSubgradient_best_le_of_mul_norm_eq_const convex_univ
    (hasSubgradientAt_univ_of_forall hu) (isProxAt_univ_of_forall hx) ht hs hts (mem_univ y) hN
    (fun k _ ↦ hG k) hmin⟩

/-- The subgradient method with **normalized steps** `t k ‖u k‖ = h k` (whenever `u k ≠ 0`),
`h k → 0` and `∑ h k = ∞`, the step lengths (3.2.14) of [Nesterov, Theorem 3.2.2][Nesterov] in the
variant `ConvexAnalysis.exists_subgradientMethod_le_of_mul_norm_eq`: for every `y` and `ε > 0`
some iterate has `f (x k) - f y < ε`. -/
theorem exists_subgradientMethod_lt_of_mul_norm_eq_of_tendsto_zero
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) {h : ℕ → ℝ}
    (hh0 : ∀ k, 0 ≤ h k) (hh : ∀ k, u k ≠ 0 → t k * ‖u k‖ = h k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (h0 : Tendsto h atTop (𝓝 0)) (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, h k) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε :=
  exists_projectedSubgradient_lt_of_mul_norm_eq_of_tendsto_zero convex_univ
    (hasSubgradientAt_univ_of_forall hu) (isProxAt_univ_of_forall hx) ht hh0 hh hG (mem_univ y) h0
    hsum hε

end Unconstrained

section Polyak

/-! ### Polyak's step size -/

variable {f : H → ℝ} {C : Set H} {x u : ℕ → H} {t : ℕ → ℝ} {G : ℝ} {xs : H}

/-- **One step with Polyak's step size** (the step after (8.14) in the proof of
[Beck, Theorem 8.13][Beck]): for `t k = (f (x k) - f x⋆) / ‖u k‖²` whenever `u k ≠ 0`, with `x⋆` a
minimizer of `f` on `C`, `‖x (k + 1) - z‖² ≤ ‖x k - z‖² - (f (x k) - f x⋆)² / ‖u k‖²` for every
`z ∈ C` with `f z ≤ f x⋆`, that is for every minimizer `z` on `C`. If `u k = 0`, the step `t k` is
arbitrary, `x (k + 1) = x k`, and the bound reads `‖x k - z‖² ≤ ‖x k - z‖²` (division by `0` is
`0`); [Beck] takes `t k = 1` there. -/
theorem projectedSubgradient_polyak_norm_sub_sq_le (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k))
    (hmin : IsMinOn f C xs) (ht : ∀ k, u k ≠ 0 → t k = (f (x k) - f xs) / ‖u k‖ ^ 2) (k : ℕ)
    {z : H} (hz : z ∈ C) (hzs : f z ≤ f xs) :
    ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 - (f (x k) - f xs) ^ 2 / ‖u k‖ ^ 2 := by
  have hxk := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu k)).1
  have hd : 0 ≤ f (x k) - f xs := sub_nonneg.2 (hmin hxk)
  by_cases hu0 : u k = 0
  · have h := hx k
    rw [hu0, smul_zero, sub_zero] at h
    rw [h.eq_of_mem_convexIndicator hxk, hu0, norm_zero]
    simp
  · have hn : 0 < ‖u k‖ ^ 2 := by positivity
    have htk : 0 ≤ t k := by rw [ht k hu0]; positivity
    have h := projectedSubgradient_norm_sub_sq_le hC (hu k) (hx k) htk hz
    rw [ht k hu0] at h
    have h2 : (f (x k) - f xs) ^ 2 / ‖u k‖ ^ 2 ≤
        (f (x k) - f xs) / ‖u k‖ ^ 2 * (f (x k) - f z) := by
      rw [sq, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : ((f (x k) - f xs) / ‖u k‖ ^ 2) ^ 2 * ‖u k‖ ^ 2 =
        (f (x k) - f xs) ^ 2 / ‖u k‖ ^ 2 := by
      field_simp
    linarith

/-- **Polyak's step size**, the decrease (8.15) of [Beck, Theorem 8.13][Beck]: if `‖u k‖ ≤ G`,
then `(f (x k) - f x⋆)² ≤ G² (‖x k - z‖² - ‖x (k + 1) - z‖²)` for every minimizer `z` of `f` on
`C` ([Beck] with `G = L_f`; by [Beck, Remark 8.14][Beck] the bound at `x k` suffices). -/
theorem projectedSubgradient_polyak_sq_le (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k))
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs)
    (ht : ∀ k, u k ≠ 0 → t k = (f (x k) - f xs) / ‖u k‖ ^ 2) (k : ℕ) (hG : ‖u k‖ ≤ G)
    {z : H} (hz : z ∈ C) (hzs : f z ≤ f xs) :
    (f (x k) - f xs) ^ 2 ≤ G ^ 2 * (‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2) := by
  have h := projectedSubgradient_polyak_norm_sub_sq_le hC hu hx hmin ht k hz hzs
  have hD : 0 ≤ ‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2 := by
    have : 0 ≤ (f (x k) - f xs) ^ 2 / ‖u k‖ ^ 2 := by positivity
    linarith
  by_cases hu0 : u k = 0
  · have h1 := sub_le_inner_of_hasSubgradientAt_coe_add_convexIndicator (hu k) hxs
    rw [hu0, inner_zero_left] at h1
    have h2 : f xs ≤ f (x k) :=
      hmin (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu k)).1
    rw [show f (x k) - f xs = 0 by linarith]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have hn : 0 < ‖u k‖ ^ 2 := by positivity
    have h3 : (f (x k) - f xs) ^ 2 ≤ (‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2) * ‖u k‖ ^ 2 := by
      rw [← div_le_iff₀ hn]
      linarith
    have h4 : ‖u k‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
    nlinarith [mul_le_mul_of_nonneg_left h4 hD]

/-- **Fejér monotonicity under Polyak's step size** [Beck, Theorem 8.13 (a)][Beck]: the iterates
are Fejér monotone with respect to the set of minimizers of `f` on `C`. -/
theorem projectedSubgradient_polyak_fejerMonotone (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k))
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs)
    (ht : ∀ k, u k ≠ 0 → t k = (f (x k) - f xs) / ‖u k‖ ^ 2) :
    FejerMonotone x {z ∈ C | IsMinOn f C z} := by
  rintro z ⟨hz, hzmin⟩ k
  have h := projectedSubgradient_polyak_norm_sub_sq_le hC hu hx hmin ht k hz (hzmin hxs)
  have : 0 ≤ (f (x k) - f xs) ^ 2 / ‖u k‖ ^ 2 := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- The sum (8.16) of [Beck, Theorem 8.13][Beck] under Polyak's step size, with `‖u k‖ ≤ G` for
`k < N`: `∑_{k < N} (f (x k) - f x⋆)² ≤ G² ‖x 0 - z‖²` for every minimizer `z` of `f` on `C`. -/
theorem projectedSubgradient_polyak_sum_sq_le (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k))
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs)
    (ht : ∀ k, u k ≠ 0 → t k = (f (x k) - f xs) / ‖u k‖ ^ 2)
    {z : H} (hz : z ∈ C) (hzs : f z ≤ f xs) (N : ℕ) (hG : ∀ k < N, ‖u k‖ ≤ G) :
    ∑ k ∈ range N, (f (x k) - f xs) ^ 2 ≤ G ^ 2 * ‖x 0 - z‖ ^ 2 := by
  have h := sum_le_sum fun k (hk : k ∈ range N) ↦
    projectedSubgradient_polyak_sq_le hC hu hx hxs hmin ht k (hG k (mem_range.1 hk)) hz hzs
  rw [← mul_sum, sum_range_sub' (fun k ↦ ‖x k - z‖ ^ 2) N] at h
  nlinarith [sq_nonneg G, sq_nonneg ‖x N - z‖, mul_nonneg (sq_nonneg G) (sq_nonneg ‖x N - z‖)]

/-- **The values converge under Polyak's step size** [Beck, Theorem 8.13 (b)][Beck]:
`f (x k) → f x⋆`. -/
theorem projectedSubgradient_polyak_tendsto (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k))
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs)
    (ht : ∀ k, u k ≠ 0 → t k = (f (x k) - f xs) / ‖u k‖ ^ 2) (hG : ∀ k, ‖u k‖ ≤ G) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xs)) := by
  have hs : Summable fun k ↦ ‖f (x k) - f xs‖ ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    exact summable_of_sum_range_le (fun k ↦ sq_nonneg _)
      fun N ↦ projectedSubgradient_polyak_sum_sq_le hC hu hx hxs hmin ht hxs le_rfl N
        fun k _ ↦ hG k
  exact tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_summable_norm_sq hs)

/-- **The rate of the best value under Polyak's step size** [Beck, Theorem 8.13 (c)][Beck]: for
`N > 0` and `‖u k‖ ≤ G` for `k < N`, every best iterate `x m` among the first `N` satisfies
`f (x m) - f x⋆ ≤ G d(x 0, X⋆) / √N`, where `X⋆` is the set of minimizers of `f` on `C` (Beck's
`f_best^k - f_opt ≤ L_f d_{X⋆}(x 0) / √(k + 1)` with `N = k + 1`). -/
theorem projectedSubgradient_polyak_best_le (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k))
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs)
    (ht : ∀ k, u k ≠ 0 → t k = (f (x k) - f xs) / ‖u k‖ ^ 2) {N : ℕ} (hN : 0 < N)
    (hG : ∀ k < N, ‖u k‖ ≤ G) {k : ℕ} (hkmin : ∀ j < N, f (x k) ≤ f (x j)) :
    f (x k) - f xs ≤ G * Metric.infDist (x 0) {z ∈ C | IsMinOn f C z} / √N := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 hN)
  have hm : 0 ≤ f (x k) - f xs :=
    sub_nonneg.2 (hmin (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu k)).1)
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  -- `√N m ≤ G ‖x 0 - z‖` for every minimizer `z`
  have key : ∀ z ∈ {z ∈ C | IsMinOn f C z}, √N * (f (x k) - f xs) ≤ G * ‖x 0 - z‖ := by
    rintro z ⟨hz, hzmin⟩
    have h1 := projectedSubgradient_polyak_sum_sq_le hC hu hx hxs hmin ht hz (hzmin hxs) N hG
    have h2 : (N : ℝ) * (f (x k) - f xs) ^ 2 ≤ ∑ j ∈ range N, (f (x j) - f xs) ^ 2 := by
      have := card_nsmul_le_sum (range N) (fun j ↦ (f (x j) - f xs) ^ 2) ((f (x k) - f xs) ^ 2)
        fun j hj ↦ pow_le_pow_left₀ hm (by linarith [hkmin j (mem_range.1 hj)]) 2
      simpa using this
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  rw [le_div_iff₀ hsN, mul_comm]
  by_contra hlt
  push Not at hlt
  rcases hG0.eq_or_lt with hG0' | hGpos
  · have := key xs ⟨hxs, hmin⟩
    rw [← hG0', zero_mul] at this hlt
    linarith
  · obtain ⟨z, hz, hdist⟩ := (Metric.infDist_lt_iff (s := {z ∈ C | IsMinOn f C z})
      ⟨xs, hxs, hmin⟩).1 ((lt_div_iff₀' hGpos).2 hlt)
    rw [dist_eq_norm] at hdist
    have := key z hz
    rw [lt_div_iff₀' hGpos] at hdist
    linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- If `(f + ι_C) z ≤ f x⋆`, then `z ∈ C` and `f z ≤ f x⋆`: the last step in identifying the
cluster points of the iterates as minimizers. -/
private theorem mem_and_le_of_coe_add_convexIndicator_le {z : H}
    (h : ((fun y ↦ (f y : EReal)) + convexIndicator C) z ≤ ((f xs : ℝ) : EReal)) :
    z ∈ C ∧ f z ≤ f xs := by
  by_cases hz : z ∈ C
  · refine ⟨hz, ?_⟩
    simpa [convexIndicator_of_mem hz] using h
  · simp [convexIndicator_of_notMem hz] at h

/-- **Convergence of the iterates under Polyak's step size** [Beck, Theorem 8.17][Beck] in a
proper space (in finite dimension): if `C` is closed and `f` is lower semicontinuous on `C`, the
iterates converge to a minimizer of `f` on `C`. [Beck] assumes `f` convex and `C` in the interior
of its domain, so that `f` is continuous on `C`; here no convexity is needed beyond the
subgradients. -/
theorem projectedSubgradient_polyak_exists_tendsto [ProperSpace H] (hC : Convex ℝ C)
    (hCc : IsClosed C) (hf : LowerSemicontinuousOn f C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k))
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs)
    (ht : ∀ k, u k ≠ 0 → t k = (f (x k) - f xs) / ‖u k‖ ^ 2) (hG : ∀ k, ‖u k‖ ≤ G) :
    ∃ z ∈ C, IsMinOn f C z ∧ Tendsto x atTop (𝓝 z) := by
  have hF := (lowerSemicontinuous_coe_add_convexIndicator_iff hCc).2 hf
  have hval := projectedSubgradient_polyak_tendsto hC hu hx hxs hmin ht hG
  have hxC k := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu k)).1
  obtain ⟨z, ⟨hz, hzmin⟩, hlim⟩ :=
    (projectedSubgradient_polyak_fejerMonotone hC hu hx hxs hmin ht).exists_tendsto
      ⟨xs, hxs, hmin⟩ fun z φ hφ hxz ↦ by
    have hle : ((fun y ↦ (f y : EReal)) + convexIndicator C) z ≤ ((f xs : ℝ) : EReal) := by
      refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      have hev := hxz.eventually (hF z c hc)
      have hlim' : Tendsto (fun k ↦ ((f (x (φ k)) : ℝ) : EReal)) atTop (𝓝 ((f xs : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp (hval.comp hφ.tendsto_atTop)
      refine ge_of_tendsto hlim' (hev.mono fun k hk ↦ ?_)
      simpa [convexIndicator_of_mem (hxC (φ k))] using hk.le
    obtain ⟨hzC, hzle⟩ := mem_and_le_of_coe_add_convexIndicator_le hle
    exact ⟨hzC, fun y hy ↦ hzle.trans (hmin hy)⟩
  exact ⟨z, hz, hzmin, hlim⟩

/-- **Weak convergence of the iterates under Polyak's step size** in a Hilbert space (the
statement of [Beck, Theorem 8.17][Beck], there in finite dimension): if `C` is closed and `f` is
convex and lower semicontinuous on `C`, the iterates converge weakly to a minimizer of `f` on `C`,
by Fejér monotonicity ([BC, Theorem 5.5][BC]) and weak lower semicontinuity. -/
theorem projectedSubgradient_polyak_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hCc : IsClosed C) (hfc : ConvexOn ℝ C f) (hf : LowerSemicontinuousOn f C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k))
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs)
    (ht : ∀ k, u k ≠ 0 → t k = (f (x k) - f xs) / ‖u k‖ ^ 2) (hG : ∀ k, ‖u k‖ ≤ G) :
    ∃ z ∈ C, IsMinOn f C z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hF := (lowerSemicontinuous_coe_add_convexIndicator_iff hCc).2 hf
  have hFc := convexFun_coe_add_convexIndicator_iff.2 hfc
  have hval := projectedSubgradient_polyak_tendsto hfc.1 hu hx hxs hmin ht hG
  have hxC k := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu k)).1
  obtain ⟨z, ⟨hz, hzmin⟩, hlim⟩ :=
    (projectedSubgradient_polyak_fejerMonotone hfc.1 hu hx hxs hmin ht).exists_tendsto_toWeakSpace
      ⟨xs, hxs, hmin⟩ fun z φ hφ hxz ↦ by
    have h1 := hFc.le_liminf_of_tendsto_toWeakSpace hF hxz
    have e : (fun k ↦ ((fun y ↦ (f y : EReal)) + convexIndicator C) (x (φ k))) =
        fun k ↦ ((f (x (φ k)) : ℝ) : EReal) := by
      funext k
      simp [convexIndicator_of_mem (hxC (φ k))]
    have hlim' : Tendsto (fun k ↦ ((f (x (φ k)) : ℝ) : EReal)) atTop (𝓝 ((f xs : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (hval.comp hφ.tendsto_atTop)
    rw [e, hlim'.liminf_eq] at h1
    obtain ⟨hzC, hzle⟩ := mem_and_le_of_coe_add_convexIndicator_le h1
    exact ⟨hzC, fun y hy ↦ hzle.trans (hmin hy)⟩
  exact ⟨z, hz, hzmin, hlim⟩

end Polyak

section Dynamic

/-! ### Dynamic step sizes and ergodic averages -/

variable {f : H → ℝ} {C : Set H} {x u : ℕ → H} {t : ℕ → ℝ} {G : ℝ} {y : H}

/-- **Jensen's inequality** for a weighted average of points of `C`, in the form used for ergodic
rates: `(∑ w k) (f x̄ - f y) ≤ ∑ w k (f (x k) - f y)` for `x̄ = (∑ w k)⁻¹ ∑ w k x k`
(`Finset.centerMass`), from Mathlib's `ConvexOn.map_centerMass_le`. -/
theorem ConvexOn.sum_mul_sub_le_of_centerMass {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {C : Set E} {x : ℕ → E} (hf : ConvexOn ℝ C f) {s : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hpos : 0 < ∑ k ∈ s, w k) (hx : ∀ k ∈ s, x k ∈ C) (y : E) :
    (∑ k ∈ s, w k) * (f (s.centerMass w x) - f y) ≤ ∑ k ∈ s, w k * (f (x k) - f y) := by
  have hJ : f (s.centerMass w x) ≤ (∑ k ∈ s, w k)⁻¹ * ∑ k ∈ s, w k * f (x k) :=
    hf.map_centerMass_le hw hpos hx
  have e : ∑ k ∈ s, w k * (f (x k) - f y) = ∑ k ∈ s, w k * f (x k) - (∑ k ∈ s, w k) * f y := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have h2 := mul_le_mul_of_nonneg_left hJ hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2
  rw [e]
  linarith

/-- The **ergodic bound** of the projected subgradient method, (8.37) in the proof of
[Beck, Theorem 8.28][Beck]: for `f` convex on `C`, the weighted average
`x̄ = (∑_{k < N} t k)⁻¹ ∑_{k < N} t k x k` (`Finset.centerMass`) satisfies
`f x̄ - f y ≤ (‖x 0 - y‖² + ∑_{k < N} t k² ‖u k‖²) / (2 ∑_{k < N} t k)` for every `y ∈ C`. -/
theorem projectedSubgradient_centerMass_le_of_norm (hf : ConvexOn ℝ C f)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hy : y ∈ C) {N : ℕ} (hN : 0 < ∑ k ∈ range N, t k) :
    f ((range N).centerMass t x) - f y ≤
      (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, t k ^ 2 * ‖u k‖ ^ 2) / (2 * ∑ k ∈ range N, t k) := by
  have hJ := ConvexOn.sum_mul_sub_le_of_centerMass hf (fun k _ ↦ ht k) hN
    (fun k _ ↦ (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu k)).1) y
  have h1 := projectedSubgradient_le_of_norm hf.1 hu hx ht hy N
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The step lengths `1 / √(k + 1)` of [Beck, Theorem 8.28][Beck] in the bound
`G (D + ∑ h k²) / (2 ∑ h k)`: for `D, G ≥ 0` and `N > 0` it is at most
`G (D + 1 + log N) / (2 √N)`, by `∑_{k < N} 1 / (k + 1) ≤ 1 + log N` and
`∑_{k < N} 1 / √(k + 1) ≥ √N` ([Beck, Lemma 8.27 (a)][Beck], here also for `N = 1`). -/
theorem mul_add_sum_div_le_of_inv_sqrt {D : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) {N : ℕ} (hN : 0 < N) :
    G * (D + ∑ k ∈ range N, (1 / √((k : ℝ) + 1)) ^ 2) /
        (2 * ∑ k ∈ range N, 1 / √((k : ℝ) + 1)) ≤
      G * (D + 1 + Real.log N) / (2 * √N) := by
  have hsq : ∑ k ∈ range N, (1 / √((k : ℝ) + 1)) ^ 2 ≤ 1 + Real.log N := by
    have e : ∑ k ∈ range N, (1 / √((k : ℝ) + 1)) ^ 2 = (harmonic N : ℝ) := by
      rw [harmonic, Rat.cast_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    rw [e]
    exact harmonic_le_one_add_log N
  have hsqrt : √(N : ℝ) ≤ ∑ k ∈ range N, 1 / √((k : ℝ) + 1) := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : ∀ k ∈ range N, 1 / √(N : ℝ) ≤ 1 / √((k : ℝ) + 1) := fun k hk ↦ by
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.1 hk
      exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt this)
    have := card_nsmul_le_sum (range N) _ _ h1
    rw [card_range, nsmul_eq_mul] at this
    calc √(N : ℝ) = N * (1 / √(N : ℝ)) := by
          field_simp
          rw [Real.sq_sqrt hN'.le]
      _ ≤ _ := this
  have hpos : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hG) (by positivity)
    (by linarith)

/-- **Sums over the last half of the iterates**, a corrected form of
[Beck, Lemma 8.27 (b)][Beck] with a better constant: for `k ≥ 1` and `D ≥ -log 3`,
`(D + ∑ 1 / (n + 1)) / ∑ 1 / √(n + 1) ≤ 2 (D + log 3) / √(k + 1)` with sums over
`⌈k / 2⌉ ≤ n ≤ k`. [Beck] has `4 (D + log 3) / √(k + 2)`, which is larger, and allows every real
`D`, for which the inequality is false (`ConvexAnalysis.exists_lt_add_sum_Ico_half_div`). -/
theorem add_sum_Ico_half_div_le {D : ℝ} (hD : -Real.log 3 ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    (D + ∑ n ∈ Finset.Ico ((k + 1) / 2) (k + 1), (1 / √((n : ℝ) + 1)) ^ 2) /
        ∑ n ∈ Finset.Ico ((k + 1) / 2) (k + 1), 1 / √((n : ℝ) + 1) ≤
      2 * (D + Real.log 3) / √((k : ℝ) + 1) := by
  set p := (k + 1) / 2 with hp
  have hp1 : 1 ≤ p := by omega
  have hpk : p ≤ k + 1 := by omega
  have hsq : ∑ n ∈ Finset.Ico p (k + 1), (1 / √((n : ℝ) + 1)) ^ 2 ≤ Real.log 3 := by
    have h1 : ∀ n ∈ Finset.Ico p (k + 1), (1 / √((n : ℝ) + 1)) ^ 2 ≤
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := fun n hn ↦ by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hp1.trans (Finset.mem_Ico.1 hn).1
      rw [div_pow, Real.sq_sqrt (by positivity), one_pow]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / (n + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h2
      have h3 : (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) := by
        field_simp
        ring
      rw [h3] at h2
      push_cast
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_Ico_sub (fun n : ℕ ↦ Real.log (n : ℝ)) hpk]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
    rw [← Real.log_div (by positivity) hp0.ne']
    refine Real.log_le_log (by positivity) ((div_le_iff₀ hp0).2 ?_)
    exact_mod_cast (show k + 1 ≤ 3 * p by omega)
  have hk0 : (0 : ℝ) < √((k : ℝ) + 1) := by positivity
  have hsqrt : √((k : ℝ) + 1) / 2 ≤ ∑ n ∈ Finset.Ico p (k + 1), 1 / √((n : ℝ) + 1) := by
    have h1 : ∀ n ∈ Finset.Ico p (k + 1), 1 / √((k : ℝ) + 1) ≤ 1 / √((n : ℝ) + 1) := fun n hn ↦ by
      have : (n : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hn).2
      exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
    have h2 := card_nsmul_le_sum _ _ _ h1
    rw [Nat.card_Ico, nsmul_eq_mul] at h2
    refine le_trans ?_ h2
    have h3 : ((k : ℝ) + 1) / 2 ≤ ((k + 1 - p : ℕ) : ℝ) := by
      rw [div_le_iff₀ two_pos]
      exact_mod_cast (show k + 1 ≤ (k + 1 - p) * 2 by omega)
    calc √((k : ℝ) + 1) / 2 = ((k : ℝ) + 1) / 2 * (1 / √((k : ℝ) + 1)) := by
          field_simp
          exact Real.sq_sqrt (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hS := (half_pos hk0).trans_le hsqrt
  calc _ ≤ (D + Real.log 3) / ∑ n ∈ Finset.Ico p (k + 1), 1 / √((n : ℝ) + 1) := by gcongr
    _ ≤ (D + Real.log 3) / (√((k : ℝ) + 1) / 2) :=
        div_le_div_of_nonneg_left (by linarith) (half_pos hk0) hsqrt
    _ = _ := by field_simp

/-- **Counterexample to** [Beck, Lemma 8.27][Beck], which is stated for every real `D`: for
`D = -100` the inequality (a) fails at `k = 1`, and (b) fails at `k = 2`. For `D ≥ 0`, as in all its
uses, both hold (`ConvexAnalysis.mul_add_sum_div_le_of_inv_sqrt`,
`ConvexAnalysis.add_sum_Ico_half_div_le`). -/
theorem exists_lt_add_sum_Ico_half_div :
    ∃ D : ℝ, (D + 1 + Real.log (1 + 1)) / √(1 + 1) <
        (D + ∑ n ∈ range (1 + 1), 1 / ((n : ℝ) + 1)) / ∑ n ∈ range (1 + 1), 1 / √((n : ℝ) + 1) ∧
      4 * (D + Real.log 3) / √(2 + 2) <
        (D + ∑ n ∈ Finset.Ico (1 : ℕ) (2 + 1), 1 / ((n : ℝ) + 1)) /
          ∑ n ∈ Finset.Ico (1 : ℕ) (2 + 1), 1 / √((n : ℝ) + 1) := by
  have h2 : (1.41 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2' : √2 < 1.42 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : (1.7 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h3' : √3 < 1.8 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have i2 : (0.7 : ℝ) < 1 / √2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have i3 : (0.55 : ℝ) < 1 / √3 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  refine ⟨-100, ?_, ?_⟩
  · have e : (1 : ℝ) + 1 = 2 := by norm_num
    simp only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, Nat.cast_one, e, zero_add,
      Real.sqrt_one, div_one]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hl2) (by positivity : 0 ≤ 1 + 1 / √2)]
  · have e4 : √(2 + 2) = 2 := by
      rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    have e : (1 : ℝ) + 1 = 2 := by norm_num
    have e' : (2 : ℝ) + 1 = 3 := by norm_num
    rw [e4, sum_Ico_succ_top (by norm_num), sum_Ico_succ_top (by norm_num), Finset.Ico_self,
      sum_empty,
      sum_Ico_succ_top (by norm_num), sum_Ico_succ_top (by norm_num), Finset.Ico_self, sum_empty]
    simp only [Nat.cast_one, Nat.cast_ofNat, e, e', zero_add]
    rw [div_lt_div_iff₀ two_pos (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hl3) (by positivity : 0 ≤ 1 / √2 + 1 / √3)]

/-- **Rates from the last half of the iterates**: let `d n, s n ≥ 0`, `D ≥ 0`, `R > 0`,
`d (n + 1) ≤ d n - 2 s n e n + R² / (n + 1)`, `d n ≤ D R²` and `R / √(n + 1) ≤ G s n` for all
`n ≤ k`, where `k ≥ 1`. If `e m ≤ e n` for all `n ≤ k`, then
`e m ≤ G R (D + log 3) / √(k + 1)`. This is the argument of [Beck, Theorem 8.30][Beck]; `d` is a
squared distance, `s` the step size and `e` the error of the values. -/
theorem le_div_sqrt_of_forall_le_sub {d e s : ℕ → ℝ} {D G R : ℝ} {k m : ℕ} (hk : 1 ≤ k)
    (hG : 0 ≤ G) (hR : 0 < R) (hD : 0 ≤ D) (hd0 : 0 ≤ d (k + 1)) (hs0 : ∀ n ≤ k, 0 ≤ s n)
    (hd : ∀ n ≤ k, d (n + 1) ≤ d n - 2 * s n * e n + (R / √((n : ℝ) + 1)) ^ 2)
    (hdD : ∀ n ≤ k, d n ≤ D * R ^ 2) (hs : ∀ n ≤ k, R / √((n : ℝ) + 1) ≤ G * s n)
    (hm : ∀ n ≤ k, e m ≤ e n) :
    e m ≤ G * R * (D + Real.log 3) / √((k : ℝ) + 1) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rcases le_or_gt (e m) 0 with h0 | h0
  · exact h0.trans (by positivity)
  set p := (k + 1) / 2 with hp
  have hpk : p < k + 1 := by omega
  have hle : ∀ n ∈ Finset.Ico p (k + 1), n ≤ k := fun n hn ↦
    Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hn).2
  set S := ∑ n ∈ Finset.Ico p (k + 1), 1 / √((n : ℝ) + 1)
  set Q := ∑ n ∈ Finset.Ico p (k + 1), (1 / √((n : ℝ) + 1)) ^ 2
  have hS : 0 < S := sum_pos (fun n _ ↦ by positivity) ⟨p, Finset.mem_Ico.2 ⟨le_rfl, hpk⟩⟩
  -- the sum of the recursion over the last half
  have h1 : 2 * (∑ n ∈ Finset.Ico p (k + 1), s n) * e m ≤ D * R ^ 2 + R ^ 2 * Q := by
    have h2 : ∑ n ∈ Finset.Ico p (k + 1), (2 * s n * e m - R ^ 2 * (1 / √((n : ℝ) + 1)) ^ 2) ≤
        ∑ n ∈ Finset.Ico p (k + 1), (d n - d (n + 1)) := sum_le_sum fun n hn ↦ by
      have h3 := hd n (hle n hn)
      have h4 := mul_le_mul_of_nonneg_left (hm n (hle n hn)) (hs0 n (hle n hn))
      have h5 : (R / √((n : ℝ) + 1)) ^ 2 = R ^ 2 * (1 / √((n : ℝ) + 1)) ^ 2 := by
        rw [← mul_pow, mul_one_div]
      linarith
    have h6 : ∑ n ∈ Finset.Ico p (k + 1), (d n - d (n + 1)) = d p - d (k + 1) := by
      rw [← neg_inj, ← sum_neg_distrib, neg_sub, ← sum_Ico_sub d hpk.le]
      exact sum_congr rfl fun n _ ↦ neg_sub _ _
    rw [h6, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum] at h2
    linarith [hdD p (by omega)]
  have h7 : R * S ≤ G * ∑ n ∈ Finset.Ico p (k + 1), s n := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun n hn ↦ by
      rw [mul_one_div]
      exact hs n (hle n hn)
  have h8 : 2 * S * e m ≤ G * R * (D + Q) := by
    have h9 := mul_le_mul_of_nonneg_right h7 h0.le
    have h10 := mul_le_mul_of_nonneg_left h1 hG
    refine le_of_mul_le_mul_left ?_ hR
    linarith
  have h11 := add_sum_Ico_half_div_le (D := D) (by linarith) hk
  calc e m ≤ G * R / 2 * ((D + Q) / S) := by
        rw [mul_div_assoc', le_div_iff₀ hS]
        linarith
    _ ≤ G * R / 2 * (2 * (D + Real.log 3) / √((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h11 (by positivity)
    _ = _ := by ring

/-- **The `O(1 / √k)` rate of the projected subgradient method on a bounded set**, sharper than
[Beck, Theorem 8.30][Beck]: let `y ∈ C`, `‖a - y‖² ≤ 2 Θ` for `a ∈ C`, `k ≥ 1`, and let the steps
satisfy `t n ‖u n‖ ≤ √(2 Θ) / √(n + 1) ≤ G t n` for `n ≤ k`. Then
`min_{n ≤ k} f (x n) - f y ≤ G √(2 Θ) (1 + log 3) / √(k + 1)`. If `‖u n‖ ≤ G` and `G > 0`, the
condition on the steps holds for `t n = √(2 Θ) / (G √(n + 1))`, and where `u n ≠ 0` also for
`t n = √(2 Θ) / (‖u n‖ √(n + 1))`. [Beck] has the larger bound `2 (1 + log 3) G √(2 Θ) / √(k + 2)`,
for `k ≥ 2`, a compact `C` and `‖a - b‖² ≤ 2 Θ` for all `a, b ∈ C`. -/
theorem projectedSubgradient_bestValue_sub_le_of_bounded (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hG : 0 ≤ G) {Θ : ℝ} (hΘ : ∀ a ∈ C, ‖a - y‖ ^ 2 ≤ 2 * Θ) {k : ℕ} (hk : 1 ≤ k)
    (ht₁ : ∀ n ≤ k, t n * ‖u n‖ ≤ √(2 * Θ) / √((n : ℝ) + 1))
    (ht₂ : ∀ n ≤ k, √(2 * Θ) / √((n : ℝ) + 1) ≤ G * t n) (hy : y ∈ C) :
    bestValue f x k - f y ≤ G * √(2 * Θ) * (1 + Real.log 3) / √((k : ℝ) + 1) := by
  have hxC k := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu k)).1
  obtain ⟨m, -, hm⟩ := exists_le_and_apply_eq_bestValue f x k
  have h2Θ : 0 ≤ 2 * Θ := (sq_nonneg _).trans (hΘ y hy)
  rcases h2Θ.eq_or_lt with h0 | h0
  · have h1 := hΘ _ (hxC m)
    rw [← h0] at h1
    have h2 : x m = y := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h1 (sq_nonneg _))))
    rw [← hm, h2, sub_self, ← h0, Real.sqrt_zero]
    simp
  · rw [← hm]
    refine le_div_sqrt_of_forall_le_sub (d := fun n ↦ ‖x n - y‖ ^ 2) (e := fun n ↦ f (x n) - f y)
      hk hG (Real.sqrt_pos.2 h0) zero_le_one (sq_nonneg _) (fun n _ ↦ ht n) (fun n hn ↦ ?_)
      (fun n _ ↦ ?_) ht₂ (fun n hn ↦ sub_le_sub_right (hm ▸ bestValue_le hn) _)
    · refine (projectedSubgradient_norm_sub_sq_le hC (hu n) (hx n) (ht n) hy).trans ?_
      rw [← mul_pow]
      exact add_le_add le_rfl (pow_le_pow_left₀ (mul_nonneg (ht n) (norm_nonneg _)) (ht₁ n hn) 2)
    · rw [one_mul, Real.sq_sqrt h2Θ]
      exact hΘ _ (hxC n)

/-- **The `O(log k / √k)` rate with dynamic steps** [Beck, Theorem 8.28 (a)][Beck]: with steps
`t k = 1 / (‖u k‖ √(k + 1))` whenever `u k ≠ 0` and `‖u k‖ ≤ G` for `k < N`, `N > 0`, every best
iterate `x m` among the first `N` satisfies
`f (x m) - f y ≤ G (‖x 0 - y‖² + 1 + log N) / (2 √N)`, for every `y ∈ C`. [Beck] takes
`t k = 1 / L_f` when `u k = 0`; any `t k ≥ 0` is allowed here. -/
theorem projectedSubgradient_best_le_of_mul_norm_eq_inv_sqrt (hC : Convex ℝ C)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hh : ∀ k : ℕ, u k ≠ 0 → t k * ‖u k‖ = 1 / √(k + 1)) (hy : y ∈ C) {N : ℕ} (hN : 0 < N)
    (hG : ∀ k < N, ‖u k‖ ≤ G) {m : ℕ} (hm : ∀ k < N, f (x m) ≤ f (x k)) :
    f (x m) - f y ≤ G * (‖x 0 - y‖ ^ 2 + 1 + Real.log N) / (2 * √N) := by
  have hpos : 0 < ∑ k ∈ range N, 1 / √((k : ℝ) + 1) :=
    sum_pos (fun k _ ↦ by positivity) ⟨0, mem_range.2 hN⟩
  exact (projectedSubgradient_best_le_of_mul_norm_eq hC hu hx ht hh hy hG hpos hm).trans
    (mul_add_sum_div_le_of_inv_sqrt (sq_nonneg _) ((norm_nonneg _).trans (hG 0 hN)) hN)

/-- The **ergodic bound with normalized steps**: for `f` convex on `C`, steps with
`t k ‖u k‖ = h k` whenever `u k ≠ 0` and `h k ≤ G t k` whenever `u k = 0`, the weighted average
`x̄ = (∑_{k < N} t k)⁻¹ ∑_{k < N} t k x k` satisfies
`f x̄ - f y ≤ G (‖x 0 - y‖² + ∑_{k < N} h k²) / (2 ∑_{k < N} h k)` for every `y ∈ C`, if
`‖u k‖ ≤ G` for `k < N` (from the proof of [Beck, Theorem 8.28 (b)][Beck]). -/
theorem projectedSubgradient_centerMass_le_of_mul_norm_eq (hf : ConvexOn ℝ C f)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    {h : ℕ → ℝ} (hh : ∀ k, u k ≠ 0 → t k * ‖u k‖ = h k) (hh0 : ∀ k, u k = 0 → h k ≤ G * t k)
    (hy : y ∈ C) {N : ℕ} (hG : ∀ k < N, ‖u k‖ ≤ G) (hN : 0 < ∑ k ∈ range N, h k) :
    f ((range N).centerMass t x) - f y ≤
      G * (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) / (2 * ∑ k ∈ range N, h k) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 (pos_of_sum_range_pos hN))
  have hhG : ∀ k < N, h k ≤ G * t k := fun k hk ↦ by
    by_cases hu0 : u k = 0
    · exact hh0 k hu0
    · rw [← hh k hu0, mul_comm G]
      exact mul_le_mul_of_nonneg_left (hG k hk) (ht k)
  have hsum : ∑ k ∈ range N, h k ≤ G * ∑ k ∈ range N, t k := by
    rw [mul_sum]
    exact sum_le_sum fun k hk ↦ hhG k (mem_range.1 hk)
  have htN : 0 < ∑ k ∈ range N, t k := by
    by_contra hle
    push Not at hle
    nlinarith [mul_le_mul_of_nonneg_left hle hG0]
  have hsq : ∑ k ∈ range N, t k ^ 2 * ‖u k‖ ^ 2 ≤ ∑ k ∈ range N, h k ^ 2 := by
    refine sum_le_sum fun k _ ↦ ?_
    by_cases hu0 : u k = 0
    · simp [hu0, sq_nonneg]
    · rw [← hh k hu0, mul_pow]
  refine (projectedSubgradient_centerMass_le_of_norm hf hu hx ht hy htN).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hD : 0 ≤ ‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, t k ^ 2 * ‖u k‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sum_nonneg fun k _ ↦ by positivity)
  calc (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, t k ^ 2 * ‖u k‖ ^ 2) * (2 * ∑ k ∈ range N, h k)
      ≤ (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) * (2 * (G * ∑ k ∈ range N, t k)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    _ = G * (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) * (2 * ∑ k ∈ range N, t k) := by ring

/-- **The ergodic `O(log k / √k)` rate with dynamic steps** [Beck, Theorem 8.28 (b)][Beck]: for
`f` convex on `C` and steps `t k = 1 / (‖u k‖ √(k + 1))` whenever `u k ≠ 0` and
`t k ≥ 1 / (G √(k + 1))` whenever `u k = 0` ([Beck]: `t k = 1 / L_f`), the weighted average
`x̄ = (∑_{k < N} t k)⁻¹ ∑_{k < N} t k x k` satisfies
`f x̄ - f y ≤ G (‖x 0 - y‖² + 1 + log N) / (2 √N)` for `N > 0`, `‖u k‖ ≤ G` for `k < N` and every
`y ∈ C`. -/
theorem projectedSubgradient_centerMass_le_of_mul_norm_eq_inv_sqrt (hf : ConvexOn ℝ C f)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k, IsProxAt (convexIndicator C) (x (k + 1)) (x k - t k • u k)) (ht : ∀ k, 0 ≤ t k)
    (hh : ∀ k : ℕ, u k ≠ 0 → t k * ‖u k‖ = 1 / √(k + 1))
    (hh0 : ∀ k : ℕ, u k = 0 → 1 / √(k + 1) ≤ G * t k) (hy : y ∈ C) {N : ℕ} (hN : 0 < N)
    (hG : ∀ k < N, ‖u k‖ ≤ G) :
    f ((range N).centerMass t x) - f y ≤ G * (‖x 0 - y‖ ^ 2 + 1 + Real.log N) / (2 * √N) := by
  have hpos : 0 < ∑ k ∈ range N, 1 / √((k : ℝ) + 1) :=
    sum_pos (fun k _ ↦ by positivity) ⟨0, mem_range.2 hN⟩
  exact (projectedSubgradient_centerMass_le_of_mul_norm_eq hf hu hx ht hh hh0 hy hG hpos).trans
    (mul_add_sum_div_le_of_inv_sqrt (sq_nonneg _) ((norm_nonneg _).trans (hG 0 hN)) hN)

end Dynamic

section StronglyConvex

/-! ### The strongly convex case -/

variable {f : H → ℝ} {C : Set H} {x u : ℕ → H} {G σ : ℝ} {y xs : H}

/-- **Quadratic growth** at a minimizer of a `σ`-strongly convex function on `C`:
`σ / 2 ‖x - x⋆‖² ≤ f x - f x⋆` for `x ∈ C` ([Beck, Theorem 5.25 (b)][Beck], there for `f + δ_C`;
Mathlib has no such lemma). -/
theorem StrongConvexOn.mul_norm_sub_sq_le_sub_of_isMinOn (hf : StrongConvexOn C σ f)
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs) {z : H} (hz : z ∈ C) :
    σ / 2 * ‖z - xs‖ ^ 2 ≤ f z - f xs := by
  have h := StrongConvexOn.sub_add_le_inner_of_hasSubgradientAt hf
    (hasSubgradientAt_coe_add_convexIndicator_zero_iff.2 ⟨hxs, hmin⟩) hz
  rw [inner_zero_left, norm_sub_rev] at h
  linarith

/-- Gauss' sum `∑_{n ≤ k} n = (k + 1) k / 2` in `ℝ`, from Mathlib's
`Finset.sum_range_id_mul_two`. -/
private theorem sum_range_succ_natCast (k : ℕ) :
    ∑ n ∈ range (k + 1), (n : ℝ) = (k + 1) * k / 2 := by
  have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (k + 1))
  rw [Nat.add_sub_cancel] at h
  push_cast at h
  linarith

/-- From `σ / 2 d² ≤ 2 G² / (σ (k + 1))` to `d ≤ 2 G / (σ √(k + 1))`. -/
private theorem le_div_sqrt_of_mul_sq_le {d : ℝ} (hd : 0 ≤ d) (hG : 0 ≤ G) (hσ : 0 < σ) {k : ℕ}
    (h : σ / 2 * d ^ 2 ≤ 2 * G ^ 2 / (σ * (k + 1))) : d ≤ 2 * G / (σ * √(k + 1)) := by
  refine (pow_le_pow_iff_left₀ hd (by positivity) two_ne_zero).1 ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- For a `σ`-strongly convex `f` and `u ∈ ∂(f + ι_C) x` with `‖u‖ ≤ G`, `f x - f y ≤ G² / (2 σ)`
for `y ∈ C`, from the strong subgradient inequality alone. -/
private theorem sub_le_of_strongConvexOn (hf : StrongConvexOn C σ f) (hσ : 0 < σ) {v z : H}
    (hv : HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) v z) (hG : ‖v‖ ≤ G)
    (hy : y ∈ C) : f z - f y ≤ G ^ 2 / (2 * σ) := by
  have h := StrongConvexOn.sub_add_le_inner_of_hasSubgradientAt hf hv hy
  have h1 := (real_inner_le_norm v (z - y)).trans
    (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (σ * ‖z - y‖ - G)]

/-- The **weighted sum (8.49) for a strongly convex function** [Beck, Theorem 8.31][Beck]: for `f`
`σ`-strongly convex on `C`, `σ > 0`, steps `t k = 2 / (σ (k + 1))` and `‖u n‖ ≤ G` for `n ≤ k`,
`∑_{n ≤ k} n (f (x n) - f y) + σ k (k + 1) / 4 ‖x (k + 1) - y‖² ≤ G² k / σ` for every `y ∈ C`. -/
theorem projectedSubgradient_sum_mul_le_of_strongConvexOn (hf : StrongConvexOn C σ f)
    (hσ : 0 < σ)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k : ℕ, IsProxAt (convexIndicator C) (x (k + 1)) (x k - (2 / (σ * (k + 1))) • u k))
    (hy : y ∈ C) (k : ℕ) (hG : ∀ n ≤ k, ‖u n‖ ≤ G) :
    ∑ n ∈ range (k + 1), n * (f (x n) - f y) + σ * k * (k + 1) / 4 * ‖x (k + 1) - y‖ ^ 2 ≤
      G ^ 2 * k / σ := by
  set b : ℕ → ℝ := fun n ↦ σ * n * (n - 1) / 4 * ‖x n - y‖ ^ 2 with hb
  have hstep : ∀ n ≤ k,
      (n : ℝ) * (f (x n) - f y) ≤ b n - b (n + 1) + G ^ 2 / σ * (n / (n + 1)) := by
    intro n hn
    set T : ℝ := 2 / (σ * (n + 1)) with hT
    have hT0 : 0 ≤ T := by positivity
    have h := projectedSubgradient_norm_sub_sq_le_of_strongConvexOn hf (hu n) (hx n) hT0 hy
    have hc : 0 ≤ σ * n * (n + 1) / 4 := by positivity
    have h' := mul_le_mul_of_nonneg_left h hc
    have key : σ * n * (n + 1) / 4 * ((1 - σ * T) * ‖x n - y‖ ^ 2 - 2 * T * (f (x n) - f y) +
          T ^ 2 * ‖u n‖ ^ 2) = (σ * n * (n + 1) / 4 * (1 - σ * T)) * ‖x n - y‖ ^ 2 -
          (σ * n * (n + 1) / 4 * (2 * T)) * (f (x n) - f y) +
          (σ * n * (n + 1) / 4 * T ^ 2) * ‖u n‖ ^ 2 := by ring
    have e1 : σ * n * (n + 1) / 4 * (1 - σ * T) = σ * n * (n - 1) / 4 := by
      rw [hT]; field_simp; ring
    have e2 : σ * n * (n + 1) / 4 * (2 * T) = n := by rw [hT]; field_simp; ring
    have e3 : σ * n * (n + 1) / 4 * T ^ 2 = n / (σ * (n + 1)) := by
      rw [hT]; field_simp; ring
    rw [key, e1, e2, e3] at h'
    have hg : ‖u n‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG n hn) 2
    have hnn : 0 ≤ (n : ℝ) / (σ * (n + 1)) := by positivity
    have e4 : G ^ 2 / σ * (n / (n + 1)) = n / (σ * (n + 1)) * G ^ 2 := by field_simp
    have e5 : b (n + 1) = σ * n * (n + 1) / 4 * ‖x (n + 1) - y‖ ^ 2 := by
      simp only [hb]; push_cast; ring
    rw [e5, e4]
    simp only [hb]
    nlinarith [mul_le_mul_of_nonneg_left hg hnn]
  -- `∑_{n ≤ k} n / (n + 1) ≤ k`: the term `n = 0` vanishes, the other `k` terms are at most `1`
  have hfrac : ∑ n ∈ range (k + 1), (n : ℝ) / (n + 1) ≤ k := by
    rw [sum_range_succ']
    have := sum_le_card_nsmul (range k) (fun i ↦ ((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) + 1)) 1
      fun i _ ↦ (div_le_one (by positivity)).2 (by linarith)
    simpa using this
  have h := sum_le_sum fun n (hn : n ∈ range (k + 1)) ↦
    hstep n (Nat.lt_succ_iff.1 (mem_range.1 hn))
  rw [sum_add_distrib, sum_range_sub' b, ← mul_sum] at h
  have hb0 : b 0 = 0 := by simp [hb]
  have hbk : b (k + 1) = σ * k * (k + 1) / 4 * ‖x (k + 1) - y‖ ^ 2 := by
    simp only [hb]; push_cast; ring
  have := mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ G ^ 2 / σ)
  rw [hb0, hbk] at h
  have e : G ^ 2 / σ * k = G ^ 2 * k / σ := by ring
  linarith

/-- **The `O(1 / k)` rate of the best value for a strongly convex function**
[Beck, Theorem 8.31 (a)][Beck], (8.44): for `f` `σ`-strongly convex on `C`, `σ > 0`, steps
`t k = 2 / (σ (k + 1))` and `‖u n‖ ≤ G` for `n ≤ k`, every best iterate `x m` among
`x 0, …, x k` satisfies `f (x m) - f y ≤ 2 G² / (σ (k + 1))`, for every `y ∈ C`. Beck's proof
divides by `∑_{n ≤ k} n`, which is `0` for `k = 0`; the bound holds there as well, since
`f (x 0) - f y ≤ G² / (2 σ)` by the strong subgradient inequality. -/
theorem projectedSubgradient_best_le_of_strongConvexOn (hf : StrongConvexOn C σ f)
    (hσ : 0 < σ)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k : ℕ, IsProxAt (convexIndicator C) (x (k + 1)) (x k - (2 / (σ * (k + 1))) • u k))
    (hy : y ∈ C) (k : ℕ) (hG : ∀ n ≤ k, ‖u n‖ ≤ G) {m : ℕ}
    (hm : ∀ n ≤ k, f (x m) ≤ f (x n)) :
    f (x m) - f y ≤ 2 * G ^ 2 / (σ * (k + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 := sub_le_of_strongConvexOn hf hσ (hu 0) (hG 0 le_rfl) hy
    have h1 : G ^ 2 / (2 * σ) ≤ 2 * G ^ 2 / (σ * ((0 : ℕ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [mul_nonneg (sq_nonneg G) hσ.le]
    linarith [hm 0 le_rfl]
  have hsum := sum_range_succ_natCast k
  have hpos : 0 < ∑ n ∈ range (k + 1), (n : ℝ) := by
    rw [hsum]; have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have h := projectedSubgradient_sum_mul_le_of_strongConvexOn hf hσ hu hx hy k hG
  have h2 : 2 * ∑ n ∈ range (k + 1), (n : ℝ) * (f (x n) - f y) ≤ 2 * (G ^ 2 * k / σ) := by
    have : 0 ≤ σ * k * (k + 1) / 4 * ‖x (k + 1) - y‖ ^ 2 := by positivity
    linarith
  refine (le_div_of_two_mul_sum_mul_le (t := fun n ↦ (n : ℝ)) (e := fun n ↦ f (x n) - f y)
    (fun n ↦ Nat.cast_nonneg n) hpos h2 fun n hn ↦ ?_).trans (le_of_eq ?_)
  · linarith [hm n (Nat.lt_succ_iff.1 hn)]
  · rw [hsum]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp

/-- **The `O(1 / √k)` distance of the best iterate to the minimizer for a strongly convex
function** [Beck, Theorem 8.31 (a)][Beck], (8.44) and (8.45): under the hypotheses of
`ConvexAnalysis.projectedSubgradient_best_le_of_strongConvexOn`, for the minimizer `x⋆` of `f` on
`C` every best iterate `x m` among `x 0, …, x k` satisfies `f (x m) - f x⋆ ≤ 2 G² / (σ (k + 1))`
and `‖x m - x⋆‖ ≤ 2 G / (σ √(k + 1))`. -/
theorem projectedSubgradient_best_le_and_norm_sub_le_of_strongConvexOn
    (hf : StrongConvexOn C σ f) (hσ : 0 < σ)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k : ℕ, IsProxAt (convexIndicator C) (x (k + 1)) (x k - (2 / (σ * (k + 1))) • u k))
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs) (k : ℕ) (hG : ∀ n ≤ k, ‖u n‖ ≤ G) {m : ℕ}
    (hm : ∀ n ≤ k, f (x m) ≤ f (x n)) :
    f (x m) - f xs ≤ 2 * G ^ 2 / (σ * (k + 1)) ∧ ‖x m - xs‖ ≤ 2 * G / (σ * √(k + 1)) := by
  have hle := projectedSubgradient_best_le_of_strongConvexOn hf hσ hu hx hxs k hG hm
  have hq := StrongConvexOn.mul_norm_sub_sq_le_sub_of_isMinOn hf hxs hmin
    (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu m)).1
  exact ⟨hle, le_div_sqrt_of_mul_sq_le (norm_nonneg _)
    ((norm_nonneg _).trans (hG 0 (Nat.zero_le k))) hσ (hq.trans hle)⟩

/-- **The ergodic `O(1 / k)` rate for a strongly convex function** [Beck, Theorem 8.31 (b)][Beck],
(8.46): under the hypotheses of `ConvexAnalysis.projectedSubgradient_best_le_of_strongConvexOn`,
for `k > 0` the average `x̄ = ∑_{n ≤ k} 2 n / (k (k + 1)) x n` (`Finset.centerMass` with weights
`n`) satisfies `f x̄ - f y ≤ 2 G² / (σ (k + 1))` for every `y ∈ C`. ([Beck] states it for all
`k ≥ 0`; for `k = 0` the weights are not defined.) -/
theorem projectedSubgradient_centerMass_le_of_strongConvexOn (hf : StrongConvexOn C σ f)
    (hσ : 0 < σ)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k : ℕ, IsProxAt (convexIndicator C) (x (k + 1)) (x k - (2 / (σ * (k + 1))) • u k))
    (hy : y ∈ C) {k : ℕ} (hk : 0 < k) (hG : ∀ n ≤ k, ‖u n‖ ≤ G) :
    f ((range (k + 1)).centerMass (fun n ↦ (n : ℝ)) x) - f y ≤ 2 * G ^ 2 / (σ * (k + 1)) := by
  have hsum := sum_range_succ_natCast k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < ∑ n ∈ range (k + 1), (n : ℝ) := by rw [hsum]; positivity
  have hJ := ConvexOn.sum_mul_sub_le_of_centerMass (strongConvexOn_zero.1 (hf.mono hσ.le))
    (fun n _ ↦ Nat.cast_nonneg n) hpos
    (fun n _ ↦ (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu n)).1) y
  have h := projectedSubgradient_sum_mul_le_of_strongConvexOn hf hσ hu hx hy k hG
  have hd : 0 ≤ σ * k * (k + 1) / 4 * ‖x (k + 1) - y‖ ^ 2 := by positivity
  rw [hsum] at hJ
  -- `(k + 1) k / 2 · d ≤ G² k / σ`, so `d (k + 1) σ ≤ 2 G²`
  set d := f ((range (k + 1)).centerMass (fun n ↦ (n : ℝ)) x) - f y
  have h3 : (k + 1) * k / 2 * d ≤ G ^ 2 * k / σ := by linarith
  have h4 : (k + 1) * k * d * σ ≤ 2 * G ^ 2 * k := by
    rw [le_div_iff₀ hσ] at h3
    linarith
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by linarith : (k : ℝ) * (d * (σ * (k + 1))) ≤ k * (2 * G ^ 2)) hk'

/-- **The `O(1 / √k)` distance of the ergodic average to the minimizer for a strongly convex
function** [Beck, Theorem 8.31 (b)][Beck], (8.47): under the hypotheses of
`ConvexAnalysis.projectedSubgradient_centerMass_le_of_strongConvexOn`, for the minimizer `x⋆` of
`f` on `C`, `‖x̄ - x⋆‖ ≤ 2 G / (σ √(k + 1))`. -/
theorem norm_projectedSubgradient_centerMass_sub_le_of_strongConvexOn
    (hf : StrongConvexOn C σ f) (hσ : 0 < σ)
    (hu : ∀ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) (u k) (x k))
    (hx : ∀ k : ℕ, IsProxAt (convexIndicator C) (x (k + 1)) (x k - (2 / (σ * (k + 1))) • u k))
    (hxs : xs ∈ C) (hmin : IsMinOn f C xs) {k : ℕ} (hk : 0 < k) (hG : ∀ n ≤ k, ‖u n‖ ≤ G) :
    ‖(range (k + 1)).centerMass (fun n ↦ (n : ℝ)) x - xs‖ ≤ 2 * G / (σ * √(k + 1)) := by
  have hxC n := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu n)).1
  have hpos : 0 < ∑ n ∈ range (k + 1), (n : ℝ) :=
    sum_pos' (fun n _ ↦ Nat.cast_nonneg n) ⟨k, self_mem_range_succ k, by exact_mod_cast hk⟩
  have hmem : (range (k + 1)).centerMass (fun n ↦ (n : ℝ)) x ∈ C :=
    hf.1.centerMass_mem (fun n _ ↦ Nat.cast_nonneg n) hpos fun n _ ↦ hxC n
  have hq := StrongConvexOn.mul_norm_sub_sq_le_sub_of_isMinOn hf hxs hmin hmem
  exact le_div_sqrt_of_mul_sq_le (norm_nonneg _) ((norm_nonneg _).trans (hG 0 (Nat.zero_le k))) hσ
    (hq.trans (projectedSubgradient_centerMass_le_of_strongConvexOn hf hσ hu hx hxs hk hG))

end StronglyConvex

end ConvexAnalysis
