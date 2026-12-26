/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ProjectedSubgradient

/-!
# The incremental projected subgradient method

The incremental projected subgradient method minimizes a finite sum `F = ∑ i, f i` on a convex set
`C`. A cycle passes once through all components: it starts at `z 0 = x k`, takes the steps
`z (i + 1) = P_C (z i - t k u i)` with a subgradient `u i` of one component at `z i`, and ends at
`x (k + 1) = z m`. The step size `t k` is constant within a cycle. This file proves the inequality
for one cycle, and from it the bounds on the best value of `F` for general and constant steps,
convergence for diminishing steps, and the `O(1 / √k)` rate on a bounded set.

## Main definitions

* `ConvexAnalysis.IsIncrementalSubgradientRun f C e t x z u`: the iterates `x`, subiterates `z` and
  subgradients `u` of the method, where `e k : Fin m ≃ ι` is the order of the components in the
  `k`-th cycle.

## Main statements

Let `L i` bound the subgradients of `f i` that are used, and the slope of `f i` between `x k` and
the subiterate at which its subgradient is taken; `Λ = ∑ i, L i`.

* `ConvexAnalysis.IsIncrementalSubgradientRun.norm_sub_sq_le`: the **fundamental inequality**
  `‖x (k + 1) - y‖² ≤ ‖x k - y‖² - 2 t k (F (x k) - F y) + t k² Λ²` for every `y ∈ C`
  [Beck, Lemma 8.39][Beck].
* `ConvexAnalysis.IsIncrementalSubgradientRun.bestValue_sub_le` and
  `ConvexAnalysis.IsIncrementalSubgradientRun.bestValue_sub_le_of_const`: the best value for general
  and for constant steps.
* `ConvexAnalysis.IsIncrementalSubgradientRun.tendsto_bestValue`: the best value converges to the
  infimum if `∑ t k² / ∑ t k → 0` [Beck, Theorem 8.40 (a)][Beck].
* `ConvexAnalysis.IsIncrementalSubgradientRun.bestValue_sub_le_of_bounded`: the **`O(1 / √k)` rate**
  on a bounded set [Beck, Theorem 8.40 (b)][Beck].
* `ConvexAnalysis.exists_isIncrementalSubgradientRun`: runs exist from every start, for every
  order of the components and all steps, if each `f i + ι_{D i}` has a subgradient at every point
  of `C`, where `C ⊆ D i`.
* `ConvexAnalysis.IsIncrementalSubgradientRun.norm_le_of_forall_norm_le` and
  `ConvexAnalysis.IsIncrementalSubgradientRun.norm_le_of_lipschitzOnWith`: the two bounds hold if
  the subgradients of `f i + ι_{D i}` at the points of `C` are bounded, or if `f i` is Lipschitz on
  an open `D i ⊇ C`.

## Implementation notes

**The two bounds.** The proof uses two properties of the components along the run:
`‖u k i‖ ≤ L i` for the subgradients taken at the subiterates `z k i`, and
`f i (x k) - f i (z k i) ≤ L i ‖x k - z k i‖`, which compares the values at `x k` and at the
subiterate. Neither follows from the other: the first says nothing about `f i` at `x k`, where the
method may take no subgradient of `f i`, and a subgradient of `f i + ι_C` can be arbitrarily large
at the boundary of `C`. Both concern only points of the run, so a run that stays bounded in an
unbounded `C` is covered. The second is of the kind of condition (3.4) of [Bertsekas2015], which is
also about the points of a cycle, with one constant for all components.

**Beck's assumptions.** In [Beck, Assumption 8.38][Beck] the `f i` are extended valued with
`C ⊆ int (dom f i)`. Here such a function is any real function that agrees with it on
`D i = dom (f i)`, and its subgradients are those of `f i + ι_{D i}`. That these exist at the points
of `C` gives the runs (`ConvexAnalysis.exists_isIncrementalSubgradientRun`); that they are moreover
bounded by `L` there gives the two bounds
(`ConvexAnalysis.IsIncrementalSubgradientRun.norm_le_of_forall_norm_le`). For real valued functions
with subgradients on the whole space take `D i = univ`; `D i = C` is the weakest condition for runs,
but the bound on all subgradients then fails at the boundary of `C`.

**Constants.** With one bound `L` for `m` components, `Λ² = m² L²` is Beck's constant. [Beck] takes
the lemma from Nedić and Bertsekas [NedicBertsekas2001a]; their paper [NedicBertsekas2001] studies
many variants of the method. The estimate for every `y ∈ C` is also in
[Bertsekas2015, Proposition 3.1][Bertsekas2015], with the constant `(4 + 1 / m) m² c²` for
incremental proximal methods, whose components are sums of two functions with the bound `c` for
each.

**Order of the components.** The proof treats each cycle alone, so the order may change from cycle
to cycle; `e k = Equiv.refl _` for all `k` is Beck's cyclic order.

**Projections and subgradients** are as in `ProjectedSubgradient.lean`: subgradients of `f i + ι_C`,
which include those of `f i`, and nearest points of `C`, for which no completeness is needed.
Completeness is used only for the existence of runs.

**Mathlib** has no subgradient methods, and no open pull request proposes one (searched on
2026-12-26 for incremental subgradient and subgradient method). optlib has the subgradient method
for one function. ReasBook (branch `v4.30.0`) has [Beck, Lemma 8.39 and Theorem 8.40][Beck] for a
minimizer, with one bound `L` and the cyclic order, the lemma in finite dimension. No proof was
adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Section 8.4.
* [A. Nedić, D. P. Bertsekas, *Convergence Rate of Incremental Subgradient
  Algorithms*][NedicBertsekas2001a], in: Stochastic Optimization: Algorithms and Applications, 2001.
* [A. Nedić, D. P. Bertsekas, *Incremental Subgradient Methods for Nondifferentiable
  Optimization*][NedicBertsekas2001], SIAM J. Optim. 12 (2001).
* [D. P. Bertsekas, *Incremental Gradient, Subgradient, and Proximal Methods for Convex
  Optimization: A Survey*][Bertsekas2015], arXiv:1507.01030, Section 3.

## Tags

incremental subgradient method, projected subgradient method, finite sum, cyclic order, rate of
convergence
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} {m : ℕ}

/-- One cycle: `m` projected subgradient steps with step size `τ` on the functions `h i`, from
`z 0` to `z m`. The second part bounds the length of the cycle. -/
private theorem cycle_le {C : Set H} {τ : ℝ} (hC : Convex ℝ C) (hτ : 0 ≤ τ) {y : H} (hy : y ∈ C)
    {h : Fin m → H → ℝ} {l : Fin m → ℝ} {z : Fin (m + 1) → H} {u : Fin m → H}
    (hu : ∀ i, HasSubgradientAt ((fun y ↦ (h i y : EReal)) + convexIndicator C) (u i)
      (z i.castSucc))
    (hz : ∀ i : Fin m, IsProxAt (convexIndicator C) (z i.succ) (z i.castSucc - τ • u i))
    (hl : ∀ i, ‖u i‖ ≤ l i)
    (hh : ∀ i, h i (z 0) - h i (z i.castSucc) ≤ l i * ‖z 0 - z i.castSucc‖) :
    ‖z (Fin.last m) - y‖ ^ 2 ≤ ‖z 0 - y‖ ^ 2 - 2 * τ * ∑ i, (h i (z 0) - h i y) +
        τ ^ 2 * (∑ i, l i) ^ 2 ∧
      ‖z 0 - z (Fin.last m)‖ ≤ τ * ∑ i, l i := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (h := fun i ↦ h i.castSucc) (l := fun i ↦ l i.castSucc)
      (z := fun i ↦ z i.castSucc) (u := fun i ↦ u i.castSucc) (fun i ↦ hu i.castSucc)
      (fun i ↦ hz i.castSucc) (fun i ↦ hl i.castSucc) fun i ↦ hh i.castSucc
    rw [Fin.castSucc_zero] at h1 h2
    set i := Fin.last m
    set v := z i.castSucc
    have hv : v ∈ C := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hu i)).1
    have h3 := projectedSubgradient_norm_sub_sq_le hC (hu i) (hz i) hτ hy
    have h0 : 0 ≤ l i := (norm_nonneg _).trans (hl i)
    have h4 : τ * h i (z 0) - τ * h i v ≤ τ * (l i * (τ * ∑ j : Fin m, l j.castSucc)) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left ((hh i).trans (mul_le_mul_of_nonneg_left h2 h0)) hτ
    have h5 : τ ^ 2 * ‖u i‖ ^ 2 ≤ τ ^ 2 * l i ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hl i) 2) (sq_nonneg _)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ← Fin.succ_last]
    refine ⟨by nlinarith, ?_⟩
    have h6 : ‖v - z i.succ‖ ≤ τ * l i := by
      have h7 := projectedSubgradient_norm_sub_sq_le hC (hu i) (hz i) hτ hv
      rw [sub_self, norm_zero, sub_self, mul_zero, sub_zero, zero_pow two_ne_zero, zero_add,
        ← mul_pow] at h7
      rw [norm_sub_rev]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _)) two_ne_zero).1 h7
        |>.trans (mul_le_mul_of_nonneg_left (hl i) hτ)
    calc ‖z 0 - z i.succ‖ ≤ ‖z 0 - v‖ + ‖v - z i.succ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add h2 h6

/-- A run of the **incremental projected subgradient method** [Beck, Section 8.4][Beck] for
`∑ i, f i` on `C` with steps `t`: the cycle `k` starts at `z k 0 = x k`, its `i`-th step
`z k (i + 1) = P_C (z k i - t k u k i)` uses a subgradient `u k i` of the component `f (e k i)` at
`z k i`, and it ends at `x (k + 1)`. The bijection `e k` is the order of the components in this
cycle; [Beck] takes the same order in each cycle. -/
structure IsIncrementalSubgradientRun (f : ι → H → ℝ) (C : Set H) (e : ℕ → Fin m ≃ ι) (t : ℕ → ℝ)
    (x : ℕ → H) (z : ℕ → Fin (m + 1) → H) (u : ℕ → Fin m → H) : Prop where
  /-- The start lies in `C`. -/
  mem_zero : x 0 ∈ C
  /-- A cycle starts at the current iterate. -/
  zero_eq : ∀ k, z k 0 = x k
  /-- The last subiterate is the next iterate. -/
  last_eq : ∀ k, z k (Fin.last m) = x (k + 1)
  /-- `u k i` is a subgradient of the `i`-th component of the cycle at the current subiterate. -/
  hasSubgradientAt : ∀ k i, HasSubgradientAt
    ((fun y ↦ (f (e k i) y : EReal)) + convexIndicator C) (u k i) (z k i.castSucc)
  /-- The next subiterate is the nearest point of `C` to the subgradient step. -/
  isProxAt : ∀ k (i : Fin m),
    IsProxAt (convexIndicator C) (z k i.succ) (z k i.castSucc - t k • u k i)

/-! ### Conditions that give the bounds -/

/-- If `f + ι_C` has a subgradient of norm at most `L` at `x`, then `f x - f w ≤ L ‖x - w‖` for
every `w ∈ C`. For a subgradient of `f` itself take `C = univ`
(`ConvexAnalysis.hasSubgradientAt_coe_add_convexIndicator_univ_iff`). -/
theorem sub_le_mul_norm_sub_of_norm_le {f : H → ℝ} {C : Set H} {x v w : H} {L : ℝ}
    (hv : HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) v x) (hL : ‖v‖ ≤ L)
    (hw : w ∈ C) : f x - f w ≤ L * ‖x - w‖ :=
  (sub_le_inner_of_hasSubgradientAt_coe_add_convexIndicator hv hw).trans
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))

/-- A subgradient of `f + ι_D` at a point of `C ⊆ D` is a subgradient of `f + ι_C`. -/
theorem HasSubgradientAt.coe_add_convexIndicator_mono {f : H → ℝ} {C D : Set H} {x v : H}
    (hv : HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator D) v x) (hCD : C ⊆ D)
    (hx : x ∈ C) : HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator C) v x :=
  hasSubgradientAt_coe_add_convexIndicator_iff_forall.2
    ⟨hx, fun y hy ↦ (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 hv).2 y (hCD hy)⟩

namespace IsIncrementalSubgradientRun

variable {f : ι → H → ℝ} {C : Set H} {e : ℕ → Fin m ≃ ι} {t : ℕ → ℝ} {x : ℕ → H}
  {z : ℕ → Fin (m + 1) → H} {u : ℕ → Fin m → H} {L : ι → ℝ} {y : H}

/-- The iterates lie in `C`. -/
theorem mem (h : IsIncrementalSubgradientRun f C e t x z u) (k : ℕ) : x k ∈ C := by
  induction k with
  | zero => exact h.mem_zero
  | succ k ih =>
    rcases m with _ | m
    · rw [← h.last_eq, show Fin.last 0 = 0 from rfl, h.zero_eq]
      exact ih
    · rw [← h.last_eq, ← Fin.succ_last]
      exact ((isProxAt_convexIndicator_iff ⟨x 0, h.mem_zero⟩).1 (h.isProxAt k _)).1

/-- The subiterates lie in `C`. -/
theorem mem_subiterate (h : IsIncrementalSubgradientRun f C e t x z u) (k : ℕ) (i : Fin (m + 1)) :
    z k i ∈ C := by
  cases i using Fin.cases with
  | zero => exact h.zero_eq k ▸ h.mem k
  | succ i => exact ((isProxAt_convexIndicator_iff ⟨x 0, h.mem_zero⟩).1 (h.isProxAt k i)).1

/-- **Both bounds from bounded subgradients** [Beck, Assumption 8.38][Beck]: let `C ⊆ D i`, and at
each point of `C` let `f i + ι_{D i}` have a subgradient and all its subgradients have norm at most
`L i`. If the method uses such subgradients, both bounds needed below hold. For an extended valued
`f i` as in [Beck], `D i` is its domain. -/
theorem norm_le_of_forall_norm_le (h : IsIncrementalSubgradientRun f C e t x z u) {D : ι → Set H}
    (hCD : ∀ i, C ⊆ D i)
    (hne : ∀ i, ∀ y ∈ C,
      (subdifferential ((fun w ↦ (f i w : EReal)) + convexIndicator (D i)) y).Nonempty)
    (hb : ∀ i, ∀ y ∈ C, ∀ v,
      HasSubgradientAt ((fun w ↦ (f i w : EReal)) + convexIndicator (D i)) v y → ‖v‖ ≤ L i)
    (hu : ∀ k i, HasSubgradientAt
      ((fun w ↦ (f (e k i) w : EReal)) + convexIndicator (D (e k i))) (u k i) (z k i.castSucc)) :
    (∀ k i, ‖u k i‖ ≤ L (e k i)) ∧
      ∀ k i, f (e k i) (x k) - f (e k i) (z k i.castSucc) ≤
        L (e k i) * ‖x k - z k i.castSucc‖ :=
  ⟨fun k i ↦ hb _ _ (h.mem_subiterate k _) _ (hu k i), fun k i ↦
    let ⟨v, hv⟩ := hne (e k i) (x k) (h.mem k)
    sub_le_mul_norm_sub_of_norm_le hv (hb _ _ (h.mem k) v hv) (hCD _ (h.mem_subiterate k _))⟩

/-- **Both bounds from a Lipschitz condition**: if every `f i` is `K i`-Lipschitz on an open
`D i ⊇ C` and `u k i` is a subgradient of `f (e k i) + ι_{D (e k i)}`, both bounds needed below hold
with `L i = K i`. -/
theorem norm_le_of_lipschitzOnWith (h : IsIncrementalSubgradientRun f C e t x z u) {K : ι → ℝ≥0}
    {D : ι → Set H} (hD : ∀ i, IsOpen (D i)) (hCD : ∀ i, C ⊆ D i)
    (hK : ∀ i, LipschitzOnWith (K i) (f i) (D i))
    (hu : ∀ k i, HasSubgradientAt
      ((fun w ↦ (f (e k i) w : EReal)) + convexIndicator (D (e k i))) (u k i) (z k i.castSucc)) :
    (∀ k i, ‖u k i‖ ≤ K (e k i)) ∧
      ∀ k i, f (e k i) (x k) - f (e k i) (z k i.castSucc) ≤
        K (e k i) * ‖x k - z k i.castSucc‖ :=
  ⟨fun k i ↦ LipschitzOnWith.norm_le_of_hasSubgradientAt_add_convexIndicator
      ((hD _).mem_nhds (hCD _ (h.mem_subiterate k _))) (hK _) (hu k i), fun k i ↦ by
    rw [← dist_eq_norm]
    exact (le_abs_self _).trans ((hK _).dist_le_mul _ (hCD _ (h.mem k)) _
      (hCD _ (h.mem_subiterate k _)))⟩

/-- `ConvexAnalysis.IsIncrementalSubgradientRun.norm_le_of_lipschitzOnWith` for functions that are
Lipschitz on the whole space and their subgradients. -/
theorem norm_le_of_lipschitzWith (h : IsIncrementalSubgradientRun f C e t x z u) {K : ι → ℝ≥0}
    (hK : ∀ i, LipschitzWith (K i) (f i))
    (hu : ∀ k i, HasSubgradientAt (fun y ↦ (f (e k i) y : EReal)) (u k i) (z k i.castSucc)) :
    (∀ k i, ‖u k i‖ ≤ K (e k i)) ∧
      ∀ k i, f (e k i) (x k) - f (e k i) (z k i.castSucc) ≤
        K (e k i) * ‖x k - z k i.castSucc‖ :=
  h.norm_le_of_lipschitzOnWith (D := fun _ ↦ univ) (fun _ ↦ isOpen_univ) (fun _ ↦ subset_univ _)
    (fun i ↦ (hK i).lipschitzOnWith)
    fun k i ↦ hasSubgradientAt_coe_add_convexIndicator_univ_iff.2 (hu k i)

section Bounds

variable [Fintype ι] (h : IsIncrementalSubgradientRun f C e t x z u) (hC : Convex ℝ C)
  (hL : ∀ k i, ‖u k i‖ ≤ L (e k i))
  (hf : ∀ k i, f (e k i) (x k) - f (e k i) (z k i.castSucc) ≤ L (e k i) * ‖x k - z k i.castSucc‖)
  (ht : ∀ k, 0 ≤ t k)

include h hC hL hf ht

/-- The **fundamental inequality of the incremental projected subgradient method**, more general
than [Beck, Lemma 8.39][Beck]: for every `y ∈ C`,
`‖x (k + 1) - y‖² ≤ ‖x k - y‖² - 2 t k (∑ i, f i (x k) - ∑ i, f i y) + t k² (∑ i, L i)²`, if
`‖u k i‖ ≤ L i` and `f i (x k) - f i (z k i) ≤ L i ‖x k - z k i‖` for the component `i` of each step
and the subiterate `z k i` at which its subgradient `u k i` is taken. [Beck] has a minimizer `y`,
one bound `L` for all subgradients on `C`, for which `(∑ i, L i)² = m² L²`, and the same order in
each cycle. -/
theorem norm_sub_sq_le (hy : y ∈ C) (k : ℕ) :
    ‖x (k + 1) - y‖ ^ 2 ≤ ‖x k - y‖ ^ 2 - 2 * t k * (∑ i, f i (x k) - ∑ i, f i y) +
      t k ^ 2 * (∑ i, L i) ^ 2 := by
  have h1 := (cycle_le (h := fun i ↦ f (e k i)) (l := fun i ↦ L (e k i)) hC (ht k) hy
    (h.hasSubgradientAt k) (h.isProxAt k) (hL k)
    (fun i ↦ by rw [h.zero_eq]; exact hf k i)).1
  rwa [h.zero_eq, h.last_eq, (e k).sum_comp (fun i ↦ f i (x k) - f i y), (e k).sum_comp L,
    sum_sub_distrib] at h1

/-- The summed inequality: `2 ∑_{k < N} t k (F (x k) - F y) ≤ ‖x 0 - y‖² + Λ² ∑_{k < N} t k²` for
`F = ∑ i, f i`, `Λ = ∑ i, L i` and every `y ∈ C`. -/
theorem two_mul_sum_le (hy : y ∈ C) (N : ℕ) :
    2 * ∑ k ∈ range N, t k * (∑ i, f i (x k) - ∑ i, f i y) ≤
      ‖x 0 - y‖ ^ 2 + (∑ i, L i) ^ 2 * ∑ k ∈ range N, t k ^ 2 := by
  have h1 : 2 * ∑ k ∈ range N, t k * (∑ i, f i (x k) - ∑ i, f i y) -
      (∑ i, L i) ^ 2 * ∑ k ∈ range N, t k ^ 2 ≤ ‖x 0 - y‖ ^ 2 - ‖x N - y‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact (sum_le_sum fun k _ ↦ by linarith [h.norm_sub_sq_le hC hL hf ht hy k]).trans_eq
      (sum_range_sub' (fun k ↦ ‖x k - y‖ ^ 2) N)
  linarith [sq_nonneg ‖x N - y‖]

/-- **The best value of the incremental method** (from the proof of
[Beck, Theorem 8.40][Beck]): for every `y ∈ C`,
`min_{k ≤ N} F (x k) - F y ≤ (‖x 0 - y‖² + Λ² ∑_{k ≤ N} t k²) / (2 ∑_{k ≤ N} t k)`, where
`F = ∑ i, f i` and `Λ = ∑ i, L i`. -/
theorem bestValue_sub_le (hy : y ∈ C) {N : ℕ} (htN : 0 < ∑ k ∈ range (N + 1), t k) :
    bestValue (fun w ↦ ∑ i, f i w) x N - ∑ i, f i y ≤
      (‖x 0 - y‖ ^ 2 + (∑ i, L i) ^ 2 * ∑ k ∈ range (N + 1), t k ^ 2) /
        (2 * ∑ k ∈ range (N + 1), t k) := by
  obtain ⟨j, -, hj⟩ := exists_le_and_apply_eq_bestValue (fun w ↦ ∑ i, f i w) x N
  rw [← hj]
  refine le_div_of_two_mul_sum_mul_le (e := fun k ↦ ∑ i, f i (x k) - ∑ i, f i y) ht htN
    (h.two_mul_sum_le hC hL hf ht hy _) fun k hk ↦ sub_le_sub_right ?_ _
  exact hj.trans_le (bestValue_le (f := fun w ↦ ∑ i, f i w) (Nat.lt_succ_iff.1 hk))

omit ht in
/-- **Constant steps** `t k = τ > 0`: for every `y ∈ C`,
`min_{k ≤ N} F (x k) - F y ≤ ‖x 0 - y‖² / (2 τ (N + 1)) + Λ² τ / 2`, where `F = ∑ i, f i` and
`Λ = ∑ i, L i`. -/
theorem bestValue_sub_le_of_const {τ : ℝ} (hτ : 0 < τ) (htτ : ∀ k, t k = τ) (hy : y ∈ C) (N : ℕ) :
    bestValue (fun w ↦ ∑ i, f i w) x N - ∑ i, f i y ≤
      ‖x 0 - y‖ ^ 2 / (2 * τ * (N + 1)) + (∑ i, L i) ^ 2 * τ / 2 := by
  have ht : ∀ k, 0 ≤ t k := fun k ↦ htτ k ▸ hτ.le
  have hs : ∑ k ∈ range (N + 1), t k = (N + 1) * τ := by simp [htτ]
  refine (h.bestValue_sub_le hC hL hf ht hy (by rw [hs]; positivity)).trans_eq ?_
  rw [hs]
  simp only [htτ, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Convergence of the best value of the incremental method** [Beck, Theorem 8.40 (a)][Beck]: if
`∑_{k < N} t k² / ∑_{k < N} t k → 0` for steps `t k ≥ 0`, not all `0`, then
`min_{k ≤ N} ∑ i, f i (x k)` converges to the infimum `p` of `∑ i, f i` on `C`, if it is finite.
[Beck] assumes positive steps and that the infimum is attained. For steps with `t k → 0` and
`∑ t k = ∞` the condition holds (`ConvexAnalysis.tendsto_sum_sq_div_sum_of_tendsto_zero`). -/
theorem tendsto_bestValue {p : ℝ} (hp : IsGLB ((fun w ↦ ∑ i, f i w) '' C) p) (htk : ∃ k, 0 < t k)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0)) :
    Tendsto (bestValue (fun w ↦ ∑ i, f i w) x) atTop (𝓝 p) := by
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun N ↦ hb.trans_le
    (le_bestValue (fun y hy ↦ hp.1 (mem_image_of_mem _ hy)) h.mem N), fun b hb ↦ ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyb⟩ := (isGLB_lt_iff hp).1 hb
  have hsum := tendsto_sum_atTop_of_tendsto_sum_sq_div ht htk hdiv
  have h1 : Tendsto (fun N ↦ (‖x 0 - y‖ ^ 2 + (∑ i, L i) ^ 2 * ∑ k ∈ range N, t k ^ 2) /
      (2 * ∑ k ∈ range N, t k)) atTop (𝓝 0) := by
    have h2 := ((tendsto_const_nhds (x := ‖x 0 - y‖ ^ 2 / 2)).div_atTop hsum).add
      (hdiv.const_mul ((∑ i, L i) ^ 2 / 2))
    rw [mul_zero, add_zero] at h2
    exact h2.congr fun N ↦ by ring
  filter_upwards [((tendsto_add_atTop_iff_nat 1).2 h1).eventually (gt_mem_nhds (sub_pos.2 hyb)),
    ((tendsto_add_atTop_iff_nat 1).2 hsum).eventually_gt_atTop 0] with N hN hpos
  linarith [h.bestValue_sub_le hC hL hf ht hy hpos]

omit ht in
/-- **The `O(1 / √k)` rate of the incremental method on a bounded set**, sharper than
[Beck, Theorem 8.40 (b)][Beck]: let `y ∈ C`, `‖a - y‖² ≤ 2 Θ` for `a ∈ C`, `Λ = ∑ i, L i > 0`
and `t n = √Θ / (Λ √(n + 1))`. Then for `k ≥ 1`,
`min_{n ≤ k} F (x n) - F y ≤ (2 + log 3) Λ √Θ / √(k + 1)` for `F = ∑ i, f i`. [Beck] has the larger
bound `2 (2 + log 3) m L √Θ / √(k + 2)`, for `k ≥ 2`, `L i = L`, a compact `C`, a minimizer `y`
and `‖a - b‖² ≤ 2 Θ` for all `a, b ∈ C`. -/
theorem bestValue_sub_le_of_bounded {Θ : ℝ} (hΘ : ∀ a ∈ C, ‖a - y‖ ^ 2 ≤ 2 * Θ)
    (hΛ : 0 < ∑ i, L i) (htn : ∀ n : ℕ, t n = √Θ / ((∑ i, L i) * √((n : ℝ) + 1))) (hy : y ∈ C)
    {k : ℕ} (hk : 1 ≤ k) :
    bestValue (fun w ↦ ∑ i, f i w) x k - ∑ i, f i y ≤
      (∑ i, L i) * √Θ * (2 + Real.log 3) / √((k : ℝ) + 1) := by
  have ht : ∀ k, 0 ≤ t k := fun k ↦ by rw [htn]; positivity
  obtain ⟨j, -, hj⟩ := exists_le_and_apply_eq_bestValue (fun w ↦ ∑ i, f i w) x k
  have hΘ0 : 0 ≤ Θ := by linarith [(sq_nonneg _).trans (hΘ y hy)]
  rw [← hj]
  rcases hΘ0.eq_or_lt with h0 | h0
  · have h1 := hΘ _ (h.mem j)
    rw [← h0, mul_zero] at h1
    have h2 : x j = y := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h1 (sq_nonneg _))))
    rw [h2, sub_self, ← h0, Real.sqrt_zero]
    simp
  · have hst : ∀ n : ℕ, (∑ i, L i) * t n = √Θ / √((n : ℝ) + 1) := fun n ↦ by
      rw [htn]
      field_simp
    refine le_div_sqrt_of_forall_le_sub (d := fun n ↦ ‖x n - y‖ ^ 2) (s := t)
      (e := fun n ↦ ∑ i, f i (x n) - ∑ i, f i y) hk hΛ.le (Real.sqrt_pos.2 h0) zero_le_two
      (sq_nonneg _) (fun n _ ↦ ht n) (fun n _ ↦ ?_) (fun n _ ↦ ?_) (fun n _ ↦ (hst n).ge)
      fun n hn ↦ sub_le_sub_right (hj.trans_le (bestValue_le (f := fun w ↦ ∑ i, f i w) hn)) _
    · rw [← hst, mul_pow, mul_comm ((∑ i, L i) ^ 2)]
      exact h.norm_sub_sq_le hC hL hf ht hy n
    · rw [Real.sq_sqrt hΘ0]
      exact hΘ _ (h.mem n)

end Bounds

end IsIncrementalSubgradientRun

/-- **Runs exist**: in a Hilbert space, for a closed convex `C`, sets `D i ⊇ C` and functions `f i`
such that `f i + ι_{D i}` has a subgradient at every point of `C`, for every start `x₀ ∈ C`, all
steps `t` and all orders `e` of the components, there is a run of the incremental projected
subgradient method that uses such subgradients. The weakest assumption is `D i = C`. Continuous
convex functions on `H` have subgradients everywhere (`D i = univ`), and under
[Beck, Assumption 8.38][Beck], where `f i` is extended valued, `D i` is the domain of `f i`. -/
theorem exists_isIncrementalSubgradientRun [CompleteSpace H] {f : ι → H → ℝ} {C : Set H}
    (hC : Convex ℝ C) (hCc : IsClosed C) {D : ι → Set H} (hCD : ∀ i, C ⊆ D i)
    (hf : ∀ i, ∀ y ∈ C,
      (subdifferential ((fun w ↦ (f i w : EReal)) + convexIndicator (D i)) y).Nonempty) {x₀ : H}
    (hx₀ : x₀ ∈ C) (e : ℕ → Fin m ≃ ι) (t : ℕ → ℝ) :
    ∃ x z u, IsIncrementalSubgradientRun f C e t x z u ∧ x 0 = x₀ ∧
      ∀ k i, HasSubgradientAt ((fun y ↦ (f (e k i) y : EReal)) + convexIndicator (D (e k i)))
        (u k i) (z k i.castSucc) := by
  classical
  choose! v hv using hf
  let Z : ℕ → H → Fin (m + 1) → H := fun k y ↦ Fin.induction y fun i w ↦
    prox (convexIndicator C) (w - t k • v (e k i) w)
  let x : ℕ → H := fun k ↦ Nat.rec x₀ (fun k y ↦ Z k y (Fin.last m)) k
  have hZs : ∀ k y (i : Fin m), Z k y i.succ =
      prox (convexIndicator C) (Z k y i.castSucc - t k • v (e k i) (Z k y i.castSucc)) :=
    fun k y i ↦ Fin.induction_succ _ _ _
  have hprox : ∀ w, IsProxAt (convexIndicator C) (prox (convexIndicator C) w) w :=
    Convex.isProxAt_prox_convexIndicator hC hCc
  have hZC : ∀ k, ∀ y ∈ C, ∀ i, Z k y i ∈ C := fun k y hy i ↦ by
    induction i using Fin.induction with
    | zero => exact hy
    | succ i _ =>
      rw [hZs]
      exact ((isProxAt_convexIndicator_iff ⟨x₀, hx₀⟩).1 (hprox _)).1
  have hxC : ∀ k, x k ∈ C := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih => exact hZC k _ ih _
  have hsub : ∀ k (i : Fin m), HasSubgradientAt
      ((fun y ↦ (f (e k i) y : EReal)) + convexIndicator (D (e k i)))
      (v (e k i) (Z k (x k) i.castSucc)) (Z k (x k) i.castSucc) :=
    fun k i ↦ hv _ _ (hZC k _ (hxC k) _)
  exact ⟨x, fun k ↦ Z k (x k), fun k i ↦ v (e k i) (Z k (x k) i.castSucc),
    ⟨hx₀, fun _ ↦ rfl, fun _ ↦ rfl, fun k i ↦ (hsub k i).coe_add_convexIndicator_mono (hCD _)
      (hZC k _ (hxC k) _), fun k i ↦ by rw [hZs]; exact hprox _⟩, rfl, hsub⟩

end ConvexAnalysis
