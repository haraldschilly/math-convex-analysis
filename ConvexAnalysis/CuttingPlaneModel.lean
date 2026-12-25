/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.BestValue
public import ConvexAnalysis.OuterApproximation
public import ConvexAnalysis.ProjectedSubgradient
public import ConvexAnalysis.Recession
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The cutting plane model of a convex function and Kelley's method

Subgradients `g 0, …, g k` of a convex function `f` at the test points `x 0, …, x k` give the
piecewise affine model `z ↦ max_{i ≤ k} (f (x i) + ⟪g i, z - x i⟫)`, a lower bound of `f`. Its
minimal value over the feasible set `Q` and the least value of `f` found so far enclose the minimal
value of `f`. Kelley's method minimizes the model over `Q` and takes the minimizer as the next test
point. This file proves the elementary properties of the model and of the gap between the two
values, and the convergence of Kelley's method on totally bounded sets. The slow worst case of
Kelley's method is in `ConvexAnalysis.KelleyLowerBound`, the level method in
`ConvexAnalysis.LevelMethod`.

## Main definitions

* `ConvexAnalysis.CuttingPlaneModel.model f x g k`: the model of the first `k + 1` test points
  [Nesterov, Definition 3.3.1][Nesterov].
* `ConvexAnalysis.CuttingPlaneModel.minValue f x g Q k`: the infimum of the model over `Q`.
* `ConvexAnalysis.CuttingPlaneModel.gap f x g Q k`: the record value
  `ConvexAnalysis.bestValue f x k`, the least of `f (x 0), …, f (x k)`, minus the infimum of the
  model.
* `ConvexAnalysis.IsKelleyRun f Q x g`: a run of **Kelley's method** [Nesterov, (3.3.2)][Nesterov].

## Main statements

In the first four items the `g i` are subgradients of `f + ι_Q` at `x i` (so `x i ∈ Q`) for `i ≤ k`.

* `ConvexAnalysis.CuttingPlaneModel.model_le`, `ConvexAnalysis.CuttingPlaneModel.model_apply`: the
  model is at most `f` on `Q` and equal to `f` at the test points;
  `ConvexAnalysis.CuttingPlaneModel.model_mono`: it increases with `k`.
* `ConvexAnalysis.CuttingPlaneModel.convexOn_model`,
  `ConvexAnalysis.CuttingPlaneModel.lipschitzWith_model`: it is convex, and `M`-Lipschitz if
  `‖g i‖ ≤ M` for `i ≤ k` (for any `x i` and `g i`).
* `ConvexAnalysis.CuttingPlaneModel.bestValue_sub_le_gap`: **the gap is a certificate**, the
  record value exceeds `f z` by at most the gap, for every `z ∈ Q`, if the model is bounded below on
  `Q`.
* `ConvexAnalysis.CuttingPlaneModel.gap_le_gap`: the gap decreases.
* `ConvexAnalysis.CuttingPlaneModel.exists_isMinOn_model_of_isCompact`,
  `ConvexAnalysis.CuttingPlaneModel.exists_isMinOn_model`: the model has a minimizer on a nonempty
  compact set, and on a nonempty bounded closed convex set in a Hilbert space.
* `ConvexAnalysis.exists_isKelleyRun`, `ConvexAnalysis.exists_isKelleyRun_of_isBounded`: Kelley's
  method has a run from every starting point of a compact set `Q`, and of a bounded closed convex
  set `Q` in a Hilbert space, if every point of `Q` has a subgradient of `f + ι_Q`.
* `ConvexAnalysis.IsKelleyRun.gap_le_of_subset_iUnion`: if `‖g i‖ ≤ M` for `i ≤ k` and `k + 1` balls
  of radius `r` cover `Q`, then the gap is at most `2 M r` after `k + 1` test points.
* `ConvexAnalysis.IsKelleyRun.tendsto_gap`, `ConvexAnalysis.IsKelleyRun.tendsto_bestValue`:
  **convergence of Kelley's method** on a totally bounded set `Q` with bounded subgradients `g i`:
  the gap tends to `0` and the record values to the infimum of `f` on `Q`.
* `ConvexAnalysis.IsKelleyRun.isMinOn_of_mapClusterPt`: for bounded subgradients `g i` and any `Q`,
  every cluster point of the test points at which `f` is lower semicontinuous within `Q` has a value
  of at most `inf f` on `Q`; for closed `Q` it lies in `Q`, so it is a minimizer.
* `ConvexAnalysis.IsKelleyRun.exists_isMinOn_of_finite`: **finite termination** for piecewise affine
  `f`: if the first `N + 1` cuts belong to a set of `N` functions, one of the test points
  `x 0, …, x N` is a minimizer.

## Implementation notes

* The cuts are `ConvexAnalysis.linearizationCut f (g i) (x i)`, the cuts of outer approximation. In
  `OuterApproximation.lean` they cut off points from a feasible set `{g ≤ 0}`; here they are pieces
  of a model of the objective.
* The subgradients are taken in `∂(f + ι_Q) (x i)`, as in `ProjectedSubgradient.lean`. This contains
  `∂f (x i)` (`ConvexAnalysis.HasSubgradientAt.coe_add_convexIndicator`) and needs `f` only on `Q`.
  The hypothesis implies the convexity of `f` where it is needed, so convexity is not assumed.
* [Nesterov, Section 3.3.1][Nesterov] takes the minimum of the model. The infimum `sInf` needs no
  compactness; statements that need a finite infimum assume that the model is bounded below on `Q`,
  which holds for bounded `Q` (`ConvexAnalysis.CuttingPlaneModel.bddBelow_model_image`) and when the
  model has a minimizer on `Q` (`IsMinOn.bddBelow`).
* [Nesterov, Section 3.3.2][Nesterov] gives no convergence proof for Kelley's method; the argument
  here is the standard one of [Kelley][Kelley1960]: by the cuts, `f (x i)` exceeds the minimal value
  of the model by at most `M ‖x (k + 1) - x i‖` for `i ≤ k`, and the test points cannot stay apart.
  Bounded closed sets of an infinite-dimensional space are not enough
  (`ConvexAnalysis.KelleyLowerBound.exists_isKelleyRun_bestValue_eq_one`).
* Finite termination is about oracles that return one of finitely many cuts. An oracle for a maximum
  of affine functions that returns the active pieces does so, one that returns convex combinations
  of active pieces need not. `Q` need not be polyhedral.
* **Mathlib** has no cutting plane model and no Kelley's method, nor has an open pull request
  (searched in December 2026 for Kelley, cutting plane, level method, bundle method).

## References

* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018, Sections
  3.3.1 and 3.3.2.
* [J. E. Kelley, Jr., *The cutting-plane method for solving convex programs*][Kelley1960], J. Soc.
  Indust. Appl. Math. 8 (1960), 703–712.

## Tags

cutting plane, Kelley's method, piecewise affine model, nonsmooth optimization, bundle
-/

@[expose] public section

open Set Filter Topology Metric Finset Bornology
open scoped InnerProductSpace NNReal

namespace ConvexAnalysis

/-- A sequence whose terms are chosen depending on all previous terms: if for all `x 0, …, x k ∈ Q`
there is a `p ∈ Q` with `R k x p`, where `R k x` depends on `x 0, …, x k` only, then there is a
sequence in `Q` from every `x₀ ∈ Q` with `R k x (x (k + 1))` for all `k`. -/
theorem exists_seq_of_forall_exists_of_congr {X : Type*} {Q : Set X} {R : ℕ → (ℕ → X) → X → Prop}
    (hR : ∀ k x y p, (∀ i ≤ k, x i = y i) → R k x p → R k y p)
    (hex : ∀ k x, (∀ i ≤ k, x i ∈ Q) → ∃ p ∈ Q, R k x p) {x₀ : X} (hx₀ : x₀ ∈ Q) :
    ∃ x : ℕ → X, x 0 = x₀ ∧ (∀ k, x k ∈ Q) ∧ ∀ k, R k x (x (k + 1)) := by
  have hex' : ∀ k x, ∃ p ∈ Q, (∀ i ≤ k, x i ∈ Q) → R k x p := fun k x ↦ by
    by_cases h : ∀ i ≤ k, x i ∈ Q
    · obtain ⟨p, hp, hp'⟩ := hex k x h
      exact ⟨p, hp, fun _ ↦ hp'⟩
    · exact ⟨x₀, hx₀, fun h' ↦ absurd h' h⟩
  choose next hmem hnext using hex'
  let seq : ℕ → ℕ → X := fun n ↦
    Nat.rec (fun _ ↦ x₀) (fun k y ↦ Function.update y (k + 1) (next k y)) n
  have hseq : ∀ k, seq (k + 1) = Function.update (seq k) (k + 1) (next k (seq k)) := fun _ ↦ rfl
  have hstable : ∀ k m, k ≤ m → seq m k = seq k k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hkm ih => rw [hseq, Function.update_of_ne (by omega), ih]
  have hsucc : ∀ k, seq (k + 1) (k + 1) = next k (seq k) := fun k ↦ by
    rw [hseq, Function.update_self]
  have hQ : ∀ k, seq k k ∈ Q := by
    rintro (_ | k)
    · exact hx₀
    · exact (hsucc k).symm ▸ hmem _ _
  refine ⟨fun n ↦ seq n n, rfl, hQ, fun k ↦ ?_⟩
  refine hR k (seq k) _ _ (fun i hi ↦ hstable i k hi) ?_
  simp only [hsucc k]
  exact hnext k _ fun i hi ↦ hstable i k hi ▸ hQ i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace CuttingPlaneModel

/-! ### The model -/

/-- The **cutting plane model** of `f` for the test points `x 0, …, x k` and the vectors
`g 0, …, g k` [Nesterov, Definition 3.3.1][Nesterov]: `z ↦ max_{i ≤ k} (f (x i) + ⟪g i, z - x i⟫)`,
the maximum of the cuts `ConvexAnalysis.linearizationCut`. -/
noncomputable def model (f : E → ℝ) (x g : ℕ → E) (k : ℕ) (z : E) : ℝ :=
  (range (k + 1)).sup' nonempty_range_add_one fun i ↦ linearizationCut f (g i) (x i) z

/-- The **minimal value of the model** on `Q`, as an infimum. If the model is not bounded below on
`Q`, this is `0` by the convention for `sInf`, and the gap has no meaning. -/
noncomputable def minValue (f : E → ℝ) (x g : ℕ → E) (Q : Set E) (k : ℕ) : ℝ :=
  sInf (model f x g k '' Q)

/-- The **gap** of the model on `Q`: the record value minus the minimal value of the model. -/
noncomputable def gap (f : E → ℝ) (x g : ℕ → E) (Q : Set E) (k : ℕ) : ℝ :=
  bestValue f x k - minValue f x g Q k

variable {f : E → ℝ} {x g : ℕ → E} {Q : Set E} {k l i : ℕ} {z : E} {a : ℝ}

/-- Each cut is at most the model. -/
theorem linearizationCut_le_model (hi : i ≤ k) (z : E) :
    linearizationCut f (g i) (x i) z ≤ model f x g k z :=
  le_sup' (fun i ↦ linearizationCut f (g i) (x i) z) (Finset.mem_range.2 (by omega))

/-- The model is at most `a` iff all cuts are. -/
theorem model_le_iff :
    model f x g k z ≤ a ↔ ∀ i ≤ k, linearizationCut f (g i) (x i) z ≤ a := by
  simp [model]

/-- The model is the value of one of its cuts. -/
theorem exists_model_eq (f : E → ℝ) (x g : ℕ → E) (k : ℕ) (z : E) :
    ∃ i ≤ k, model f x g k z = linearizationCut f (g i) (x i) z := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := k))
    fun i ↦ linearizationCut f (g i) (x i) z
  exact ⟨i, by simpa [Nat.lt_succ_iff] using hi, h⟩

/-- The model depends only on the first `k + 1` test points and subgradients. -/
theorem model_congr {y h : ℕ → E} (hx : ∀ i ≤ k, x i = y i) (hg : ∀ i ≤ k, g i = h i) :
    model f x g k = model f y h k := by
  funext z
  refine sup'_congr _ rfl fun i hi ↦ ?_
  have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  rw [hx i hi, hg i hi]

/-- **The next model is better**: the model increases with the number of test points. -/
theorem model_mono (hkl : k ≤ l) (z : E) : model f x g k z ≤ model f x g l z :=
  model_le_iff.2 fun _ hi ↦ linearizationCut_le_model (hi.trans hkl) z

/-- The cut of a subgradient of `f + ι_Q` is at most `f` on `Q`. -/
theorem linearizationCut_le_of_mem {u y : E}
    (hu : HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) u y) (hz : z ∈ Q) :
    linearizationCut f u y z ≤ f z := by
  have h := sub_le_inner_of_hasSubgradientAt_coe_add_convexIndicator hu hz
  have h2 : ⟪u, z - y⟫_ℝ = -⟪u, y - z⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [linearizationCut, h2]
  linarith

/-- **The model is a lower bound** of `f` on `Q`. -/
theorem model_le
    (hg : ∀ i ≤ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i))
    (hz : z ∈ Q) : model f x g k z ≤ f z :=
  model_le_iff.2 fun i hi ↦ linearizationCut_le_of_mem (hg i hi) hz

/-- At a test point the model is at least `f`, for any vectors `g i`. -/
theorem le_model_apply (hi : i ≤ k) : f (x i) ≤ model f x g k (x i) := by
  simpa [linearizationCut] using linearizationCut_le_model (f := f) (x := x) (g := g) hi (x i)

/-- **The model is exact at the test points**. -/
theorem model_apply
    (hg : ∀ i ≤ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i))
    (hi : i ≤ k) : model f x g k (x i) = f (x i) :=
  (model_le hg (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hg i hi)).1).antisymm
    (le_model_apply hi)

/-- The subgradients `g i` of `f + ι_Q` at the test points are subgradients of the model there, on
the whole space (after [Nesterov, Definition 3.3.1][Nesterov]). -/
theorem hasSubgradientAt_model
    (hg : ∀ i ≤ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i))
    (hi : i ≤ k) : HasSubgradientAt (fun z ↦ (model f x g k z : EReal)) (g i) (x i) := by
  refine hasSubgradientAt_coe_iff.2 fun z ↦ ?_
  have h := linearizationCut_le_model (f := f) (x := x) (g := g) hi z
  rw [model_apply hg hi, real_inner_comm]
  rw [linearizationCut] at h
  linarith

/-- The model is convex. -/
theorem convexOn_model (f : E → ℝ) (x g : ℕ → E) (k : ℕ) : ConvexOn ℝ univ (model f x g k) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ model_le_iff.2 fun i hi ↦ ?_⟩
  have h : linearizationCut f (g i) (x i) (a • y + b • z) =
      a * linearizationCut f (g i) (x i) y + b * linearizationCut f (g i) (x i) z := by
    have h1 : a • y + b • z - x i = a • (y - x i) + b • (z - x i) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    simp only [linearizationCut, h1, inner_add_right, inner_smul_right]
    linear_combination -f (x i) * hab
  rw [h]
  exact add_le_add (mul_le_mul_of_nonneg_left (linearizationCut_le_model hi y) ha)
    (mul_le_mul_of_nonneg_left (linearizationCut_le_model hi z) hb)

/-- The model is `M`-Lipschitz if `‖g i‖ ≤ M` for `i ≤ k`. -/
theorem lipschitzWith_model {M : ℝ≥0} (hM : ∀ i ≤ k, ‖g i‖ ≤ M) :
    LipschitzWith M (model f x g k) := by
  refine LipschitzWith.of_le_add_mul M fun y z ↦ ?_
  obtain ⟨i, hi, h⟩ := exists_model_eq f x g k y
  have h1 := linearizationCut_le_model (f := f) (x := x) (g := g) hi z
  have h2 : ⟪g i, y - z⟫_ℝ ≤ M * dist y z := by
    rw [dist_eq_norm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM i hi) (norm_nonneg _))
  rw [h]
  simp only [linearizationCut] at h1 ⊢
  rw [← sub_sub_sub_cancel_right y z (x i), inner_sub_right] at h2
  linarith

/-- The model is continuous. -/
theorem continuous_model (f : E → ℝ) (x g : ℕ → E) (k : ℕ) : Continuous (model f x g k) :=
  Continuous.finset_sup'_apply _ fun i _ ↦ continuous_linearizationCut f (g i) (x i)

/-! ### Minimal value, record value and gap -/

/-- The model is bounded below on bounded sets. -/
theorem bddBelow_model_image (hQ : IsBounded Q) (f : E → ℝ) (x g : ℕ → E) (k : ℕ) :
    BddBelow (model f x g k '' Q) := by
  obtain ⟨R, hR⟩ := hQ.subset_closedBall (x 0)
  refine ⟨f (x 0) - ‖g 0‖ * R, forall_mem_image.2 fun z hz ↦ ?_⟩
  refine le_trans ?_ (linearizationCut_le_model k.zero_le z)
  have h1 : ‖z - x 0‖ ≤ R := by simpa [dist_eq_norm] using hR hz
  have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (g 0) (z - x 0))
  have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (g 0))
  rw [linearizationCut]
  linarith

/-- The minimal value of the model depends only on the first `k + 1` test points. -/
theorem minValue_congr {y h : ℕ → E} (hx : ∀ i ≤ k, x i = y i) (hg : ∀ i ≤ k, g i = h i) :
    minValue f x g Q k = minValue f y h Q k := by
  rw [minValue, minValue, model_congr hx hg]

/-- The minimal value is a lower bound of the model on `Q`. -/
theorem minValue_le_model (hb : BddBelow (model f x g k '' Q)) (hz : z ∈ Q) :
    minValue f x g Q k ≤ model f x g k z :=
  csInf_le hb (mem_image_of_mem _ hz)

/-- **The minimal value of the model is a lower bound** of `f` on `Q`. -/
theorem minValue_le (hb : BddBelow (model f x g k '' Q))
    (hg : ∀ i ≤ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i))
    (hz : z ∈ Q) : minValue f x g Q k ≤ f z :=
  (minValue_le_model hb hz).trans (model_le hg hz)

/-- The minimal value of the model at a minimizer. -/
theorem minValue_eq (hz : z ∈ Q) (h : IsMinOn (model f x g k) Q z) :
    minValue f x g Q k = model f x g k z :=
  IsLeast.csInf_eq ⟨mem_image_of_mem _ hz, forall_mem_image.2 fun _ hy ↦ h hy⟩

/-- The minimal values of the models increase. -/
theorem minValue_mono (hne : Q.Nonempty) (hb : BddBelow (model f x g k '' Q)) (hkl : k ≤ l) :
    minValue f x g Q k ≤ minValue f x g Q l :=
  le_csInf (hne.image _) <| forall_mem_image.2 fun z hz ↦
    (minValue_le_model hb hz).trans (model_mono hkl z)

/-- If the model is bounded below, so are the later ones. -/
theorem bddBelow_model_image_mono (hb : BddBelow (model f x g k '' Q)) (hkl : k ≤ l) :
    BddBelow (model f x g l '' Q) :=
  ⟨minValue f x g Q k, forall_mem_image.2 fun z hz ↦
    (minValue_le_model hb hz).trans (model_mono hkl z)⟩

/-- **The gap is a certificate** of accuracy: the record value exceeds the value of `f` at any point
of `Q` by at most the gap. -/
theorem bestValue_sub_le_gap (hb : BddBelow (model f x g k '' Q))
    (hg : ∀ i ≤ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i))
    (hz : z ∈ Q) : bestValue f x k - f z ≤ gap f x g Q k :=
  sub_le_sub_left (minValue_le hb hg hz) _

/-- The gap is nonnegative. -/
theorem gap_nonneg (hb : BddBelow (model f x g k '' Q))
    (hg : ∀ i ≤ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i)) :
    0 ≤ gap f x g Q k := by
  obtain ⟨i, hi, h⟩ := exists_le_and_apply_eq_bestValue f x k
  rw [gap, ← h, sub_nonneg]
  exact minValue_le hb hg (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hg i hi)).1

/-- **The gap decreases**. -/
theorem gap_le_gap (hne : Q.Nonempty) (hb : BddBelow (model f x g k '' Q)) (hkl : k ≤ l) :
    gap f x g Q l ≤ gap f x g Q k :=
  sub_le_sub (antitone_bestValue f x hkl) (minValue_mono hne hb hkl)

/-- The infimum of `f` on `Q` lies between the minimal value of the model and the record value. -/
theorem sInf_mem_Icc (hb : BddBelow (model f x g k '' Q))
    (hg : ∀ i ≤ k, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i)) :
    sInf (f '' Q) ∈ Icc (minValue f x g Q k) (bestValue f x k) := by
  have hle : ∀ z ∈ Q, minValue f x g Q k ≤ f z := fun z hz ↦ minValue_le hb hg hz
  obtain ⟨i, hi, h⟩ := exists_le_and_apply_eq_bestValue f x k
  have hiQ : x i ∈ Q := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (hg i hi)).1
  exact ⟨le_csInf ⟨_, mem_image_of_mem f hiQ⟩ (forall_mem_image.2 hle),
    h ▸ csInf_le ⟨_, forall_mem_image.2 hle⟩ (mem_image_of_mem f hiQ)⟩

/-- If the gap tends to `0`, the record values tend to the infimum of `f` on `Q`. -/
theorem tendsto_bestValue_of_tendsto_gap (hb : ∀ k, BddBelow (model f x g k '' Q))
    (hg : ∀ i, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i))
    (h : Tendsto (gap f x g Q) atTop (𝓝 0)) :
    Tendsto (bestValue f x) atTop (𝓝 (sInf (f '' Q))) := by
  have hmem := fun k ↦ sInf_mem_Icc (hb k) fun i _ ↦ hg i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.const_add (sInf (f '' Q))) (fun k ↦ (hmem k).2) fun k ↦ ?_
  have := (hmem k).1
  simp only [gap]
  linarith

/-- If the gap tends to `0`, the minimal values of the models tend to the infimum of `f` on `Q`. -/
theorem tendsto_minValue_of_tendsto_gap (hb : ∀ k, BddBelow (model f x g k '' Q))
    (hg : ∀ i, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g i) (x i))
    (h : Tendsto (gap f x g Q) atTop (𝓝 0)) :
    Tendsto (minValue f x g Q) atTop (𝓝 (sInf (f '' Q))) := by
  simpa [gap] using (tendsto_bestValue_of_tendsto_gap hb hg h).sub h

/-- The model has a minimizer on a nonempty compact set. -/
theorem exists_isMinOn_model_of_isCompact (hQ : IsCompact Q) (hne : Q.Nonempty) (f : E → ℝ)
    (x g : ℕ → E) (k : ℕ) : ∃ z ∈ Q, IsMinOn (model f x g k) Q z :=
  hQ.exists_isMinOn hne (continuous_model f x g k).continuousOn

/-- In a Hilbert space the model has a minimizer on a nonempty bounded closed convex set: such a set
is weakly compact and the model is weakly lower semicontinuous. -/
theorem exists_isMinOn_model [CompleteSpace E] (hQ : IsBounded Q) (hcl : IsClosed Q)
    (hc : Convex ℝ Q) (hne : Q.Nonempty) (f : E → ℝ) (x g : ℕ → E) (k : ℕ) :
    ∃ z ∈ Q, IsMinOn (model f x g k) Q z := by
  obtain ⟨q, hq⟩ := hne
  set F : E → EReal := (fun z ↦ (model f x g k z : EReal)) + convexIndicator Q
  have hF : ∀ z ∈ Q, F z = model f x g k z := fun z hz ↦ by simp [F, convexIndicator_of_mem hz]
  have hsub : ∀ z, F z ≤ (model f x g k q : EReal) → z ∈ Q := by
    intro z hz
    by_contra hzQ
    simp [F, convexIndicator_of_notMem hzQ] at hz
  have hlsc : LowerSemicontinuous F :=
    (lowerSemicontinuous_coe_add_convexIndicator_iff hcl).2
      ((continuous_model f x g k).lowerSemicontinuous.lowerSemicontinuousOn Q)
  obtain ⟨z, hz⟩ := ConvexFun.exists_isMinOn_of_isBounded_setOf_le
    (convexFun_coe_add_convexIndicator_iff.2 ((convexOn_model f x g k).subset (subset_univ _) hc))
    hlsc (α := model f x g k q) ⟨q, (hF q hq).le⟩ (hQ.subset hsub)
  have hzQ : z ∈ Q := hsub z ((isMinOn_univ_iff.1 hz q).trans (hF q hq).le)
  refine ⟨z, hzQ, fun y hy ↦ ?_⟩
  have h : F z ≤ F y := isMinOn_univ_iff.1 hz y
  rw [hF z hzQ, hF y hy, EReal.coe_le_coe_iff] at h
  exact h

end CuttingPlaneModel

open CuttingPlaneModel

/-! ### Kelley's method -/

/-- A run of **Kelley's method** [Nesterov, (3.3.2)][Nesterov] for `f` on `Q`: `g k` is a
subgradient of `f + ι_Q` at `x k` (so `x k ∈ Q`), and `x (k + 1)` minimizes the model of the first
`k + 1` test points on `Q`. The minimizer need not be unique, so a starting point can have many
runs. -/
structure IsKelleyRun (f : E → ℝ) (Q : Set E) (x g : ℕ → E) : Prop where
  /-- `g k` is a subgradient of `f + ι_Q` at the test point `x k`. -/
  hasSubgradientAt (k : ℕ) :
    HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (g k) (x k)
  /-- The next test point minimizes the model on `Q`. -/
  isMinOn (k : ℕ) : IsMinOn (model f x g k) Q (x (k + 1))

variable {f : E → ℝ} {x g : ℕ → E} {Q : Set E} {k i : ℕ} {z : E} {M : ℝ}

/-- **Kelley's method has a run** from every starting point of a compact set `Q`, for every oracle
`G` that returns a subgradient of `f + ι_Q` at each point of `Q`. -/
theorem exists_isKelleyRun (hQ : IsCompact Q) {G : E → E}
    (hG : ∀ y ∈ Q, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (G y) y)
    {x₀ : E} (hx₀ : x₀ ∈ Q) : ∃ x : ℕ → E, x 0 = x₀ ∧ IsKelleyRun f Q x (G ∘ x) := by
  obtain ⟨x, h0, hxQ, hx⟩ := exists_seq_of_forall_exists_of_congr (Q := Q)
    (R := fun k x p ↦ IsMinOn (model f x (G ∘ x) k) Q p)
    (fun k x y p hxy h ↦ by
      rwa [← model_congr (g := G ∘ x) (h := G ∘ y) hxy fun i hi ↦ congrArg G (hxy i hi)])
    (fun k x _ ↦ exists_isMinOn_model_of_isCompact hQ ⟨x₀, hx₀⟩ f x (G ∘ x) k) hx₀
  exact ⟨x, h0, fun k ↦ hG _ (hxQ k), hx⟩

/-- **Kelley's method has a run in a Hilbert space** from every starting point of a bounded closed
convex set `Q`, for every oracle `G` that returns a subgradient of `f + ι_Q` at each point
of `Q`. -/
theorem exists_isKelleyRun_of_isBounded [CompleteSpace E] (hQ : IsBounded Q) (hcl : IsClosed Q)
    (hc : Convex ℝ Q) {G : E → E}
    (hG : ∀ y ∈ Q, HasSubgradientAt ((fun y ↦ (f y : EReal)) + convexIndicator Q) (G y) y)
    {x₀ : E} (hx₀ : x₀ ∈ Q) : ∃ x : ℕ → E, x 0 = x₀ ∧ IsKelleyRun f Q x (G ∘ x) := by
  obtain ⟨x, h0, hxQ, hx⟩ := exists_seq_of_forall_exists_of_congr (Q := Q)
    (R := fun k x p ↦ IsMinOn (model f x (G ∘ x) k) Q p)
    (fun k x y p hxy h ↦ by
      rwa [← model_congr (g := G ∘ x) (h := G ∘ y) hxy fun i hi ↦ congrArg G (hxy i hi)])
    (fun k x _ ↦ exists_isMinOn_model hQ hcl hc ⟨x₀, hx₀⟩ f x (G ∘ x) k) hx₀
  exact ⟨x, h0, fun k ↦ hG _ (hxQ k), hx⟩

namespace IsKelleyRun

/-- The test points lie in `Q`. -/
theorem mem (h : IsKelleyRun f Q x g) (k : ℕ) : x k ∈ Q :=
  (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 (h.hasSubgradientAt k)).1

/-- The models are bounded below on `Q`, since they have minimizers. -/
theorem bddBelow (h : IsKelleyRun f Q x g) (k : ℕ) : BddBelow (model f x g k '' Q) :=
  (h.isMinOn k).bddBelow

/-- The minimal value of the model is attained at the next test point. -/
theorem minValue_eq (h : IsKelleyRun f Q x g) (k : ℕ) :
    minValue f x g Q k = model f x g k (x (k + 1)) :=
  CuttingPlaneModel.minValue_eq (h.mem _) (h.isMinOn k)

/-- The basic estimate of Kelley's method: for `i ≤ k`, the value `f (x i)` exceeds the minimal
value of the model by at most `M ‖x (k + 1) - x i‖`, if `‖g i‖ ≤ M`. -/
theorem sub_minValue_le (h : IsKelleyRun f Q x g) (hi : i ≤ k) (hM : ‖g i‖ ≤ M) :
    f (x i) - minValue f x g Q k ≤ M * ‖x (k + 1) - x i‖ := by
  have h1 := linearizationCut_le_model (f := f) (x := x) (g := g) hi (x (k + 1))
  have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (g i) (x (k + 1) - x i))
  have h3 := mul_le_mul_of_nonneg_right hM (norm_nonneg (x (k + 1) - x i))
  rw [h.minValue_eq]
  rw [linearizationCut] at h1
  linarith

/-- For `i ≤ k`, the gap is at most `M ‖x (k + 1) - x i‖`, if `‖g i‖ ≤ M`. -/
theorem gap_le (h : IsKelleyRun f Q x g) (hi : i ≤ k) (hM : ‖g i‖ ≤ M) :
    gap f x g Q k ≤ M * ‖x (k + 1) - x i‖ :=
  (sub_le_sub_right (bestValue_le hi) _).trans (h.sub_minValue_le hi hM)

/-- **Kelley's method and covering numbers**: if `‖g i‖ ≤ M` for `i ≤ k` and at most `k + 1` balls
of radius `r` cover `Q`, then the gap is at most `2 M r` after `k + 1` test points. -/
theorem gap_le_of_subset_iUnion (h : IsKelleyRun f Q x g) (hM : ∀ i ≤ k, ‖g i‖ ≤ M)
    {t : Finset E} {r : ℝ} (hcov : Q ⊆ ⋃ c ∈ t, closedBall c r) (ht : #t ≤ k + 1) :
    gap f x g Q k ≤ 2 * M * r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 k.zero_le)
  have hc : ∀ i, ∃ c ∈ t, x i ∈ closedBall c r := fun i ↦ by simpa using hcov (h.mem i)
  choose c hct hc using hc
  obtain ⟨i, hi, j, hj, hij, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (k + 2)) (t := t) (by simp; omega) fun i _ ↦ hct i
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm heq.symm (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Finset.mem_range] at hi hj
  have h1 : ‖x (m + 1) - x i‖ ≤ 2 * r := by
    rw [← dist_eq_norm, two_mul]
    refine (dist_triangle_right _ _ (c i)).trans (add_le_add ?_ (hc i))
    rw [heq]
    exact hc (m + 1)
  calc gap f x g Q k ≤ gap f x g Q m := gap_le_gap ⟨_, h.mem 0⟩ (h.bddBelow m) (by omega)
    _ ≤ M * ‖x (m + 1) - x i‖ := h.gap_le (by omega) (hM i (by omega))
    _ ≤ M * (2 * r) := mul_le_mul_of_nonneg_left h1 hM0
    _ = 2 * M * r := by ring

/-- **Convergence of Kelley's method**: on a totally bounded set `Q` (in finite dimension, a bounded
set), the gap of a run with bounded subgradients `g i` tends to `0`. -/
theorem tendsto_gap (h : IsKelleyRun f Q x g) (hQ : TotallyBounded Q) (hM : ∀ i, ‖g i‖ ≤ M) :
    Tendsto (gap f x g Q) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hr : 0 < ε / (2 * (M + 1)) := by positivity
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hQ _ hr
  lift t to Finset E using ht
  refine ⟨#t, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gap_nonneg (h.bddBelow k) fun i _ ↦
    h.hasSubgradientAt i)]
  refine (h.gap_le_of_subset_iUnion (fun i _ ↦ hM i)
    (hcov.trans (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)) (by omega)).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Convergence of Kelley's method**: under the hypotheses of
`ConvexAnalysis.IsKelleyRun.tendsto_gap`, the record values tend to the infimum of `f` on `Q`. -/
theorem tendsto_bestValue (h : IsKelleyRun f Q x g) (hQ : TotallyBounded Q)
    (hM : ∀ i, ‖g i‖ ≤ M) : Tendsto (bestValue f x) atTop (𝓝 (sInf (f '' Q))) :=
  tendsto_bestValue_of_tendsto_gap h.bddBelow h.hasSubgradientAt (h.tendsto_gap hQ hM)

/-- Under the hypotheses of `ConvexAnalysis.IsKelleyRun.tendsto_gap`, the minimal values of the
models tend to the infimum of `f` on `Q`. -/
theorem tendsto_minValue (h : IsKelleyRun f Q x g) (hQ : TotallyBounded Q) (hM : ∀ i, ‖g i‖ ≤ M) :
    Tendsto (minValue f x g Q) atTop (𝓝 (sInf (f '' Q))) :=
  tendsto_minValue_of_tendsto_gap h.bddBelow h.hasSubgradientAt (h.tendsto_gap hQ hM)

/-- **Cluster points of Kelley's method are minimizers**: if the subgradients `g i` are bounded and
`f` is lower semicontinuous within `Q` at a cluster point `z` of the test points, then `f z ≤ f y`
for all `y ∈ Q`. Here `Q` need not be bounded or closed, and `z ∈ Q` is not needed; for closed `Q`
it holds, since the test points lie in `Q`. -/
theorem isMinOn_of_mapClusterPt (h : IsKelleyRun f Q x g) (hM : ∀ i, ‖g i‖ ≤ M)
    (hz : MapClusterPt z atTop x) (hf : LowerSemicontinuousWithinAt f Q z) : IsMinOn f Q z := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨φ, hφ, hx⟩ := hz.tendsto_subseq
  have hx' : Tendsto (x ∘ φ) atTop (𝓝[Q] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall fun n ↦ h.mem _⟩
  intro y hy
  show f z ≤ f y
  -- the test points of the subsequence are close to each other
  have hle : ∀ n, f (x (φ n)) ≤ f y + M * ‖x (φ (n + 1)) - x (φ n)‖ := fun n ↦ by
    have hlt : φ n < φ (n + 1) := hφ n.lt_succ_self
    obtain ⟨m, hm⟩ : ∃ m, φ (n + 1) = m + 1 := ⟨φ (n + 1) - 1, by omega⟩
    have h1 := h.sub_minValue_le (k := m) (i := φ n) (by omega) (hM _)
    have h2 := minValue_le (h.bddBelow m) (fun i _ ↦ h.hasSubgradientAt i) hy
    rw [hm]
    linarith
  have hlim : Tendsto (fun n ↦ f y + M * ‖x (φ (n + 1)) - x (φ n)‖) atTop (𝓝 (f y)) := by
    have := (((hx.comp (tendsto_add_atTop_nat 1)).sub hx).norm.const_mul M).const_add (f y)
    simpa using this
  by_contra! hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  obtain ⟨n, hn1, hn2⟩ := ((hx'.eventually (hf c hc2)).and (hlim.eventually_lt_const hc1)).exists
  exact absurd (hle n) (not_le.2 (hn2.trans hn1))

/-- If the cut of a test point `x j` repeats an earlier cut, then `x j` minimizes `f` on `Q`. -/
theorem isMinOn_of_linearizationCut_eq (h : IsKelleyRun f Q x g) {j : ℕ} (hij : i < j)
    (heq : linearizationCut f (g i) (x i) = linearizationCut f (g j) (x j)) :
    IsMinOn f Q (x j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  intro y hy
  show f (x (m + 1)) ≤ f y
  have h1 := linearizationCut_le_model (f := f) (x := x) (g := g) (Nat.lt_succ_iff.1 hij)
    (x (m + 1))
  have h2 : linearizationCut f (g (m + 1)) (x (m + 1)) (x (m + 1)) = f (x (m + 1)) := by
    simp [linearizationCut]
  rw [heq, h2] at h1
  exact h1.trans ((h.minValue_eq m).ge.trans
    (minValue_le (h.bddBelow m) (fun i _ ↦ h.hasSubgradientAt i) hy))

/-- **Finite termination of Kelley's method** for piecewise affine functions: if the first `#S + 1`
cuts of a run belong to a finite set `S` of functions, for example if `f` is the maximum of the
affine functions in `S` and the oracle returns an active one, then one of the first `#S + 1` test
points minimizes `f` on `Q`. -/
theorem exists_isMinOn_of_finite (h : IsKelleyRun f Q x g) {S : Finset (E → ℝ)}
    (hS : ∀ i ≤ #S, linearizationCut f (g i) (x i) ∈ S) : ∃ j ≤ #S, IsMinOn f Q (x j) := by
  obtain ⟨i, hi, j, hj, hij, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (#S + 1)) (t := S) (by simp) fun i hi ↦
      hS i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [Finset.mem_range] at hi hj
  rcases hij.lt_or_gt with hlt | hlt
  · exact ⟨j, by omega, h.isMinOn_of_linearizationCut_eq hlt heq⟩
  · exact ⟨i, by omega, h.isMinOn_of_linearizationCut_eq hlt heq.symm⟩

end IsKelleyRun

end ConvexAnalysis
