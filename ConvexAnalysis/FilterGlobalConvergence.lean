/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.FilterMethods
public import ConvexAnalysis.TrustRegion

/-!
# Global convergence of the filter algorithm of Gonzaga, Karas and Vanti

Each iteration of the filter algorithm [GKV, Algorithm 2.1][GonzagaKarasVanti2004] consists of a
feasibility phase, which reduces the measure of infeasibility `h`, and an optimality phase, which
reduces the objective `f`. The two phases are independent; only the filter connects them. This file
proves the convergence theorems of the paper for this algorithm, from conditions on the efficiency
of the phases. A trust-region optimality phase that satisfies them, and the resulting theorems with
KKT points, are in `ConvexAnalysis.TrustRegionFilter`.

## Main definitions

* `ConvexAnalysis.IsFilterRun`: runs of the algorithm, on any type of points, with a margin `θ` in
  the rule that decides which iterates enter the filter.
* `ConvexAnalysis.IsFIteration`, `ConvexAnalysis.runFilter`: `f`-iterations and the filter of a run.
* `ConvexAnalysis.filterSlack`: the filter slack [GKV, (2.1)][GonzagaKarasVanti2004].

## Main statements

* `ConvexAnalysis.IsFilterRun.tendsto_infeasibility`: along the `h`-iterations the infeasibility
  tends to `0`, if `f` is bounded below on the iterates.
* `ConvexAnalysis.IsFilterRun.exists_mapClusterPt_mem`: **some cluster point is feasible and
  stationary** [GKV, Theorem 2.7][GonzagaKarasVanti2004].
* `ConvexAnalysis.IsFilterRun.exists_tendsto_objective`: **the objective values converge**
  [GKV, Theorem 4.3][GonzagaKarasVanti2004].
* `ConvexAnalysis.IsFilterRun.mem_of_mapClusterPt`: **every cluster point is feasible and
  stationary**, for the modified algorithm [GKV, Theorem 4.5][GonzagaKarasVanti2004].
* `ConvexAnalysis.IsFilterRun.tendsto_infeasibility_atTop`: for the modified algorithm the
  infeasibility of all iterates tends to `0`.

## Implementation notes

* **Source.** The numbers of [GKV][GonzagaKarasVanti2004] are those of the authors' preprint
  (revised in April 2003), which is publicly available at Optimization Online; the journal version
  was not available to us.
* **Hypotheses on the phases.** The runs are given, so the success of the feasibility (restoration)
  phase in every iteration is a hypothesis, as in the paper. In this file "stationary" is
  membership in a set `S`, and the efficiency of the phases near nonstationary points is a
  hypothesis: (H4), or (H5)–(H7) for the phases separately. Runs are infinite sequences, as the
  paper assumes for its theorems; its stopping rule is not modelled. The Mangasarian–Fromovitz
  condition (H3) enters only where these are proved.
* **Weaker hypotheses than in the paper.** The points lie in a compact set `X` of a topological
  space for the first theorem, and in a bounded set `X` of a pseudometric space that contains the
  cluster point for the third; it need not be convex. The
  smoothness of the functions is replaced by continuity, or by a Lipschitz condition on `f` where
  GKV use (H5). [GKV, Theorem 4.3][GonzagaKarasVanti2004] assumes (H5) and (H6); the proof here
  needs neither (H6) nor compactness, only bounded objective values and
  `f (x (k + 1)) ≤ f (x k) + M h (x k)`. The conditions (H4), (H6), (H7) are needed only at cluster
  points, for the third theorem only at the given one.
* **The margin.** GKV put `x k` into the filter unless `f (x (k + 1)) < f (x k)` (Algorithm 2.1), or
  unless `f (x (k + 1)) < f (x k) - min (h (x k) ^ 2) ε` (Section 4.2). Here the margin is
  `θ (h (x k))` with `θ ≥ 0` and `θ t = o(√t)` at `0`; for the third theorem `θ` is also bounded
  below by positive numbers away from `0`.
* **Elimination of dominated pairs.** The filter of a run keeps all entries. Removing dominated
  entries does not change the forbidden region
  (`ConvexAnalysis.isFilterAcceptable_filterInsert_iff`), since the envelope is already part of the
  shifted entries, and it does not change the slack (`ConvexAnalysis.filterSlack_filterInsert`).
* **Proof.** The key lemma (`ConvexAnalysis.tendsto_inf_principal_of_envelopeAcceptable`) replaces
  the part of [GKV, Lemma 2.5][GonzagaKarasVanti2004] on infeasible points.
* Mathlib search (December 2026): see `ConvexAnalysis.FilterMethods`.

## References

* [C. C. Gonzaga, E. Karas, M. Vanti, *A globally convergent filter method for nonlinear
  programming*][GonzagaKarasVanti2004], SIAM J. Optim. 14 (2004), 646–669;
  preprint at Optimization Online.

## Tags

filter method, nonlinear programming, global convergence, inexact restoration, feasibility
restoration
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### The filter slack -/

section Slack

variable {F G : Set (ℝ × ℝ)} {a b c s : ℝ}

/-- The **filter slack** [GKV, (2.1)][GonzagaKarasVanti2004] at an iterate with objective value `a`:
the least height `h j` of a filter pair with `f j ≤ a`, but at most `1`. A trial point with
objective value below `a` whose infeasibility is below the slack is not forbidden. -/
noncomputable def filterSlack (F : Set (ℝ × ℝ)) (a : ℝ) : ℝ :=
  sInf (insert 1 (Prod.snd '' {q ∈ F | q.1 ≤ a}))

/-- The slack is the greatest number `≤ 1` below the heights of the pairs with `f j ≤ a`. -/
theorem le_filterSlack_iff (hF : F.Finite) :
    c ≤ filterSlack F a ↔ c ≤ 1 ∧ ∀ q ∈ F, q.1 ≤ a → c ≤ q.2 := by
  have hfin : (insert 1 (Prod.snd '' {q ∈ F | q.1 ≤ a})).Finite :=
    ((hF.subset (sep_subset _ _)).image _).insert _
  rw [filterSlack, le_csInf_iff hfin.bddBelow (insert_nonempty _ _)]
  simp only [forall_mem_insert, forall_mem_image, mem_sep_iff, and_imp]

/-- The slack is positive if all filter pairs have positive height. -/
theorem filterSlack_pos (hF : F.Finite) (h : ∀ q ∈ F, 0 < q.2) : 0 < filterSlack F a := by
  have hfin : (insert 1 (Prod.snd '' {q ∈ F | q.1 ≤ a})).Finite :=
    ((hF.subset (sep_subset _ _)).image _).insert _
  have hmem := (insert_nonempty (1 : ℝ) (Prod.snd '' {q ∈ F | q.1 ≤ a})).csInf_mem hfin
  rw [← filterSlack] at hmem
  rcases hmem with h1 | ⟨q, hq, h1⟩
  · rw [h1]
    exact one_pos
  · rw [← h1]
    exact h q hq.1

/-- The slack is at most `1`. -/
theorem filterSlack_le_one (hF : F.Finite) : filterSlack F a ≤ 1 :=
  ((le_filterSlack_iff hF).1 le_rfl).1

/-- The slack decreases with the objective value. -/
theorem filterSlack_anti (hF : F.Finite) (hab : a ≤ b) : filterSlack F b ≤ filterSlack F a :=
  have h := (le_filterSlack_iff (c := filterSlack F b) hF).1 le_rfl
  (le_filterSlack_iff hF).2 ⟨h.1, fun q hq hqa ↦ h.2 q hq (hqa.trans hab)⟩

/-- **Removing dominated pairs does not change the slack**: a pair that dominates another one has a
smaller objective value and a smaller height. -/
theorem filterSlack_filterInsert (hF : F.Finite) (p : ℝ × ℝ) :
    filterSlack (filterInsert F p) a = filterSlack (insert p F) a := by
  refine eq_of_forall_le_iff fun s ↦ ?_
  rw [le_filterSlack_iff (finite_filterInsert hF), le_filterSlack_iff (hF.insert p)]
  refine and_congr_right fun _ ↦ ⟨fun h q hq hqa ↦ ?_, fun h q hq hqa ↦ ?_⟩
  · by_cases hpq : p ≤ q
    · exact (h p (mem_insert_self _ _) (hpq.1.trans hqa)).trans hpq.2
    · refine h q ?_ hqa
      rcases hq with rfl | hq
      · exact absurd le_rfl hpq
      · exact Or.inr ⟨hq, hpq⟩
  · refine h q ?_ hqa
    rcases hq with rfl | hq
    · exact mem_insert_self _ _
    · exact Or.inr hq.1

/-- An acceptable pair `(a, s)` with `s ≤ 1` has `s` at most the slack. -/
theorem IsFilterAcceptable.le_filterSlack (h : IsFilterAcceptable F (a, s)) (hF : F.Finite)
    (hs : s ≤ 1) : s ≤ filterSlack F a :=
  (le_filterSlack_iff hF).2 ⟨hs, fun q hq hqa ↦ le_of_not_ge fun h1 ↦ h q hq ⟨hqa, h1⟩⟩

end Slack

/-! ### Runs of the filter algorithm -/

section Run

variable {P : Type*} {f h : P → ℝ} {α : ℝ} {θ : ℝ → ℝ} {x z : ℕ → P}

/-- A margin `θ t = o(√t)` at `0` satisfies `θ 0 ≤ 0`. -/
theorem nonpos_of_forall_le_mul_sqrt
    (hθ : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → θ t ≤ ε * √t) : θ 0 ≤ 0 := by
  obtain ⟨δ, hδ, h1⟩ := hθ 1 one_pos
  simpa using h1 0 le_rfl hδ

/-- Iteration `k` is an **`f`-iteration** if `f (x (k + 1)) < f (x k) - θ (h (x k))`. The margin
`θ = 0` gives [GKV, Algorithm 2.1][GonzagaKarasVanti2004], `θ t = min (t ^ 2) ε` the modified
algorithm of [GKV, Section 4.2][GonzagaKarasVanti2004]. The other iterations are
**`h`-iterations**. -/
def IsFIteration (f h : P → ℝ) (θ : ℝ → ℝ) (x : ℕ → P) (k : ℕ) : Prop :=
  f (x (k + 1)) < f (x k) - θ (h (x k))

/-- The **filter before iteration `k`**: the shifted pairs `(f (x j) - α h (x j), (1 - α) h (x j))`
of the `h`-iterations `j < k`. -/
def runFilter (f h : P → ℝ) (α : ℝ) (θ : ℝ → ℝ) (x : ℕ → P) (k : ℕ) : Set (ℝ × ℝ) :=
  {q | ∃ j < k, ¬IsFIteration f h θ x j ∧ q = filterShift α (f (x j), h (x j))}

/-- The filter is empty at the start. -/
theorem runFilter_zero : runFilter f h α θ x 0 = ∅ := by
  ext q
  simp [runFilter]

/-- An `f`-iteration leaves the filter unchanged. -/
theorem runFilter_succ_of_isFIteration {k : ℕ} (hk : IsFIteration f h θ x k) :
    runFilter f h α θ x (k + 1) = runFilter f h α θ x k := by
  ext q
  refine ⟨fun ⟨j, hj, hJ, hq⟩ ↦ ⟨j, ?_, hJ, hq⟩, fun ⟨j, hj, hJ, hq⟩ ↦ ⟨j, by omega, hJ, hq⟩⟩
  exact lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun h ↦ hJ (h ▸ hk)

/-- An `h`-iteration adds the shifted pair of `x k` to the filter. -/
theorem runFilter_succ_of_not_isFIteration {k : ℕ} (hk : ¬IsFIteration f h θ x k) :
    runFilter f h α θ x (k + 1) =
      insert (filterShift α (f (x k), h (x k))) (runFilter f h α θ x k) := by
  ext q
  constructor
  · rintro ⟨j, hj, hJ, hq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact Or.inr ⟨j, hj, hJ, hq⟩
    · exact Or.inl hq
  · rintro (hq | ⟨j, hj, hJ, hq⟩)
    · exact ⟨k, k.lt_succ_self, hk, hq⟩
    · exact ⟨j, by omega, hJ, hq⟩

/-- The filter is finite. -/
theorem finite_runFilter (k : ℕ) : (runFilter f h α θ x k).Finite := by
  refine ((finite_lt_nat k).image fun j ↦ filterShift α (f (x j), h (x j))).subset ?_
  rintro q ⟨j, hj, -, rfl⟩
  exact ⟨j, hj, rfl⟩

/-- A point `z` that ends a feasibility phase from `x` satisfies the hypothesis on the filter in
`ConvexAnalysis.IsProjectedGradientStep.exists_forall_acceptable`: every pair of the filter with the
temporary pair of `x` has an objective value at least `f z` or an infeasibility above `h z`. Either
`z = x` is feasible and acceptable to the filter `F`, or `z` is also acceptable together with the
temporary pair. In the first case `z` is dominated by the temporary pair. -/
theorem forall_mem_insert_filterShift_le_or_lt {F : Set (ℝ × ℝ)} {x z : P}
    (hz : (h x = 0 ∧ z = x ∧ IsFilterAcceptable F (f x, h x)) ∨
      IsFilterAcceptable (insert (filterShift α (f x, h x)) F) (f z, h z)) :
    ∀ q ∈ insert (filterShift α (f x, h x)) F, f z ≤ q.1 ∨ h z < q.2 := by
  have hor : ∀ {G : Set (ℝ × ℝ)}, IsFilterAcceptable G (f z, h z) →
      ∀ q ∈ G, f z ≤ q.1 ∨ h z < q.2 := fun h1 q hq ↦ by
    by_contra h2
    push Not at h2
    exact h1 q hq ⟨h2.1.le, h2.2⟩
  rcases hz with ⟨h1, rfl, h2⟩ | h1
  · rintro q (rfl | hq)
    · exact Or.inl (by simp [filterShift, h1])
    · exact hor h2 q hq
  · exact hor h1

/-- A **run of the filter algorithm** of Gonzaga, Karas and Vanti
[GKV, Algorithm 2.1 and Section 4.2][GonzagaKarasVanti2004] with objective `f` and measure of
infeasibility `h`: iterate `k` is followed by a feasibility phase, which ends at a point `z k`, and
an optimality phase, which ends at `x (k + 1)`. Both must be acceptable to the filter together with
the temporary pair of `x k`. How the two points are found is left open: this includes the
feasibility (restoration) phase, whose success is a hypothesis here. The condition
`x (k + 1) ∈ L(z k)` on the linearized constraints is part of the optimality phase
(`ConvexAnalysis.IsTrustRegionFilterRun`); the results on this predicate do not need it.

A run is an infinite sequence, as GKV assume for their convergence theorems; their stopping rule
("if `z k` is stationary then stop with success") is not part of it. In particular
`f (x (k + 1)) < f (x k)` whenever `h (x k) = 0` (`ConvexAnalysis.IsFilterRun.lt_or_lt_succ`), so a
run never reaches a feasible point at which no feasible descent is possible. -/
structure IsFilterRun (f h : P → ℝ) (α : ℝ) (θ : ℝ → ℝ) (x z : ℕ → P) : Prop where
  /-- At a feasible iterate the feasibility phase does nothing. -/
  feasibility_eq : ∀ k, h (x k) = 0 → z k = x k
  /-- Otherwise it decreases the infeasibility by a fixed factor. -/
  feasibility_lt : ∀ k, h (x k) ≠ 0 → h (z k) < (1 - α) * h (x k)
  /-- Otherwise it ends at an acceptable point. -/
  feasibility_acceptable : ∀ k, h (x k) ≠ 0 →
    IsFilterAcceptable (insert (filterShift α (f (x k), h (x k))) (runFilter f h α θ x k))
      (f (z k), h (z k))
  /-- The optimality phase does not increase the objective. -/
  optimality_le : ∀ k, f (x (k + 1)) ≤ f (z k)
  /-- The optimality phase ends at an acceptable point. -/
  optimality_acceptable : ∀ k,
    IsFilterAcceptable (insert (filterShift α (f (x k), h (x k))) (runFilter f h α θ x k))
      (f (x (k + 1)), h (x (k + 1)))

variable (hr : IsFilterRun f h α θ x z)

include hr

/-- Every iterate is acceptable to the filter [GKV, Fact 2.2][GonzagaKarasVanti2004]. -/
theorem IsFilterRun.isFilterAcceptable (k : ℕ) :
    IsFilterAcceptable (runFilter f h α θ x k) (f (x k), h (x k)) := by
  cases k with
  | zero => simp [runFilter_zero, IsFilterAcceptable]
  | succ k =>
    refine (hr.optimality_acceptable k).mono ?_
    by_cases hk : IsFIteration f h θ x k
    · rw [runFilter_succ_of_isFIteration hk]
      exact subset_insert _ _
    · rw [runFilter_succ_of_not_isFIteration hk]

/-- In a run, `z k` satisfies the hypothesis on the filter in
`ConvexAnalysis.IsProjectedGradientStep.exists_forall_acceptable`, also at a feasible iterate. -/
theorem IsFilterRun.forall_mem_insert_runFilter_le_or_lt (k : ℕ) :
    ∀ q ∈ insert (filterShift α (f (x k), h (x k))) (runFilter f h α θ x k),
      f (z k) ≤ q.1 ∨ h (z k) < q.2 :=
  forall_mem_insert_filterShift_le_or_lt <| by
    by_cases hk : h (x k) = 0
    · exact Or.inl ⟨hk, hr.feasibility_eq k hk, hr.isFilterAcceptable k⟩
    · exact Or.inr (hr.feasibility_acceptable k hk)

/-- One of `f (x (k + 1)) < f (x k) - α h (x k)`, `h (x (k + 1)) < (1 - α) h (x k)` holds in every
iteration [GKV, Fact 2.3][GonzagaKarasVanti2004]. -/
theorem IsFilterRun.lt_or_lt_succ (k : ℕ) :
    f (x (k + 1)) < f (x k) - α * h (x k) ∨ h (x (k + 1)) < (1 - α) * h (x k) :=
  not_filterShift_le_iff.1 (hr.optimality_acceptable k _ (mem_insert_self _ _))

/-- After an `h`-iteration `j`, every later iterate satisfies the envelope condition against
`x j`. -/
theorem IsFilterRun.lt_or_lt {j k : ℕ} (hj : ¬IsFIteration f h θ x j) (hjk : j < k) :
    f (x k) < f (x j) - α * h (x j) ∨ h (x k) < (1 - α) * h (x j) :=
  not_filterShift_le_iff.1 (hr.isFilterAcceptable k _ ⟨j, hjk, hj, rfl⟩)

/-- **Along the `h`-iterations the infeasibility tends to `0`**, by the key lemma, if `f` is bounded
below on the iterates. No compactness or continuity is needed. -/
theorem IsFilterRun.tendsto_infeasibility (hα : 0 < α) (h0 : ∀ y, 0 ≤ h y)
    (hf : BddBelow (range fun k ↦ f (x k))) :
    Tendsto (fun k ↦ h (x k)) (atTop ⊓ 𝓟 {k | ¬IsFIteration f h θ x k}) (𝓝 0) :=
  tendsto_inf_principal_of_envelopeAcceptable hα (fun k _ ↦ h0 (x k))
    (hf.mono (image_subset_range _ _)) fun j hj k _ hjk ↦
    envelopeAcceptable_of_not_filterShift_le
      (hr.isFilterAcceptable k _ ⟨j, hjk, hj, rfl⟩)

/-- An `h`-iteration starts at an infeasible point, if `θ 0 ≤ 0`. -/
theorem IsFilterRun.infeasibility_pos (h0 : ∀ y, 0 ≤ h y) (hθ0 : θ 0 ≤ 0) {k : ℕ}
    (hk : ¬IsFIteration f h θ x k) : 0 < h (x k) := by
  refine lt_of_le_of_ne (h0 _) fun hz ↦ hk ?_
  have h1 := hr.lt_or_lt_succ k
  rw [← hz, mul_zero, mul_zero, sub_zero] at h1
  rw [IsFIteration, ← hz]
  linarith [h1.resolve_right (not_lt.2 (h0 _))]

/-- The filter slack is positive [GKV, Fact 2.4][GonzagaKarasVanti2004]. -/
theorem IsFilterRun.filterSlack_pos (hα : α < 1) (h0 : ∀ y, 0 ≤ h y) (hθ0 : θ 0 ≤ 0) (k : ℕ)
    (a : ℝ) : 0 < filterSlack (runFilter f h α θ x k) a := by
  refine ConvexAnalysis.filterSlack_pos (finite_runFilter k) ?_
  rintro q ⟨j, -, hj, rfl⟩
  exact mul_pos (sub_pos.2 hα) (hr.infeasibility_pos h0 hθ0 hj)

/-- The infeasibility `h (x k)` is at most the filter slack, if it is at most `1`. -/
theorem IsFilterRun.infeasibility_le_filterSlack {k : ℕ} (hk : h (x k) ≤ 1) :
    h (x k) ≤ filterSlack (runFilter f h α θ x k) (f (x k)) :=
  (hr.isFilterAcceptable k).le_filterSlack (finite_runFilter k) hk

omit hr in
/-- If all iterations from `N` on are `f`-iterations, the filter stays the same. -/
theorem runFilter_eq_of_forall_isFIteration {N : ℕ} (hN : ∀ k ≥ N, IsFIteration f h θ x k)
    {k : ℕ} (hk : N ≤ k) : runFilter f h α θ x k = runFilter f h α θ x N := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [runFilter_succ_of_isFIteration (hN k hk), ih]

/-- If from some iteration on all iterations are `f`-iterations, the slack is bounded below by a
positive constant. -/
theorem IsFilterRun.exists_forall_le_filterSlack (hα : α < 1) (h0 : ∀ y, 0 ≤ h y)
    (hθ : ∀ t, 0 ≤ t → 0 ≤ θ t) (hθ0 : θ 0 ≤ 0) {N : ℕ}
    (hN : ∀ k ≥ N, IsFIteration f h θ x k) :
    ∃ s > 0, ∀ k ≥ N, s ≤ filterSlack (runFilter f h α θ x k) (f (x k)) := by
  refine ⟨_, hr.filterSlack_pos hα h0 hθ0 N (f (x N)), fun k hk ↦ ?_⟩
  rw [runFilter_eq_of_forall_isFIteration hN hk]
  refine filterSlack_anti (finite_runFilter N) ?_
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have h1 := hN k hk
    have h2 := hθ _ (h0 (x k))
    rw [IsFIteration] at h1
    linarith

/-- [GKV, Lemma 4.2][GonzagaKarasVanti2004]: if `f (x (k + 1)) ≤ f (x k) + M h (x k)` in every
iteration, then `f` grows by at most `(M / α) h (x k)` as long as it stays above `f (x k)`. -/
theorem IsFilterRun.le_add_div_mul (hα0 : 0 < α) (hα1 : α < 1) (h0 : ∀ y, 0 ≤ h y)
    (hθ : ∀ t, 0 ≤ t → 0 ≤ θ t) {M : ℝ} (hM : 0 ≤ M)
    (hgrow : ∀ k, f (x (k + 1)) ≤ f (x k) + M * h (x k)) (n k : ℕ)
    (hk : ∀ i, k ≤ i → i ≤ k + n → f (x k) ≤ f (x i)) :
    f (x (k + n)) ≤ f (x k) + M / α * h (x k) := by
  have hnotF : ∀ i, f (x i) ≤ f (x (i + 1)) → ¬IsFIteration f h θ x i := fun i hi h1 ↦ by
    have h2 := hθ _ (h0 (x i))
    rw [IsFIteration] at h1
    linarith
  have hMα : M * h (x k) ≤ M / α * h (x k) :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hα0).2 (by nlinarith)) (h0 _)
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    classical
    -- the last index with `f ≤ f (x k) + M h (x k)`
    let Q : ℕ → Prop := fun i ↦ f (x (k + i)) ≤ f (x k) + M * h (x k)
    have hQ0 : Q 0 := by
      simp only [Q, add_zero]
      linarith [mul_nonneg hM (h0 (x k))]
    set m := Nat.findGreatest Q n with hm
    have hmQ : Q m := Nat.findGreatest_spec (Nat.zero_le n) hQ0
    have hmn : m ≤ n := Nat.findGreatest_le n
    have hgt : ∀ i, m < i → i ≤ n → f (x k) + M * h (x k) < f (x (k + i)) := fun i h1 h2 ↦
      not_le.1 (Nat.findGreatest_is_greatest h1 h2)
    rcases hmn.eq_or_lt with h1 | h1
    · rw [← h1]
      exact hmQ.trans (by linarith)
    have hm0 : m ≠ 0 := fun h2 ↦ by
      have h3 := hgt (m + 1) (Nat.lt_succ_self _) h1
      rw [h2, zero_add] at h3
      exact absurd (hgrow k) (not_le.2 h3)
    have hkJ := hnotF k (hk (k + 1) (by omega) (by omega))
    have h2 : h (x (k + m)) < (1 - α) * h (x k) := (hr.lt_or_lt hkJ (by omega)).resolve_left
      (not_lt.2 (by linarith [hk (k + m) (by omega) (by omega), mul_nonneg hα0.le (h0 (x k))]))
    have h3 := ih (n - m) (by omega) (k + m) (fun i hi1 hi2 ↦ by
        rcases hi1.eq_or_lt with rfl | hi1
        · exact le_rfl
        · obtain ⟨l, rfl⟩ : ∃ l, i = k + l := ⟨i - k, by omega⟩
          exact hmQ.trans (hgt l (by omega) (by omega)).le)
      (mul_le_mul_of_nonneg_right ((le_div_iff₀ hα0).2 (by nlinarith)) (h0 _))
    rw [show k + m + (n - m) = k + n by omega] at h3
    have h4 := mul_le_mul_of_nonneg_left h2.le (div_nonneg hM hα0.le)
    have h5 : M / α * ((1 - α) * h (x k)) = M / α * h (x k) - M * h (x k) := by
      field_simp
    simp only [Q] at hmQ
    linarith

/-- **The objective values converge** [GKV, Theorem 4.3][GonzagaKarasVanti2004], if they are bounded
and `f (x (k + 1)) ≤ f (x k) + M h (x k)` in every iteration. GKV also assume the efficiency (H6) of
the optimality phase; the proof does not need it, by
`ConvexAnalysis.IsFilterRun.tendsto_infeasibility`. -/
theorem IsFilterRun.exists_tendsto_objective (hα0 : 0 < α) (hα1 : α < 1) (h0 : ∀ y, 0 ≤ h y)
    (hθ : ∀ t, 0 ≤ t → 0 ≤ θ t) {M : ℝ}
    (hgrow : ∀ k, f (x (k + 1)) ≤ f (x k) + M * h (x k))
    (hb : BddBelow (range fun k ↦ f (x k))) (hB : BddAbove (range fun k ↦ f (x k))) :
    ∃ l, Tendsto (fun k ↦ f (x k)) atTop (𝓝 l) := by
  wlog hM : 0 < M generalizing M
  · exact this (M := 1) (fun k ↦ (hgrow k).trans (by nlinarith [h0 (x k), not_lt.1 hM]))
      one_pos
  set u : ℕ → ℝ := fun k ↦ f (x k) with hu
  have hb' : IsBoundedUnder (· ≥ ·) atTop u := hb.isBoundedUnder_of_range
  have hB' : IsBoundedUnder (· ≤ ·) atTop u := hB.isBoundedUnder_of_range
  refine ⟨liminf u atTop, tendsto_order.2
    ⟨fun a ha ↦ eventually_lt_of_lt_liminf ha hb', fun a ha ↦ ?_⟩⟩
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨b, hb1, hb2⟩ := exists_between ha
  have hfr : ∃ᶠ k in atTop, u k < b := frequently_lt_of_liminf_lt hB'.isCoboundedUnder_ge hb1
  set s : ℝ := (a - b) * α / M with hs
  have hs0 : 0 < s := by have := sub_pos.2 hb2; positivity
  have hT := hr.tendsto_infeasibility hα0 h0 hb
  have hev := eventually_inf_principal.1 (hT.eventually (gt_mem_nhds hs0))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨m, hNm, hm⟩ := frequently_atTop.1 hfr N
  obtain ⟨l, hml, hl⟩ := frequently_atTop.1 hne m
  rw [not_lt] at hl
  classical
  -- the last index in `[m, l]` with `f < b`
  let Q : ℕ → Prop := fun i ↦ m ≤ i ∧ u i < b
  set k := Nat.findGreatest Q l with hk
  have hkQ : Q k := Nat.findGreatest_spec hml ⟨le_rfl, hm⟩
  have hkl : k ≤ l := Nat.findGreatest_le l
  have hgt : ∀ i, k < i → i ≤ l → b ≤ u i := fun i h1 h2 ↦ by
    have := Nat.findGreatest_is_greatest (P := Q) h1 h2
    simp only [Q, not_and, not_lt] at this
    exact this (hkQ.1.trans h1.le)
  have hlt : k < l := lt_of_le_of_ne hkl fun h ↦ by
    have := hkQ.2
    rw [h] at this
    linarith
  have h1 := hr.le_add_div_mul hα0 hα1 h0 hθ hM.le hgrow (l - k) k fun i h1 h2 ↦ by
    rcases h1.eq_or_lt with rfl | h1
    · exact le_rfl
    · exact hkQ.2.le.trans (hgt i h1 (by omega))
  rw [show k + (l - k) = l by omega] at h1
  have hkJ : ¬IsFIteration f h θ x k := fun h2 ↦ by
    have h3 := hgt (k + 1) (Nat.lt_succ_self _) hlt
    have h4 := hθ _ (h0 (x k))
    have h5 := hkQ.2
    rw [IsFIteration] at h2
    simp only [hu] at h3 h5
    linarith
  have h2 : h (x k) < s := hN k (hNm.trans hkQ.1) hkJ
  have h3 := mul_lt_mul_of_pos_left h2 (div_pos hM hα0)
  have h4 : M / α * s = a - b := by
    rw [hs]
    field_simp
  have h5 := hkQ.2
  simp only [hu] at hl h5
  linarith

/-- If the margin satisfies `θ t ≥ δ(s) > 0` for `t ≥ s > 0`, as `θ t = min (t ^ 2) ε`, **the
infeasibility of all iterates tends to `0`**: along the `h`-iterations by the key lemma, along the
`f`-iterations since the objective values converge. -/
theorem IsFilterRun.tendsto_infeasibility_atTop (hα0 : 0 < α) (hα1 : α < 1) (h0 : ∀ y, 0 ≤ h y)
    (hθ : ∀ t, 0 ≤ t → 0 ≤ θ t) (hθpos : ∀ s > 0, ∃ δ > 0, ∀ t ≥ s, δ ≤ θ t) {M : ℝ}
    (hgrow : ∀ k, f (x (k + 1)) ≤ f (x k) + M * h (x k))
    (hb : BddBelow (range fun k ↦ f (x k))) (hB : BddAbove (range fun k ↦ f (x k))) :
    Tendsto (fun k ↦ h (x k)) atTop (𝓝 0) := by
  obtain ⟨l, hl⟩ := hr.exists_tendsto_objective hα0 hα1 h0 hθ hgrow hb hB
  have hd : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa using hl.sub (hl.comp (tendsto_add_atTop_nat 1))
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (h0 _), fun s hs ↦ ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := hθpos s hs
  filter_upwards [hd.eventually (gt_mem_nhds hδ),
    eventually_inf_principal.1 ((hr.tendsto_infeasibility hα0 h0 hb).eventually (gt_mem_nhds hs))]
    with k h1 h2
  by_cases hk : IsFIteration f h θ x k
  · by_contra h3
    have h4 := hδ' _ (not_lt.1 h3)
    rw [IsFIteration] at hk
    linarith
  · exact h2 hk

variable {X S : Set P} {a : P}

/-- Near a feasible point at which every iteration decreases `f` by at least `M √H` with the filter
slack `H`, the hypothesis (H4) of GKV, every iteration is an `f`-iteration
[GKV, Lemma 2.5][GonzagaKarasVanti2004]. -/
theorem IsFilterRun.exists_forall_isFIteration [TopologicalSpace P] (hα : α < 1) (h0 : ∀ y, 0 ≤ h y)
    (hθ : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → θ t ≤ ε * √t)
    (hh : ContinuousOn h X) (hx : ∀ k, x k ∈ X) (haX : a ∈ X) (ha : h a = 0)
    (H4 : ∃ M > 0, ∃ V ∈ 𝓝 a, ∀ k, x k ∈ V →
      M * √(filterSlack (runFilter f h α θ x k) (f (x k))) ≤ f (x k) - f (x (k + 1))) :
    ∃ V ∈ 𝓝 a, ∀ k, x k ∈ V → IsFIteration f h θ x k := by
  obtain ⟨M, hM, V, hV, hMV⟩ := H4
  obtain ⟨δ, hδ, hδ'⟩ := hθ (M / 2) (half_pos hM)
  have hθ0 : θ 0 ≤ 0 := nonpos_of_forall_le_mul_sqrt hθ
  have h1 : ∀ᶠ y in 𝓝[X] a, h y < min δ 1 :=
    (hh a haX).eventually (gt_mem_nhds (by rw [ha]; exact lt_min hδ one_pos))
  refine ⟨V ∩ {y | y ∈ X → h y < min δ 1}, inter_mem hV (eventually_nhdsWithin_iff.1 h1),
    fun k hk ↦ ?_⟩
  have h2 := hk.2 (hx k)
  have h3 := hδ' _ (h0 (x k)) (h2.trans_le (min_le_left _ _))
  have h4 := hMV k hk.1
  have h5 := Real.sqrt_le_sqrt
    (hr.infeasibility_le_filterSlack (h2.le.trans (min_le_right _ _)))
  have h6 := Real.sqrt_pos.2 (hr.filterSlack_pos hα h0 hθ0 k (f (x k)))
  rw [IsFIteration]
  nlinarith

/-- **Global convergence of the filter algorithm, first form**
[GKV, Theorem 2.7][GonzagaKarasVanti2004]: the iterates have a feasible stationary cluster point.
Let `x k` lie in a compact set `X` on which `f` and the measure of infeasibility `h ≥ 0` are
continuous, and let `S` be a set (the stationary points) such that at every feasible cluster point
outside `S` the hypothesis (H4) of GKV holds: near it, every complete iteration decreases `f` by at
least `M √H`, with the filter slack `H`. The margin `θ` may be `0` (GKV's Algorithm 2.1) or any
`θ ≥ 0` with `θ t = o(√t)` at `0`. -/
theorem IsFilterRun.exists_mapClusterPt_mem [TopologicalSpace P] (hα0 : 0 < α) (hα1 : α < 1)
    (h0 : ∀ y, 0 ≤ h y) (hθ : ∀ t, 0 ≤ t → 0 ≤ θ t)
    (hθo : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → θ t ≤ ε * √t)
    (hX : IsCompact X) (hf : ContinuousOn f X) (hh : ContinuousOn h X) (hx : ∀ k, x k ∈ X)
    (H4 : ∀ a ∈ X, MapClusterPt a atTop x → h a = 0 → a ∉ S → ∃ M > 0, ∃ V ∈ 𝓝 a, ∀ k, x k ∈ V →
      M * √(filterSlack (runFilter f h α θ x k) (f (x k))) ≤ f (x k) - f (x (k + 1))) :
    ∃ a ∈ X, MapClusterPt a atTop x ∧ h a = 0 ∧ a ∈ S := by
  have hθ0 : θ 0 ≤ 0 := nonpos_of_forall_le_mul_sqrt hθo
  -- an ultrafilter along which `h → 0` gives a feasible cluster point
  have hcl : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → Tendsto (fun k ↦ h (x k)) U (𝓝 0) →
      ∃ a ∈ X, MapClusterPt a atTop x ∧ h a = 0 ∧ Tendsto x U (𝓝 a) := by
    intro U hU hU0
    obtain ⟨a, haX, ha⟩ := hX.ultrafilter_le_nhds (U.map x)
      (tendsto_principal.2 (Eventually.of_forall hx))
    have ha' : Tendsto x U (𝓝 a) := ha
    refine ⟨a, haX, mapClusterPt_iff_ultrafilter.2 ⟨U, hU, ha'⟩, ?_, ha'⟩
    exact tendsto_nhds_unique ((hh a haX).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ha', Eventually.of_forall hx⟩)) hU0
  have hbdd : Bornology.IsBounded (f '' X) := (hX.image_of_continuousOn hf).isBounded
  have hsub : range (fun k ↦ f (x k)) ⊆ f '' X := by
    rintro _ ⟨k, rfl⟩
    exact ⟨x k, hx k, rfl⟩
  have hb : BddBelow (range fun k ↦ f (x k)) := hbdd.bddBelow.mono hsub
  by_contra hne
  have hS : ∀ a ∈ X, MapClusterPt a atTop x → h a = 0 → a ∉ S := fun a haX ha h1 h2 ↦
    hne ⟨a, haX, ha, h1, h2⟩
  -- eventually all iterations are `f`-iterations
  have hF : ∀ᶠ k in atTop, IsFIteration f h θ x k := by
    by_contra h1
    have h2 : (atTop ⊓ 𝓟 {k | ¬IsFIteration f h θ x k}).NeBot :=
      frequently_mem_iff_neBot.1 (not_eventually.1 h1)
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {k | ¬IsFIteration f h θ x k})
    obtain ⟨a, haX, hac, ha, hxa⟩ := hcl U (hU.trans inf_le_left)
      ((hr.tendsto_infeasibility hα0 h0 hb).mono_left hU)
    obtain ⟨V, hV, hVF⟩ := hr.exists_forall_isFIteration hα1 h0 hθo hh hx haX ha
      (H4 a haX hac ha (hS a haX hac ha))
    have h3 : ∀ᶠ k in (U : Filter ℕ), ¬IsFIteration f h θ x k :=
      (hU.trans inf_le_right) (mem_principal_self _)
    obtain ⟨k, hk1, hk2⟩ := (h3.and (hxa.eventually_mem hV)).exists
    exact hk1 (hVF k hk2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hF
  obtain ⟨s, hs, hsH⟩ := hr.exists_forall_le_filterSlack hα1 h0 hθ hθ0 hN
  -- `f` decreases and converges
  have hanti : Antitone fun n ↦ f (x (n + N)) := antitone_nat_of_succ_le fun n ↦ by
    have h1 := hN (n + N) (Nat.le_add_left _ _)
    have h2 := hθ _ (h0 (x (n + N)))
    rw [IsFIteration] at h1
    rw [show n + 1 + N = n + N + 1 by omega]
    linarith
  have hlim := tendsto_atTop_ciInf hanti (hb.mono (range_comp_subset_range (· + N)
    fun k ↦ f (x k)))
  have hlim' := (tendsto_add_atTop_iff_nat (f := fun k ↦ f (x k)) N).1 hlim
  have hd : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa using hlim'.sub (hlim'.comp (tendsto_add_atTop_nat 1))
  -- `h (x k)` has the cluster point `0`
  have hfr : ∀ c > 0, ∃ᶠ k in atTop, h (x k) < c := by
    intro c hc h1
    have h2 : ∀ᶠ k in atTop, h (x (k + 1)) ≤ h (x k) - α * c := by
      filter_upwards [h1, hd.eventually (gt_mem_nhds (mul_pos hα0 hc))] with k h2 h3
      have h4 := mul_le_mul_of_nonneg_left (not_lt.1 h2) hα0.le
      rcases hr.lt_or_lt_succ k with h5 | h5
      · linarith
      · linarith
    obtain ⟨K, hK⟩ := eventually_atTop.1 h2
    have h3 : ∀ n : ℕ, h (x (K + n)) ≤ h (x K) - n * (α * c) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have := hK (K + n) (Nat.le_add_right _ _)
        push_cast
        rw [← add_assoc]
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (h (x K) / (α * c))
    rw [div_lt_iff₀ (mul_pos hα0 hc)] at hn
    linarith [h3 n, h0 (x (K + n))]
  have h0cl : MapClusterPt 0 atTop fun k ↦ h (x k) := by
    refine mapClusterPt_iff_frequently.2 fun V hV ↦ ?_
    obtain ⟨c, hc, hcV⟩ := Metric.mem_nhds_iff.1 hV
    refine (hfr c hc).mono fun k hk ↦ hcV ?_
    rwa [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (h0 _)]
  obtain ⟨U, hU, hU0⟩ := mapClusterPt_iff_ultrafilter.1 h0cl
  obtain ⟨a, haX, hac, ha, hxa⟩ := hcl U hU hU0
  obtain ⟨M, hM, V, hV, hMV⟩ := H4 a haX hac ha (hS a haX hac ha)
  have hpos : 0 < M * √s := mul_pos hM (Real.sqrt_pos.2 hs)
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := (((hxa.eventually_mem hV).and
    ((hd.eventually (gt_mem_nhds hpos)).filter_mono hU)).and
    ((eventually_ge_atTop N).filter_mono hU)).exists
  have h1 := hMV k hk1
  have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsH k hk3)) hM.le
  linarith

variable [PseudoMetricSpace P]

/-- **The conditions on the two phases separately give (H4)**
[GKV, Lemmas 2.8 and 2.9][GonzagaKarasVanti2004]: let the feasibility phase satisfy
`dist (z k) (x k) ≤ C h (x k)` (H5), let `f` be Lipschitz on a set containing all `x k` and `z k`,
and let the optimality phase satisfy near the feasible point `a`
`f (z k) - f (x (k + 1)) ≥ M √H` (H6) and `≥ M dist (x (k + 1)) (z k)` (H7). Then near `a` the
complete iteration decreases `f` by at least `M' √H` and `M' dist (x (k + 1)) (x k)`. -/
theorem IsFilterRun.exists_forall_le_sub (h0 : ∀ y, 0 ≤ h y) (hh : ContinuousOn h X)
    (hx : ∀ k, x k ∈ X) (hz : ∀ k, z k ∈ X) {K : NNReal} (hf : LipschitzOnWith K f X) {C : ℝ}
    (H5 : ∀ k, dist (z k) (x k) ≤ C * h (x k)) (haX : a ∈ X) (ha : h a = 0)
    (H67 : ∃ M > 0, ∃ V ∈ 𝓝 a, ∀ k, x k ∈ V →
      M * √(filterSlack (runFilter f h α θ x k) (f (x k))) ≤ f (z k) - f (x (k + 1)) ∧
      M * dist (x (k + 1)) (z k) ≤ f (z k) - f (x (k + 1))) :
    ∃ M > 0, ∃ V ∈ 𝓝 a, ∀ k, x k ∈ V →
      M * √(filterSlack (runFilter f h α θ x k) (f (x k))) ≤ f (x k) - f (x (k + 1)) ∧
      M * dist (x (k + 1)) (x k) ≤ f (x k) - f (x (k + 1)) := by
  obtain ⟨M, hM, V, hV, hMV⟩ := H67
  set C' : ℝ := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hC0 : 0 < C' := zero_lt_one.trans_le hC1
  set c : ℝ := min 1 (M / (2 * (K + 1) * C')) with hc
  have hK : (0 : ℝ) < K + 1 := by positivity
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have h1 : ∀ᶠ y in 𝓝[X] a, h y < c ^ 2 :=
    (hh a haX).eventually (gt_mem_nhds (by rw [ha]; positivity))
  refine ⟨min (M / 2) (M / (2 * (C' + 1))), lt_min (by positivity) (by positivity),
    V ∩ {y | y ∈ X → h y < c ^ 2}, inter_mem hV (eventually_nhdsWithin_iff.1 h1), fun k hk ↦ ?_⟩
  obtain ⟨h2, h3⟩ := hMV k hk.1
  have h4 := hk.2 (hx k)
  set R := √(filterSlack (runFilter f h α θ x k) (f (x k))) with hR
  set D := f (z k) - f (x (k + 1)) with hD
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hc1 : c ≤ 1 := min_le_left _ _
  have h5 : √(h (x k)) ≤ c := (Real.sqrt_le_sqrt h4.le).trans_eq (Real.sqrt_sq hc0.le)
  have h6 : √(h (x k)) ≤ R := Real.sqrt_le_sqrt
    (hr.infeasibility_le_filterSlack (h4.le.trans (pow_le_one₀ hc0.le hc1)))
  have h7 : h (x k) ≤ c * R := by
    calc h (x k) = √(h (x k)) * √(h (x k)) := (Real.mul_self_sqrt (h0 _)).symm
      _ ≤ c * R := mul_le_mul h5 h6 (Real.sqrt_nonneg _) hc0.le
  have h8 : dist (z k) (x k) ≤ C' * h (x k) :=
    (H5 k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 _))
  -- `(K + 1) C' h (x k) ≤ D / 2`
  have h9 : (K + 1) * C' * h (x k) ≤ D / 2 := by
    have h10 : c * (2 * (K + 1) * C') ≤ M := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    have h11 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ (K + 1) * C')
    have h12 := mul_le_mul_of_nonneg_right h10 hR0
    nlinarith
  have h10 : |f (z k) - f (x k)| ≤ K * dist (z k) (x k) := by
    simpa [Real.dist_eq] using hf.dist_le_mul _ (hz k) _ (hx k)
  have h11 : D / 2 ≤ f (x k) - f (x (k + 1)) := by
    have h12 := (abs_le.1 h10).2
    have h13 := mul_le_mul_of_nonneg_left h8 K.2
    have h14 : 0 ≤ C' * h (x k) := mul_nonneg hC0.le (h0 _)
    have h15 : (K : ℝ) * (C' * h (x k)) ≤ D / 2 := by nlinarith
    have h16 : (K : ℝ) * dist (z k) (x k) ≤ K * (C' * h (x k)) := h13
    simp only [hD] at h15 ⊢
    linarith
  have hD0 : 0 ≤ D := (mul_nonneg hM.le hR0).trans h2
  constructor
  · calc min (M / 2) (M / (2 * (C' + 1))) * R ≤ M / 2 * R := by gcongr; exact min_le_left _ _
      _ ≤ D / 2 := by linarith
      _ ≤ _ := h11
  · refine le_trans ?_ h11
    have h12 : dist (x (k + 1)) (x k) ≤ dist (x (k + 1)) (z k) + C' * h (x k) :=
      (dist_triangle _ (z k) _).trans (by linarith)
    have h13 : h (x k) * M ≤ D := by
      calc h (x k) * M ≤ c * R * M := by gcongr
        _ ≤ 1 * R * M := by gcongr
        _ = M * R := by ring
        _ ≤ D := h2
    have h14 : M * dist (x (k + 1)) (x k) ≤ (C' + 1) * D := by
      have h15 := mul_le_mul_of_nonneg_left h12 hM.le
      have h16 := mul_le_mul_of_nonneg_left h13 hC0.le
      linarith
    calc min (M / 2) (M / (2 * (C' + 1))) * dist (x (k + 1)) (x k)
        ≤ M / (2 * (C' + 1)) * dist (x (k + 1)) (x k) := by gcongr; exact min_le_right _ _
      _ = M * dist (x (k + 1)) (x k) / (2 * (C' + 1)) := by ring
      _ ≤ (C' + 1) * D / (2 * (C' + 1)) := by gcongr
      _ = D / 2 := by field_simp

/-- **Global convergence of the filter algorithm, second form**
[GKV, Theorem 4.5][GonzagaKarasVanti2004]: with a margin `θ` that is `o(√t)` at `0` and bounded
below by positive numbers away from `0`, as `θ t = min (t ^ 2) ε`, **every** cluster point `a ∈ X`
of the iterates is feasible and stationary. Let `x k`, `z k` lie in a bounded set `X` on which `f`
is Lipschitz and `h ≥ 0` continuous, and assume `dist (z k) (x k) ≤ C h (x k)` for the feasibility
phase (H5). `S` is a set (the stationary points) such that the optimality phase satisfies (H6), (H7)
near `a`, if `a` is feasible and outside `S`; nothing is assumed at other cluster points. The
hypothesis `a ∈ X` holds if `X` is closed. -/
theorem IsFilterRun.mem_of_mapClusterPt (hα0 : 0 < α) (hα1 : α < 1) (h0 : ∀ y, 0 ≤ h y)
    (hθ : ∀ t, 0 ≤ t → 0 ≤ θ t) (hθo : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → θ t ≤ ε * √t)
    (hθpos : ∀ s > 0, ∃ δ > 0, ∀ t ≥ s, δ ≤ θ t)
    (hX : Bornology.IsBounded X) {K : NNReal} (hf : LipschitzOnWith K f X) (hh : ContinuousOn h X)
    (hx : ∀ k, x k ∈ X) (hz : ∀ k, z k ∈ X) {C : ℝ} (H5 : ∀ k, dist (z k) (x k) ≤ C * h (x k))
    (H67 : h a = 0 → a ∉ S → ∃ M > 0, ∃ V ∈ 𝓝 a, ∀ k, x k ∈ V →
      M * √(filterSlack (runFilter f h α θ x k) (f (x k))) ≤ f (z k) - f (x (k + 1)) ∧
      M * dist (x (k + 1)) (z k) ≤ f (z k) - f (x (k + 1)))
    (haX : a ∈ X) (hac : MapClusterPt a atTop x) : h a = 0 ∧ a ∈ S := by
  have hθ0 : θ 0 ≤ 0 := nonpos_of_forall_le_mul_sqrt hθo
  have hbdd : Bornology.IsBounded (f '' X) := by
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hX
    refine Metric.isBounded_iff.2 ⟨K * D, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩
    exact (hf.dist_le_mul _ hy _ hw).trans (mul_le_mul_of_nonneg_left (hD hy hw) K.2)
  have hsub : range (fun k ↦ f (x k)) ⊆ f '' X := by
    rintro _ ⟨k, rfl⟩
    exact ⟨x k, hx k, rfl⟩
  have hgrow : ∀ k, f (x (k + 1)) ≤ f (x k) + K * C * h (x k) := fun k ↦ by
    have h1 : |f (z k) - f (x k)| ≤ K * dist (z k) (x k) := by
      simpa [Real.dist_eq] using hf.dist_le_mul _ (hz k) _ (hx k)
    have h2 : (K : ℝ) * dist (z k) (x k) ≤ K * (C * h (x k)) :=
      mul_le_mul_of_nonneg_left (H5 k) K.2
    linarith [(abs_le.1 h1).2, hr.optimality_le k]
  have hb := hbdd.bddBelow.mono hsub
  have hB := hbdd.bddAbove.mono hsub
  have hT := hr.tendsto_infeasibility_atTop hα0 hα1 h0 hθ hθpos hgrow hb hB
  have ha : h a = 0 := by
    obtain ⟨U, hU, hxa⟩ := mapClusterPt_iff_ultrafilter.1 hac
    exact tendsto_nhds_unique ((hh a haX).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hxa, Eventually.of_forall hx⟩)) (hT.mono_left hU)
  refine ⟨ha, ?_⟩
  by_contra haS
  obtain ⟨M, hM, V, hV, hMV⟩ := hr.exists_forall_le_sub h0 hh hx hz hf H5 haX ha
    (H67 ha haS)
  obtain ⟨V', hV', hVF⟩ := hr.exists_forall_isFIteration hα1 h0 hθo hh hx haX ha
    ⟨M, hM, V, hV, fun k hk ↦ (hMV k hk).1⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (inter_mem hV hV')
  obtain ⟨l, hl⟩ := hr.exists_tendsto_objective hα0 hα1 h0 hθ hgrow hb hB
  have hMε : 0 < M * (ε / 2) := by positivity
  -- once near `a`, the iterates stay near `a`
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq _ hMε
  obtain ⟨n, hNn, hn⟩ := frequently_atTop.1
    (mapClusterPt_iff_frequently.1 hac _ (ball_mem_nhds a (half_pos hε))) N
  have hstay : ∀ i, x (n + i) ∈ ball a ε ∧
      M * dist (x (n + i)) (x n) ≤ f (x n) - f (x (n + i)) := by
    intro i
    induction i with
    | zero =>
      simp only [add_zero, dist_self, mul_zero, sub_self, le_refl, and_true]
      exact ball_subset_ball (by linarith) hn
    | succ i ih =>
      have h1 := (hMV _ (hεV ih.1).1).2
      have h2 : M * dist (x (n + i + 1)) (x n) ≤ f (x n) - f (x (n + i + 1)) := by
        have h3 := mul_le_mul_of_nonneg_left
          (dist_triangle (x (n + i + 1)) (x (n + i)) (x n)) hM.le
        linarith [ih.2]
      refine ⟨?_, h2⟩
      have h3 := hN n hNn (n + i + 1) (by omega)
      rw [Real.dist_eq] at h3
      have h4 : dist (x (n + i + 1)) (x n) < ε / 2 :=
        lt_of_mul_lt_mul_left (h2.trans_lt ((le_abs_self _).trans_lt h3)) hM.le
      have h5 := dist_triangle (x (n + i + 1)) (x n) a
      rw [mem_ball] at hn ⊢
      rw [← add_assoc]
      linarith
  have hF : ∀ k ≥ n, IsFIteration f h θ x k := fun k hk ↦ by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hVF _ (hεV (hstay i).1).2
  obtain ⟨s, hs, hsH⟩ := hr.exists_forall_le_filterSlack hα1 h0 hθ hθ0 hF
  have hd : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa using hl.sub (hl.comp (tendsto_add_atTop_nat 1))
  have hpos : 0 < M * √s := mul_pos hM (Real.sqrt_pos.2 hs)
  obtain ⟨k, hk1, hk2⟩ := ((hd.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop n)).exists
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk2
  have h1 := (hMV _ (hεV (hstay i).1).1).1
  have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsH _ hk2)) hM.le
  linarith

omit hr in
/-- The margin `θ t = min (t ^ 2) ε` of the modified algorithm [GKV, Section 4.2]
[GonzagaKarasVanti2004], `ε > 0`, satisfies the hypotheses on `θ`. -/
theorem min_sq_margin {ε : ℝ} (hε : 0 < ε) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ min (t ^ 2) ε) ∧
      (∀ η > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ → min (t ^ 2) ε ≤ η * √t) ∧
      ∀ s > 0, ∃ δ > 0, ∀ t : ℝ, t ≥ s → δ ≤ min (t ^ 2) ε := by
  refine ⟨fun t _ ↦ le_min (sq_nonneg t) hε.le, fun η hη ↦ ⟨min 1 η, lt_min one_pos hη,
    fun t ht0 ht ↦ (min_le_left _ _).trans ?_⟩, fun s hs ↦ ⟨min (s ^ 2) ε,
    lt_min (by positivity) hε, fun t ht ↦ min_le_min_right _ (by gcongr)⟩⟩
  have h1 : t ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith [ht.trans_le (min_le_left 1 η)])
  calc t ^ 2 = t * t := sq t
    _ ≤ η * √t := mul_le_mul (ht.le.trans (min_le_right _ _)) h1 ht0 hη.le

end Run

end ConvexAnalysis
