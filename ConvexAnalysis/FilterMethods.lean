/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.MeritFunctions

/-!
# Filters for constrained optimization

A filter method for `min f` subject to constraints keeps the objective `f` and a measure of
infeasibility `h ≥ 0` apart, instead of adding them up in a merit function: a trial point is
accepted if no pair `(f j, h j)` of a stored set, the filter, dominates its pair `(f, h)`
[NW, Section 15.4][NW]. This file treats the filter itself: dominance, the filter update, the
envelope conditions [NW, (15.33)][NW], and the key lemma, which says when a filter forces the
infeasibility to `0`. Convergence theorems for algorithms are in
`ConvexAnalysis.FilterGlobalConvergence` and `ConvexAnalysis.TrustRegionFilter`.

## Main definitions

* `ConvexAnalysis.IsFilterAcceptable`, `ConvexAnalysis.IsParetoFilter`,
  `ConvexAnalysis.filterInsert`: acceptability, filters and the filter update
  [NW, Definition 15.2][NW].
* `ConvexAnalysis.EnvelopeAcceptable`, `ConvexAnalysis.SlantingEnvelopeAcceptable`: the envelope
  condition (15.33), and its variant with `h⁺` in the first inequality.
* `ConvexAnalysis.filterShift`: the shifted pair that Gonzaga, Karas and Vanti put into the filter.
* `ConvexAnalysis.filterSeq`: the filter of a sequence of accepted pairs, without dominated pairs.

## Main statements

* `ConvexAnalysis.IsParetoFilter.filterInsert`,
  `ConvexAnalysis.isFilterAcceptable_filterInsert_iff`: the update gives a filter again, and the
  acceptable region loses exactly what the new pair dominates.
* `ConvexAnalysis.not_isFilterAcceptable_maratos`: **a filter rejects the Maratos step** as well
  [NW, Example 15.4][NW].
* `ConvexAnalysis.tendsto_zero_of_envelopeAcceptable`,
  `ConvexAnalysis.tendsto_zero_of_slantingEnvelopeAcceptable`: **the key lemma**: if `h k ≥ 0`, `f`
  is bounded below and every pair satisfies one of the envelope conditions against *all* earlier
  pairs, then `h k → 0`, for the whole sequence.
  `ConvexAnalysis.tendsto_inf_principal_of_envelopeAcceptable` and
  `ConvexAnalysis.tendsto_inf_principal_of_slantingEnvelopeAcceptable`: the same along a set `J` of
  indices, with conditions on the pairs with index in `J` only.
* `ConvexAnalysis.tendsto_zero_of_forall_mem_filterSeq`: with the slanting envelope it suffices that
  each pair satisfies the condition against the current filter.
* `ConvexAnalysis.exists_filterSeq_not_tendsto`: with (15.33) this is false: the removal of
  dominated pairs can keep `h k = 1` infinitely often.
  `ConvexAnalysis.exists_isFilterAcceptable_not_tendsto` and
  `ConvexAnalysis.exists_envelopeAcceptable_not_tendsto`: the envelope and the lower bound on `f`
  are needed.

## Implementation notes

* **Pairs and dominance.** Pairs are elements `(f, h)` of `ℝ × ℝ`, and "`q` dominates `p`" is the
  product order `q ≤ p`. By part (a) of [NW, Definition 15.2][NW] every pair dominates itself; in
  part (b), "no pair dominates any other" refers to different pairs, which is Mathlib's
  `IsAntichain`.
* **Proof of the key lemma.** The second alternative `h k ≤ (1 - β) h j` is a transitive relation,
  so by Ramsey's theorem (Mathlib's `exists_increasing_or_nonincreasing_subseq`) a subsequence with
  `h ≥ ε` has a further one on which the same alternative holds for all pairs. Then `h` or `f`
  decreases by at least `β ε` in every step, which is impossible. So no upper bound on `h` or `f` is
  needed.
* **The two envelopes.** With the slanting envelope a dominating pair forbids all that the dominated
  one forbids (`ConvexAnalysis.SlantingEnvelopeAcceptable.of_le`); with (15.33) it does not
  (`ConvexAnalysis.exists_envelopeAcceptable_not_of_le`). NW say only that the variant "may be
  advantageous" for purposes of analysis. [NW, Algorithm 15.1][NW] is a framework without a
  convergence claim, so the counterexamples illustrate what it leaves open and are not errors of NW.
  On `ℝ²` with `f y = y₀` and the constraint `y₁ = 0`, every sequence of pairs with `h ≥ 0` is the
  sequence of pairs of some points.
* Mathlib search (December 2026): no filter methods or other nonlinear programming methods; searches
  of its pull requests for "filter method", "filter SQP", "feasibility restoration" and "Pareto
  filter" found nothing related. optlib and ReasBook (all version branches, searched on 2026-12-26)
  have no filter method.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections 15.4
  and 15.5.
* [C. C. Gonzaga, E. Karas, M. Vanti, *A globally convergent filter method for nonlinear
  programming*][GonzagaKarasVanti2004], SIAM J. Optim. 14 (2004), 646–669.

## Tags

filter method, nonlinear programming, dominance, Pareto filter, envelope, infeasibility, Maratos
effect
-/

@[expose] public section

open Set Filter Topology Metric

namespace ConvexAnalysis

/-! ### Dominance, filters and acceptability -/

section Filters

variable {F G : Set (ℝ × ℝ)} {p q r : ℝ × ℝ} {α β : ℝ}

/-- `p = (f, h)` is **acceptable to the filter** `F` if no pair of `F` dominates it
[NW, Definition 15.2 (c)][NW]. Dominance `q.1 ≤ p.1 ∧ q.2 ≤ p.2` is the product order `q ≤ p` on
`ℝ × ℝ`. -/
def IsFilterAcceptable (F : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := ∀ q ∈ F, ¬q ≤ p

/-- A **filter**: a set of pairs `(f, h)` none of which dominates another one
[NW, Definition 15.2 (b)][NW]. Every pair dominates itself in the sense of part (a) of the
definition, so "any other" is needed. -/
def IsParetoFilter (F : Set (ℝ × ℝ)) : Prop := IsAntichain (· ≤ ·) F

/-- The **filter update**: add the pair `p` and remove the pairs that `p` dominates. -/
def filterInsert (F : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Set (ℝ × ℝ) := insert p {q ∈ F | ¬p ≤ q}

/-- Acceptability means that `p` lies outside the upper closure of `F`, the forbidden region. -/
theorem isFilterAcceptable_iff_notMem_upperClosure :
    IsFilterAcceptable F p ↔ p ∉ upperClosure F := by
  simp [IsFilterAcceptable, mem_upperClosure]

/-- Acceptability to a larger filter is stronger. -/
theorem IsFilterAcceptable.mono (h : IsFilterAcceptable G p) (hFG : F ⊆ G) :
    IsFilterAcceptable F p := fun q hq ↦ h q (hFG hq)

/-- **The filter update gives a filter** if the new pair is acceptable. -/
theorem IsParetoFilter.filterInsert (hF : IsParetoFilter F) (hp : IsFilterAcceptable F p) :
    IsParetoFilter (filterInsert F p) :=
  (IsAntichain.subset hF (sep_subset _ _)).insert (fun q hq _ ↦ hp q hq.1) fun _ hq _ ↦ hq.2

/-- A finite filter stays finite. -/
theorem finite_filterInsert (hF : F.Finite) : (filterInsert F p).Finite :=
  (hF.subset (sep_subset _ _)).insert _

/-- **Removing dominated pairs does not change the acceptable region**: a pair is acceptable to the
updated filter iff it is acceptable to the old one and `p` does not dominate it. -/
theorem isFilterAcceptable_filterInsert_iff :
    IsFilterAcceptable (filterInsert F p) r ↔ IsFilterAcceptable F r ∧ ¬p ≤ r := by
  refine ⟨fun h ↦ ⟨fun q hq hqr ↦ ?_, h p (mem_insert_self _ _)⟩, fun h q hq ↦ ?_⟩
  · by_cases hpq : p ≤ q
    · exact h p (mem_insert_self _ _) (hpq.trans hqr)
    · exact h q (mem_insert_of_mem _ ⟨hq, hpq⟩) hqr
  · rcases hq with rfl | hq
    · exact h.2
    · exact h.1 q hq.1

/-- **The acceptable region only shrinks** under the filter update. -/
theorem IsFilterAcceptable.of_filterInsert (h : IsFilterAcceptable (filterInsert F p) r) :
    IsFilterAcceptable F r := (isFilterAcceptable_filterInsert_iff.1 h).1

/-! ### The envelope conditions -/

/-- The **envelope condition** [NW, (15.33)][NW] of a new pair `p = (f⁺, h⁺)` against a filter pair
`q = (f j, h j)`: `f⁺ ≤ f j - β h j` or `h⁺ ≤ h j - β h j`. -/
def EnvelopeAcceptable (β : ℝ) (p q : ℝ × ℝ) : Prop :=
  p.1 ≤ q.1 - β * q.2 ∨ p.2 ≤ q.2 - β * q.2

/-- The **slanting envelope condition**, the variant of [NW, (15.33)][NW] with `h⁺` in the first
inequality: `f⁺ ≤ f j - β h⁺` or `h⁺ ≤ h j - β h j`. -/
def SlantingEnvelopeAcceptable (β : ℝ) (p q : ℝ × ℝ) : Prop :=
  p.1 ≤ q.1 - β * p.2 ∨ p.2 ≤ q.2 - β * q.2

/-- The slanting envelope with `β ≥ 0` implies the envelope (15.33) with `β (1 - β)`, for
`h j ≥ 0`. (For `β > 1` this number is negative.) -/
theorem SlantingEnvelopeAcceptable.envelopeAcceptable (h : SlantingEnvelopeAcceptable β p q)
    (hβ0 : 0 ≤ β) (hq : 0 ≤ q.2) : EnvelopeAcceptable (β * (1 - β)) p q := by
  unfold SlantingEnvelopeAcceptable at h
  unfold EnvelopeAcceptable
  by_cases h2 : p.2 ≤ q.2 - β * q.2
  · right
    nlinarith [mul_nonneg (mul_nonneg hβ0 hβ0) hq]
  · left
    have h1 := h.resolve_right h2
    nlinarith [mul_le_mul_of_nonneg_left (not_le.1 h2).le hβ0]

/-- **The slanting envelope is compatible with the removal of dominated pairs**: if `q'` dominates
`q`, a pair acceptable to `q'` is acceptable to `q`. For (15.33) itself this fails
(`ConvexAnalysis.exists_envelopeAcceptable_not_of_le`). -/
theorem SlantingEnvelopeAcceptable.of_le {q' : ℝ × ℝ} (h : SlantingEnvelopeAcceptable β p q')
    (hβ1 : β ≤ 1) (hq : q' ≤ q) : SlantingEnvelopeAcceptable β p q := by
  obtain ⟨h1, h2⟩ := Prod.le_def.1 hq
  refine h.imp (fun h ↦ by linarith) fun h ↦ ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 h2)]

/-- With the envelope (15.33) the removal of a dominated pair can enlarge the acceptable region:
`(0, 0)` dominates `(0, 1)`, and `(-β / 2, 1)` is acceptable to the former but not to the latter. -/
theorem exists_envelopeAcceptable_not_of_le (hβ0 : 0 < β) :
    ∃ p q q' : ℝ × ℝ, q' ≤ q ∧ EnvelopeAcceptable β p q' ∧ ¬EnvelopeAcceptable β p q := by
  refine ⟨(-β / 2, 1), (0, 1), (0, 0), ?_, ?_, ?_⟩
  · simp [Prod.le_def]
  · left
    simp only [mul_zero, sub_zero]
    linarith
  · simp only [EnvelopeAcceptable, not_or, not_le]
    constructor <;> linarith

/-- The pair `(f - α h, (1 - α) h)`, which Gonzaga, Karas and Vanti put into the filter for an
iterate with the pair `(f, h)`: the envelope is a shift of the filter entries. -/
def filterShift (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - α * p.2, (1 - α) * p.2)

/-- Not dominated by the shifted pair means the envelope condition (15.33) with strict
inequalities. -/
theorem not_filterShift_le_iff :
    ¬filterShift α q ≤ p ↔ p.1 < q.1 - α * q.2 ∨ p.2 < (1 - α) * q.2 := by
  rw [filterShift, Prod.le_def, not_and_or, not_le, not_le]

/-- A pair not dominated by the shifted pair satisfies the envelope condition (15.33). -/
theorem envelopeAcceptable_of_not_filterShift_le (h : ¬filterShift α q ≤ p) :
    EnvelopeAcceptable α p q :=
  (not_filterShift_le_iff.1 h).imp le_of_lt fun h ↦ by linarith

end Filters

/-! ### The Maratos effect in filter methods -/

section Maratos

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e x : H}

/-- **A filter rejects the Maratos step as well** [NW, Example 15.4][NW]: at a point `x ≠ ±e` of the
unit sphere, whose pair `(f x, |c x|)` is in the filter, the pair of `x + p` is dominated by it, for
the full SQP step `p`. -/
theorem not_isFilterAcceptable_maratos (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (h1 : x ≠ e) (h2 : x ≠ -e)
    {F : Set (ℝ × ℝ)} (hF : (maratosObjective e x, |maratosConstraint () x|) ∈ F) :
    ¬IsFilterAcceptable F (maratosObjective e (x + maratosStep e x),
      |maratosConstraint () (x + maratosStep e x)|) := fun h ↦
  h _ hF ⟨(maratos_lt he hx h1 h2).1.le, (maratos_lt he hx h1 h2).2.le⟩

/-- The Maratos step also violates both envelope conditions against the pair of `x`, for every
`β ≥ 0`. -/
theorem not_envelopeAcceptable_maratos (he : ‖e‖ = 1) (hx : ‖x‖ = 1) (h1 : x ≠ e) (h2 : x ≠ -e)
    {β : ℝ} (hβ : 0 ≤ β) :
    ¬EnvelopeAcceptable β (maratosObjective e (x + maratosStep e x),
        |maratosConstraint () (x + maratosStep e x)|)
        (maratosObjective e x, |maratosConstraint () x|) ∧
      ¬SlantingEnvelopeAcceptable β (maratosObjective e (x + maratosStep e x),
        |maratosConstraint () (x + maratosStep e x)|)
        (maratosObjective e x, |maratosConstraint () x|) := by
  obtain ⟨h3, h4⟩ := maratos_lt he hx h1 h2
  have h5 : |maratosConstraint () x| = 0 := by rw [maratosConstraint, hx]; norm_num
  rw [h5] at h4
  have h6 := mul_nonneg hβ h4.le
  simp only [EnvelopeAcceptable, SlantingEnvelopeAcceptable, h5, not_or, not_le, mul_zero,
    sub_zero]
  exact ⟨⟨h3, h4⟩, by linarith, h4⟩

end Maratos

/-! ### The key lemma -/

section KeyLemma

variable {f h : ℕ → ℝ} {β : ℝ}

/-- **The key lemma of filter methods**, in a common form for both envelopes and for a set `J` of
indices whose pairs enter the filter: let `β > 0`, let `h k ≥ 0` for `k ∈ J` and `f` be bounded
below on `J`, and for `j < k` in `J` let `f k ≤ f j - β min (h j) (h k)` or `h k ≤ (1 - β) h j`.
Then `h k → 0` along `J`. Pairs with an index outside `J` need not satisfy any condition. -/
theorem tendsto_inf_principal_of_envelope_min {J : Set ℕ} (hβ : 0 < β) (h0 : ∀ k ∈ J, 0 ≤ h k)
    (hf : BddBelow (f '' J))
    (henv : ∀ j ∈ J, ∀ k ∈ J, j < k →
      f k ≤ f j - β * min (h j) (h k) ∨ h k ≤ h j - β * h j) :
    Tendsto h (atTop ⊓ 𝓟 J) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hne
  rw [eventually_inf_principal, not_eventually] at hne
  obtain ⟨φ, hφ, hφJ⟩ := extraction_of_frequently_atTop hne
  have hJ : ∀ n, φ n ∈ J ∧ ε ≤ h (φ n) := fun n ↦ by
    have := hφJ n
    rw [Classical.not_imp] at this
    refine ⟨this.1, ?_⟩
    have h1 := this.2
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h0 _ this.1), not_lt] at h1
  have hβε : 0 < β * ε := mul_pos hβ hε
  -- a sequence bounded below cannot decrease by a fixed amount in every step
  have hdec : ∀ u : ℕ → ℝ, BddBelow (range u) → ¬∀ n, u (n + 1) ≤ u n - β * ε := by
    rintro u ⟨m, hm⟩ hu
    have h1 : ∀ n : ℕ, u n ≤ u 0 - n * (β * ε) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        linarith [hu n]
    obtain ⟨n, hn⟩ := exists_nat_gt ((u 0 - m) / (β * ε))
    rw [div_lt_iff₀ hβε] at hn
    linarith [h1 n, hm (mem_range_self n)]
  -- the second alternative of the envelope condition is a transitive relation
  let r : ℕ → ℕ → Prop := fun a b ↦ h (φ b) ≤ h (φ a) - β * h (φ a)
  have hr : IsTrans ℕ r := ⟨fun a b c hab hbc ↦ by
    simp only [r] at hab hbc ⊢
    linarith [mul_nonneg hβ.le (h0 _ (hJ b).1)]⟩
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq r id
  · refine hdec (fun n ↦ h (φ (g n))) ⟨0, forall_mem_range.2 fun n ↦ h0 _ (hJ _).1⟩ fun n ↦ ?_
    have h2 := hg n (n + 1) n.lt_succ_self
    simp only [r, id] at h2
    linarith [mul_le_mul_of_nonneg_left (hJ (g n)).2 hβ.le]
  · refine hdec (fun n ↦ f (φ (g n))) (hf.mono (by
      rintro _ ⟨n, rfl⟩
      exact ⟨_, (hJ (g n)).1, rfl⟩)) fun n ↦ ?_
    have h2 := (henv _ (hJ (g n)).1 _ (hJ (g (n + 1))).1
      (hφ (g.strictMono n.lt_succ_self))).resolve_right (hg n (n + 1) n.lt_succ_self)
    linarith [mul_le_mul_of_nonneg_left (le_min (hJ (g n)).2 (hJ (g (n + 1))).2) hβ.le]

/-- The key lemma for the envelope (15.33) and a set `J` of indices whose pairs enter the filter: if
`h k ≥ 0` on `J`, `f` is bounded below on `J`, `β > 0` and every pair with index in `J` satisfies
[NW, (15.33)][NW] against all earlier ones with index in `J`, then `h k → 0` along `J`. -/
theorem tendsto_inf_principal_of_envelopeAcceptable {J : Set ℕ} (hβ : 0 < β)
    (h0 : ∀ k ∈ J, 0 ≤ h k) (hf : BddBelow (f '' J))
    (henv : ∀ j ∈ J, ∀ k ∈ J, j < k → EnvelopeAcceptable β (f k, h k) (f j, h j)) :
    Tendsto h (atTop ⊓ 𝓟 J) (𝓝 0) :=
  tendsto_inf_principal_of_envelope_min hβ h0 hf fun j hj k hk hjk ↦
    (henv j hj k hk hjk).imp_left fun h1 ↦ h1.trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hβ.le) _)

/-- The key lemma for the slanting envelope and a set `J` of indices whose pairs enter the
filter. -/
theorem tendsto_inf_principal_of_slantingEnvelopeAcceptable {J : Set ℕ} (hβ : 0 < β)
    (h0 : ∀ k ∈ J, 0 ≤ h k) (hf : BddBelow (f '' J))
    (henv : ∀ j ∈ J, ∀ k ∈ J, j < k → SlantingEnvelopeAcceptable β (f k, h k) (f j, h j)) :
    Tendsto h (atTop ⊓ 𝓟 J) (𝓝 0) :=
  tendsto_inf_principal_of_envelope_min hβ h0 hf fun j hj k hk hjk ↦
    (henv j hj k hk hjk).imp_left fun h1 ↦ h1.trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le) _)

/-- **The key lemma for the envelope (15.33)**: if `h k ≥ 0`, `f` is bounded below, `β > 0` and
every pair `(f k, h k)` satisfies the envelope condition [NW, (15.33)][NW] against *all* earlier
pairs, then the whole sequence `h k` tends to `0`. No upper bound on `h` or `f` is needed. -/
theorem tendsto_zero_of_envelopeAcceptable (hβ : 0 < β) (h0 : ∀ k, 0 ≤ h k)
    (hf : BddBelow (range f))
    (henv : ∀ j k, j < k → EnvelopeAcceptable β (f k, h k) (f j, h j)) :
    Tendsto h atTop (𝓝 0) := by
  simpa using tendsto_inf_principal_of_envelopeAcceptable (J := univ) hβ (fun k _ ↦ h0 k)
    (by rwa [image_univ]) fun j _ k _ hjk ↦ henv j k hjk

/-- **The key lemma for the slanting envelope**: if `h k ≥ 0`, `f` is bounded below, `β > 0` and
every pair satisfies the slanting envelope condition against all earlier pairs, then the whole
sequence `h k` tends to `0`. -/
theorem tendsto_zero_of_slantingEnvelopeAcceptable (hβ : 0 < β)
    (h0 : ∀ k, 0 ≤ h k) (hf : BddBelow (range f))
    (henv : ∀ j k, j < k → SlantingEnvelopeAcceptable β (f k, h k) (f j, h j)) :
    Tendsto h atTop (𝓝 0) := by
  simpa using tendsto_inf_principal_of_slantingEnvelopeAcceptable (J := univ) hβ (fun k _ ↦ h0 k)
    (by rwa [image_univ]) fun j _ k _ hjk ↦ henv j k hjk

/-- The filter of [NW, Algorithm 15.1][NW] before step `k`, when the pairs `p 0, p 1, …` are
accepted one after another: each is added and the pairs it dominates are removed. -/
def filterSeq (p : ℕ → ℝ × ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => ∅
  | k + 1 => filterInsert (filterSeq p k) (p k)

/-- The pairs of the filter are among the accepted ones. -/
theorem exists_eq_of_mem_filterSeq {p : ℕ → ℝ × ℝ} {k : ℕ} {q : ℝ × ℝ} (hq : q ∈ filterSeq p k) :
    ∃ i < k, q = p i := by
  induction k with
  | zero => exact absurd hq (notMem_empty q)
  | succ k ih =>
    rcases hq with rfl | hq
    · exact ⟨k, k.lt_succ_self, rfl⟩
    · obtain ⟨i, hi, h⟩ := ih hq.1
      exact ⟨i, hi.trans k.lt_succ_self, h⟩

/-- Every earlier pair is dominated by a pair of the current filter (possibly itself). -/
theorem exists_mem_filterSeq_le (p : ℕ → ℝ × ℝ) {j k : ℕ} (hjk : j < k) :
    ∃ q ∈ filterSeq p k, q ≤ p j := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | rfl
    · obtain ⟨q, hq, hqj⟩ := ih h
      by_cases hk : p k ≤ q
      · exact ⟨p k, mem_insert_self _ _, hk.trans hqj⟩
      · exact ⟨q, mem_insert_of_mem _ ⟨hq, hk⟩, hqj⟩
    · exact ⟨p j, mem_insert_self _ _, le_rfl⟩

/-- **With the slanting envelope the filter alone forces `h k → 0`**: it suffices that each accepted
pair satisfies the condition against the current filter, from which dominated pairs have been
removed. -/
theorem tendsto_zero_of_forall_mem_filterSeq (hβ0 : 0 < β) (hβ1 : β ≤ 1) (h0 : ∀ k, 0 ≤ h k)
    (hf : BddBelow (range f))
    (henv : ∀ k, ∀ q ∈ filterSeq (fun i ↦ (f i, h i)) k,
      SlantingEnvelopeAcceptable β (f k, h k) q) :
    Tendsto h atTop (𝓝 0) :=
  tendsto_zero_of_slantingEnvelopeAcceptable hβ0 h0 hf fun _ k hjk ↦
    have ⟨q, hq, hqj⟩ := exists_mem_filterSeq_le (fun i ↦ (f i, h i)) hjk
    (henv k q hq).of_le hβ1 hqj

end KeyLemma

/-! ### Where the key lemma fails -/

section Counterexamples

variable {β : ℝ}

/-- Without an envelope the key lemma fails: the pairs `(1 / (k + 1), 1)` have `f` bounded below,
and none is dominated by an earlier one, but `h k = 1`. So the plain acceptability of
[NW, Algorithm 15.1][NW] does not make the iterates feasible in the limit. -/
theorem exists_isFilterAcceptable_not_tendsto :
    ∃ f h : ℕ → ℝ, (∀ k, 0 ≤ h k) ∧ BddBelow (range f) ∧
      (∀ j k, j < k → ¬(f j, h j) ≤ (f k, h k)) ∧ ¬Tendsto h atTop (𝓝 0) := by
  refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ 1, fun _ ↦ zero_le_one,
    ⟨0, forall_mem_range.2 fun k ↦ by positivity⟩, fun j k hjk h ↦ ?_, fun h ↦ ?_⟩
  · exact absurd (Prod.le_def.1 h).1 (not_le.2 (Nat.one_div_lt_one_div hjk))
  · exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Without a lower bound on `f` the key lemma fails: the pairs `(-β k, 1)` satisfy both envelope
conditions against all earlier pairs. -/
theorem exists_envelopeAcceptable_not_tendsto (hβ : 0 ≤ β) :
    ∃ f h : ℕ → ℝ, (∀ k, 0 ≤ h k) ∧
      (∀ j k, j < k → EnvelopeAcceptable β (f k, h k) (f j, h j) ∧
        SlantingEnvelopeAcceptable β (f k, h k) (f j, h j)) ∧ ¬Tendsto h atTop (𝓝 0) := by
  refine ⟨fun k ↦ -(β * k), fun _ ↦ 1, fun _ ↦ zero_le_one, fun j k hjk ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    constructor <;> left <;> simp only <;> linarith
  · exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- **With the envelope (15.33) and the removal of dominated pairs, the filter alone does not force
`h k → 0`**: for `β ∈ (0, 1)` take `f k = 2 / 2ᵏ`, with `h k = 1` for even `k` and
`h k = (1 - β) / 2ᵏ` for odd `k`. Every pair satisfies [NW, (15.33)][NW] against the current filter,
all values are positive, but `h k = 1` infinitely often: each nearly feasible pair removes the
previous pair with `h = 1` and leaves almost no envelope. With the slanting envelope this cannot
happen (`ConvexAnalysis.tendsto_zero_of_forall_mem_filterSeq`), nor if the pairs are shifted before
they enter the filter (`ConvexAnalysis.filterShift`). -/
theorem exists_filterSeq_not_tendsto (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ f h : ℕ → ℝ, (∀ k, 0 < f k ∧ 0 < h k) ∧
      (∀ k, ∀ q ∈ filterSeq (fun i ↦ (f i, h i)) k, EnvelopeAcceptable β (f k, h k) q) ∧
      ¬Tendsto h atTop (𝓝 0) := by
  classical
  set t : ℕ → ℝ := fun k ↦ (1 / 2) ^ k with ht
  have ht0 : ∀ k, 0 < t k := fun k ↦ by positivity
  have ht1 : ∀ k, t k ≤ 1 := fun k ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have ht2 : ∀ j k, j < k → 2 * t k ≤ t j := fun j k hjk ↦ by
    have h1 : t k ≤ t (j + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
    have h2 : t (j + 1) = t j / 2 := by simp only [ht, pow_succ]; ring
    linarith
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hodd : ∀ k, 0 < (1 - β) * t k ∧ (1 - β) * t k ≤ t k := fun k ↦
    ⟨mul_pos hβ (ht0 k), mul_le_of_le_one_left (ht0 k).le (by linarith)⟩
  refine ⟨fun k ↦ 2 * t k, fun k ↦ if Even k then 1 else (1 - β) * t k, fun k ↦ ?_,
    fun k q hq ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨by linarith [ht0 k], ?_⟩
    simp only
    split_ifs
    · exact one_pos
    · exact (hodd k).1
  · obtain ⟨j, hjk, rfl⟩ := exists_eq_of_mem_filterSeq hq
    simp only [EnvelopeAcceptable]
    by_cases hj : Even j
    · by_cases hk : Even k
      · -- the pair `k - 1` has removed all earlier pairs with even index
        exfalso
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hm : ¬Even m := fun hm ↦ (Nat.even_add_one.1 hk) hm
        have hjm : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.1 hjk) fun h ↦ hm (h ▸ hj)
        have hle : ((2 * t m, if Even m then 1 else (1 - β) * t m) : ℝ × ℝ) ≤
            (2 * t j, if Even j then 1 else (1 - β) * t j) := by
          rw [ite_eq_left hj, ite_eq_right hm]
          exact ⟨by linarith [ht2 j m hjm, ht0 j], (hodd m).2.trans (ht1 m)⟩
        rcases hq with h | h
        · have := congrArg Prod.fst h
          simp only at this
          linarith [ht2 j m hjm, ht0 j]
        · exact h.2 hle
      · right
        rw [ite_eq_left hj, ite_eq_right hk]
        nlinarith [ht1 k]
    · left
      rw [ite_eq_right hj]
      nlinarith [ht2 j k hjk, (hodd j).2, mul_le_of_le_one_left (hodd j).1.le hβ1.le]
  · have h1 := h.comp (tendsto_id.const_mul_atTop' (two_pos : 0 < 2))
    have h2 : (fun k ↦ if Even k then 1 else (1 - β) * t k) ∘ (fun n : ℕ ↦ 2 * id n) =
        fun _ ↦ (1 : ℝ) := by
      funext n
      simp
    rw [h2] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end Counterexamples

end ConvexAnalysis
