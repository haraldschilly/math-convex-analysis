/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.QuadraticProgramming
public import ConvexAnalysis.SimplexMethod

/-!
# The active-set method for convex quadratic programs

The active-set method [NW, Algorithm 16.3][NW] for the quadratic program
`min q x = ⟪G x, x⟫ / 2 + ⟪c, x⟫` s.t. `⟪a i, x⟫ = b i` (`i ∈ E`), `⟪a i, x⟫ ≥ b i` (otherwise),
as a step relation on states `(x, W)` of an iterate and a working set. At `(x, W)` the method
solves the subproblem (16.39), the minimization of `q` on the working affine set. If `0` solves
it and the multipliers (16.42) of the inequality constraints in `W` are nonnegative, `x` is a
solution and the method stops. If `0` solves it and some such multiplier `λ j` is negative, `j` is
dropped from `W`. Otherwise it moves along a solution `p` with the step length (16.41) and adds a
blocking constraint, if there is one.

## Main definitions

* `ConvexAnalysis.IsActiveSetDrop`, `ConvexAnalysis.IsActiveSetMove`: the two kinds of steps,
  with any negative multiplier allowed for the drop (NW drop the most negative one), any solution
  of (16.39), and any blocking constraint.
* `ConvexAnalysis.IsActiveSetStep E G c a b`: the step relation on `H × Finset ι`.
* `ConvexAnalysis.IsActiveSetState E a b`: the invariant, `x` feasible, `E ⊆ W`, the working
  constraints active at `x`, and the working normals linearly independent.

## Main statements

* `ConvexAnalysis.IsActiveSetStep.isActiveSetState`,
  `ConvexAnalysis.IsActiveSetStep.quadraticModel_le`: steps keep the invariant (through
  [NW, Exercise 16.18][NW]) and do not increase `q`; move steps with `α > 0` decrease it
  strictly (`ConvexAnalysis.IsActiveSetMove.quadraticModel_lt`, [NW, Theorem 16.6][NW]).
* `ConvexAnalysis.not_exists_isActiveSetStep_seq`: **no infinite run** in which every move step
  has a positive step length, for every symmetric `G`.
* `ConvexAnalysis.IsActiveSetState.isQPKKTPoint`, `ConvexAnalysis.not_isActiveSetStep_of_nonneg`:
  at the stopping test of [NW, Algorithm 16.3][NW] `x` is a KKT point (16.37) and no step is
  possible; `ConvexAnalysis.IsActiveSetState.exists_isQPKKTPoint`,
  `ConvexAnalysis.IsActiveSetState.isMinOn`: conversely, a state from which no step is possible
  and at which (16.39) has a solution is a KKT point, and a global solution for positive
  semidefinite `G` ([NW, Theorem 16.4][NW]).
* `ConvexAnalysis.activeSet_terminates`: **finite termination for strictly convex quadratic
  programs** [NW, Section 16.5][NW], in finite dimension for positive definite `G`, if every move
  step from a reachable state has a positive step length: no infinite run, every run that cannot
  be continued ends at the unique solution, and some run reaches it;
  `ConvexAnalysis.activeSet_run_terminates`: the same for a single run along which every move
  has a positive step length; `ConvexAnalysis.activeSet_terminates_of_exists_isEQPSolution`: the
  same for positive semidefinite `G` if the subproblems (16.39) at the reachable states have
  solutions.
* `ConvexAnalysis.exists_not_isMinOn_of_forall_not_isActiveSetStep`,
  `ConvexAnalysis.exists_isActiveSetStep_not_isMinOn`: for positive semidefinite `G` the
  subproblem (16.39) can be unbounded below although `q` is bounded below on the feasible set,
  from the start or after a drop step from a vertex of a bounded feasible set; Algorithm 16.3 is
  then not defined, and the step relation admits no step at a point that is not a solution.

## Implementation notes

The design follows `ConvexAnalysis.SimplexMethod`: a step relation, the absence of infinite runs,
and the reaching form through `ConvexAnalysis.exists_reflTransGen_of_not_exists_seq`. A run that
cannot be continued is one that the method stops on. The test of the method is "`0` solves
(16.39)" (`ConvexAnalysis.isEQPSolution_zero_iff`), not "`p = 0`", since for positive
semidefinite `G` the subproblem may have several solutions; a move step requires that `0` does
not solve it. For positive definite `G` the two tests agree. With the literal test "`p = 0`"
there can be infinite runs for positive semidefinite `G` (for `G = 0`, `c = 0` and no
constraints, `p = 1` solves (16.39) at every iterate). As in [NW]'s algorithm, a move adds a
blocking constraint whenever there is one, also at `α = 1`.

The proof of `ConvexAnalysis.not_exists_isActiveSetStep_seq` is NW's argument in a form that
needs only the symmetry of `G`, not global positive (semi)definiteness or linear independence;
every step needs a solution of (16.39), so `G` is positive semidefinite on the working null space
wherever a step starts. Drop steps keep `x` and remove an index, move steps with `α > 0` decrease
`q` strictly, so `(q x, card W)` decreases lexicographically along a run. Two drop steps of a run
never start from the same working set: the first starts at a minimizer of `q` on the working
affine set, and the second at a point of the same affine set, so `q` and `card W` would agree at
both. A run with finitely many drop steps would end with move steps only; a move that adds no
constraint has `α = 1` and reaches a minimizer on the working affine set, after which no move is
possible, so each of them adds a constraint, which can happen at most `card ι` times. [NW]'s
argument assumes `G` positive definite and bounds the moves between drops by `n` via linear
independence.

NW's assumption that `α k > 0` whenever `p k ≠ 0` (no degenerate steps) concerns the run. In
`ConvexAnalysis.activeSet_run_terminates` it is a hypothesis on one run; in
`ConvexAnalysis.activeSet_terminates` it is a hypothesis on all states reachable from the start,
since the step relation allows any negative multiplier to be dropped and any blocking constraint
to be added. No clean condition on the data was found: a degenerate step with `α = 0` already
occurs for the data of [NW, Example 16.4][NW], from the start `x₀ = (0, 1)`, `W₀ = {4}` in
[NW]'s numbering (in `verify/NonVacuity.lean`).

[NW, Section 16.5][NW] treats positive semidefinite `G` and assumes that `q` is bounded on the
feasible set, but computes `p k` "since `G` is positive definite", and its finite-termination
argument is for strictly convex programs. For positive semidefinite `G` the subproblem (16.39)
can be unbounded below although `q` is bounded below on the feasible set
(`ConvexAnalysis.exists_not_isMinOn_of_forall_not_isActiveSetStep`,
`ConvexAnalysis.exists_isActiveSetStep_not_isMinOn`); then Algorithm 16.3 is not defined. The
remedy [NW, Section 16.8][NW] sketch for indefinite `G` (move along a non-ascent direction of
negative curvature in the working null space until a constraint blocks; if none does, the
program is unbounded) works here with a direction `d` in the working null space with `G d = 0`
and `⟪G x + c, d⟫ < 0`; since `q` is bounded below on the feasible set, some constraint blocks.
So the gap is an incomplete specification of Algorithm 16.3 for positive semidefinite `G`, not a
wrong method. `ConvexAnalysis.activeSet_terminates_of_exists_isEQPSolution` instead assumes that
the subproblems have solutions; for positive definite `G` they do
(`ConvexAnalysis.exists_isEQPSolution`).

Not formalized: this zero-curvature step for positive semidefinite `G`, Phase I for quadratic
programs (the feasibility linear program of [NW, Section 16.5][NW] and the big-M variant (16.47)),
the updating of factorizations, and anti-cycling rules. For the Mathlib search see
`ConvexAnalysis.QuadraticProgramming`.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 16.5.

## Tags

quadratic programming, active-set method, working set, finite termination, degeneracy, cycling
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [DecidableEq ι]
  (E : Set ι) (G : H →L[ℝ] H) (c : H) (a : ι → H) (b : ι → ℝ)

/-! ### Steps -/

/-- A **drop step** of [NW, Algorithm 16.3][NW] at the iterate `x` with working set `W`: the
working constraints are active at `x`, `0` solves the subproblem (16.39) (so `x` minimizes `q`
on the working affine set), `λ` are multipliers (16.42), and the inequality constraint `j ∈ W`
has `λ j < 0`. The next state is `(x, W \ {j})`. [NW] drop the index of the most negative
multiplier; any negative one is allowed here. -/
structure IsActiveSetDrop (x : H) (W : Finset ι) (lam : ι → ℝ) (j : ι) : Prop where
  /-- The working constraints are active. -/
  working : ∀ i ∈ W, ⟪a i, x⟫_ℝ = b i
  /-- `0` solves the subproblem (16.39). -/
  isEQPSolution_zero : IsEQPSolution G c a W x 0
  /-- The multipliers (16.42). -/
  sum_eq : ∑ i ∈ W, lam i • a i = G x + c
  /-- The dropped index is in the working set. -/
  mem : j ∈ W
  /-- The dropped index is an inequality constraint. -/
  notMem : j ∉ E
  /-- Its multiplier is negative. -/
  neg : lam j < 0

/-- A **move step** of [NW, Algorithm 16.3][NW] at the iterate `x` with working set `W`: the
working constraints are active at `x`, `p` solves the subproblem (16.39) and `0` does not (the
model value of `p` is negative), `α` is the step length (16.41), and the next working set `W'`
is `W` with one blocking constraint added if there is one, and `W` otherwise (then `α = 1`). The
next iterate is `x + α p`. As in [NW]'s algorithm, a blocking constraint is added even at
`α = 1`; any one of several may be chosen. -/
structure IsActiveSetMove (x : H) (W : Finset ι) (p : H) (α : ℝ) (W' : Finset ι) : Prop where
  /-- The working constraints are active. -/
  working : ∀ i ∈ W, ⟪a i, x⟫_ℝ = b i
  /-- `p` solves the subproblem (16.39). -/
  isEQPSolution : IsEQPSolution G c a W x p
  /-- `0` does not solve the subproblem. -/
  quadraticModel_neg : quadraticModel 0 (G x + c) G p < 0
  /-- The step length (16.41). -/
  stepLength : IsQPStepLength a b W x p α
  /-- The next working set. -/
  next : (α = 1 ∧ (∀ i, ¬IsBlockingConstraint a b W x p α i) ∧ W' = W) ∨
    ∃ i, IsBlockingConstraint a b W x p α i ∧ W' = insert i W

/-- **A step of the active-set method** [NW, Algorithm 16.3][NW] on states `(x, W)`: a drop step
`(x, W) → (x, W \ {j})` or a move step `(x, W) → (x + α p, W')`. -/
def IsActiveSetStep (s s' : H × Finset ι) : Prop :=
  (∃ lam j, IsActiveSetDrop E G c a b s.1 s.2 lam j ∧ s' = (s.1, s.2.erase j)) ∨
    ∃ p α, IsActiveSetMove G c a b s.1 s.2 p α s'.2 ∧ s'.1 = s.1 + α • p

/-- A **state of the active-set method** [NW, Section 16.5][NW]: `x` is feasible, the working
set `W` contains the equality constraints, consists of constraints active at `x`, and has
linearly independent normals. -/
structure IsActiveSetState (s : H × Finset ι) : Prop where
  /-- The iterate is feasible. -/
  mem_qpFeasibleSet : s.1 ∈ qpFeasibleSet E a b
  /-- The equality constraints are in the working set. -/
  subset : ∀ i ∈ E, i ∈ s.2
  /-- The working constraints are active. -/
  working : ∀ i ∈ s.2, ⟪a i, s.1⟫_ℝ = b i
  /-- The working normals are linearly independent. -/
  linearIndepOn : LinearIndepOn ℝ a (s.2 : Set ι)

variable {E G c a b}

/-! ### Invariants -/

/-- The working constraints are active after every step. -/
theorem IsActiveSetStep.working {s s' : H × Finset ι} (h : IsActiveSetStep E G c a b s s') :
    ∀ i ∈ s'.2, ⟪a i, s'.1⟫_ℝ = b i := by
  rcases h with ⟨lam, j, hd, rfl⟩ | ⟨p, α, hm, hx⟩
  · exact fun i hi ↦ hd.working i (Finset.mem_of_mem_erase hi)
  · intro i hi
    rw [hx, inner_add_right, inner_smul_right]
    rcases hm.next with ⟨-, -, hW⟩ | ⟨k, hk, hW⟩
    · rw [hW] at hi
      rw [mem_workingNullSpace.1 hm.isEQPSolution.1 i hi, mul_zero, add_zero, hm.working i hi]
    · rw [hW, Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact hk.2.2
      · rw [mem_workingNullSpace.1 hm.isEQPSolution.1 i hi, mul_zero, add_zero,
          hm.working i hi]

/-- **The invariants of the active-set method** [NW, Section 16.5][NW]: a step from a state leads
to a state (feasibility by the choice of the step length, linear independence by
[NW, Exercise 16.18][NW]). -/
theorem IsActiveSetStep.isActiveSetState {s s' : H × Finset ι} (h : IsActiveSetStep E G c a b s s')
    (hs : IsActiveSetState E a b s) : IsActiveSetState E a b s' := by
  have hw := h.working
  rcases h with ⟨lam, j, hd, rfl⟩ | ⟨p, α, hm, hx⟩
  · exact ⟨hs.mem_qpFeasibleSet,
      fun i hi ↦ Finset.mem_erase.2 ⟨fun h ↦ hd.notMem (h ▸ hi), hs.subset i hi⟩, hw,
      hs.linearIndepOn.mono (by simp)⟩
  · have hp := hm.isEQPSolution.1
    refine ⟨hx ▸ hm.stepLength.add_smul_mem hs.mem_qpFeasibleSet hs.subset
      (mem_workingNullSpace.1 hp), fun i hi ↦ ?_, hw, ?_⟩
    · rcases hm.next with ⟨-, -, hW⟩ | ⟨k, -, hW⟩
      · exact hW ▸ hs.subset i hi
      · exact hW ▸ Finset.mem_insert_of_mem (hs.subset i hi)
    · rcases hm.next with ⟨-, -, hW⟩ | ⟨k, hk, hW⟩
      · exact hW ▸ hs.linearIndepOn
      · exact hW ▸ hk.linearIndepOn_insert hp hs.linearIndepOn

/-- Runs of the active-set method from a state stay at states. -/
theorem IsActiveSetState.of_reflTransGen {s₀ s : H × Finset ι} (h₀ : IsActiveSetState E a b s₀)
    (h : Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s) : IsActiveSetState E a b s := by
  induction h with
  | refl => exact h₀
  | tail _ hstep ih => exact hstep.isActiveSetState ih

/-- A move step with step length `α > 0` decreases `q` strictly ([NW, Theorem 16.6][NW] in the
form `ConvexAnalysis.IsEQPSolution.strictAntiOn`). -/
theorem IsActiveSetMove.quadraticModel_lt (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) {x : H}
    {W W' : Finset ι} {p : H} {α : ℝ} (h : IsActiveSetMove G c a b x W p α W') (hα : 0 < α) :
    quadraticModel 0 c G (x + α • p) < quadraticModel 0 c G x := by
  have := h.isEQPSolution.strictAntiOn hGs h.quadraticModel_neg ⟨le_rfl, zero_le_one⟩
    ⟨h.stepLength.nonneg, h.stepLength.le_one⟩ hα
  simpa using this

/-- **The objective does not increase** along the active-set method. -/
theorem IsActiveSetStep.quadraticModel_le (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    {s s' : H × Finset ι} (h : IsActiveSetStep E G c a b s s') :
    quadraticModel 0 c G s'.1 ≤ quadraticModel 0 c G s.1 := by
  rcases h with ⟨lam, j, hd, rfl⟩ | ⟨p, α, hm, hx⟩
  · exact le_rfl
  · rw [hx]
    rcases hm.stepLength.nonneg.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact (hm.quadraticModel_lt hGs h0).le

/-! ### Termination -/

/-- After a move with the full step `α = 1`, no move step is possible with the same working set:
`0` solves the subproblem at the new iterate. -/
theorem IsActiveSetMove.not_isActiveSetMove_of_eq_one (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    {x : H} {W W' W'' : Finset ι} {p p' : H} {α α' : ℝ} (h : IsActiveSetMove G c a b x W p α W')
    (hα : α = 1) : ¬IsActiveSetMove G c a b (x + α • p) W p' α' W'' := by
  intro h'
  rw [hα, one_smul] at h'
  exact (h'.isEQPSolution.quadraticModel_neg_iff.1 h'.quadraticModel_neg)
    (h.isEQPSolution.isEQPSolution_zero_add hGs)

/-- **No infinite run of the active-set method without degenerate steps** [NW, Section 16.5][NW]:
there is no infinite sequence of steps in which every move step has a positive step length
(NW's assumption that `α k > 0` whenever `p k ≠ 0`). Only the symmetry of `G` is used: drop steps
happen at minimizers of `q` on the working affine set and keep `q`, move steps decrease `q`
strictly, so `(q x, card W)` decreases lexicographically and no working set is dropped from
twice; between drop steps at most `card ι` constraints are added. -/
theorem not_exists_isActiveSetStep_seq [Fintype ι] (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) :
    ¬∃ s : ℕ → H × Finset ι, ∀ k, IsActiveSetStep E G c a b (s k) (s (k + 1)) ∧
      ∀ p α W', IsActiveSetMove G c a b (s k).1 (s k).2 p α W' →
        s (k + 1) = ((s k).1 + α • p, W') → 0 < α := by
  rintro ⟨s, hs⟩
  set q := quadraticModel 0 c G
  -- the lexicographic potential `(q x, card W)` strictly decreases
  have hanti : StrictAnti fun k ↦ toLex (q (s k).1, (s k).2.card) := by
    refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    rw [Prod.Lex.lt_iff]
    rcases (hs k).1 with ⟨lam, j, hd, he⟩ | ⟨p, α, hm, hx⟩
    · refine Or.inr ⟨by simp [he], ?_⟩
      simp only [he]
      exact Finset.card_erase_lt_of_mem hd.mem
    · refine Or.inl ?_
      have hα := (hs k).2 p α _ hm (Prod.ext hx rfl)
      simp only [hx]
      exact hm.quadraticModel_lt hGs hα
  -- drop steps
  set D : Set ℕ := {k | ∃ lam j, IsActiveSetDrop E G c a b (s k).1 (s k).2 lam j}
  -- no working set is dropped from twice
  have hinj : InjOn (fun k ↦ (s k).2) D := by
    have key : ∀ k₁ ∈ D, ∀ k₂ ∈ D, k₁ < k₂ → (s k₁).2 ≠ (s k₂).2 := by
      rintro k₁ ⟨l₁, j₁, h₁⟩ k₂ ⟨l₂, j₂, h₂⟩ hlt heq
      have hlex := hanti hlt
      rw [Prod.Lex.lt_iff] at hlex
      have hle : q (s k₁).1 ≤ q (s k₂).1 :=
        isMinOn_iff.1 ((isEQPSolution_zero_iff hGs).1 h₁.isEQPSolution_zero) _ fun i hi ↦ by
          rw [h₁.working i hi, h₂.working i (heq ▸ hi)]
      simp only [ofLex_toLex, heq] at hlex
      rcases hlex with hlex | ⟨-, hlex⟩
      · linarith
      · exact lt_irrefl _ hlex
    intro k₁ h₁ k₂ h₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | heq' | hlt
    · exact absurd heq (key k₁ h₁ k₂ h₂ hlt)
    · exact heq'
    · exact absurd heq.symm (key k₂ h₂ k₁ h₁ hlt)
  -- there are infinitely many drop steps
  have hD : D.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro K
    by_contra hK
    push Not at hK
    have hmove : ∀ k, K < k → ∃ p α, IsActiveSetMove G c a b (s k).1 (s k).2 p α (s (k + 1)).2 ∧
        (s (k + 1)).1 = (s k).1 + α • p := fun k hk ↦ by
      rcases (hs k).1 with ⟨lam, j, hd, -⟩ | h
      · exact absurd (hK k ⟨lam, j, hd⟩) (by omega)
      · exact h
    -- after `K`, every step adds a constraint
    have hadd : ∀ k, K < k → (s k).2.card < (s (k + 1)).2.card := fun k hk ↦ by
      obtain ⟨p, α, hm, hx⟩ := hmove k hk
      rcases hm.next with ⟨hα, -, hW⟩ | ⟨i, hi, hW⟩
      · obtain ⟨p', α', hm', -⟩ := hmove (k + 1) (by omega)
        rw [hx, hW] at hm'
        exact absurd hm' (hm.not_isActiveSetMove_of_eq_one hGs hα)
      · rw [hW]
        exact Finset.card_lt_card (Finset.ssubset_insert hi.1)
    have hgrow : StrictMono fun n ↦ (s (K + 1 + n)).2.card :=
      strictMono_nat_of_lt_succ fun n ↦ hadd (K + 1 + n) (by omega)
    have : Fintype.card ι + 1 ≤ (s (K + 1 + (Fintype.card ι + 1))).2.card := hgrow.id_le _
    have := (s (K + 1 + (Fintype.card ι + 1))).2.card_le_univ
    omega
  obtain ⟨k₁, h₁, k₂, h₂, hne, heq⟩ :=
    hD.exists_ne_map_eq_of_mapsTo (mapsTo_univ (fun k ↦ (s k).2) D) finite_univ
  exact hne (hinj h₁ h₂ heq)

/-! ### Where the method stops -/

/-- **The stopping test** of [NW, Algorithm 16.3][NW]: at a state with multipliers (16.42),
`∑ i ∈ W, λ i • a i = G x + c`, that are nonnegative on the inequality constraints of `W`, `x` is a
KKT point (16.37), with the multipliers `λ` on `W` and `0` elsewhere. -/
theorem IsActiveSetState.isQPKKTPoint [Fintype ι] {s : H × Finset ι}
    (hs : IsActiveSetState E a b s) {lam : ι → ℝ} (hlam : ∑ i ∈ s.2, lam i • a i = G s.1 + c)
    (hnn : ∀ i ∈ s.2, i ∉ E → 0 ≤ lam i) :
    IsQPKKTPoint E G c a b s.1 fun i ↦ if i ∈ s.2 then lam i else 0 := by
  refine ⟨hs.mem_qpFeasibleSet, ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, hlam]
  · split_ifs with hiW
    · exact hnn i hiW hi
    · exact le_rfl
  · split_ifs with hiW
    · rw [hs.working i hiW, sub_self, mul_zero]
    · rw [zero_mul]

/-- **At the stopping test the method stops**: if `0` solves the subproblem (16.39) at `(x, W)`,
the working normals are linearly independent, and the multipliers (16.42) are nonnegative on the
inequality constraints of `W`, no step is possible (the multipliers are unique, so no drop step;
`0` solves (16.39), so no move step). -/
theorem not_isActiveSetStep_of_nonneg {x : H} {W : Finset ι}
    (ha : LinearIndepOn ℝ a (W : Set ι)) (h0 : IsEQPSolution G c a W x 0) {lam : ι → ℝ}
    (hlam : ∑ i ∈ W, lam i • a i = G x + c) (hnn : ∀ i ∈ W, i ∉ E → 0 ≤ lam i)
    (s' : H × Finset ι) : ¬IsActiveSetStep E G c a b (x, W) s' := by
  rintro (⟨lam', j, hd, -⟩ | ⟨p, α, hm, -⟩)
  · have hsub : ∑ i ∈ W, (lam' i - lam i) • a i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hd.sum_eq, hlam, sub_self]
    have := linearIndepOn_finset_iff.1 ha _ hsub j hd.mem
    linarith [hnn j hd.mem hd.notMem, hd.neg]
  · exact (hm.isEQPSolution.quadraticModel_neg_iff.1 hm.quadraticModel_neg) h0

/-- **A state from which no step is possible is a KKT point**, for any symmetric `G`, if the
subproblem (16.39) has a solution there: either `0` solves it and all multipliers of inequality
constraints are nonnegative (the stopping test of [NW, Algorithm 16.3][NW]), or a drop step or a
move step would exist. -/
theorem IsActiveSetState.exists_isQPKKTPoint [Fintype ι] (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    {s : H × Finset ι} (hs : IsActiveSetState E a b s)
    (hsol : ∃ p, IsEQPSolution G c a s.2 s.1 p) (hend : ∀ s', ¬IsActiveSetStep E G c a b s s') :
    ∃ lam, IsQPKKTPoint E G c a b s.1 lam := by
  obtain ⟨x, W⟩ := s
  simp only at hs hsol hend ⊢
  by_cases h0 : IsEQPSolution G c a W x 0
  · obtain ⟨-, ⟨μ, hμ⟩, -⟩ := (isEQPSolution_iff hGs).1 h0
    rw [map_zero, add_zero] at hμ
    refine ⟨_, hs.isQPKKTPoint hμ fun j hj hjE ↦ ?_⟩
    by_contra hneg
    push Not at hneg
    exact hend (x, W.erase j) (Or.inl ⟨μ, j, ⟨hs.working, h0, hμ, hj, hjE, hneg⟩, rfl⟩)
  · obtain ⟨p, hp⟩ := hsol
    have hneg := hp.quadraticModel_neg_iff.2 h0
    obtain ⟨α, hα⟩ := exists_isQPStepLength (a := a) (b := b) (W := W) (x := x) (p := p)
      fun i hi _ ↦ hs.mem_qpFeasibleSet.2 i fun hiE ↦ hi (hs.subset i hiE)
    exfalso
    by_cases hb : ∃ i, IsBlockingConstraint a b W x p α i
    · obtain ⟨i, hi⟩ := hb
      exact hend (x + α • p, insert i W)
        (Or.inr ⟨p, α, ⟨hs.working, hp, hneg, hα, Or.inr ⟨i, hi, rfl⟩⟩, rfl⟩)
    · push Not at hb
      have h1 : α = 1 := hα.eq_one_or.resolve_right fun ⟨i, hi⟩ ↦ hb i hi
      exact hend (x + α • p, W)
        (Or.inr ⟨p, α, ⟨hs.working, hp, hneg, hα, Or.inl ⟨h1, hb, rfl⟩⟩, rfl⟩)

/-- **The active-set method stops only at solutions** [NW, Section 16.5][NW]: for positive
semidefinite symmetric `G`, a state from which no step is possible, and at which the subproblem
(16.39) has a solution, is a global solution of the quadratic program
([NW, Theorem 16.4][NW]). -/
theorem IsActiveSetState.isMinOn [Fintype ι] (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hG : ∀ w, 0 ≤ ⟪G w, w⟫_ℝ) {s : H × Finset ι} (hs : IsActiveSetState E a b s)
    (hsol : ∃ p, IsEQPSolution G c a s.2 s.1 p) (hend : ∀ s', ¬IsActiveSetStep E G c a b s s') :
    IsMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) s.1 :=
  (hs.exists_isQPKKTPoint hGs hsol hend).choose_spec.isMinOn hGs hG

/-- **Termination of the active-set method for convex quadratic programs**
[NW, Section 16.5][NW]: for positive semidefinite symmetric `G`, started at a state `s₀`, if the
subproblem (16.39) has a solution at every state reachable from `s₀` and every move step from such
a state has a positive step length, then the method has no infinite run from `s₀`, every run that
cannot be continued ends at a global solution, and some run reaches one.

For `G = 0` (linear programs) this says little: after a drop step `G x + c` is not in the span of
the remaining working normals (`ConvexAnalysis.not_isEQPSolution_zero_erase`), so (16.39) is
unbounded below at the next state, and `hsol` forces `s₀` to pass the stopping test. In general
(16.39) can be unbounded although `q` is bounded below on the feasible set
(`ConvexAnalysis.exists_not_isMinOn_of_forall_not_isActiveSetStep`). -/
theorem activeSet_terminates_of_exists_isEQPSolution [Fintype ι]
    (hGs : (G : H →ₗ[ℝ] H).IsSymmetric) (hG : ∀ w, 0 ≤ ⟪G w, w⟫_ℝ) {s₀ : H × Finset ι}
    (h₀ : IsActiveSetState E a b s₀)
    (hsol : ∀ s, Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s →
      ∃ p, IsEQPSolution G c a s.2 s.1 p)
    (hpos : ∀ s, Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s →
      ∀ p α W', IsActiveSetMove G c a b s.1 s.2 p α W' → 0 < α) :
    (¬∃ s : ℕ → H × Finset ι, s 0 = s₀ ∧ ∀ k, IsActiveSetStep E G c a b (s k) (s (k + 1))) ∧
    (∀ s, Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s →
      (∀ s', ¬IsActiveSetStep E G c a b s s') →
      IsMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) s.1) ∧
    ∃ s, Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s ∧ IsActiveSetState E a b s ∧
      (∀ s', ¬IsActiveSetStep E G c a b s s') ∧
      IsMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) s.1 := by
  set r := IsActiveSetStep E G c a b
  -- no infinite run through reachable states
  have hnoseq : ¬∃ f : ℕ → H × Finset ι, ∀ k, (Relation.ReflTransGen r s₀ (f k) ∧ r (f k)
      (f (k + 1))) := by
    rintro ⟨f, hf⟩
    exact not_exists_isActiveSetStep_seq hGs
      ⟨f, fun k ↦ ⟨(hf k).2, fun p α W' hm _ ↦ hpos _ (hf k).1 p α W' hm⟩⟩
  have hend : ∀ s, Relation.ReflTransGen r s₀ s → (∀ s', ¬r s s') →
      IsMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) s.1 := fun s hrun hend ↦
    (h₀.of_reflTransGen hrun).isMinOn hGs hG (hsol s hrun) hend
  refine ⟨?_, hend, ?_⟩
  · rintro ⟨f, rfl, hf⟩
    have hreach : ∀ k, Relation.ReflTransGen r (f 0) (f k) := fun k ↦ by
      induction k with
      | zero => exact .refl
      | succ k ih => exact ih.tail (hf k)
    exact hnoseq ⟨f, fun k ↦ ⟨hreach k, hf k⟩⟩
  · obtain ⟨s, -, hs, hQ⟩ := exists_reflTransGen_of_not_exists_seq
      (r := fun s s' ↦ Relation.ReflTransGen r s₀ s ∧ r s s')
      (fun s ↦ Relation.ReflTransGen r s₀ s) (fun s ↦ ∀ s', ¬r s s') hnoseq
      (fun s hs ↦ by
        by_cases h : ∀ s', ¬r s s'
        · exact Or.inl h
        · push Not at h
          obtain ⟨s', hs'⟩ := h
          exact Or.inr ⟨s', ⟨hs, hs'⟩, hs.tail hs'⟩) .refl
    exact ⟨s, hs, h₀.of_reflTransGen hs, hQ, hend s hs hQ⟩

/-- A positive definite `G` is positive semidefinite. -/
private theorem inner_self_nonneg_of_pos (hG : ∀ w, w ≠ 0 → 0 < ⟪G w, w⟫_ℝ) (w : H) :
    0 ≤ ⟪G w, w⟫_ℝ := by
  by_cases h : w = 0
  · simp [h]
  · exact (hG w h).le

/-- **[NW, Section 16.5][NW], finite termination for strictly convex quadratic programs**: in
finite dimension, for positive definite symmetric `G`, started at a state `s₀`, if every move step
from a state reachable from `s₀` has a positive step length, the active-set method has no
infinite run from `s₀`, every run that cannot be continued ends at the unique global solution,
and some run reaches it.

The hypothesis `hpos` concerns all runs from `s₀` (any negative multiplier may be dropped, any
blocking constraint added); [NW]'s assumption concerns the run at hand. For a single run see
`ConvexAnalysis.activeSet_run_terminates`. -/
theorem activeSet_terminates [Fintype ι] [ProperSpace H] (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hG : ∀ w, w ≠ 0 → 0 < ⟪G w, w⟫_ℝ) {s₀ : H × Finset ι} (h₀ : IsActiveSetState E a b s₀)
    (hpos : ∀ s, Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s →
      ∀ p α W', IsActiveSetMove G c a b s.1 s.2 p α W' → 0 < α) :
    (¬∃ s : ℕ → H × Finset ι, s 0 = s₀ ∧ ∀ k, IsActiveSetStep E G c a b (s k) (s (k + 1))) ∧
    (∀ s, Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s →
      (∀ s', ¬IsActiveSetStep E G c a b s s') →
      IsMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) s.1 ∧
        ∀ y ∈ qpFeasibleSet E a b, quadraticModel 0 c G y ≤ quadraticModel 0 c G s.1 →
          y = s.1) ∧
    ∃ s, Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s ∧ IsActiveSetState E a b s ∧
      (∀ s', ¬IsActiveSetStep E G c a b s s') ∧
      IsMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) s.1 ∧
        ∀ y ∈ qpFeasibleSet E a b, quadraticModel 0 c G y ≤ quadraticModel 0 c G s.1 →
          y = s.1 := by
  have hsol : ∀ s, Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s →
      ∃ p, IsEQPSolution G c a s.2 s.1 p := fun s hs ↦
    exists_isEQPSolution hGs (h₀.of_reflTransGen hs).linearIndepOn
      (fun v _ hv ↦ hG v hv) c s.1
  obtain ⟨h1, h2, h3⟩ :=
    activeSet_terminates_of_exists_isEQPSolution hGs (inner_self_nonneg_of_pos hG) h₀ hsol hpos
  have huniq : ∀ s, Relation.ReflTransGen (IsActiveSetStep E G c a b) s₀ s →
      (∀ s', ¬IsActiveSetStep E G c a b s s') → ∀ y ∈ qpFeasibleSet E a b,
        quadraticModel 0 c G y ≤ quadraticModel 0 c G s.1 → y = s.1 := fun s hs hend y hy hle ↦ by
    obtain ⟨lam, hlam⟩ := (h₀.of_reflTransGen hs).exists_isQPKKTPoint hGs (hsol s hs) hend
    exact hlam.eq_of_quadraticModel_le hGs hG hy hle
  obtain ⟨s, hs, hst, hend, hmin⟩ := h3
  exact ⟨h1, fun s hs hend ↦ ⟨h2 s hs hend, huniq s hs hend⟩,
    s, hs, hst, hend, hmin, huniq s hs hend⟩

/-- **Every run of the active-set method without zero steps ends at the solution**
[NW, Section 16.5][NW], the form of [NW]'s argument for one run: in finite dimension, for positive
definite symmetric `G`, let `s` be a run from a state `s 0`, that is, at each `k` either no step
is possible from `s k`, or `s k → s (k + 1)` is a step, with a positive step length if it is a
move. Then the run reaches, after finitely many steps, a state `s n` from which no step is
possible, and `(s n).1` is the unique global solution. -/
theorem activeSet_run_terminates [Fintype ι] [ProperSpace H] (hGs : (G : H →ₗ[ℝ] H).IsSymmetric)
    (hG : ∀ w, w ≠ 0 → 0 < ⟪G w, w⟫_ℝ) {s : ℕ → H × Finset ι}
    (h₀ : IsActiveSetState E a b (s 0))
    (hrun : ∀ k, (∀ s', ¬IsActiveSetStep E G c a b (s k) s') ∨
      IsActiveSetStep E G c a b (s k) (s (k + 1)) ∧
        ∀ p α W', IsActiveSetMove G c a b (s k).1 (s k).2 p α W' →
          s (k + 1) = ((s k).1 + α • p, W') → 0 < α) :
    ∃ n, (∀ k < n, IsActiveSetStep E G c a b (s k) (s (k + 1))) ∧ IsActiveSetState E a b (s n) ∧
      (∀ s', ¬IsActiveSetStep E G c a b (s n) s') ∧
      IsMinOn (quadraticModel 0 c G) (qpFeasibleSet E a b) (s n).1 ∧
      ∀ y ∈ qpFeasibleSet E a b, quadraticModel 0 c G y ≤ quadraticModel 0 c G (s n).1 →
        y = (s n).1 := by
  classical
  have hex : ∃ n, ∀ s', ¬IsActiveSetStep E G c a b (s n) s' := by
    by_contra hne
    push Not at hne
    exact not_exists_isActiveSetStep_seq hGs ⟨s, fun k ↦ (hrun k).resolve_left fun h ↦
      (hne k).elim fun s' hs' ↦ h s' hs'⟩
  have hsteps : ∀ k < Nat.find hex, IsActiveSetStep E G c a b (s k) (s (k + 1)) :=
    fun k hk ↦ ((hrun k).resolve_left (Nat.find_min hex hk)).1
  have hreach : ∀ k ≤ Nat.find hex,
      Relation.ReflTransGen (IsActiveSetStep E G c a b) (s 0) (s k) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ .refl
    | succ k ih => exact fun hk ↦ (ih (by omega)).tail (hsteps k (by omega))
  have hs := h₀.of_reflTransGen (hreach _ le_rfl)
  have hend := Nat.find_spec hex
  obtain ⟨lam, hlam⟩ := hs.exists_isQPKKTPoint hGs
    (exists_isEQPSolution hGs hs.linearIndepOn (fun v _ hv ↦ hG v hv) c _) hend
  exact ⟨Nat.find hex, hsteps, hs, hend, hlam.isMinOn hGs (inner_self_nonneg_of_pos hG),
    fun y hy hle ↦ hlam.eq_of_quadraticModel_le hGs hG hy hle⟩

/-! ### Positive semidefinite `G`: unbounded subproblems -/

/-- For `G = 0`, `c = 1` on `ℝ` and the empty working set, the subproblem (16.39), `min p` over
`ℝ`, has no solution. -/
private theorem not_exists_isEQPSolution_zero_one {κ : Type*} (a : κ → ℝ) (x : ℝ) :
    ¬∃ p, IsEQPSolution (0 : ℝ →L[ℝ] ℝ) 1 a ∅ x p := by
  rintro ⟨p, hp⟩
  have := isMinOn_iff.1 hp.2 (p - 1) (by simp [mem_workingNullSpace])
  simp [quadraticModel] at this
  norm_num at this

/-- **For positive semidefinite `G` the subproblem (16.39) can be unbounded below** although `q` is
bounded below on the feasible set, and Algorithm 16.3 of [NW, Section 16.5][NW] is then not
defined: for `min x` subject to `x ≥ 0` on `ℝ` (`G = 0`) from `x₀ = 1`, the working set must be
empty, and (16.39) is `min p` over `ℝ`. The step relation `ConvexAnalysis.IsActiveSetStep`
admits no step at `(1, ∅)`, and `1` is not a solution. [NW] treat positive semidefinite `G`
but say "since `G` is positive definite" when they solve (16.39). -/
theorem exists_not_isMinOn_of_forall_not_isActiveSetStep :
    ∃ (G : ℝ →L[ℝ] ℝ) (c : ℝ) (a b : Unit → ℝ) (s : ℝ × Finset Unit),
      (G : ℝ →ₗ[ℝ] ℝ).IsSymmetric ∧ (∀ w, 0 ≤ ⟪G w, w⟫_ℝ) ∧ IsActiveSetState ∅ a b s ∧
      (∀ W, IsActiveSetState ∅ a b (s.1, W) → W = ∅) ∧
      BddBelow (quadraticModel 0 c G '' qpFeasibleSet ∅ a b) ∧
      (¬∃ p, IsEQPSolution G c a s.2 s.1 p) ∧
      (∀ s', ¬IsActiveSetStep ∅ G c a b s s') ∧
      ¬IsMinOn (quadraticModel 0 c G) (qpFeasibleSet ∅ a b) s.1 := by
  have hq : ∀ y : ℝ, quadraticModel 0 1 (0 : ℝ →L[ℝ] ℝ) y = y := fun y ↦ by
    simp [quadraticModel]
  refine ⟨0, 1, fun _ ↦ 1, fun _ ↦ 0, (1, ∅), fun _ _ ↦ by simp, fun _ ↦ by simp,
    ⟨⟨fun _ h ↦ absurd h (Set.notMem_empty _), fun _ _ ↦ by simp⟩, fun _ h ↦ absurd h
      (Set.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩,
    fun W hW ↦ ?_, ⟨0, ?_⟩, not_exists_isEQPSolution_zero_one _ _, fun s' h ↦ ?_, fun h ↦ ?_⟩
  · refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
    have := hW.working i hi
    simp at this
  · rintro _ ⟨y, hy, rfl⟩
    rw [hq]
    simpa using hy.2 () (Set.notMem_empty _)
  · rcases h with ⟨lam, j, hd, -⟩ | ⟨p, α, hm, -⟩
    · exact Finset.notMem_empty _ hd.mem
    · exact not_exists_isEQPSolution_zero_one _ _ ⟨p, hm.isEQPSolution⟩
  · have := isMinOn_iff.1 h 0 ⟨fun _ h ↦ absurd h (Set.notMem_empty _), fun _ _ ↦ by simp⟩
    rw [hq, hq] at this
    norm_num at this

/-- **The gap also occurs after a drop step from a vertex of a bounded feasible set**: for `min x`
subject to `x ≥ 0` and `-x ≥ -1` on `ℝ` (`G = 0`), the state `(1, {x ≤ 1})` (a vertex, where
`0` solves (16.39)) has the multiplier `-1` and drops its constraint; at the new state `(1, ∅)`
the subproblem (16.39) is `min p` over `ℝ`, no step is possible, and `1` is not a solution. -/
theorem exists_isActiveSetStep_not_isMinOn :
    ∃ (G : ℝ →L[ℝ] ℝ) (c : ℝ) (a b : Bool → ℝ) (s₀ s : ℝ × Finset Bool),
      (G : ℝ →ₗ[ℝ] ℝ).IsSymmetric ∧ (∀ w, 0 ≤ ⟪G w, w⟫_ℝ) ∧
      Bornology.IsBounded (qpFeasibleSet ∅ a b) ∧ IsActiveSetState ∅ a b s₀ ∧
      IsActiveSetStep ∅ G c a b s₀ s ∧ (¬∃ p, IsEQPSolution G c a s.2 s.1 p) ∧
      (∀ s', ¬IsActiveSetStep ∅ G c a b s s') ∧
      ¬IsMinOn (quadraticModel 0 c G) (qpFeasibleSet ∅ a b) s.1 := by
  set a : Bool → ℝ := fun i ↦ cond i 1 (-1)
  set b : Bool → ℝ := fun i ↦ cond i 0 (-1)
  have hfeas : ∀ y, y ∈ qpFeasibleSet ∅ a b ↔ 0 ≤ y ∧ y ≤ 1 := fun y ↦ by
    simp [qpFeasibleSet, a, b]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hq : ∀ y : ℝ, quadraticModel 0 1 (0 : ℝ →L[ℝ] ℝ) y = y := fun y ↦ by
    simp [quadraticModel]
  refine ⟨0, 1, a, b, (1, {false}), (1, ∅), fun _ _ ↦ by simp, fun _ ↦ by simp,
    (Metric.isBounded_Icc (0 : ℝ) 1).subset fun y hy ↦ (hfeas y).1 hy, ⟨(hfeas 1).2 (by norm_num),
    fun _ h ↦ absurd h (Set.notMem_empty _), fun i hi ↦ ?_, ?_⟩, Or.inl ⟨fun _ ↦ -1, false,
    ⟨fun i hi ↦ ?_, ?_, ?_, Finset.mem_singleton_self _, Set.notMem_empty _, by norm_num⟩, rfl⟩,
    not_exists_isEQPSolution_zero_one _ _, fun s' h ↦ ?_, fun h ↦ ?_⟩
  · rw [Finset.mem_singleton.1 hi]
    simp [a, b]
  · simp [a]
  · rw [Finset.mem_singleton.1 hi]
    simp [a, b]
  · refine isEQPSolution_of_sum_eq (fun _ _ ↦ by simp) (fun v _ ↦ by simp) (fun i _ ↦ by simp)
      (μ := fun _ ↦ -1) ?_
    simp [a]
  · simp [a]
  · rcases h with ⟨lam, j, hd, -⟩ | ⟨p, α, hm, -⟩
    · exact Finset.notMem_empty _ hd.mem
    · exact not_exists_isEQPSolution_zero_one _ _ ⟨p, hm.isEQPSolution⟩
  · have := isMinOn_iff.1 h 0 ((hfeas 0).2 (by norm_num))
    rw [hq, hq] at this
    norm_num at this

end ConvexAnalysis
