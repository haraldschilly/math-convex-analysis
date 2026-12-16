/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IntervalGaussElimination
public import ConvexAnalysis.HansenSengupta

/-!
# Interval Gauss–Seidel iteration and the fixed point inverse

Neumaier's Gauss–Seidel operator `Γ(A, b, x)` for square interval linear systems, his fixed point
inverse `Aᶠ`, and the comparison of the Gauss inverse `Aᴳ` with `Aᶠ`
([Neumaier, Sections 4.3 to 4.5][Neumaier1990]). The main finding: **Theorem 4.5.12 of Neumaier
is false as stated**; it holds when the midpoint of the preconditioned matrix is diagonal.

## Main definitions

* `ConvexAnalysis.IntervalArith.gaussSeidelHull a b x`: the scalar operator
  `Γ(a, b, x) = □{ξ ∈ x | α ξ ∈ b for some α ∈ a}` ([Neumaier, Section 4.3][Neumaier1990], (4)
  there), an element of Mathlib's lattice `Interval ℝ` (`⊥` is the empty set), built from the
  interval hull `ConvexAnalysis.IntervalArith.intervalHull` of a bounded set.
* `ConvexAnalysis.IntervalArith.gaussSeidelOp A b l X`: the Gauss–Seidel operator (15), one sweep
  through the rows in the order of the list `l`; `none` if a side becomes empty.
* `ConvexAnalysis.IntervalArith.gaussSeidelIter`, `ConvexAnalysis.IntervalArith.splittingIter`:
  the Gauss–Seidel iteration and the iteration of a splitting `A ⊆ A₀ + E`.
* `ConvexAnalysis.IntervalArith.jacobiOp A b X`: the Jacobi operator
  `J(X)ᵢ = (bᵢ - ∑_{k ≠ i} Aᵢₖ Xₖ) / Aᵢᵢ` of [Neumaier, Theorem 4.4.4][Neumaier1990].
* `ConvexAnalysis.IntervalArith.fixedPointInv A b h`: the **fixed point inverse** `Aᶠ b` of an
  H-matrix `A`, the unique fixed point of `J`.
* `ConvexAnalysis.IntervalArith.excess X Z`: how far `X` sticks out of `Z`; the contraction
  arguments for `J` are carried out with it.

## Main statements

* Scalar operator ([Neumaier, Section 4.3][Neumaier1990]): (5) as
  `ConvexAnalysis.IntervalArith.gaussSeidelHull_of_zero_notMem` (`Γ = x ∩ b / a` for `0 ∉ a`)
  and the formulas for `0 ∈ a`; Propositions 4.3.1 and 4.3.2, (7) to (14), as
  `ConvexAnalysis.IntervalArith.mem_gaussSeidelHull`,
  `ConvexAnalysis.IntervalArith.gaussSeidelHull_le`,
  `ConvexAnalysis.IntervalArith.zero_notMem_and_eq_div_of_gaussSeidelHull_eq`,
  `ConvexAnalysis.IntervalArith.le_div_of_le_gaussSeidelHull`,
  `ConvexAnalysis.IntervalArith.gaussSeidelHull_one`,
  `ConvexAnalysis.IntervalArith.gaussSeidelHull_eq_bot_iff`,
  `ConvexAnalysis.IntervalArith.gaussSeidelHull_mono`,
  `ConvexAnalysis.IntervalArith.gaussSeidelHull_eq_of_eq`,
  `ConvexAnalysis.IntervalArith.gaussSeidelHull_le_sub`; Lemma 4.5.10 as
  `ConvexAnalysis.IntervalArith.le_div_sub_mul`.
* [Neumaier, Proposition 4.3.4][Neumaier1990], (16) to (20):
  `ConvexAnalysis.IntervalArith.gaussSeidelOp_le`,
  `ConvexAnalysis.IntervalArith.exists_gaussSeidelOp_eq_some_of_mem_solutionSet`,
  `ConvexAnalysis.IntervalArith.gaussSeidelOp_one_apply`,
  `ConvexAnalysis.IntervalArith.gaussSeidelOp_eq_none_of_inf_eq_bot`,
  `ConvexAnalysis.IntervalArith.gaussSeidelOp_mono`,
  `ConvexAnalysis.IntervalArith.gaussSeidelOp_le_splitting`.
* **Theorem 4.3.5**: `ConvexAnalysis.IntervalArith.gaussSeidelIter_le_splittingIter`,
  `ConvexAnalysis.IntervalArith.gaussSeidelIter_le_krawczykIter` (Gauss–Seidel iterates lie in
  the splitting iterates and in the Krawczyk iterates).
* Proposition 4.3.7 (`ConvexAnalysis.IntervalArith.exists_gaussSeidelOp_zero_eq_self`: for a
  matrix that is not an H-matrix, arbitrarily large boxes are fixed), Proposition 4.3.11
  (`ConvexAnalysis.IntervalArith.comparison_mulVec_mag_le`) and Corollary 4.3.12
  (`ConvexAnalysis.IntervalArith.IsHMatrix.mag_le_of_gaussSeidelOp_eq_self`).
* **The fixed point inverse** ([Neumaier, Theorem 4.4.4][Neumaier1990]): existence
  `ConvexAnalysis.IntervalArith.IsHMatrix.exists_jacobiOp_eq_self`, uniqueness
  `ConvexAnalysis.IntervalArith.IsHMatrix.eq_fixedPointInv_iff`, `|Aᶠ b| ≤ ⟨A⟩⁻¹ |b|`
  (`ConvexAnalysis.IntervalArith.mag_fixedPointInv_le`) with equality for symmetric `b`
  (`ConvexAnalysis.IntervalArith.fixedPointInv_symmInterval`), inclusion isotonicity
  `ConvexAnalysis.IntervalArith.IsHMatrix.fixedPointInv_mono`, `Aᴴ b ⊆ Aᶠ b`
  (`ConvexAnalysis.IntervalArith.IsHMatrix.hull_le_fixedPointInv`) and the thin case
  `ConvexAnalysis.IntervalArith.fixedPointInv_map_pure`.
* [Neumaier, Theorem 4.4.5 (i)][Neumaier1990], (18) to (20):
  `ConvexAnalysis.IntervalArith.IsHMatrix.le_fixedPointInv_of_gaussSeidelOp_eq_self`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.exists_gaussSeidelOp_eq_some_of_fixedPointInv_le`,
  `ConvexAnalysis.IntervalArith.IsHMatrix.gaussSeidelOp_fixedPointInv`.
* **Barth and Nuding** ([Neumaier, Theorem 4.4.8][Neumaier1990]):
  `ConvexAnalysis.IntervalArith.IsMMatrix.fixedPointInv_eq_hull`, `Aᶠ b = Aᴴ b` for M-matrices.
* [Neumaier, Theorem 4.4.9][Neumaier1990]:
  `ConvexAnalysis.IntervalArith.hull_le_fixedPointInv_matMul`
  ((21)) and `ConvexAnalysis.IntervalArith.rad_fixedPointInv_matMul_le` ((22), the quadratic
  approximation property of `(C A)ᶠ (C b)`).
* [Neumaier, Theorem 4.5.11][Neumaier1990], (20):
  `ConvexAnalysis.IntervalArith.IsHMatrix.gaussInv_le_fixedPointInv`, `Aᴳ b ⊆ Aᶠ b` for an
  H-matrix with diagonal midpoint.
* **[Neumaier, Theorem 4.5.12][Neumaier1990] is false as stated**
  (`ConvexAnalysis.IntervalArith.not_forall_rad_gaussInv_le`); the corrected statement is
  `ConvexAnalysis.IntervalArith.rad_gaussInv_le_of_mid_eq_zero`.
* `ConvexAnalysis.IntervalArith.hansenSengupta_zero_eq_gaussSeidelOp`: the Hansen–Sengupta
  operator of `ConvexAnalysis.HansenSengupta` at `x₀ = 0` is `Γ(G, -b, ·)` when no diagonal
  entry contains `0`.

## Implementation notes

* `Γ` takes values in `Interval ℝ = WithBot (NonemptyInterval ℝ)`; the vector operator returns
  an `Option` and is a `List.foldlM`, as `ConvexAnalysis.hansenSengupta`. Rows are processed in
  the order of a list, so Neumaier's natural order is one choice among all; most statements
  ask that every row occurs.
* `Γ` is defined as the hull of the truncated solution set, Neumaier's definition (4); the
  formulas (5) are theorems. Neumaier states (14) for `a = a' + a''`; it is proved for
  `a ⊆ a' + a''`, and likewise Lemma 4.5.10.
* Spectral conditions are replaced by the comparison matrix: H-matrices are
  `ConvexAnalysis.IntervalArith.IsHMatrix`, and `ρ(⟨D⟩⁻¹ |E|) < 1` appears as
  `⟨A⟩ e ≤ 0, e ≥ 0 ⇒ e = 0` (`ConvexAnalysis.IntervalArith.isHMatrix_iff_forall_eq_zero`).
  Neumaier obtains `Aᶠ` from his Theorems 4.4.1 and 4.4.2 on sublinear maps, which are not
  formalized; existence is proved here by the nested Jacobi iteration from
  `⟨A⟩⁻¹ |b| [-1, 1]`, whose limit is a fixed point because `J` contracts the excess, and
  uniqueness and the implications (8) of Theorem 4.4.1 by the same contraction. Theorem 4.4.4 (ii)
  (sublinearity and normality of `Aᶠ`, `|Aᶠ| = ⟨A⟩⁻¹`) is stated for vectors: `|Aᶠ b| ≤ ⟨A⟩⁻¹ |b|`
  with equality for symmetric `b`. Theorem 4.4.4 (iv) is stated for thin right-hand sides.
* Theorem 4.4.9 is stated with `x̌ + w [-1, 1]` for Neumaier's `x̌ + ⟨CA⟩⁻¹ |CA| (x - x̌)`, and
  (22) with an upper bound `r` of the radii of `Aᴴ b` in place of the maximum norm. Regularity of
  `A` follows from the H-property of `C A`
  (`ConvexAnalysis.IntervalArith.isRegular_of_isHMatrix_matMul`).
  Its proof uses that each interval entry occurs once in a row of `J` for `(C A, C b)`, so a point
  of the row comes from a single `Ã ∈ A` (`ConvexAnalysis.IntervalArith.mig_mul_mag_sub_mid_le`).
* The Barth–Nuding proof follows Neumaier: for an M-matrix the endpoints of `Aᶠ b` are attained
  by point systems with matrices in `A`.
* Theorem 4.5.11 (20) is proved as Neumaier does, by induction through the Schur complement with
  Lemma 4.5.10, in the form `Aᴳ b ⊆ J(Aᴳ b)`; with the H-property this gives `Aᴳ b ⊆ Aᶠ b`
  (`ConvexAnalysis.IntervalArith.IsHMatrix.gaussInv_le_jacobiOp`). The midpoint condition is
  `mid Aᵢₖ = 0` for `i ≠ k`.
* **Theorem 4.5.12.** Neumaier: if `C A` is strictly diagonally dominant with ratio `β < 1`, then
  `‖rad Aᴴ b‖ ≤ ‖rad (CA)ᴳ (Cb)‖ ≤ (1 + β) / (1 - β) ‖rad Aᴴ b‖`. The upper bound fails for
  `C = I`, `A = ([2, 3], 1; 1, 2)`, `b = (1, 2)`: `β = 1/2`, the solution set is `{(0, 1)}`, but
  `(Aᴳ b)₀ = [-1/18, 1/20]` (`ConvexAnalysis.IntervalArith.gaussInv_counterexample`,
  `ConvexAnalysis.IntervalArith.hull_counterexample_le`). The proof passes to `B` with
  `Bᵢᵢ = (CA)ᵢᵢ`, `Bᵢₖ = [-1, 1] (CA)ᵢₖ`, uses `(CA)ᴳ (Cb) ⊆ Bᴳ (Cb) ⊆ Bᶠ (Cb)` (Theorems
  4.5.1 (i), 4.5.11) and then Theorem 4.4.9; but Theorem 4.4.9 applied to `B` bounds `Bᶠ (Cb)` by
  the hull of `Σ(B, Cb)`, which can be much larger than `Aᴴ b` (here it is fat, while `Aᴴ b` is
  thin). With the additional hypothesis that `mid (C A)` is diagonal, `B` is not needed:
  Theorem 4.5.11 applies to `C A` itself and Theorem 4.4.9 gives the bound. The hypothesis holds
  for Neumaier's special case (24), `C = Ǎ⁻¹`, in exact arithmetic (not formalized here). For
  the counterexample, `Aᶠ b = (0, 1)` is thin, as Theorem 4.4.9 says. A literature search
  (December 2026: Neumaier's publication page, errata of his later papers, citing works on
  preconditioned interval Gauss elimination) found no correction.
* Left out: Example 4.3.3 (i), (iii) and the Krawczyk half of Example 4.3.6 (the Gauss–Seidel
  halves of Examples 4.3.3 (ii) and 4.3.6 are checked in `verify/NonVacuity.lean`);
  Lemma 4.3.8, Theorem 4.3.9, Corollary 4.3.10 and Theorem 4.4.5 (ii) (they need a limit argument
  for the Gauss–Seidel iteration on arbitrary boxes); Proposition 4.3.13 and Corollaries 4.3.14,
  4.3.15 (the matrix `r*(A)` and radius estimates for products); Corollaries 4.4.6 and 4.4.7
  (limits of the Gauss–Seidel iteration; 4.4.7 as printed has `A` where `CA` is meant: for `C = 0`
  its hypothesis of (i) holds for every box); Theorem 4.4.10 (only its consequence 4.5.11 (20) is
  proved, not the formulas (24), (25)), Theorems 4.4.11, 4.4.12 (Thiel), Corollary 4.4.13; the
  equality (21) of Theorem 4.5.11; Theorems 4.5.13 to 4.5.15; the sublinear-map framework of
  Theorems 4.4.1 to 4.4.3. The translation `H(x₀, X) = x₀ + Γ(G, -b, X - x₀)` for general `x₀`
  is not formalized.
* Mathlib search (December 2026): Mathlib has no interval matrices, no interval Gauss–Seidel or
  Jacobi iteration and no H-matrices; open pull requests for "Gauss-Seidel", "Jacobi iteration",
  "fixed point inverse", "H-matrix", "interval matrix" and "inclusion function" found nothing
  relevant (the `inclusion` tactic, merged, is interval arithmetic for real expressions).

## References

* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Sections 4.3 to 4.5.

## Tags

interval Gauss–Seidel, fixed point inverse, H-matrix, M-matrix, Barth–Nuding, Gauss elimination,
preconditioning, Hansen–Sengupta
-/

@[expose] public section

open Set Matrix Filter Topology Function
open scoped Pointwise

namespace ConvexAnalysis

namespace IntervalArith

/-! ### The interval hull of a bounded set of reals -/

section Hull

variable {S T : Set ℝ} {x : ℝ}

/-- A point of a nonempty interval, seen in `Interval ℝ`. -/
@[simp]
theorem mem_interval_coe {J : NonemptyInterval ℝ} : x ∈ (J : _root_.Interval ℝ) ↔ x ∈ J := by
  simp

/-- The empty interval has no points. -/
theorem notMem_interval_bot : x ∉ (⊥ : _root_.Interval ℝ) := by
  rw [← SetLike.mem_coe, Interval.coe_bot]
  exact Set.notMem_empty x

open Classical in
/-- The **interval hull** `□S` of a set of reals: the least closed interval containing `S`, as an
element of Mathlib's lattice `Interval ℝ` (`⊥` for the empty set). For an unbounded set the value
is `⊥` (a junk value; the hull is only used for subsets of an interval). -/
noncomputable def intervalHull (S : Set ℝ) : _root_.Interval ℝ :=
  if h : S.Nonempty ∧ BddBelow S ∧ BddAbove S then
    ↑(⟨(sInf S, sSup S), csInf_le_csSup h.1 h.2.1 h.2.2⟩ : NonemptyInterval ℝ)
  else ⊥

/-- A bounded set lies in its interval hull. -/
theorem subset_intervalHull (hb : BddBelow S) (ha : BddAbove S) :
    S ⊆ (intervalHull S : Set ℝ) := by
  intro x hx
  have h : S.Nonempty ∧ BddBelow S ∧ BddAbove S := ⟨⟨x, hx⟩, hb, ha⟩
  rw [intervalHull, dite_eq_left h, Interval.coe_coe, NonemptyInterval.coe_def]
  exact ⟨csInf_le hb hx, le_csSup ha hx⟩

/-- **The hull is the least interval containing the set**: for a bounded set `S` and an interval
`I`, `□S ⊆ I` iff `S ⊆ I`. -/
theorem intervalHull_le_iff (hb : BddBelow S) (ha : BddAbove S) {I : _root_.Interval ℝ} :
    intervalHull S ≤ I ↔ S ⊆ I := by
  refine ⟨fun h ↦ (subset_intervalHull hb ha).trans (Interval.coe_subset_coe.2 h), fun h ↦ ?_⟩
  by_cases hS : S.Nonempty
  · have h' : S.Nonempty ∧ BddBelow S ∧ BddAbove S := ⟨hS, hb, ha⟩
    rw [intervalHull, dite_eq_left h']
    induction I using Interval.recBotCoe with
    | bot =>
      obtain ⟨x, hx⟩ := hS
      exact absurd (h hx) notMem_interval_bot
    | coe J =>
      refine WithBot.coe_le_coe.2 (NonemptyInterval.le_def.2 ⟨?_, ?_⟩)
      · exact le_csInf hS fun x hx ↦ (h hx).1
      · exact csSup_le hS fun x hx ↦ (h hx).2
  · rw [intervalHull, dite_eq_right fun h' ↦ hS h'.1]
    exact bot_le

/-- The hull of a bounded set is empty iff the set is. -/
theorem intervalHull_eq_bot_iff (hb : BddBelow S) (ha : BddAbove S) :
    intervalHull S = ⊥ ↔ S = ∅ := by
  constructor
  · intro h
    have := subset_intervalHull hb ha
    rw [h, Interval.coe_bot] at this
    exact Set.subset_empty_iff.1 this
  · rintro rfl
    exact le_bot_iff.1 ((intervalHull_le_iff hb ha).2 (Set.empty_subset _))

/-- The hull is monotone on bounded sets. -/
theorem intervalHull_mono (hb : BddBelow T) (ha : BddAbove T) (h : S ⊆ T) :
    intervalHull S ≤ intervalHull T :=
  (intervalHull_le_iff (hb.mono h) (ha.mono h)).2 (h.trans (subset_intervalHull hb ha))

/-- The hull of an interval is the interval itself. -/
theorem intervalHull_coe (I : _root_.Interval ℝ) : intervalHull I = I := by
  induction I using Interval.recBotCoe with
  | bot =>
    have h := (intervalHull_le_iff (S := ((⊥ : _root_.Interval ℝ) : Set ℝ)) (I := ⊥)
      (by rw [Interval.coe_bot]; exact bddBelow_empty)
      (by rw [Interval.coe_bot]; exact bddAbove_empty)).2 subset_rfl
    exact le_bot_iff.1 h
  | coe J =>
    have hb : BddBelow (((J : _root_.Interval ℝ) : Set ℝ)) := by
      rw [Interval.coe_coe, NonemptyInterval.coe_def]; exact bddBelow_Icc
    have ha : BddAbove (((J : _root_.Interval ℝ) : Set ℝ)) := by
      rw [Interval.coe_coe, NonemptyInterval.coe_def]; exact bddAbove_Icc
    refine le_antisymm ((intervalHull_le_iff hb ha).2 subset_rfl) ?_
    exact Interval.coe_subset_coe.1 (subset_intervalHull hb ha)

/-- An element of `Interval ℝ` is `⊥` iff it has no points. -/
theorem interval_eq_bot_iff {I : _root_.Interval ℝ} : I = ⊥ ↔ (I : Set ℝ) = ∅ := by
  induction I using Interval.recBotCoe with
  | bot => simp [Interval.coe_bot]
  | coe J =>
    refine ⟨fun h ↦ absurd h WithBot.coe_ne_bot, fun h ↦ ?_⟩
    have : J.fst ∈ ((J : _root_.Interval ℝ) : Set ℝ) := by
      rw [SetLike.mem_coe, mem_interval_coe]; exact fst_mem J
    rw [h] at this
    exact absurd this (Set.notMem_empty _)

end Hull

/-! ### The scalar Gauss–Seidel operator -/

section Scalar

variable {a a' a'' b b' x x' : NonemptyInterval ℝ} {ξ α : ℝ}

/-- The **truncated solution set** `Σ(a, b) ∩ x = {ξ ∈ x | α ξ ∈ b for some α ∈ a}` of the scalar
linear interval equation `a ξ = b` ([Neumaier, Section 4.3][Neumaier1990]). -/
def truncSolutionSet (a b x : NonemptyInterval ℝ) : Set ℝ :=
  {ξ | ξ ∈ x ∧ ∃ α ∈ a, α * ξ ∈ b}

/-- The truncated solution set lies in `x`. -/
theorem truncSolutionSet_subset : truncSolutionSet a b x ⊆ x := fun _ h ↦ h.1

/-- The truncated solution set is bounded below. -/
theorem bddBelow_truncSolutionSet : BddBelow (truncSolutionSet a b x) :=
  ⟨x.fst, fun _ h ↦ h.1.1⟩

/-- The truncated solution set is bounded above. -/
theorem bddAbove_truncSolutionSet : BddAbove (truncSolutionSet a b x) :=
  ⟨x.snd, fun _ h ↦ h.1.2⟩

/-- **Neumaier's scalar Gauss–Seidel operator** `Γ(a, b, x) = □{ξ ∈ x | α ξ = β for some α ∈ a,
β ∈ b}` ([Neumaier, Proposition 4.3.1][Neumaier1990], (4) there): the interval hull of the
truncated solution set, in Mathlib's lattice `Interval ℝ`, whose `⊥` is the empty interval. -/
noncomputable def gaussSeidelHull (a b x : NonemptyInterval ℝ) : _root_.Interval ℝ :=
  intervalHull (truncSolutionSet a b x)

/-- `Γ(a, b, x) ⊆ I` iff the truncated solution set lies in `I`. -/
theorem gaussSeidelHull_le_iff {I : _root_.Interval ℝ} :
    gaussSeidelHull a b x ≤ I ↔ truncSolutionSet a b x ⊆ I :=
  intervalHull_le_iff bddBelow_truncSolutionSet bddAbove_truncSolutionSet

/-- The truncated solution set lies in `Γ(a, b, x)`. -/
theorem truncSolutionSet_subset_gaussSeidelHull :
    truncSolutionSet a b x ⊆ (gaussSeidelHull a b x : Set ℝ) :=
  subset_intervalHull bddBelow_truncSolutionSet bddAbove_truncSolutionSet

/-- **`Σ(a, b) ∩ x ⊆ Γ(a, b, x)`** ([Neumaier, Proposition 4.3.2][Neumaier1990], (7) there, first
inclusion): a solution `ξ ∈ x` of `α ξ = β` with `α ∈ a`, `β ∈ b` lies in `Γ(a, b, x)`. -/
theorem mem_gaussSeidelHull (hξ : ξ ∈ x) (hα : α ∈ a) (h : α * ξ ∈ b) :
    ξ ∈ gaussSeidelHull a b x :=
  truncSolutionSet_subset_gaussSeidelHull ⟨hξ, α, hα, h⟩

/-- **`Γ(a, b, x) ⊆ x`** ([Neumaier, Proposition 4.3.2][Neumaier1990], (7) there). -/
theorem gaussSeidelHull_le : gaussSeidelHull a b x ≤ x :=
  gaussSeidelHull_le_iff.2 fun _ h ↦ by
    rw [SetLike.mem_coe, mem_interval_coe]; exact h.1

/-- `Γ(a, b, x)` is empty iff the truncated solution set is. -/
theorem gaussSeidelHull_eq_bot_iff_truncSolutionSet :
    gaussSeidelHull a b x = ⊥ ↔ truncSolutionSet a b x = ∅ :=
  intervalHull_eq_bot_iff bddBelow_truncSolutionSet bddAbove_truncSolutionSet

/-- **Inclusion isotonicity** ([Neumaier, Proposition 4.3.2][Neumaier1990], (12) there). -/
theorem gaussSeidelHull_mono (ha : a ≤ a') (hb : b ≤ b') (hx : x ≤ x') :
    gaussSeidelHull a b x ≤ gaussSeidelHull a' b' x' :=
  intervalHull_mono bddBelow_truncSolutionSet bddAbove_truncSolutionSet
    fun _ ⟨hξ, α, hα, h⟩ ↦ ⟨IntervalArith.mem_of_le_of_mem hx hξ, α,
      IntervalArith.mem_of_le_of_mem ha hα, IntervalArith.mem_of_le_of_mem hb h⟩

/-- For `0 ∉ a`, the solutions of `α ξ ∈ b` with `α ∈ a` are the points of `b / a`. -/
theorem exists_mul_mem_iff_mem_div (ha : (0 : ℝ) ∉ a) :
    (∃ α ∈ a, α * ξ ∈ b) ↔ ξ ∈ div b a := by
  constructor
  · rintro ⟨α, hα, h⟩
    have hα0 : α ≠ 0 := fun h0 ↦ ha (h0 ▸ hα)
    have := div_mem_div ha h hα
    rwa [mul_div_cancel_left₀ _ hα0] at this
  · intro h
    obtain ⟨β, hβ, α, hα, rfl⟩ := exists_eq_div_of_mem ha h
    have hα0 : α ≠ 0 := fun h0 ↦ ha (h0 ▸ hα)
    exact ⟨α, hα, by rwa [mul_div_cancel₀ _ hα0]⟩

/-- **The case `0 ∉ a` of (5)** ([Neumaier, Proposition 4.3.1][Neumaier1990]):
`Γ(a, b, x) = b / a ∩ x`. -/
theorem gaussSeidelHull_of_zero_notMem (ha : (0 : ℝ) ∉ a) :
    gaussSeidelHull a b x = (x : _root_.Interval ℝ) ⊓ (div b a : _root_.Interval ℝ) := by
  have : truncSolutionSet a b x =
      (((x : _root_.Interval ℝ) ⊓ (div b a : _root_.Interval ℝ) : _root_.Interval ℝ) : Set ℝ) := by
    ext ξ
    rw [Interval.coe_inf, Interval.coe_coe, Interval.coe_coe]
    exact and_congr Iff.rfl (exists_mul_mem_iff_mem_div ha)
  rw [gaussSeidelHull, this, intervalHull_coe]

/-- **The case `0 ∈ a`, `0 ∈ b` of (5)** ([Neumaier, Proposition 4.3.1][Neumaier1990]):
`Γ(a, b, x) = x`. -/
theorem gaussSeidelHull_of_zero_mem_of_zero_mem (ha : (0 : ℝ) ∈ a) (hb : (0 : ℝ) ∈ b) :
    gaussSeidelHull a b x = x := by
  have : truncSolutionSet a b x = ((x : _root_.Interval ℝ) : Set ℝ) := by
    ext ξ
    rw [Interval.coe_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, 0, ha, by rwa [zero_mul]⟩⟩
  rw [gaussSeidelHull, this, intervalHull_coe]

/-- For `0 ∈ a` and `b > 0`, the solutions of `α ξ ∈ b` with `α ∈ a` are the points
`ξ ≤ b̲ / a̲` (if `a̲ < 0`) and `ξ ≥ b̲ / ā` (if `ā > 0`), that is, `ℝ \ ]b̲ / a̲, b̲ / ā[` with
the conventions `b̲ / 0 = ∓∞` on the two sides. -/
theorem exists_mul_mem_iff_of_pos (ha : (0 : ℝ) ∈ a) (hb : 0 < b.fst) :
    (∃ α ∈ a, α * ξ ∈ b) ↔
      (a.fst < 0 ∧ ξ ≤ b.fst / a.fst) ∨ (0 < a.snd ∧ b.fst / a.snd ≤ ξ) := by
  constructor
  · rintro ⟨α, hα, h⟩
    have h1 := h.1
    rcases lt_trichotomy α 0 with hα0 | hα0 | hα0
    · have hξ : ξ < 0 := by nlinarith
      refine Or.inl ⟨hα.1.trans_lt hα0, (le_div_iff_of_neg (hα.1.trans_lt hα0)).2 ?_⟩
      nlinarith [hα.1]
    · rw [hα0, zero_mul] at h1; linarith
    · have hξ : 0 < ξ := by nlinarith
      refine Or.inr ⟨hα0.trans_le hα.2, (div_le_iff₀ (hα0.trans_le hα.2)).2 ?_⟩
      nlinarith [hα.2]
  · rintro (⟨hn, hξ⟩ | ⟨hp, hξ⟩)
    · have hq : b.fst / a.fst < 0 := div_neg_of_pos_of_neg hb hn
      have hξ0 : ξ < 0 := hξ.trans_lt hq
      refine ⟨b.fst / ξ, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff_of_neg hξ0]
        rwa [le_div_iff_of_neg hn, mul_comm] at hξ
      · exact (div_neg_of_pos_of_neg hb hξ0).le.trans ha.2
      · rw [div_mul_cancel₀ _ hξ0.ne]; exact fst_mem b
    · have hq : 0 < b.fst / a.snd := div_pos hb hp
      have hξ0 : 0 < ξ := hq.trans_le hξ
      refine ⟨b.fst / ξ, ⟨ha.1.trans (div_pos hb hξ0).le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hξ0]
        rwa [div_le_iff₀ hp, mul_comm] at hξ
      · rw [div_mul_cancel₀ _ hξ0.ne']; exact fst_mem b

/-- For `0 ∈ a` and `b < 0`, the solutions of `α ξ ∈ b` with `α ∈ a` are the points
`ξ ≥ b̄ / a̲` (if `a̲ < 0`) and `ξ ≤ b̄ / ā` (if `ā > 0`), that is, `ℝ \ ]b̄ / ā, b̄ / a̲[`. -/
theorem exists_mul_mem_iff_of_neg (ha : (0 : ℝ) ∈ a) (hb : b.snd < 0) :
    (∃ α ∈ a, α * ξ ∈ b) ↔
      (a.fst < 0 ∧ b.snd / a.fst ≤ ξ) ∨ (0 < a.snd ∧ ξ ≤ b.snd / a.snd) := by
  constructor
  · rintro ⟨α, hα, h⟩
    have h2 := h.2
    rcases lt_trichotomy α 0 with hα0 | hα0 | hα0
    · have hξ : 0 < ξ := by nlinarith
      refine Or.inl ⟨hα.1.trans_lt hα0, (div_le_iff_of_neg (hα.1.trans_lt hα0)).2 ?_⟩
      nlinarith [hα.1]
    · rw [hα0, zero_mul] at h2; linarith
    · have hξ : ξ < 0 := by nlinarith
      refine Or.inr ⟨hα0.trans_le hα.2, (le_div_iff₀ (hα0.trans_le hα.2)).2 ?_⟩
      nlinarith [hα.2]
  · rintro (⟨hn, hξ⟩ | ⟨hp, hξ⟩)
    · have hq : 0 < b.snd / a.fst := div_pos_of_neg_of_neg hb hn
      have hξ0 : 0 < ξ := hq.trans_le hξ
      refine ⟨b.snd / ξ, ⟨?_, (div_neg_of_neg_of_pos hb hξ0).le.trans ha.2⟩, ?_⟩
      · rw [le_div_iff₀ hξ0]
        rwa [div_le_iff_of_neg hn, mul_comm] at hξ
      · rw [div_mul_cancel₀ _ hξ0.ne']; exact snd_mem b
    · have hq : b.snd / a.snd < 0 := div_neg_of_neg_of_pos hb hp
      have hξ0 : ξ < 0 := hξ.trans_lt hq
      refine ⟨b.snd / ξ, ⟨ha.1.trans (div_pos_of_neg_of_neg hb hξ0).le, ?_⟩, ?_⟩
      · rw [div_le_iff_of_neg hξ0]
        rwa [le_div_iff₀ hp, mul_comm] at hξ
      · rw [div_mul_cancel₀ _ hξ0.ne]; exact snd_mem b

/-- **The case `b > 0 ∈ a` of (5)** ([Neumaier, Proposition 4.3.1][Neumaier1990]):
`Γ(a, b, x) = □(x \ ]b̲ / a̲, b̲ / ā[)`, written without the conventions `b̲ / 0 = ∓∞`. -/
theorem gaussSeidelHull_of_zero_mem_of_pos (ha : (0 : ℝ) ∈ a) (hb : 0 < b.fst) :
    gaussSeidelHull a b x = intervalHull {ξ | ξ ∈ x ∧
      ((a.fst < 0 ∧ ξ ≤ b.fst / a.fst) ∨ (0 < a.snd ∧ b.fst / a.snd ≤ ξ))} := by
  rw [gaussSeidelHull]
  congr 1
  ext ξ
  exact and_congr Iff.rfl (exists_mul_mem_iff_of_pos ha hb)

/-- **The case `b < 0 ∈ a` of (5)** ([Neumaier, Proposition 4.3.1][Neumaier1990]):
`Γ(a, b, x) = □(x \ ]b̄ / ā, b̄ / a̲[)`, written without the conventions `b̄ / 0 = ∓∞`. -/
theorem gaussSeidelHull_of_zero_mem_of_neg (ha : (0 : ℝ) ∈ a) (hb : b.snd < 0) :
    gaussSeidelHull a b x = intervalHull {ξ | ξ ∈ x ∧
      ((a.fst < 0 ∧ b.snd / a.fst ≤ ξ) ∨ (0 < a.snd ∧ ξ ≤ b.snd / a.snd))} := by
  rw [gaussSeidelHull]
  congr 1
  ext ξ
  exact and_congr Iff.rfl (exists_mul_mem_iff_of_neg ha hb)

/-- For `0 ∈ a`, a nonempty truncated solution set contains an endpoint of `x`: if `α ξ ∈ b`
with `ξ > 0` then `α' x̄ ∈ b` with `α' = α ξ / x̄ ∈ a`, as `a` is convex and contains `0`. -/
theorem fst_mem_or_snd_mem_truncSolutionSet (ha : (0 : ℝ) ∈ a)
    (hξ : ξ ∈ truncSolutionSet a b x) :
    x.fst ∈ truncSolutionSet a b x ∨ x.snd ∈ truncSolutionSet a b x := by
  obtain ⟨hξx, α, hα, h⟩ := hξ
  have hscale : ∀ t, 0 ≤ t → t ≤ 1 → t * α ∈ a := fun t h0 h1 ↦ by
    constructor
    · rcases le_total 0 α with h | h
      · exact ha.1.trans (mul_nonneg h0 h)
      · nlinarith [hα.1, ha.1]
    · rcases le_total 0 α with h | h
      · nlinarith [hα.2, ha.2]
      · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans ha.2
  rcases lt_trichotomy ξ 0 with hξ0 | hξ0 | hξ0
  · have hx : x.fst < 0 := hξx.1.trans_lt hξ0
    refine Or.inl ⟨fst_mem x, ξ / x.fst * α, hscale _ (div_nonneg_of_nonpos hξ0.le hx.le)
      ((div_le_one_of_neg hx).2 hξx.1), ?_⟩
    rwa [mul_assoc, mul_comm α, ← mul_assoc, div_mul_cancel₀ _ hx.ne, mul_comm]
  · subst hξ0
    exact Or.inl ⟨fst_mem x, 0, ha, by rw [mul_zero] at h; rwa [zero_mul]⟩
  · have hx : 0 < x.snd := hξ0.trans_le hξx.2
    refine Or.inr ⟨snd_mem x, ξ / x.snd * α, hscale _ (div_nonneg hξ0.le hx.le)
      ((div_le_one hx).2 hξx.2), ?_⟩
    rwa [mul_assoc, mul_comm α, ← mul_assoc, div_mul_cancel₀ _ hx.ne', mul_comm]

/-- **(8) of [Neumaier, Proposition 4.3.2][Neumaier1990]**: if `Γ(a, b, x) = x'` is nonempty and
lies in the interior of `x`, then `0 ∉ a` and `x' = b / a`. -/
theorem zero_notMem_and_eq_div_of_gaussSeidelHull_eq (h : gaussSeidelHull a b x = x')
    (hlt : x.fst < x'.fst ∧ x'.snd < x.snd) : (0 : ℝ) ∉ a ∧ x' = div b a := by
  have hmem : ∀ {ξ}, ξ ∈ truncSolutionSet a b x → ξ ∈ x' := fun hξ ↦ by
    have := truncSolutionSet_subset_gaussSeidelHull hξ
    rwa [h, SetLike.mem_coe, mem_interval_coe] at this
  have ha : (0 : ℝ) ∉ a := by
    intro ha
    have hne : (truncSolutionSet a b x).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, ← gaussSeidelHull_eq_bot_iff_truncSolutionSet, h] at hne
      exact WithBot.coe_ne_bot hne
    obtain ⟨ξ, hξ⟩ := hne
    rcases fst_mem_or_snd_mem_truncSolutionSet ha hξ with h' | h'
    · exact absurd (hmem h').1 (not_le.2 hlt.1)
    · exact absurd (hmem h').2 (not_le.2 hlt.2)
  refine ⟨ha, ?_⟩
  have hset : ∀ t, t ∈ x' ↔ t ∈ x ∧ t ∈ div b a := fun t ↦ by
    rw [← mem_interval_coe, ← h, gaussSeidelHull_of_zero_notMem ha, ← SetLike.mem_coe,
      Interval.coe_inf, Interval.coe_coe, Interval.coe_coe]
    rfl
  set d := div b a
  have h1 := (hset _).1 (fst_mem x')
  have h2 := (hset _).1 (snd_mem x')
  refine NonemptyInterval.ext (Prod.ext (le_antisymm ?_ h1.2.1) (le_antisymm h2.2.2 ?_))
  · by_contra hlt'
    rw [not_le] at hlt'
    have := (hset (max d.fst x.fst)).2 ⟨⟨le_max_right _ _, (max_le hlt'.le hlt.1.le).trans
      x'.fst_le_snd |>.trans h2.1.2⟩, ⟨le_max_left _ _, (max_le hlt'.le hlt.1.le).trans
      (x'.fst_le_snd.trans h2.2.2)⟩⟩
    exact absurd this.1 (not_le.2 (max_lt hlt' hlt.1))
  · by_contra hlt'
    rw [not_le] at hlt'
    have := (hset (min d.snd x.snd)).2 ⟨⟨h1.1.1.trans (x'.fst_le_snd.trans
      (le_min hlt'.le hlt.2.le)), min_le_right _ _⟩, ⟨h1.2.1.trans (x'.fst_le_snd.trans
      (le_min hlt'.le hlt.2.le)), min_le_left _ _⟩⟩
    exact absurd this.2 (not_le.2 (lt_min hlt' hlt.2))

/-- **(9) of [Neumaier, Proposition 4.3.2][Neumaier1990]**: `x ⊆ Γ(a, b, x)` and `0 ∉ a` imply
`x ⊆ b / a`. -/
theorem le_div_of_le_gaussSeidelHull (h : (x : _root_.Interval ℝ) ≤ gaussSeidelHull a b x)
    (ha : (0 : ℝ) ∉ a) : x ≤ div b a := by
  rw [gaussSeidelHull_of_zero_notMem ha] at h
  exact WithBot.coe_le_coe.1 (h.trans inf_le_right)

/-- **(10) of [Neumaier, Proposition 4.3.2][Neumaier1990]**: `Γ(1, b, x) = b ∩ x`. -/
theorem gaussSeidelHull_one : gaussSeidelHull 1 b x = (b : _root_.Interval ℝ) ⊓ x := by
  have : truncSolutionSet 1 b x = (((b : _root_.Interval ℝ) ⊓ x : _root_.Interval ℝ) : Set ℝ) := by
    ext ξ
    rw [Interval.coe_inf, Interval.coe_coe, Interval.coe_coe]
    simp only [truncSolutionSet, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
      show (1 : NonemptyInterval ℝ) = .pure 1 from rfl, NonemptyInterval.mem_pure,
      exists_eq_left, one_mul]
    exact and_comm
  rw [gaussSeidelHull, this, intervalHull_coe]

/-- **(11) of [Neumaier, Proposition 4.3.2][Neumaier1990]**: `Γ(a, b, x) = ∅` iff `a x ∩ b = ∅`. -/
theorem gaussSeidelHull_eq_bot_iff :
    gaussSeidelHull a b x = ⊥ ↔ ((mul a x : _root_.Interval ℝ) ⊓ b : _root_.Interval ℝ) = ⊥ := by
  rw [gaussSeidelHull_eq_bot_iff_truncSolutionSet, interval_eq_bot_iff, Interval.coe_inf,
    Interval.coe_coe, Interval.coe_coe, coe_mul, Set.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h _ ⟨⟨α, hα, ξ, hξ, rfl⟩, hb⟩
    exact h ξ ⟨hξ, α, hα, hb⟩
  · rintro h ξ ⟨hξ, α, hα, hb⟩
    exact h _ ⟨⟨α, hα, ξ, hξ, rfl⟩, hb⟩

/-- **(13) of [Neumaier, Proposition 4.3.2][Neumaier1990]**: if `a ⊆ a'`, `b ⊆ b'` and
`x = Γ(a', b', x')`, then `Γ(a, b, x) = Γ(a, b, x')`. -/
theorem gaussSeidelHull_eq_of_eq (ha : a ≤ a') (hb : b ≤ b')
    (h : gaussSeidelHull a' b' x' = x) : gaussSeidelHull a b x = gaussSeidelHull a b x' := by
  have hxx' : x ≤ x' := by
    have := gaussSeidelHull_le (a := a') (b := b') (x := x')
    rw [h] at this
    exact WithBot.coe_le_coe.1 this
  rw [gaussSeidelHull, gaussSeidelHull]
  congr 1
  ext ξ
  refine ⟨fun ⟨hξ, hrest⟩ ↦ ⟨IntervalArith.mem_of_le_of_mem hxx' hξ, hrest⟩,
    fun ⟨hξ, α, hα, hβ⟩ ↦ ⟨?_, α, hα, hβ⟩⟩
  have := mem_gaussSeidelHull hξ (IntervalArith.mem_of_le_of_mem ha hα)
    (IntervalArith.mem_of_le_of_mem hb hβ)
  rwa [h, mem_interval_coe] at this

/-- **(14) of [Neumaier, Proposition 4.3.2][Neumaier1990]**, for `a ⊆ a' + a''` (Neumaier:
`a = a' + a''`): `Γ(a, b, x) ⊆ Γ(a', b - a'' x, x)`. -/
theorem gaussSeidelHull_le_sub (h : a ≤ a' + a'') :
    gaussSeidelHull a b x ≤ gaussSeidelHull a' (b - mul a'' x) x :=
  intervalHull_mono bddBelow_truncSolutionSet bddAbove_truncSolutionSet
    fun ξ ⟨hξ, α, hα, hβ⟩ ↦ by
      have hα' := IntervalArith.mem_of_le_of_mem h hα
      rw [← SetLike.mem_coe, coe_add] at hα'
      obtain ⟨α', hα'1, α'', hα'', rfl⟩ := Set.mem_add.1 hα'
      refine ⟨hξ, α', hα'1, ?_⟩
      have := NonemptyInterval.sub_mem_sub _ _ hβ (mul_mem_mul hα'' hξ)
      rwa [add_mul, add_sub_cancel_right] at this

/-- **[Neumaier, Lemma 4.5.10][Neumaier1990]**, for `a ⊆ a' + a''` (Neumaier: `a = a' + a''`): if
`0 ∉ a, a'` and `x ⊆ b / a`, then `x ⊆ (b - a'' x) / a'`. -/
theorem le_div_sub_mul (ha : (0 : ℝ) ∉ a) (ha' : (0 : ℝ) ∉ a') (hx : x ≤ div b a)
    (h : a ≤ a' + a'') : x ≤ div (b - mul a'' x) a' := by
  have h1 : gaussSeidelHull a b x = x := by
    rw [gaussSeidelHull_of_zero_notMem ha, inf_eq_left.2 (WithBot.coe_le_coe.2 hx)]
  have h2 := h1 ▸ gaussSeidelHull_le_sub (b := b) (x := x) h
  rw [gaussSeidelHull_of_zero_notMem ha'] at h2
  exact WithBot.coe_le_coe.1 (h2.trans inf_le_right)

end Scalar

/-! ### The Gauss–Seidel operator for interval matrices -/

section Vector

variable {ι : Type*}

/-- A point of an element of `Interval ℝ` lies in a nonempty interval it equals. -/
theorem exists_eq_coe_of_mem {I : _root_.Interval ℝ} {t : ℝ} (h : t ∈ I) :
    ∃ Z : NonemptyInterval ℝ, I = Z ∧ t ∈ Z := by
  induction I using Interval.recBotCoe with
  | bot => exact absurd h notMem_interval_bot
  | coe J => exact ⟨J, rfl, mem_interval_coe.1 h⟩

/-- A point of a finite sum of interval products is a sum of products of points. -/
theorem exists_eq_sum_mul_of_mem [DecidableEq ι] {s : Finset ι} {F G : ι → NonemptyInterval ℝ}
    {y : ℝ} (h : y ∈ ∑ k ∈ s, mul (F k) (G k)) :
    ∃ f g : ι → ℝ, (∀ k, f k ∈ F k ∧ g k ∈ G k) ∧ y = ∑ k ∈ s, f k * g k := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_sum_of_mem_sum h
  have : ∀ k, ∃ f ∈ F k, ∃ g ∈ G k, k ∈ s → f * g = p k := fun k ↦ by
    by_cases hk : k ∈ s
    · have := hp k hk
      rw [← SetLike.mem_coe, coe_mul] at this
      obtain ⟨f, hf, g, hg, hfg⟩ := this
      exact ⟨f, hf, g, hg, fun _ ↦ hfg⟩
    · exact ⟨_, fst_mem _, _, fst_mem _, fun h ↦ absurd h hk⟩
  choose f hf g hg hfg using this
  exact ⟨f, g, fun k ↦ ⟨hf k, hg k⟩, Finset.sum_congr rfl fun k hk ↦ (hfg k hk).symm⟩

/-- **Subtraction is exact**: a point of `X - Y` is a difference of points of `X` and `Y`. -/
theorem exists_eq_sub_of_mem_sub {X Y : NonemptyInterval ℝ} {y : ℝ} (h : y ∈ X - Y) :
    ∃ x ∈ X, ∃ z ∈ Y, y = x - z := by
  rw [NonemptyInterval.mem_def, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub] at h
  refine ⟨y + max Y.fst (X.fst - y), ⟨?_, ?_⟩, max Y.fst (X.fst - y), ⟨le_max_left _ _, ?_⟩,
    by ring⟩
  · linarith [le_max_right Y.fst (X.fst - y)]
  · rcases max_cases Y.fst (X.fst - y) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;>
      linarith [X.fst_le_snd]
  · exact max_le Y.fst_le_snd (by linarith)

variable [Fintype ι] [DecidableEq ι] {A A' A'' : Matrix ι ι (NonemptyInterval ℝ)}
  {b b' : ι → NonemptyInterval ℝ} {X X' Y Y' Z Z' : ι → NonemptyInterval ℝ} {l : List ι}

/-- The right-hand side `bᵢ - ∑_{k ≠ i} Aᵢₖ Xₖ` of the `i`-th equation solved for `xᵢ`. -/
noncomputable def rowRhs (A : Matrix ι ι (NonemptyInterval ℝ)) (b X : ι → NonemptyInterval ℝ)
    (i : ι) : NonemptyInterval ℝ :=
  b i - ∑ k ∈ Finset.univ.erase i, mul (A i k) (X k)

/-- `rowRhs` is inclusion isotone. -/
theorem rowRhs_mono (hA : ∀ i k, A' i k ≤ A i k) (hb : b' ≤ b) (hX : X' ≤ X) (i : ι) :
    rowRhs A' b' X' i ≤ rowRhs A b X i :=
  sub_mono (hb i) (sum_mono fun k _ ↦ mul_mono (hA i k) (hX k))

/-- The inclusion property of `rowRhs`. -/
theorem sub_sum_mem_rowRhs (i : ι) {B : ι → ℝ} (hB : ∀ k, B k ∈ A i k) {β : ℝ} (hβ : β ∈ b i)
    {x : ι → ℝ} (hx : ∀ k, x k ∈ X k) :
    β - ∑ k ∈ Finset.univ.erase i, B k * x k ∈ rowRhs A b X i :=
  NonemptyInterval.sub_mem_sub _ _ hβ (sum_mem_sum fun k _ ↦ mul_mem_mul (hB k) (hx k))

/-- A point of `rowRhs A b X i` is `β - ∑_{k ≠ i} Bₖ xₖ` with `β ∈ bᵢ`, `Bₖ ∈ Aᵢₖ`, `xₖ ∈ Xₖ`:
every interval occurs once, so the interval expression is the range. -/
theorem exists_eq_of_mem_rowRhs {i : ι} {y : ℝ} (h : y ∈ rowRhs A b X i) :
    ∃ β ∈ b i, ∃ B x : ι → ℝ, (∀ k, B k ∈ A i k ∧ x k ∈ X k) ∧
      y = β - ∑ k ∈ Finset.univ.erase i, B k * x k := by
  obtain ⟨β, hβ, s, hs, rfl⟩ := exists_eq_sub_of_mem_sub h
  obtain ⟨B, x, hBx, rfl⟩ := exists_eq_sum_mul_of_mem hs
  exact ⟨β, hβ, B, x, hBx, rfl⟩

/-- One row of **Neumaier's Gauss–Seidel operator** ([Neumaier, Section 4.3][Neumaier1990], (15)
there): the side `Xᵢ` is replaced by `Γ(Aᵢᵢ, bᵢ - ∑_{k ≠ i} Aᵢₖ Xₖ, Xᵢ)`, with the current
sides `Xₖ`; the result is `none` if this is empty. -/
noncomputable def gaussSeidelRow (A : Matrix ι ι (NonemptyInterval ℝ))
    (b X : ι → NonemptyInterval ℝ) (i : ι) : Option (ι → NonemptyInterval ℝ) :=
  Option.map (update X i) (gaussSeidelHull (A i i) (rowRhs A b X i) (X i))

/-- **Neumaier's Gauss–Seidel operator** `Γ(A, b, X)` ([Neumaier, Section 4.3][Neumaier1990], (15)
there), with the rows in the order of the list `l`: each row `i` replaces the side `Xᵢ` by
`Γ(Aᵢᵢ, bᵢ - ∑_{k ≠ i} Aᵢₖ Xₖ, Xᵢ)` with the current sides; `none` if some side becomes empty.
Neumaier's natural order is `l = [1, …, n]`, for `Fin n` the list `List.finRange n`. -/
noncomputable def gaussSeidelOp (A : Matrix ι ι (NonemptyInterval ℝ))
    (b : ι → NonemptyInterval ℝ) (l : List ι) (X : ι → NonemptyInterval ℝ) :
    Option (ι → NonemptyInterval ℝ) :=
  l.foldlM (gaussSeidelRow A b) X

/-- The operator through no rows. -/
@[simp]
theorem gaussSeidelOp_nil : gaussSeidelOp A b [] X = some X := rfl

/-- The operator through `i :: l`: the row `i`, then the operator through `l`. -/
theorem gaussSeidelOp_cons (i : ι) :
    gaussSeidelOp A b (i :: l) X = (gaussSeidelRow A b X i).bind (gaussSeidelOp A b l) :=
  rfl

/-- A row step gives `some Y` iff the scalar operator is a nonempty interval `Z` and
`Y = update X i Z`. -/
theorem gaussSeidelRow_eq_some_iff {i : ι} :
    gaussSeidelRow A b X i = some Y ↔ ∃ Z : NonemptyInterval ℝ,
      gaussSeidelHull (A i i) (rowRhs A b X i) (X i) = Z ∧ Y = update X i Z := by
  unfold gaussSeidelRow
  constructor
  · intro h
    obtain ⟨Z, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨Z, h1, h2.symm⟩
  · rintro ⟨Z, h1, rfl⟩
    exact Option.map_eq_some_iff.2 ⟨Z, h1, rfl⟩

/-- A row step shrinks the box. -/
theorem gaussSeidelRow_le {i : ι} (h : gaussSeidelRow A b X i = some Y) : Y ≤ X := by
  obtain ⟨Z, hZ, rfl⟩ := gaussSeidelRow_eq_some_iff.1 h
  intro k
  rcases eq_or_ne k i with rfl | hk
  · have := gaussSeidelHull_le (a := A k k) (b := rowRhs A b X k) (x := X k)
    rw [hZ] at this
    simpa using WithBot.coe_le_coe.1 this
  · rw [update_of_ne hk]

/-- **`Γ(A, b, X) ⊆ X`** ([Neumaier, Proposition 4.3.4][Neumaier1990], (16) there). -/
theorem gaussSeidelOp_le (h : gaussSeidelOp A b l X = some Y) : Y ≤ X := by
  induction l generalizing X with
  | nil => cases h; exact le_rfl
  | cons i l ih =>
    obtain ⟨W, hW, hrest⟩ := Option.bind_eq_some_iff.1 h
    exact (ih hrest).trans (gaussSeidelRow_le hW)

/-- A row step changes only the side of its row. -/
theorem gaussSeidelRow_apply_of_ne {i k : ι} (h : gaussSeidelRow A b X i = some Y) (hk : k ≠ i) :
    Y k = X k := by
  obtain ⟨Z, -, rfl⟩ := gaussSeidelRow_eq_some_iff.1 h
  exact update_of_ne hk _ _

/-- **`Σ(A, b) ∩ X ⊆ Γ(A, b, X)`** ([Neumaier, Proposition 4.3.4][Neumaier1990], (16) there): every
solution `x ∈ X` of `B x = c` with `B ∈ A`, `c ∈ b` lies in the result, for every order `l` of
the rows; in particular the result is not empty. -/
theorem exists_gaussSeidelOp_eq_some_of_mem_solutionSet {x : ι → ℝ}
    (hx : x ∈ solutionSet A b) (l : List ι) (hxX : x ∈ box X) :
    ∃ Y, gaussSeidelOp A b l X = some Y ∧ x ∈ box Y := by
  obtain ⟨B, hB, hBx⟩ := hx
  induction l generalizing X with
  | nil => exact ⟨X, rfl, hxX⟩
  | cons i l ih =>
    have hrow : B i i * x i ∈ rowRhs A b X i := by
      have h := sub_sum_mem_rowRhs (A := A) (b := b) (X := X) i (fun k ↦ hB i k)
        (mem_box.1 hBx i) (mem_box.1 hxX)
      rwa [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        add_sub_cancel_right] at h
    obtain ⟨Z, hZ, hxZ⟩ := exists_eq_coe_of_mem (mem_gaussSeidelHull (mem_box.1 hxX i) (hB i i)
      hrow)
    obtain ⟨Y, hY, hxY⟩ := ih (X := update X i Z) (mem_box.2 fun k ↦ by
      rcases eq_or_ne k i with rfl | hk
      · simpa using hxZ
      · rw [update_of_ne hk]; exact mem_box.1 hxX k)
    exact ⟨Y, by rw [gaussSeidelOp_cons, gaussSeidelRow_eq_some_iff.2 ⟨Z, hZ, rfl⟩,
      Option.bind_some, hY], hxY⟩

/-- **Inclusion isotonicity** ([Neumaier, Proposition 4.3.4][Neumaier1990], (19) there): for
`A' ⊆ A`, `b' ⊆ b`, `X' ⊆ X`, if `Γ(A', b', X')` is not empty then neither is `Γ(A, b, X)`, and
it contains it. -/
theorem gaussSeidelOp_mono (hA : ∀ i k, A' i k ≤ A i k) (hb : b' ≤ b) (hX : X' ≤ X)
    (h : gaussSeidelOp A' b' l X' = some Y') :
    ∃ Y, gaussSeidelOp A b l X = some Y ∧ Y' ≤ Y := by
  induction l generalizing X X' with
  | nil => cases h; exact ⟨X, rfl, hX⟩
  | cons i l ih =>
    obtain ⟨W', hW', hrest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨Z', hZ', rfl⟩ := gaussSeidelRow_eq_some_iff.1 hW'
    have hle := gaussSeidelHull_mono (hA i i) (rowRhs_mono hA hb hX i) (hX i)
    rw [hZ'] at hle
    obtain ⟨Z, hZ, hZZ'⟩ : ∃ Z : NonemptyInterval ℝ,
        gaussSeidelHull (A i i) (rowRhs A b X i) (X i) = Z ∧ Z' ≤ Z := by
      obtain ⟨Z, hZ, -⟩ := exists_eq_coe_of_mem
        ((Interval.coe_subset_coe.2 hle) (by simpa using fst_mem Z'))
      rw [hZ] at hle
      exact ⟨Z, hZ, WithBot.coe_le_coe.1 hle⟩
    obtain ⟨Y, hY, hYY⟩ := ih (X := update X i Z) (fun k ↦ by
      rcases eq_or_ne k i with rfl | hk
      · simpa using hZZ'
      · rw [update_of_ne hk, update_of_ne hk]; exact hX k) hrest
    exact ⟨Y, by rw [gaussSeidelOp_cons, gaussSeidelRow_eq_some_iff.2 ⟨Z, hZ, rfl⟩,
      Option.bind_some, hY], hYY⟩

/-- If an interval `I` contains a nonempty interval `V`, it is a nonempty interval. -/
theorem exists_eq_coe_of_coe_le {I : _root_.Interval ℝ} {V : NonemptyInterval ℝ}
    (h : (V : _root_.Interval ℝ) ≤ I) : ∃ V' : NonemptyInterval ℝ, I = V' ∧ V ≤ V' := by
  obtain ⟨V', hV', -⟩ := exists_eq_coe_of_mem ((Interval.coe_subset_coe.2 h)
    (by rw [SetLike.mem_coe, mem_interval_coe]; exact fst_mem V))
  rw [hV'] at h
  exact ⟨V', hV', WithBot.coe_le_coe.1 h⟩

omit [Fintype ι] in
/-- Updating two ordered boxes at the same row with ordered sides keeps them ordered. -/
theorem update_le_update {i : ι} {v v' : NonemptyInterval ℝ} (h : Z ≤ Z') (hv : v ≤ v') :
    update Z i v ≤ update Z' i v' := fun k ↦ by
  rcases eq_or_ne k i with rfl | hk
  · simpa using hv
  · rw [update_of_ne hk, update_of_ne hk]; exact h k

/-- If the sweep through `l` succeeds, every row `i ∈ l` was processed from some state
`Z ⊆ X` with a nonempty result. -/
theorem exists_le_gaussSeidelRow_ne_none {i : ι} (hi : i ∈ l)
    (h : gaussSeidelOp A b l X = some Y) : ∃ Z ≤ X, gaussSeidelRow A b Z i ≠ none := by
  induction l generalizing X with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨W, hW, hrest⟩ := Option.bind_eq_some_iff.1 h
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨X, le_rfl, by rw [hW]; exact Option.some_ne_none W⟩
    · obtain ⟨Z, hZ, hZi⟩ := ih hi hrest
      exact ⟨Z, hZ.trans (gaussSeidelRow_le hW), hZi⟩

/-- **(18) of [Neumaier, Proposition 4.3.4][Neumaier1990]**: if `(A X)ᵢ ∩ bᵢ = ∅` for a row `i`
of the sweep, then `Γ(A, b, X) = ∅`. -/
theorem gaussSeidelOp_eq_none_of_inf_eq_bot {i : ι} (hi : i ∈ l)
    (h : ((mulVec A X i : _root_.Interval ℝ) ⊓ (b i : _root_.Interval ℝ)) = ⊥) :
    gaussSeidelOp A b l X = none := by
  by_contra hne
  obtain ⟨Y, hY⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨Z, hZX, hZ⟩ := exists_le_gaussSeidelRow_ne_none hi hY
  have hΓ : gaussSeidelHull (A i i) (rowRhs A b Z i) (Z i) ≠ ⊥ := fun h0 ↦ hZ (by
    rw [gaussSeidelRow, h0]; rfl)
  rw [Ne, gaussSeidelHull_eq_bot_iff_truncSolutionSet, ← Ne, Set.ne_empty_iff_nonempty] at hΓ
  obtain ⟨ξ, hξ, α, hα, hrow⟩ := hΓ
  obtain ⟨β, hβ, B, x, hBx, hβeq⟩ := exists_eq_of_mem_rowRhs hrow
  have hmem : β ∈ mulVec A X i := by
    have e : β = α * ξ + ∑ k ∈ Finset.univ.erase i, B k * x k := by linarith
    rw [e, mulVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact add_mem_add (mul_mem_mul hα (IntervalArith.mem_of_le_of_mem (hZX i) hξ))
      (sum_mem_sum fun k _ ↦ mul_mem_mul (hBx k).1
        (IntervalArith.mem_of_le_of_mem (hZX k) (hBx k).2))
  have : β ∈ ((((mulVec A X i : _root_.Interval ℝ) ⊓ (b i : _root_.Interval ℝ) :
      _root_.Interval ℝ)) : Set ℝ) := by
    rw [Interval.coe_inf, Interval.coe_coe, Interval.coe_coe]
    exact ⟨hmem, hβ⟩
  rw [h, Interval.coe_bot] at this
  exact this

/-- The row inclusion behind (20) of [Neumaier, Proposition 4.3.4][Neumaier1990]: for
`A ⊆ A' + A''` and states `Z ⊆ Z' ⊆ X`, the new side of row `i` for `(A, b)` from `Z` lies in
that for `(A', b - A'' X)` from `Z'`. -/
theorem gaussSeidelHull_rowRhs_le_splitting (hA : ∀ i k, A i k ≤ A' i k + A'' i k)
    (hZ : Z ≤ Z') (hZ' : Z' ≤ X) (i : ι) :
    gaussSeidelHull (A i i) (rowRhs A b Z i) (Z i) ≤
      gaussSeidelHull (A' i i) (rowRhs A' (b - mulVec A'' X) Z' i) (Z' i) := by
  refine intervalHull_mono bddBelow_truncSolutionSet bddAbove_truncSolutionSet ?_
  rintro ξ ⟨hξ, α, hα, hrow⟩
  obtain ⟨β, hβ, B, z, hBz, heq⟩ := exists_eq_of_mem_rowRhs hrow
  have hsplit : ∀ j k, ∀ t ∈ A j k, ∃ p ∈ A' j k, ∃ q ∈ A'' j k, t = p + q := fun j k t ht ↦ by
    have := IntervalArith.mem_of_le_of_mem (hA j k) ht
    rw [← SetLike.mem_coe, coe_add] at this
    obtain ⟨p, hp, q, hq, he⟩ := Set.mem_add.1 this
    exact ⟨p, hp, q, hq, he.symm⟩
  choose p hp q hq hpq using fun k ↦ hsplit i k (B k) (hBz k).1
  obtain ⟨α', hα', α'', hα'', rfl⟩ := hsplit i i α hα
  refine ⟨IntervalArith.mem_of_le_of_mem (hZ i) hξ, α', hα', ?_⟩
  have key : α' * ξ = (β - (α'' * ξ + ∑ k ∈ Finset.univ.erase i, q k * z k)) -
      ∑ k ∈ Finset.univ.erase i, p k * z k := by
    have e : ∑ k ∈ Finset.univ.erase i, B k * z k = ∑ k ∈ Finset.univ.erase i, p k * z k +
        ∑ k ∈ Finset.univ.erase i, q k * z k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hpq k, add_mul]
    rw [e, add_mul] at heq
    linarith
  rw [key]
  refine NonemptyInterval.sub_mem_sub _ _ (NonemptyInterval.sub_mem_sub _ _ hβ ?_)
    (sum_mem_sum fun k _ ↦ mul_mem_mul (hp k) (IntervalArith.mem_of_le_of_mem (hZ k) (hBz k).2))
  rw [mulVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact add_mem_add (mul_mem_mul hα'' (IntervalArith.mem_of_le_of_mem (hZ.trans hZ' i) hξ))
    (sum_mem_sum fun k _ ↦ mul_mem_mul (hq k)
      (IntervalArith.mem_of_le_of_mem ((hZ.trans hZ') k) (hBz k).2))

/-- **Splittings** ([Neumaier, Proposition 4.3.4][Neumaier1990], (20) there, for `A ⊆ A' + A''`;
Neumaier: `A = A' + A''`): `Γ(A, b, X) ⊆ Γ(A', b - A'' X, X)`, in the sense that if the left side
is not empty, neither is the right side, and it contains the left side. -/
theorem gaussSeidelOp_le_splitting (hA : ∀ i k, A i k ≤ A' i k + A'' i k)
    (h : gaussSeidelOp A b l X = some Y) :
    ∃ Y', gaussSeidelOp A' (b - mulVec A'' X) l X = some Y' ∧ Y ≤ Y' := by
  suffices H : ∀ (l : List ι) (Z Z' Y : ι → NonemptyInterval ℝ), Z ≤ Z' → Z' ≤ X →
      gaussSeidelOp A b l Z = some Y →
        ∃ Y', gaussSeidelOp A' (b - mulVec A'' X) l Z' = some Y' ∧ Y ≤ Y' from
    H l X X Y le_rfl le_rfl h
  intro l
  induction l with
  | nil =>
    intro Z Z' Y hZ _ h
    cases h
    exact ⟨Z', rfl, hZ⟩
  | cons i l ih =>
    intro Z Z' Y hZ hZ' h
    obtain ⟨W, hW, hrest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨V, hV, rfl⟩ := gaussSeidelRow_eq_some_iff.1 hW
    have hle := gaussSeidelHull_rowRhs_le_splitting (b := b) hA hZ hZ' i
    rw [hV] at hle
    obtain ⟨V', hV', hVV'⟩ := exists_eq_coe_of_coe_le hle
    have hV'Z : V' ≤ Z' i := by
      have := gaussSeidelHull_le (a := A' i i) (b := rowRhs A' (b - mulVec A'' X) Z' i)
        (x := Z' i)
      rw [hV'] at this
      exact WithBot.coe_le_coe.1 this
    have hZ'' : update Z' i V' ≤ X := fun k ↦ by
      rcases eq_or_ne k i with rfl | hk
      · simpa using hV'Z.trans (hZ' k)
      · rw [update_of_ne hk]; exact hZ' k
    obtain ⟨Y', hY', hYY'⟩ := ih _ _ Y (update_le_update hZ hVV') hZ'' hrest
    exact ⟨Y', by rw [gaussSeidelOp_cons, gaussSeidelRow_eq_some_iff.2 ⟨V', hV', rfl⟩,
      Option.bind_some, hY'], hYY'⟩

/-- The right-hand side of a row of the identity matrix is `bᵢ`. -/
theorem rowRhs_one (b X : ι → NonemptyInterval ℝ) (i : ι) : rowRhs 1 b X i = b i := by
  have : ∑ k ∈ Finset.univ.erase i, mul ((1 : Matrix ι ι (NonemptyInterval ℝ)) i k) (X k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Matrix.one_apply_ne' (Finset.ne_of_mem_erase hk), mul_zero_left]
  rw [rowRhs, this]
  exact NonemptyInterval.ext (Prod.ext (sub_zero _) (sub_zero _))

omit [Fintype ι] in
/-- The real identity matrix lies in the interval identity matrix. -/
theorem one_mem_matrixBox_one :
    (1 : Matrix ι ι ℝ) ∈ matrixBox (1 : Matrix ι ι (NonemptyInterval ℝ)) :=
  fun j k ↦ by
    rcases eq_or_ne j k with rfl | hjk
    · rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; exact ⟨le_rfl, le_rfl⟩
    · rw [Matrix.one_apply_ne hjk, Matrix.one_apply_ne hjk]; exact ⟨le_rfl, le_rfl⟩

/-- For the identity matrix, the sweep replaces each side `Xᵢ` of a row `i ∈ l` by a subset of
`bᵢ ∩ Xᵢ`. -/
theorem gaussSeidelOp_one_le (h : gaussSeidelOp 1 b l X = some Y) {i : ι} (hi : i ∈ l) :
    Y i ≤ b i := by
  induction l generalizing X with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨W, hW, hrest⟩ := Option.bind_eq_some_iff.1 h
    rcases List.mem_cons.1 hi with rfl | hi
    · refine (gaussSeidelOp_le hrest i).trans ?_
      obtain ⟨V, hV, rfl⟩ := gaussSeidelRow_eq_some_iff.1 hW
      rw [Matrix.one_apply_eq, rowRhs_one, gaussSeidelHull_one] at hV
      have : (V : _root_.Interval ℝ) ≤ b i := hV ▸ inf_le_left
      simpa using WithBot.coe_le_coe.1 this
    · exact ih hrest hi

/-- **(17) of [Neumaier, Proposition 4.3.4][Neumaier1990]**: `Γ(I, b, X) = b ∩ X` for a sweep
through all rows, side by side. -/
theorem gaussSeidelOp_one_apply (hl : ∀ i, i ∈ l) (h : gaussSeidelOp 1 b l X = some Y) (i : ι) :
    (Y i : _root_.Interval ℝ) = (b i : _root_.Interval ℝ) ⊓ X i := by
  have hYX := gaussSeidelOp_le h
  have hYb := fun k ↦ gaussSeidelOp_one_le h (hl k)
  refine le_antisymm (le_inf (WithBot.coe_le_coe.2 (hYb i)) (WithBot.coe_le_coe.2 (hYX i))) ?_
  rw [← Interval.coe_subset_coe]
  intro t ht
  rw [Interval.coe_inf, Interval.coe_coe, Interval.coe_coe] at ht
  let x : ι → ℝ := update (fun k ↦ (Y k).fst) i t
  have hx : ∀ k, x k ∈ b k ∧ x k ∈ X k := fun k ↦ by
    rcases eq_or_ne k i with rfl | hk
    · simpa [x] using ht
    · simp only [x, update_of_ne hk]
      exact ⟨IntervalArith.mem_of_le_of_mem (hYb k) (fst_mem _),
        IntervalArith.mem_of_le_of_mem (hYX k) (fst_mem _)⟩
  have hsol : x ∈ solutionSet 1 b := ⟨1, one_mem_matrixBox_one,
    by rw [one_mulVec]; exact mem_box.2 fun k ↦ (hx k).1⟩
  obtain ⟨Y', hY', hxY'⟩ := exists_gaussSeidelOp_eq_some_of_mem_solutionSet hsol l
    (mem_box.2 fun k ↦ (hx k).2)
  rw [h, Option.some_inj] at hY'
  subst hY'
  have := mem_box.1 hxY' i
  simp only [x, update_self] at this
  rw [Interval.coe_coe]
  exact this

/-- **(17) of [Neumaier, Proposition 4.3.4][Neumaier1990]**, emptiness: for a sweep through all
rows, `Γ(I, b, X) = ∅` iff `bᵢ ∩ Xᵢ = ∅` for some `i`. -/
theorem gaussSeidelOp_one_eq_none_iff (hl : ∀ i, i ∈ l) :
    gaussSeidelOp 1 b l X = none ↔
      ∃ i, ((b i : _root_.Interval ℝ) ⊓ (X i : _root_.Interval ℝ)) = ⊥ := by
  constructor
  · intro h
    by_contra hne
    have : ∀ i, ∃ t, t ∈ b i ∧ t ∈ X i := fun i ↦ by
      obtain ⟨t, ht⟩ := Set.ne_empty_iff_nonempty.1
        (fun h0 ↦ not_exists.1 hne i (interval_eq_bot_iff.2 h0))
      rw [Interval.coe_inf, Interval.coe_coe, Interval.coe_coe] at ht
      exact ⟨t, ht⟩
    choose x hxb hxX using this
    have hsol : x ∈ solutionSet 1 b := ⟨1, one_mem_matrixBox_one,
      by rw [one_mulVec]; exact mem_box.2 hxb⟩
    obtain ⟨Y, hY, -⟩ := exists_gaussSeidelOp_eq_some_of_mem_solutionSet hsol l (mem_box.2 hxX)
    rw [h] at hY
    cases hY
  · rintro ⟨i, hi⟩
    by_contra hne
    obtain ⟨Y, hY⟩ := Option.ne_none_iff_exists'.1 hne
    have := gaussSeidelOp_one_apply hl hY i
    rw [hi] at this
    exact WithBot.coe_ne_bot this

/-! ### Gauss–Seidel iteration, splittings and Krawczyk's iteration -/

/-- The **interval Gauss–Seidel iteration** `x⁰ = x`, `xˡ⁺¹ = Γ(A, b, xˡ)`
([Neumaier, Section 4.3][Neumaier1990], (23) there; with a preconditioned matrix `C A` and
right-hand side `C b` it is the preconditioned iteration (24)), `none` once an iterate is empty. -/
noncomputable def gaussSeidelIter (A : Matrix ι ι (NonemptyInterval ℝ))
    (b : ι → NonemptyInterval ℝ) (l : List ι) (x : ι → NonemptyInterval ℝ) :
    ℕ → Option (ι → NonemptyInterval ℝ)
  | 0 => some x
  | k + 1 => (gaussSeidelIter A b l x k).bind (gaussSeidelOp A b l)

/-- The iteration `z⁰ = x`, `zˡ⁺¹ = Γ(A₀, c - E zˡ, zˡ)` of a **splitting** `C A = A₀ + E`
([Neumaier, Section 4.3][Neumaier1990], (27) there, with `c = C b`). -/
noncomputable def splittingIter (A₀ E : Matrix ι ι (NonemptyInterval ℝ))
    (c : ι → NonemptyInterval ℝ) (l : List ι) (x : ι → NonemptyInterval ℝ) :
    ℕ → Option (ι → NonemptyInterval ℝ)
  | 0 => some x
  | k + 1 => (splittingIter A₀ E c l x k).bind fun z ↦ gaussSeidelOp A₀ (c - mulVec E z) l z

/-- **Splittings do not improve Gauss–Seidel iteration** ([Neumaier, Theorem 4.3.5][Neumaier1990]):
for `M ⊆ A₀ + E` (Neumaier: `C A = A₀ + E` with `M = C A`), every nonempty Gauss–Seidel iterate
`xᵏ` of `(M, c)` lies in the iterate `zᵏ` of the splitting iteration (27), which is then
nonempty. -/
theorem gaussSeidelIter_le_splittingIter {M A₀ E : Matrix ι ι (NonemptyInterval ℝ)}
    {c x : ι → NonemptyInterval ℝ} (hM : ∀ i k, M i k ≤ A₀ i k + E i k) :
    ∀ {k : ℕ} {y : ι → NonemptyInterval ℝ}, gaussSeidelIter M c l x k = some y →
      ∃ z, splittingIter A₀ E c l x k = some z ∧ y ≤ z
  | 0, y, h => by cases h; exact ⟨x, rfl, le_rfl⟩
  | k + 1, y, h => by
    obtain ⟨y', hy', hy⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, hyz⟩ := gaussSeidelIter_le_splittingIter hM hy'
    obtain ⟨w, hw, hyw⟩ := gaussSeidelOp_mono (fun _ _ ↦ le_rfl) le_rfl hyz hy
    obtain ⟨w', hw', hww'⟩ := gaussSeidelOp_le_splitting hM hw
    exact ⟨w', by rw [splittingIter, hz, Option.bind_some, hw'], hyw.trans hww'⟩

/-- Every interval `X` lies in `P + (X - P)`. -/
theorem le_add_sub (X P : NonemptyInterval ℝ) : X ≤ P + (X - P) :=
  le_of_forall_mem fun x hx ↦ by
    have := add_mem_add (fst_mem P) (NonemptyInterval.sub_mem_sub _ _ hx (fst_mem P))
    rwa [add_sub_cancel] at this

/-- **Gauss–Seidel iteration is at least as good as Krawczyk's iteration**
([Neumaier, Theorem 4.3.5][Neumaier1990], the case `A₀ = I`, `E = C A - I`): every nonempty iterate
of the preconditioned Gauss–Seidel iteration (24) through all rows lies in the corresponding
iterate (26) of Krawczyk's iteration `ConvexAnalysis.IntervalArith.krawczykIter`, whose step
`(C b - (C A - I) z) ∩ z` is (26) as long as the intersection is not empty. -/
theorem gaussSeidelIter_le_krawczykIter (C : Matrix ι ι ℝ) (A : Matrix ι ι (NonemptyInterval ℝ))
    (b x : ι → NonemptyInterval ℝ) (hl : ∀ i, i ∈ l) :
    ∀ {k : ℕ} {y : ι → NonemptyInterval ℝ},
      gaussSeidelIter (matMul (C.map .pure) A) (mulVec (C.map .pure) b) l x k = some y →
        y ≤ krawczykIter C A b x k
  | 0, y, h => by cases h; exact le_rfl
  | k + 1, y, h => by
    obtain ⟨y', hy', hy⟩ := Option.bind_eq_some_iff.1 h
    have hyK := gaussSeidelIter_le_krawczykIter C A b x hl hy'
    obtain ⟨w, hw, hyw⟩ := gaussSeidelOp_mono (fun _ _ ↦ le_rfl) le_rfl hyK hy
    obtain ⟨w', hw', hww'⟩ := gaussSeidelOp_le_splitting (A' := 1)
      (A'' := matMul (C.map .pure) A - 1) (fun i k ↦ le_add_sub _ _) hw
    rw [krawczykIter_succ]
    intro i
    exact (hyw.trans hww' i).trans (le_inter (gaussSeidelOp_one_le hw' (hl i))
      (gaussSeidelOp_le hw' i))

/-! ### H-matrices and Gauss–Seidel iteration -/

/-- A point `z` lies in `X (-|r|, |r|)` iff `|z| ≤ |X| |r|`. -/
theorem mem_mul_symmInterval_iff {X : NonemptyInterval ℝ} {r z : ℝ} :
    z ∈ mul X (symmInterval r) ↔ |z| ≤ mag X * |r| := by
  constructor
  · intro h
    rw [← SetLike.mem_coe, coe_mul] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [abs_mul]
    exact mul_le_mul (abs_le_mag hp) (mem_symmInterval.1 hq) (abs_nonneg _) (mag_nonneg _)
  · intro h
    obtain ⟨p, hp, hpm⟩ := exists_mem_abs_eq_mag X
    rcases eq_or_ne p 0 with hp0 | hp0
    · rw [← hpm, hp0, abs_zero, zero_mul, abs_nonpos_iff] at h
      rw [h, ← zero_mul (0 : ℝ)]
      exact mul_mem_mul (hp0 ▸ hp) (mem_symmInterval.2 (by simp))
    · have hq : z / p ∈ symmInterval r := mem_symmInterval.2 (by
        rw [abs_div, div_le_iff₀ (abs_pos.2 hp0), hpm, mul_comm]; exact h)
      have := mul_mem_mul hp hq
      rwa [mul_div_cancel₀ _ hp0] at this

/-- `X (-|r|, |r|) = (-|X| |r|, |X| |r|)`. -/
theorem mul_symmInterval (X : NonemptyInterval ℝ) (r : ℝ) :
    mul X (symmInterval r) = symmInterval (mag X * |r|) :=
  SetLike.ext fun z ↦ by
    rw [mem_mul_symmInterval_iff, mem_symmInterval,
      abs_of_nonneg (mul_nonneg (mag_nonneg X) (abs_nonneg r))]

omit [Fintype ι] [DecidableEq ι] in
/-- A sum of symmetric intervals is symmetric. -/
theorem sum_symmInterval (s : Finset ι) (r : ι → ℝ) :
    ∑ k ∈ s, symmInterval (r k) = symmInterval (∑ k ∈ s, |r k|) := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_)
  · rw [fst_sum]
    simp only [symmInterval, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg (r k)),
      Finset.sum_neg_distrib]
  · rw [snd_sum]
    simp only [symmInterval, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg (r k))]

/-- `X - (-|r|, |r|)` for `X` symmetric. -/
theorem symmInterval_sub_symmInterval (r s : ℝ) :
    symmInterval r - symmInterval s = symmInterval (|r| + |s|) := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
    simp only [symmInterval, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
      abs_of_nonneg (add_nonneg (abs_nonneg r) (abs_nonneg s))] <;> ring

/-- **Large boxes need not be improved** ([Neumaier, Proposition 4.3.7][Neumaier1990]): if `A` is
not an H-matrix, there is `u ≥ 0`, `u ≠ 0`, such that for every `t` the box `t u [-1, 1]` is
fixed by `Γ(A, 0, ·)`, for every order of the rows. -/
theorem exists_gaussSeidelOp_zero_eq_self (h : ¬ IsHMatrix A) :
    ∃ u : ι → ℝ, 0 ≤ u ∧ u ≠ 0 ∧ ∀ (t : ℝ) (l : List ι),
      gaussSeidelOp A 0 l (fun i ↦ symmInterval (t * u i)) =
        some (fun i ↦ symmInterval (t * u i)) := by
  rw [isHMatrix_iff_forall_eq_zero] at h
  push Not at h
  obtain ⟨u, hu, hAu, hu0⟩ := h
  refine ⟨u, hu, hu0, fun t l ↦ ?_⟩
  set X : ι → NonemptyInterval ℝ := fun i ↦ symmInterval (t * u i)
  have hrow : ∀ i, gaussSeidelRow A 0 X i = some X := fun i ↦ by
    have hrhs : rowRhs A 0 X i =
        symmInterval (∑ k ∈ Finset.univ.erase i, abs (mag (A i k) * |t * u k|)) := by
      simp only [rowRhs, X, mul_symmInterval, sum_symmInterval, Pi.zero_apply]
      rw [show (0 : NonemptyInterval ℝ) = symmInterval 0 from
        NonemptyInterval.ext (Prod.ext (by simp [symmInterval]) (by simp [symmInterval])),
        symmInterval_sub_symmInterval, abs_zero, zero_add,
        abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)]
    have hΓ : gaussSeidelHull (A i i) (rowRhs A 0 X i) (X i) = X i := by
      refine le_antisymm gaussSeidelHull_le ?_
      rw [← Interval.coe_subset_coe, Interval.coe_coe]
      intro ξ hξ
      obtain ⟨α, hα, hαm⟩ := exists_mem_abs_eq_mig (A i i)
      refine mem_gaussSeidelHull hξ hα ?_
      rw [hrhs, mem_symmInterval, abs_mul, hαm,
        abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg (mag (A i k) * |t * u k|))]
      have h1 := hAu i
      rw [comparison_mulVec_apply, Pi.zero_apply, sub_nonpos] at h1
      have hξ' : |ξ| ≤ |t| * u i := by
        have := mem_symmInterval.1 hξ
        rwa [abs_mul, abs_of_nonneg (hu i)] at this
      calc mig (A i i) * |ξ| ≤ mig (A i i) * (|t| * u i) :=
            mul_le_mul_of_nonneg_left hξ' (mig_nonneg _)
        _ = |t| * (mig (A i i) * u i) := by ring
        _ ≤ |t| * ∑ k ∈ Finset.univ.erase i, mag (A i k) * u k :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
        _ = ∑ k ∈ Finset.univ.erase i, abs (mag (A i k) * |t * u k|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have e : ∀ m : ℝ, 0 ≤ m → |t| * (m * u k) = abs (m * |t * u k|) := fun m hm ↦ by
              rw [abs_mul, abs_mul, abs_of_nonneg (hu k), abs_of_nonneg hm,
                abs_of_nonneg (mul_nonneg (abs_nonneg t) (hu k))]
              ring
            exact e _ (mag_nonneg _)
    rw [gaussSeidelRow_eq_some_iff]
    exact ⟨X i, hΓ, (update_eq_self i X).symm⟩
  induction l with
  | nil => rfl
  | cons i l ih => rw [gaussSeidelOp_cons, hrow, Option.bind_some, ih]

/-- If the sweep through `l` fixes `X`, every row of `l` fixes `X`. -/
theorem gaussSeidelHull_eq_of_gaussSeidelOp_eq_self (h : gaussSeidelOp A b l X = some X)
    {i : ι} (hi : i ∈ l) : gaussSeidelHull (A i i) (rowRhs A b X i) (X i) = X i := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨W, hW, hrest⟩ := Option.bind_eq_some_iff.1 h
    have hWX : W = X := le_antisymm (gaussSeidelRow_le hW) (gaussSeidelOp_le hrest)
    subst hWX
    rcases List.mem_cons.1 hi with rfl | hi
    · obtain ⟨V, hV, hWV⟩ := gaussSeidelRow_eq_some_iff.1 hW
      have : W i = V := by rw [congrFun hWV i, update_self]
      rw [hV, this]
    · exact ih hrest hi

/-- The mignitude of an interval containing `0` is `0`. -/
theorem mig_eq_zero_of_zero_mem {X : NonemptyInterval ℝ} (h : (0 : ℝ) ∈ X) : mig X = 0 :=
  le_antisymm ((mig_le_abs h).trans_eq abs_zero) (mig_nonneg X)

/-- **Fixed boxes of the Gauss–Seidel operator** ([Neumaier, Proposition 4.3.11][Neumaier1990],
(33) there): if a sweep through all rows fixes `X`, then `⟨A⟩ |X| ≤ |b|`. -/
theorem comparison_mulVec_mag_le (hl : ∀ i, i ∈ l) (h : gaussSeidelOp A b l X = some X) :
    comparison A *ᵥ (fun i ↦ mag (X i)) ≤ fun i ↦ mag (b i) := by
  intro i
  rw [comparison_mulVec_apply]
  by_cases h0 : (0 : ℝ) ∈ A i i
  · rw [mig_eq_zero_of_zero_mem h0, zero_mul, zero_sub]
    exact (neg_nonpos.2 (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mag_nonneg _) (mag_nonneg _))).trans (mag_nonneg _)
  · have hΓ := gaussSeidelHull_eq_of_gaussSeidelOp_eq_self h (hl i)
    have hdiv := le_div_of_le_gaussSeidelHull hΓ.symm.le h0
    have h1 : mag (X i) * mig (A i i) ≤ mag (rowRhs A b X i) :=
      (le_div_iff₀ (mig_pos h0)).1 ((mag_mono hdiv).trans (mag_div_le h0))
    have h2 : mag (rowRhs A b X i) ≤
        mag (b i) + ∑ k ∈ Finset.univ.erase i, mag (A i k) * mag (X k) :=
      (mag_sub_le _ _).trans (add_le_add le_rfl ((mag_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ mag_mul_le _ _)))
    linarith

/-- For an M-matrix `P`, `P x ≤ y` implies `x ≤ P⁻¹ y`. -/
theorem le_inv_mulVec_of_isMMatrix {P : Matrix ι ι ℝ} (hP : ConvexAnalysis.IsMMatrix P)
    {x y : ι → ℝ} (h : P *ᵥ x ≤ y) : x ≤ P⁻¹ *ᵥ y := by
  have := mulVec_le_mulVec_of_nonneg hP.inv_nonneg h
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit),
    one_mulVec] at this

/-- **Fixed boxes for H-matrices** ([Neumaier, Corollary 4.3.12][Neumaier1990]): for an H-matrix
`A`, a box fixed by a sweep through all rows satisfies `|X| ≤ ⟨A⟩⁻¹ |b|`. -/
theorem IsHMatrix.mag_le_of_gaussSeidelOp_eq_self (hA : IsHMatrix A) (hl : ∀ i, i ∈ l)
    (h : gaussSeidelOp A b l X = some X) :
    (fun i ↦ mag (X i)) ≤ (comparison A)⁻¹ *ᵥ fun i ↦ mag (b i) :=
  le_inv_mulVec_of_isMMatrix hA.isMMatrix_comparison (comparison_mulVec_mag_le hl h)

end Vector

/-! ### The fixed point inverse -/

section Excess

/-- The **excess** `max (0, inf Z - inf X, sup X - sup Z)` of `X` over `Z`: the least `d ≥ 0` such
that every point of `X` lies within `d` of `Z`. It vanishes iff `X ⊆ Z`; it serves for the
contraction arguments behind the fixed point inverse. -/
noncomputable def excess (X Z : NonemptyInterval ℝ) : ℝ :=
  max 0 (max (Z.fst - X.fst) (X.snd - Z.snd))

variable {X X' Z Z' : NonemptyInterval ℝ} {d x : ℝ}

/-- The excess is nonnegative. -/
theorem excess_nonneg (X Z : NonemptyInterval ℝ) : 0 ≤ excess X Z := le_max_left _ _

/-- The excess of `X` over `Z` vanishes iff `X ⊆ Z`. -/
theorem excess_eq_zero_iff : excess X Z = 0 ↔ X ≤ Z := by
  rw [excess, NonemptyInterval.le_def, max_eq_left_iff, max_le_iff, sub_nonpos, sub_nonpos]

/-- If every point of `X` lies within `d ≥ 0` of `Z`, the excess of `X` over `Z` is at most `d`. -/
theorem excess_le_of_forall (hd : 0 ≤ d) (h : ∀ x ∈ X, ∃ z ∈ Z, |x - z| ≤ d) :
    excess X Z ≤ d := by
  obtain ⟨z, hz, hxz⟩ := h X.fst (NonemptyInterval.mem_def.2 ⟨le_rfl, X.fst_le_snd⟩)
  obtain ⟨w, hw, hxw⟩ := h X.snd (NonemptyInterval.mem_def.2 ⟨X.fst_le_snd, le_rfl⟩)
  have h1 := (abs_le.1 hxz).1
  have h2 := (abs_le.1 hxw).2
  have h3 := (NonemptyInterval.mem_def.1 hz).1
  have h4 := (NonemptyInterval.mem_def.1 hw).2
  exact max_le hd (max_le (by linarith) (by linarith))

/-- Every point of `X` lies within the excess of `X` over `Z` of a point of `Z`. -/
theorem exists_abs_sub_le_excess (hx : x ∈ X) : ∃ z ∈ Z, |x - z| ≤ excess X Z := by
  have hx' := NonemptyInterval.mem_def.1 hx
  refine ⟨max Z.fst (min x Z.snd), NonemptyInterval.mem_def.2 ⟨le_max_left _ _,
    max_le Z.fst_le_snd (min_le_right _ _)⟩, ?_⟩
  have e1 : Z.fst - X.fst ≤ excess X Z := (le_max_left _ _).trans (le_max_right _ _)
  have e2 : X.snd - Z.snd ≤ excess X Z := (le_max_right _ _).trans (le_max_right _ _)
  have e0 := excess_nonneg X Z
  have := Z.fst_le_snd
  rw [abs_le, max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- The excess grows with `X`. -/
theorem excess_mono_left (h : X ≤ X') : excess X Z ≤ excess X' Z := by
  have := NonemptyInterval.le_def.1 h
  exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))

/-- The excess shrinks as `Z` grows. -/
theorem excess_anti_right (h : Z' ≤ Z) : excess X Z ≤ excess X Z' := by
  have := NonemptyInterval.le_def.1 h
  exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))

/-- A thin interval lies in `X` iff its point does. -/
theorem pure_le_iff_mem : NonemptyInterval.pure x ≤ X ↔ x ∈ X := by
  rw [NonemptyInterval.le_def, NonemptyInterval.mem_def]
  rfl

end Excess

section FixedPointInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι (NonemptyInterval ℝ)}
  {b b' : ι → NonemptyInterval ℝ} {X Y Z : ι → NonemptyInterval ℝ} {l : List ι}

/-- The **Jacobi operator** `J(X)ᵢ = (bᵢ - ∑_{k ≠ i} Aᵢₖ Xₖ) / Aᵢᵢ` of the Jacobi splitting
([Neumaier, Theorem 4.4.4][Neumaier1990], (15) and (17) there); its fixed points are the solutions
of (12) there. -/
noncomputable def jacobiOp (A : Matrix ι ι (NonemptyInterval ℝ)) (b X : ι → NonemptyInterval ℝ) :
    ι → NonemptyInterval ℝ :=
  fun i ↦ div (rowRhs A b X i) (A i i)

/-- Inclusion isotonicity of the Jacobi operator. -/
theorem jacobiOp_mono (h0 : ∀ i, (0 : ℝ) ∉ A i i) (hB : ∀ i k, B i k ≤ A i k) (hb : b' ≤ b)
    (hX : Y ≤ X) : jacobiOp B b' Y ≤ jacobiOp A b X := fun i ↦
  div_mono (h0 i) (rowRhs_mono hB hb hX i) (hB i i)

/-- The Jacobi operator contracts the excess:
`⟨Aᵢᵢ⟩ e(J(X)ᵢ, J(Z)ᵢ) ≤ ∑_{k ≠ i} |Aᵢₖ| e(Xₖ, Zₖ)`. -/
theorem mig_mul_excess_jacobiOp_le {i : ι} (h0 : (0 : ℝ) ∉ A i i) (X Z : ι → NonemptyInterval ℝ) :
    mig (A i i) * excess (jacobiOp A b X i) (jacobiOp A b Z i) ≤
      ∑ k ∈ Finset.univ.erase i, mag (A i k) * excess (X k) (Z k) := by
  have hm := mig_pos h0
  have hs : 0 ≤ ∑ k ∈ Finset.univ.erase i, mag (A i k) * excess (X k) (Z k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mag_nonneg _) (excess_nonneg _ _)
  rw [← le_div_iff₀' hm]
  refine excess_le_of_forall (div_nonneg hs hm.le) fun ξ hξ ↦ ?_
  obtain ⟨ρ, hρ, α, hα, rfl⟩ := exists_eq_div_of_mem h0 hξ
  obtain ⟨β, hβ, Bv, x, hBx, rfl⟩ := exists_eq_of_mem_rowRhs hρ
  choose z hz hxz using fun k ↦ exists_abs_sub_le_excess (Z := Z k) (hBx k).2
  refine ⟨(β - ∑ k ∈ Finset.univ.erase i, Bv k * z k) / α,
    div_mem_div h0 (sub_sum_mem_rowRhs i (fun k ↦ (hBx k).1) hβ hz) hα, ?_⟩
  have hnum : |β - ∑ k ∈ Finset.univ.erase i, Bv k * x k -
      (β - ∑ k ∈ Finset.univ.erase i, Bv k * z k)| ≤
      ∑ k ∈ Finset.univ.erase i, mag (A i k) * excess (X k) (Z k) := by
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul (abs_le_mag (hBx k).1) (hxz k) (abs_nonneg _) (mag_nonneg _)
  rw [← sub_div, abs_div]
  exact div_le_div₀ hs hnum hm (mig_le_abs hα)

/-- For an H-matrix, `⟨Aᵢᵢ⟩ eᵢ ≤ ∑_{k ≠ i} |Aᵢₖ| eₖ` with `e ≥ 0` forces `e = 0`. -/
theorem IsHMatrix.eq_zero_of_mig_mul_le (hA : IsHMatrix A) {e : ι → ℝ} (he : 0 ≤ e)
    (h : ∀ i, mig (A i i) * e i ≤ ∑ k ∈ Finset.univ.erase i, mag (A i k) * e k) : e = 0 :=
  isHMatrix_iff_forall_eq_zero.1 hA e he fun i ↦ by
    rw [Pi.zero_apply, comparison_mulVec_apply]
    exact sub_nonpos.2 (h i)

/-- If `Z` is a fixed point of the Jacobi operator of an H-matrix and `J(X) ⊆ X`, then `Z ⊆ X`
(the second implication of [Neumaier, Theorem 4.4.1][Neumaier1990], (8) there, for the Jacobi
splitting). -/
theorem IsHMatrix.le_of_jacobiOp_le (hA : IsHMatrix A) (hZ : jacobiOp A b Z = Z)
    (hX : jacobiOp A b X ≤ X) : Z ≤ X := by
  have := hA.eq_zero_of_mig_mul_le (e := fun i ↦ excess (Z i) (X i))
    (fun i ↦ excess_nonneg _ _) fun i ↦ by
      refine le_trans ?_ (mig_mul_excess_jacobiOp_le (b := b) (hA.zero_notMem i) Z X)
      refine mul_le_mul_of_nonneg_left ?_ (mig_nonneg _)
      rw [hZ]
      exact excess_anti_right (hX i)
  exact fun i ↦ excess_eq_zero_iff.1 (congrFun this i)

/-- If `Z` is a fixed point of the Jacobi operator of an H-matrix and `X ⊆ J(X)`, then `X ⊆ Z`
(the first implication of [Neumaier, Theorem 4.4.1][Neumaier1990], (8) there, for the Jacobi
splitting). -/
theorem IsHMatrix.le_of_le_jacobiOp (hA : IsHMatrix A) (hZ : jacobiOp A b Z = Z)
    (hX : X ≤ jacobiOp A b X) : X ≤ Z := by
  have := hA.eq_zero_of_mig_mul_le (e := fun i ↦ excess (X i) (Z i))
    (fun i ↦ excess_nonneg _ _) fun i ↦ by
      refine le_trans ?_ (mig_mul_excess_jacobiOp_le (b := b) (hA.zero_notMem i) X Z)
      refine mul_le_mul_of_nonneg_left ?_ (mig_nonneg _)
      calc excess (X i) (Z i) ≤ excess (jacobiOp A b X i) (Z i) := excess_mono_left (hX i)
        _ = excess (jacobiOp A b X i) (jacobiOp A b Z i) := by rw [hZ]
  exact fun i ↦ excess_eq_zero_iff.1 (congrFun this i)

/-- The **Jacobi iteration** `X⁰ = X`, `Xˡ⁺¹ = J(Xˡ)`. -/
noncomputable def jacobiIter (A : Matrix ι ι (NonemptyInterval ℝ)) (b X : ι → NonemptyInterval ℝ) :
    ℕ → ι → NonemptyInterval ℝ
  | 0 => X
  | l + 1 => jacobiOp A b (jacobiIter A b X l)

/-- For an H-matrix, a box with `J(X) ⊆ X` contains a fixed point of the Jacobi operator: the
limit of the nested Jacobi iterates. -/
theorem IsHMatrix.exists_jacobiOp_eq_self_of_le (hA : IsHMatrix A) (hX : jacobiOp A b X ≤ X) :
    ∃ Z, jacobiOp A b Z = Z ∧ Z ≤ X := by
  set I := jacobiIter A b X with hI
  have h0 := hA.zero_notMem
  have hanti : ∀ l, I (l + 1) ≤ I l := by
    intro l
    induction l with
    | zero => exact hX
    | succ l ih => exact jacobiOp_mono h0 (fun _ _ ↦ le_rfl) le_rfl ih
  have hF : ∀ i, Monotone fun l ↦ (I l i).fst := fun i ↦
    monotone_nat_of_le_succ fun l ↦ (NonemptyInterval.le_def.1 (hanti l i)).1
  have hG : ∀ i, Antitone fun l ↦ (I l i).snd := fun i ↦
    antitone_nat_of_succ_le fun l ↦ (NonemptyInterval.le_def.1 (hanti l i)).2
  have hFG : ∀ i l m, (I l i).fst ≤ (I m i).snd := fun i l m ↦
    ((hF i (le_max_left l m)).trans (I (max l m) i).fst_le_snd).trans (hG i (le_max_right l m))
  have hbF : ∀ i, BddAbove (range fun l ↦ (I l i).fst) := fun i ↦
    ⟨(I 0 i).snd, forall_mem_range.2 fun l ↦ hFG i l 0⟩
  have hbG : ∀ i, BddBelow (range fun l ↦ (I l i).snd) := fun i ↦
    ⟨(I 0 i).fst, forall_mem_range.2 fun l ↦ hFG i 0 l⟩
  let L : ι → NonemptyInterval ℝ := fun i ↦
    ⟨(⨆ l, (I l i).fst, ⨅ l, (I l i).snd), ciSup_le fun l ↦ le_ciInf fun m ↦ hFG i l m⟩
  have hL : ∀ l, L ≤ I l := fun l i ↦
    NonemptyInterval.le_def.2 ⟨le_ciSup (hbF i) l, ciInf_le (hbG i) l⟩
  have hJL : jacobiOp A b L ≤ L := fun i ↦ by
    have h : ∀ l, jacobiOp A b L i ≤ I (l + 1) i := fun l ↦
      jacobiOp_mono h0 (fun _ _ ↦ le_rfl) le_rfl (hL l) i
    refine NonemptyInterval.le_def.2 ⟨ciSup_le fun l ↦ ?_, le_ciInf fun l ↦ ?_⟩
    · exact (hF i (Nat.le_succ l)).trans (NonemptyInterval.le_def.1 (h l)).1
    · exact (NonemptyInterval.le_def.1 (h l)).2.trans (hG i (Nat.le_succ l))
  have hlim : ∀ k, Tendsto (fun l ↦ excess (I l k) (L k)) atTop (𝓝 0) := fun k ↦ by
    have h1 : Tendsto (fun l ↦ (L k).fst - (I l k).fst) atTop (𝓝 0) := by
      have := (tendsto_atTop_ciSup (hF k) (hbF k)).const_sub (L k).fst
      rwa [show (L k).fst - ⨆ l, (I l k).fst = 0 from sub_self _] at this
    have h2 : Tendsto (fun l ↦ (I l k).snd - (L k).snd) atTop (𝓝 0) := by
      have := (tendsto_atTop_ciInf (hG k) (hbG k)).sub_const (L k).snd
      rwa [show (⨅ l, (I l k).snd) - (L k).snd = 0 from sub_self _] at this
    have := tendsto_const_nhds (x := (0 : ℝ)).max (h1.max h2)
    simpa [excess] using this
  have hLJ : L ≤ jacobiOp A b L := by
    intro i
    have hm := hA.mig_pos i
    have hbound : ∀ l, excess (L i) (jacobiOp A b L i) ≤
        (∑ k ∈ Finset.univ.erase i, mag (A i k) * excess (I l k) (L k)) / mig (A i i) := by
      intro l
      rw [le_div_iff₀' hm]
      exact (mul_le_mul_of_nonneg_left (excess_mono_left (hL (l + 1) i)) hm.le).trans
        (mig_mul_excess_jacobiOp_le (h0 i) (I l) L)
    have ht : Tendsto (fun l ↦ (∑ k ∈ Finset.univ.erase i, mag (A i k) * excess (I l k) (L k)) /
        mig (A i i)) atTop (𝓝 0) := by
      have := (tendsto_finsetSum (Finset.univ.erase i) fun k _ ↦
        (hlim k).const_mul (mag (A i k))).div_const (mig (A i i))
      simpa using this
    exact excess_eq_zero_iff.1 (le_antisymm (ge_of_tendsto' ht hbound) (excess_nonneg _ _))
  exact ⟨L, le_antisymm hJL hLJ, hL 0⟩

/-- `mag (-|r|, |r|) = |r|`. -/
theorem mag_symmInterval (r : ℝ) : mag (symmInterval r) = |r| := by
  simp [mag, symmInterval]

/-- `(-|s|, |s|) / a = (-|s| / ⟨a⟩, |s| / ⟨a⟩)` for `0 ∉ a`. -/
theorem div_symmInterval {a : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ a) (s : ℝ) :
    div (symmInterval s) a = symmInterval (|s| / mig a) := by
  have hm := mig_pos h0
  refine SetLike.ext fun z ↦ ?_
  rw [mem_symmInterval, abs_of_nonneg (div_nonneg (abs_nonneg s) hm.le)]
  constructor
  · intro hz
    obtain ⟨σ, hσ, α, hα, rfl⟩ := exists_eq_div_of_mem h0 hz
    rw [abs_div]
    exact div_le_div₀ (abs_nonneg s) (mem_symmInterval.1 hσ) hm (mig_le_abs hα)
  · intro hz
    obtain ⟨α, hα, hαm⟩ := exists_mem_abs_eq_mig a
    have hα0 : α ≠ 0 := fun h ↦ h0 (h ▸ hα)
    have hσ : z * α ∈ symmInterval s := mem_symmInterval.2 (by
      rw [abs_mul, hαm]; exact (le_div_iff₀ hm).1 hz)
    have := div_mem_div h0 hσ hα
    rwa [mul_div_cancel_right₀ _ hα0] at this

/-- An interval all of whose points equal `c` lies in the thin interval `[c, c]`. -/
theorem le_pure_of_forall {X : NonemptyInterval ℝ} {c : ℝ} (h : ∀ y ∈ X, y = c) :
    X ≤ NonemptyInterval.pure c :=
  NonemptyInterval.le_def.2 ⟨(h _ (fst_mem X)).ge, (h _ (snd_mem X)).le⟩

/-- Solving the `i`-th equation of `M x = c` for `xᵢ`. -/
theorem div_sub_sum_eq_of_mulVec_eq {M : Matrix ι ι ℝ} {x c : ι → ℝ} (h : M *ᵥ x = c) {i : ι}
    (hi : M i i ≠ 0) : (c i - ∑ k ∈ Finset.univ.erase i, M i k * x k) / M i i = x i := by
  rw [div_eq_iff hi, ← h, Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- For an H-matrix, `J(X) ⊆ X` for `X = u [-1, 1]` whenever `u ≥ 0` and `⟨A⟩ u ≥ |b|`. -/
theorem jacobiOp_symmInterval_le (hA : IsHMatrix A) {u : ι → ℝ} (hu : 0 ≤ u)
    (h : ∀ i, mag (b i) ≤ (comparison A *ᵥ u) i) :
    jacobiOp A b (fun i ↦ symmInterval (u i)) ≤ fun i ↦ symmInterval (u i) := fun i ↦ by
  refine le_symmInterval_of_mag_le ((mag_div_le (hA.zero_notMem i)).trans ?_)
  rw [div_le_iff₀ (hA.mig_pos i)]
  have h1 : mag (rowRhs A b (fun i ↦ symmInterval (u i)) i) ≤
      mag (b i) + ∑ k ∈ Finset.univ.erase i, mag (A i k) * u k := by
    refine (mag_sub_le _ _).trans (add_le_add le_rfl ((mag_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ (mag_mul_le _ _).trans_eq ?_)))
    rw [mag_symmInterval, abs_of_nonneg (hu k)]
  have h2 := h i
  rw [comparison_mulVec_apply] at h2
  linarith

/-- **Existence of the fixed point inverse** ([Neumaier, Theorem 4.4.4 (i)][Neumaier1990]): for an
H-matrix, the Jacobi operator has a fixed point in `u [-1, 1]`, `u = ⟨A⟩⁻¹ |b|`. -/
theorem IsHMatrix.exists_jacobiOp_eq_self (hA : IsHMatrix A) (b : ι → NonemptyInterval ℝ) :
    ∃ Z, jacobiOp A b Z = Z ∧
      Z ≤ fun i ↦ symmInterval (((comparison A)⁻¹ *ᵥ fun k ↦ mag (b k)) i) := by
  have hM := hA.isMMatrix_comparison
  have hu : 0 ≤ (comparison A)⁻¹ *ᵥ fun k ↦ mag (b k) := fun i ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM.inv_nonneg i k) (mag_nonneg _)
  refine hA.exists_jacobiOp_eq_self_of_le (jacobiOp_symmInterval_le hA hu fun i ↦ ?_)
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hM.isUnit),
    one_mulVec]

/-- **Neumaier's fixed point inverse** `Aᶠ b` of an H-matrix `A` ([Neumaier, Theorem 4.4.4][
Neumaier1990]): the unique solution `z` of `zᵢ = (bᵢ - ∑_{k ≠ i} Aᵢₖ zₖ) / Aᵢᵢ` for all `i`, that
is, the unique fixed point of `ConvexAnalysis.IntervalArith.jacobiOp`
(`ConvexAnalysis.IntervalArith.IsHMatrix.eq_fixedPointInv_iff`). -/
noncomputable def fixedPointInv (A : Matrix ι ι (NonemptyInterval ℝ)) (b : ι → NonemptyInterval ℝ)
    (h : IsHMatrix A) : ι → NonemptyInterval ℝ :=
  (h.exists_jacobiOp_eq_self b).choose

/-- The fixed point inverse solves Neumaier's equations (12). -/
theorem jacobiOp_fixedPointInv (h : IsHMatrix A) (b : ι → NonemptyInterval ℝ) :
    jacobiOp A b (fixedPointInv A b h) = fixedPointInv A b h :=
  (h.exists_jacobiOp_eq_self b).choose_spec.1

/-- `Aᶠ b ⊆ u [-1, 1]` with `u = ⟨A⟩⁻¹ |b|`. -/
theorem fixedPointInv_le_symmInterval (h : IsHMatrix A) (b : ι → NonemptyInterval ℝ) :
    fixedPointInv A b h ≤
      fun i ↦ symmInterval (((comparison A)⁻¹ *ᵥ fun k ↦ mag (b k)) i) :=
  (h.exists_jacobiOp_eq_self b).choose_spec.2

/-- If `J(X) ⊆ X`, then `Aᶠ b ⊆ X` ([Neumaier, Theorem 4.4.1][Neumaier1990], (8) there). -/
theorem IsHMatrix.fixedPointInv_le (h : IsHMatrix A) (hX : jacobiOp A b X ≤ X) :
    fixedPointInv A b h ≤ X :=
  h.le_of_jacobiOp_le (jacobiOp_fixedPointInv h b) hX

/-- If `X ⊆ J(X)`, then `X ⊆ Aᶠ b` ([Neumaier, Theorem 4.4.1][Neumaier1990], (8) there). -/
theorem IsHMatrix.le_fixedPointInv (h : IsHMatrix A) (hX : X ≤ jacobiOp A b X) :
    X ≤ fixedPointInv A b h :=
  h.le_of_le_jacobiOp (jacobiOp_fixedPointInv h b) hX

/-- **Uniqueness** ([Neumaier, Theorem 4.4.4 (i)][Neumaier1990]): the fixed point inverse is the
only solution of (12) there. -/
theorem IsHMatrix.eq_fixedPointInv_iff (h : IsHMatrix A) :
    Z = fixedPointInv A b h ↔ jacobiOp A b Z = Z := by
  refine ⟨fun hZ ↦ hZ ▸ jacobiOp_fixedPointInv h b, fun hZ ↦ le_antisymm ?_ ?_⟩
  · exact h.le_fixedPointInv hZ.ge
  · exact h.fixedPointInv_le hZ.le

/-- **`|Aᶠ b| ≤ ⟨A⟩⁻¹ |b|`** ([Neumaier, Theorem 4.4.4 (ii)][Neumaier1990], (13) there, for
vectors); equality holds for symmetric `b`
(`ConvexAnalysis.IntervalArith.fixedPointInv_symmInterval`). -/
theorem mag_fixedPointInv_le (h : IsHMatrix A) (b : ι → NonemptyInterval ℝ) :
    (fun i ↦ mag (fixedPointInv A b h i)) ≤ (comparison A)⁻¹ *ᵥ fun k ↦ mag (b k) := fun i ↦ by
  have hu : 0 ≤ ((comparison A)⁻¹ *ᵥ fun k ↦ mag (b k)) i :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (h.isMMatrix_comparison.inv_nonneg i k) (mag_nonneg _)
  have := mag_mono (fixedPointInv_le_symmInterval h b i)
  rwa [mag_symmInterval, abs_of_nonneg hu] at this

/-- **The fixed point inverse of a symmetric right-hand side**: `Aᶠ (r [-1, 1]) = u [-1, 1]` with
`u = ⟨A⟩⁻¹ |r|`; so (13) of [Neumaier, Theorem 4.4.4][Neumaier1990], `|Aᶠ| = ⟨A⟩⁻¹`, holds with
equality on symmetric right-hand sides. -/
theorem fixedPointInv_symmInterval (h : IsHMatrix A) (r : ι → ℝ) :
    fixedPointInv A (fun i ↦ symmInterval (r i)) h =
      fun i ↦ symmInterval (((comparison A)⁻¹ *ᵥ fun k ↦ |r k|) i) := by
  set u := (comparison A)⁻¹ *ᵥ fun k ↦ |r k| with hu_def
  have hM := h.isMMatrix_comparison
  have hu : 0 ≤ u := fun i ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM.inv_nonneg i k) (abs_nonneg _)
  have hAu : comparison A *ᵥ u = fun k ↦ |r k| := by
    rw [hu_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      hM.isUnit), one_mulVec]
  refine (h.eq_fixedPointInv_iff.2 (funext fun i ↦ ?_)).symm
  have hrow := congrFun hAu i
  rw [comparison_mulVec_apply] at hrow
  have hm := h.mig_pos i
  have hs : abs (∑ k ∈ Finset.univ.erase i, abs (mag (A i k) * |u k|)) =
      ∑ k ∈ Finset.univ.erase i, mag (A i k) * u k := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [abs_of_nonneg (hu k), abs_of_nonneg (mul_nonneg (mag_nonneg _) (hu k))]
  simp only [jacobiOp, rowRhs, mul_symmInterval, sum_symmInterval, symmInterval_sub_symmInterval,
    div_symmInterval (h.zero_notMem i)]
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)), hs]
  congr 1
  rw [div_eq_iff hm.ne']
  linarith

/-- **Inclusion isotonicity** ([Neumaier, Theorem 4.4.4 (iii)][Neumaier1990]): if `B ⊆ A` and
`b' ⊆ b`, then `Bᶠ b' ⊆ Aᶠ b` (`B` is an H-matrix with `A`). -/
theorem IsHMatrix.fixedPointInv_mono (h : IsHMatrix A) (hB : ∀ i k, B i k ≤ A i k) (hb : b' ≤ b) :
    fixedPointInv B b' (h.mono hB) ≤ fixedPointInv A b h :=
  h.le_fixedPointInv ((jacobiOp_fixedPointInv (h.mono hB) b').symm.le.trans
    (jacobiOp_mono h.zero_notMem hB hb le_rfl))

/-- The solution set lies in the fixed point inverse. -/
theorem IsHMatrix.solutionSet_subset_box_fixedPointInv (h : IsHMatrix A) :
    solutionSet A b ⊆ box (fixedPointInv A b h) := fun x ⟨Ã, hÃ, hx⟩ ↦ by
  have hle : (fun k ↦ NonemptyInterval.pure (x k)) ≤
      jacobiOp A b fun k ↦ NonemptyInterval.pure (x k) := fun i ↦ by
    have hi : Ã i i ≠ 0 := fun h0 ↦ h.zero_notMem i (h0 ▸ hÃ i i)
    rw [pure_le_iff_mem, ← div_sub_sum_eq_of_mulVec_eq (x := x) rfl hi]
    exact div_mem_div (h.zero_notMem i) (sub_sum_mem_rowRhs i (hÃ i) ((mem_box.1 hx) i)
      fun k ↦ NonemptyInterval.mem_pure_self _) (hÃ i i)
  exact mem_box.2 fun i ↦ pure_le_iff_mem.1 (h.le_fixedPointInv hle i)

/-- **`Aᴴ b ⊆ Aᶠ b`** ([Neumaier, Theorem 4.4.4 (iii)][Neumaier1990], (14) there). -/
theorem IsHMatrix.hull_le_fixedPointInv (h : IsHMatrix A) :
    hull A b h.isRegular ≤ fixedPointInv A b h :=
  (hull_le_iff _).2 h.solutionSet_subset_box_fixedPointInv

/-- **The thin case** ([Neumaier, Theorem 4.4.4 (iv)][Neumaier1990], for thin right-hand sides):
for a thin H-matrix `A` and thin `b`, `Aᶠ b = A⁻¹ b`. -/
theorem fixedPointInv_map_pure {M : Matrix ι ι ℝ} (h : IsHMatrix (M.map .pure)) (c : ι → ℝ) :
    fixedPointInv (M.map .pure) (fun i ↦ .pure (c i)) h = fun i ↦ .pure ((M⁻¹ *ᵥ c) i) := by
  have hU := h.isRegular.isUnit (mem_matrixBox_map_pure M)
  have hx : M *ᵥ (M⁻¹ *ᵥ c) = c := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU),
      one_mulVec]
  refine le_antisymm (h.fixedPointInv_le fun i ↦ le_pure_of_forall fun ξ hξ ↦ ?_) fun i ↦ ?_
  · have h0 := h.zero_notMem i
    obtain ⟨ρ, hρ, α, hα, rfl⟩ := exists_eq_div_of_mem h0 hξ
    obtain ⟨β, hβ, Bv, y, hBy, rfl⟩ := exists_eq_of_mem_rowRhs hρ
    have hα' : α = M i i := by simpa using hα
    have hβ' : β = c i := by simpa using hβ
    have hB : ∀ k, Bv k = M i k := fun k ↦ by simpa using (hBy k).1
    have hy : ∀ k, y k = (M⁻¹ *ᵥ c) k := fun k ↦ by simpa using (hBy k).2
    have hi : M i i ≠ 0 := by
      intro h'
      apply h0
      rw [Matrix.map_apply, h']
      exact NonemptyInterval.mem_pure_self 0
    rw [hα', hβ', ← div_sub_sum_eq_of_mulVec_eq hx hi]
    simp only [hB, hy]
  · have hc : M *ᵥ (M⁻¹ *ᵥ c) ∈ box fun i ↦ NonemptyInterval.pure (c i) := by
      rw [hx]
      exact mem_box.2 fun k ↦ NonemptyInterval.mem_pure_self _
    exact pure_le_iff_mem.2 ((mem_box.1 (h.solutionSet_subset_box_fixedPointInv
      ⟨M, mem_matrixBox_map_pure M, hc⟩)) i)

/-- **(18) of [Neumaier, Theorem 4.4.5][Neumaier1990]**: for an H-matrix, a box fixed by a sweep
through all rows lies in `Aᶠ b`. -/
theorem IsHMatrix.le_fixedPointInv_of_gaussSeidelOp_eq_self (h : IsHMatrix A) (hl : ∀ i, i ∈ l)
    (hX : gaussSeidelOp A b l X = some X) : X ≤ fixedPointInv A b h :=
  h.le_fixedPointInv fun i ↦ le_div_of_le_gaussSeidelHull
    (gaussSeidelHull_eq_of_gaussSeidelOp_eq_self hX (hl i)).symm.le (h.zero_notMem i)

/-- **(19) of [Neumaier, Theorem 4.4.5][Neumaier1990]**: if `Aᶠ b ⊆ X`, then the Gauss–Seidel
sweep through `l` is nonempty and contains `Aᶠ b`. -/
theorem IsHMatrix.exists_gaussSeidelOp_eq_some_of_fixedPointInv_le (h : IsHMatrix A)
    (hX : fixedPointInv A b h ≤ X) :
    ∃ Y, gaussSeidelOp A b l X = some Y ∧ fixedPointInv A b h ≤ Y := by
  set z := fixedPointInv A b h
  have hz : jacobiOp A b z = z := jacobiOp_fixedPointInv h b
  induction l generalizing X with
  | nil => exact ⟨X, rfl, hX⟩
  | cons i l ih =>
    have h0 := h.zero_notMem i
    have hzi : z i ≤ div (rowRhs A b X i) (A i i) :=
      (congrFun hz i).symm.le.trans
        (div_mono h0 (rowRhs_mono (fun _ _ ↦ le_rfl) le_rfl hX i) le_rfl)
    have hc : (z i : _root_.Interval ℝ) ≤ gaussSeidelHull (A i i) (rowRhs A b X i) (X i) := by
      rw [gaussSeidelHull_of_zero_notMem h0]
      exact le_inf (WithBot.coe_le_coe.2 (hX i)) (WithBot.coe_le_coe.2 hzi)
    obtain ⟨V, hV, hzV⟩ := exists_eq_coe_of_coe_le hc
    have hrow : gaussSeidelRow A b X i = some (update X i V) :=
      gaussSeidelRow_eq_some_iff.2 ⟨V, hV, rfl⟩
    have hle : z ≤ update X i V := fun k ↦ by
      rcases eq_or_ne k i with rfl | hk
      · simpa using hzV
      · rw [update_of_ne hk]; exact hX k
    obtain ⟨Y, hY, hzY⟩ := ih hle
    exact ⟨Y, by rw [gaussSeidelOp_cons, hrow]; exact hY, hzY⟩

/-- **(20) of [Neumaier, Theorem 4.4.5][Neumaier1990]**: the sweep fixes `Aᶠ b`. -/
theorem IsHMatrix.gaussSeidelOp_fixedPointInv (h : IsHMatrix A) :
    gaussSeidelOp A b l (fixedPointInv A b h) = some (fixedPointInv A b h) := by
  obtain ⟨Y, hY, hzY⟩ := h.exists_gaussSeidelOp_eq_some_of_fixedPointInv_le (l := l) le_rfl
  rw [hY, le_antisymm (gaussSeidelOp_le hY) hzY]

omit [Fintype ι] [DecidableEq ι] in
/-- For `X ≤ 0`, the upper endpoint of `X Z` is `β inf Z` for some `β ∈ X`. -/
theorem exists_snd_mul_eq_of_snd_nonpos {X' Z' : NonemptyInterval ℝ} (hX : X'.snd ≤ 0) :
    ∃ β ∈ X', (mul X' Z').snd = β * Z'.fst := by
  have hs := snd_mem (mul X' Z')
  rw [← SetLike.mem_coe, coe_mul] at hs
  obtain ⟨β, hβ, ζ, hζ, he⟩ := hs
  refine ⟨β, hβ, le_antisymm ?_ (NonemptyInterval.mem_def.1 (mul_mem_mul hβ (fst_mem Z'))).2⟩
  rw [← he]
  exact mul_le_mul_of_nonpos_left (NonemptyInterval.mem_def.1 hζ).1
    ((NonemptyInterval.mem_def.1 hβ).2.trans hX)

omit [Fintype ι] [DecidableEq ι] in
/-- For `X ≤ 0`, the lower endpoint of `X Z` is `β sup Z` for some `β ∈ X`. -/
theorem exists_fst_mul_eq_of_snd_nonpos {X' Z' : NonemptyInterval ℝ} (hX : X'.snd ≤ 0) :
    ∃ β ∈ X', (mul X' Z').fst = β * Z'.snd := by
  have hs := fst_mem (mul X' Z')
  rw [← SetLike.mem_coe, coe_mul] at hs
  obtain ⟨β, hβ, ζ, hζ, he⟩ := hs
  refine ⟨β, hβ, le_antisymm (NonemptyInterval.mem_def.1 (mul_mem_mul hβ (snd_mem Z'))).1 ?_⟩
  rw [← he]
  exact mul_le_mul_of_nonpos_left (NonemptyInterval.mem_def.1 hζ).2
    ((NonemptyInterval.mem_def.1 hβ).2.trans hX)

omit [Fintype ι] [DecidableEq ι] in
/-- For `a > 0`, the lower endpoint of `R / a` is `inf R / α` for some `α ∈ a`. -/
theorem exists_fst_div_eq_of_pos {R a : NonemptyInterval ℝ} (ha : 0 < a.fst) :
    ∃ α ∈ a, (div R a).fst = R.fst / α := by
  have h0 : (0 : ℝ) ∉ a := fun h ↦ (NonemptyInterval.mem_def.1 h).1.not_gt ha
  obtain ⟨γ, hγ, α, hα, he⟩ := exists_eq_div_of_mem h0 (fst_mem (div R a))
  have hαpos : 0 < α := ha.trans_le (NonemptyInterval.mem_def.1 hα).1
  refine ⟨α, hα, le_antisymm (NonemptyInterval.mem_def.1 (div_mem_div h0 (fst_mem R) hα)).1 ?_⟩
  rw [he]
  exact (div_le_div_iff_of_pos_right hαpos).2 (NonemptyInterval.mem_def.1 hγ).1

omit [Fintype ι] [DecidableEq ι] in
/-- For `a > 0`, the upper endpoint of `R / a` is `sup R / α` for some `α ∈ a`. -/
theorem exists_snd_div_eq_of_pos {R a : NonemptyInterval ℝ} (ha : 0 < a.fst) :
    ∃ α ∈ a, (div R a).snd = R.snd / α := by
  have h0 : (0 : ℝ) ∉ a := fun h ↦ (NonemptyInterval.mem_def.1 h).1.not_gt ha
  obtain ⟨γ, hγ, α, hα, he⟩ := exists_eq_div_of_mem h0 (snd_mem (div R a))
  have hαpos : 0 < α := ha.trans_le (NonemptyInterval.mem_def.1 hα).1
  refine ⟨α, hα, le_antisymm ?_ (NonemptyInterval.mem_def.1 (div_mem_div h0 (snd_mem R) hα)).2⟩
  rw [he]
  exact (div_le_div_iff_of_pos_right hαpos).2 (NonemptyInterval.mem_def.1 hγ).2

/-- A point matrix with diagonal `α` and off-diagonal entries `β` solves row `i` if the
`i`-th coordinate is `(c - ∑_{k ≠ i} βₖ yₖ) / αᵢ`. -/
theorem mulVec_of_ite_apply {α : ι → ℝ} {β : ι → ι → ℝ} {y : ι → ℝ} {c : ℝ} {i : ι}
    (hα : α i ≠ 0) (hy : y i = (c - ∑ k ∈ Finset.univ.erase i, β i k * y k) / α i) :
    ((Matrix.of fun i k ↦ if k = i then α i else β i k) *ᵥ y) i = c := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Matrix.of_apply, ↓reduceIte]
  rw [Finset.sum_congr rfl fun k hk ↦ show (if k = i then α i else β i k) * y k = β i k * y k by
    simp [Finset.ne_of_mem_erase hk], hy]
  field_simp
  ring

/-- For an M-matrix, the lower endpoints of `Aᶠ b` form a solution of a point system. -/
theorem IsMMatrix.fst_fixedPointInv_mem_solutionSet (h : IsMMatrix A) :
    (fun i ↦ (fixedPointInv A b h.isHMatrix i).fst) ∈ solutionSet A b := by
  set z := fixedPointInv A b h.isHMatrix
  have hz : jacobiOp A b z = z := jacobiOp_fixedPointInv _ b
  have hoff := (isMMatrix_iff.1 h).1
  have hdiag : ∀ i, 0 < (A i i).fst := fun i ↦ by simpa using h.1.diag_pos i
  choose α hα hαe using fun i ↦ exists_fst_div_eq_of_pos (R := rowRhs A b z i) (hdiag i)
  have hβex : ∀ i k, ∃ β ∈ A i k, k ≠ i → (mul (A i k) (z k)).snd = β * (z k).fst := by
    intro i k
    by_cases hk : k = i
    · exact ⟨_, fst_mem _, fun h' ↦ absurd hk h'⟩
    · obtain ⟨β, hβ, e⟩ := exists_snd_mul_eq_of_snd_nonpos (Z' := z k) (hoff i k (Ne.symm hk))
      exact ⟨β, hβ, fun _ ↦ e⟩
  choose β hβ hβe using hβex
  refine ⟨Matrix.of fun i k ↦ if k = i then α i else β i k, fun i k ↦ ?_, mem_box.2 fun i ↦ ?_⟩
  · simp only [Matrix.of_apply]
    split_ifs with hk
    · subst hk; exact hα k
    · exact hβ i k
  · have hα0 : α i ≠ 0 := ((hdiag i).trans_le (NonemptyInterval.mem_def.1 (hα i)).1).ne'
    have e1 : (z i).fst = (rowRhs A b z i).fst / α i :=
      (congrArg (·.fst) (congrFun hz i)).symm.trans (hαe i)
    have e2 : (rowRhs A b z i).fst =
        (b i).fst - ∑ k ∈ Finset.univ.erase i, β i k * (z k).fst := by
      simp only [rowRhs, NonemptyInterval.fst_sub, snd_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ hβe i k (Finset.ne_of_mem_erase hk))
    rw [mulVec_of_ite_apply hα0 (e1.trans (by rw [e2]))]
    exact fst_mem _

/-- For an M-matrix, the upper endpoints of `Aᶠ b` form a solution of a point system. -/
theorem IsMMatrix.snd_fixedPointInv_mem_solutionSet (h : IsMMatrix A) :
    (fun i ↦ (fixedPointInv A b h.isHMatrix i).snd) ∈ solutionSet A b := by
  set z := fixedPointInv A b h.isHMatrix
  have hz : jacobiOp A b z = z := jacobiOp_fixedPointInv _ b
  have hoff := (isMMatrix_iff.1 h).1
  have hdiag : ∀ i, 0 < (A i i).fst := fun i ↦ by simpa using h.1.diag_pos i
  choose α hα hαe using fun i ↦ exists_snd_div_eq_of_pos (R := rowRhs A b z i) (hdiag i)
  have hβex : ∀ i k, ∃ β ∈ A i k, k ≠ i → (mul (A i k) (z k)).fst = β * (z k).snd := by
    intro i k
    by_cases hk : k = i
    · exact ⟨_, fst_mem _, fun h' ↦ absurd hk h'⟩
    · obtain ⟨β, hβ, e⟩ := exists_fst_mul_eq_of_snd_nonpos (Z' := z k) (hoff i k (Ne.symm hk))
      exact ⟨β, hβ, fun _ ↦ e⟩
  choose β hβ hβe using hβex
  refine ⟨Matrix.of fun i k ↦ if k = i then α i else β i k, fun i k ↦ ?_, mem_box.2 fun i ↦ ?_⟩
  · simp only [Matrix.of_apply]
    split_ifs with hk
    · subst hk; exact hα k
    · exact hβ i k
  · have hα0 : α i ≠ 0 := ((hdiag i).trans_le (NonemptyInterval.mem_def.1 (hα i)).1).ne'
    have e1 : (z i).snd = (rowRhs A b z i).snd / α i :=
      (congrArg (·.snd) (congrFun hz i)).symm.trans (hαe i)
    have e2 : (rowRhs A b z i).snd =
        (b i).snd - ∑ k ∈ Finset.univ.erase i, β i k * (z k).snd := by
      simp only [rowRhs, NonemptyInterval.snd_sub, fst_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ hβe i k (Finset.ne_of_mem_erase hk))
    rw [mulVec_of_ite_apply hα0 (e1.trans (by rw [e2]))]
    exact snd_mem _

/-- **The Barth–Nuding theorem for the fixed point inverse** ([Neumaier, Theorem 4.4.8][
Neumaier1990]): for an M-matrix, `Aᶠ b = Aᴴ b` for every `b`. -/
theorem IsMMatrix.fixedPointInv_eq_hull (h : IsMMatrix A) :
    fixedPointInv A b h.isHMatrix = hull A b h.isRegular := by
  refine le_antisymm (fun i ↦ NonemptyInterval.le_def.2 ⟨?_, ?_⟩) h.isHMatrix.hull_le_fixedPointInv
  · exact (NonemptyInterval.mem_def.1 ((mem_box.1 (solutionSet_subset_box_hull h.isRegular
      h.fst_fixedPointInv_mem_solutionSet)) i)).1
  · exact (NonemptyInterval.mem_def.1 ((mem_box.1 (solutionSet_subset_box_hull h.isRegular
      h.snd_fixedPointInv_mem_solutionSet)) i)).2

/-! #### Preconditioning -/

/-- A point of `(C A)ᵢₖ` for a thin `C` is `∑ⱼ Cᵢⱼ Ãⱼₖ` with `Ãⱼₖ ∈ Aⱼₖ`. -/
theorem exists_eq_sum_of_mem_matMul_map_pure {C : Matrix ι ι ℝ} {i k : ι} {β : ℝ}
    (h : β ∈ matMul (C.map .pure) A i k) :
    ∃ g : ι → ℝ, (∀ j, g j ∈ A j k) ∧ β = ∑ j, C i j * g j := by
  simp only [matMul, Matrix.of_apply, Matrix.map_apply] at h
  obtain ⟨f, g, hfg, rfl⟩ := exists_eq_sum_mul_of_mem h
  refine ⟨g, fun j ↦ (hfg j).2, Finset.sum_congr rfl fun j _ ↦ ?_⟩
  rw [show f j = C i j by simpa using (hfg j).1]

/-- A point of `(C b)ᵢ` for a thin `C` is `∑ⱼ Cᵢⱼ b̃ⱼ` with `b̃ⱼ ∈ bⱼ`. -/
theorem exists_eq_sum_of_mem_mulVec_map_pure {C : Matrix ι ι ℝ} {i : ι} {α : ℝ}
    (h : α ∈ mulVec (C.map .pure) b i) :
    ∃ t : ι → ℝ, (∀ j, t j ∈ b j) ∧ α = ∑ j, C i j * t j := by
  simp only [mulVec, Matrix.map_apply] at h
  obtain ⟨f, g, hfg, rfl⟩ := exists_eq_sum_mul_of_mem h
  refine ⟨g, fun j ↦ (hfg j).2, Finset.sum_congr rfl fun j _ ↦ ?_⟩
  rw [show f j = C i j by simpa using (hfg j).1]

/-- If `C A` is an H-matrix, then `A` is regular. -/
theorem isRegular_of_isHMatrix_matMul {C : Matrix ι ι ℝ} (h : IsHMatrix (matMul (C.map .pure) A)) :
    IntervalArith.IsRegular A :=
  isRegular_iff_forall_isUnit.2 fun Ã hÃ ↦ by
    have := h.isRegular.isUnit (mul_mem_matrixBox_matMul (mem_matrixBox_map_pure C) hÃ)
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at this
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)

/-- `rad Z ≤ |Z - m|` for every `m`. -/
theorem rad_le_mag_sub_pure (Z' : NonemptyInterval ℝ) (m : ℝ) :
    rad Z' ≤ mag (Z' - .pure m) := by
  have h1 : Z'.snd - m ≤ mag (Z' - .pure m) :=
    (le_abs_self _).trans (abs_le_mag (NonemptyInterval.sub_mem_sub _ _ (snd_mem Z')
      (NonemptyInterval.mem_pure_self m)))
  have h2 : m - Z'.fst ≤ mag (Z' - .pure m) :=
    (neg_le_abs _).trans' (by linarith) |>.trans (abs_le_mag (NonemptyInterval.sub_mem_sub _ _
      (fst_mem Z') (NonemptyInterval.mem_pure_self m)))
  unfold rad
  linarith

/-- **The key estimate (23) in the proof of [Neumaier, Theorem 4.4.9][Neumaier1990]**: if `z` is a
fixed point of the Jacobi operator of `(C A, C b)` and `Σ(A, b) ⊆ x`, then with
`dₖ = |zₖ - x̌ₖ|`, `⟨(CA)ᵢᵢ⟩ dᵢ ≤ ⟨(CA)ᵢᵢ⟩ rad xᵢ + ∑_{k ≠ i} |(CA)ᵢₖ| (dₖ + rad xₖ)`. -/
theorem mig_mul_mag_sub_mid_le {C : Matrix ι ι ℝ} (hA : IntervalArith.IsRegular A)
    (hx : solutionSet A b ⊆ box X)
    (hz : jacobiOp (matMul (C.map .pure) A) (mulVec (C.map .pure) b) Z = Z) {i : ι}
    (h0 : (0 : ℝ) ∉ matMul (C.map .pure) A i i) :
    mig (matMul (C.map .pure) A i i) * mag (Z i - .pure (mid (X i))) ≤
      mig (matMul (C.map .pure) A i i) * rad (X i) +
        ∑ k ∈ Finset.univ.erase i, mag (matMul (C.map .pure) A i k) *
          (mag (Z k - .pure (mid (X k))) + rad (X k)) := by
  set B := matMul (C.map .pure) A
  have hmpos := mig_pos h0
  have hs : 0 ≤ ∑ k ∈ Finset.univ.erase i, mag (B i k) * (mag (Z k - .pure (mid (X k))) +
      rad (X k)) := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mag_nonneg _) (add_nonneg (mag_nonneg _) (rad_nonneg _))
  rw [← le_div_iff₀' hmpos, add_div, mul_div_cancel_left₀ _ hmpos.ne']
  refine mag_le_of_forall fun y hy ↦ ?_
  obtain ⟨ξ, hξ, m, hm, rfl⟩ := exists_eq_sub_of_mem_sub hy
  rw [NonemptyInterval.mem_pure.1 hm]
  rw [← congrFun hz i] at hξ
  obtain ⟨ρ, hρ, β₀, hβ₀, rfl⟩ := exists_eq_div_of_mem h0 hξ
  obtain ⟨α', hα', Bv, ζ, hBζ, rfl⟩ := exists_eq_of_mem_rowRhs hρ
  obtain ⟨t, ht, rfl⟩ := exists_eq_sum_of_mem_mulVec_map_pure hα'
  have hcol : ∀ k, ∃ g : ι → ℝ, (∀ j, g j ∈ A j k) ∧
      (if k = i then β₀ else Bv k) = ∑ j, C i j * g j := fun k ↦ by
    split_ifs with hk
    · subst hk; exact exists_eq_sum_of_mem_matMul_map_pure hβ₀
    · exact exists_eq_sum_of_mem_matMul_map_pure (hBζ k).1
  choose g hg hge using hcol
  set Ã : Matrix ι ι ℝ := Matrix.of fun j k ↦ g k j
  have hÃ : Ã ∈ matrixBox A := fun j k ↦ hg k j
  set x := Ã⁻¹ *ᵥ t
  have hx' : Ã *ᵥ x = t := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      (hA.isUnit hÃ)), one_mulVec]
  have hsol : x ∈ solutionSet A b := ⟨Ã, hÃ, by rw [hx']; exact mem_box.2 ht⟩
  have hrad : ∀ k, |x k - mid (X k)| ≤ rad (X k) := fun k ↦
    mem_iff_abs_sub_mid_le.1 ((mem_box.1 (hx hsol)) k)
  have hCÃ : ∀ k, (if k = i then β₀ else Bv k) = (C * Ã) i k := fun k ↦ by
    rw [hge k, Matrix.mul_apply]
    rfl
  have ht' : ∑ j, C i j * t j = β₀ * x i + ∑ k ∈ Finset.univ.erase i, Bv k * x k := by
    have e := congrFun (show C *ᵥ t = (C * Ã) *ᵥ x by rw [← mulVec_mulVec, hx']) i
    simp only [Matrix.mulVec, dotProduct] at e
    rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hCÃ i]
    simp only [↓reduceIte]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
      rw [← hCÃ k]; simp [Finset.ne_of_mem_erase hk])
  have hβ0 : β₀ ≠ 0 := fun h' ↦ h0 (h' ▸ hβ₀)
  have hS : |∑ k ∈ Finset.univ.erase i, Bv k * (x k - ζ k)| ≤
      ∑ k ∈ Finset.univ.erase i, mag (B i k) * (mag (Z k - .pure (mid (X k))) + rad (X k)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul (abs_le_mag (hBζ k).1) ?_ (abs_nonneg _) (mag_nonneg _)
    have h1 := abs_le_mag (NonemptyInterval.sub_mem_sub _ _ (hBζ k).2
      (NonemptyInterval.mem_pure_self (mid (X k))))
    have h2 := hrad k
    have h3 := abs_sub_le (x k) (mid (X k)) (ζ k)
    rw [abs_sub_comm (mid (X k))] at h3
    linarith
  have hξeq : (∑ j, C i j * t j - ∑ k ∈ Finset.univ.erase i, Bv k * ζ k) / β₀ - mid (X i) =
      (x i - mid (X i)) + (∑ k ∈ Finset.univ.erase i, Bv k * (x k - ζ k)) / β₀ := by
    rw [ht', Finset.sum_congr rfl fun k _ ↦ mul_sub (Bv k) (x k) (ζ k), Finset.sum_sub_distrib]
    field_simp
    ring
  rw [hξeq]
  refine (abs_add_le _ _).trans (add_le_add (hrad i) ?_)
  rw [abs_div]
  exact div_le_div₀ hs hS hmpos (mig_le_abs hβ₀)

/-- **Preconditioned fixed point inverse** ([Neumaier, Theorem 4.4.9][Neumaier1990], (21) there):
if `C A` is an H-matrix, then `x = Aᴴ b ⊆ (C A)ᶠ (C b)`, and `(C A)ᶠ (C b) ⊆ x̌ + w [-1, 1]` with
`w = ⟨C A⟩⁻¹ |C A| rad x`; Neumaier writes the right-hand side as `x̌ + ⟨CA⟩⁻¹ |CA| (x - x̌)`. -/
theorem hull_le_fixedPointInv_matMul {C : Matrix ι ι ℝ}
    (h : IsHMatrix (matMul (C.map .pure) A)) :
    hull A b (isRegular_of_isHMatrix_matMul h) ≤
        fixedPointInv (matMul (C.map .pure) A) (mulVec (C.map .pure) b) h ∧
      (fun i ↦ mag (fixedPointInv (matMul (C.map .pure) A) (mulVec (C.map .pure) b) h i -
        .pure (mid (hull A b (isRegular_of_isHMatrix_matMul h) i)))) ≤
        (comparison (matMul (C.map .pure) A))⁻¹ *ᵥ ((matMul (C.map .pure) A).map mag *ᵥ
          fun k ↦ rad (hull A b (isRegular_of_isHMatrix_matMul h) k)) := by
  have hA := isRegular_of_isHMatrix_matMul h
  refine ⟨(hull_le_iff _).2 ((solutionSet_subset_solutionSet_matMul C).trans
    h.solutionSet_subset_box_fixedPointInv), ?_⟩
  refine le_inv_mulVec_of_isMMatrix h.isMMatrix_comparison fun i ↦ ?_
  have := mig_mul_mag_sub_mid_le (b := b) hA (solutionSet_subset_box_hull hA)
    (jacobiOp_fixedPointInv h _) (h.zero_notMem i)
  rw [comparison_mulVec_apply, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Matrix.map_apply, mul_add, Finset.sum_add_distrib] at this ⊢
  have := mul_le_mul_of_nonneg_right (mig_le_mag (matMul (C.map .pure) A i i))
    (rad_nonneg (hull A b hA i))
  linarith

/-- **Quadratic approximation of the preconditioned fixed point inverse**
([Neumaier, Theorem 4.4.9][Neumaier1990], (22) there): if `C A` is strictly diagonally dominant
with `∑_{k ≠ i} |(CA)ᵢₖ| / ⟨(CA)ᵢᵢ⟩ ≤ β < 1` and the radii of `Aᴴ b` are at most `r`, then
`rad Aᴴ b ≤ rad (C A)ᶠ (C b)` and the radii of `(C A)ᶠ (C b)` are at most
`(1 + β) / (1 - β) r`. -/
theorem rad_fixedPointInv_matMul_le {C : Matrix ι ι ℝ}
    (h : IsHMatrix (matMul (C.map .pure) A)) {β r : ℝ} (hβ : β < 1)
    (hdd : ∀ i, ∑ k ∈ Finset.univ.erase i, mag (matMul (C.map .pure) A i k) /
      mig (matMul (C.map .pure) A i i) ≤ β)
    (hr : ∀ k, rad (hull A b (isRegular_of_isHMatrix_matMul h) k) ≤ r) (i : ι) :
    rad (hull A b (isRegular_of_isHMatrix_matMul h) i) ≤
        rad (fixedPointInv (matMul (C.map .pure) A) (mulVec (C.map .pure) b) h i) ∧
      rad (fixedPointInv (matMul (C.map .pure) A) (mulVec (C.map .pure) b) h i) ≤
        (1 + β) / (1 - β) * r := by
  have hA := isRegular_of_isHMatrix_matMul h
  set B := matMul (C.map .pure) A
  set z := fixedPointInv B (mulVec (C.map .pure) b) h
  set x := hull A b hA
  refine ⟨rad_le_rad ((hull_le_fixedPointInv_matMul h).1 i), ?_⟩
  set d : ι → ℝ := fun k ↦ mag (z k - .pure (mid (x k)))
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max d
  have hr0 : 0 ≤ r := (rad_nonneg _).trans (hr i)
  have hm := h.mig_pos k₀
  have hcore := mig_mul_mag_sub_mid_le (b := b) hA (solutionSet_subset_box_hull hA)
    (jacobiOp_fixedPointInv h _) (h.zero_notMem k₀)
  have hsum : ∑ k ∈ Finset.univ.erase k₀, mag (B k₀ k) ≤ β * mig (B k₀ k₀) := by
    have := hdd k₀
    rwa [← Finset.sum_div, div_le_iff₀ hm] at this
  have h1 : ∑ k ∈ Finset.univ.erase k₀, mag (B k₀ k) * (d k + rad (x k)) ≤
      (∑ k ∈ Finset.univ.erase k₀, mag (B k₀ k)) * (d k₀ + r) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (add_le_add (hk₀ k) (hr k)) (mag_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right hsum (add_nonneg (mag_nonneg _) hr0 : 0 ≤ d k₀ + r)
  have h3 := mul_le_mul_of_nonneg_left (hr k₀) hm.le
  have h4 : mig (B k₀ k₀) * d k₀ ≤ mig (B k₀ k₀) * (r + β * (d k₀ + r)) := by
    simp only [d] at h1 h2 ⊢
    nlinarith
  have h5 := le_of_mul_le_mul_left h4 hm
  have h6 : d k₀ * (1 - β) ≤ (1 + β) * r := by nlinarith
  calc rad (z i) ≤ d i := rad_le_mag_sub_pure _ _
    _ ≤ d k₀ := hk₀ i
    _ ≤ (1 + β) / (1 - β) * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hβ)]
      exact h6

end FixedPointInverse

/-! ### Gauss inverse versus fixed point inverse -/

section GaussInverse

/-! #### Symmetric intervals -/

/-- `|mag X| = mag X`. -/
theorem abs_mag (X : NonemptyInterval ℝ) : |mag X| = mag X := abs_of_nonneg (mag_nonneg X)

/-- The midpoint of a symmetric interval is `0`. -/
theorem mid_symmInterval (r : ℝ) : mid (symmInterval r) = 0 := by
  simp [mid, symmInterval]

/-- An interval with midpoint `0` is `|X| [-1, 1]`. -/
theorem eq_symmInterval_of_mid_eq_zero {X : NonemptyInterval ℝ} (h : mid X = 0) :
    X = symmInterval (mag X) := by
  have h1 : X.fst = -X.snd := by unfold mid at h; linarith
  have h2 : 0 ≤ X.snd := by have := X.fst_le_snd; linarith
  have hm : mag X = X.snd := by simp [mag, h1, abs_of_nonneg h2]
  refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
    simp [symmInterval, hm, abs_of_nonneg h2, h1]

/-- Interval multiplication is commutative. -/
theorem mul_swap (X Y : NonemptyInterval ℝ) : mul X Y = mul Y X :=
  SetLike.coe_injective <| by
    rw [coe_mul, coe_mul, Set.image2_swap]
    simp only [mul_comm]

/-- `(-|r|, |r|) Z = (-|r| |Z|, |r| |Z|)`. -/
theorem symmInterval_mul (r : ℝ) (Z : NonemptyInterval ℝ) :
    mul (symmInterval r) Z = symmInterval (|r| * mag Z) := by
  rw [mul_swap, mul_symmInterval, mul_comm]

/-- `|Y - r [-1, 1]| = |Y| + |r|`. -/
theorem mag_sub_symmInterval (Y : NonemptyInterval ℝ) (s : ℝ) :
    mag (Y - symmInterval s) = mag Y + |s| := by
  refine le_antisymm ((mag_sub_le _ _).trans_eq (by rw [mag_symmInterval])) ?_
  obtain ⟨y, hy, hym⟩ := exists_mem_abs_eq_mag Y
  rcases le_total 0 y with h | h
  · have hσ : -|s| ∈ symmInterval s := mem_symmInterval.2 (by rw [abs_neg, abs_abs])
    have := abs_le_mag (NonemptyInterval.sub_mem_sub _ _ hy hσ)
    rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg h (abs_nonneg s))] at this
    rw [← hym, abs_of_nonneg h]
    exact this
  · have hσ : |s| ∈ symmInterval s := mem_symmInterval.2 (by rw [abs_abs])
    have := abs_le_mag (NonemptyInterval.sub_mem_sub _ _ hy hσ)
    rw [abs_of_nonpos (by linarith [abs_nonneg s] : y - |s| ≤ 0)] at this
    rw [← hym, abs_of_nonpos h]
    linarith

/-- `|Y / a| = |Y| / ⟨a⟩` for `0 ∉ a`. -/
theorem mag_div_eq {Y a : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ a) :
    mag (div Y a) = mag Y / mig a := by
  refine le_antisymm (mag_div_le h0) ?_
  obtain ⟨y, hy, hym⟩ := exists_mem_abs_eq_mag Y
  obtain ⟨α, hα, hαm⟩ := exists_mem_abs_eq_mig a
  have := abs_le_mag (div_mem_div h0 hy hα)
  rwa [abs_div, hym, hαm] at this

/-- Symmetric intervals are ordered by their radii. -/
theorem symmInterval_le_symmInterval {s t : ℝ} (h : |s| ≤ |t|) : symmInterval s ≤ symmInterval t :=
  NonemptyInterval.le_def.2 ⟨neg_le_neg h, h⟩

/-- `(Y - P [-1, 1]) - Q [-1, 1] = Y - (|P| + |Q|) [-1, 1]`. -/
theorem sub_symmInterval_sub_symmInterval (Y : NonemptyInterval ℝ) (P Q : ℝ) :
    Y - symmInterval P - symmInterval Q = Y - symmInterval (|P| + |Q|) := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
    simp only [symmInterval, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
      abs_of_nonneg (add_nonneg (abs_nonneg P) (abs_nonneg Q))] <;> ring

/-- `Y - q [-1, 1] = Y + q [-1, 1]`. -/
theorem sub_symmInterval_eq_add (Y : NonemptyInterval ℝ) (q : ℝ) :
    Y - symmInterval q = Y + symmInterval q := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
    simp only [symmInterval, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
      NonemptyInterval.fst_add, NonemptyInterval.snd_add] <;> ring

/-- A sum of products with symmetric first factors is symmetric. -/
theorem sum_mul_eq_symmInterval {ι : Type*} {s : Finset ι} {F G : ι → NonemptyInterval ℝ}
    (hF : ∀ k ∈ s, F k = symmInterval (mag (F k))) :
    ∑ k ∈ s, mul (F k) (G k) = symmInterval (∑ k ∈ s, mag (F k) * mag (G k)) := by
  have : ∀ k ∈ s, mul (F k) (G k) = symmInterval (mag (F k) * mag (G k)) := fun k hk ↦ by
    conv_lhs => rw [hF k hk]
    rw [symmInterval_mul, abs_mag]
  rw [Finset.sum_congr rfl this, sum_symmInterval]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (mul_nonneg (mag_nonneg _) (mag_nonneg _))

/-- Splitting off the first index from a sum over `k ≠ j + 1`. -/
theorem sum_erase_succ_eq {n : ℕ} (f : Fin (n + 1) → ℝ) (j : Fin n) :
    ∑ k ∈ Finset.univ.erase j.succ, f k = f 0 + ∑ m ∈ Finset.univ.erase j, f m.succ := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Fin.sum_univ_succ]
  ring

/-- A sum over `k ≠ 0` is a sum over the successors. -/
theorem sum_erase_zero_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin (n + 1) → M) :
    ∑ k ∈ Finset.univ.erase 0, F k = ∑ m : Fin n, F m.succ := by
  rw [Fin.univ_succ, Finset.erase_cons, Finset.sum_map]
  rfl

/-! #### Gauss elimination for matrices with diagonal midpoint -/

variable {n : ℕ}

/-- If the off-diagonal entries of `A` have midpoint `0`, so do those of its Schur complement. -/
theorem schur_mid_eq_zero {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (NonemptyInterval ℝ)}
    (hmid : ∀ i k, i ≠ k → mid (A i k) = 0) (h0 : (0 : ℝ) ∉ A 0 0) {i k : Fin n} (hik : i ≠ k) :
    mid (schur A i k) = 0 := by
  have e1 := eq_symmInterval_of_mid_eq_zero (hmid i.succ k.succ (fun h ↦ hik (Fin.succ_inj.1 h)))
  have e2 := eq_symmInterval_of_mid_eq_zero (hmid i.succ 0 (Fin.succ_ne_zero i))
  have : schur A i k = A i.succ k.succ - mul (div (A i.succ 0) (A 0 0)) (A 0 k.succ) := rfl
  rw [this, e1, e2, div_symmInterval h0, symmInterval_mul, symmInterval_sub_symmInterval,
    mid_symmInterval]

/-- For an H-matrix whose off-diagonal entries have midpoint `0`, the Gauss inverse `x = Aᴳ b`
satisfies `x ⊆ J(x)` for the Jacobi operator; the core of [Neumaier, Theorem 4.5.11][Neumaier1990].
The proof is an induction through the Schur complement with Lemma 4.5.10
(`ConvexAnalysis.IntervalArith.le_div_sub_mul`), as Neumaier's. -/
theorem IsHMatrix.gaussInv_le_jacobiOp :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)},
    IsHMatrix A → (∀ i k, i ≠ k → mid (A i k) = 0) → ∀ b : Fin n → NonemptyInterval ℝ,
      gaussInv A b ≤ jacobiOp A b (gaussInv A b)
  | 0, _, _, _, _ => fun i ↦ i.elim0
  | n + 1, A, hA, hmid, b => by
    have h00 := hA.zero_notMem 0
    have ih := IsHMatrix.gaussInv_le_jacobiOp hA.schur
      (fun i k hik ↦ schur_mid_eq_zero hmid h00 hik) (schurRhs A b)
    set x := gaussInv A b with hx_def
    set x' := gaussInv (IntervalArith.schur A) (schurRhs A b) with hx'_def
    have hx : ∀ j, x j.succ = x' j := gaussInv_succ_tail A b
    have hsymm : ∀ i k, i ≠ k → A i k = symmInterval (mag (A i k)) := fun i k h ↦
      eq_symmInterval_of_mid_eq_zero (hmid i k h)
    have hx0 : x 0 = div (b 0 - ∑ m, mul (A 0 m.succ) (x' m)) (A 0 0) := gaussInv_succ_zero A b
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · refine le_of_eq (hx0.trans (congrArg (fun S ↦ div (b 0 - S) (A 0 0)) ?_))
      refine ((sum_erase_zero_eq (fun k ↦ mul (A 0 k) (x k))).trans
        (Finset.sum_congr rfl fun m _ ↦ ?_)).symm
      show mul (A 0 m.succ) (x' m) = mul (A 0 m.succ) (x m.succ)
      rw [hx m]
    · have h0S := hA.schur.zero_notMem j
      have h0A := hA.zero_notMem j.succ
      set c := mag (A j.succ 0) / mig (A 0 0) with hc
      have hc0 : 0 ≤ c := div_nonneg (mag_nonneg _) (mig_nonneg _)
      set P := c * mag (b 0) + ∑ k ∈ Finset.univ.erase j,
        (mag (A j.succ k.succ) + c * mag (A 0 k.succ)) * mag (x' k) with hP_def
      set q := c * mag (A 0 j.succ) with hq_def
      have hP0 : 0 ≤ P := add_nonneg (mul_nonneg hc0 (mag_nonneg _)) (Finset.sum_nonneg
        fun k _ ↦ mul_nonneg (add_nonneg (mag_nonneg _) (mul_nonneg hc0 (mag_nonneg _)))
          (mag_nonneg _))
      have hq0 : 0 ≤ q := mul_nonneg hc0 (mag_nonneg _)
      have hcm : ∀ Y, mag (mul (div (A j.succ 0) (A 0 0)) Y) ≤ c * mag Y := fun Y ↦
        (mag_mul_le _ _).trans (mul_le_mul_of_nonneg_right (mag_div_le h00) (mag_nonneg _))
      -- the reduced row is contained in `b_{j+1} - P [-1, 1]`
      have h1 : rowRhs (IntervalArith.schur A) (schurRhs A b) x' j ≤ b j.succ - symmInterval P := by
        have hT1 := hcm (b 0)
        have hT2 : mag (∑ k ∈ Finset.univ.erase j, mul (IntervalArith.schur A j k) (x' k)) ≤
            ∑ k ∈ Finset.univ.erase j, (mag (A j.succ k.succ) + c * mag (A 0 k.succ)) *
              mag (x' k) :=
          (mag_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (mag_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right ((mag_sub_le _ _).trans (add_le_add le_rfl (hcm _)))
              (mag_nonneg _)))
        calc rowRhs (IntervalArith.schur A) (schurRhs A b) x' j
            = b j.succ - mul (div (A j.succ 0) (A 0 0)) (b 0) -
                ∑ k ∈ Finset.univ.erase j, mul (IntervalArith.schur A j k) (x' k) := rfl
          _ ≤ b j.succ - symmInterval (mag (mul (div (A j.succ 0) (A 0 0)) (b 0))) -
                symmInterval (mag (∑ k ∈ Finset.univ.erase j,
                  mul (IntervalArith.schur A j k) (x' k))) :=
              sub_mono (sub_mono le_rfl (le_symmInterval_of_mag_le le_rfl))
                (le_symmInterval_of_mag_le le_rfl)
          _ = _ := sub_symmInterval_sub_symmInterval _ _ _
          _ ≤ b j.succ - symmInterval P := by
              refine sub_mono le_rfl (symmInterval_le_symmInterval ?_)
              rw [abs_mag, abs_mag, abs_of_nonneg (add_nonneg (mag_nonneg _) (mag_nonneg _)),
                abs_of_nonneg hP0]
              linarith
      have hx1 : x' j ≤ div (b j.succ - symmInterval P) (IntervalArith.schur A j j) :=
        (ih j).trans (div_mono h0S h1 le_rfl)
      have hSle : IntervalArith.schur A j j ≤ A j.succ j.succ + symmInterval q := by
        rw [← sub_symmInterval_eq_add]
        exact sub_mono le_rfl (le_symmInterval_of_mag_le (hcm _))
      have h45 := le_div_sub_mul h0S h0A hx1 hSle
      rw [symmInterval_mul, sub_symmInterval_sub_symmInterval] at h45
      -- the row `j + 1` of the Jacobi operator at `x`
      set R := ∑ k ∈ Finset.univ.erase j.succ, mag (A j.succ k) * mag (x k) with hR_def
      have hrow : rowRhs A b x j.succ = b j.succ - symmInterval R :=
        congrArg (b j.succ - ·) (sum_mul_eq_symmInterval fun k hk ↦
          hsymm _ _ (Finset.ne_of_mem_erase hk).symm)
      have hmx0 : mag (x 0) = (mag (b 0) + ∑ m, mag (A 0 m.succ) * mag (x' m)) / mig (A 0 0) := by
        rw [hx0, mag_div_eq h00, sum_mul_eq_symmInterval fun (m : Fin n) _ ↦
          hsymm _ _ (Fin.succ_ne_zero m).symm, mag_sub_symmInterval,
          abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg (mag_nonneg _) (mag_nonneg _))]
      have hRe : R = mag (A j.succ 0) * mag (x 0) +
          ∑ m ∈ Finset.univ.erase j, mag (A j.succ m.succ) * mag (x' m) := by
        rw [hR_def, sum_erase_succ_eq (fun k ↦ mag (A j.succ k) * mag (x k))]
        simp only [hx]
      have hsplit : ∑ m, mag (A 0 m.succ) * mag (x' m) =
          ∑ m ∈ Finset.univ.erase j, mag (A 0 m.succ) * mag (x' m) +
            mag (A 0 j.succ) * mag (x' j) := (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
      have hPe : P = c * mag (b 0) +
          ∑ m ∈ Finset.univ.erase j, mag (A j.succ m.succ) * mag (x' m) +
            c * ∑ m ∈ Finset.univ.erase j, mag (A 0 m.succ) * mag (x' m) := by
        rw [hP_def, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hkey : P + q * mag (x' j) ≤ R := by
        rw [hRe, hmx0, hsplit, hPe, hq_def, hc]
        have hm := hA.mig_pos 0
        field_simp
        ring_nf
        exact le_rfl
      have h6 : b j.succ - symmInterval (|P| + |q * mag (x' j)|) ≤ rowRhs A b x j.succ := by
        rw [hrow]
        refine sub_mono le_rfl (symmInterval_le_symmInterval ?_)
        rw [abs_of_nonneg hP0, abs_of_nonneg (mul_nonneg hq0 (mag_nonneg _)),
          abs_of_nonneg (add_nonneg hP0 (mul_nonneg hq0 (mag_nonneg _))),
          abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mag_nonneg _) (mag_nonneg _))]
        exact hkey
      rw [abs_of_nonneg hq0] at h45
      calc x j.succ = x' j := hx j
        _ ≤ _ := h45
        _ ≤ div (rowRhs A b x j.succ) (A j.succ j.succ) := div_mono h0A h6 le_rfl

/-- **Gauss inverse versus fixed point inverse** ([Neumaier, Theorem 4.5.11][Neumaier1990], (20)
there): for an H-matrix whose midpoint is diagonal, `Aᴳ b ⊆ Aᶠ b`. -/
theorem IsHMatrix.gaussInv_le_fixedPointInv {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)}
    (h : IsHMatrix A) (hmid : ∀ i k, i ≠ k → mid (A i k) = 0) (b : Fin n → NonemptyInterval ℝ) :
    gaussInv A b ≤ fixedPointInv A b h :=
  h.le_fixedPointInv (h.gaussInv_le_jacobiOp hmid b)

/-- **[Neumaier, Theorem 4.5.12][Neumaier1990], corrected**: if `C A` is strictly diagonally
dominant with `∑_{k ≠ i} |(CA)ᵢₖ| / ⟨(CA)ᵢᵢ⟩ ≤ β < 1` and, in addition, **the midpoint of `C A`
is diagonal**, then `rad Aᴴ b ≤ rad (C A)ᴳ (C b)` and the radii of `(C A)ᴳ (C b)` are at most
`(1 + β) / (1 - β)` times an upper bound `r` of the radii of `Aᴴ b`. Without the midpoint
condition the upper bound is false (`ConvexAnalysis.IntervalArith.not_forall_rad_gaussInv_le`);
Neumaier's proof passes to the matrix `B` with `Bᵢₖ = [-1, 1] (CA)ᵢₖ` off the diagonal and
applies Theorem 4.4.9 to it, which bounds `B`'s enclosure by the hull of `B`, not of `A`. The
midpoint condition holds for `C = (mid A)⁻¹` (Neumaier's (24)) in exact arithmetic. -/
theorem rad_gaussInv_le_of_mid_eq_zero {A : Matrix (Fin n) (Fin n) (NonemptyInterval ℝ)}
    {b : Fin n → NonemptyInterval ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (h : IsHMatrix (matMul (C.map .pure) A))
    (hmid : ∀ i k, i ≠ k → mid (matMul (C.map .pure) A i k) = 0) {β r : ℝ} (hβ : β < 1)
    (hdd : ∀ i, ∑ k ∈ Finset.univ.erase i, mag (matMul (C.map .pure) A i k) /
      mig (matMul (C.map .pure) A i i) ≤ β)
    (hr : ∀ k, rad (hull A b (isRegular_of_isHMatrix_matMul h) k) ≤ r) (i : Fin n) :
    rad (hull A b (isRegular_of_isHMatrix_matMul h) i) ≤
        rad (gaussInv (matMul (C.map .pure) A) (mulVec (C.map .pure) b) i) ∧
      rad (gaussInv (matMul (C.map .pure) A) (mulVec (C.map .pure) b) i) ≤
        (1 + β) / (1 - β) * r := by
  refine ⟨rad_le_rad (((hull_le_iff _).2 ((solutionSet_subset_solutionSet_matMul C).trans
    (h.hasTriangularDecomp.solutionSet_subset _))) i), ?_⟩
  exact (rad_le_rad (h.gaussInv_le_fixedPointInv hmid _ i)).trans
    (rad_fixedPointInv_matMul_le h hβ hdd hr i).2

/-! #### The counterexample -/


/-- The interval matrix `([2, 3], 1; 1, 2)` of the counterexample to
[Neumaier, Theorem 4.5.12][Neumaier1990]. -/
def counterexampleMatrix : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ) :=
  !![⟨(2, 3), by norm_num⟩, .pure 1; .pure 1, .pure 2]

/-- The thin right-hand side `(1, 2)` of the counterexample. -/
def counterexampleRhs : Fin 2 → NonemptyInterval ℝ := ![.pure 1, .pure 2]

/-- The Gauss inverse of the counterexample: `Aᴳ b = ([-1/18, 1/20], [9/10, 10/9])` (Schur
complement `2 - [1/3, 1/2] = [3/2, 5/3]`, reduced right-hand side `[3/2, 5/3]`). -/
theorem gaussInv_counterexample :
    gaussInv counterexampleMatrix counterexampleRhs =
      ![⟨(-1 / 18, 1 / 20), by norm_num⟩, ⟨(9 / 10, 10 / 9), by norm_num⟩] := by
  have h1 :
      gaussInv counterexampleMatrix counterexampleRhs 1 = ⟨(9 / 10, 10 / 9), by norm_num⟩ := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, gaussInv_succ_tail, gaussInv_succ_zero]
    refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
      norm_num [schur, schurRhs, counterexampleMatrix, counterexampleRhs, div, mul, inv,
        NonemptyInterval.mem_def, min_def, max_def]
  funext i
  fin_cases i
  · show gaussInv counterexampleMatrix counterexampleRhs 0 = _
    rw [gaussInv_succ_zero, Fin.sum_univ_one, ← gaussInv_succ_tail,
      show Fin.succ (0 : Fin 1) = 1 from rfl, h1]
    refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
      norm_num [counterexampleMatrix, counterexampleRhs, div, mul, inv,
        NonemptyInterval.mem_def, min_def, max_def]
  · exact h1

/-- The counterexample matrix is strictly diagonally dominant with ratio `1/2` in every row. -/
theorem counterexample_ratio (i : Fin 2) :
    ∑ k ∈ Finset.univ.erase i, mag (counterexampleMatrix i k) / mig (counterexampleMatrix i i) ≤
      1 / 2 := by
  fin_cases i <;>
    norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, counterexampleMatrix, mag, mig]

/-- The counterexample matrix is an H-matrix. -/
theorem isHMatrix_counterexample : IsHMatrix counterexampleMatrix := by
  refine IsStrictlyDiagDominant.isHMatrix fun i ↦ ?_
  fin_cases i <;>
    norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two, counterexampleMatrix, mag, mig]

/-- The solution set of the counterexample is the single point `(0, 1)`, so its hull is thin. -/
theorem hull_counterexample_le :
    hull counterexampleMatrix counterexampleRhs isHMatrix_counterexample.isRegular ≤
      ![.pure 0, .pure 1] := by
  refine (hull_le_iff _).2 fun x ⟨A, hA, hx⟩ ↦ ?_
  have h00 := hA 0 0
  have h01 := hA 0 1
  have h10 := hA 1 0
  have h11 := hA 1 1
  have e0 := (mem_box.1 hx) 0
  have e1 := (mem_box.1 hx) 1
  simp only [counterexampleMatrix, counterexampleRhs, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    NonemptyInterval.mem_pure, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00 h01 h10 h11 e0 e1
  rw [NonemptyInterval.mem_def] at h00
  rw [h01] at e0
  rw [h10, h11] at e1
  have hx1 : x 1 = 1 := by
    have : (2 * A 0 0 - 1) * (x 1 - 1) = 0 := by linear_combination A 0 0 * e1 - e0
    rcases mul_eq_zero.1 this with h | h
    · linarith [h00.1]
    · linarith
  have hx0 : x 0 = 0 := by linarith
  refine mem_box.2 fun i ↦ ?_
  fin_cases i
  · show x 0 ∈ NonemptyInterval.pure 0
    rw [hx0]
    exact NonemptyInterval.mem_pure_self 0
  · show x 1 ∈ NonemptyInterval.pure 1
    rw [hx1]
    exact NonemptyInterval.mem_pure_self 1

/-- **[Neumaier, Theorem 4.5.12][Neumaier1990] is false as stated.** Its bound (23),
`‖rad (C A)ᴳ (C b)‖ ≤ (1 + β) / (1 - β) ‖rad Aᴴ b‖`, fails for `C = I`,
`A = ([2, 3], 1; 1, 2)` (strictly diagonally dominant with `β = 1/2`) and `b = (1, 2)`: the
solution set is the single point `(0, 1)`, but `(Aᴳ b)₀ = [-1/18, 1/20]`. Here the bound is
stated with an upper bound `r` of the radii of `Aᴴ b`. The corrected statement, with the
additional hypothesis that `mid (C A)` is diagonal, is
`ConvexAnalysis.IntervalArith.rad_gaussInv_le_of_mid_eq_zero`. -/
theorem not_forall_rad_gaussInv_le :
    ¬ ∀ (A : Matrix (Fin 2) (Fin 2) (NonemptyInterval ℝ)) (b : Fin 2 → NonemptyInterval ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (β r : ℝ) (hA : IntervalArith.IsRegular A), β < 1 →
      (∀ i, ∑ k ∈ Finset.univ.erase i, mag (matMul (C.map .pure) A i k) /
        mig (matMul (C.map .pure) A i i) ≤ β) →
      (∀ k, rad (hull A b hA k) ≤ r) →
      ∀ i, rad (gaussInv (matMul (C.map .pure) A) (mulVec (C.map .pure) b) i) ≤
        (1 + β) / (1 - β) * r := by
  intro h
  have hr : ∀ k, rad (hull counterexampleMatrix counterexampleRhs
      isHMatrix_counterexample.isRegular k) ≤ 0 := fun k ↦ by
    have := rad_le_rad (hull_counterexample_le k)
    fin_cases k <;> exact this.trans_eq (rad_pure _)
  have := h counterexampleMatrix counterexampleRhs 1 (1 / 2) 0 _ (by norm_num)
    (by simpa only [one_map_pure_matMul] using counterexample_ratio) hr 0
  rw [one_map_pure_matMul, mulVec_one_map_pure, gaussInv_counterexample] at this
  norm_num [rad] at this

end GaussInverse

/-! ### Relation to the Hansen–Sengupta operator -/

section HansenSenguptaBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → ι → NonemptyInterval ℝ}
  {b : ι → NonemptyInterval ℝ} {X : ι → NonemptyInterval ℝ} {l : List ι}

/-- In a row with `0 ∉ Gᵢᵢ`, the Hansen–Sengupta step at `x₀ = 0` is the Gauss–Seidel row step
`Γ` for `G y = -b`. -/
theorem hansenSenguptaStep_zero_eq_gaussSeidelRow {i : ι} (h : (0 : ℝ) ∉ G i i) :
    hansenSenguptaStep G b 0 X i = gaussSeidelRow (Matrix.of G) (-b) X i := by
  rw [hansenSenguptaStep_of_zero_notMem h]
  unfold gaussSeidelRow
  simp only [Matrix.of_apply]
  rw [gaussSeidelHull_of_zero_notMem h, div_of_notMem h]
  have e : NonemptyInterval.pure ((0 : ι → ℝ) i) - mul (b i + ∑ j ∈ Finset.univ.erase i,
      mul (G i j) (X j - NonemptyInterval.pure ((0 : ι → ℝ) j))) (inv (G i i) h) =
      mul (rowRhs (Matrix.of G) (-b) X i) (inv (G i i) h) := by
    have hp : NonemptyInterval.pure (0 : ℝ) = 0 := rfl
    simp only [Pi.zero_apply, hp, zero_sub, sub_zero, rowRhs, Pi.neg_apply, ← mul_neg_left,
      neg_add', Matrix.of_apply]
  rw [e]

/-- **The Gauss–Seidel operator and the Hansen–Sengupta operator agree**: if no diagonal entry
`Gᵢᵢ` with `i ∈ l` contains `0`, then the Hansen–Sengupta operator with `x₀ = 0`
(`ConvexAnalysis.hansenSengupta`) is the Gauss–Seidel operator `Γ(G, -b, ·)` through `l`. For
general `x₀`, `H(x₀, X) = x₀ + Γ(G, -b, X - x₀)` ([Neumaier, Section 5.1][Neumaier1990], (14)
there); the translation is not formalized. -/
theorem hansenSengupta_zero_eq_gaussSeidelOp (h : ∀ i ∈ l, (0 : ℝ) ∉ G i i) :
    hansenSengupta G b 0 l X = gaussSeidelOp (Matrix.of G) (-b) l X := by
  induction l generalizing X with
  | nil => rfl
  | cons i l ih =>
    rw [hansenSengupta_cons, gaussSeidelOp_cons,
      hansenSenguptaStep_zero_eq_gaussSeidelRow (h i List.mem_cons_self)]
    cases gaussSeidelRow (Matrix.of G) (-b) X i with
    | none => rfl
    | some Y => exact ih (fun k hk ↦ h k (List.mem_cons_of_mem _ hk))

end HansenSenguptaBridge

end IntervalArith

end ConvexAnalysis
