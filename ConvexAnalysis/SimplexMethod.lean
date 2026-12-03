/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.BasicFeasible

/-!
# The simplex method

The revised simplex method of [NW, Section 13.3][NW] for the linear program `min c ⬝ᵥ x` s.t.
`A x = b`, `x ≥ 0`, with `A : Matrix m n ℝ`. A step starts from a basis `B` whose basic point
`x` is feasible. It computes the simplex multipliers `λ` with `Bᵀ λ = c_B` and the reduced costs
`s = c - Aᵀ λ` (pricing); if `s ≥ 0`, then `x` and `λ` are optimal for the primal and the dual.
Otherwise an entering index `q` with `s q < 0` gives the edge direction `w` (`A w = 0`, `w q = 1`,
`w = 0` outside `B ∪ {q}`; [NW]'s `d = B⁻¹ A_q` is `-w` on `B`). If `w ≥ 0`, the program is
unbounded along the ray `x + t w`. Otherwise the ratio test picks a leaving index `p` that
minimizes `x i / (-w i)` over `w i < 0`, and `B` is replaced by `B - {p} ∪ {q}`.

## Main definitions

* `ConvexAnalysis.simplexMultiplier A c B`: the simplex multipliers `λ`, `Bᵀ λ = c_B`
  [NW, (13.20)][NW].
* `ConvexAnalysis.reducedCost A c B`: the reduced costs `s = c - Aᵀ λ` [NW, (13.21)][NW].
* `ConvexAnalysis.edgeDir A B q`: the edge direction for the entering index `q`.
* `ConvexAnalysis.pivotRatio A b B q i`: the ratio `x i / (-w i)` of the ratio test.
* `ConvexAnalysis.IsSimplexPivot A b c B q p`: `q` and `p` are admissible entering and leaving
  indices at the feasible basis `B` ([NW, Procedure 13.1][NW]); `ConvexAnalysis.IsSimplexStep`
  is the resulting relation between bases.
* `ConvexAnalysis.phaseOneMatrix A b`, `ConvexAnalysis.phaseOneCost`,
  `ConvexAnalysis.phaseOneBasis`: the Phase-I program [NW, (13.40)][NW] and its initial basis.
* `ConvexAnalysis.IsBlandPivot`, `ConvexAnalysis.IsBlandStep`: the same under **Bland's rule**
  [Bland1977]: the entering index is the least index with negative reduced cost, the leaving
  index the least index among the minimizers of the ratio test.

## Main statements

* `ConvexAnalysis.IsLPBasis.dotProduct_basicPoint`: `c ⬝ᵥ x = b ⬝ᵥ λ` at every basis, the
  identity [NW, (13.5)][NW], which holds at every basis because `x_N = 0` and `s_B = 0`.
* `ConvexAnalysis.IsLPBasis.isMinOn_of_reducedCost_nonneg`: **the optimality test**, if `s ≥ 0`
  the basic point is optimal, `λ` is dual feasible and optimal, and the values agree.
* `ConvexAnalysis.IsLPBasis.not_bddBelow_of_edgeDir_nonneg`,
  `ConvexAnalysis.IsLPBasis.not_exists_vecMul_le_of_edgeDir_nonneg`: **the unboundedness test**,
  if `s q < 0` and `w ≥ 0`, the ray `x + t w`, `t ≥ 0`, is feasible
  (`ConvexAnalysis.IsLPBasis.add_smul_edgeDir_mem`), the objective is unbounded below and the
  dual is infeasible.
* `ConvexAnalysis.IsSimplexPivot.isLPBasis_insert_erase`,
  `ConvexAnalysis.IsSimplexPivot.basicPoint_insert_erase`,
  `ConvexAnalysis.IsSimplexPivot.nonneg_insert_erase`,
  `ConvexAnalysis.IsSimplexPivot.dotProduct_insert_erase`: **one step of the simplex method**:
  the new index set is a basis, its basic point is `x + t w` with `t = x p / (-w p) ≥ 0`
  [NW, (13.22)][NW], it is feasible, and the objective changes by `t s q ≤ 0` [NW, (13.24)][NW],
  strictly if `x p > 0`.
* `ConvexAnalysis.IsLPBasis.exists_isSimplexPivot`, `ConvexAnalysis.IsLPBasis.exists_isBlandPivot`:
  steps exist whenever neither test applies.
* `ConvexAnalysis.not_exists_isSimplexStep_seq`, `ConvexAnalysis.simplex_terminates`:
  **[NW, Theorem 13.4][NW]**, for a nondegenerate program the simplex method with any pivot rule
  has no infinite run, and a run that cannot be continued ends at a basic optimal point if the
  program is bounded below; `ConvexAnalysis.exists_reflTransGen_isSimplexStep`: some run from a
  feasible basis reaches one (through `ConvexAnalysis.exists_reflTransGen_of_not_exists_seq`).
* `ConvexAnalysis.not_exists_isBlandStep_seq`: **Bland's theorem** [Bland1977]: under
  Bland's rule the simplex method does not cycle, for every program.
* `ConvexAnalysis.exists_reflTransGen_isBlandStep`, `ConvexAnalysis.bland_terminates`: from every
  feasible basis Bland's rule reaches, in finitely many steps, a basis that passes the optimality
  test or the unboundedness test for its entering index, and stops there
  (`ConvexAnalysis.not_isBlandStep_of_test`); Bland's rule is deterministic
  (`ConvexAnalysis.IsBlandStep.unique`).
* `ConvexAnalysis.exists_isLPBasis_reducedCost_nonneg`: **existence of an optimal basis**, a
  feasible program with `A` of full row rank that is bounded below has a feasible basis with
  `s ≥ 0`; so its basic point and `λ` solve the primal and the dual (the proof of
  [NW, Theorem 13.2 (iii)][NW] and of strong duality by the simplex method).
* `ConvexAnalysis.phaseOne`: **Phase I** [NW, Section 13.5][NW], Bland's rule on the Phase-I
  program ends at a basic optimal point whose value is `0` iff the program is feasible, and then
  gives a feasible point.

## Implementation notes

A basis is a `Finset n` (`ConvexAnalysis.IsLPBasis`); the basic point, the multipliers and the
edge direction are the unique solutions of their linear systems, characterized by
`ConvexAnalysis.IsLPBasis.eq_basicPoint` and `ConvexAnalysis.IsLPBasis.eq_simplexMultiplier`, and
no basis matrix is formed. The ratio test runs over all `i` with `w i < 0`; these lie in `B`.

[NW, Theorem 13.4][NW] assumes that every basis is nondegenerate (Definition 13.1); here only
feasible bases are assumed nondegenerate, since the basis of [NW]'s definition is that of a basic
feasible point. Boundedness is needed only for the claim that the method ends at an optimal point:
the absence of infinite runs holds without it. [NW] discuss perturbation and lexicographic rules
against cycling, not Bland's rule. The proof of `ConvexAnalysis.not_exists_isBlandStep_seq` is the
classic argument for Bland's rule, in the revised form: on a cycle
every step is degenerate, so the basic point is constant; let `r` be the largest index that
enters and leaves the basis during the cycle, `i` a step at which `r` leaves (entering index
`q`, edge direction `w`) and `j` a step at which `r` enters (reduced costs `s`). Then
`s ⬝ᵥ w = s_i q < 0`, since `A w = 0`, so `s l w l < 0` for some `l`; `l` enters and leaves during
the cycle, `l ≠ r` by the signs of `s r` and `w r`, so `l < r`, and Bland's entering rule at `j`
gives `s l > 0`, `w l < 0`; then `l` ties with `r` in the degenerate ratio test at `i`,
against Bland's leaving rule.

Phase I stops at a feasible point of the original program; [NW]'s postprocessing, which drives
the artificial variables out of the final basis to obtain a basis of `A`, is not formalized (with
full row rank, `ConvexAnalysis.exists_isLPBasis_nonneg` gives a feasible basis from the feasible
point by theory). Not formalized either: the LU updates of Section 13.4, the pricing strategies
and the perturbation and lexicographic rules of Section 13.5, the dual simplex method and
presolving (Sections 13.6, 13.7), and an example of cycling without an anti-cycling rule.

[NW, Example 13.1][NW] has errors in the worked numbers; the pivots and the points are right,
and for the stated objective `-4 x₁ - 2 x₂` the run is a run of Bland's rule, ending at
`(11/3, 4/3, 0, 0)` with value `-52/3`. The printed multipliers, reduced costs and objective
values are those of the objective `-3 x₁ - 2 x₂`. At the second iteration the direction is
`d = (3/4, 1/4)` for both objectives, not `(3/2, -1/2)` (the printed step `x₂⁺ = 4/3` fits
`(3/4, 1/4)`). At the third iteration the printed `s₄ = 7/3` is wrong for both objectives: it is
`2/3` for `-3 x₁ - 2 x₂` and `4/3` for `-4 x₁ - 2 x₂`. `verify/NonVacuity.lean` checks the run for
the stated objective.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections
  13.3 and 13.5.
* [R. G. Bland, *New finite pivoting rules for the simplex method*][Bland1977], Math. Oper. Res.
  2 (1977), 103–107.

## Tags

linear programming, simplex method, reduced cost, ratio test, pivoting, degeneracy, cycling,
Bland's rule
-/

@[expose] public section

open Set Matrix

namespace ConvexAnalysis

variable {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)

/-! ### Simplex multipliers and reduced costs -/

variable {A} in
/-- A vector `y` with `(yᵀ A) j = 0` on a basis is `0`. -/
private theorem IsLPBasis.eq_zero_of_vecMul {B : Finset n} (hB : IsLPBasis A B) {y : m → ℝ}
    (hy : ∀ j ∈ B, (y ᵥ* A) j = 0) : y = 0 := by
  classical
  ext i
  obtain ⟨x, hx, hAx⟩ := (mem_span_col_image_iff A).1
    (hB.span_eq_top ▸ Submodule.mem_top (x := Pi.single i (1 : ℝ)))
  have h : y ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [dotProduct_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ B
    · simp [hy j hj]
    · simp [hx j hj]
  rw [hAx, dotProduct_single, mul_one] at h
  simpa using h

variable {A} in
/-- For a basis `B`, the system `Bᵀ y = c_B` has a unique solution. -/
theorem IsLPBasis.existsUnique_vecMul {B : Finset n} (hB : IsLPBasis A B) (c : n → ℝ) :
    ∃! y : m → ℝ, ∀ j ∈ B, (y ᵥ* A) j = c j := by
  let L : (m → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.funLeft ℝ ℝ ((↑) : B → n) ∘ₗ A.vecMulLinear
  have hL : ∀ y (j : B), L y j = (y ᵥ* A) j := fun _ _ ↦ rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact hB.eq_zero_of_vecMul fun j hj ↦ by simpa [hL] using congrFun hy ⟨j, hj⟩
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hB.1])).1 hinj
  obtain ⟨y, hy⟩ := hsurj fun j ↦ c j
  have hy' : ∀ j ∈ B, (y ᵥ* A) j = c j := fun j hj ↦ by simpa [hL] using congrFun hy ⟨j, hj⟩
  refine ⟨y, hy', fun y' hy'' ↦ sub_eq_zero.1 (hB.eq_zero_of_vecMul fun j hj ↦ ?_)⟩
  rw [sub_vecMul, Pi.sub_apply, hy'' j hj, hy' j hj, sub_self]

/-- The **simplex multipliers** of the basis `B` [NW, (13.20)][NW]: the solution `λ` of
`Bᵀ λ = c_B`, that is, `(λᵀ A) j = c j` for `j ∈ B`. -/
noncomputable def simplexMultiplier (B : Finset n) : m → ℝ :=
  Classical.epsilon fun y ↦ ∀ j ∈ B, (y ᵥ* A) j = c j

variable {A} in
/-- The simplex multipliers solve `Bᵀ λ = c_B`. -/
theorem IsLPBasis.vecMul_simplexMultiplier {B : Finset n} (hB : IsLPBasis A B) {j : n}
    (hj : j ∈ B) : (simplexMultiplier A c B ᵥ* A) j = c j :=
  Classical.epsilon_spec (hB.existsUnique_vecMul c).exists j hj

variable {A c} in
/-- A solution of `Bᵀ y = c_B` is the vector of simplex multipliers. -/
theorem IsLPBasis.eq_simplexMultiplier {B : Finset n} (hB : IsLPBasis A B) {y : m → ℝ}
    (hy : ∀ j ∈ B, (y ᵥ* A) j = c j) : y = simplexMultiplier A c B :=
  (hB.existsUnique_vecMul c).unique hy fun _ hj ↦ hB.vecMul_simplexMultiplier c hj

/-- The **reduced costs** of the basis `B` [NW, (13.21)][NW]: `s = c - Aᵀ λ` with the simplex
multipliers `λ`; they vanish on `B`. -/
noncomputable def reducedCost (B : Finset n) : n → ℝ :=
  c - simplexMultiplier A c B ᵥ* A

variable {A} in
/-- The reduced costs vanish on the basis. -/
theorem IsLPBasis.reducedCost_eq_zero {B : Finset n} (hB : IsLPBasis A B) {j : n} (hj : j ∈ B) :
    reducedCost A c B j = 0 := by
  rw [reducedCost, Pi.sub_apply, hB.vecMul_simplexMultiplier c hj, sub_self]

variable {A} in
/-- An index with nonzero reduced cost is not in the basis. -/
theorem IsLPBasis.notMem_of_reducedCost_ne_zero {B : Finset n} (hB : IsLPBasis A B) {j : n}
    (hj : reducedCost A c B j ≠ 0) : j ∉ B :=
  fun h ↦ hj (hB.reducedCost_eq_zero c h)

variable {A} in
/-- **Equal values at every basis**: the basic point and the simplex multipliers satisfy
`c ⬝ᵥ x = b ⬝ᵥ λ`. [NW, (13.5)][NW] derive this for a solution of the KKT conditions; it holds at
every basis because `s` vanishes on `B` (`s_B = 0`) and `x` outside `B` (`x_N = 0`). -/
theorem IsLPBasis.dotProduct_basicPoint {B : Finset n} (hB : IsLPBasis A B) :
    c ⬝ᵥ basicPoint A b B = b ⬝ᵥ simplexMultiplier A c B := by
  rw [← sub_eq_zero, lp_gap_eq A b c (hB.mulVec_basicPoint b)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j ∈ B
  · rw [show c j - (simplexMultiplier A c B ᵥ* A) j = reducedCost A c B j from rfl,
      hB.reducedCost_eq_zero c hj, zero_mul]
  · rw [hB.basicPoint_eq_zero b hj, mul_zero]

variable {A b c} in
/-- **The optimality test** [NW, Section 13.3][NW]: if the basic point of a basis is feasible and
the reduced costs are nonnegative, the basic point solves the primal program, the simplex
multipliers solve the dual program `max b ⬝ᵥ y` s.t. `yᵀ A ≤ c`, and the values agree. -/
theorem IsLPBasis.isMinOn_of_reducedCost_nonneg {B : Finset n} (hB : IsLPBasis A B)
    (hx : 0 ≤ basicPoint A b B) (hs : 0 ≤ reducedCost A c B) :
    simplexMultiplier A c B ᵥ* A ≤ c ∧
      c ⬝ᵥ basicPoint A b B = b ⬝ᵥ simplexMultiplier A c B ∧
      IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} (basicPoint A b B) ∧
      IsMaxOn (b ⬝ᵥ ·) {y | y ᵥ* A ≤ c} (simplexMultiplier A c B) := by
  have hdual : simplexMultiplier A c B ᵥ* A ≤ c := fun j ↦ sub_nonneg.1 (hs j)
  have heq := hB.dotProduct_basicPoint b c
  exact ⟨hdual, heq, lp_isMinOn_and_isMaxOn_of_eq A b c hx (hB.mulVec_basicPoint b) hdual heq⟩

/-! ### Edge directions -/

/-- The **edge direction** for the entering index `q` at the basis `B`: `w q = 1`,
`w j = -(B⁻¹ A_q) j` for `j ∈ B`, `w j = 0` otherwise, so that `A w = 0`. [NW]'s vector
`d = B⁻¹ A_q` [NW, (13.25)][NW] is `-w` on `B`, and the step (13.22) is `x + x_q⁺ w`. -/
noncomputable def edgeDir (B : Finset n) (q : n) : n → ℝ :=
  open Classical in fun j ↦ (if j = q then 1 else 0) - basicPoint A (A.col q) B j

variable {A} in
/-- The edge direction is `1` at the entering index. -/
theorem IsLPBasis.edgeDir_self {B : Finset n} (hB : IsLPBasis A B) {q : n} (hq : q ∉ B) :
    edgeDir A B q q = 1 := by
  simp [edgeDir, hB.basicPoint_eq_zero _ hq]

omit [Fintype m] in
/-- Away from the entering index, the edge direction is `-B⁻¹ A_q`. -/
theorem edgeDir_of_ne {B : Finset n} {q j : n} (hj : j ≠ q) :
    edgeDir A B q j = -basicPoint A (A.col q) B j := by
  simp [edgeDir, hj]

variable {A} in
/-- The edge direction vanishes outside `B ∪ {q}`. -/
theorem IsLPBasis.edgeDir_eq_zero {B : Finset n} (hB : IsLPBasis A B) {q j : n} (hj : j ∉ B)
    (hjq : j ≠ q) : edgeDir A B q j = 0 := by
  rw [edgeDir_of_ne A hjq, hB.basicPoint_eq_zero _ hj, neg_zero]

variable {A} in
/-- Outside the basis the edge direction is nonnegative. -/
theorem IsLPBasis.edgeDir_nonneg_of_notMem {B : Finset n} (hB : IsLPBasis A B) {q j : n}
    (hj : j ∉ B) : 0 ≤ edgeDir A B q j := by
  by_cases hjq : j = q
  · subst hjq
    rw [hB.edgeDir_self hj]
    exact zero_le_one
  · rw [hB.edgeDir_eq_zero hj hjq]

variable {A} in
/-- The edge direction lies in the kernel of `A`. -/
theorem IsLPBasis.mulVec_edgeDir {B : Finset n} (hB : IsLPBasis A B) (q : n) :
    A *ᵥ edgeDir A B q = 0 := by
  classical
  have h : edgeDir A B q = Pi.single q 1 - basicPoint A (A.col q) B := by
    ext j
    by_cases hj : j = q
    · subst hj; simp [edgeDir]
    · simp [edgeDir, hj]
  rw [h, mulVec_sub, mulVec_single_one, hB.mulVec_basicPoint, sub_self]

variable {A} in
/-- The edge direction is the unique `w` with `w q = 1`, `w = 0` outside `B ∪ {q}` and
`A w = 0`. -/
theorem IsLPBasis.eq_edgeDir {B : Finset n} (hB : IsLPBasis A B) {q : n} (hq : q ∉ B)
    {w : n → ℝ} (hwq : w q = 1) (hw : ∀ j ∉ B, j ≠ q → w j = 0) (hAw : A *ᵥ w = 0) :
    w = edgeDir A B q := by
  have h := eq_of_linearIndepOn_col A hB.2 (x := w - edgeDir A B q) (y := 0)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl) (by rw [mulVec_sub, hAw, hB.mulVec_edgeDir, sub_self,
      mulVec_zero])
  · exact sub_eq_zero.1 h
  · by_cases hjq : j = q
    · subst hjq
      simp [hwq, hB.edgeDir_self hj]
    · simp [hw j hj hjq, hB.edgeDir_eq_zero hj hjq]

variable {A c} in
/-- The reduced costs are `c - yᵀ A` for every solution `y` of `Bᵀ y = c_B`. -/
theorem IsLPBasis.reducedCost_eq {B : Finset n} (hB : IsLPBasis A B) {y : m → ℝ}
    (hy : ∀ j ∈ B, (y ᵥ* A) j = c j) : reducedCost A c B = c - y ᵥ* A := by
  rw [reducedCost, ← hB.eq_simplexMultiplier hy]

variable {A} in
/-- **The reduced cost is the slope along the edge** [NW, (13.24)][NW]: for every `y`,
`(c - yᵀ A) ⬝ᵥ w = s q`; in particular (`y = 0`) `c ⬝ᵥ w = s q`. -/
theorem IsLPBasis.dotProduct_edgeDir {B : Finset n} (hB : IsLPBasis A B) {q : n} (hq : q ∉ B)
    (y : m → ℝ) : (c - y ᵥ* A) ⬝ᵥ edgeDir A B q = reducedCost A c B q := by
  have hker : ∀ y : m → ℝ, (c - y ᵥ* A) ⬝ᵥ edgeDir A B q = c ⬝ᵥ edgeDir A B q := fun y ↦ by
    rw [sub_dotProduct, ← dotProduct_mulVec, hB.mulVec_edgeDir, dotProduct_zero, sub_zero]
  rw [hker, ← hker (simplexMultiplier A c B)]
  change reducedCost A c B ⬝ᵥ edgeDir A B q = _
  rw [dotProduct, Finset.sum_eq_single q (fun j _ hjq ↦ ?_) (by simp), hB.edgeDir_self hq,
    mul_one]
  by_cases hj : j ∈ B
  · rw [hB.reducedCost_eq_zero c hj, zero_mul]
  · rw [hB.edgeDir_eq_zero hj hjq, mul_zero]

variable {A b} in
/-- **The ray along a nonnegative edge direction is feasible**: if the basic point `x` of a basis
is feasible and `w ≥ 0`, then `x + t w` is feasible for every `t ≥ 0`. -/
theorem IsLPBasis.add_smul_edgeDir_mem {B : Finset n} (hB : IsLPBasis A B)
    (hx : 0 ≤ basicPoint A b B) {q : n} (hw : 0 ≤ edgeDir A B q) {t : ℝ} (ht : 0 ≤ t) :
    basicPoint A b B + t • edgeDir A B q ∈ {x | 0 ≤ x ∧ A *ᵥ x = b} :=
  ⟨add_nonneg hx (smul_nonneg ht hw), by
    rw [mulVec_add, mulVec_smul, hB.mulVec_edgeDir, smul_zero, add_zero, hB.mulVec_basicPoint]⟩

variable {A b c} in
/-- **The unboundedness test** [NW, Section 13.3][NW]: if the basic point of a basis is feasible,
`s q < 0` and the edge direction is nonnegative, then the objective is unbounded below on the
feasible set, along the feasible ray `x + t w` (`ConvexAnalysis.IsLPBasis.add_smul_edgeDir_mem`). -/
theorem IsLPBasis.not_bddBelow_of_edgeDir_nonneg {B : Finset n} (hB : IsLPBasis A B)
    (hx : 0 ≤ basicPoint A b B) {q : n} (hq : reducedCost A c B q < 0)
    (hw : 0 ≤ edgeDir A B q) : ¬BddBelow ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x = b}) := by
  rintro ⟨M, hM⟩
  have hqB := hB.notMem_of_reducedCost_ne_zero c hq.ne
  have hslope : c ⬝ᵥ edgeDir A B q = reducedCost A c B q := by
    simpa using hB.dotProduct_edgeDir c hqB 0
  set t := (c ⬝ᵥ basicPoint A b B - M + 1) / -reducedCost A c B q
  have hxM : M ≤ c ⬝ᵥ basicPoint A b B :=
    hM ⟨_, ⟨hx, hB.mulVec_basicPoint b⟩, rfl⟩
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have h := hM ⟨_, hB.add_smul_edgeDir_mem hx hw ht, rfl⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hslope] at h
  have e : t * -reducedCost A c B q = c ⬝ᵥ basicPoint A b B - M + 1 :=
    div_mul_cancel₀ _ (by linarith)
  linarith

variable {A b c} in
/-- Under the unboundedness test the dual program is infeasible. -/
theorem IsLPBasis.not_exists_vecMul_le_of_edgeDir_nonneg {B : Finset n} (hB : IsLPBasis A B)
    (hx : 0 ≤ basicPoint A b B) {q : n} (hq : reducedCost A c B q < 0)
    (hw : 0 ≤ edgeDir A B q) : ¬∃ y, y ᵥ* A ≤ c :=
  fun hd ↦ hB.not_bddBelow_of_edgeDir_nonneg hx hq hw (bddBelow_lp_of_dual_feasible A b c hd)

/-! ### One step of the simplex method -/

/-- The ratio `x i / (-w i)` of the ratio test for the entering index `q`
[NW, Procedure 13.1][NW]. -/
noncomputable def pivotRatio (B : Finset n) (q i : n) : ℝ :=
  basicPoint A b B i / -edgeDir A B q i

/-- **A pivot of the simplex method** [NW, Procedure 13.1][NW]: at the basis `B` with feasible
basic point, `q` is an admissible entering index (`s q < 0`) and `p` an admissible leaving index
(`w p < 0`, and `p` minimizes the ratio `x i / (-w i)` over the `i` with `w i < 0`). -/
structure IsSimplexPivot (B : Finset n) (q p : n) : Prop where
  /-- `B` is a basis. -/
  isLPBasis : IsLPBasis A B
  /-- The basic point of `B` is feasible. -/
  nonneg : 0 ≤ basicPoint A b B
  /-- The entering index has negative reduced cost. -/
  reducedCost_neg : reducedCost A c B q < 0
  /-- The basic variable `x p` decreases along the edge. -/
  edgeDir_neg : edgeDir A B q p < 0
  /-- The ratio test: `p` minimizes the ratio. -/
  pivotRatio_le : ∀ i, edgeDir A B q i < 0 → pivotRatio A b B q p ≤ pivotRatio A b B q i

namespace IsSimplexPivot

variable {A b c} {B : Finset n} {q p : n}

/-- The entering index is not in the basis. -/
theorem notMem (h : IsSimplexPivot A b c B q p) : q ∉ B :=
  h.isLPBasis.notMem_of_reducedCost_ne_zero c h.reducedCost_neg.ne

/-- The leaving index is in the basis. -/
theorem mem (h : IsSimplexPivot A b c B q p) : p ∈ B := by
  by_contra hp
  exact (h.isLPBasis.edgeDir_nonneg_of_notMem hp).not_gt h.edgeDir_neg

/-- The leaving index is not the entering index. -/
theorem ne (h : IsSimplexPivot A b c B q p) : p ≠ q :=
  fun e ↦ h.notMem (e ▸ h.mem)

/-- The step length `t = x p / (-w p)` is nonnegative. -/
theorem pivotRatio_nonneg (h : IsSimplexPivot A b c B q p) : 0 ≤ pivotRatio A b B q p :=
  div_nonneg (h.nonneg p) (neg_nonneg.2 h.edgeDir_neg.le)

variable [DecidableEq n]

/-- **The new index set is a basis**: the column `A.col q` is not in the span of the other
columns, because its representation in the basis `B` uses `A.col p` (`w p ≠ 0`). -/
theorem isLPBasis_insert_erase (h : IsSimplexPivot A b c B q p) :
    IsLPBasis A (insert q (B.erase p)) := by
  have hq' : q ∉ B.erase p := fun hq ↦ h.notMem (Finset.mem_of_mem_erase hq)
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hq', Finset.card_erase_of_mem h.mem, ← h.isLPBasis.1]
    have := Finset.card_pos.2 ⟨p, h.mem⟩
    omega
  · rw [Finset.coe_insert, linearIndepOn_insert fun h' ↦ hq' (Finset.mem_coe.1 h')]
    refine ⟨h.isLPBasis.2.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)), fun hspan ↦ ?_⟩
    obtain ⟨v, hv, hAv⟩ := (mem_span_col_image_iff A).1 hspan
    have hvB : ∀ j ∉ B, v j = 0 := fun j hj ↦
      hv j fun h' ↦ hj (Finset.mem_of_mem_erase (Finset.mem_coe.1 h'))
    have hvx := h.isLPBasis.eq_basicPoint hvB hAv
    have hw := h.edgeDir_neg
    rw [edgeDir_of_ne A h.ne, ← hvx, hv p (by simp)] at hw
    simp at hw

/-- **The new basic point** [NW, (13.22)][NW]: `x⁺ = x + t w` with the step length
`t = x p / (-w p)`. -/
theorem basicPoint_insert_erase (h : IsSimplexPivot A b c B q p) :
    basicPoint A b (insert q (B.erase p)) =
      basicPoint A b B + pivotRatio A b B q p • edgeDir A B q := by
  refine (h.isLPBasis_insert_erase.eq_basicPoint (fun j hj ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and_or, not_not] at hj
    obtain ⟨hjq, hjp | hjB⟩ := hj
    · subst hjp
      have hw := h.edgeDir_neg.ne
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pivotRatio]
      field_simp
      ring
    · rw [Pi.add_apply, Pi.smul_apply, h.isLPBasis.basicPoint_eq_zero b hjB,
        h.isLPBasis.edgeDir_eq_zero hjB hjq, smul_zero, add_zero]
  · rw [mulVec_add, mulVec_smul, h.isLPBasis.mulVec_edgeDir, smul_zero, add_zero,
      h.isLPBasis.mulVec_basicPoint]

/-- **The new basic point is feasible**, by the ratio test. -/
theorem nonneg_insert_erase (h : IsSimplexPivot A b c B q p) :
    0 ≤ basicPoint A b (insert q (B.erase p)) := by
  rw [h.basicPoint_insert_erase]
  intro j
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_or_ge (edgeDir A B q j) 0 with hj | hj
  · have h1 := h.pivotRatio_le j hj
    unfold pivotRatio at h1 ⊢
    rw [le_div_iff₀ (neg_pos.2 hj)] at h1
    linarith
  · exact add_nonneg (h.nonneg j) (mul_nonneg h.pivotRatio_nonneg hj)

/-- **The change of the objective** [NW, (13.24)][NW]: `c ⬝ᵥ x⁺ = c ⬝ᵥ x + t s q`. -/
theorem dotProduct_insert_erase (h : IsSimplexPivot A b c B q p) :
    c ⬝ᵥ basicPoint A b (insert q (B.erase p)) =
      c ⬝ᵥ basicPoint A b B + pivotRatio A b B q p * reducedCost A c B q := by
  rw [h.basicPoint_insert_erase, dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 2
  simpa using h.isLPBasis.dotProduct_edgeDir c h.notMem 0

/-- A simplex step does not increase the objective. -/
theorem dotProduct_insert_erase_le (h : IsSimplexPivot A b c B q p) :
    c ⬝ᵥ basicPoint A b (insert q (B.erase p)) ≤ c ⬝ᵥ basicPoint A b B := by
  rw [h.dotProduct_insert_erase]
  linarith [mul_nonpos_of_nonneg_of_nonpos h.pivotRatio_nonneg h.reducedCost_neg.le]

/-- A **nondegenerate step** (`x p > 0`) strictly decreases the objective. -/
theorem dotProduct_insert_erase_lt (h : IsSimplexPivot A b c B q p)
    (hp : 0 < basicPoint A b B p) :
    c ⬝ᵥ basicPoint A b (insert q (B.erase p)) < c ⬝ᵥ basicPoint A b B := by
  rw [h.dotProduct_insert_erase]
  have ht : 0 < pivotRatio A b B q p := div_pos hp (neg_pos.2 h.edgeDir_neg)
  linarith [mul_neg_of_pos_of_neg ht h.reducedCost_neg]

end IsSimplexPivot

/-- **A step of the simplex method**: `B'` arises from `B` by a pivot,
`B' = B - {p} ∪ {q}` [NW, Procedure 13.1][NW]. -/
def IsSimplexStep [DecidableEq n] (B B' : Finset n) : Prop :=
  ∃ q p, IsSimplexPivot A b c B q p ∧ B' = insert q (B.erase p)

/-- **A pivot under Bland's rule** [Bland1977]: the entering index is the least index with
negative reduced cost, and the leaving index is the least index among the minimizers of the ratio
test. -/
structure IsBlandPivot [LinearOrder n] (B : Finset n) (q p : n) : Prop
    extends IsSimplexPivot A b c B q p where
  /-- The entering index is the least index with negative reduced cost. -/
  le_of_reducedCost_neg : ∀ j, reducedCost A c B j < 0 → q ≤ j
  /-- The leaving index is the least minimizer of the ratio test. -/
  le_of_pivotRatio_eq : ∀ i, edgeDir A B q i < 0 →
    pivotRatio A b B q i = pivotRatio A b B q p → p ≤ i

/-- **A step of the simplex method under Bland's rule**. -/
def IsBlandStep [LinearOrder n] (B B' : Finset n) : Prop :=
  ∃ q p, IsBlandPivot A b c B q p ∧ B' = insert q (B.erase p)

variable {A b c}

/-- A Bland step is a simplex step (for any decidable equality on `n`, not only the one of the
linear order). -/
theorem IsBlandStep.isSimplexStep [LinearOrder n] [DecidableEq n] {B B' : Finset n}
    (h : IsBlandStep A b c B B') : IsSimplexStep A b c B B' := by
  obtain ⟨q, p, h, rfl⟩ := h
  exact ⟨q, p, h.toIsSimplexPivot, by congr!⟩

/-- **Bland's rule is deterministic**: at a basis there is at most one Bland pivot. -/
theorem IsBlandPivot.unique [LinearOrder n] {B : Finset n} {q p q' p' : n}
    (h : IsBlandPivot A b c B q p) (h' : IsBlandPivot A b c B q' p') : q = q' ∧ p = p' := by
  obtain rfl : q = q' := le_antisymm (h.le_of_reducedCost_neg q' h'.reducedCost_neg)
    (h'.le_of_reducedCost_neg q h.reducedCost_neg)
  have hr : pivotRatio A b B q p = pivotRatio A b B q p' :=
    le_antisymm (h.pivotRatio_le p' h'.edgeDir_neg) (h'.pivotRatio_le p h.edgeDir_neg)
  exact ⟨rfl, le_antisymm (h.le_of_pivotRatio_eq p' h'.edgeDir_neg hr.symm)
    (h'.le_of_pivotRatio_eq p h.edgeDir_neg hr)⟩

/-- **Bland's rule is deterministic**: a basis has at most one successor under Bland's rule. -/
theorem IsBlandStep.unique [LinearOrder n] {B B' B'' : Finset n} (h : IsBlandStep A b c B B')
    (h' : IsBlandStep A b c B B'') : B' = B'' := by
  obtain ⟨q, p, hp, rfl⟩ := h
  obtain ⟨q', p', hp', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := hp.unique hp'
  rfl

/-- **Pivots exist** whenever `s q < 0` and the unboundedness test fails. -/
theorem IsLPBasis.exists_isSimplexPivot {B : Finset n} (hB : IsLPBasis A B)
    (hx : 0 ≤ basicPoint A b B) {q : n} (hq : reducedCost A c B q < 0)
    (hw : ¬0 ≤ edgeDir A B q) : ∃ p, IsSimplexPivot A b c B q p := by
  classical
  have hT : (Finset.univ.filter fun i ↦ edgeDir A B q i < 0).Nonempty := by
    simp only [Pi.le_def, Pi.zero_apply, not_forall, not_le] at hw
    obtain ⟨i, hi⟩ := hw
    exact ⟨i, by simpa using hi⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (pivotRatio A b B q) hT
  exact ⟨p, hB, hx, hq, (Finset.mem_filter.1 hp).2, fun i hi ↦ hmin i (by simpa using hi)⟩

/-- **Bland pivots exist** whenever the entering index `q` of Bland's rule (the least index with
negative reduced cost) fails the unboundedness test. -/
theorem IsLPBasis.exists_isBlandPivot [LinearOrder n] {B : Finset n} (hB : IsLPBasis A B)
    (hx : 0 ≤ basicPoint A b B) {q : n} (hq : reducedCost A c B q < 0)
    (hqle : ∀ j, reducedCost A c B j < 0 → q ≤ j) (hw : ¬0 ≤ edgeDir A B q) :
    ∃ p, IsBlandPivot A b c B q p := by
  classical
  obtain ⟨p₀, hp₀⟩ := hB.exists_isSimplexPivot hx hq hw
  set T := Finset.univ.filter fun i ↦
    edgeDir A B q i < 0 ∧ pivotRatio A b B q i = pivotRatio A b B q p₀
  have hT : T.Nonempty := ⟨p₀, by simpa [T] using hp₀.edgeDir_neg⟩
  have hpT := Finset.mem_filter.1 (T.min'_mem hT)
  refine ⟨T.min' hT, ⟨hB, hx, hq, hpT.2.1, fun i hi ↦ ?_⟩, hqle, fun i hi hieq ↦ ?_⟩
  · rw [hpT.2.2]
    exact hp₀.pivotRatio_le i hi
  · exact T.min'_le i (by simp [T, hi, hieq, hpT.2.2])

/-! ### Termination -/

/-- **[NW, Theorem 13.4][NW], no infinite runs**: if every feasible basis is nondegenerate
(its basic point is positive on the basis, [NW, Definition 13.1][NW]), there is no infinite
sequence of simplex steps, whatever the pivot rule: each step strictly decreases the objective,
so no basis repeats, and there are finitely many. -/
theorem not_exists_isSimplexStep_seq [DecidableEq n]
    (hnd : ∀ B, IsLPBasis A B → 0 ≤ basicPoint A b B → ∀ i ∈ B, 0 < basicPoint A b B i) :
    ¬∃ B : ℕ → Finset n, ∀ k, IsSimplexStep A b c (B k) (B (k + 1)) := by
  rintro ⟨B, hB⟩
  choose q p hpiv hBeq using hB
  have hanti : StrictAnti fun k ↦ c ⬝ᵥ basicPoint A b (B k) := strictAnti_nat_of_succ_lt
    fun k ↦ by
      rw [hBeq k]
      exact (hpiv k).dotProduct_insert_erase_lt
        (hnd _ (hpiv k).isLPBasis (hpiv k).nonneg _ (hpiv k).mem)
  exact not_injective_infinite_finite B fun k k' h ↦ hanti.injective (by simp only [h])

/-- **Runs of a terminating process reach a terminal state**: if the relation `r` admits no
infinite chain `a 0 → a 1 → ⋯`, and from every state satisfying `P` either `Q` holds or an
`r`-step leads to a state satisfying `P`, then from every `P`-state some finite run of `r`-steps
reaches a state satisfying `P` and `Q`. (The no-chain hypothesis says that `flip r` is
well-founded.) -/
theorem exists_reflTransGen_of_not_exists_seq {α : Type*} {r : α → α → Prop}
    (P Q : α → Prop) (hr : ¬∃ f : ℕ → α, ∀ k, r (f k) (f (k + 1)))
    (hstep : ∀ a, P a → Q a ∨ ∃ a', r a a' ∧ P a') {a₀ : α} (h₀ : P a₀) :
    ∃ a, Relation.ReflTransGen r a₀ a ∧ P a ∧ Q a := by
  have hwf : WellFounded (flip r) :=
    wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ ↦ hr ⟨f, hf⟩⟩
  refine hwf.induction (C := fun a ↦ P a → ∃ a', Relation.ReflTransGen r a a' ∧ P a' ∧ Q a')
    a₀ (fun a ih ha ↦ ?_) h₀
  rcases hstep a ha with hQ | ⟨a', hra, hP'⟩
  · exact ⟨a, .refl, ha, hQ⟩
  · obtain ⟨a'', h1, h2, h3⟩ := ih a' hra hP'
    exact ⟨a'', .head hra h1, h2, h3⟩

/-- Simplex steps preserve feasible bases. -/
theorem IsSimplexStep.isLPBasis_nonneg [DecidableEq n] {B B' : Finset n}
    (h : IsSimplexStep A b c B B') : IsLPBasis A B' ∧ 0 ≤ basicPoint A b B' := by
  obtain ⟨q, p, h, rfl⟩ := h
  exact ⟨h.isLPBasis_insert_erase, h.nonneg_insert_erase⟩

/-- Runs of simplex steps from a feasible basis stay at feasible bases. -/
theorem isLPBasis_nonneg_of_reflTransGen [DecidableEq n] {B₀ B : Finset n}
    (h₀ : IsLPBasis A B₀) (hx₀ : 0 ≤ basicPoint A b B₀)
    (h : Relation.ReflTransGen (IsSimplexStep A b c) B₀ B) :
    IsLPBasis A B ∧ 0 ≤ basicPoint A b B := by
  induction h with
  | refl => exact ⟨h₀, hx₀⟩
  | tail _ hstep _ => exact hstep.isLPBasis_nonneg

/-- **A run that cannot be continued passes a test**: at a feasible basis admitting no simplex step,
either `s ≥ 0` (the optimality test) or some `q` with `s q < 0` has `w ≥ 0` (the unboundedness
test). -/
theorem IsLPBasis.reducedCost_nonneg_or_of_forall_not_isSimplexStep [DecidableEq n]
    {B : Finset n} (hB : IsLPBasis A B) (hx : 0 ≤ basicPoint A b B)
    (h : ∀ B', ¬IsSimplexStep A b c B B') :
    0 ≤ reducedCost A c B ∨ ∃ q, reducedCost A c B q < 0 ∧ 0 ≤ edgeDir A B q := by
  by_contra hno
  push Not at hno
  obtain ⟨hs, hw⟩ := hno
  simp only [Pi.le_def, Pi.zero_apply, not_forall, not_le] at hs
  obtain ⟨q, hq⟩ := hs
  obtain ⟨p, hp⟩ := hB.exists_isSimplexPivot hx hq (hw q hq)
  exact h _ ⟨q, p, hp, rfl⟩

/-- **[NW, Theorem 13.4][NW]**: for a nondegenerate program that is bounded below, the simplex
method with any pivot rule, started at a feasible basis `B₀`, has no infinite run, and every run
that cannot be continued ends at a basic optimal point (with `s ≥ 0`). -/
theorem simplex_terminates [DecidableEq n]
    (hnd : ∀ B, IsLPBasis A B → 0 ≤ basicPoint A b B → ∀ i ∈ B, 0 < basicPoint A b B i)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x = b})) {B₀ : Finset n}
    (h₀ : IsLPBasis A B₀) (hx₀ : 0 ≤ basicPoint A b B₀) :
    (¬∃ B : ℕ → Finset n, ∀ k, IsSimplexStep A b c (B k) (B (k + 1))) ∧
      ∀ B, Relation.ReflTransGen (IsSimplexStep A b c) B₀ B →
        (∀ B', ¬IsSimplexStep A b c B B') →
        0 ≤ reducedCost A c B ∧
          IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} (basicPoint A b B) := by
  refine ⟨not_exists_isSimplexStep_seq hnd, fun B hrun hend ↦ ?_⟩
  obtain ⟨hB, hx⟩ := isLPBasis_nonneg_of_reflTransGen h₀ hx₀ hrun
  rcases hB.reducedCost_nonneg_or_of_forall_not_isSimplexStep hx hend with hs | ⟨q, hq, hw⟩
  · exact ⟨hs, (hB.isMinOn_of_reducedCost_nonneg hx hs).2.2.1⟩
  · exact absurd hbdd (hB.not_bddBelow_of_edgeDir_nonneg hx hq hw)

/-- **[NW, Theorem 13.4][NW], reaching form**: for a nondegenerate program that is bounded below,
some run of simplex steps from a feasible basis `B₀` reaches a basic optimal point with
`s ≥ 0`. -/
theorem exists_reflTransGen_isSimplexStep [DecidableEq n]
    (hnd : ∀ B, IsLPBasis A B → 0 ≤ basicPoint A b B → ∀ i ∈ B, 0 < basicPoint A b B i)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x = b})) {B₀ : Finset n}
    (h₀ : IsLPBasis A B₀) (hx₀ : 0 ≤ basicPoint A b B₀) :
    ∃ B, Relation.ReflTransGen (IsSimplexStep A b c) B₀ B ∧ IsLPBasis A B ∧
      0 ≤ basicPoint A b B ∧ 0 ≤ reducedCost A c B ∧
      IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} (basicPoint A b B) := by
  obtain ⟨B, hrun, ⟨hB, hx⟩, hs⟩ := exists_reflTransGen_of_not_exists_seq
    (r := IsSimplexStep A b c) (fun B ↦ IsLPBasis A B ∧ 0 ≤ basicPoint A b B)
    (fun B ↦ 0 ≤ reducedCost A c B) (not_exists_isSimplexStep_seq hnd) (fun B ⟨hB, hx⟩ ↦ by
      by_cases hs : 0 ≤ reducedCost A c B
      · exact Or.inl hs
      simp only [Pi.le_def, Pi.zero_apply, not_forall, not_le] at hs
      obtain ⟨q, hq⟩ := hs
      by_cases hw : 0 ≤ edgeDir A B q
      · exact absurd hbdd (hB.not_bddBelow_of_edgeDir_nonneg hx hq hw)
      obtain ⟨p, hp⟩ := hB.exists_isSimplexPivot hx hq hw
      exact Or.inr ⟨_, ⟨q, p, hp, rfl⟩, hp.isLPBasis_insert_erase, hp.nonneg_insert_erase⟩)
    ⟨h₀, hx₀⟩
  exact ⟨B, hrun, hB, hx, hs, (hB.isMinOn_of_reducedCost_nonneg hx hs).2.2.1⟩

/-- If `Q` holds at `k₁` and fails at `k₂ ≥ k₁`, it fails right after some `i` where it holds. -/
private theorem exists_and_not_succ {Q : ℕ → Prop} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h₁ : Q k₁)
    (h₂ : ¬Q k₂) : ∃ i, Q i ∧ ¬Q (i + 1) := by
  induction k₂, hle using Nat.le_induction with
  | base => exact absurd h₁ h₂
  | succ k _ ih =>
    by_cases hQ : Q k
    · exact ⟨k, hQ, h₂⟩
    · exact ih hQ

/-- Bland's rule admits no periodic run. -/
private theorem not_isBlandStep_periodic [LinearOrder n] {C : ℕ → Finset n} {P : ℕ} (hP : 0 < P)
    (hper : ∀ k, C (k + P) = C k) (hC : ∀ k, IsBlandStep A b c (C k) (C (k + 1))) : False := by
  classical
  choose q p hpiv hCeq using hC
  set x : ℕ → n → ℝ := fun k ↦ basicPoint A b (C k) with hxdef
  have hxs : ∀ k, x (k + 1) =
      x k + pivotRatio A b (C k) (q k) (p k) • edgeDir A (C k) (q k) := fun k ↦ by
    simp only [x]
    rw [hCeq k]
    exact (hpiv k).basicPoint_insert_erase
  have hf : ∀ k, c ⬝ᵥ x (k + 1) =
      c ⬝ᵥ x k + pivotRatio A b (C k) (q k) (p k) * reducedCost A c (C k) (q k) := fun k ↦ by
    simp only [x]
    rw [hCeq k]
    exact (hpiv k).dotProduct_insert_erase
  have hanti : Antitone fun k ↦ c ⬝ᵥ x k := antitone_nat_of_succ_le fun k ↦ by
    simp only [x]
    rw [hCeq k]
    exact (hpiv k).dotProduct_insert_erase_le
  have hxper : ∀ k, x (k + P) = x k := fun k ↦ by simp only [x, hper]
  -- every step of the cycle is degenerate, so the basic point is constant
  have hconst : ∀ k, c ⬝ᵥ x (k + 1) = c ⬝ᵥ x k := fun k ↦
    le_antisymm (hanti (Nat.le_succ k)) (by rw [← hxper k]; exact hanti (by omega))
  have hzero : ∀ k, pivotRatio A b (C k) (q k) (p k) = 0 := fun k ↦ by
    have h1 := hf k
    rw [hconst k] at h1
    exact (mul_eq_zero.1 (by linarith)).resolve_right (hpiv k).reducedCost_neg.ne
  have hx0 : ∀ k, x k = x 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hxs, hzero, zero_smul, add_zero, ih]
  have hout : ∀ k l, l ∉ C k → x 0 l = 0 := fun k l hl ↦ by
    rw [← hx0 k]
    exact (hpiv k).isLPBasis.basicPoint_eq_zero b hl
  -- the indices that enter and leave during the cycle, and the largest of them
  set F := Finset.univ.filter fun l ↦ (∃ k, l ∈ C k) ∧ ∃ k, l ∉ C k
  have hq0 : q 0 ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨1, by rw [hCeq 0]; exact Finset.mem_insert_self _ _⟩, ⟨0, (hpiv 0).notMem⟩⟩
  set r := F.max' ⟨_, hq0⟩
  have hrF : r ∈ F := F.max'_mem _
  have hperj : ∀ j k, C (k + P * j) = C k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro k; rw [mul_add, mul_one, ← add_assoc, hper, ih]
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := (Finset.mem_filter.1 hrF).2
  -- a step `i` at which `r` leaves and a step `j` at which `r` enters
  obtain ⟨i, hri, hri'⟩ := exists_and_not_succ (Q := fun k ↦ r ∈ C k)
    (k₂ := k₂ + P * (k₁ + 1)) (by nlinarith) hk₁ (by simpa [hperj] using hk₂)
  obtain ⟨j, hrj, hrj'⟩ := exists_and_not_succ (Q := fun k ↦ r ∉ C k)
    (k₂ := k₁ + P * (k₂ + 1)) (by nlinarith) hk₂ (by simpa [hperj] using hk₁)
  have hpi : p i = r := by
    rw [hCeq i] at hri'
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and_or, not_not] at hri'
    exact (hri'.2.resolve_right (not_not.2 hri)).symm
  have hqj : q j = r := by
    simp only [not_not] at hrj'
    rw [hCeq j, Finset.mem_insert, Finset.mem_erase] at hrj'
    exact (hrj'.resolve_right fun h ↦ hrj h.2).symm
  set w := edgeDir A (C i) (q i)
  set s := reducedCost A c (C j)
  have hsw : s ⬝ᵥ w < 0 := by
    rw [show s = c - simplexMultiplier A c (C j) ᵥ* A from rfl,
      (hpiv i).isLPBasis.dotProduct_edgeDir c (hpiv i).notMem]
    exact (hpiv i).reducedCost_neg
  obtain ⟨l, hl⟩ : ∃ l, s l * w l < 0 := by
    by_contra h
    push Not at h
    exact hsw.not_ge (Finset.sum_nonneg fun l _ ↦ h l)
  have hlj : l ∉ C j := fun h ↦ by
    rw [show s l = 0 from (hpiv j).isLPBasis.reducedCost_eq_zero c h, zero_mul] at hl
    exact lt_irrefl _ hl
  have hli : l ∈ C i ∨ l = q i := by
    by_contra h
    push Not at h
    rw [show w l = 0 from (hpiv i).isLPBasis.edgeDir_eq_zero h.1 h.2, mul_zero] at hl
    exact lt_irrefl _ hl
  have hlF : l ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, j, hlj⟩
    rcases hli with h | h
    · exact ⟨i, h⟩
    · exact ⟨i + 1, by rw [hCeq i, h]; exact Finset.mem_insert_self _ _⟩
  have hlr : l ≤ r := F.le_max' l hlF
  have hlr' : l ≠ r := by
    intro e
    have h1 : s l < 0 := by
      rw [e, ← hqj]
      exact (hpiv j).reducedCost_neg
    have h2 : w l < 0 := by
      rw [e, ← hpi]
      exact (hpiv i).edgeDir_neg
    linarith [mul_pos_of_neg_of_neg h1 h2]
  have hsl : 0 ≤ s l := by
    by_contra h
    push Not at h
    have := (hpiv j).le_of_reducedCost_neg l h
    rw [hqj] at this
    exact hlr' (le_antisymm hlr this)
  have hwl : w l < 0 := by
    by_contra h
    push Not at h
    exact hl.not_ge (mul_nonneg hsl h)
  -- `l` ties with `r` in the degenerate ratio test at step `i`
  have hratio : pivotRatio A b (C i) (q i) l = pivotRatio A b (C i) (q i) (p i) := by
    obtain ⟨-, k, hk⟩ := (Finset.mem_filter.1 hlF).2
    have e1 : basicPoint A b (C i) l = 0 := by
      rw [show basicPoint A b (C i) = x i from rfl, hx0 i]
      exact hout k l hk
    rw [hzero i, pivotRatio, e1, zero_div]
  have := (hpiv i).le_of_pivotRatio_eq l hwl hratio
  rw [hpi] at this
  exact hlr' (le_antisymm hlr this)

/-- **Bland's theorem** [Bland1977]: under Bland's rule the simplex method
does not cycle; there is no infinite sequence of Bland steps, for every `A`, `b`, `c` and every
linear order of the indices. -/
theorem not_exists_isBlandStep_seq [LinearOrder n] :
    ¬∃ B : ℕ → Finset n, ∀ k, IsBlandStep A b c (B k) (B (k + 1)) := by
  rintro ⟨B, hB⟩
  obtain ⟨a, a', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite B
  wlog hlt : a < a' generalizing a a'
  · exact this a' a hne.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  obtain ⟨P, rfl⟩ : ∃ P, a' = a + P := ⟨a' - a, by omega⟩
  have hP : 0 < P := by omega
  refine not_isBlandStep_periodic (A := A) (b := b) (c := c) (C := fun k ↦ B (a + k % P)) hP
    (fun k ↦ by simp)
    fun k ↦ ?_
  have hsucc : B (a + (k + 1) % P) = B (a + k % P + 1) := by
    rw [← Nat.mod_add_mod]
    rcases Nat.lt_or_ge (k % P + 1) P with h | h
    · rw [Nat.mod_eq_of_lt h, add_assoc]
    · have h' : k % P + 1 = P := le_antisymm (Nat.mod_lt k hP) h
      rw [h', Nat.mod_self, add_zero, heq, add_assoc, h']
  change IsBlandStep A b c (B (a + k % P)) (B (a + (k + 1) % P))
  rw [hsucc]
  exact hB _

/-- A basis that passes the optimality test, or the unboundedness test for the entering index of
Bland's rule, admits no Bland step: Bland's rule stops there. -/
theorem not_isBlandStep_of_test [LinearOrder n] {B B' : Finset n}
    (h : 0 ≤ reducedCost A c B ∨ ∃ q, reducedCost A c B q < 0 ∧
      (∀ j, reducedCost A c B j < 0 → q ≤ j) ∧ 0 ≤ edgeDir A B q) :
    ¬IsBlandStep A b c B B' := by
  rintro ⟨q', p, hp, -⟩
  rcases h with hs | ⟨q, hq, hqle, hw⟩
  · exact (hs q').not_gt hp.reducedCost_neg
  · obtain rfl : q' = q := le_antisymm (hp.le_of_reducedCost_neg q hq)
      (hqle q' hp.reducedCost_neg)
    exact (hw p).not_gt hp.edgeDir_neg

/-- **Finite termination under Bland's rule**: from every feasible basis, Bland's rule reaches in
finitely many steps a feasible basis that passes the optimality test (`s ≥ 0`) or the
unboundedness test (`s q < 0` and `w ≥ 0` for the entering index `q` of Bland's rule, the least
index with negative reduced cost); there Bland's rule stops
(`ConvexAnalysis.not_isBlandStep_of_test`). -/
theorem exists_reflTransGen_isBlandStep [LinearOrder n] {B₀ : Finset n} (h₀ : IsLPBasis A B₀)
    (hx₀ : 0 ≤ basicPoint A b B₀) :
    ∃ B, Relation.ReflTransGen (IsBlandStep A b c) B₀ B ∧ IsLPBasis A B ∧
      0 ≤ basicPoint A b B ∧
      (0 ≤ reducedCost A c B ∨ ∃ q, reducedCost A c B q < 0 ∧
        (∀ j, reducedCost A c B j < 0 → q ≤ j) ∧ 0 ≤ edgeDir A B q) ∧
      ∀ B', ¬IsBlandStep A b c B B' := by
  classical
  have hstep : ∀ B, IsLPBasis A B ∧ 0 ≤ basicPoint A b B →
      (0 ≤ reducedCost A c B ∨ ∃ q, reducedCost A c B q < 0 ∧
        (∀ j, reducedCost A c B j < 0 → q ≤ j) ∧ 0 ≤ edgeDir A B q) ∨
      ∃ B', IsBlandStep A b c B B' ∧ IsLPBasis A B' ∧ 0 ≤ basicPoint A b B' := by
    rintro B ⟨hB, hx⟩
    by_cases hs : 0 ≤ reducedCost A c B
    · exact Or.inl (Or.inl hs)
    have hT : (Finset.univ.filter fun j ↦ reducedCost A c B j < 0).Nonempty := by
      simp only [Pi.le_def, Pi.zero_apply, not_forall, not_le] at hs
      obtain ⟨j, hj⟩ := hs
      exact ⟨j, by simpa using hj⟩
    set q := (Finset.univ.filter fun j ↦ reducedCost A c B j < 0).min' hT
    have hq : reducedCost A c B q < 0 := (Finset.mem_filter.1 (Finset.min'_mem _ hT)).2
    have hqle : ∀ j, reducedCost A c B j < 0 → q ≤ j := fun j hj ↦
      Finset.min'_le _ j (by simpa using hj)
    by_cases hw : 0 ≤ edgeDir A B q
    · exact Or.inl (Or.inr ⟨q, hq, hqle, hw⟩)
    obtain ⟨p, hp⟩ := hB.exists_isBlandPivot hx hq hqle hw
    exact Or.inr ⟨_, ⟨q, p, hp, rfl⟩, hp.isLPBasis_insert_erase, hp.nonneg_insert_erase⟩
  obtain ⟨B, hrun, ⟨hB, hx⟩, hQ⟩ := exists_reflTransGen_of_not_exists_seq
    (r := IsBlandStep A b c) (fun B ↦ IsLPBasis A B ∧ 0 ≤ basicPoint A b B)
    (fun B ↦ 0 ≤ reducedCost A c B ∨ ∃ q, reducedCost A c B q < 0 ∧
      (∀ j, reducedCost A c B j < 0 → q ≤ j) ∧ 0 ≤ edgeDir A B q)
    not_exists_isBlandStep_seq hstep ⟨h₀, hx₀⟩
  exact ⟨B, hrun, hB, hx, hQ, fun B' ↦ not_isBlandStep_of_test hQ⟩

/-- **The simplex method with Bland's rule terminates** [Bland1977], in the
form of [NW, Theorem 13.4][NW] without nondegeneracy: it has no infinite run, and from a feasible
basis of a program that is bounded below it reaches a basic optimal point with `s ≥ 0`, at which
it stops. -/
theorem bland_terminates [LinearOrder n]
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x = b})) {B₀ : Finset n}
    (h₀ : IsLPBasis A B₀) (hx₀ : 0 ≤ basicPoint A b B₀) :
    (¬∃ B : ℕ → Finset n, ∀ k, IsBlandStep A b c (B k) (B (k + 1))) ∧
      ∃ B, Relation.ReflTransGen (IsBlandStep A b c) B₀ B ∧ IsLPBasis A B ∧
        0 ≤ basicPoint A b B ∧ 0 ≤ reducedCost A c B ∧
        IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} (basicPoint A b B) ∧
        ∀ B', ¬IsBlandStep A b c B B' := by
  refine ⟨not_exists_isBlandStep_seq, ?_⟩
  obtain ⟨B, hrun, hB, hx, hs | ⟨q, hq, -, hw⟩, hend⟩ :=
    exists_reflTransGen_isBlandStep (c := c) h₀ hx₀
  · exact ⟨B, hrun, hB, hx, hs, (hB.isMinOn_of_reducedCost_nonneg hx hs).2.2.1, hend⟩
  · exact absurd hbdd (hB.not_bddBelow_of_edgeDir_nonneg hx hq hw)

variable (A b c) in
/-- **Existence of an optimal basis**: if `A` has full row rank and the program is feasible and
bounded below, some feasible basis has nonnegative reduced costs. Its basic point solves the
program, its simplex multipliers solve the dual, and the values agree
(`ConvexAnalysis.IsLPBasis.isMinOn_of_reducedCost_nonneg`). This is the proof of
[NW, Theorem 13.2 (iii)][NW] and of strong duality by the simplex method (with Bland's rule). -/
theorem exists_isLPBasis_reducedCost_nonneg (hA : A.rank = Fintype.card m)
    (hfeas : ∃ x, 0 ≤ x ∧ A *ᵥ x = b)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x = b})) :
    ∃ B, IsLPBasis A B ∧ 0 ≤ basicPoint A b B ∧ 0 ≤ reducedCost A c B := by
  obtain ⟨B₀, h₀, hx₀⟩ := exists_isLPBasis_nonneg A b hA hfeas
  let : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  obtain ⟨-, B, -, hB, hx, hs, -⟩ := bland_terminates hbdd h₀ hx₀
  exact ⟨B, hB, hx, hs⟩

/-! ### Phase I -/

variable (A b) in
/-- The constraint matrix `[A E]` of the **Phase-I program** [NW, (13.40)][NW]
`min eᵀ z` s.t. `A x + E z = b`, `(x, z) ≥ 0`, with the diagonal matrix `E`, `E i i = 1` if
`b i ≥ 0` and `-1` otherwise. -/
noncomputable def phaseOneMatrix [DecidableEq m] : Matrix m (n ⊕ m) ℝ :=
  fromCols A (diagonal fun i ↦ if 0 ≤ b i then 1 else -1)

variable (m n) in
/-- The objective `eᵀ z` of the Phase-I program. -/
def phaseOneCost : n ⊕ m → ℝ := Sum.elim 0 1

variable (m n) in
/-- The initial basis of the Phase-I program: the artificial variables `z`. -/
def phaseOneBasis : Finset (n ⊕ m) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

/-- The Phase-I objective is the sum of the artificial variables. -/
theorem phaseOneCost_dotProduct (x : n ⊕ m → ℝ) :
    phaseOneCost m n ⬝ᵥ x = ∑ i, x (Sum.inr i) := by
  simp [phaseOneCost, dotProduct, Fintype.sum_sum_type]

private theorem phaseOneMatrix_mulVec [DecidableEq m] (x : n ⊕ m → ℝ) :
    phaseOneMatrix A b *ᵥ x =
      A *ᵥ (x ∘ Sum.inl) + fun i ↦ (if 0 ≤ b i then 1 else -1) * x (Sum.inr i) := by
  rw [phaseOneMatrix, ← Sum.elim_comp_inl_inr x, fromCols_mulVec_sumElim]
  ext i
  simp [mulVec_diagonal]

variable (A b) in
/-- The artificial variables form a basis of the Phase-I program. -/
theorem isLPBasis_phaseOneBasis [DecidableEq m] :
    IsLPBasis (phaseOneMatrix A b) (phaseOneBasis m n) := by
  refine ⟨by simp [phaseOneBasis], (linearIndepOn_col_iff _).2 fun v hv hAv ↦ ?_⟩
  have hinl : ∀ k, v (Sum.inl k) = 0 := fun k ↦ hv _ (by simp [phaseOneBasis])
  have hinr : ∀ i, v (Sum.inr i) = 0 := by
    intro i
    have h := congrFun hAv i
    have h0 : v ∘ Sum.inl = 0 := funext hinl
    rw [phaseOneMatrix_mulVec, h0, mulVec_zero, zero_add] at h
    split_ifs at h <;> simpa using h
  ext (k | i)
  · exact hinl k
  · exact hinr i

variable (A b) in
/-- The initial basic point of the Phase-I program [NW, (13.41)][NW]: `x = 0`, `z = |b|`. -/
theorem basicPoint_phaseOneBasis [DecidableEq m] :
    basicPoint (phaseOneMatrix A b) b (phaseOneBasis m n) = Sum.elim (0 : n → ℝ) fun i ↦ |b i| := by
  refine ((isLPBasis_phaseOneBasis A b).eq_basicPoint (fun j hj ↦ ?_) ?_).symm
  · rcases j with k | i
    · rfl
    · simp [phaseOneBasis] at hj
  · rw [phaseOneMatrix_mulVec]
    ext i
    simp only [Sum.elim_comp_inl, mulVec_zero, Pi.add_apply, Pi.zero_apply, Sum.elim_inr,
      zero_add]
    split_ifs with hb
    · rw [one_mul, abs_of_nonneg hb]
    · rw [abs_of_neg (not_le.1 hb)]
      ring

/-- **Phase I** [NW, Section 13.5][NW]: Bland's rule, started at the artificial basis of the
Phase-I program, reaches a basis of the Phase-I program with `s ≥ 0` and a basic optimal point;
the original program is
feasible iff its value is `0`, and then its `x` part is a feasible point of the original program.
With full row rank a basic feasible point follows (`ConvexAnalysis.exists_isLPBasis_nonneg`); the
postprocessing of [NW] that drives the artificial variables out of the basis is not formalized. -/
theorem phaseOne [DecidableEq m] [LinearOrder (n ⊕ m)] :
    ∃ B, Relation.ReflTransGen (IsBlandStep (phaseOneMatrix A b) b (phaseOneCost m n))
        (phaseOneBasis m n) B ∧ IsLPBasis (phaseOneMatrix A b) B ∧
      0 ≤ basicPoint (phaseOneMatrix A b) b B ∧
      0 ≤ reducedCost (phaseOneMatrix A b) (phaseOneCost m n) B ∧
      IsMinOn (phaseOneCost m n ⬝ᵥ ·) {x | 0 ≤ x ∧ phaseOneMatrix A b *ᵥ x = b}
        (basicPoint (phaseOneMatrix A b) b B) ∧
      ((∃ x, 0 ≤ x ∧ A *ᵥ x = b) ↔
        phaseOneCost m n ⬝ᵥ basicPoint (phaseOneMatrix A b) b B = 0) ∧
      (phaseOneCost m n ⬝ᵥ basicPoint (phaseOneMatrix A b) b B = 0 →
        0 ≤ basicPoint (phaseOneMatrix A b) b B ∘ Sum.inl ∧
          A *ᵥ (basicPoint (phaseOneMatrix A b) b B ∘ Sum.inl) = b) := by
  have hnn : ∀ x : n ⊕ m → ℝ, 0 ≤ x → 0 ≤ phaseOneCost m n ⬝ᵥ x := fun x hx ↦ by
    rw [phaseOneCost_dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ hx _
  have hbdd : BddBelow ((phaseOneCost m n ⬝ᵥ ·) '' {x | 0 ≤ x ∧ phaseOneMatrix A b *ᵥ x = b}) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hnn x hx.1⟩
  obtain ⟨-, B, hrun, hB, hx, hs, hmin, -⟩ := bland_terminates hbdd (isLPBasis_phaseOneBasis A b)
    (by rw [basicPoint_phaseOneBasis]; rintro (k | i) <;> simp)
  set x := basicPoint (phaseOneMatrix A b) b B
  have hAx : phaseOneMatrix A b *ᵥ x = b := hB.mulVec_basicPoint b
  have hfeas : phaseOneCost m n ⬝ᵥ x = 0 →
      0 ≤ x ∘ Sum.inl ∧ A *ᵥ (x ∘ Sum.inl) = b := by
    intro h0
    rw [phaseOneCost_dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx (Sum.inr i)] at h0
    refine ⟨fun k ↦ hx _, ?_⟩
    rw [← hAx, phaseOneMatrix_mulVec]
    ext i
    simp [h0 i (Finset.mem_univ i)]
  refine ⟨B, hrun, hB, hx, hs, hmin, ⟨fun ⟨y, hy, hAy⟩ ↦ ?_, fun h0 ↦ ⟨_, hfeas h0⟩⟩, hfeas⟩
  -- `(y, 0)` is feasible for Phase I with value `0`
  have hy' : Sum.elim y 0 ∈ {x | 0 ≤ x ∧ phaseOneMatrix A b *ᵥ x = b} := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rcases j with k | i
      · exact hy k
      · exact le_rfl
    · rw [phaseOneMatrix_mulVec]
      ext i
      simp [hAy]
  have h1 := hmin hy'
  simp only [mem_ofPred_eq] at h1
  rw [phaseOneCost_dotProduct (Sum.elim y 0)] at h1
  simp only [Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero] at h1
  exact le_antisymm h1 (hnn x hx)

end ConvexAnalysis
