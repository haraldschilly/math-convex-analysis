/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.LinearProgramming
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Basic feasible points and vertices of a linear program

For the linear program `min c ⬝ᵥ x` s.t. `A x = b`, `x ≥ 0` in standard form [NW, (13.1)][NW],
with `A : Matrix m n ℝ`, this file characterizes the extreme points (vertices) of the feasible
set: they are the feasible points whose nonzero components belong to linearly independent columns
of `A`. If `A` has full row rank, these are the basic feasible points of [NW, Section 13.2][NW],
the points `x ≥ 0` with `A x = b` that vanish outside a basis `B`, a set of `m` indices whose
columns are linearly independent. Feasible programs have vertices, programs with solutions have
optimal vertices, and there are finitely many vertices.

## Main definitions

* `ConvexAnalysis.IsLPBasis A B`: `B` is a basis of `A`, a set of `Fintype.card m` indices whose
  columns `A.col j` are linearly independent, so that the basis matrix `[A.col j]_{j ∈ B}` of
  [NW, (13.13)][NW] is nonsingular.
* `ConvexAnalysis.basicPoint A b B`: the basic point of `B`, the unique `x` with `A x = b` and
  `x j = 0` for `j ∉ B` [NW, (13.18)][NW].

## Main statements

* `ConvexAnalysis.linearIndepOn_col_iff`: linear independence of a set of columns in terms of
  `A x = 0`.
* `ConvexAnalysis.mem_extremePoints_lp_iff`: **the vertices of the feasible set** are the feasible
  points with linearly independent support columns, for every `A`.
* `ConvexAnalysis.mem_extremePoints_lp_iff_exists_isLPBasis`: **[NW, Theorem 13.3][NW]**, if `A`
  has full row rank, the vertices are exactly the basic feasible points.
* `ConvexAnalysis.finite_extremePoints_lp`: there are finitely many vertices.
* `ConvexAnalysis.exists_mem_extremePoints_lp`, `ConvexAnalysis.exists_isLPBasis_nonneg`:
  **[NW, Theorem 13.2 (i)][NW]**, a feasible program has a vertex, and with full row rank a basic
  feasible point.
* `ConvexAnalysis.exists_mem_extremePoints_isMinOn_lp`,
  `ConvexAnalysis.exists_isLPBasis_isMinOn`: **[NW, Theorem 13.2 (ii)][NW]**, a program with a
  solution has a solution at a vertex, and with full row rank a basic optimal point.

[NW, Theorem 13.2 (iii)][NW] (a feasible program bounded below has a solution) is
`ConvexAnalysis.exists_isMinOn_lp`; [NW, Theorem 13.1][NW] (strong duality) and complementary
slackness are `ConvexAnalysis.exists_lp_strong_duality`, `ConvexAnalysis.lp_sInf_eq_sSup` and
`ConvexAnalysis.lp_complementary_slackness` in `ConvexAnalysis.LinearProgramming`.

## Implementation notes

[NW] assume throughout Section 13.2 that `A` has full row rank [NW, (13.12)][NW]. Without it no
basis exists, while the feasible set may still have vertices (for `A = (1, 1)ᵀ`, `b = (1, 1)`,
the point `x = 1`); so the statements about vertices are proved for every `A`, with the
support condition `LinearIndepOn ℝ A.col (Function.support x)` in place of a basis, and only the
passage to bases uses `A.rank = Fintype.card m`. Nor is `m < n` assumed.

Theorem 13.2 (i) follows from Carathéodory's theorem for cones
(`ConvexAnalysis.exists_linearIndepOn_of_mem_finiteCone`) instead of [NW]'s minimal-support
argument, which is the same induction. For (ii), the solutions form the feasible set of a program
with the extra row `c ⬝ᵥ x = min`, and an extreme subset of the feasible set, so a vertex of the
solution set from (i) is a vertex of the feasible set.

The basic point is defined with `Classical.epsilon`; `ConvexAnalysis.IsLPBasis.eq_basicPoint`
identifies it, which is how concrete basic points are computed.

Mathlib has no linear programs, bases or basic feasible points (its `Linarith` oracle runs a
simplex algorithm on rational matrices but proves nothing about it), and no pull request adds them
(searched 2026-12-03 for linear programming, LinearProgram, basic feasible, simplex method,
simplex algorithm, Bland, extreme point polyhedron, vertex polytope, polyhedron, pivot: closed
pull requests #7386, #9693, #10026, #10159 defined linear programs but were not merged; the open
#42647 defines polytopes in convex spaces). optlib has only Farkas' lemma; ReasBook has no basic
feasible points.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Sections
  13.1 and 13.2.

## Tags

linear programming, basic feasible point, basis, vertex, extreme point, fundamental theorem of
linear programming
-/

@[expose] public section

open Set Filter Topology Matrix

namespace ConvexAnalysis

variable {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)

/-- `A x` is the combination of the columns of `A` with the coefficients `x j`. -/
theorem mulVec_eq_sum_smul_col (x : n → ℝ) : A *ᵥ x = ∑ j, x j • A.col j := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The combination of the columns with a finitely supported coefficient vector `l` is `A l`. -/
private theorem linearCombination_col (l : n →₀ ℝ) :
    Finsupp.linearCombination ℝ A.col l = A *ᵥ ⇑l := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
    mulVec_eq_sum_smul_col]

/-- **Linear independence of columns**: the columns `A.col j`, `j ∈ s`, are linearly independent
iff `A v = 0` has no solution `v ≠ 0` vanishing outside `s`. -/
theorem linearIndepOn_col_iff {s : Set n} :
    LinearIndepOn ℝ A.col s ↔ ∀ v : n → ℝ, (∀ j ∉ s, v j = 0) → A *ᵥ v = 0 → v = 0 := by
  rw [linearIndepOn_iff]
  constructor
  · intro h v hv hAv
    have := h (Finsupp.equivFunOnFinite.symm v) ((Finsupp.mem_supported' _ _).2 (by simpa))
      (by rw [linearCombination_col]; simpa using hAv)
    ext j
    simpa using DFunLike.congr_fun this j
  · intro h l hl hAl
    rw [linearCombination_col] at hAl
    exact DFunLike.coe_injective (h l ((Finsupp.mem_supported' _ _).1 hl) hAl)

/-- Two vectors vanishing outside a set of linearly independent columns with the same image under
`A` are equal. -/
theorem eq_of_linearIndepOn_col {s : Set n} (hs : LinearIndepOn ℝ A.col s) {x y : n → ℝ}
    (hx : ∀ j ∉ s, x j = 0) (hy : ∀ j ∉ s, y j = 0) (hxy : A *ᵥ x = A *ᵥ y) : x = y := by
  have := (linearIndepOn_col_iff A).1 hs (x - y) (fun j hj ↦ by simp [hx j hj, hy j hj])
    (by rw [mulVec_sub, hxy, sub_self])
  exact sub_eq_zero.1 this

/-- The span of the columns `A.col j`, `j ∈ s`, consists of the `A x` with `x` vanishing outside
`s`. -/
theorem mem_span_col_image_iff {s : Set n} {y : m → ℝ} :
    y ∈ Submodule.span ℝ (A.col '' s) ↔ ∃ x : n → ℝ, (∀ j ∉ s, x j = 0) ∧ A *ᵥ x = y := by
  rw [Finsupp.mem_span_image_iff_linearCombination]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, (Finsupp.mem_supported' _ _).1 hl, (linearCombination_col A l).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm x, (Finsupp.mem_supported' _ _).2 (by simpa), ?_⟩
    rw [linearCombination_col]
    simp

/-! ### Vertices of the feasible set -/

/-- A small multiple of a vector `v` that vanishes where `x ≥ 0` does may be added to and
subtracted from `x` without leaving the orthant. -/
private theorem exists_pos_forall_mul_abs_le {x v : n → ℝ} (hx : 0 ≤ x)
    (hv : ∀ j, x j = 0 → v j = 0) : ∃ ε > 0, ∀ j, ε * |v j| ≤ x j := by
  have h : ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * |v j| ≤ x j := by
    intro j
    rcases (hx j).eq_or_lt with h | h
    · exact Eventually.of_forall fun ε ↦ by simp [hv j h.symm, ← h]
    · have ht : Tendsto (fun ε : ℝ ↦ ε * |v j|) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ ↦ ε * |v j|) (𝓝 0) (𝓝 (0 * |v j|)) :=
          tendsto_id.mul_const _
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (ht.eventually (gt_mem_nhds h)).mono fun _ h ↦ h.le
  obtain ⟨ε, hε, hεpos⟩ := ((Filter.eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨ε, hεpos, hε⟩

/-- **Vertices of the feasible set of a linear program**: a feasible point `x` is an extreme point
of `{x | 0 ≤ x ∧ A x = b}` iff the columns `A.col j` with `x j ≠ 0` are linearly independent.
This is [NW, Theorem 13.3][NW] without the assumption that `A` has full row rank, with the support
of `x` in place of a basis. -/
theorem mem_extremePoints_lp_iff {x : n → ℝ} :
    x ∈ {x | 0 ≤ x ∧ A *ᵥ x = b}.extremePoints ℝ ↔
      (0 ≤ x ∧ A *ᵥ x = b) ∧ LinearIndepOn ℝ A.col (Function.support x) := by
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hx, hext⟩
    refine ⟨hx, (linearIndepOn_col_iff A).2 fun v hv hAv ↦ ?_⟩
    by_contra hne
    have hv' : ∀ j, x j = 0 → v j = 0 := fun j hj ↦ hv j (by simpa using hj)
    obtain ⟨ε, hε, hεv⟩ := exists_pos_forall_mul_abs_le hx.1 hv'
    have hfeas : ∀ σ : ℝ, |σ| ≤ 1 → x + (σ * ε) • v ∈ {x | 0 ≤ x ∧ A *ᵥ x = b} := by
      intro σ hσ
      refine ⟨fun j ↦ ?_, by rw [mulVec_add, mulVec_smul, hAv, smul_zero, add_zero, hx.2]⟩
      have h1 := hεv j
      have h2 : |σ * ε * v j| ≤ ε * |v j| := by
        rw [abs_mul, abs_mul, abs_of_pos hε, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg hε.le (abs_nonneg _)) hσ
      have h3 := neg_abs_le (σ * ε * v j)
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hseg : x ∈ openSegment ℝ (x + (1 * ε) • v) (x + (-1 * ε) • v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext j; simp; ring⟩
    have := (hext _ (hfeas 1 (by simp)) _ (hfeas (-1) (by simp)) hseg).1
    apply hne
    have h' : (1 * ε) • v = 0 := by
      have := congrArg (· - x) this
      simpa using this
    rw [one_mul] at h'
    exact (smul_eq_zero.1 h').resolve_left hε.ne'
  · rintro ⟨hx, hind⟩
    refine ⟨hx, fun y hy z hz hseg ↦ ?_⟩
    obtain ⟨α, β, hα, hβ, hαβ, hxyz⟩ := hseg
    have hsupp : ∀ w ∈ {x | 0 ≤ x ∧ A *ᵥ x = b}, (∀ j, α * y j + β * z j = x j) →
        0 ≤ y → 0 ≤ z → ∀ j ∉ Function.support x, w = y ∨ w = z → w j = 0 := by
      intro w _ hcomb hy0 hz0 j hj hw
      rw [Function.notMem_support] at hj
      have := hcomb j
      have hy1 := mul_nonneg hα.le (hy0 j)
      have hz1 := mul_nonneg hβ.le (hz0 j)
      rcases hw with rfl | rfl
      · have : α * w j = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hα.ne'
      · have : β * w j = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hβ.ne'
    have hcomb : ∀ j, α * y j + β * z j = x j := fun j ↦ by
      rw [← hxyz]; simp
    have hx0 : ∀ j ∉ Function.support x, x j = 0 := fun j hj ↦ Function.notMem_support.1 hj
    refine ⟨eq_of_linearIndepOn_col A hind
      (fun j hj ↦ hsupp y hy hcomb hy.1 hz.1 j hj (Or.inl rfl)) hx0 (by rw [hy.2, hx.2]),
      eq_of_linearIndepOn_col A hind
      (fun j hj ↦ hsupp z hz hcomb hy.1 hz.1 j hj (Or.inr rfl)) hx0 (by rw [hz.2, hx.2])⟩

/-- A linear program has **finitely many vertices**: a vertex is determined by its support. -/
theorem finite_extremePoints_lp : ({x | 0 ≤ x ∧ A *ᵥ x = b}.extremePoints ℝ).Finite := by
  refine Set.Finite.of_finite_image (f := Function.support) (Set.toFinite _) fun x hx y hy hxy ↦ ?_
  obtain ⟨hx, hxind⟩ := (mem_extremePoints_lp_iff A b).1 hx
  obtain ⟨hy, -⟩ := (mem_extremePoints_lp_iff A b).1 hy
  refine eq_of_linearIndepOn_col A hxind (fun j hj ↦ Function.notMem_support.1 hj)
    (fun j hj ↦ ?_) (by rw [hx.2, hy.2])
  rw [hxy] at hj
  exact Function.notMem_support.1 hj

/-- **[NW, Theorem 13.2 (i)][NW] for vertices**: a feasible linear program in standard form has a
vertex. This holds for every `A`; with full row rank the vertex is a basic feasible point
(`ConvexAnalysis.exists_isLPBasis_nonneg`). -/
theorem exists_mem_extremePoints_lp (hfeas : ∃ x, 0 ≤ x ∧ A *ᵥ x = b) :
    ∃ x, x ∈ {x | 0 ≤ x ∧ A *ᵥ x = b}.extremePoints ℝ := by
  obtain ⟨x, hx, hAx⟩ := hfeas
  obtain ⟨s, l, hs, hl0, hls, hl⟩ := exists_linearIndepOn_of_mem_finiteCone A.col
    (x := b) ⟨x, hx, by rw [← hAx, mulVec_eq_sum_smul_col]⟩
  refine ⟨l, (mem_extremePoints_lp_iff A b).2 ⟨⟨hl0, by rw [mulVec_eq_sum_smul_col, hl]⟩,
    hs.mono fun j hj ↦ ?_⟩⟩
  by_contra h
  exact hj (hls j h)

/-- The solutions of a linear program form an extreme subset of its feasible set. -/
theorem isExtreme_setOf_isMinOn_lp :
    IsExtreme ℝ {x | 0 ≤ x ∧ A *ᵥ x = b}
      {x | x ∈ {x | 0 ≤ x ∧ A *ᵥ x = b} ∧ IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} x} := by
  refine ⟨fun x hx ↦ hx.1, fun y hy z hz x hx hseg ↦ ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hseg
  set V := c ⬝ᵥ (α • y + β • z)
  have hval : V = α * c ⬝ᵥ y + β * c ⬝ᵥ z := by
    simp [V, dotProduct_add, dotProduct_smul]
  have h2 : V ≤ c ⬝ᵥ z := hx.2 hz
  have e : α * V + β * V = V := by rw [← add_mul, hαβ, one_mul]
  have hy' : c ⬝ᵥ y ≤ V :=
    le_of_mul_le_mul_left (by nlinarith [mul_nonneg hβ.le (sub_nonneg.2 h2)]) hα
  exact And.intro (show y ∈ {x | 0 ≤ x ∧ A *ᵥ x = b} from hy) fun w hw ↦ hy'.trans (hx.2 hw)

/-- **[NW, Theorem 13.2 (ii)][NW] for vertices**: if a linear program in standard form has a
solution, it has a solution at a vertex. This holds for every `A`; with full row rank the vertex is
a basic optimal point (`ConvexAnalysis.exists_isLPBasis_isMinOn`). -/
theorem exists_mem_extremePoints_isMinOn_lp
    (hsol : ∃ x ∈ {x | 0 ≤ x ∧ A *ᵥ x = b}, IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} x) :
    ∃ x ∈ {x | 0 ≤ x ∧ A *ᵥ x = b}.extremePoints ℝ,
      IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} x := by
  classical
  obtain ⟨x₀, hx₀, hmin⟩ := hsol
  -- the solutions are the feasible points of the program with the extra row `c ⬝ᵥ x = c ⬝ᵥ x₀`
  set A' : Matrix (m ⊕ Unit) n ℝ := fromRows A (of fun _ ↦ c)
  set b' : m ⊕ Unit → ℝ := Sum.elim b fun _ ↦ c ⬝ᵥ x₀
  have hA' : ∀ x, A' *ᵥ x = b' ↔ A *ᵥ x = b ∧ c ⬝ᵥ x = c ⬝ᵥ x₀ := by
    intro x
    simp only [A', b', fromRows_mulVec]
    constructor
    · intro h
      exact ⟨by simpa using congrArg (fun f ↦ f ∘ Sum.inl) h,
        by simpa [mulVec, dotProduct] using congrFun h (Sum.inr ())⟩
    · rintro ⟨h1, h2⟩
      ext (i | i)
      · simp [h1]
      · simpa [mulVec, dotProduct] using h2
  have hset : {x | 0 ≤ x ∧ A' *ᵥ x = b'} =
      {x | x ∈ {x | 0 ≤ x ∧ A *ᵥ x = b} ∧ IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} x} := by
    ext x
    simp only [mem_ofPred_eq, hA']
    constructor
    · rintro ⟨hx, hAx, hcx⟩
      exact ⟨⟨hx, hAx⟩, fun w hw ↦ by
        change c ⬝ᵥ x ≤ c ⬝ᵥ w; rw [hcx]; exact hmin hw⟩
    · rintro ⟨⟨hx, hAx⟩, hxmin⟩
      exact ⟨hx, hAx, le_antisymm (hxmin hx₀) (hmin ⟨hx, hAx⟩)⟩
  obtain ⟨x, hx⟩ := exists_mem_extremePoints_lp A' b' ⟨x₀, hx₀.1, (hA' x₀).2 ⟨hx₀.2, rfl⟩⟩
  rw [hset] at hx
  exact ⟨x, (isExtreme_setOf_isMinOn_lp A b c).extremePoints_subset_extremePoints hx,
    (extremePoints_subset hx).2⟩

/-! ### Bases and basic feasible points -/

variable [Fintype m]

/-- A **basis** of `A : Matrix m n ℝ` [NW, Section 13.2][NW]: a set `B` of `Fintype.card m`
indices whose columns `A.col j` are linearly independent, that is, the basis matrix
`[A.col j]_{j ∈ B}` [NW, (13.13)][NW] is nonsingular. Bases exist iff `A` has full row rank
(`ConvexAnalysis.exists_isLPBasis_superset`, `ConvexAnalysis.IsLPBasis.rank_eq`). -/
def IsLPBasis (B : Finset n) : Prop :=
  B.card = Fintype.card m ∧ LinearIndepOn ℝ A.col (B : Set n)

omit [Fintype n] in
variable {A} in
/-- The columns of a basis span `m → ℝ`. -/
theorem IsLPBasis.span_eq_top {B : Finset n} (hB : IsLPBasis A B) :
    Submodule.span ℝ (A.col '' B) = ⊤ := by
  have h := linearIndependent_iff_card_eq_finrank_span.1 hB.2
  rw [Set.finrank, ← Set.image_eq_range] at h
  simp only [Finset.coe_sort_coe, Fintype.card_coe, hB.1] at h
  exact Submodule.eq_top_of_finrank_eq (by rw [← h, Module.finrank_fintype_fun_eq_card])

omit [Fintype n] in
variable {A} in
/-- A matrix with a basis has full row rank. -/
theorem IsLPBasis.rank_eq {B : Finset n} (hB : IsLPBasis A B) : A.rank = Fintype.card m := by
  rw [← finrank_span_range_col]
  have : Submodule.span ℝ (range A.col) = ⊤ :=
    top_le_iff.1 (hB.span_eq_top ▸ Submodule.span_mono (image_subset_range _ _))
  rw [this, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- **Bases extend independent columns** (the step "we can choose `m - p` columns" in the proofs
of [NW, Theorems 13.2 and 13.3][NW]): if `A` has full row rank, every set of linearly independent
columns lies in a basis. -/
theorem exists_isLPBasis_superset (hA : A.rank = Fintype.card m) {s : Set n}
    (hs : LinearIndepOn ℝ A.col s) : ∃ B : Finset n, IsLPBasis A B ∧ s ⊆ B := by
  classical
  obtain ⟨t, -, hst, hspan, ht⟩ := exists_linearIndepOn_extension hs (subset_univ s)
  have hspan' : Submodule.span ℝ (A.col '' t) = Submodule.span ℝ (range A.col) := by
    refine le_antisymm (Submodule.span_mono (image_subset_range _ _)) ?_
    rw [Submodule.span_le, ← image_univ]
    exact hspan
  have hcard := linearIndependent_iff_card_eq_finrank_span.1 ht
  rw [Set.finrank, ← Set.image_eq_range, hspan', finrank_span_range_col, hA] at hcard
  refine ⟨t.toFinset, ⟨?_, by simpa using ht⟩, by simpa using hst⟩
  rw [← hcard, Set.toFinset_card]

variable {A} in
/-- For a basis `B`, `A x = b` has a unique solution vanishing outside `B`. -/
theorem IsLPBasis.existsUnique {B : Finset n} (hB : IsLPBasis A B) (b : m → ℝ) :
    ∃! x : n → ℝ, (∀ j ∉ B, x j = 0) ∧ A *ᵥ x = b := by
  obtain ⟨x, hx, hAx⟩ := (mem_span_col_image_iff A).1 (hB.span_eq_top ▸ Submodule.mem_top (x := b))
  exact ⟨x, ⟨hx, hAx⟩, fun y ⟨hy, hAy⟩ ↦
    eq_of_linearIndepOn_col A hB.2 hy hx (by rw [hAx, hAy])⟩

/-- The **basic point** of `B` [NW, (13.18)][NW]: for a basis `B`, the unique `x` with `A x = b`
and `x j = 0` for `j ∉ B` (`x_B = B⁻¹ b`, `x_N = 0`); it is a basic feasible point if
`0 ≤ basicPoint A b B`. -/
noncomputable def basicPoint (B : Finset n) : n → ℝ :=
  Classical.epsilon fun x ↦ (∀ j ∉ B, x j = 0) ∧ A *ᵥ x = b

variable {A} in
/-- The basic point of a basis vanishes outside the basis and solves `A x = b`. -/
theorem IsLPBasis.basicPoint_spec {B : Finset n} (hB : IsLPBasis A B) :
    (∀ j ∉ B, basicPoint A b B j = 0) ∧ A *ᵥ basicPoint A b B = b :=
  Classical.epsilon_spec (hB.existsUnique b).exists

variable {A} in
/-- The basic point of a basis vanishes outside the basis. -/
theorem IsLPBasis.basicPoint_eq_zero {B : Finset n} (hB : IsLPBasis A B) {j : n} (hj : j ∉ B) :
    basicPoint A b B j = 0 :=
  (hB.basicPoint_spec b).1 j hj

variable {A} in
/-- The basic point of a basis solves `A x = b`. -/
theorem IsLPBasis.mulVec_basicPoint {B : Finset n} (hB : IsLPBasis A B) :
    A *ᵥ basicPoint A b B = b :=
  (hB.basicPoint_spec b).2

variable {A b} in
/-- A solution of `A x = b` vanishing outside a basis is its basic point. -/
theorem IsLPBasis.eq_basicPoint {B : Finset n} (hB : IsLPBasis A B) {x : n → ℝ}
    (hx : ∀ j ∉ B, x j = 0) (hAx : A *ᵥ x = b) : x = basicPoint A b B :=
  (hB.existsUnique b).unique ⟨hx, hAx⟩ (hB.basicPoint_spec b)

variable {A b} in
/-- A basic feasible point is a vertex of the feasible set (the first half of
[NW, Theorem 13.3][NW], for every `A`). -/
theorem IsLPBasis.basicPoint_mem_extremePoints {B : Finset n} (hB : IsLPBasis A B)
    (hx : 0 ≤ basicPoint A b B) :
    basicPoint A b B ∈ {x | 0 ≤ x ∧ A *ᵥ x = b}.extremePoints ℝ :=
  (mem_extremePoints_lp_iff A b).2 ⟨⟨hx, hB.mulVec_basicPoint b⟩, hB.2.mono fun j hj ↦ by
    by_contra h
    exact hj (hB.basicPoint_eq_zero b h)⟩

/-- **[NW, Theorem 13.3][NW]**: if `A` has full row rank, the vertices of the feasible set
`{x | 0 ≤ x ∧ A x = b}` are exactly the basic feasible points. -/
theorem mem_extremePoints_lp_iff_exists_isLPBasis (hA : A.rank = Fintype.card m) {x : n → ℝ} :
    x ∈ {x | 0 ≤ x ∧ A *ᵥ x = b}.extremePoints ℝ ↔
      ∃ B, IsLPBasis A B ∧ 0 ≤ basicPoint A b B ∧ basicPoint A b B = x := by
  constructor
  · intro hx
    obtain ⟨⟨hx0, hAx⟩, hind⟩ := (mem_extremePoints_lp_iff A b).1 hx
    obtain ⟨B, hB, hsB⟩ := exists_isLPBasis_superset A hA hind
    have hxB : x = basicPoint A b B := hB.eq_basicPoint (fun j hj ↦ by
      by_contra h
      exact hj (hsB h)) hAx
    exact ⟨B, hB, hxB ▸ hx0, hxB.symm⟩
  · rintro ⟨B, hB, hx0, rfl⟩
    exact hB.basicPoint_mem_extremePoints hx0

/-- **[NW, Theorem 13.2 (i)][NW]**: if `A` has full row rank and the program is feasible, it has a
basic feasible point. -/
theorem exists_isLPBasis_nonneg (hA : A.rank = Fintype.card m)
    (hfeas : ∃ x, 0 ≤ x ∧ A *ᵥ x = b) : ∃ B, IsLPBasis A B ∧ 0 ≤ basicPoint A b B := by
  obtain ⟨x, hx⟩ := exists_mem_extremePoints_lp A b hfeas
  obtain ⟨B, hB, hB0, -⟩ := (mem_extremePoints_lp_iff_exists_isLPBasis A b hA).1 hx
  exact ⟨B, hB, hB0⟩

/-- **[NW, Theorem 13.2 (ii)][NW]**: if `A` has full row rank and the program has a solution, it
has a basic optimal point. -/
theorem exists_isLPBasis_isMinOn (hA : A.rank = Fintype.card m)
    (hsol : ∃ x ∈ {x | 0 ≤ x ∧ A *ᵥ x = b}, IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} x) :
    ∃ B, IsLPBasis A B ∧ 0 ≤ basicPoint A b B ∧
      IsMinOn (c ⬝ᵥ ·) {x | 0 ≤ x ∧ A *ᵥ x = b} (basicPoint A b B) := by
  obtain ⟨x, hx, hmin⟩ := exists_mem_extremePoints_isMinOn_lp A b c hsol
  obtain ⟨B, hB, hB0, rfl⟩ := (mem_extremePoints_lp_iff_exists_isLPBasis A b hA).1 hx
  exact ⟨B, hB, hB0, hmin⟩

end ConvexAnalysis
