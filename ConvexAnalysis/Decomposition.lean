/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.LinearProgramming
public import ConvexAnalysis.RectangularBranchAndBound
public import ConvexAnalysis.PolyhedralImage
public import ConvexAnalysis.PolyhedronVertices
public import ConvexAnalysis.ConcaveSuccessiveApproximation

/-!
# Decomposition of large-scale problems with few nonlinear variables

The problem `min f x + d y` over `(x, y) ∈ Ω`, where the nonlinear part `f` depends on a few
variables `x` only, reduces to the problem `min f x + g x` with `g x = min {d y | (x, y) ∈ Ω}`
([HT, Chapter VIII][HT]). This file proves the reduction and three ways to use it without computing
`g`: branch and bound in the variables `x`, the approximation of a separable concave quadratic `f`
by a piecewise linear function, with the error bound of Pardalos and Rosen, and Benders
decomposition, which finds the constraints of `{(x, t) | g x ≤ t}` one by one.

## Main definitions

* `ConvexAnalysis.IsValueFunction Ω d g`: `g x` is the attained minimum of `d` on the fibre of `Ω`
  over `x`, for every `x` in the projection of `Ω`.
* `ConvexAnalysis.bendersPolyhedron B d`: the feasible set `{w | w ≥ 0, w B ≥ -d}` of the dual
  linear programs; `ConvexAnalysis.bendersBase B`: the base `{v | v ≥ 0, v B ≥ 0, ∑ i, v i = 1}` of
  its recession cone.
* `ConvexAnalysis.bendersCut`, `ConvexAnalysis.bendersRhs`: the constraints given by the vertices of
  these two polyhedra.
* `ConvexAnalysis.uniformInterpolant g β k`: the piecewise linear interpolant of `g` on `k` equal
  cells of `[0, β]`.
* `ConvexAnalysis.pardalosRosenEta q lam β`: the number `η = min {1, |2 (q / λ) / β - 1|}`.
* `ConvexAnalysis.BranchAndBound.partialBoxBound Ω g R B`: the infimum of a relaxation of `f` plus
  `g y` over the points of `Ω` with `x` in the box `B`.

## Main statements

* `ConvexAnalysis.isMinOn_iff_of_isValueFunction`: **the problems in `(x, y)` and in `x` are
  equivalent** [HT, Proposition VIII.2][HT]; `ConvexAnalysis.convexOn_sInf_image_fiber`: `g` is
  convex, and polyhedral if `Ω` is polyhedral
  (`ConvexAnalysis.IsValueFunction.isPolyhedralFun`)
  [HT, Proposition VIII.1][HT]; `ConvexAnalysis.le_add_of_mem_lowerBounds_relaxed`: lower
  bounds from an underestimator of `f` [HT, Proposition VIII.3][HT].
* `ConvexAnalysis.exists_nonneg_mulVec_le_and_dotProduct_le_iff_extremePoints`,
  `ConvexAnalysis.setOf_exists_eq_relaxedSet_bendersCut`: **the finitely many Benders cuts describe
  the set** `{(x, t) | g x ≤ t}` [HT, Propositions VIII.4–VIII.7][HT];
  `ConvexAnalysis.forall_add_smul_mem_benders_iff`: its recession directions
  [HT, Corollary VIII.3][HT]; `ConvexAnalysis.benders_length_le`: **the decomposition algorithm is
  finite** [HT, Theorem VIII.4][HT].
* `ConvexAnalysis.exists_sum_quadratic_sub_ge`: a lower bound for the range of a separable concave
  quadratic function [HT, Lemma VIII.1][HT];
  `ConvexAnalysis.sub_le_mul_of_isMinOn_uniformInterpolant`: **the error bound of Pardalos and
  Rosen** [HT, Theorem VIII.3][HT], with [HT, Corollaries VIII.1, VIII.2][HT] in
  `ConvexAnalysis.sub_le_mul_of_isMinOn_secant` and
  `ConvexAnalysis.sub_le_mul_of_isMinOn_of_le_sq`.
* `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_partialBoxBound`,
  `ConvexAnalysis.BranchAndBound.tendsto_incumbent_partialBoxBound`,
  `ConvexAnalysis.BranchAndBound.exists_incumbent_sub_bound_le_partialBoxBound`: **branch and bound
  in the variables `x` only** converges, and stops after finitely many steps for a positive
  tolerance, for bisection and any box relaxation;
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_falkSoland_partialBoxBound`: for separable
  concave `f`.
* `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_partialFalkSoland`,
  `ConvexAnalysis.BranchAndBound.exists_incumbent_sub_bound_le_partialFalkSoland`: **convergence and
  finiteness of the method with the ω-subdivision**, which cuts at the solution of the relaxed
  problem [HT, Algorithm VIII.2 and Theorem VIII.2][HT]; runs exist by
  `ConvexAnalysis.BranchAndBound.exists_isPartialFalkSolandRule` and
  `ConvexAnalysis.BranchAndBound.isRun_partialFalkSoland`.

## Implementation notes

* The cuts of [HT, Section VIII.4][HT] use the extreme directions of the dual polyhedron `W`. Here
  they are the vertices of the normalized base of its recession cone. So the finite description
  needs no Minkowski–Weyl theorem, only the minimum of a linear function at a vertex
  (`ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn_lp_le`). It also shows
  that the epigraph of `g` is a polyhedron for `Ω = {(x, y) | A x + B y ≤ c, y ≥ 0}`, the polyhedral
  part of [HT, Proposition VIII.1][HT]; the projection of `Ω` is the case `d = 0`, `t = 0`.
* The set `{(x, t) | g x ≤ t}` is written as `∃ y ≥ 0, A x + B y ≤ c ∧ d y ≤ t`, which avoids the
  value `g x = -∞`; the two agree when the minimum is attained. No boundedness is assumed. (HT treat
  bounded projections first and then unbounded ones, with `g` bounded below.)
  Further constraints on `x`, such as `x ≥ 0`, belong to the set `X`.
* The optimality of the point at which the decomposition algorithm stops is
  `ConvexAnalysis.isMinOn_of_isMinOn_relaxedSet`.
* The quadratic functions are `q t - λ t² / 2` on `[0, β]`. The bound is stated without HT's
  normalization `ρ j = λ j β j² / (λ₁ β₁²)`, which cancels, and for any set `Ω` whose `x`-part lies
  in the box. The range of `f` is an upper bound `δ` of all differences `f u - f v` on the box.
* The theorems for bisection take any box relaxation of `f`
  (`ConvexAnalysis.BranchAndBound.IsBoxRelaxation`), so they also cover McCormick and αBB
  relaxations. Only the boxes in `x` have to shrink; nothing is needed in the direction of `y`.
  The ω-subdivision need not shrink the boxes; its convergence rests on
  `ConvexAnalysis.BranchAndBound.frequently_sum_falkSolandGap_lt`.
* Misprints in the book: (19) on p. 395 (`ConvexAnalysis.pardalosRosenEta`); the proof of
  Proposition VIII.3 cites "Proposition VII.2" for VIII.2 (p. 384); Lemma VIII.1 is headed "Lemma
  VII.1" and its statement lacks the left-hand side `Δf` (p. 396); (26), (27) on p. 404 and the
  master problem on pp. 405–406 have `x⁰`, `x^k` for the variable `x`; (28) on p. 408 has
  `A x + B y ≤ 0` for `≤ c`; in the proof of Corollary VIII.3 (p. 410) the cuts at
  `(x, t) + λ (z, s)` read `(A (x + λ z) - c) v ≤ 0` and `(A (x + λ z) - c) w ≤ t + λ s`, without
  the omission of `c` and `λ s`.
* Not formalized: the simplicial variant ([HT, Algorithm VIII.1 and Theorem VIII.1][HT]), the
  conical and polyhedral underestimation methods ([HT, Sections VIII.2.3, VIII.3.1][HT]), the mixed
  integer form of the interpolated problem ([HT, Section VIII.3.2][HT]), the decomposition by outer
  approximation ([HT, Section VIII.4.5][HT]: Algorithm VIII.7, Theorem VIII.5), and network flow
  problems ([HT, Section VIII.5][HT]), which need flows on directed graphs.
* Mathlib has no Benders decomposition, and no open Mathlib pull request adds it (searched on
  2026-12-22 for "Benders" and "decomposition optimization").

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996,
  Chapter VIII.

## Tags

decomposition, Benders decomposition, value function, separable concave minimization, piecewise
linear approximation, branch and bound, global optimization, linear programming duality
-/

@[expose] public section

open Set Filter Topology Matrix Metric

namespace ConvexAnalysis

/-! ### Projection onto the nonlinear variables -/

section Projection

variable {E F : Type*} {Ω : Set (E × F)} {f ψ : E → ℝ} {d : F → ℝ} {g : E → ℝ}

/-- `g` is the value function of the inner problems: for every `x` in the projection of `Ω`, the
minimum of `d` over the fibre `{y | (x, y) ∈ Ω}` is attained and equals `g x`
([HT, Section VIII.1][HT], (2)). -/
def IsValueFunction (Ω : Set (E × F)) (d : F → ℝ) (g : E → ℝ) : Prop :=
  ∀ x ∈ Prod.fst '' Ω, IsLeast (d '' {y | (x, y) ∈ Ω}) (g x)

/-- **Equivalence of the problems in `(x, y)` and in `x`** ([HT, Proposition VIII.2][HT]): a point
`(x, y) ∈ Ω` minimizes `f x + d y` on `Ω` if and only if `x` minimizes `f + g` on the projection of
`Ω` and `y` attains the minimum `g x`. -/
theorem isMinOn_iff_of_isValueFunction (hg : IsValueFunction Ω d g) {x : E} {y : F}
    (hxy : (x, y) ∈ Ω) :
    IsMinOn (fun z : E × F ↦ f z.1 + d z.2) Ω (x, y) ↔
      IsMinOn (fun x ↦ f x + g x) (Prod.fst '' Ω) x ∧ d y = g x := by
  have hle : ∀ z ∈ Ω, g z.1 ≤ d z.2 := fun z hz ↦
    (hg z.1 (mem_image_of_mem _ hz)).2 (mem_image_of_mem d hz)
  constructor
  · intro h
    have hdg : d y = g x := by
      refine le_antisymm ?_ (hle _ hxy)
      obtain ⟨y', hy', he⟩ := (hg x ⟨_, hxy, rfl⟩).1
      have := isMinOn_iff.1 h (x, y') hy'
      dsimp only at this
      linarith
    refine ⟨isMinOn_iff.2 ?_, hdg⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y', hy', he⟩ := (hg z.1 ⟨_, hz, rfl⟩).1
    have := isMinOn_iff.1 h (z.1, y') hy'
    dsimp only at this
    linarith
  · rintro ⟨h, hdg⟩
    refine isMinOn_iff.2 fun z hz ↦ ?_
    have h1 := isMinOn_iff.1 h z.1 ⟨z, hz, rfl⟩
    have h2 := hle z hz
    dsimp only at h1 ⊢
    linarith

/-- **The value function of a convex problem is convex** ([HT, Proposition VIII.1][HT], for any
convex set `Ω` and convex `d`; the minima need not be attained). -/
theorem convexOn_sInf_image_fiber [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (hΩ : Convex ℝ Ω) (hd : ConvexOn ℝ (Prod.snd '' Ω) d)
    (hb : ∀ x ∈ Prod.fst '' Ω, BddBelow (d '' {y | (x, y) ∈ Ω})) :
    ConvexOn ℝ (Prod.fst '' Ω) fun x ↦ sInf (d '' {y | (x, y) ∈ Ω}) := by
  have hD : Convex ℝ (Prod.fst '' Ω) := hΩ.linear_image (LinearMap.fst ℝ E F)
  refine ⟨hD, ?_⟩
  rintro _ ⟨⟨x, y₀⟩, hz, rfl⟩ _ ⟨⟨x', y₀'⟩, hz', rfl⟩ p q hp hq hpq
  dsimp only
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hy2⟩ := exists_lt_of_csInf_lt (s := d '' {y | (x, y) ∈ Ω})
    ⟨_, y₀, hz, rfl⟩ (lt_add_of_pos_right _ hε)
  obtain ⟨_, ⟨y', hy', rfl⟩, hy2'⟩ := exists_lt_of_csInf_lt (s := d '' {y | (x', y) ∈ Ω})
    ⟨_, y₀', hz', rfl⟩ (lt_add_of_pos_right _ hε)
  have hmem : (p • x + q • x', p • y + q • y') ∈ Ω := hΩ hy hy' hp hq hpq
  have h1 := csInf_le (hb _ ⟨_, hmem, rfl⟩) (mem_image_of_mem d hmem)
  have h2 := hd.2 ⟨_, hy, rfl⟩ ⟨_, hy', rfl⟩ hp hq hpq
  refine h1.trans (h2.trans ?_)
  simp only [smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left hy2.le hp
  have h4 := mul_le_mul_of_nonneg_left hy2'.le hq
  have h5 : p * ε + q * ε = ε := by rw [← add_mul, hpq, one_mul]
  linarith

/-- **The value function of a polyhedral problem is polyhedral** ([HT, Proposition VIII.1][HT]): if
`Ω` is polyhedral and `d` is a polyhedral function, for example a continuous linear functional
(`ConvexAnalysis.isPolyhedralFun_coe_clm_sub`), as in the book, then the value function `g`,
extended by `⊤` outside of the projection of `Ω`, is polyhedral. So finitely many affine functions
(cuts) describe `g`, and finitely many inequalities its domain. The spaces may have any dimension.
The projection itself is polyhedral by `ConvexAnalysis.IsPolyhedralSet.image_fst`. -/
theorem IsValueFunction.isPolyhedralFun [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hg : IsValueFunction Ω d g) (hΩ : IsPolyhedralSet Ω)
    (hd : IsPolyhedralFun fun y ↦ ((d y : ℝ) : EReal)) :
    IsPolyhedralFun fun x ↦ ((g x : ℝ) : EReal) + convexIndicator (Prod.fst '' Ω) x := by
  have hΦ : IsPolyhedralFun fun p : F × E ↦
      ((d p.1 : ℝ) : EReal) + convexIndicator Ω (p.2, p.1) :=
    (hd.comp (.fst ℝ F E)).add
      (hΩ.isPolyhedralFun_convexIndicator.comp (.prod (.snd ℝ F E) (.fst ℝ F E)))
  have e : (fun x ↦ ((g x : ℝ) : EReal) + convexIndicator (Prod.fst '' Ω) x) =
      fun x ↦ ⨅ y, ((d y : ℝ) : EReal) + convexIndicator Ω (x, y) := by
    funext x
    by_cases hx : x ∈ Prod.fst '' Ω
    · obtain ⟨⟨y, hy : (x, y) ∈ Ω, he⟩, hle⟩ := hg x hx
      rw [convexIndicator_of_mem hx, add_zero]
      refine le_antisymm (le_iInf fun y' ↦ ?_) (iInf_le_of_le y ?_)
      · by_cases hy' : (x, y') ∈ Ω
        · rw [convexIndicator_of_mem hy', add_zero]
          exact EReal.coe_le_coe_iff.2 (hle ⟨y', hy', rfl⟩)
        · simp [convexIndicator_of_notMem hy']
      · rw [convexIndicator_of_mem hy, add_zero, he]
    · rw [convexIndicator_of_notMem hx, EReal.coe_add_top, eq_comm, iInf_eq_top]
      intro y
      rw [convexIndicator_of_notMem fun hy ↦ hx ⟨(x, y), hy, rfl⟩, EReal.coe_add_top]
  refine (isPolyhedralFun_iff_isPolyhedralSet_epigraph fun x ↦ bot_lt_iff_ne_bot.2 ?_).2 ?_
  · by_cases hx : x ∈ Prod.fst '' Ω
    · simp [convexIndicator_of_mem hx]
    · simp [convexIndicator_of_notMem hx]
  · rw [e]
    exact isPolyhedralSet_epigraph_iInf_prodMk hΦ.isPolyhedralSet_epigraph

/-- **Lower bounds** ([HT, Proposition VIII.3][HT]): if `ψ ≤ f` on `M`, every lower bound of
`ψ x + d y` over the points of `Ω` with `x ∈ M` is a lower bound of `f + g` on `M`. In the book
`ψ` is affine, so that the bound is the value of a linear program. -/
theorem le_add_of_mem_lowerBounds_relaxed (hg : IsValueFunction Ω d g) {M : Set E}
    (hψ : ∀ x ∈ M, ψ x ≤ f x) {m : ℝ}
    (hm : m ∈ lowerBounds ((fun z : E × F ↦ ψ z.1 + d z.2) '' {z ∈ Ω | z.1 ∈ M})) :
    ∀ x ∈ M ∩ Prod.fst '' Ω, m ≤ f x + g x := by
  rintro x ⟨hxM, hx⟩
  obtain ⟨y, hy, he⟩ := (hg x hx).1
  have h1 : m ≤ ψ x + d y := hm ⟨(x, y), ⟨hy, hxM⟩, rfl⟩
  linarith [hψ x hxM]

end Projection

/-! ### Benders cuts -/

section Benders

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- The linear program `min d y`, `y ≥ 0`, `B y ≤ r`, has a feasible point with value at most `t` if
and only if `r v ≥ 0` for all `v ≥ 0` with `v B ≥ 0`, and `-r w ≤ t` for all `w ≥ 0` with
`w B ≥ -d` (Farkas' lemma; the infinite form of [HT, Propositions VIII.4–VIII.6][HT]). -/
theorem exists_nonneg_mulVec_le_and_dotProduct_le_iff (B : Matrix m n ℝ) (r : m → ℝ) (d : n → ℝ)
    (t : ℝ) :
    (∃ y, 0 ≤ y ∧ B *ᵥ y ≤ r ∧ d ⬝ᵥ y ≤ t) ↔
      (∀ v, 0 ≤ v → 0 ≤ v ᵥ* B → 0 ≤ r ⬝ᵥ v) ∧
        ∀ w, 0 ≤ w → -d ≤ w ᵥ* B → -(r ⬝ᵥ w) ≤ t := by
  constructor
  · rintro ⟨y, hy, hBy, hdy⟩
    have key : ∀ v, 0 ≤ v → v ᵥ* B ⬝ᵥ y ≤ r ⬝ᵥ v := fun v hv ↦ by
      rw [← dotProduct_mulVec, dotProduct_comm r]
      exact dotProduct_le_dotProduct_of_nonneg_left hBy hv
    refine ⟨fun v hv hvB ↦ (dotProduct_nonneg_of_nonneg hvB hy).trans (key v hv),
      fun w hw hwB ↦ ?_⟩
    have h := dotProduct_le_dotProduct_of_nonneg_right hwB hy
    rw [neg_dotProduct] at h
    linarith [key w hw]
  · rintro ⟨h₁, h₂⟩
    have h := (exists_nonneg_mulVec_le_iff (Matrix.fromRows B (Matrix.of fun _ : Unit ↦ d))
      (Sum.elim r fun _ ↦ t)).2 fun z hz hzB ↦ by
      obtain ⟨v, s, rfl⟩ : ∃ (v : m → ℝ) (s : Unit → ℝ), z = Sum.elim v s :=
        ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
      have hv : 0 ≤ v := fun i ↦ hz (.inl i)
      have hs : 0 ≤ s () := hz (.inr ())
      have hB' : 0 ≤ v ᵥ* B + s () • d := fun j ↦ by
        have := hzB j
        simpa [Matrix.vecMul_fromRows, vecMul, dotProduct] using this
      have hgoal : Sum.elim r (fun _ : Unit ↦ t) ⬝ᵥ Sum.elim v s = r ⬝ᵥ v + t * s () := by
        simp [dotProduct]
      rw [hgoal]
      rcases hs.eq_or_lt with h0 | h0
      · rw [← h0] at hB' ⊢
        simpa using h₁ v hv (by simpa using hB')
      · have h3 := h₂ ((s ())⁻¹ • v) (smul_nonneg (inv_pos.2 h0).le hv) fun j ↦ by
          have h4 : 0 ≤ (v ᵥ* B) j + s () * d j := hB' j
          rw [smul_vecMul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← sub_nonneg]
          have h5 : (s ())⁻¹ * (v ᵥ* B) j - -d j = (s ())⁻¹ * ((v ᵥ* B) j + s () * d j) := by
            field_simp
            ring
          rw [h5]
          exact mul_nonneg (inv_pos.2 h0).le h4
        rw [dotProduct_smul, smul_eq_mul] at h3
        have h6 := mul_le_mul_of_nonneg_left h3 h0.le
        rw [mul_neg, mul_inv_cancel_left₀ h0.ne'] at h6
        linarith
    obtain ⟨y, hy, hle⟩ := h
    refine ⟨y, hy, fun i ↦ ?_, ?_⟩
    · simpa [fromRows_mulVec] using hle (.inl i)
    · simpa [fromRows_mulVec, mulVec, dotProduct] using hle (.inr ())

/-- The dual feasible set `W = {w | w ≥ 0, w B ≥ -d}` of [HT, Section VIII.4.2][HT]. It does not
depend on `x`. -/
def bendersPolyhedron (B : Matrix m n ℝ) (d : n → ℝ) : Set (m → ℝ) :=
  {w | 0 ≤ w ∧ -d ≤ w ᵥ* B}

/-- The points of the recession cone `{v | v ≥ 0, v B ≥ 0}` of `W` with coordinate sum `1`. Its
vertices are the normalized extreme directions of `W`. -/
def bendersBase (B : Matrix m n ℝ) : Set (m → ℝ) :=
  {v | 0 ≤ v ∧ 0 ≤ v ᵥ* B ∧ ∑ i, v i = 1}

omit [Fintype n] in
private theorem bendersPolyhedron_eq (B : Matrix m n ℝ) (d : n → ℝ) :
    bendersPolyhedron B d = {w | 0 ≤ w ∧ (-Bᵀ) *ᵥ w ≤ d} := by
  ext w
  simp only [bendersPolyhedron, mem_ofPred_eq, neg_mulVec, mulVec_transpose, neg_le]

omit [Fintype n] in
private theorem bendersBase_eq (B : Matrix m n ℝ) :
    bendersBase B = {v | 0 ≤ v ∧ (Matrix.fromRows (-Bᵀ) (Matrix.fromRows
      (Matrix.of fun (_ : Unit) (_ : m) ↦ (1 : ℝ)) (Matrix.of fun (_ : Unit) (_ : m) ↦ (-1 : ℝ))))
        *ᵥ v ≤ Sum.elim (0 : n → ℝ) (Sum.elim (fun _ ↦ 1) fun _ ↦ -1)} := by
  ext v
  simp only [bendersBase, mem_ofPred_eq, fromRows_mulVec, neg_mulVec, mulVec_transpose, Pi.le_def,
    Sum.forall, Sum.elim_inl, Sum.elim_inr]
  simp [mulVec, dotProduct, le_antisymm_iff]

/-- `W` has finitely many vertices. -/
theorem finite_extremePoints_bendersPolyhedron (B : Matrix m n ℝ) (d : n → ℝ) :
    ((bendersPolyhedron B d).extremePoints ℝ).Finite := by
  rw [bendersPolyhedron_eq]
  exact finite_extremePoints_lp_le _ _

/-- `W` has finitely many normalized extreme directions. -/
theorem finite_extremePoints_bendersBase (B : Matrix m n ℝ) :
    ((bendersBase B).extremePoints ℝ).Finite := by
  rw [bendersBase_eq]
  exact finite_extremePoints_lp_le _ _

/-- **The finite form** ([HT, Proposition VIII.7][HT] for a fixed `x`, with `r = c - A x`): the
vertices of `W` and its normalized extreme directions suffice as test vectors. -/
theorem exists_nonneg_mulVec_le_and_dotProduct_le_iff_extremePoints (B : Matrix m n ℝ)
    (r : m → ℝ) (d : n → ℝ) (t : ℝ) :
    (∃ y, 0 ≤ y ∧ B *ᵥ y ≤ r ∧ d ⬝ᵥ y ≤ t) ↔
      (∀ v ∈ (bendersBase B).extremePoints ℝ, 0 ≤ r ⬝ᵥ v) ∧
        ∀ w ∈ (bendersPolyhedron B d).extremePoints ℝ, -(r ⬝ᵥ w) ≤ t := by
  rw [exists_nonneg_mulVec_le_and_dotProduct_le_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun v hv ↦ h₁ v (extremePoints_subset hv).1 (extremePoints_subset hv).2.1,
      fun w hw ↦ h₂ w (extremePoints_subset hw).1 (extremePoints_subset hw).2⟩
  rintro ⟨h₁, h₂⟩
  have hlin : ∀ s : Set (m → ℝ), Convex ℝ s → ConcaveOn ℝ s (r ⬝ᵥ ·) := fun s hs ↦
    (dotProductBilin ℝ ℝ r).concaveOn hs
  have hcv : ∀ {k : Type _} (M : Matrix k m ℝ) (b : k → ℝ), Convex ℝ {x | 0 ≤ x ∧ M *ᵥ x ≤ b} :=
    fun M b ↦ (convex_Ici (0 : m → ℝ)).inter ((convex_Iic b).linear_preimage M.mulVecLin)
  -- the recession cone: reduce to the base, a polytope
  have hcone : ∀ v, 0 ≤ v → 0 ≤ v ᵥ* B → 0 ≤ r ⬝ᵥ v := by
    have hbase : ∀ v ∈ bendersBase B, 0 ≤ r ⬝ᵥ v := by
      intro v hv
      have hbdd : BddBelow ((r ⬝ᵥ ·) '' bendersBase B) := by
        refine ⟨-∑ i, |r i|, forall_mem_image.2 fun u hu ↦ ?_⟩
        rw [dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hu1 : u i ≤ 1 := hu.2.2 ▸
          Finset.single_le_sum (fun j _ ↦ hu.1 j) (Finset.mem_univ i)
        have hu0 : 0 ≤ u i := hu.1 i
        have h3 := neg_abs_le (r i)
        nlinarith [abs_nonneg (r i)]
      have hne : (bendersBase B).Nonempty := ⟨v, hv⟩
      have := h₁
      rw [bendersBase_eq] at hv hbdd hne this
      obtain ⟨u, hu, hmin⟩ := ConcaveOn.exists_mem_extremePoints_isMinOn_lp_le
        (hlin _ (hcv _ _)) hbdd hne
      exact (this u hu).trans (isMinOn_iff.1 hmin v hv)
    intro v hv hvB
    have hs : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ ↦ hv i
    rcases hs.eq_or_lt with h0 | h0
    · have : v = 0 := funext fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hv i).1 h0.symm i (Finset.mem_univ i)
      simp [this]
    · have h3 := hbase ((∑ i, v i)⁻¹ • v) ⟨smul_nonneg (inv_pos.2 h0).le hv, by
        rw [smul_vecMul]
        exact smul_nonneg (inv_pos.2 h0).le hvB, by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ h0.ne'⟩
      rw [dotProduct_smul, smul_eq_mul] at h3
      exact nonneg_of_mul_nonneg_right h3 (inv_pos.2 h0)
  refine ⟨hcone, fun w hw hwB ↦ ?_⟩
  have hw' : w ∈ bendersPolyhedron B d := ⟨hw, hwB⟩
  have := h₂
  rw [bendersPolyhedron_eq] at hw' this
  have hbdd := (bddBelow_image_lp_le_iff ⟨w, hw'⟩ r).2 fun u hu hBu ↦ hcone u hu (by
    rwa [neg_mulVec, mulVec_transpose, neg_nonpos] at hBu)
  obtain ⟨u, hu, hmin⟩ := ConcaveOn.exists_mem_extremePoints_isMinOn_lp_le
    (hlin _ (hcv _ _)) hbdd ⟨w, hw'⟩
  have h3 : r ⬝ᵥ u ≤ r ⬝ᵥ w := isMinOn_iff.1 hmin w hw'
  linarith [this u hu]

/-- The linear form `(x, t) ↦ w (A x) - s t` on the space of the variables `(x, t)`. -/
noncomputable def bendersForm (A : Matrix m l ℝ) (w : m → ℝ) (s : ℝ) : (l → ℝ) × ℝ →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ w ∘ₗ A.mulVecLin ∘ₗ LinearMap.fst ℝ _ _ - s • LinearMap.snd ℝ _ _

/-- The value of `ConvexAnalysis.bendersForm`. -/
theorem bendersForm_apply (A : Matrix m l ℝ) (w : m → ℝ) (s : ℝ) (p : (l → ℝ) × ℝ) :
    bendersForm A w s p = w ⬝ᵥ A *ᵥ p.1 - s * p.2 := by
  simp [bendersForm, dotProductBilin]

/-- The index type of the Benders cuts: normalized extreme directions and vertices of `W`. -/
abbrev BendersIndex (B : Matrix m n ℝ) (d : n → ℝ) : Type _ :=
  (bendersBase B).extremePoints ℝ ⊕ (bendersPolyhedron B d).extremePoints ℝ

/-- The left-hand sides of the Benders cuts: the feasibility cut `(A x) v ≤ c v` for an extreme
direction `v` ([HT, Proposition VIII.5][HT], (26)) and the optimality cut `(A x) w - t ≤ c w` for a
vertex `w` ([HT, Proposition VIII.6][HT], (27)). -/
noncomputable def bendersCut (A : Matrix m l ℝ) (B : Matrix m n ℝ) (d : n → ℝ) :
    BendersIndex B d → (l → ℝ) × ℝ →ₗ[ℝ] ℝ :=
  Sum.elim (fun v ↦ bendersForm A v 0) fun w ↦ bendersForm A w 1

/-- The right-hand sides of the Benders cuts. -/
def bendersRhs (B : Matrix m n ℝ) (c : m → ℝ) (d : n → ℝ) : BendersIndex B d → ℝ :=
  Sum.elim (fun v ↦ c ⬝ᵥ (v : m → ℝ)) fun w ↦ c ⬝ᵥ (w : m → ℝ)

/-- **The Benders cuts describe the constraint set** ([HT, Proposition VIII.7][HT]): the points
`(x, t) ∈ X` for which some `y ≥ 0` satisfies `A x + B y ≤ c` and `d y ≤ t` are the points of `X`
that satisfy the finitely many cuts. -/
theorem setOf_exists_eq_relaxedSet_bendersCut (A : Matrix m l ℝ) (B : Matrix m n ℝ) (c : m → ℝ)
    (d : n → ℝ) (X : Set ((l → ℝ) × ℝ)) :
    {p ∈ X | ∃ y, 0 ≤ y ∧ A *ᵥ p.1 + B *ᵥ y ≤ c ∧ d ⬝ᵥ y ≤ p.2} =
      relaxedSet X (bendersCut A B d) (bendersRhs B c d) univ := by
  ext ⟨x, t⟩
  refine and_congr_right fun _ ↦ ?_
  have h := exists_nonneg_mulVec_le_and_dotProduct_le_iff_extremePoints B (c - A *ᵥ x) d t
  simp only [le_sub_iff_add_le', sub_dotProduct] at h
  rw [h]
  simp only [mem_univ, forall_true_left, Sum.forall, bendersCut, bendersRhs, Sum.elim_inl,
    Sum.elim_inr, bendersForm_apply, Subtype.forall, zero_mul, one_mul, sub_zero]
  refine and_congr (forall₂_congr fun v _ ↦ ?_) (forall₂_congr fun w _ ↦ ?_)
  · rw [add_zero, dotProduct_comm v]
  · rw [dotProduct_comm w]
    constructor <;> intro h <;> linarith

/-- **Recession directions** ([HT, Corollary VIII.3][HT]): let `p = (x, t)` be feasible and
`z = (u, s)` a direction in which `X` recedes from `p`. Then `z` is a recession direction of the
constraint set at `p` if and only if `(A u) v ≤ 0` for the extreme directions `v` of `W` and
`(A u) w ≤ s` for its vertices `w`. -/
theorem forall_add_smul_mem_benders_iff (A : Matrix m l ℝ) (B : Matrix m n ℝ) (c : m → ℝ)
    (d : n → ℝ) {X : Set ((l → ℝ) × ℝ)} {p z : (l → ℝ) × ℝ}
    (hp : p ∈ {p ∈ X | ∃ y, 0 ≤ y ∧ A *ᵥ p.1 + B *ᵥ y ≤ c ∧ d ⬝ᵥ y ≤ p.2})
    (hz : ∀ θ : ℝ, 0 ≤ θ → p + θ • z ∈ X) :
    (∀ θ : ℝ, 0 ≤ θ →
      p + θ • z ∈ {p ∈ X | ∃ y, 0 ≤ y ∧ A *ᵥ p.1 + B *ᵥ y ≤ c ∧ d ⬝ᵥ y ≤ p.2}) ↔
      (∀ v ∈ (bendersBase B).extremePoints ℝ, v ⬝ᵥ A *ᵥ z.1 ≤ 0) ∧
        ∀ w ∈ (bendersPolyhedron B d).extremePoints ℝ, w ⬝ᵥ A *ᵥ z.1 ≤ z.2 := by
  rw [setOf_exists_eq_relaxedSet_bendersCut] at hp ⊢
  have key : (∀ i, bendersCut A B d i z ≤ 0) ↔
      (∀ v ∈ (bendersBase B).extremePoints ℝ, v ⬝ᵥ A *ᵥ z.1 ≤ 0) ∧
        ∀ w ∈ (bendersPolyhedron B d).extremePoints ℝ, w ⬝ᵥ A *ᵥ z.1 ≤ z.2 := by
    simp [Sum.forall, bendersCut, bendersForm_apply]
  rw [← key]
  constructor
  · intro h i
    by_contra! hi
    obtain ⟨θ, hθ⟩ := exists_nat_gt
      ((bendersRhs B c d i - bendersCut A B d i p) / bendersCut A B d i z)
    have h1 := (h θ θ.cast_nonneg).2 i (mem_univ i)
    rw [div_lt_iff₀ hi] at hθ
    rw [map_add, map_smul, smul_eq_mul] at h1
    linarith
  · intro h θ hθ
    refine ⟨hz θ hθ, fun i hi ↦ ?_⟩
    have h1 := hp.2 i hi
    have h2 := mul_nonpos_of_nonneg_of_nonpos hθ (h i)
    rw [map_add, map_smul, smul_eq_mul]
    linarith

/-- **Benders decomposition is finite** ([HT, Theorem VIII.4][HT]): if every cut is violated by a
point of the current relaxation, or by a recession direction that satisfies the cuts before it (in
the extension to unbounded sets), there are at most as many iterations as vertices and extreme
directions of `W`. -/
theorem benders_length_le (A : Matrix m l ℝ) (B : Matrix m n ℝ) (c : m → ℝ) (d : n → ℝ)
    {X : Set ((l → ℝ) × ℝ)} {N : ℕ} {i : Fin N → BendersIndex B d}
    (h : ∀ k, (∃ p ∈ relaxedSet X (bendersCut A B d) (bendersRhs B c d) (i '' Iio k),
        bendersRhs B c d (i k) < bendersCut A B d (i k) p) ∨
      ∃ u, (∀ j < k, bendersCut A B d (i j) u ≤ 0) ∧ 0 < bendersCut A B d (i k) u) :
    N ≤ Nat.card (BendersIndex B d) := by
  have := (finite_extremePoints_bendersBase B).to_subtype
  have := (finite_extremePoints_bendersPolyhedron B d).to_subtype
  have := Fintype.ofFinite (BendersIndex B d)
  rw [Nat.card_eq_fintype_card]
  exact outerApprox_length_le h

end Benders

/-! ### Piecewise linear approximation of separable quadratic functions -/

section PardalosRosen

variable {ι : Type*} [Fintype ι]

/-- The piecewise linear interpolant of `g` at the points `i β / k`: in each cell of length `β / k`
the secant of `g` ([HT, Section VIII.3.2][HT]). It is meant for `k ≠ 0` and `t ∈ [0, β]`. -/
noncomputable def uniformInterpolant (g : ℝ → ℝ) (β : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  secant g (⌊t / (β / k)⌋₊ * (β / k)) ((⌊t / (β / k)⌋₊ + 1) * (β / k)) t

/-- The point `t ≥ 0` lies in the cell with the number `⌊t / (β / k)⌋`. -/
theorem mem_Icc_cell {β : ℝ} {k : ℕ} (hβ : 0 < β) (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Icc (⌊t / (β / k)⌋₊ * (β / k)) ((⌊t / (β / k)⌋₊ + 1) * (β / k)) := by
  have hδ : 0 < β / k := div_pos hβ (by positivity)
  exact ⟨(le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg ht hδ.le)),
    ((div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)).le⟩

/-- The interpolant agrees with `g` at the nodes. -/
theorem uniformInterpolant_node (g : ℝ → ℝ) {β : ℝ} {k : ℕ} (hβ : 0 < β) (hk : k ≠ 0) (i : ℕ) :
    uniformInterpolant g β k (i * (β / k)) = g (i * (β / k)) := by
  have hδ : 0 < β / k := div_pos hβ (by positivity)
  rw [uniformInterpolant, mul_div_cancel_right₀ _ hδ.ne', Nat.floor_natCast, secant_left]

/-- On every closed cell the interpolant is the secant. -/
theorem uniformInterpolant_eq_secant (g : ℝ → ℝ) {β : ℝ} {k : ℕ} (hβ : 0 < β) (hk : k ≠ 0) (i : ℕ)
    {t : ℝ} (ht : t ∈ Icc (i * (β / k)) ((i + 1) * (β / k))) :
    uniformInterpolant g β k t = secant g (i * (β / k)) ((i + 1) * (β / k)) t := by
  have hδ : 0 < β / k := div_pos hβ (by positivity)
  rcases ht.2.eq_or_lt with h | h
  · have := uniformInterpolant_node g hβ hk (i + 1)
    push_cast at this
    rw [h, this, secant_right]
  · have : ⌊t / (β / k)⌋₊ = i := by
      rw [Nat.floor_eq_iff (div_nonneg ((by positivity : (0 : ℝ) ≤ i * (β / k)).trans ht.1) hδ.le)]
      exact ⟨(le_div_iff₀ hδ).2 ht.1, (div_lt_iff₀ hδ).2 h⟩
    rw [uniformInterpolant, this]

/-- With one cell the interpolant is the secant on `[0, β]`. -/
theorem uniformInterpolant_one (g : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : t ∈ Icc 0 β) :
    uniformInterpolant g β 1 t = secant g 0 β t := by
  have := uniformInterpolant_eq_secant g hβ one_ne_zero 0 (t := t) (by simpa using ht)
  simpa using this

/-- **The cell error**: a concave quadratic function exceeds its interpolant on `k` cells by at most
`λ (β / k)² / 8`, and is never below it ([HT, Proposition VII.18][HT] in each cell). -/
theorem sub_uniformInterpolant_mem_Icc {q lam β : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (hβ : 0 < β)
    (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    q * t - lam / 2 * t ^ 2 - uniformInterpolant (fun t ↦ q * t - lam / 2 * t ^ 2) β k t ∈
      Icc 0 (lam * β ^ 2 / k ^ 2 / 8) := by
  have hcell := mem_Icc_cell hβ hk ht
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [uniformInterpolant, BranchAndBound.secant_quadratic hcell]
  set i : ℝ := (⌊t / (β / k)⌋₊ : ℝ)
  have h1 := sub_nonneg.2 hcell.1
  have h2 := sub_nonneg.2 hcell.2
  have h3 := mul_nonneg (div_nonneg hlam zero_le_two) (mul_nonneg h1 h2)
  constructor
  · linarith
  · have h4 : (t - i * (β / k)) * ((i + 1) * (β / k) - t) ≤ (β / k) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((t - i * (β / k)) - ((i + 1) * (β / k) - t))]
    have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg hlam zero_le_two)
    have h6 : lam / 2 * ((β / k) ^ 2 / 4) = lam * β ^ 2 / k ^ 2 / 8 := by
      field_simp
      ring
    linarith

/-- The number `η = min {1, |x̄ / (β / 2) - 1|}` of [HT, Section VIII.3.2][HT], (19), where
`x̄ = q / λ` is the unconstrained maximizer of `q t - λ t² / 2`. In the book the `- 1` in (19)
stands outside the absolute value, a misprint: `0 ≤ η ≤ 1`, the proof of Lemma VIII.1 and the remark
after Corollary VIII.1 hold for the form given here. -/
noncomputable def pardalosRosenEta (q lam β : ℝ) : ℝ := min 1 |2 * (q / lam) / β - 1|

/-- The range of `q t - λ t² / 2` on `[0, β]` is at least `λ β² (1 + η)² / 8` (the four cases in the
proof of [HT, Lemma VIII.1][HT]). -/
theorem exists_quadratic_sub_ge {q lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) :
    ∃ u ∈ Icc 0 β, ∃ v ∈ Icc 0 β, lam * β ^ 2 * (1 + pardalosRosenEta q lam β) ^ 2 / 8 ≤
      (q * u - lam / 2 * u ^ 2) - (q * v - lam / 2 * v ^ 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = q / lam := ⟨_, rfl⟩
  have hq : q = lam * x := by rw [hx]; field_simp
  have h0 : (0 : ℝ) ∈ Icc 0 β := ⟨le_rfl, hβ.le⟩
  have h1 : β ∈ Icc 0 β := ⟨hβ.le, le_rfl⟩
  have hη : 0 ≤ pardalosRosenEta q lam β := le_min zero_le_one (abs_nonneg _)
  have hη1 : pardalosRosenEta q lam β ≤ 1 := min_le_left _ _
  have hη2 : pardalosRosenEta q lam β ≤ |2 * x / β - 1| := hx ▸ min_le_right _ _
  set η := pardalosRosenEta q lam β
  have hsq : (1 + η) ^ 2 ≤ 4 := by nlinarith
  have hlb : 0 < lam * β ^ 2 := by positivity
  have hbig : lam * β ^ 2 * (1 + η) ^ 2 / 8 ≤ lam * β ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hlb.le]
  rcases le_or_gt x 0 with hx0 | hx0
  · refine ⟨0, h0, β, h1, hbig.trans ?_⟩
    rw [hq]
    nlinarith [mul_nonneg (mul_nonneg hlam.le hβ.le) (neg_nonneg.2 hx0)]
  rcases le_or_gt β x with hxβ | hxβ
  · refine ⟨β, h1, 0, h0, hbig.trans ?_⟩
    rw [hq]
    nlinarith [mul_nonneg (mul_nonneg hlam.le hβ.le) (sub_nonneg.2 hxβ)]
  rcases le_total (2 * x) β with hhalf | hhalf
  · -- `x` in the left half: compare with the right end point
    refine ⟨x, ⟨hx0.le, hxβ.le⟩, β, h1, ?_⟩
    have h2 : 2 * x / β - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hβ]; exact hhalf
    rw [abs_of_nonpos h2] at hη2
    have h3 : β * (1 + η) ≤ 2 * (β - x) := by
      have := mul_le_mul_of_nonneg_left hη2 hβ.le
      have e : β * -(2 * x / β - 1) = β - 2 * x := by field_simp; ring
      linarith
    have h4 : (β * (1 + η)) ^ 2 ≤ (2 * (β - x)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    rw [hq]
    nlinarith [mul_le_mul_of_nonneg_left h4 hlam.le]
  · refine ⟨x, ⟨hx0.le, hxβ.le⟩, 0, h0, ?_⟩
    have h2 : 0 ≤ 2 * x / β - 1 := by rw [sub_nonneg, one_le_div hβ]; exact hhalf
    rw [abs_of_nonneg h2] at hη2
    have h3 : β * (1 + η) ≤ 2 * x := by
      have := mul_le_mul_of_nonneg_left hη2 hβ.le
      have e : β * (2 * x / β - 1) = 2 * x - β := by field_simp
      linarith
    have h4 : (β * (1 + η)) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    rw [hq]
    nlinarith [mul_le_mul_of_nonneg_left h4 hlam.le]

/-- `0 ≤ η ≤ 1`. -/
theorem pardalosRosenEta_mem_Icc (q lam β : ℝ) : pardalosRosenEta q lam β ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩

/-- `η = 1` if the unconstrained maximizer is not inside the interval. -/
theorem pardalosRosenEta_eq_one {q lam β : ℝ} (hβ : 0 < β) (h : q / lam ∉ Ioo 0 β) :
    pardalosRosenEta q lam β = 1 := by
  refine min_eq_left ?_
  rcases le_or_gt (q / lam) 0 with h0 | h0
  · refine le_abs.2 (.inr ?_)
    have : 2 * (q / lam) / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le
    linarith
  · have h1 : β ≤ q / lam := not_lt.1 fun h1 ↦ h ⟨h0, h1⟩
    refine le_abs.2 (.inl ?_)
    have : 2 ≤ 2 * (q / lam) / β := (le_div_iff₀ hβ).2 (by linarith)
    linarith

variable {q lam β : ι → ℝ} {k : ι → ℕ}

/-- **The range of a separable concave quadratic function** on a box ([HT, Lemma VIII.1][HT],
without the normalization of the coefficients). -/
theorem exists_sum_quadratic_sub_ge (hlam : ∀ j, 0 < lam j) (hβ : ∀ j, 0 < β j) :
    ∃ u ∈ Icc 0 β, ∃ v ∈ Icc 0 β,
      (∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2) / 8 ≤
        ∑ j, (q j * u j - lam j / 2 * u j ^ 2) - ∑ j, (q j * v j - lam j / 2 * v j ^ 2) := by
  choose u hu v hv h using fun j ↦ exists_quadratic_sub_ge (q := q j) (hlam j) (hβ j)
  refine ⟨u, ⟨fun j ↦ (hu j).1, fun j ↦ (hu j).2⟩, v, ⟨fun j ↦ (hv j).1, fun j ↦ (hv j).2⟩, ?_⟩
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ ↦ h j

/-- The denominator in the Pardalos–Rosen bound is positive. -/
theorem sum_mul_one_add_pardalosRosenEta_pos [Nonempty ι] (hlam : ∀ j, 0 < lam j)
    (hβ : ∀ j, 0 < β j) :
    0 < ∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2 :=
  Finset.sum_pos (fun j _ ↦ by
    have h1 := hlam j
    have h2 := hβ j
    have h3 := (pardalosRosenEta_mem_Icc (q j) (lam j) (β j)).1
    positivity) Finset.univ_nonempty

variable {F : Type*} {Ω : Set ((ι → ℝ) × F)} {d : F → ℝ} {z : (ι → ℝ) × F} {δ : ℝ}

/-- The absolute form of the Pardalos–Rosen bound: a minimizer of the interpolated problem is
optimal up to `∑ j, λ j (β j / k j)² / 8` (the proof of [HT, Theorem VIII.3][HT]). -/
theorem sub_le_sum_of_isMinOn_uniformInterpolant (hlam : ∀ j, 0 ≤ lam j) (hβ : ∀ j, 0 < β j)
    (hk : ∀ j, k j ≠ 0) (hΩ : ∀ w ∈ Ω, w.1 ∈ Icc 0 β) (hz : z ∈ Ω)
    (hmin : IsMinOn (fun w : (ι → ℝ) × F ↦ ∑ j, uniformInterpolant
      (fun t ↦ q j * t - lam j / 2 * t ^ 2) (β j) (k j) (w.1 j) + d w.2) Ω z) :
    ∀ w ∈ Ω, (∑ j, (q j * z.1 j - lam j / 2 * z.1 j ^ 2) + d z.2) -
      (∑ j, (q j * w.1 j - lam j / 2 * w.1 j ^ 2) + d w.2) ≤
        (∑ j, lam j * β j ^ 2 / k j ^ 2) / 8 := by
  intro w hw
  have h1 := isMinOn_iff.1 hmin w hw
  have h2 : ∑ j, (q j * z.1 j - lam j / 2 * z.1 j ^ 2) - ∑ j, uniformInterpolant
      (fun t ↦ q j * t - lam j / 2 * t ^ 2) (β j) (k j) (z.1 j) ≤
        (∑ j, lam j * β j ^ 2 / k j ^ 2) / 8 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦
      (sub_uniformInterpolant_mem_Icc (hlam j) (hβ j) (hk j) ((hΩ z hz).1 j)).2
  have h3 : ∑ j, uniformInterpolant (fun t ↦ q j * t - lam j / 2 * t ^ 2) (β j) (k j) (w.1 j) ≤
      ∑ j, (q j * w.1 j - lam j / 2 * w.1 j ^ 2) :=
    Finset.sum_le_sum fun j _ ↦ sub_nonneg.1
      (sub_uniformInterpolant_mem_Icc (hlam j) (hβ j) (hk j) ((hΩ w hw).1 j)).1
  linarith

/-- **The error bound of Pardalos and Rosen** ([HT, Theorem VIII.3][HT]): relative to a bound `δ` of
the range of `f` on the box, a minimizer of the interpolated problem has an error of at most
`∑ ρ j / k j² / ∑ ρ j (1 + η j)²`, with `ρ j = λ j β j²`. -/
theorem sub_le_mul_of_isMinOn_uniformInterpolant (hlam : ∀ j, 0 < lam j) (hβ : ∀ j, 0 < β j)
    (hk : ∀ j, k j ≠ 0) (hΩ : ∀ w ∈ Ω, w.1 ∈ Icc 0 β) (hz : z ∈ Ω)
    (hmin : IsMinOn (fun w : (ι → ℝ) × F ↦ ∑ j, uniformInterpolant
      (fun t ↦ q j * t - lam j / 2 * t ^ 2) (β j) (k j) (w.1 j) + d w.2) Ω z)
    (hδ : ∀ u ∈ Icc 0 β, ∀ v ∈ Icc 0 β,
      ∑ j, (q j * u j - lam j / 2 * u j ^ 2) - ∑ j, (q j * v j - lam j / 2 * v j ^ 2) ≤ δ) :
    ∀ w ∈ Ω, (∑ j, (q j * z.1 j - lam j / 2 * z.1 j ^ 2) + d z.2) -
      (∑ j, (q j * w.1 j - lam j / 2 * w.1 j ^ 2) + d w.2) ≤
        (∑ j, lam j * β j ^ 2 / k j ^ 2) /
          (∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2) * δ := by
  intro w hw
  refine (sub_le_sum_of_isMinOn_uniformInterpolant (fun j ↦ (hlam j).le) hβ hk hΩ hz hmin
    w hw).trans ?_
  obtain ⟨u, hu, v, hv, huv⟩ := exists_sum_quadratic_sub_ge (q := q) hlam hβ
  have h1 := huv.trans (hδ u hu v hv)
  set den := ∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2
  set num := ∑ j, lam j * β j ^ 2 / (k j : ℝ) ^ 2
  have hnum : 0 ≤ num := Finset.sum_nonneg fun j _ ↦ by
    have := hlam j
    positivity
  rcases isEmpty_or_nonempty ι with h | h
  · simp [num]
  have hden : 0 < den := sum_mul_one_add_pardalosRosenEta_pos hlam hβ
  calc num / 8 = num / den * (den / 8) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_nonneg hnum hden.le)

/-- **One linear program** ([HT, Corollary VIII.1][HT]): the bound for the minimizer of the problem
in which every quadratic term is replaced by its secant, that is, `f` by its convex envelope on the
box. -/
theorem sub_le_mul_of_isMinOn_secant (hlam : ∀ j, 0 < lam j) (hβ : ∀ j, 0 < β j)
    (hΩ : ∀ w ∈ Ω, w.1 ∈ Icc 0 β) (hz : z ∈ Ω)
    (hmin : IsMinOn (fun w : (ι → ℝ) × F ↦ ∑ j, secant
      (fun t ↦ q j * t - lam j / 2 * t ^ 2) 0 (β j) (w.1 j) + d w.2) Ω z)
    (hδ : ∀ u ∈ Icc 0 β, ∀ v ∈ Icc 0 β,
      ∑ j, (q j * u j - lam j / 2 * u j ^ 2) - ∑ j, (q j * v j - lam j / 2 * v j ^ 2) ≤ δ) :
    ∀ w ∈ Ω, (∑ j, (q j * z.1 j - lam j / 2 * z.1 j ^ 2) + d z.2) -
      (∑ j, (q j * w.1 j - lam j / 2 * w.1 j ^ 2) + d w.2) ≤
        (∑ j, lam j * β j ^ 2) /
          (∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2) * δ := by
  have he : ∀ w ∈ Ω, ∑ j, uniformInterpolant (fun t ↦ q j * t - lam j / 2 * t ^ 2) (β j) 1
      (w.1 j) = ∑ j, secant (fun t ↦ q j * t - lam j / 2 * t ^ 2) 0 (β j) (w.1 j) :=
    fun w hw ↦ Finset.sum_congr rfl fun j _ ↦
      uniformInterpolant_one _ (hβ j) ⟨(hΩ w hw).1 j, (hΩ w hw).2 j⟩
  have h := sub_le_mul_of_isMinOn_uniformInterpolant (k := fun _ ↦ 1) hlam hβ
    (fun _ ↦ one_ne_zero) hΩ hz (isMinOn_iff.2 fun w hw ↦ by
      rw [he z hz, he w hw]
      exact isMinOn_iff.1 hmin w hw) hδ
  simpa using h

/-- The relative error `σ` in [HT, Corollary VIII.1][HT] lies between `1 / 4` and `1` (compare the
remark after the corollary, p. 398; its strict inequality `σ < 1` is not formalized). -/
theorem sum_div_sum_pardalosRosenEta_mem_Icc [Nonempty ι] (hlam : ∀ j, 0 < lam j)
    (hβ : ∀ j, 0 < β j) :
    (∑ j, lam j * β j ^ 2) /
      (∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2) ∈
        Icc (1 / 4) 1 := by
  have hpos : ∀ j, 0 < lam j * β j ^ 2 := fun j ↦ mul_pos (hlam j) (pow_pos (hβ j) 2)
  have hη := fun j ↦ pardalosRosenEta_mem_Icc (q j) (lam j) (β j)
  have h1 : ∑ j, lam j * β j ^ 2 ≤
      ∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_right (hpos j).le
      (one_le_pow₀ (by linarith [(hη j).1]))
  have h2 : ∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2 ≤
      4 * ∑ j, lam j * β j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have : (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2 ≤ 4 := by
      nlinarith [(hη j).1, (hη j).2]
    nlinarith [hpos j]
  have h0 : 0 < ∑ j, lam j * β j ^ 2 := Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty
  exact ⟨(le_div_iff₀ (h0.trans_le h1)).2 (by linarith), (div_le_one (h0.trans_le h1)).2 h1⟩

/-- The relative error in [HT, Corollary VIII.1][HT] is `1 / 4` (the remark after it) if no
unconstrained maximizer `q j / λ j` lies inside its interval. -/
theorem sum_div_sum_pardalosRosenEta_eq [Nonempty ι] (hlam : ∀ j, 0 < lam j)
    (hβ : ∀ j, 0 < β j) (h : ∀ j, q j / lam j ∉ Ioo 0 (β j)) :
    (∑ j, lam j * β j ^ 2) /
      (∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2) = 1 / 4 := by
  have h0 : 0 < ∑ j, lam j * β j ^ 2 :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hlam j) (pow_pos (hβ j) 2)) Finset.univ_nonempty
  simp only [fun j ↦ pardalosRosenEta_eq_one (hβ j) (h j), ← Finset.sum_mul]
  field_simp
  norm_num

/-- **The number of cells for a given accuracy** ([HT, Corollary VIII.2][HT]): with
`k j² ≥ n ρ j / (ε ∑ i, ρ i (1 + η i)²)`, a minimizer of the interpolated problem is optimal up to
`ε δ`. -/
theorem sub_le_mul_of_isMinOn_of_le_sq {ε : ℝ} (hε : 0 < ε) (hlam : ∀ j, 0 < lam j)
    (hβ : ∀ j, 0 < β j) (hΩ : ∀ w ∈ Ω, w.1 ∈ Icc 0 β) (hz : z ∈ Ω)
    (hmin : IsMinOn (fun w : (ι → ℝ) × F ↦ ∑ j, uniformInterpolant
      (fun t ↦ q j * t - lam j / 2 * t ^ 2) (β j) (k j) (w.1 j) + d w.2) Ω z)
    (hδ : ∀ u ∈ Icc 0 β, ∀ v ∈ Icc 0 β,
      ∑ j, (q j * u j - lam j / 2 * u j ^ 2) - ∑ j, (q j * v j - lam j / 2 * v j ^ 2) ≤ δ)
    (hkε : ∀ i, Fintype.card ι * (lam i * β i ^ 2) / (ε *
      ∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2) ≤ (k i : ℝ) ^ 2) :
    ∀ w ∈ Ω, (∑ j, (q j * z.1 j - lam j / 2 * z.1 j ^ 2) + d z.2) -
      (∑ j, (q j * w.1 j - lam j / 2 * w.1 j ^ 2) + d w.2) ≤ ε * δ := by
  intro w hw
  have hk : ∀ j, k j ≠ 0 := fun j hj ↦ by
    have : Nonempty ι := ⟨j⟩
    have h1 := hkε j
    rw [hj, Nat.cast_zero, zero_pow two_ne_zero] at h1
    have h2 := hlam j
    have h3 := hβ j
    have h4 := sum_mul_one_add_pardalosRosenEta_pos (q := q) hlam hβ
    have h5 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    exact h1.not_gt (by positivity)
  refine (sub_le_mul_of_isMinOn_uniformInterpolant hlam hβ hk hΩ hz hmin hδ w hw).trans ?_
  have hδ0 : 0 ≤ δ := by
    have := hδ _ (hΩ z hz) _ (hΩ z hz)
    rwa [sub_self] at this
  refine mul_le_mul_of_nonneg_right ?_ hδ0
  rcases isEmpty_or_nonempty ι with h | h
  · simp [hε.le]
  have hden := sum_mul_one_add_pardalosRosenEta_pos (q := q) hlam hβ
  set den := ∑ j, lam j * β j ^ 2 * (1 + pardalosRosenEta (q j) (lam j) (β j)) ^ 2
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hden]
  calc ∑ j, lam j * β j ^ 2 / (k j : ℝ) ^ 2 ≤ ∑ _j : ι, ε * den / Fintype.card ι := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hkj : (0 : ℝ) < (k j : ℝ) ^ 2 := by
          have := hk j
          positivity
        have h1 := (div_le_iff₀ (mul_pos hε hden)).1 (hkε j)
        rw [div_le_div_iff₀ hkj hn]
        linarith
    _ = ε * den := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

end PardalosRosen

/-! ### Branch and bound in the nonlinear variables -/

namespace BranchAndBound

open Box

section Partial

variable {ι : Type*} [Fintype ι] {F : Type*} {f : (ι → ℝ) → ℝ} {g : F → ℝ}
  {Ω : Set ((ι → ℝ) × F)} {a b : ι → ℝ} {R : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) → ℝ} {ω : ℝ → ℝ}

/-- The bound of a box `B` in the variables `x`: the infimum of the relaxation `R B x + g y` over
the points `(x, y) ∈ Ω` with `x ∈ B` ([HT, Section VIII.2][HT], (5)). On a box without such a point
it is the junk value `sInf ∅ = 0`; no theorem depends on it, as for
`ConvexAnalysis.BranchAndBound.relaxationBoxBound`. -/
noncomputable def partialBoxBound (Ω : Set ((ι → ℝ) × F)) (g : F → ℝ)
    (R : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) → ℝ) (B : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  sInf ((fun z ↦ R B z.1 + g z.2) '' (Icc B.1 B.2 ×ˢ univ ∩ Ω))

omit [Fintype ι] in
/-- A subdivision in the variables `x` gives one of the set `Ω` in the variables `(x, y)`. -/
theorem isSubdivision_prod_univ {κ : Type*} {S : List κ → Set (ι → ℝ)} {D : Set (ι → ℝ)}
    (hS : IsSubdivision D S) (hΩ : ∀ z ∈ Ω, z.1 ∈ D) :
    IsSubdivision Ω fun p ↦ S p ×ˢ (univ : Set F) where
  subset_root z hz := ⟨hS.subset_root (hΩ z hz), mem_univ _⟩
  subset_parent p i := prod_mono (hS.subset_parent p i) subset_rfl
  inter_subset_iUnion p z hz := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hS.inter_subset_iUnion p ⟨hz.1.1, hΩ z hz.2⟩)
    exact mem_iUnion.2 ⟨i, hi, mem_univ _⟩

/-- The bound of a box is at most the objective at every point of `Ω` over the box. -/
theorem partialBoxBound_le (hR : IsBoxRelaxation f a b R ω) (hf : ContinuousOn f (Icc a b))
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) {B : (ι → ℝ) × (ι → ℝ)} (hB : B.1 ≤ B.2)
    (hBab : Icc B.1 B.2 ⊆ Icc a b) {z : (ι → ℝ) × F} (hz : z ∈ Icc B.1 B.2 ×ˢ univ ∩ Ω) :
    partialBoxBound Ω g R B ≤ f z.1 + g z.2 := by
  obtain ⟨m, hm⟩ := hR.bddBelow_image (D := univ) hf hB hBab
  obtain ⟨m', hm'⟩ := hg
  have hbdd : BddBelow ((fun z ↦ R B z.1 + g z.2) '' (Icc B.1 B.2 ×ˢ univ ∩ Ω)) :=
    ⟨m + m', forall_mem_image.2 fun w hw ↦
      add_le_add (hm (mem_image_of_mem _ ⟨hw.1.1, mem_univ _⟩)) (hm' (mem_image_of_mem _ hw.2))⟩
  exact (csInf_le hbdd (mem_image_of_mem _ hz)).trans
    (add_le_add (hR.le B hB hBab _ hz.1.1) le_rfl)

variable [Nonempty ι] [DecidableEq ι] {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool}
  {x : ℕ → (ι → ℝ) × F}

/-- The bounds of the boxes in the bisection tree are lower bounds in the sense of branch and
bound. -/
theorem isLowerBound_partialBoxBound (hR : IsBoxRelaxation f a b R ω) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) :
    IsLowerBound Ω (fun z ↦ f z.1 + g z.2) (fun p ↦ bisectionSet a b p ×ˢ (univ : Set F))
      fun p ↦ partialBoxBound Ω g R (bisectionTree a b p) :=
  fun p _ hz ↦ partialBoxBound_le hR hf hg (bisectionTree_fst_le_snd hab p)
    (bisectionSet_subset hab p) hz

/-- **Consistency**: if the iterates `x k` minimize the relaxed node problems, bounds and incumbent
values approach each other along nested boxes. This is the step "it suffices to show that the
bounding operation is consistent" in the proofs of [HT, Theorems VIII.1, VIII.2][HT]. -/
theorem isConsistentRun_partialBoxBound
    (h : IsRun Ω (fun z ↦ f z.1 + g z.2) (fun p ↦ bisectionSet a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g R (bisectionTree a b p)) P sel x)
    (hx : ∀ k, IsMinOn (fun z ↦ R (bisectionTree a b (sel k)) z.1 + g z.2)
      (bisectionSet a b (sel k) ×ˢ univ ∩ Ω) (x k))
    (hR : IsBoxRelaxation f a b R ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) :
    IsConsistentRun (fun z ↦ f z.1 + g z.2)
      (fun p ↦ partialBoxBound Ω g R (bisectionTree a b p)) sel x := by
  intro s hs
  have hlen : ∀ n, n ≤ (sel (s n)).length := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨i, hi⟩ := hs n
      rw [hi, List.length_cons]
      exact Nat.succ_le_succ ih
  have hdiam : Tendsto (fun n ↦ diam (bisectionSet a b (sel (s n)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖b - a‖ / 2 ^ (n / Fintype.card ι)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℕ ↦ ‖b - a‖ / 2 ^ m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      exact h2.comp (Nat.tendsto_div_const_atTop Fintype.card_ne_zero)
    exact squeeze_zero (fun _ ↦ diam_nonneg) (fun n ↦ diam_bisectionSet_le hab
      ((Nat.mul_div_le n _).trans (hlen n))) h1
  have hω0 : Tendsto (fun n ↦ ω (diam (bisectionSet a b (sel (s n))))) atTop (𝓝 0) :=
    hω.comp hdiam
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hω0
  · obtain ⟨j, -, hj⟩ := exists_le_and_apply_eq_bestValue (fun z ↦ f z.1 + g z.2) x (s n)
    rw [← hj, sub_nonneg]
    exact h.bound_le (isSubdivision_prod_univ (isSubdivision_bisectionSet hab) hΩ)
      (isLowerBound_partialBoxBound hR hab hf hg) _ (h.point_mem j).2
  · have hmem := h.point_mem (s n)
    have hbd : partialBoxBound Ω g R (bisectionTree a b (sel (s n))) =
        R (bisectionTree a b (sel (s n))) (x (s n)).1 + g (x (s n)).2 :=
      IsLeast.csInf_eq ⟨mem_image_of_mem _ hmem,
        forall_mem_image.2 fun w hw ↦ isMinOn_iff.1 (hx (s n)) w hw⟩
    have h1 := hR.sub_le_diam (bisectionTree_fst_le_snd hab (sel (s n)))
      (bisectionSet_subset hab (sel (s n))) hmem.1.1
    have h2 : bestValue (fun z ↦ f z.1 + g z.2) x (s n) ≤ f (x (s n)).1 + g (x (s n)).2 :=
      bestValue_le le_rfl
    dsimp only
    rw [hbd]
    have h3 : diam (Icc (bisectionTree a b (sel (s n))).1 (bisectionTree a b (sel (s n))).2) =
      diam (bisectionSet a b (sel (s n))) := rfl
    rw [h3] at h1
    linarith

/-- Best-first branch and bound in the variables `x` has a run, for every choice of points in the
nonempty nodes. -/
theorem isRun_partialBoxBound (hR : IsBoxRelaxation f a b R ω) (hab : a ≤ b)
    (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b) (hne : Ω.Nonempty) (hf : ContinuousOn f (Icc a b))
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) {pt : List Bool → (ι → ℝ) × F}
    (hpt : ∀ p, (bisectionSet a b p ×ˢ univ ∩ Ω).Nonempty → pt p ∈ bisectionSet a b p ×ˢ univ ∩ Ω) :
    ∃ P sel, IsRun Ω (fun z ↦ f z.1 + g z.2) (fun p ↦ bisectionSet a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g R (bisectionTree a b p)) P sel fun k ↦ pt (sel k) :=
  ⟨_, _, isRun_bestFirstPruned (isSubdivision_prod_univ (isSubdivision_bisectionSet hab) hΩ)
    (isLowerBound_partialBoxBound hR hab hf hg) hne hpt⟩

/-- **The incumbent values converge to the infimum** in branch and bound in the variables `x`, for
any box relaxation of `f`. The set `Ω` need not be closed. -/
theorem tendsto_incumbent_partialBoxBound
    (h : IsRun Ω (fun z ↦ f z.1 + g z.2) (fun p ↦ bisectionSet a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g R (bisectionTree a b p)) P sel x)
    (hx : ∀ k, IsMinOn (fun z ↦ R (bisectionTree a b (sel k)) z.1 + g z.2)
      (bisectionSet a b (sel k) ×ˢ univ ∩ Ω) (x k))
    (hR : IsBoxRelaxation f a b R ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) {m : ℝ}
    (hm : IsGLB ((fun z ↦ f z.1 + g z.2) '' Ω) m) :
    Tendsto (bestValue (fun z ↦ f z.1 + g z.2) x) atTop (𝓝 m) :=
  h.tendsto_incumbent_of_isConsistentRun
    (isSubdivision_prod_univ (isSubdivision_bisectionSet hab) hΩ)
    (isLowerBound_partialBoxBound hR hab hf hg)
    (isConsistentRun_partialBoxBound h hx hR hω hab hΩ hf hg) hm

/-- **Branch and bound with a positive tolerance stops**, with an `ε`-optimal point (as in
[HT, Theorems VIII.1, VIII.2][HT], which are about other subdivisions). -/
theorem exists_incumbent_sub_bound_le_partialBoxBound
    (h : IsRun Ω (fun z ↦ f z.1 + g z.2) (fun p ↦ bisectionSet a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g R (bisectionTree a b p)) P sel x)
    (hx : ∀ k, IsMinOn (fun z ↦ R (bisectionTree a b (sel k)) z.1 + g z.2)
      (bisectionSet a b (sel k) ×ˢ univ ∩ Ω) (x k))
    (hR : IsBoxRelaxation f a b R ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, bestValue (fun z ↦ f z.1 + g z.2) x k -
        partialBoxBound Ω g R (bisectionTree a b (sel k)) ≤ ε ∧
      ∃ j ≤ k, ∀ z ∈ Ω, f (x j).1 + g (x j).2 ≤ f z.1 + g z.2 + ε :=
  h.exists_incumbent_sub_bound_le_of_isConsistentRun
    (isSubdivision_prod_univ (isSubdivision_bisectionSet hab) hΩ)
    (isLowerBound_partialBoxBound hR hab hf hg)
    (isConsistentRun_partialBoxBound h hx hR hω hab hΩ hf hg) hε

/-- **Cluster points of the incumbents are optimal** in branch and bound in the variables `x`, for
closed `Ω`, lower semicontinuous `g` and any box relaxation of `f`. The points `y k` are any points
of `Ω` that are at least as good as the incumbent value. -/
theorem isMinOn_of_mapClusterPt_partialBoxBound [TopologicalSpace F]
    (h : IsRun Ω (fun z ↦ f z.1 + g z.2) (fun p ↦ bisectionSet a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g R (bisectionTree a b p)) P sel x)
    (hx : ∀ k, IsMinOn (fun z ↦ R (bisectionTree a b (sel k)) z.1 + g z.2)
      (bisectionSet a b (sel k) ×ˢ univ ∩ Ω) (x k))
    (hR : IsBoxRelaxation f a b R ω) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b)
    (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b) (hΩc : IsClosed Ω) (hf : ContinuousOn f (Icc a b))
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) (hgc : LowerSemicontinuousOn g (Prod.snd '' Ω))
    {y : ℕ → (ι → ℝ) × F} (hyΩ : ∀ k, y k ∈ Ω)
    (hy : ∀ k, f (y k).1 + g (y k).2 ≤ bestValue (fun z ↦ f z.1 + g z.2) x k)
    {z : (ι → ℝ) × F} (hz : MapClusterPt z atTop y) :
    z ∈ Ω ∧ IsMinOn (fun z ↦ f z.1 + g z.2) Ω z :=
  h.isMinOn_of_mapClusterPt_of_isConsistentRun
    (isSubdivision_prod_univ (isSubdivision_bisectionSet hab) hΩ)
    (isLowerBound_partialBoxBound hR hab hf hg)
    (isConsistentRun_partialBoxBound h hx hR hω hab hΩ hf hg) hΩc
    ((hf.comp continuous_fst.continuousOn hΩ).lowerSemicontinuousOn.add
      (hgc.comp continuous_snd.continuousOn (mapsTo_image _ _))) hyΩ hy hz

/-- **Bisection for separable concave functions**: with the secants of the `f j` as relaxation and
bisection of the longest edge, every cluster point of the incumbents is optimal. This is a variant
of [HT, Algorithm VIII.2][HT], which uses the ω-subdivision; for that one see
`ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_partialFalkSoland`. -/
theorem isMinOn_of_mapClusterPt_falkSoland_partialBoxBound [TopologicalSpace F] {f : ι → ℝ → ℝ}
    (h : IsRun Ω (fun z ↦ ∑ j, f j (z.1 j) + g z.2)
      (fun p ↦ bisectionSet a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (bisectionTree a b p)) P sel x)
    (hx : ∀ k, IsMinOn (fun z ↦ falkSolandRelax f (bisectionTree a b (sel k)) z.1 + g z.2)
      (bisectionSet a b (sel k) ×ˢ univ ∩ Ω) (x k)) (hab : a ≤ b)
    (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j)))
    (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b) (hΩc : IsClosed Ω)
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) (hgc : LowerSemicontinuousOn g (Prod.snd '' Ω))
    {y : ℕ → (ι → ℝ) × F} (hyΩ : ∀ k, y k ∈ Ω)
    (hy : ∀ k, ∑ j, f j ((y k).1 j) + g (y k).2 ≤
      bestValue (fun z ↦ ∑ j, f j (z.1 j) + g z.2) x k)
    {z : (ι → ℝ) × F} (hz : MapClusterPt z atTop y) :
    z ∈ Ω ∧ IsMinOn (fun z ↦ ∑ j, f j (z.1 j) + g z.2) Ω z := by
  obtain ⟨ω, hω, hR⟩ := exists_isBoxRelaxation_falkSolandRelax hfc hf
  exact isMinOn_of_mapClusterPt_partialBoxBound (f := fun y ↦ ∑ j, f j (y j)) h hx hR hω hab hΩ hΩc
    (continuousOn_sum_apply hf) hg hgc hyΩ hy hz

omit [Nonempty ι] [DecidableEq ι] in
/-- On a compact set `Ω` the relaxed node problems of a separable function have solutions, for
continuous `g`. For a polyhedron `Ω` and linear `g` it suffices that they are bounded below. -/
theorem exists_isMinOn_falkSolandRelax_of_isCompact [TopologicalSpace F] (hΩc : IsCompact Ω)
    (hgc : Continuous g) (f : ι → ℝ → ℝ) (B : (ι → ℝ) × (ι → ℝ))
    (hne : (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty) :
    ∃ z ∈ Icc B.1 B.2 ×ˢ univ ∩ Ω,
      IsMinOn (fun z ↦ falkSolandRelax f B z.1 + g z.2) (Icc B.1 B.2 ×ˢ univ ∩ Ω) z :=
  (hΩc.inter_left (isClosed_Icc.prod isClosed_univ)).exists_isMinOn hne
    (((continuous_falkSolandRelax f B).comp continuous_fst).add
      (hgc.comp continuous_snd)).continuousOn

/-- Best-first branch and bound with bisection has a run whose points minimize the relaxed node
problems, for separable concave `f`, if these problems have solutions
(`ConvexAnalysis.BranchAndBound.exists_isMinOn_falkSolandRelax_of_isCompact`). -/
theorem exists_isRun_falkSoland_partialBoxBound {f : ι → ℝ → ℝ} (hab : a ≤ b)
    (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j)))
    (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b) (hne : Ω.Nonempty) (hg : BddBelow ((fun z ↦ g z.2) '' Ω))
    (hex : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty →
      ∃ z ∈ Icc B.1 B.2 ×ˢ univ ∩ Ω,
        IsMinOn (fun z ↦ falkSolandRelax f B z.1 + g z.2) (Icc B.1 B.2 ×ˢ univ ∩ Ω) z) :
    ∃ (P : ℕ → Finset (List Bool)) (sel : ℕ → List Bool) (x : ℕ → (ι → ℝ) × F),
      IsRun Ω (fun z ↦ ∑ j, f j (z.1 j) + g z.2) (fun p ↦ bisectionSet a b p ×ˢ (univ : Set F))
        (fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (bisectionTree a b p)) P sel x ∧
      ∀ k, IsMinOn (fun z ↦ falkSolandRelax f (bisectionTree a b (sel k)) z.1 + g z.2)
        (bisectionSet a b (sel k) ×ˢ univ ∩ Ω) (x k) := by
  obtain ⟨ω, -, hR⟩ := exists_isBoxRelaxation_falkSolandRelax hfc hf
  have hex' : ∀ B : (ι → ℝ) × (ι → ℝ), ∃ z, (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty →
      z ∈ Icc B.1 B.2 ×ˢ univ ∩ Ω ∧
        IsMinOn (fun z ↦ falkSolandRelax f B z.1 + g z.2) (Icc B.1 B.2 ×ˢ univ ∩ Ω) z := fun B ↦ by
    by_cases h : (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty
    · obtain ⟨z, hz⟩ := hex B h
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨hne.some, fun h' ↦ absurd h' h⟩
  choose pt hpt using hex'
  obtain ⟨P, sel, hrun⟩ := isRun_partialBoxBound (pt := fun p ↦ pt (bisectionTree a b p)) hR hab hΩ
    hne (continuousOn_sum_apply hf) hg fun p hp ↦ (hpt _ hp).1
  exact ⟨P, sel, _, hrun, fun k ↦ (hpt _ ⟨_, hrun.point_mem k⟩).2⟩

end Partial

/-! ### The ω-subdivision in the nonlinear variables -/

section PartialOmega

variable {ι : Type*} [Fintype ι] {F : Type*} {f : ι → ℝ → ℝ} {g : F → ℝ}
  {Ω : Set ((ι → ℝ) × F)} {a b : ι → ℝ} {pt : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × F}
  {rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ}

/-- `IsPartialFalkSolandRule Ω g f pt rule`: the points `pt` and the cut rule `rule` are the
**ω-subdivision in the variables `x`** of [HT, Algorithm VIII.2][HT]. On every box `B` over which
`Ω` has a point, `pt B = (ω, y)` minimizes the sum of the secants of the `f j` plus `g y` over these
points, and the box is cut at `ω` along a coordinate with the largest gap `f j (ω j) - secant`. -/
structure IsPartialFalkSolandRule (Ω : Set ((ι → ℝ) × F)) (g : F → ℝ) (f : ι → ℝ → ℝ)
    (pt : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × F) (rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ) : Prop where
  /-- `pt B` is a point of `Ω` over the box. -/
  mem : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty →
    pt B ∈ Icc B.1 B.2 ×ˢ univ ∩ Ω
  /-- `pt B` solves the relaxed problem of the box. -/
  isMinOn : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty →
    IsMinOn (fun z ↦ falkSolandRelax f B z.1 + g z.2) (Icc B.1 B.2 ×ˢ univ ∩ Ω) (pt B)
  /-- The box is cut at the point `pt B`. -/
  snd_eq : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty →
    (rule B).2 = (pt B).1 (rule B).1
  /-- The cut coordinate has the largest gap. -/
  gap_le : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty → ∀ i : ι,
    falkSolandGap f B i ((pt B).1 i) ≤ falkSolandGap f B (rule B).1 ((pt B).1 (rule B).1)

/-- An ω-subdivision in the variables `x` exists if the relaxed node problems have solutions. -/
theorem exists_isPartialFalkSolandRule [Nonempty ι] (hne : Ω.Nonempty)
    (hex : ∀ B : (ι → ℝ) × (ι → ℝ), (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty →
      ∃ z ∈ Icc B.1 B.2 ×ˢ univ ∩ Ω,
        IsMinOn (fun z ↦ falkSolandRelax f B z.1 + g z.2) (Icc B.1 B.2 ×ˢ univ ∩ Ω) z) :
    ∃ pt rule, IsPartialFalkSolandRule Ω g f pt rule := by
  have hex' : ∀ B : (ι → ℝ) × (ι → ℝ), ∃ z, (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty →
      z ∈ Icc B.1 B.2 ×ˢ univ ∩ Ω ∧
        IsMinOn (fun z ↦ falkSolandRelax f B z.1 + g z.2) (Icc B.1 B.2 ×ˢ univ ∩ Ω) z := fun B ↦ by
    by_cases h : (Icc B.1 B.2 ×ˢ univ ∩ Ω).Nonempty
    · obtain ⟨z, hz⟩ := hex B h
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨hne.some, fun h' ↦ absurd h' h⟩
  choose pt hpt using hex'
  have hmax : ∀ B : (ι → ℝ) × (ι → ℝ), ∃ j, ∀ i,
      falkSolandGap f B i ((pt B).1 i) ≤ falkSolandGap f B j ((pt B).1 j) := fun B ↦ by
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image
      (fun i ↦ falkSolandGap f B i ((pt B).1 i)) Finset.univ_nonempty
    exact ⟨j, fun i ↦ hj i (Finset.mem_univ i)⟩
  choose j hj using hmax
  exact ⟨pt, fun B ↦ (j B, (pt B).1 (j B)), fun B h ↦ (hpt B h).1, fun B h ↦ (hpt B h).2,
    fun _ _ ↦ rfl, fun B _ ↦ hj B⟩

variable [DecidableEq ι]

/-- The bounds of the boxes in a tree cut by any rule are lower bounds, for separable concave
`f`. -/
theorem isLowerBound_partialFalkSoland (hab : a ≤ b)
    (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) :
    IsLowerBound Ω (fun z ↦ ∑ j, f j (z.1 j) + g z.2)
      (fun p ↦ Box.cutSet rule a b p ×ˢ (univ : Set F))
      fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b p) := by
  obtain ⟨ω, -, hR⟩ := exists_isBoxRelaxation_falkSolandRelax hfc hf
  exact fun p _ hz ↦ partialBoxBound_le hR (continuousOn_sum_apply hf) hg
    (cutTree_fst_le_snd hab p) (Box.cutSet_subset hab p) hz

/-- The bounds do not decrease from a box to a part over which `Ω` has a point. -/
theorem partialBoxBound_le_cons (hab : a ≤ b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hg : BddBelow ((fun z ↦ g z.2) '' Ω))
    (p : List Bool) (c : Bool) (hne : (Box.cutSet rule a b (c :: p) ×ˢ univ ∩ Ω).Nonempty) :
    partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b p) ≤
      partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b (c :: p)) := by
  obtain ⟨ω, -, hR⟩ := exists_isBoxRelaxation_falkSolandRelax hfc hf
  obtain ⟨m, hm⟩ := hR.bddBelow_image (D := univ) (continuousOn_sum_apply hf)
    (cutTree_fst_le_snd (rule := rule) hab p) (Box.cutSet_subset hab p)
  obtain ⟨m', hm'⟩ := hg
  have h1 := fst_le_cut_fst (B := cutTree rule a b p) (j := (rule (cutTree rule a b p)).1)
    (w := (rule (cutTree rule a b p)).2) (cutTree_fst_le_snd hab p) c
  have h2 := cut_snd_le_snd (B := cutTree rule a b p) (j := (rule (cutTree rule a b p)).1)
    (w := (rule (cutTree rule a b p)).2) (cutTree_fst_le_snd hab p) c
  refine le_csInf (hne.image _) (forall_mem_image.2 fun z hz ↦ ?_)
  have hzB : z.1 ∈ Icc (cutTree rule a b p).1 (cutTree rule a b p).2 :=
    ⟨h1.trans hz.1.1.1, hz.1.1.2.trans h2⟩
  have hbd : BddBelow ((fun z ↦ falkSolandRelax f (cutTree rule a b p) z.1 + g z.2) ''
      (Icc (cutTree rule a b p).1 (cutTree rule a b p).2 ×ˢ univ ∩ Ω)) :=
    ⟨m + m', forall_mem_image.2 fun w hw ↦
      add_le_add (hm (mem_image_of_mem _ ⟨hw.1.1, mem_univ _⟩)) (hm' (mem_image_of_mem _ hw.2))⟩
  refine (csInf_le hbd (mem_image_of_mem _ ⟨⟨hzB, mem_univ _⟩, hz.2⟩)).trans
    (add_le_add ?_ le_rfl)
  exact falkSolandRelax_le_falkSolandRelax (concaveOn_Icc_of_le hfc
    (le_cutTree_fst_and_cutTree_snd_le hab p).1 (le_cutTree_fst_and_cutTree_snd_le hab p).2)
    h1 h2 hz.1.1

/-- **The ω-subdivision in the variables `x` is normal**: the step
`f (ω^q) - ψ_q (ω^q) → 0` in the proof of [HT, Theorem VIII.2][HT], here along a subsequence, which
is enough since the bounds are monotone. -/
theorem isNormal_partialFalkSoland (hab : a ≤ b) (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j)))
    (hr : IsPartialFalkSolandRule Ω g f pt rule) :
    IsNormal Ω (fun z ↦ ∑ j, f j (z.1 j) + g z.2) (fun p ↦ Box.cutSet rule a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b p))
      fun p ↦ pt (cutTree rule a b p) := by
  intro p hp hne ε hε
  refine (frequently_sum_falkSolandGap_lt hab hf hp (fun n ↦ (hr.mem _ (hne n)).1.1)
    (fun n ↦ hr.snd_eq _ (hne n)) (fun n ↦ hr.gap_le _ (hne n)) hε).mono fun n hn ↦ ?_
  have hbd : partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b (p n)) =
      falkSolandRelax f (cutTree rule a b (p n)) (pt (cutTree rule a b (p n))).1 +
        g (pt (cutTree rule a b (p n))).2 :=
    IsLeast.csInf_eq ⟨mem_image_of_mem _ (hr.mem _ (hne n)),
      forall_mem_image.2 fun w hw ↦ isMinOn_iff.1 (hr.isMinOn _ (hne n)) w hw⟩
  rw [sum_falkSolandGap] at hn
  dsimp only
  rw [hbd]
  linarith

/-- **[HT, Algorithm VIII.2][HT] has a run**: the best-first run on the boxes cut by the
ω-subdivision that evaluates the points `pt`. -/
theorem isRun_partialFalkSoland (hab : a ≤ b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b)
    (hne : Ω.Nonempty) (hg : BddBelow ((fun z ↦ g z.2) '' Ω))
    (hr : IsPartialFalkSolandRule Ω g f pt rule) :
    ∃ P sel, IsRun Ω (fun z ↦ ∑ j, f j (z.1 j) + g z.2)
      (fun p ↦ Box.cutSet rule a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b p)) P sel
      fun k ↦ pt (cutTree rule a b (sel k)) :=
  ⟨_, _, isRun_bestFirstPruned (pt := fun p ↦ pt (cutTree rule a b p))
    (isSubdivision_prod_univ (isSubdivision_cutSet hab) hΩ)
    (isLowerBound_partialFalkSoland hab hfc hf hg) hne fun _ hp ↦ hr.mem _ hp⟩

variable {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool} {x : ℕ → (ι → ℝ) × F}

/-- Every run of the ω-subdivision in the variables `x` that evaluates points at least as good as
`pt` is consistent. -/
theorem isConsistentRun_partialFalkSoland
    (h : IsRun Ω (fun z ↦ ∑ j, f j (z.1 j) + g z.2)
      (fun p ↦ Box.cutSet rule a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j ((x k).1 j) + g (x k).2 ≤
      ∑ j, f j ((pt (cutTree rule a b (sel k))).1 j) + g (pt (cutTree rule a b (sel k))).2)
    (hab : a ≤ b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b)
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) (hr : IsPartialFalkSolandRule Ω g f pt rule) :
    IsConsistentRun (fun z ↦ ∑ j, f j (z.1 j) + g z.2)
      (fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b p)) sel x :=
  h.isConsistentRun_of_isNormal (isSubdivision_prod_univ (isSubdivision_cutSet hab) hΩ)
    (isLowerBound_partialFalkSoland hab hfc hf hg)
    (fun p c hne ↦ partialBoxBound_le_cons hab hfc hf hg p c hne)
    (isNormal_partialFalkSoland hab hf hr) hx

/-- **Decomposition for separable concave functions stops for a positive tolerance** (the first part
of [HT, Theorem VIII.2][HT]): in every run of the ω-subdivision in the variables `x`, the stopping
test holds at some step, with an `ε`-optimal point. -/
theorem exists_incumbent_sub_bound_le_partialFalkSoland
    (h : IsRun Ω (fun z ↦ ∑ j, f j (z.1 j) + g z.2)
      (fun p ↦ Box.cutSet rule a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j ((x k).1 j) + g (x k).2 ≤
      ∑ j, f j ((pt (cutTree rule a b (sel k))).1 j) + g (pt (cutTree rule a b (sel k))).2)
    (hab : a ≤ b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b)
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) (hr : IsPartialFalkSolandRule Ω g f pt rule) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k, bestValue (fun z ↦ ∑ j, f j (z.1 j) + g z.2) x k -
        partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b (sel k)) ≤ ε ∧
      ∃ i ≤ k, ∀ z ∈ Ω, ∑ j, f j ((x i).1 j) + g (x i).2 ≤ ∑ j, f j (z.1 j) + g z.2 + ε :=
  h.exists_incumbent_sub_bound_le_of_isConsistentRun
    (isSubdivision_prod_univ (isSubdivision_cutSet hab) hΩ)
    (isLowerBound_partialFalkSoland hab hfc hf hg)
    (isConsistentRun_partialFalkSoland h hx hab hfc hf hΩ hg hr) hε

/-- The incumbent values of the ω-subdivision in the variables `x` converge to the infimum, and so
do the lower bounds. -/
theorem tendsto_incumbent_and_bound_partialFalkSoland
    (h : IsRun Ω (fun z ↦ ∑ j, f j (z.1 j) + g z.2)
      (fun p ↦ Box.cutSet rule a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j ((x k).1 j) + g (x k).2 ≤
      ∑ j, f j ((pt (cutTree rule a b (sel k))).1 j) + g (pt (cutTree rule a b (sel k))).2)
    (hab : a ≤ b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b)
    (hg : BddBelow ((fun z ↦ g z.2) '' Ω)) (hr : IsPartialFalkSolandRule Ω g f pt rule) {m : ℝ}
    (hm : IsGLB ((fun z ↦ ∑ j, f j (z.1 j) + g z.2) '' Ω) m) :
    Tendsto (bestValue (fun z ↦ ∑ j, f j (z.1 j) + g z.2) x) atTop (𝓝 m) ∧
      Tendsto (fun k ↦ partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b (sel k))) atTop
        (𝓝 m) :=
  have hS := isSubdivision_prod_univ (isSubdivision_cutSet hab) hΩ
  have hβ := isLowerBound_partialFalkSoland hab hfc hf hg
  have hc := isConsistentRun_partialFalkSoland h hx hab hfc hf hΩ hg hr
  ⟨h.tendsto_incumbent_of_isConsistentRun hS hβ hc hm,
    h.tendsto_bound_of_isConsistentRun hS hβ hc
      (fun p c hne ↦ partialBoxBound_le_cons hab hfc hf hg p c hne) hm⟩

/-- **Decomposition for separable concave functions converges** ([HT, Theorem VIII.2][HT]): in every
run of the ω-subdivision in the variables `x`, every cluster point of the incumbents minimizes
`∑ j, f j (x j) + g y` on `Ω`. [HT] take a polyhedron `Ω` and a linear function `g`; a closed set
`Ω` and a lower semicontinuous `g` suffice. -/
theorem isMinOn_of_mapClusterPt_partialFalkSoland [TopologicalSpace F]
    (h : IsRun Ω (fun z ↦ ∑ j, f j (z.1 j) + g z.2)
      (fun p ↦ Box.cutSet rule a b p ×ˢ (univ : Set F))
      (fun p ↦ partialBoxBound Ω g (falkSolandRelax f) (cutTree rule a b p)) P sel x)
    (hx : ∀ k, ∑ j, f j ((x k).1 j) + g (x k).2 ≤
      ∑ j, f j ((pt (cutTree rule a b (sel k))).1 j) + g (pt (cutTree rule a b (sel k))).2)
    (hab : a ≤ b) (hfc : ∀ j, ConcaveOn ℝ (Icc (a j) (b j)) (f j))
    (hf : ∀ j, ContinuousOn (f j) (Icc (a j) (b j))) (hΩ : ∀ z ∈ Ω, z.1 ∈ Icc a b)
    (hΩc : IsClosed Ω) (hg : BddBelow ((fun z ↦ g z.2) '' Ω))
    (hgc : LowerSemicontinuousOn g (Prod.snd '' Ω))
    (hr : IsPartialFalkSolandRule Ω g f pt rule) {y : ℕ → (ι → ℝ) × F} (hyΩ : ∀ k, y k ∈ Ω)
    (hy : ∀ k, ∑ j, f j ((y k).1 j) + g (y k).2 ≤
      bestValue (fun z ↦ ∑ j, f j (z.1 j) + g z.2) x k)
    {z : (ι → ℝ) × F} (hz : MapClusterPt z atTop y) :
    z ∈ Ω ∧ IsMinOn (fun z ↦ ∑ j, f j (z.1 j) + g z.2) Ω z :=
  h.isMinOn_of_mapClusterPt_of_isConsistentRun
    (isSubdivision_prod_univ (isSubdivision_cutSet hab) hΩ)
    (isLowerBound_partialFalkSoland hab hfc hf hg)
    (isConsistentRun_partialFalkSoland h hx hab hfc hf hΩ hg hr) hΩc
    (((continuousOn_sum_apply hf).comp continuous_fst.continuousOn hΩ).lowerSemicontinuousOn.add
      (hgc.comp continuous_snd.continuousOn (mapsTo_image _ _))) hyΩ hy hz

end PartialOmega

end BranchAndBound

end ConvexAnalysis
