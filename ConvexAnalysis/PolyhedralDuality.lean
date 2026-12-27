/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Gradient
public import ConvexAnalysis.KKT
public import ConvexAnalysis.LinearProgramming

/-!
# Lagrangian duality under the refined Slater condition

We consider the convex program

  minimize `f₀ y` subject to `g i y ≤ 0` for `i : ι` and `⟪a k, y⟫ ≤ β k` for `k : κ`,

with finitely many constraints, convex `f₀, g i : H → ℝ` on a real inner product space `H`, and
possibly equality constraints `A y = b`. The **refined Slater condition** asks for a feasible point
at which the nonaffine constraints `g i` hold strictly; the affine constraints need only hold
[R, Theorem 28.2][R]. The duality theorems need neither continuity of `f₀`, `g i` nor completeness
of `H`; they hold on every real vector space, for affine constraints `ℓ k y ≤ β k` with linear
functionals `ℓ k`. The KKT conditions use the adjoint `A†` and need complete spaces. With
subgradients (`ConvexAnalysis.exists_kkt_of_isMinOn`) they need continuous `g i` for the sum rule,
but no continuity of `f₀`; in finite dimension
(`ConvexAnalysis.exists_kkt_of_isMinOn_of_finiteDimensional`) and with gradients
(`ConvexAnalysis.exists_kkt_of_isMinOn_of_hasGradientAt`) they need no continuity.

## Main statements

* `ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_linear`: a convex `φ : E → ℝ` on a real
  vector space that is bounded below by `p` on a nonempty polyhedron `{y | ∀ k, ℓ k y ≤ β k}` has
  multipliers `λ ≥ 0` with `p ≤ φ y + ∑ λ k (ℓ k y - β k)` for all `y`, with no constraint
  qualification; `ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_affine` for `ℓ k = ⟪a k, ·⟫`.
* `ConvexAnalysis.exists_nonneg_sum_smul_eq_of_forall_inner_le` and
  `ConvexAnalysis.forall_inner_le_iff_exists_nonneg_sum_smul_eq`: **Farkas' lemma, nonhomogeneous
  form**: on a nonempty polyhedron `{y | ∀ k, ⟪a k, y⟫ ≤ β k}`, `⟪c, ·⟫ ≤ δ` iff `c = ∑ λ k • a k`
  for some `λ ≥ 0` with `∑ λ k β k ≤ δ`; `ConvexAnalysis.exists_nonneg_sum_smul_eq_of_forall_le`
  for linear functionals on a real vector space.
* `ConvexAnalysis.convex_setOf_forall_le`, `ConvexAnalysis.isClosed_setOf_forall_le`: polyhedra
  are convex, and closed for continuous functionals.
* `ConvexAnalysis.normalCone_polyhedron`: the **normal cone of a polyhedron** at `x` is generated
  by the active `a k`.
* `ConvexAnalysis.exists_le_lagrangian_of_le_of_affine`: **strong Lagrangian duality with dual
  attainment under the refined Slater condition**, without a primal minimizer: every lower bound `p`
  of `f₀` on the feasible set has `μ ≥ 0`, `λ ≥ 0` with
  `p ≤ f₀ y + ∑ μ i g i y + ∑ λ k (⟪a k, y⟫ - β k)` for all `y`. Variants: the `EReal` form
  `ConvexAnalysis.exists_iInf_lagrangian_eq_of_affine` (zero duality gap, no lower bound needed);
  complementary slackness and a saddle point at a minimizer
  (`ConvexAnalysis.exists_isMinOn_lagrangian_of_isMinOn_of_affine`,
  `ConvexAnalysis.isSaddlePointOn_lagrangian_of_affine`); linear functionals on a real vector space
  (the same names with `_of_linear`); and equality constraints `A y = b` (the same names with
  `_of_eq_of_affine`).
* `ConvexAnalysis.exists_kkt_of_isMinOn_of_affine` and
  `ConvexAnalysis.exists_kkt_of_isMinOn_of_eq_of_affine`: the **KKT conditions** under the refined
  Slater condition, without continuity of `f₀`.
* `ConvexAnalysis.exists_le_lagrangian_of_le`, `ConvexAnalysis.exists_iInf_lagrangian_eq`,
  `ConvexAnalysis.exists_isMinOn_lagrangian_of_isMinOn`,
  `ConvexAnalysis.isSaddlePointOn_lagrangian`: Slater's theorems for `g i y ≤ 0` and `A y = b` with
  the Lagrangian `ConvexAnalysis.lagrangian` (compare [BC, Corollary 19.19][BC] and
  [BC, Proposition 19.25][BC]), without continuity of `f₀`, `g i` and without completeness of `H`.
* `ConvexAnalysis.exists_kkt_of_isMinOn`: the **KKT conditions** for `g i y ≤ 0` and `A y = b`
  under Slater's condition, without continuity of `f₀`; with sufficiency,
  `ConvexAnalysis.isMinOn_iff_exists_kkt`. With gradients and without any continuity hypothesis,
  `ConvexAnalysis.exists_kkt_of_isMinOn_of_hasGradientAt`, and in the matrix form of [BV] on `ℝⁿ`,
  `ConvexAnalysis.exists_kkt_euclidean`.

## Implementation notes

Rockafellar proves the refined Slater theorem [R, Theorem 28.2][R] from [R, Theorem 21.2][R], which
rests on a separation theorem in which one of the sets is polyhedral [R, Theorem 20.2][R]; both are
stated with relative interiors. For real valued `f₀` and `g i` ordinary steps suffice. First,
Slater's condition for the `g i` on the polyhedron `P`
(`ConvexAnalysis.exists_lagrangeMultipliers_of_le`, which needs no topology) gives `μ ≥ 0` with
`p ≤ φ := f₀ + ∑ μ i g i` on `P`. Second, the constraints only see `L y = (ℓ k y)_k`, a point of the
finite-dimensional range `W` of `L` in `EuclideanSpace ℝ κ`. The partial minimum
`ψ t = inf {φ y | L y = t}` is bounded below on `W` (by convexity, with a point of `P`), so it is a
real valued convex function on `W`, hence continuous, and `p ≤ ψ` on the polyhedron
`{t ∈ W | ∀ k, t k ≤ β k}`. Third, in the Hilbert space `W`, the open strict epigraph of `ψ` is
separated from this polyhedron times `(-∞, p]`. The separating hyperplane is not vertical, because
`ψ` is finite on all of `W` and a vertical hyperplane cannot separate `W` from the polyhedron. So it
is the graph of an affine minorant of `ψ` that is at least `p` on the polyhedron, and the
nonhomogeneous Farkas lemma in `W` writes this affine function with multipliers. Polyhedrality
enters only through Farkas' lemma, that is, through the closedness of finitely generated cones
(`ConvexAnalysis.isClosed_finiteCone`). Farkas' lemma without completeness then follows from the
multiplier theorem for linear `φ`.

Equality constraints `A y = b` with finite-dimensional `K` are the affine inequalities
`⟪e j, A y⟫ ≤ ⟪e j, b⟫` and `-⟪e j, A y⟫ ≤ -⟪e j, b⟫` for an orthonormal basis `e` of `K`, with the
linear functionals `⟪e j, A ·⟫`, so no Riesz vectors and no completeness of `H` are needed. The KKT
conditions come from the sum rule for `f₀` and the continuous `μ i g i`
(`ConvexAnalysis.mem_subdifferential_add_sum_mul_iff`) at a minimizer of the Lagrangian; they need
completeness (see `KKT.lean`). With gradients, Fermat's rule at the minimizer of the Lagrangian
suffices, so no continuity of `f₀`, `g i` is needed.

On `ℝ`, two examples show what the hypotheses exclude: `-√y` for `y ≥ 0` and `+∞` for `y < 0` is
not finite everywhere, and it is bounded below by `0` on `{y ≤ 0}` with no multiplier; the
nonaffine constraint `y ^ 2 ≤ 0` has no Slater point, and `f₀ y = y` is bounded below by `0` on
`{y ^ 2 ≤ 0}` with no multiplier.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 20.2, 21.2,
  22.3, 28.2, 28.3 and 28.4, Corollaries 23.8.1, 28.2.2, 28.3.1 and 28.4.1.
* [S. Boyd, L. Vandenberghe, *Convex Optimization*][BV], Cambridge University Press, 2004, Chapter
  5.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Corollaries 19.19 and 19.30, Proposition 19.25.

## Tags

Lagrangian duality, refined Slater condition, strong duality, Lagrange multipliers, saddle point,
KKT conditions, Karush–Kuhn–Tucker conditions, nonhomogeneous Farkas lemma, normal cone, polyhedron
-/

public section

open Set
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {κ : Type*} [Fintype κ]

/-! ### The case of a continuous function on a Hilbert space -/

/-- Farkas' lemma, nonhomogeneous form, in a Hilbert space;
`exists_nonneg_sum_smul_eq_of_forall_inner_le` needs no completeness. -/
private theorem exists_nonneg_sum_smul_eq_of_forall_inner_le_of_complete [CompleteSpace H]
    (a : κ → H) (β : κ → ℝ) (hP : ∃ z, ∀ k, ⟪a k, z⟫_ℝ ≤ β k) {c : H} {δ : ℝ}
    (h : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → ⟪c, y⟫_ℝ ≤ δ) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k • a k = c ∧ ∑ k, lam k * β k ≤ δ := by
  classical
  obtain ⟨z, hz⟩ := hP
  set v : Option κ → H × ℝ := fun j ↦ j.elim ((0 : H), (1 : ℝ)) fun k ↦ (a k, β k)
  by_cases hcone : ∃ l : Option κ → ℝ, (∀ j, 0 ≤ l j) ∧ ∑ j, l j • v j = (c, δ)
  · obtain ⟨l, hl, hlv⟩ := hcone
    rw [Fintype.sum_option] at hlv
    have h1 := congrArg Prod.fst hlv
    have h2 := congrArg Prod.snd hlv
    simp only [v, Option.elim, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sum, Prod.snd_sum, smul_zero, zero_add, smul_eq_mul, mul_one] at h1 h2
    exact ⟨fun k ↦ l (some k), fun k ↦ hl _, h1, by linarith [hl none]⟩
  · obtain ⟨F, hFv, hFb⟩ := exists_strongDual_of_notMem_finiteCone v hcone
    set s := F ((0 : H), (1 : ℝ))
    set d := (InnerProductSpace.toDual ℝ H).symm (F.comp (ContinuousLinearMap.inl ℝ H ℝ))
    have hF : ∀ y r, F (y, r) = ⟪d, y⟫_ℝ + r * s := fun y r ↦ by
      rw [strongDual_prod_apply_eq_inner, real_inner_comm]
    have hs : s ≤ 0 := hFv none
    have ha : ∀ k, ⟪d, a k⟫_ℝ + β k * s ≤ 0 := fun k ↦ (hF _ _) ▸ hFv (some k)
    have hc : 0 < ⟪d, c⟫_ℝ + δ * s := (hF c δ) ▸ hFb
    exfalso
    rcases hs.lt_or_eq with hs | hs
    · -- `d / (-s)` lies in `P`
      have hy : ∀ k, ⟪a k, (-s)⁻¹ • d⟫_ℝ ≤ β k := fun k ↦ by
        rw [real_inner_smul_right, real_inner_comm, inv_mul_le_iff₀ (neg_pos.2 hs)]
        linarith [ha k]
      have := h _ hy
      rw [real_inner_smul_right, real_inner_comm, inv_mul_le_iff₀ (neg_pos.2 hs)] at this
      linarith
    · -- `d` is a direction of recession of `P` along which `⟪c, ·⟫` is unbounded above
      rw [hs, mul_zero, add_zero] at hc
      simp only [hs, mul_zero, add_zero] at ha
      set t := (|δ - ⟪c, z⟫_ℝ| + 1) / ⟪d, c⟫_ℝ
      have ht : 0 ≤ t := by positivity
      have hy : ∀ k, ⟪a k, z + t • d⟫_ℝ ≤ β k := fun k ↦ by
        rw [inner_add_right, real_inner_smul_right, real_inner_comm d (a k)]
        nlinarith [ha k, hz k]
      have := h _ hy
      rw [inner_add_right, real_inner_smul_right, real_inner_comm d c,
        div_mul_cancel₀ _ hc.ne'] at this
      linarith [le_abs_self (δ - ⟪c, z⟫_ℝ)]

/-- `exists_lagrangeMultipliers_of_le_of_affine` for continuous `φ` on a Hilbert space, by
separating the open strict epigraph of `φ` from `P × (-∞, p]`. -/
private theorem exists_lagrangeMultipliers_of_le_of_affine_of_continuous [CompleteSpace H]
    {φ : H → ℝ} (hφ : ConvexOn ℝ univ φ) (hφc : Continuous φ) (a : κ → H) (β : κ → ℝ)
    (hP : ∃ z, ∀ k, ⟪a k, z⟫_ℝ ≤ β k) {p : ℝ}
    (hp : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → p ≤ φ y) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∀ y, p ≤ φ y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) := by
  obtain ⟨z, hz⟩ := hP
  -- separate the strict epigraph of `φ` from `P × (-∞, p]`
  set S : Set (H × ℝ) := {q | q.1 ∈ univ ∧ φ q.1 < q.2}
  set T : Set (H × ℝ) := {q | (∀ k, ⟪a k, q.1⟫_ℝ ≤ β k) ∧ q.2 ≤ p}
  have hSo : IsOpen S := by
    simp only [S, mem_univ, true_and]
    exact isOpen_lt (hφc.comp continuous_fst) continuous_snd
  have hT : Convex ℝ T := by
    have : T = (⋂ k, {q : H × ℝ | ⟪a k, q.1⟫_ℝ ≤ β k}) ∩ {q | q.2 ≤ p} := by
      ext q
      simp [T]
    rw [this]
    refine (convex_iInter fun k ↦ ?_).inter ?_
    · exact convex_halfSpace_le ((innerₗ H (a k)).comp (LinearMap.fst ℝ H ℝ)).isLinear _
    · exact convex_halfSpace_le (LinearMap.snd ℝ H ℝ).isLinear _
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro q ⟨-, hq⟩ ⟨hq1, hq2⟩
    linarith [hp q.1 hq1]
  obtain ⟨F, u, hFS, hFT⟩ := geometric_hahn_banach_open hφ.convex_strict_epigraph hSo hT hST
  set s := F ((0 : H), (1 : ℝ))
  set d := (InnerProductSpace.toDual ℝ H).symm (F.comp (ContinuousLinearMap.inl ℝ H ℝ))
  have hF : ∀ y r, F (y, r) = ⟪d, y⟫_ℝ + r * s := fun y r ↦ by
    rw [strongDual_prod_apply_eq_inner, real_inner_comm]
  have hS' : ∀ y, ∀ ε > 0, ⟪d, y⟫_ℝ + (φ y + ε) * s < u := fun y ε hε ↦ by
    rw [← hF]
    exact hFS _ ⟨mem_univ _, by simp only; linarith⟩
  have hT' : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → u ≤ ⟪d, y⟫_ℝ + p * s := fun y hy ↦ by
    rw [← hF]
    exact hFT _ ⟨hy, le_rfl⟩
  -- the separating hyperplane is not vertical, since `z ∈ P` lies in the domain of `φ`
  have hs : s < 0 := by
    by_contra hs
    rw [not_lt] at hs
    have h1 := hS' z 1 one_pos
    have h2 := hT' z hz
    nlinarith [hp z hz]
  set σ := -s
  have hσ : 0 < σ := neg_pos.2 hs
  -- the affine minorant `(⟪d, y⟫ - u) / σ` of `φ`
  have hmin : ∀ y, ⟪d, y⟫_ℝ - u ≤ φ y * σ := fun y ↦ by
    have : ⟪d, y⟫_ℝ + φ y * s ≤ u := le_of_forall_pos_lt_add fun ε hε ↦ by
      have := hS' y (ε / σ) (div_pos hε hσ)
      have e : (φ y + ε / σ) * s = φ y * s - ε := by
        have := hs.ne
        simp only [σ]
        field_simp
        ring
      linarith
    simp only [σ]
    linarith
  -- is at least `p` on `P`; Farkas gives the multipliers
  obtain ⟨lam, hlam, hsum, hβ⟩ := exists_nonneg_sum_smul_eq_of_forall_inner_le_of_complete a β
    ⟨z, hz⟩ (c := -d) (δ := -u - p * σ) fun y hy ↦ by
      rw [inner_neg_left]
      have := hT' y hy
      simp only [σ]
      linarith
  refine ⟨fun k ↦ lam k / σ, fun k ↦ div_nonneg (hlam k) hσ.le, fun y ↦ ?_⟩
  have hlin : ∑ k, lam k * ⟪a k, y⟫_ℝ = -⟪d, y⟫_ℝ := by
    rw [← inner_neg_left, ← hsum, sum_inner]
    simp only [real_inner_smul_left]
  have e : ∑ k, lam k / σ * (⟪a k, y⟫_ℝ - β k) =
      (-⟪d, y⟫_ℝ - ∑ k, lam k * β k) / σ := by
    rw [← hlin, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [e, ← sub_nonneg]
  have e' : φ y + (-⟪d, y⟫_ℝ - ∑ k, lam k * β k) / σ - p =
      (φ y * σ - ⟪d, y⟫_ℝ - ∑ k, lam k * β k - p * σ) / σ := by
    field_simp
    ring
  rw [e']
  exact div_nonneg (by linarith [hmin y]) hσ.le

/-! ### Affine constraints with linear functionals on a real vector space -/

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Multipliers for affine inequality constraints** on a real vector space: if a convex
`φ : E → ℝ` is bounded below by `p` on a nonempty polyhedron `P = {y | ∀ k, ℓ k y ≤ β k}` with
linear functionals `ℓ k`, then there are `λ ≥ 0` with `p ≤ φ y + ∑ λ k (ℓ k y - β k)` for all `y`.
No point of `P` needs to satisfy the constraints strictly, and no topology is needed: the problem
reduces to the partial minimum `t ↦ inf {φ y | (ℓ k y)_k = t}` on the finite-dimensional range of
`y ↦ (ℓ k y)_k`, which is real valued and convex, hence continuous. Compare
[R, Corollary 28.2.2][R], for linear constraints on `ℝⁿ` with a feasible point in the relative
interior of the domain. -/
theorem exists_lagrangeMultipliers_of_le_of_linear {φ : E → ℝ} (hφ : ConvexOn ℝ univ φ)
    (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ) (hP : ∃ z, ∀ k, ℓ k z ≤ β k) {p : ℝ}
    (hp : ∀ y, (∀ k, ℓ k y ≤ β k) → p ≤ φ y) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∀ y, p ≤ φ y + ∑ k, lam k * (ℓ k y - β k) := by
  obtain ⟨z, hz⟩ := hP
  -- the map `L y = (ℓ k y)_k` into Euclidean space, and its range `W`
  set L : E →ₗ[ℝ] EuclideanSpace ℝ κ :=
    (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi ℓ
  have hL : ∀ y k, L y k = ℓ k y := fun y k ↦ rfl
  set W : Submodule ℝ (EuclideanSpace ℝ κ) := LinearMap.range L
  -- `φ` is bounded below on every fibre of `L`, by convexity and `z ∈ P`
  have hbdd : ∀ y y', L y = L y' → 2 * p - φ ((2 : ℝ) • z - y') ≤ φ y := by
    intro y y' h
    have hmid : z + (1 / 2 : ℝ) • (y - y') =
        (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • ((2 : ℝ) • z - y') := by
      module
    have h1 := hp (z + (1 / 2 : ℝ) • (y - y')) fun k ↦ by
      rw [map_add, map_smul, map_sub, ← hL y, ← hL y', h, sub_self, smul_zero, add_zero]
      exact hz k
    have h2 := hφ.2 (mem_univ y) (mem_univ ((2 : ℝ) • z - y'))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid, smul_eq_mul, smul_eq_mul] at h2
    linarith
  -- the partial minimum of `φ` over the fibres, a real valued convex function on `W`
  set ψ : W → ℝ := fun t ↦ ⨅ y : {y // L y = (t : EuclideanSpace ℝ κ)}, φ y
  have hne : ∀ t : W, Nonempty {y // L y = (t : EuclideanSpace ℝ κ)} := fun t ↦ by
    obtain ⟨y, hy⟩ := t.2
    exact ⟨⟨y, hy⟩⟩
  have hbdd' : ∀ t : W, BddBelow (range fun y : {y // L y = (t : EuclideanSpace ℝ κ)} ↦ φ y) :=
    fun t ↦ by
      obtain ⟨y₀, hy₀⟩ := t.2
      exact ⟨2 * p - φ ((2 : ℝ) • z - y₀), by
        rintro _ ⟨y, rfl⟩
        exact hbdd y y₀ (y.2.trans hy₀.symm)⟩
  have hψle : ∀ (t : W) (y : E), L y = t → ψ t ≤ φ y := fun t y hy ↦
    ciInf_le (hbdd' t) (⟨y, hy⟩ : {y // L y = (t : EuclideanSpace ℝ κ)})
  have hψlt : ∀ (t : W) (ε : ℝ), 0 < ε → ∃ y, L y = t ∧ φ y < ψ t + ε := fun t ε hε ↦ by
    have := hne t
    obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt (show ψ t < ψ t + ε by linarith)
    exact ⟨y, y.2, hy⟩
  have hψconv : ConvexOn ℝ univ ψ := by
    refine ⟨convex_univ, fun t _ t' _ s r hs hr hsr ↦ ?_⟩
    simp only [smul_eq_mul]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hylt⟩ := hψlt t (ε / 2) (by positivity)
    obtain ⟨y', hy', hylt'⟩ := hψlt t' (ε / 2) (by positivity)
    have h := hψle (s • t + r • t') (s • y + r • y') (by simp [hy, hy'])
    have hc := hφ.2 (mem_univ y) (mem_univ y') hs hr hsr
    rw [smul_eq_mul, smul_eq_mul] at hc
    nlinarith [mul_le_mul_of_nonneg_left hylt.le hs, mul_le_mul_of_nonneg_left hylt'.le hr]
  -- the problem on `W`, with the coordinate functionals written as inner products
  set a : κ → W := fun k ↦
    (InnerProductSpace.toDual ℝ W).symm ((EuclideanSpace.proj k).comp W.subtypeL)
  have ha : ∀ k (t : W), ⟪a k, t⟫_ℝ = (t : EuclideanSpace ℝ κ) k := fun k t ↦ by
    simp [a, InnerProductSpace.toDual_symm_apply]
  have hpW : ∀ t : W, (∀ k, ⟪a k, t⟫_ℝ ≤ β k) → p ≤ ψ t := fun t ht ↦ by
    have := hne t
    refine le_ciInf fun y ↦ hp y fun k ↦ ?_
    rw [← hL, y.2, ← ha]
    exact ht k
  obtain ⟨lam, hlam, h⟩ := exists_lagrangeMultipliers_of_le_of_affine_of_continuous hψconv
    hψconv.locallyLipschitz.continuous a β
    ⟨⟨L z, LinearMap.mem_range_self L z⟩, fun k ↦ by rw [ha]; exact hz k⟩ hpW
  refine ⟨lam, hlam, fun y ↦ ?_⟩
  have h1 := h ⟨L y, LinearMap.mem_range_self L y⟩
  have h2 := hψle ⟨L y, LinearMap.mem_range_self L y⟩ y rfl
  simp only [ha, hL] at h1
  linarith

/-- **Farkas' lemma, nonhomogeneous form**, for linear functionals on a real vector space: if the
polyhedron `P = {y | ∀ k, ℓ k y ≤ β k}` is nonempty and `ℓ₀ ≤ δ` on `P`, then `ℓ₀ = ∑ λ k • ℓ k`
with `λ ≥ 0` and `∑ λ k β k ≤ δ` [R, Theorem 22.3][R]. -/
theorem exists_nonneg_sum_smul_eq_of_forall_le (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ)
    (hP : ∃ z, ∀ k, ℓ k z ≤ β k) {ℓ₀ : E →ₗ[ℝ] ℝ} {δ : ℝ}
    (h : ∀ y, (∀ k, ℓ k y ≤ β k) → ℓ₀ y ≤ δ) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k • ℓ k = ℓ₀ ∧ ∑ k, lam k * β k ≤ δ := by
  obtain ⟨lam, hlam, hL⟩ := exists_lagrangeMultipliers_of_le_of_linear
    ((-ℓ₀).convexOn convex_univ) ℓ β hP (p := -δ) fun y hy ↦ by
      rw [LinearMap.neg_apply]
      linarith [h y hy]
  -- `w = ∑ λ k ℓ k - ℓ₀` is bounded below, hence zero
  set w := ∑ k, lam k • ℓ k - ℓ₀
  have key : ∀ y, -δ + ∑ k, lam k * β k ≤ w y := fun y ↦ by
    have := hL y
    have e : w y = -ℓ₀ y + ∑ k, lam k * ℓ k y := by
      simp only [w, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [e]
    simp only [LinearMap.neg_apply, mul_sub, Finset.sum_sub_distrib] at this
    linarith
  have hw : w = 0 := by
    refine LinearMap.ext fun y ↦ ?_
    rw [LinearMap.zero_apply]
    by_contra hne
    have := key (((-δ + ∑ k, lam k * β k - 1) / w y) • y)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  refine ⟨lam, hlam, sub_eq_zero.1 hw, ?_⟩
  have := key 0
  rw [map_zero] at this
  linarith

variable {ι : Type*} [Fintype ι] {f₀ : E → ℝ} {g : ι → E → ℝ}

/-- **Weak duality** for affine constraints `ℓ k y ≤ β k` with linear functionals: for `μ ≥ 0` and
`λ ≥ 0`, the Lagrangian is at most `f₀` at every feasible point. -/
theorem lagrangian_le_of_linear (f₀ : E → ℝ) (g : ι → E → ℝ) (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ)
    {μ : ι → ℝ} {lam : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hlam : ∀ k, 0 ≤ lam k) {y : E}
    (hℓy : ∀ k, ℓ k y ≤ β k) (hgy : ∀ i, g i y ≤ 0) :
    f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (ℓ k y - β k) ≤ f₀ y := by
  have h1 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgy i)
  have h2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hlam k) (sub_nonpos.2 (hℓy k))
  linarith

omit [Fintype κ] in
/-- A polyhedron `{x | ∀ k, ℓ k x ≤ β k}` is convex. -/
theorem convex_setOf_forall_le (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ) :
    Convex ℝ {x : E | ∀ k, ℓ k x ≤ β k} := by
  simp only [ofPred_forall]
  exact convex_iInter fun k ↦ convex_halfSpace_le (ℓ k).isLinear _

/-- A polyhedron `{x | ∀ k, a k x ≤ b k}` is closed if the functionals `a k` are continuous; the
index type need not be finite. -/
theorem isClosed_setOf_forall_le {κ F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (a : κ → F →L[ℝ] ℝ) (b : κ → ℝ) : IsClosed {x : F | ∀ k, a k x ≤ b k} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun k ↦ isClosed_le (a k).continuous continuous_const

/-- **Strong Lagrangian duality with dual attainment under the refined Slater condition** on a
real vector space, for affine constraints `ℓ k y ≤ β k` with linear functionals `ℓ k`; the form
with inner products is `exists_le_lagrangian_of_le_of_affine`. No topology is needed. Compare
[R, Theorem 28.2][R]. -/
theorem exists_le_lagrangian_of_le_of_linear (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ℓ k z ≤ β k) ∧ ∀ i, g i z < 0) {p : ℝ}
    (hp : ∀ y, (∀ k, ℓ k y ≤ β k) → (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      ∀ y, p ≤ f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (ℓ k y - β k) := by
  have hP : Convex ℝ {y : E | ∀ k, ℓ k y ≤ β k} := convex_setOf_forall_le ℓ β
  obtain ⟨z, hzP, hzg⟩ := hslater
  -- Slater's condition for the nonaffine constraints on the polyhedron
  obtain ⟨μ, hμ, hL⟩ := exists_lagrangeMultipliers_of_le (hf₀.subset (subset_univ _) hP)
    (fun i ↦ (hg i).subset (subset_univ _) hP) ⟨z, hzP, hzg⟩ fun y hy hgy ↦ hp y hy hgy
  -- multipliers for the affine constraints
  obtain ⟨lam, hlam, h⟩ := exists_lagrangeMultipliers_of_le_of_linear
    (ConvexOn.add_sum_mul hf₀ hg hμ) ℓ β ⟨z, hzP⟩ hL
  exact ⟨μ, lam, hμ, hlam, h⟩

/-- Zero duality gap in `EReal` from weak duality and dual attainment for every real lower bound
of the primal objective on a nonempty feasible set `F`. -/
private theorem exists_iInf_eq_iInf_of_forall_le {α Q : Type*} {F : Set α} {D : Set Q}
    {f : α → ℝ} {L : Q → α → ℝ} (hF : F.Nonempty) (hD : D.Nonempty)
    (weak : ∀ q ∈ D, ∀ y ∈ F, L q y ≤ f y)
    (strong : ∀ p : ℝ, (∀ y ∈ F, p ≤ f y) → ∃ q ∈ D, ∀ y, p ≤ L q y) :
    ∃ q ∈ D, ⨅ y, ((L q y : ℝ) : EReal) = ⨅ y ∈ F, ((f y : ℝ) : EReal) := by
  set P := ⨅ y ∈ F, ((f y : ℝ) : EReal)
  have hweak : ∀ q ∈ D, ⨅ y, ((L q y : ℝ) : EReal) ≤ P := fun q hq ↦
    le_iInf₂ fun y hy ↦ (iInf_le _ y).trans (EReal.coe_le_coe_iff.2 (weak q hq y hy))
  rcases eq_bot_or_bot_lt P with hP | hP
  · obtain ⟨q, hq⟩ := hD
    exact ⟨q, hq, le_antisymm (hweak q hq) (hP ▸ bot_le)⟩
  obtain ⟨z, hz⟩ := hF
  have htop : P < ⊤ := (iInf₂_le z hz).trans_lt (EReal.coe_lt_top _)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, P = p := ⟨_, (EReal.coe_toReal htop.ne hP.ne').symm⟩
  obtain ⟨q, hq, hL⟩ := strong p fun y hy ↦ EReal.coe_le_coe_iff.1 (hp ▸ iInf₂_le y hy)
  exact ⟨q, hq, le_antisymm (hweak q hq) (hp ▸ le_iInf fun y ↦ EReal.coe_le_coe_iff.2 (hL y))⟩

/-- **Zero duality gap with dual attainment under the refined Slater condition** in `EReal`, on a
real vector space with linear functionals `ℓ k`; see `exists_iInf_lagrangian_eq_of_affine` and
[R, Theorem 28.4][R]. -/
theorem exists_iInf_lagrangian_eq_of_linear (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ℓ k z ≤ β k) ∧ ∀ i, g i z < 0) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      ⨅ y, ((f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (ℓ k y - β k) : ℝ) : EReal) =
        ⨅ y ∈ {y | (∀ k, ℓ k y ≤ β k) ∧ ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) := by
  obtain ⟨z, hz, hzg⟩ := hslater
  obtain ⟨⟨μ, lam⟩, ⟨hμ, hlam⟩, h⟩ := exists_iInf_eq_iInf_of_forall_le
    (F := {y | (∀ k, ℓ k y ≤ β k) ∧ ∀ i, g i y ≤ 0}) (f := f₀)
    (D := {q : (ι → ℝ) × (κ → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∀ k, 0 ≤ q.2 k})
    (L := fun q y ↦ f₀ y + ∑ i, q.1 i * g i y + ∑ k, q.2 k * (ℓ k y - β k))
    ⟨z, hz, fun i ↦ (hzg i).le⟩ ⟨0, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    (fun q hq y hy ↦ lagrangian_le_of_linear f₀ g ℓ β hq.1 hq.2 hy.1 hy.2) fun p hp ↦ by
      obtain ⟨μ, lam, hμ, hlam, h⟩ :=
        exists_le_lagrangian_of_le_of_linear hf₀ hg ℓ β ⟨z, hz, hzg⟩ fun y hy hgy ↦ hp y ⟨hy, hgy⟩
      exact ⟨(μ, lam), ⟨hμ, hlam⟩, h⟩
  exact ⟨μ, lam, hμ, hlam, h⟩

/-- **Strong Lagrangian duality at a minimizer** under the refined Slater condition, on a real
vector space with linear functionals `ℓ k`: there are `μ ≥ 0` and `λ ≥ 0` with complementary
slackness such that `x` minimizes the Lagrangian over all of `E`. -/
theorem exists_isMinOn_lagrangian_of_isMinOn_of_linear (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ℓ k z ≤ β k) ∧ ∀ i, g i z < 0) {x : E}
    (hℓx : ∀ k, ℓ k x ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | (∀ k, ℓ k y ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧ (∀ i, μ i * g i x = 0) ∧
      (∀ k, lam k * (ℓ k x - β k) = 0) ∧
      IsMinOn (fun y ↦ f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (ℓ k y - β k)) univ x := by
  obtain ⟨μ, lam, hμ, hlam, hL⟩ := exists_le_lagrangian_of_le_of_linear hf₀ hg ℓ β
    hslater (p := f₀ x) fun y hℓy hgy ↦ hx ⟨hℓy, hgy⟩
  have h1 : ∀ i, μ i * g i x ≤ 0 := fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgx i)
  have h2 : ∀ k, lam k * (ℓ k x - β k) ≤ 0 := fun k ↦
    mul_nonpos_of_nonneg_of_nonpos (hlam k) (sub_nonpos.2 (hℓx k))
  have s1 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ h1 i
  have s2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ h2 k
  have hx' := hL x
  have e1 : ∑ i, μ i * g i x = 0 := by linarith
  have e2 : ∑ k, lam k * (ℓ k x - β k) = 0 := by linarith
  refine ⟨μ, lam, hμ, hlam, fun i ↦ ?_, fun k ↦ ?_, fun y _ ↦ ?_⟩
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ h1 i).1 e1 i (Finset.mem_univ i)
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ h2 k).1 e2 k (Finset.mem_univ k)
  · change f₀ x + ∑ i, μ i * g i x + ∑ k, lam k * (ℓ k x - β k) ≤
      f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (ℓ k y - β k)
    rw [e1, e2, add_zero, add_zero]
    exact hL y

/-- **Saddle point of the Lagrangian** under the refined Slater condition, on a real vector space
with linear functionals `ℓ k`: at a minimizer `x` there are `(μ, λ) ≥ 0` such that `(x, (μ, λ))` is
a saddle point of `L(y, μ, λ) = f₀ y + ∑ μ i g i y + ∑ λ k (ℓ k y - β k)` on
`E × {μ ≥ 0, λ ≥ 0}`. Compare [R, Theorem 28.3][R] and [R, Corollary 28.3.1][R]. -/
theorem isSaddlePointOn_lagrangian_of_linear (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ℓ k z ≤ β k) ∧ ∀ i, g i z < 0) {x : E}
    (hℓx : ∀ k, ℓ k x ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | (∀ k, ℓ k y ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      IsSaddlePointOn univ {q : (ι → ℝ) × (κ → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∀ k, 0 ≤ q.2 k}
        (fun y q ↦ f₀ y + ∑ i, q.1 i * g i y + ∑ k, q.2 k * (ℓ k y - β k)) x (μ, lam) := by
  obtain ⟨μ, lam, hμ, hlam, hcs, hcs', hmin⟩ :=
    exists_isMinOn_lagrangian_of_isMinOn_of_linear hf₀ hg ℓ β hslater hℓx hgx hx
  refine ⟨μ, lam, hμ, hlam, fun y _ q hq ↦ ?_⟩
  refine (lagrangian_le_of_linear f₀ g ℓ β hq.1 hq.2 hℓx hgx).trans ?_
  have := hmin (mem_univ y)
  simp only [hcs, hcs', Finset.sum_const_zero, add_zero] at this
  exact this

end Linear

/-! ### Affine constraints with inner products -/

/-- **Multipliers for affine inequality constraints**: if a convex `φ : H → ℝ` is bounded below by
`p` on a nonempty polyhedron `P = {y | ∀ k, ⟪a k, y⟫ ≤ β k}`, then there are `λ ≥ 0` with
`p ≤ φ y + ∑ λ k (⟪a k, y⟫ - β k)` for all `y`. No point of `P` needs to satisfy the constraints
strictly, and neither continuity of `φ` nor completeness of `H` is needed
(`exists_lagrangeMultipliers_of_le_of_linear`). Compare [R, Corollary 28.2.2][R]. -/
theorem exists_lagrangeMultipliers_of_le_of_affine {φ : H → ℝ} (hφ : ConvexOn ℝ univ φ)
    (a : κ → H) (β : κ → ℝ) (hP : ∃ z, ∀ k, ⟪a k, z⟫_ℝ ≤ β k) {p : ℝ}
    (hp : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → p ≤ φ y) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∀ y, p ≤ φ y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) :=
  exists_lagrangeMultipliers_of_le_of_linear hφ (fun k ↦ innerₗ H (a k)) β hP hp

/-- **Farkas' lemma, nonhomogeneous form** [R, Theorem 22.3][R]: if the polyhedron
`P = {y | ∀ k, ⟪a k, y⟫ ≤ β k}` is nonempty and `⟪c, y⟫ ≤ δ` for all `y ∈ P`, then
`c = ∑ λ k • a k` with `λ ≥ 0` and `∑ λ k β k ≤ δ`. Rockafellar states it on `ℝⁿ`; here `H` is
any real inner product space, and no completeness is needed. -/
theorem exists_nonneg_sum_smul_eq_of_forall_inner_le (a : κ → H) (β : κ → ℝ)
    (hP : ∃ z, ∀ k, ⟪a k, z⟫_ℝ ≤ β k) {c : H} {δ : ℝ}
    (h : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → ⟪c, y⟫_ℝ ≤ δ) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k • a k = c ∧ ∑ k, lam k * β k ≤ δ := by
  obtain ⟨lam, hlam, hsum, hβ⟩ :=
    exists_nonneg_sum_smul_eq_of_forall_le (fun k ↦ innerₗ H (a k)) β hP (ℓ₀ := innerₗ H c) h
  refine ⟨lam, hlam, ext_inner_right ℝ fun y ↦ ?_, hβ⟩
  have := LinearMap.congr_fun hsum y
  simpa [sum_inner, real_inner_smul_left] using this

/-- **Farkas' lemma, nonhomogeneous form**, as an equivalence: on a nonempty polyhedron
`P = {y | ∀ k, ⟪a k, y⟫ ≤ β k}`, `⟪c, ·⟫ ≤ δ` iff `c = ∑ λ k • a k` with `λ ≥ 0` and
`∑ λ k β k ≤ δ` [R, Theorem 22.3][R]. -/
theorem forall_inner_le_iff_exists_nonneg_sum_smul_eq (a : κ → H) (β : κ → ℝ)
    (hP : ∃ z, ∀ k, ⟪a k, z⟫_ℝ ≤ β k) {c : H} {δ : ℝ} :
    (∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → ⟪c, y⟫_ℝ ≤ δ) ↔
      ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k • a k = c ∧ ∑ k, lam k * β k ≤ δ := by
  refine ⟨exists_nonneg_sum_smul_eq_of_forall_inner_le a β hP, ?_⟩
  rintro ⟨lam, hlam, rfl, hβ⟩ y hy
  rw [sum_inner]
  simp only [real_inner_smul_left]
  exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy k) (hlam k)).trans hβ

/-- **Normal cone of a polyhedron**: at a point `x` of `P = {y | ∀ k, ⟪a k, y⟫ ≤ β k}`, the normal
cone is the cone generated by the active `a k`,
`N_P x = {∑ λ k • a k | λ ≥ 0, λ k (⟪a k, x⟫ - β k) = 0}`. This is the nonhomogeneous Farkas lemma
[R, Theorem 22.3][R] for `⟪u, ·⟫ ≤ ⟪u, x⟫` on `P`, and the polyhedral case of
[R, Corollary 23.8.1][R] (there on `ℝⁿ`). No completeness of `H` is needed. -/
theorem normalCone_polyhedron (a : κ → H) (β : κ → ℝ) {x : H} (hx : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) :
    normalCone {y | ∀ k, ⟪a k, y⟫_ℝ ≤ β k} x =
      {u | ∃ μ : κ → ℝ, (∀ k, 0 ≤ μ k) ∧ (∀ k, μ k * (⟪a k, x⟫_ℝ - β k) = 0) ∧
        ∑ k, μ k • a k = u} := by
  ext u
  constructor
  · rintro ⟨-, hu⟩
    obtain ⟨μ, hμ, rfl, hβ⟩ := exists_nonneg_sum_smul_eq_of_forall_inner_le a β ⟨x, hx⟩
      (c := u) (δ := ⟪u, x⟫_ℝ) fun y hy ↦ by
        have := hu y hy
        rw [inner_sub_left] at this
        linarith [real_inner_comm u y, real_inner_comm u x]
    -- `∑ μ k (β k - ⟪a k, x⟫) ≤ 0` with nonnegative terms: complementary slackness
    have hterm : ∀ k, 0 ≤ μ k * (β k - ⟪a k, x⟫_ℝ) := fun k ↦
      mul_nonneg (hμ k) (sub_nonneg.2 (hx k))
    have hsum : ∑ k, μ k * (β k - ⟪a k, x⟫_ℝ) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun k _ ↦ hterm k)
      rw [sum_inner] at hβ
      simp only [real_inner_smul_left] at hβ
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    refine ⟨μ, hμ, fun k ↦ ?_, rfl⟩
    linear_combination -(Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm k).1 hsum k
      (Finset.mem_univ k)
  · rintro ⟨μ, hμ, hcs, rfl⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [inner_sum, ← Finset.sum_const_zero (s := (Finset.univ : Finset κ))]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [inner_smul_right, inner_sub_left, real_inner_comm (a k) y, real_inner_comm (a k) x]
    nlinarith [hcs k, mul_nonpos_of_nonneg_of_nonpos (hμ k) (sub_nonpos.2 (hy k))]

variable {ι : Type*} [Fintype ι] {f₀ : H → ℝ} {g : ι → H → ℝ}

/-- **Weak duality** for affine inequality constraints: for `μ ≥ 0` and `λ ≥ 0`, the Lagrangian is
at most `f₀` at every feasible point. -/
theorem lagrangian_le_of_affine (f₀ : H → ℝ) (g : ι → H → ℝ) (a : κ → H) (β : κ → ℝ)
    {μ : ι → ℝ} {lam : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hlam : ∀ k, 0 ≤ lam k) {y : H}
    (hay : ∀ k, ⟪a k, y⟫_ℝ ≤ β k) (hgy : ∀ i, g i y ≤ 0) :
    f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) ≤ f₀ y :=
  lagrangian_le_of_linear f₀ g (fun k ↦ innerₗ H (a k)) β hμ hlam hay hgy

/-- **Strong Lagrangian duality with dual attainment under the refined Slater condition**
[R, Theorem 28.2][R], without a primal minimizer: consider `min f₀ y` subject to `g i y ≤ 0` and
`⟪a k, y⟫ ≤ β k` with convex `f₀` and `g i`. If some `z` satisfies the affine constraints and
`g i z < 0` for all `i` (the affine constraints need not hold strictly), and `p` is a lower bound
of `f₀` on the feasible set, then there are `μ ≥ 0` and `λ ≥ 0` with
`p ≤ f₀ y + ∑ μ i g i y + ∑ λ k (⟪a k, y⟫ - β k)` for every `y`. With `p` the primal value and
weak duality (`lagrangian_le_of_affine`), `(μ, λ)` solves the dual problem and the duality gap
is zero. No continuity and no completeness of `H` are needed. Rockafellar works on `ℝⁿ` with
`f₀`, `g i` defined on a convex set `C` and a Slater point in its relative interior; here they are
real valued on all of `H`. -/
theorem exists_le_lagrangian_of_le_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {p : ℝ}
    (hp : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      ∀ y, p ≤ f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) :=
  exists_le_lagrangian_of_le_of_linear hf₀ hg (fun k ↦ innerₗ H (a k)) β hslater hp

/-- **Zero duality gap with dual attainment under the refined Slater condition**, in `EReal`:
some `μ ≥ 0`, `λ ≥ 0` have `inf_y (f₀ y + ∑ μ i g i y + ∑ λ k (⟪a k, y⟫ - β k))` equal to the
primal value `inf {f₀ y | ⟪a k, y⟫ ≤ β k, g y ≤ 0}`. No primal minimizer and no lower bound are
needed; if the primal value is `⊥`, weak duality gives `⊥`. Compare [R, Theorem 28.4][R] and
[R, Corollary 28.4.1][R]. -/
theorem exists_iInf_lagrangian_eq_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      ⨅ y, ((f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) : ℝ) : EReal) =
        ⨅ y ∈ {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) :=
  exists_iInf_lagrangian_eq_of_linear hf₀ hg (fun k ↦ innerₗ H (a k)) β hslater

/-- **Strong Lagrangian duality at a minimizer** under the refined Slater condition: there are
`μ ≥ 0` and `λ ≥ 0` with complementary slackness such that `x` minimizes the Lagrangian over all
of `H`. The KKT conditions with subgradients are `exists_kkt_of_isMinOn_of_affine`. -/
theorem exists_isMinOn_lagrangian_of_isMinOn_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {x : H}
    (hax : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧ (∀ i, μ i * g i x = 0) ∧
      (∀ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0) ∧
      IsMinOn (fun y ↦ f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k)) univ x :=
  exists_isMinOn_lagrangian_of_isMinOn_of_linear hf₀ hg (fun k ↦ innerₗ H (a k)) β hslater hax
    hgx hx

/-- **Saddle point of the Lagrangian** under the refined Slater condition: at a minimizer `x`
there are multipliers `(μ, λ) ≥ 0` such that `(x, (μ, λ))` is a saddle point of
`L(y, μ, λ) = f₀ y + ∑ μ i g i y + ∑ λ k (⟪a k, y⟫ - β k)` on `H × {μ ≥ 0, λ ≥ 0}`
([R, Theorem 28.3][R], [R, Corollary 28.3.1][R]). -/
theorem isSaddlePointOn_lagrangian_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {x : H}
    (hax : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      IsSaddlePointOn univ {q : (ι → ℝ) × (κ → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∀ k, 0 ≤ q.2 k}
        (fun y q ↦ f₀ y + ∑ i, q.1 i * g i y + ∑ k, q.2 k * (⟪a k, y⟫_ℝ - β k)) x (μ, lam) :=
  isSaddlePointOn_lagrangian_of_linear hf₀ hg (fun k ↦ innerₗ H (a k)) β hslater hax hgx hx

/-- KKT stationarity at a minimizer of `f₀ + ∑ μ i g i + ⟪w, ·⟫` over `H`: there are subgradients
`u₀ ∈ ∂f₀ x` and `u i ∈ ∂(g i) x` with `u₀ + ∑ μ i • u i + w = 0`. -/
private theorem exists_stationary_of_forall_le [CompleteSpace H] (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i)) {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {w x : H}
    (hx : ∀ y, f₀ x + ∑ i, μ i * g i x + ⟪w, x⟫_ℝ ≤ f₀ y + ∑ i, μ i * g i y + ⟪w, y⟫_ℝ) :
    ∃ (u₀ : H) (u : ι → H), u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧ u₀ + ∑ i, μ i • u i + w = 0 := by
  have hv : -w ∈ subdifferential (fun y ↦ ((f₀ y + ∑ i, μ i * g i y : ℝ) : EReal)) x := by
    rw [mem_subdifferential, hasSubgradientAt_coe_iff]
    intro y
    rw [inner_neg_right, inner_sub_left]
    linarith [hx y, real_inner_comm w y, real_inner_comm w x]
  obtain ⟨u₀, u, hu₀, hu, h⟩ := (mem_subdifferential_add_sum_mul_iff hf₀ hg hgc hμ).1 hv
  exact ⟨u₀, u, hu₀, hu, by rw [h, neg_add_cancel]⟩

/-- **KKT under the refined Slater condition** ([R, Theorem 28.3][R] and the Kuhn–Tucker theorem
[R, Corollary 28.3.1][R], under the hypotheses of [R, Theorem 28.2][R]): if `x` minimizes the convex
`f₀` subject to `g i ≤ 0` (convex continuous) and `⟪a k, ·⟫ ≤ β k`, and some `z` satisfies the
affine constraints with `g i z < 0` for all `i` (the affine constraints need only be feasible), then
there are `μ ≥ 0`, `λ ≥ 0` and subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` with complementary
slackness and `u₀ + ∑ μ i • u i + ∑ λ k • a k = 0`. No continuity of `f₀` is needed: for example
`f₀ = |ℓ|` with a discontinuous linear functional `ℓ` on an infinite-dimensional `H`. -/
theorem exists_kkt_of_isMinOn_of_affine [CompleteSpace H] (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i)) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {x : H}
    (hax : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ) (u₀ : H) (u : ι → H), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      (∀ i, μ i * g i x = 0) ∧ (∀ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧
      u₀ + ∑ i, μ i • u i + ∑ k, lam k • a k = 0 := by
  obtain ⟨μ, lam, hμ, hlam, hcs, hcs', hmin⟩ :=
    exists_isMinOn_lagrangian_of_isMinOn_of_affine hf₀ hg a β hslater hax hgx hx
  have e : ∀ y, ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) =
      ⟪∑ k, lam k • a k, y⟫_ℝ - ∑ k, lam k * β k := fun y ↦ by
    rw [sum_inner]
    simp only [real_inner_smul_left, mul_sub, Finset.sum_sub_distrib]
  obtain ⟨u₀, u, hu₀, hu, h⟩ := exists_stationary_of_forall_le hf₀ hg hgc hμ
    (w := ∑ k, lam k • a k) (x := x) fun y ↦ by
      have := hmin (mem_univ y)
      simp only [mem_ofPred_eq, e] at this
      linarith
  exact ⟨μ, lam, u₀, u, hμ, hlam, hcs, hcs', hu₀, hu, h⟩

/-! ### Equality constraints -/

section Equality

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

/-- The constraints `⟪a k, y⟫ ≤ β k` and `A y = b` as affine inequalities with linear functionals:
`⟪a k, ·⟫`, and `±⟪e j, A ·⟫` for the standard orthonormal basis `e` of `K`. -/
private noncomputable def eqLin (A : H →L[ℝ] K) (a : κ → H) :
    κ ⊕ (Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ K)) → H →ₗ[ℝ] ℝ :=
  Sum.elim (fun k ↦ innerₗ H (a k))
    (Sum.elim (fun j ↦ innerₗ K (stdOrthonormalBasis ℝ K j) ∘ₗ (A : H →ₗ[ℝ] K))
      fun j ↦ -(innerₗ K (stdOrthonormalBasis ℝ K j) ∘ₗ (A : H →ₗ[ℝ] K)))

/-- The right-hand sides of the inequalities `eqLin`. -/
private noncomputable def eqRhs (b : K) (β : κ → ℝ) :
    κ ⊕ (Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ K)) → ℝ :=
  Sum.elim β (Sum.elim (fun j ↦ ⟪stdOrthonormalBasis ℝ K j, b⟫_ℝ)
    fun j ↦ -⟪stdOrthonormalBasis ℝ K j, b⟫_ℝ)

/-- The multiplier `ν` of `A y = b` from the multipliers of the pairs of inequalities. -/
private noncomputable def eqMult
    (lam : κ ⊕ (Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ K)) → ℝ) : K :=
  ∑ j, (lam (Sum.inr (Sum.inl j)) - lam (Sum.inr (Sum.inr j))) • stdOrthonormalBasis ℝ K j

omit [Fintype κ] in
private theorem eqLin_le_iff (A : H →L[ℝ] K) (b : K) (a : κ → H) (β : κ → ℝ) (y : H) :
    (∀ k, eqLin A a k y ≤ eqRhs b β k) ↔ A y = b ∧ ∀ k, ⟪a k, y⟫_ℝ ≤ β k := by
  set e := stdOrthonormalBasis ℝ K
  simp only [eqLin, eqRhs, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerₗ_apply_apply, neg_le_neg_iff]
  constructor
  · rintro ⟨hk, h1, h2⟩
    refine ⟨?_, hk⟩
    rw [← sub_eq_zero, ← e.sum_repr' (A y - b)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_sub_right, sub_eq_zero.2 (le_antisymm (h1 j) (h2 j)), zero_smul]
  · rintro ⟨hAy, hk⟩
    exact ⟨hk, fun j ↦ by rw [hAy], fun j ↦ by rw [hAy]⟩

private theorem sum_eqLin (A : H →L[ℝ] K) (b : K) (a : κ → H) (β : κ → ℝ)
    (lam : κ ⊕ (Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ K)) → ℝ) (y : H) :
    ∑ k, lam k * (eqLin A a k y - eqRhs b β k) =
      ∑ k, lam (Sum.inl k) * (⟪a k, y⟫_ℝ - β k) + ⟪A y - b, eqMult lam⟫_ℝ := by
  have hν : ⟪A y - b, eqMult lam⟫_ℝ =
      ∑ j, (lam (Sum.inr (Sum.inl j)) - lam (Sum.inr (Sum.inr j))) *
        (⟪stdOrthonormalBasis ℝ K j, A y⟫_ℝ - ⟪stdOrthonormalBasis ℝ K j, b⟫_ℝ) := by
    rw [eqMult, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (stdOrthonormalBasis ℝ K j), inner_sub_right]
  rw [hν, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [eqLin, eqRhs, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, innerₗ_apply_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem lagrangian_add_sum_eq (A : H →L[ℝ] K) (b : K) (a : κ → H) (β : κ → ℝ)
    (μ : ι → ℝ) (lam : κ ⊕ (Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ K)) → ℝ) (y : H) :
    lagrangian f₀ g A b μ (eqMult lam) y + ∑ k, lam (Sum.inl k) * (⟪a k, y⟫_ℝ - β k) =
      f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (eqLin A a k y - eqRhs b β k) := by
  rw [sum_eqLin, lagrangian]
  ring

/-- **Strong Lagrangian duality under the refined Slater condition with equality constraints**,
without a primal minimizer: for `min f₀ y` subject to `g i y ≤ 0`, `A y = b` and
`⟪a k, y⟫ ≤ β k` with convex `f₀` and `g i`, if some `z` with `A z = b` and `⟪a k, z⟫ ≤ β k` has
`g i z < 0` for all `i`, and `p` is a lower bound of `f₀` on the feasible set, then there are
`μ ≥ 0`, `ν` and `λ ≥ 0` with `p ≤ L(y, μ, ν) + ∑ λ k (⟪a k, y⟫ - β k)` for every `y`, where `L`
is `lagrangian`. The equality constraints are the affine inequalities `⟪e j, A y⟫ ≤ ⟪e j, b⟫` and
`-⟪e j, A y⟫ ≤ -⟪e j, b⟫` for an orthonormal basis `e` of `K`; neither continuity of `f₀`, `g i`
nor completeness of `H` is needed. -/
theorem exists_le_lagrangian_of_le_of_eq_of_affine
    (hf₀ : ConvexOn ℝ univ f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (A : H →L[ℝ] K) (b : K)
    (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, A z = b ∧ (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {p : ℝ}
    (hp : ∀ y, A y = b → (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ (μ : ι → ℝ) (ν : K) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      ∀ y, p ≤ lagrangian f₀ g A b μ ν y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) := by
  obtain ⟨z, hAz, hza, hzg⟩ := hslater
  obtain ⟨μ, lam, hμ, hlam, h⟩ := exists_le_lagrangian_of_le_of_linear hf₀ hg (eqLin A a)
    (eqRhs b β) ⟨z, (eqLin_le_iff A b a β z).2 ⟨hAz, hza⟩, hzg⟩ (p := p) fun y hy hgy ↦
      hp y ((eqLin_le_iff A b a β y).1 hy).1 ((eqLin_le_iff A b a β y).1 hy).2 hgy
  refine ⟨μ, eqMult lam, fun k ↦ lam (Sum.inl k), hμ, fun k ↦ hlam _, fun y ↦ ?_⟩
  rw [lagrangian_add_sum_eq]
  exact h y

omit [FiniteDimensional ℝ K] in
/-- **Weak duality with equality constraints**: for `μ ≥ 0` and `λ ≥ 0`, the Lagrangian
`L(y, μ, ν) + ∑ λ k (⟪a k, y⟫ - β k)` is at most `f₀` at every feasible point. -/
theorem lagrangian_le_of_eq_of_affine (f₀ : H → ℝ) (g : ι → H → ℝ) (A : H →L[ℝ] K) (b : K)
    (a : κ → H) (β : κ → ℝ) {μ : ι → ℝ} (ν : K) {lam : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hlam : ∀ k, 0 ≤ lam k) {y : H} (hAy : A y = b) (hay : ∀ k, ⟪a k, y⟫_ℝ ≤ β k)
    (hgy : ∀ i, g i y ≤ 0) :
    lagrangian f₀ g A b μ ν y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) ≤ f₀ y := by
  have h1 := lagrangian_le f₀ g A b μ ν hμ hAy hgy
  have h2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hlam k) (sub_nonpos.2 (hay k))
  linarith

/-- **Zero duality gap with dual attainment under the refined Slater condition with equality
constraints**, in `EReal`: some `μ ≥ 0`, `ν` and `λ ≥ 0` have
`inf_y (L(y, μ, ν) + ∑ λ k (⟪a k, y⟫ - β k))` equal to the primal value
`inf {f₀ y | A y = b, ⟪a k, y⟫ ≤ β k, g y ≤ 0}`. No primal minimizer and no lower bound are
needed. -/
theorem exists_iInf_lagrangian_eq_of_eq_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (A : H →L[ℝ] K) (b : K) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, A z = b ∧ (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) :
    ∃ (μ : ι → ℝ) (ν : K) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      ⨅ y, ((lagrangian f₀ g A b μ ν y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) : ℝ) : EReal) =
        ⨅ y ∈ {y | A y = b ∧ (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) := by
  obtain ⟨z, hAz, hza, hzg⟩ := hslater
  obtain ⟨⟨μ, ν, lam⟩, ⟨hμ, hlam⟩, h⟩ := exists_iInf_eq_iInf_of_forall_le
    (F := {y | A y = b ∧ (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0}) (f := f₀)
    (D := {q : (ι → ℝ) × K × (κ → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∀ k, 0 ≤ q.2.2 k})
    (L := fun q y ↦ lagrangian f₀ g A b q.1 q.2.1 y + ∑ k, q.2.2 k * (⟪a k, y⟫_ℝ - β k))
    ⟨z, hAz, hza, fun i ↦ (hzg i).le⟩ ⟨0, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    (fun q hq y hy ↦ lagrangian_le_of_eq_of_affine f₀ g A b a β q.2.1 hq.1 hq.2 hy.1 hy.2.1 hy.2.2)
    fun p hp ↦ by
      obtain ⟨μ, ν, lam, hμ, hlam, h⟩ := exists_le_lagrangian_of_le_of_eq_of_affine hf₀ hg A b a β
        ⟨z, hAz, hza, hzg⟩ fun y hAy hay hgy ↦ hp y ⟨hAy, hay, hgy⟩
      exact ⟨(μ, ν, lam), ⟨hμ, hlam⟩, h⟩
  exact ⟨μ, ν, lam, hμ, hlam, h⟩

/-- **Strong Lagrangian duality at a minimizer with equality constraints** under the refined
Slater condition: there are `μ ≥ 0`, `ν` and `λ ≥ 0` with complementary slackness such that `x`
minimizes `L(·, μ, ν) + ∑ λ k (⟪a k, ·⟫ - β k)` over all of `H`. -/
theorem exists_isMinOn_lagrangian_of_isMinOn_of_eq_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (A : H →L[ℝ] K) (b : K) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, A z = b ∧ (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {x : H}
    (hAx : A x = b) (hax : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | A y = b ∧ (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      (∀ i, μ i * g i x = 0) ∧ (∀ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0) ∧
      IsMinOn (fun y ↦ lagrangian f₀ g A b μ ν y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k)) univ x := by
  obtain ⟨z, hAz, hza, hzg⟩ := hslater
  obtain ⟨μ, lam, hμ, hlam, hcs, hcs', hmin⟩ := exists_isMinOn_lagrangian_of_isMinOn_of_linear
    hf₀ hg (eqLin A a) (eqRhs b β) ⟨z, (eqLin_le_iff A b a β z).2 ⟨hAz, hza⟩, hzg⟩
    ((eqLin_le_iff A b a β x).2 ⟨hAx, hax⟩) hgx (hx.of_subset fun y hy ↦
      ⟨((eqLin_le_iff A b a β y).1 hy.1).1, ((eqLin_le_iff A b a β y).1 hy.1).2, hy.2⟩)
  refine ⟨μ, eqMult lam, fun k ↦ lam (Sum.inl k), hμ, fun k ↦ hlam _, hcs, fun k ↦ ?_, ?_⟩
  · simpa [eqLin, eqRhs] using hcs' (Sum.inl k)
  · have e : (fun y ↦ lagrangian f₀ g A b μ (eqMult lam) y +
        ∑ k, lam (Sum.inl k) * (⟪a k, y⟫_ℝ - β k)) =
        fun y ↦ f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (eqLin A a k y - eqRhs b β k) :=
      funext (lagrangian_add_sum_eq A b a β μ lam)
    rw [e]
    exact hmin

/-- **Saddle point of the Lagrangian with equality constraints** under the refined Slater
condition: at a minimizer `x` there are `μ ≥ 0`, `ν` and `λ ≥ 0` such that `(x, (μ, ν, λ))` is a
saddle point of `L(y, μ, ν) + ∑ λ k (⟪a k, y⟫ - β k)` on `H × {μ ≥ 0, λ ≥ 0}`. -/
theorem isSaddlePointOn_lagrangian_of_eq_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (A : H →L[ℝ] K) (b : K) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, A z = b ∧ (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {x : H}
    (hAx : A x = b) (hax : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | A y = b ∧ (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      IsSaddlePointOn univ {q : (ι → ℝ) × K × (κ → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∀ k, 0 ≤ q.2.2 k}
        (fun y q ↦ lagrangian f₀ g A b q.1 q.2.1 y + ∑ k, q.2.2 k * (⟪a k, y⟫_ℝ - β k)) x
        (μ, ν, lam) := by
  obtain ⟨μ, ν, lam, hμ, hlam, hcs, hcs', hmin⟩ :=
    exists_isMinOn_lagrangian_of_isMinOn_of_eq_of_affine hf₀ hg A b a β hslater hAx hax hgx hx
  refine ⟨μ, ν, lam, hμ, hlam, fun y _ q hq ↦ ?_⟩
  refine (lagrangian_le_of_eq_of_affine f₀ g A b a β q.2.1 hq.1 hq.2 hAx hax hgx).trans ?_
  have := hmin (mem_univ y)
  simp only [mem_ofPred_eq, hcs', Finset.sum_const_zero, add_zero,
    lagrangian_eq_of_complementary A b μ ν hAx hcs] at this
  exact this

/-- **KKT conditions with equality and affine inequality constraints** under the refined Slater
condition: if `x` minimizes the convex `f₀` subject to `g i ≤ 0` (convex continuous), `A y = b` and
`⟪a k, y⟫ ≤ β k`, and some `z` with `A z = b` and `⟪a k, z⟫ ≤ β k` has `g i z < 0` for all `i`,
then there are `μ ≥ 0`, `ν`, `λ ≥ 0` and subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` with
complementary slackness and `u₀ + ∑ μ i • u i + A† ν + ∑ λ k • a k = 0`. No continuity of `f₀` is
needed. -/
theorem exists_kkt_of_isMinOn_of_eq_of_affine [CompleteSpace H] (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i)) (A : H →L[ℝ] K) (b : K)
    (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, A z = b ∧ (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {x : H}
    (hAx : A x = b) (hax : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | A y = b ∧ (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K) (lam : κ → ℝ) (u₀ : H) (u : ι → H), (∀ i, 0 ≤ μ i) ∧
      (∀ k, 0 ≤ lam k) ∧ (∀ i, μ i * g i x = 0) ∧ (∀ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧
      u₀ + ∑ i, μ i • u i + (A†) ν + ∑ k, lam k • a k = 0 := by
  obtain ⟨μ, ν, lam, hμ, hlam, hcs, hcs', hmin⟩ :=
    exists_isMinOn_lagrangian_of_isMinOn_of_eq_of_affine hf₀ hg A b a β hslater hAx hax hgx hx
  have e : ∀ y, ⟪A y - b, ν⟫_ℝ + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) =
      ⟪(A†) ν + ∑ k, lam k • a k, y⟫_ℝ - (⟪b, ν⟫_ℝ + ∑ k, lam k * β k) := fun y ↦ by
    rw [inner_add_left, sum_inner, ContinuousLinearMap.adjoint_inner_left, inner_sub_left,
      real_inner_comm ν]
    simp only [real_inner_smul_left, mul_sub, Finset.sum_sub_distrib]
    ring
  obtain ⟨u₀, u, hu₀, hu, h⟩ := exists_stationary_of_forall_le hf₀ hg hgc hμ
    (w := (A†) ν + ∑ k, lam k • a k) (x := x) fun y ↦ by
      have := hmin (mem_univ y)
      simp only [mem_ofPred_eq, lagrangian, add_assoc, e] at this
      linarith
  exact ⟨μ, ν, lam, u₀, u, hμ, hlam, hcs, hcs', hu₀, hu, by rw [add_assoc]; exact h⟩

/-! ### Slater's theorems for `A y = b` and `g i y ≤ 0` without continuity -/

/-- **Strong Lagrangian duality with dual attainment** under Slater's condition [BV, Chapter 5][BV],
without a primal minimizer: if `p` is a lower bound of `f₀` on `{y | A y = b, g y ≤ 0}`, there are
`μ ≥ 0` and `ν` with `p ≤ L(y, μ, ν)` for every `y`, so the dual function at `(μ, ν)` is at least
`p`; with `p` the primal value and weak duality (`lagrangian_le`), `(μ, ν)` solves the dual problem
and the duality gap is zero. Neither continuity of `f₀`, `g i` nor completeness of `H` is needed:
this is `exists_le_lagrangian_of_le_of_eq_of_affine` without affine inequalities. -/
theorem exists_le_lagrangian_of_le (hf₀ : ConvexOn ℝ univ f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {p : ℝ}
    (hp : ∀ y, A y = b → (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧ ∀ y, p ≤ lagrangian f₀ g A b μ ν y := by
  obtain ⟨z, hAz, hgz⟩ := hslater
  obtain ⟨μ, ν, lam, hμ, -, h⟩ := exists_le_lagrangian_of_le_of_eq_of_affine hf₀ hg A b
    (Empty.elim : Empty → H) Empty.elim ⟨z, hAz, Empty.rec, hgz⟩ fun y hAy _ hgy ↦ hp y hAy hgy
  exact ⟨μ, ν, hμ, fun y ↦ by simpa using h y⟩

/-- **Zero duality gap with dual attainment** under Slater's condition [BV, Chapter 5][BV], in
`EReal`: some `μ ≥ 0`, `ν` have `inf_y L(y, μ, ν) = inf {f₀ y | A y = b, g y ≤ 0}`. No primal
minimizer, no lower bound, no continuity of `f₀`, `g i` and no completeness of `H` are needed; if
the primal value is `⊥`, weak duality gives `⊥`. -/
theorem exists_iInf_lagrangian_eq (hf₀ : ConvexOn ℝ univ f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧
      ⨅ y, ((lagrangian f₀ g A b μ ν y : ℝ) : EReal) =
        ⨅ y ∈ {y | A y = b ∧ ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) := by
  obtain ⟨z, hAz, hgz⟩ := hslater
  obtain ⟨μ, ν, _, hμ, -, h⟩ := exists_iInf_lagrangian_eq_of_eq_of_affine hf₀ hg A b
    (Empty.elim : Empty → H) Empty.elim ⟨z, hAz, Empty.rec, hgz⟩
  exact ⟨μ, ν, hμ, by simpa using h⟩

/-- **Strong Lagrangian duality at a minimizer** under Slater's condition: there are `μ ≥ 0` and
`ν` with complementary slackness such that `x` minimizes the Lagrangian over all of `H`; so the
dual function `inf_y L(y, μ, ν)` equals `f₀ x` (zero gap, dual attainment). No continuity of `f₀`,
`g i` and no completeness of `H` are needed. -/
theorem exists_isMinOn_lagrangian_of_isMinOn (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (A : H →L[ℝ] K) (b : K)
    (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      IsMinOn (lagrangian f₀ g A b μ ν) univ x := by
  obtain ⟨z, hAz, hgz⟩ := hslater
  obtain ⟨μ, ν, _, hμ, -, hcs, -, h⟩ := exists_isMinOn_lagrangian_of_isMinOn_of_eq_of_affine hf₀ hg
    A b (Empty.elim : Empty → H) Empty.elim ⟨z, hAz, Empty.rec, hgz⟩ hAx Empty.rec hgx
    (hx.of_subset fun y hy ↦ ⟨hy.1, hy.2.2⟩)
  exact ⟨μ, ν, hμ, hcs, by simpa using h⟩

/-- **Saddle point of the Lagrangian** under Slater's condition: at a minimizer `x` there are
multipliers `(μ, ν)` with `μ ≥ 0` such that `(x, (μ, ν))` is a saddle point of the Lagrangian on
`H × {μ ≥ 0}` (Mathlib's `IsSaddlePointOn`). No continuity of `f₀`, `g i` and no completeness of
`H` are needed. Compare [BC, Corollary 19.19][BC] and [BC, Proposition 19.25][BC], for lower
semicontinuous functions on a Hilbert space under an interiority condition. -/
theorem isSaddlePointOn_lagrangian (hf₀ : ConvexOn ℝ univ f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b)
    (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧
      IsSaddlePointOn univ {q : (ι → ℝ) × K | ∀ i, 0 ≤ q.1 i}
        (fun y q ↦ lagrangian f₀ g A b q.1 q.2 y) x (μ, ν) := by
  obtain ⟨μ, ν, hμ, hcs, hmin⟩ :=
    exists_isMinOn_lagrangian_of_isMinOn hf₀ hg A b hslater hAx hgx hx
  refine ⟨μ, ν, hμ, fun y _ q hq ↦ ?_⟩
  exact (lagrangian_le f₀ g A b q.1 q.2 hq hAx hgx).trans
    ((lagrangian_eq_of_complementary A b μ ν hAx hcs).symm.le.trans (hmin (mem_univ y)))

/-! ### KKT conditions for `A y = b` and `g i y ≤ 0` -/

/-- **KKT conditions are necessary** under Slater's condition [BV, Chapter 5][BV],
[R, Theorem 28.3][R] with the Kuhn–Tucker theorem [R, Corollary 28.3.1][R] (there on `ℝⁿ`): if `x`
minimizes the convex `f₀` subject to `g i ≤ 0` (convex continuous) and `A y = b`, and some `z` has
`A z = b` and `g i z < 0` for all `i`, then there are `μ ≥ 0`, `ν` and subgradients `u₀ ∈ ∂f₀ x`,
`u i ∈ ∂(g i) x` with `u₀ + ∑ μ i • u i + A† ν = 0` and `μ i g i x = 0`. Compare
[BC, Corollary 19.30][BC], for lower semicontinuous `f₀` with values in `]-∞, +∞]` and finitely
many equality constraints `⟪u j, x⟫ = ρ j`. No continuity of `f₀` is needed; this is
`exists_kkt_of_isMinOn_of_eq_of_affine` without affine inequality constraints. -/
theorem exists_kkt_of_isMinOn [CompleteSpace H] (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i)) (A : H →L[ℝ] K) (b : K)
    (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K) (u₀ : H) (u : ι → H), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧
      u₀ + ∑ i, μ i • u i + (A†) ν = 0 := by
  obtain ⟨z, hAz, hgz⟩ := hslater
  obtain ⟨μ, ν, _, u₀, u, hμ, -, hcs, -, hu₀, hu, h⟩ := exists_kkt_of_isMinOn_of_eq_of_affine hf₀
    hg hgc A b (Empty.elim : Empty → H) Empty.elim ⟨z, hAz, Empty.rec, hgz⟩ hAx Empty.rec hgx
    (hx.of_subset fun y hy ↦ ⟨hy.1, hy.2.2⟩)
  exact ⟨μ, ν, u₀, u, hμ, hcs, hu₀, hu, by simpa using h⟩

/-- KKT conditions in finite dimension, where convex functions are continuous. -/
theorem exists_kkt_of_isMinOn_of_finiteDimensional [FiniteDimensional ℝ H]
    (hf₀ : ConvexOn ℝ univ f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b)
    (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K) (u₀ : H) (u : ι → H), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧
      u₀ + ∑ i, μ i • u i + (A†) ν = 0 :=
  exists_kkt_of_isMinOn hf₀ hg (fun i ↦ (hg i).locallyLipschitz.continuous) A b hslater hAx hgx hx

/-- Under Slater's condition, a feasible `x` is a minimizer iff the KKT conditions hold; no
continuity of `f₀` is needed. -/
theorem isMinOn_iff_exists_kkt [CompleteSpace H] (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i)) (A : H →L[ℝ] K) (b : K)
    (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b) (hgx : ∀ i, g i x ≤ 0) :
    IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x ↔
    ∃ (μ : ι → ℝ) (ν : K) (u₀ : H) (u : ι → H), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧
      u₀ + ∑ i, μ i • u i + (A†) ν = 0 :=
  ⟨exists_kkt_of_isMinOn hf₀ hg hgc A b hslater hAx hgx,
    fun ⟨μ, ν, u₀, u, hμ, hcs, hu₀, hu, h⟩ ↦ isMinOn_of_kkt A b hAx μ ν u₀ u hμ hcs hu₀ hu h⟩

/-- **KKT conditions with gradients**: if `x` minimizes the convex `f₀` subject to `g i ≤ 0`
(convex) and `A y = b` under Slater's condition, and `f₀` and the `g i` are differentiable at `x`,
then there are `μ ≥ 0` and `ν` with `∇f₀ x + ∑ μ i • ∇(g i) x + A† ν = 0` and `μ i g i x = 0`.
No continuity is needed: `x` minimizes the Lagrangian (`exists_isMinOn_lagrangian_of_isMinOn`),
whose gradient at `x` therefore vanishes. -/
theorem exists_kkt_of_isMinOn_of_hasGradientAt [CompleteSpace H]
    (hf₀ : ConvexOn ℝ univ f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (A : H →L[ℝ] K) (b : K)
    (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) {d₀ : H} {d : ι → H}
    (hd₀ : HasGradientAt f₀ d₀ x) (hd : ∀ i, HasGradientAt (g i) (d i) x) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      d₀ + ∑ i, μ i • d i + (A†) ν = 0 := by
  obtain ⟨μ, ν, hμ, hcs, hmin⟩ :=
    exists_isMinOn_lagrangian_of_isMinOn hf₀ hg A b hslater hAx hgx hx
  -- the gradient of `f₀ + ∑ μ i g i` at `x`
  have hφ : HasGradientAt (fun y ↦ f₀ y + ∑ i, μ i * g i y) (d₀ + ∑ i, μ i • d i) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd₀.hasFDerivAt.add
      (HasFDerivAt.fun_sum fun i _ ↦ (hd i).hasFDerivAt.const_mul (μ i)) using 1
    simp [map_sum]
  -- `-A† ν` is a subgradient of `f₀ + ∑ μ i g i` at `x`, hence its gradient
  have hsub : HasSubgradientAt (fun y ↦ ((f₀ y + ∑ i, μ i * g i y : ℝ) : EReal)) (-(A†) ν) x := by
    rw [hasSubgradientAt_coe_iff]
    intro y
    have h1 : lagrangian f₀ g A b μ ν x ≤ lagrangian f₀ g A b μ ν y := hmin (mem_univ y)
    have h2 : ⟪A y - b, ν⟫_ℝ - ⟪A x - b, ν⟫_ℝ = ⟪y - x, (A†) ν⟫_ℝ := by
      rw [← inner_sub_left, sub_sub_sub_cancel_right, ContinuousLinearMap.adjoint_inner_right,
        map_sub]
    simp only [lagrangian] at h1
    rw [inner_neg_right]
    linarith
  refine ⟨μ, ν, hμ, hcs, ?_⟩
  rw [← hsub.eq_of_hasGradientAt hφ, neg_add_cancel]

/-- **KKT conditions on `ℝⁿ`** in the form of [BV, Chapter 5][BV]: for convex `f₀`, `f i`
differentiable at `x` and a matrix `A` with a Slater point, a minimizer `x` of `f₀` subject to
`f i ≤ 0` and `A x = b` has `l ≥ 0` and `ν` with `∇f₀ x + ∑ l i ∇f i x + Aᵀ ν = 0` and
`l i f i x = 0`. -/
theorem exists_kkt_euclidean {n m p : ℕ} {f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hf₀ : ConvexOn ℝ univ f₀) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hslater : ∃ z, A.toEuclideanLin z = b ∧ ∀ i, f i z < 0) {x : EuclideanSpace ℝ (Fin n)}
    (hAx : A.toEuclideanLin x = b) (hfx : ∀ i, f i x ≤ 0)
    (hx : IsMinOn f₀ {y | A.toEuclideanLin y = b ∧ ∀ i, f i y ≤ 0} x)
    (hd₀ : DifferentiableAt ℝ f₀ x) (hd : ∀ i, DifferentiableAt ℝ (f i) x) :
    ∃ (l : Fin m → ℝ) (ν : EuclideanSpace ℝ (Fin p)), (∀ i, 0 ≤ l i) ∧ (∀ i, l i * f i x = 0) ∧
      gradient f₀ x + ∑ i, l i • gradient (f i) x + A.transpose.toEuclideanLin ν = 0 := by
  obtain ⟨l, ν, hl, hcs, h⟩ := exists_kkt_of_isMinOn_of_hasGradientAt hf₀ hf
    (LinearMap.toContinuousLinearMap A.toEuclideanLin) b hslater hAx hfx hx
    hd₀.hasGradientAt (fun i ↦ (hd i).hasGradientAt)
  refine ⟨l, ν, hl, hcs, ?_⟩
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_eq_toCLM_adjoint]
  exact h

end Equality

end ConvexAnalysis
