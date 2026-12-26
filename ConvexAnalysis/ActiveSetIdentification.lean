/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.LineSearchSQP

/-!
# Active-set identification by the SQP subproblem

The local theory of sequential quadratic programming with inequality constraints: for `min f`
subject to `c i = 0` (`i ∈ E`), `c i ≥ 0` (`i ∉ E`), the subproblem at `(x, λ)` is
[NW, (18.11)][NW], `min ⟪∇f x, p⟫ + ⟪B p, p⟫ / 2` subject to the linearized constraints. Near a
KKT point `(x⋆, λ⋆)` with LICQ, strict complementarity and the second-order sufficient conditions
the subproblem has a strict local solution whose active set is `A(x⋆)` (Robinson,
[NW, Theorem 18.1][NW]), so the method that takes these solutions is the equality-constrained SQP
method on `A(x⋆)` and converges quadratically. Independently of how the steps are computed, the
active sets of the subproblems settle at `A(x⋆)` if the iterates and the multipliers of the
subproblems converge to such a pair with strict complementarity and the steps tend to `0`.

## Main definitions

* `ConvexAnalysis.IsNondegenerateSQPStep E g B cx a A p l`: `(p, l)` is a KKT point of the
  subproblem (18.11) with active set `A`, positive multipliers for the active inequality
  constraints, linearly independent active gradients, and `B` positive definite on their null space.

## Main statements

* `ConvexAnalysis.IsNondegenerateSQPStep.exists_forall_eventually`: **stability of nondegenerate KKT
  points of a quadratic program** under continuous changes of the data.
* `ConvexAnalysis.IsKKTPoint.exists_forall_eventually_sqpSubproblem`: **[NW, Theorem 18.1][NW]**
  (Robinson), with uniqueness near `0`;
  `ConvexAnalysis.IsKKTPoint.exists_forall_eventually_isNondegenerateSQPStep`: the same for all
  Hessians `B` near one that is positive definite on the null space of the active gradients, with
  uniqueness among the KKT points;
  `ConvexAnalysis.IsKKTPoint.exists_forall_eventually_sqpSubproblem_of_isSymmetric`: for symmetric
  `B` the KKT point is a strict local solution and the only local solution near `0`.
* `ConvexAnalysis.IsKKTPoint.sqp_quadratic_of_strictComplementarity`: **local quadratic convergence
  of the SQP method with inequality constraints**, for steps that stay within a fixed distance `δ`;
  `ConvexAnalysis.IsKKTPoint.sqp_quadratic_of_hasGradientAt` with the second-order condition in
  terms of Hessians;
  `ConvexAnalysis.IsKKTPoint.sqp_quadratic_of_forall_norm_le`: for steps to a KKT point of the
  subproblem of smallest norm.
* `ConvexAnalysis.eventually_activeSet_linearized_eq`: **identification by convergence**: if
  `x k → x⋆`, `p k → 0` and the multipliers of the subproblems tend to `λ⋆`, and strict
  complementarity holds, the active set of the subproblem is `A(x⋆)` for all large `k`. Without
  strict complementarity: `ConvexAnalysis.eventually_subset_activeSet_linearized`,
  `ConvexAnalysis.eventually_activeSet_linearized_subset`.
* `ConvexAnalysis.IsKKTPoint.tendsto_multiplier_of_isSQPStep`: under LICQ the multipliers converge
  if `x k → x⋆`, `p k → 0` and `B k (p k) → 0`.
* `ConvexAnalysis.IsKKTPoint.sqp_isLittleO_sub_iff_nullSpaceProj_activeSet`: **superlinear
  convergence of quasi-Newton SQP methods with inequality constraints** iff the projected
  Dennis–Moré condition holds for the constraints in `A(x⋆)`, for iterates `x k → x⋆` with
  `B k (x (k + 1) - x k) → 0`, for example bounded `B k`;
  `ConvexAnalysis.IsKKTPoint.sqp_isLittleO_sub_iff_nullSpaceProj_activeSet_of_tendsto`: for any
  `B k` if also `λ k → λ⋆`.
* `ConvexAnalysis.exists_sqpRun_activeSet_eq_empty`: without strict complementarity the active set
  need not be identified, although the method converges.
* `ConvexAnalysis.exists_isMinOn_activeSet_ne`: the subproblem at `(x⋆, λ⋆)` itself can have its
  global solution far from `0`, with another active set, and the method that takes it stays at a
  KKT point other than `x⋆`.

## Implementation notes

* [NW, Theorem 18.1][NW], quoted there from [Robinson][Robinson1974] without proof, says that for
  `(x, λ)` near `(x⋆, λ⋆)` "there is a local solution of the subproblem (18.11) whose active set
  `A k` is the same as the active set `A(x⋆)`". The theorem here adds which solution is meant: the
  only KKT point, and the only local solution, in a fixed neighborhood `U` of `0`; it tends to `0`
  and its multipliers to `λ⋆`. NW's hypothesis that `x⋆` is a local solution follows from the others
  (`ConvexAnalysis.IsKKTPoint.eventually_lt`). For an indefinite Hessian of the Lagrangian the
  subproblem may have better solutions outside `U` or be unbounded below, so that an SQP method that
  takes global solutions of the subproblems need not identify the active set.
* Proof: the KKT system of the constraints in `A` has an invertible matrix at the reference point
  and depends continuously on the data, so it has exactly one solution, close to the reference one;
  the inactive constraints stay positive and the multipliers of the active inequality constraints
  stay positive. Conversely, for a KKT point `(q, m)` of the subproblem with `q` near the reference
  step the constraints outside `A` are inactive, so `m` vanishes there, and the first row of the
  system and LICQ bring `m` close to the reference multipliers; then the constraints in `A` are
  active. So `(q, m)` solves the same system. The implicit function theorem is not needed, and the
  parameter may range over any topological space. The parameter `λ` of the nonlinear program enters
  only through the Hessian.
* Quadratic convergence: [NW, Section 18.7][NW] states the results for equality constraints
  ([NW, Theorem 18.4][NW]) and remarks that they apply to inequality constraints "once the active
  set has settled". `ConvexAnalysis.IsKKTPoint.sqp_quadratic` does not apply directly, since the
  multipliers of the inactive constraints need not vanish in the first step, where they enter the
  Hessian; `ConvexAnalysis.exists_eventually_norm_sqpStep_sub_le` treats them. Instead of Lipschitz
  second derivatives near `x⋆` (Assumption 18.2 (a)) the theorem needs existence of the second
  derivatives near `x⋆` and `∇²f y - ∇²f x⋆ = O(‖y - x⋆‖)`, likewise for the `c i`.
* Identification by convergence needs no constraint qualification and no second-order condition; it
  holds for any filter and arbitrary Hessians `B k`. If `x⋆` is known to be a KKT point with LICQ,
  the convergence of the multipliers is a consequence for bounded `B k`. This is where the
  hypothesis `B k (x (k + 1) - x k) → 0` of
  `ConvexAnalysis.IsKKTPoint.sqp_isLittleO_sub_iff_nullSpaceProj_activeSet` enters, which
  [NW, Theorem 18.5][NW] for equality constraints does not have.
* Not treated: problems without LICQ or without strict complementarity (stabilized SQP), and
  identification far from the solution, on which NW only report experience.

Mathlib search (December 2026): neither Mathlib nor its pull requests have results on active-set
identification, strict complementarity, strongly regular KKT points or SQP methods (searched for
Robinson, active set, strict complementarity, strong regularity, sequential quadratic). optlib has
nothing on active sets. ReasBook (version branches, searched on 2026-12-26) has the projected
Dennis–Moré characterization of superlinear SQP steps in its formalization of
[Sun–Yuan][SunYuan2006] (Theorem 12.3.3, branch `book/optimization-lean432`), with the KKT equations
of the subproblem on the active set at `x⋆` as an assumption, and in its formalization of a book by
C. R. Vogel the identification of the active set by projected gradient steps under nonnegativity
constraints (Theorem 9.17, branch `v4.32.0`). It has no Robinson theorem and no identification for
SQP. Nothing is adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Chapter 18
  ((18.11), (18.63), Theorems 18.1, 18.4, 18.5, Assumptions 18.2).
* [S. M. Robinson, *Perturbed Kuhn–Tucker points and rates of convergence for a class of
  nonlinear-programming algorithms*][Robinson1974], Math. Programming 7 (1974), 1–16; the source of
  Theorem 18.1 according to NW, not consulted.

## Tags

active set, identification, sequential quadratic programming, SQP, strict complementarity, KKT
point, quadratic convergence, quasi-Newton method, Robinson
-/

@[expose] public section

open Set Filter Topology Metric Asymptotics
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Steps with a given active set -/

section ActiveSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {E A : Set ι} {B : H →L[ℝ] H} {g p : H} {a : ι → H} {cx l : ι → ℝ} {fk : ℝ}

/-- A sum over all indices whose terms vanish outside `A` is a sum over `A`. -/
private theorem sum_subtype_eq [Fintype A] {M : Type*} [AddCommMonoid M] {u : ι → M}
    (hu : ∀ i ∉ A, u i = 0) : ∑ i : A, u i = ∑ i, u i := by
  classical
  rw [← Finset.sum_filter_of_ne (p := (· ∈ A)) fun i _ h ↦ by_contra fun hi ↦ h (hu i hi)]
  exact (Finset.sum_subtype _ (by simp) u).symm

/-- **A step of the subproblem (18.11) with active constraints `A` is a step of the
equality-constrained method on `A`**: if the linearized constraints `i ∈ A` are active at `p` and
the multipliers outside `A` vanish, `(p, l)` solves the Newton–KKT system [NW, (18.9)][NW] of the
constraints in `A`. -/
theorem IsSQPStep.kktMatrix_eq [Fintype A] (h : IsSQPStep E g B cx a p l)
    (hA : ∀ i ∈ A, cx i + ⟪a i, p⟫_ℝ = 0) (hl : ∀ i ∉ A, l i = 0) :
    kktMatrix B (fun i : A ↦ a i) (p, fun i : A ↦ l i) = (-g, fun i : A ↦ -cx i) := by
  rw [kktMatrix_apply]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only
    rw [sum_subtype_eq (u := fun i ↦ l i • a i) fun i hi ↦ by rw [hl i hi, zero_smul],
      ← h.stationary]
    abel
  · simp only
    linarith [hA i i.2]

/-- Conversely, a solution of the Newton–KKT system of the constraints in `A ⊇ E` whose multipliers
are nonnegative and which satisfies the remaining linearized constraints is a KKT point of the
subproblem (18.11). -/
theorem isSQPStep_of_kktMatrix_eq [Fintype A] (hEA : E ⊆ A)
    (h : kktMatrix B (fun i : A ↦ a i) (p, fun i : A ↦ l i) = (-g, fun i : A ↦ -cx i))
    (hl : ∀ i ∉ A, l i = 0) (hl0 : ∀ i ∈ A, i ∉ E → 0 ≤ l i)
    (hI : ∀ i ∉ A, 0 ≤ cx i + ⟪a i, p⟫_ℝ) : IsSQPStep E g B cx a p l := by
  rw [kktMatrix_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  rw [sum_subtype_eq (u := fun i ↦ l i • a i) fun i hi ↦ by rw [hl i hi, zero_smul],
    sub_eq_iff_eq_add] at h1
  have h3 : ∀ i ∈ A, cx i + ⟪a i, p⟫_ℝ = 0 := fun i hi ↦ by
    have := congrFun h2 ⟨i, hi⟩
    simp only at this
    linarith
  refine ⟨fun i hi ↦ h3 i (hEA hi), fun i _ ↦ ?_, by rw [h1]; abel, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · by_cases hA : i ∈ A
    · exact (h3 i hA).ge
    · exact hI i hA
  · by_cases hA : i ∈ A
    · exact hl0 i hA hi
    · exact (hl i hA).ge
  · by_cases hA : i ∈ A
    · rw [h3 i hA, mul_zero]
    · rw [hl i hA, zero_mul]

/-- A KKT point `(p, l)` of the subproblem [NW, (18.11)][NW] is **nondegenerate with active set
`A`** if `A` is the active set of the linearized constraints at `p`, the multipliers of the active
inequality constraints are positive (strict complementarity), the gradients `a i`, `i ∈ A`, are
linearly independent (LICQ) and `B` is positive definite on their null space (with strict
complementarity, the second-order sufficient conditions). -/
structure IsNondegenerateSQPStep (E : Set ι) (g : H) (B : H →L[ℝ] H) (cx : ι → ℝ) (a : ι → H)
    (A : Set ι) (p : H) (l : ι → ℝ) : Prop extends IsSQPStep E g B cx a p l where
  /-- `A` is the active set of the subproblem at `p`. -/
  activeSet_eq : activeSet E (fun i q ↦ cx i + ⟪a i, q⟫_ℝ) p = A
  /-- Strict complementarity. -/
  multiplier_pos : ∀ i ∈ A, i ∉ E → 0 < l i
  /-- The active gradients are linearly independent. -/
  linearIndependent : LinearIndependent ℝ fun i : A ↦ a i
  /-- `B` is positive definite on the null space of the active gradients. -/
  inner_pos : ∀ w, (∀ i ∈ A, ⟪a i, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪B w, w⟫_ℝ

namespace IsNondegenerateSQPStep

/-- The equality constraints are active. -/
theorem subset_activeSet (h : IsNondegenerateSQPStep E g B cx a A p l) : E ⊆ A := by
  rw [← h.activeSet_eq]
  exact fun i hi ↦ Or.inl hi

/-- The constraints in `A` hold with equality. -/
theorem eq_zero_of_mem (h : IsNondegenerateSQPStep E g B cx a A p l) {i : ι} (hi : i ∈ A) :
    cx i + ⟪a i, p⟫_ℝ = 0 := by
  rw [← h.activeSet_eq] at hi
  exact hi.elim (h.eq_zero i) id

/-- The constraints outside `A` are strictly satisfied. -/
theorem pos_of_notMem (h : IsNondegenerateSQPStep E g B cx a A p l) {i : ι} (hi : i ∉ A) :
    0 < cx i + ⟪a i, p⟫_ℝ := by
  rw [← h.activeSet_eq] at hi
  exact lt_of_le_of_ne (h.nonneg i fun h' ↦ hi (Or.inl h')) fun h' ↦ hi (Or.inr h'.symm)

/-- The multipliers outside `A` vanish. -/
theorem multiplier_eq_zero (h : IsNondegenerateSQPStep E g B cx a A p l) {i : ι} (hi : i ∉ A) :
    l i = 0 :=
  (mul_eq_zero.1 (h.complementary i)).resolve_right (h.pos_of_notMem hi).ne'

/-- **A nondegenerate KKT point of the subproblem is a strict local solution** of
[NW, (18.11)][NW], for symmetric `B`, which may be indefinite. -/
theorem eventually_lt [ProperSpace H] (h : IsNondegenerateSQPStep E g B cx a A p l)
    (hBs : (B : H →ₗ[ℝ] H).IsSymmetric) :
    ∀ᶠ q in 𝓝[feasibleSet E (fun i q ↦ cx i + ⟪a i, q⟫_ℝ) \ {p}] p,
      quadraticModel fk g B p < quadraticModel fk g B q := by
  have hK := (isSQPStep_iff_isKKTPoint (fk := fk) hBs).1 h.toIsSQPStep
  have hgr : ∀ i y, HasGradientAt (fun q ↦ cx i + ⟪a i, q⟫_ℝ) (a i) y := fun i y ↦
    hasGradientAt_of_forall_eq_inner_add (a := a i) (b := cx i) (fun _ ↦ add_comm _ _) y
  have hf := hasGradientAt_quadraticModel (c := fk) (g := g) hBs
  have hf' : HasFDerivAt (fun q ↦ g + B q) B p := B.hasFDerivAt.const_add g
  have hcc : ∀ i, HasFDerivAt (fun _ : H ↦ a i) (0 : H →L[ℝ] H) p := fun i ↦
    hasFDerivAt_const _ _
  have hfd : fderiv ℝ (quadraticModel fk g B) = fun q ↦ innerSL ℝ (g + B q) := funext fun q ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.1 (hf q)).fderiv
  have hcd : ∀ i, fderiv ℝ (fun q ↦ cx i + ⟪a i, q⟫_ℝ) = fun _ ↦ innerSL ℝ (a i) := fun i ↦
    funext fun q ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.1 (hgr i q)).fderiv
  refine hK.eventually_lt (.of_forall fun q ↦ (hf q).differentiableAt) ?_
    (fun i _ ↦ .of_forall fun q ↦ (hgr i q).differentiableAt) (fun i _ ↦ ?_) fun w hw hw0 ↦ ?_
  · rw [hfd]
    exact ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt.comp p hf').differentiableAt
  · rw [hcd]
    exact differentiableAt_const _
  · rw [fderiv_fderiv_nlpLagrangian_apply_eq (Hf := fun _ ↦ B) (Hc := fun _ _ ↦ 0)
      (.of_forall hf) (fun i ↦ .of_forall (hgr i)) hf' hcc]
    simp only [smul_zero, Finset.sum_const_zero, sub_zero]
    refine h.inner_pos w (fun i hi ↦ ?_) hw0
    by_cases hiE : i ∈ E
    · simpa only [(hgr i p).gradient] using hw.1.1 i hiE
    · simpa only [(hgr i p).gradient] using
        hw.2 i hiE (h.eq_zero_of_mem hi) (h.multiplier_pos i hi hiE)

end IsNondegenerateSQPStep

end ActiveSystem

/-! ### Stability of nondegenerate steps -/

section Stability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]

variable [ProperSpace H] {E A : Set ι} {X : Type*} [TopologicalSpace X] {x₀ : X} {g : X → H}
  {B : X → H →L[ℝ] H} {cx : X → ι → ℝ} {a : X → ι → H} {p₀ : H} {l₀ : ι → ℝ}

/-- **Nondegenerate KKT points of a quadratic program are stable** (the core of
[NW, Theorem 18.1][NW]): let the data `g x`, `B x`, `cx x`, `a x` of the subproblem
[NW, (18.11)][NW] depend continuously at `x₀` on a parameter `x` in a topological space, and let
`(p₀, l₀)` be a nondegenerate KKT point with active set `A` at `x₀`. There is a neighborhood `U` of
`p₀` such that for all `x` near `x₀` the subproblem has exactly one KKT point `(p, l)` with
`p ∈ U`. It is nondegenerate with the same active set `A`, and `(p, l)` tends to `(p₀, l₀)` as
`x → x₀`: it lies in any given neighborhood `V` for `x` near `x₀`. -/
theorem IsNondegenerateSQPStep.exists_forall_eventually
    (h : IsNondegenerateSQPStep E (g x₀) (B x₀) (cx x₀) (a x₀) A p₀ l₀)
    (hg : ContinuousAt g x₀) (hB : ContinuousAt B x₀)
    (hcx : ∀ i, ContinuousAt (fun x ↦ cx x i) x₀) (ha : ∀ i, ContinuousAt (fun x ↦ a x i) x₀) :
    ∃ U ∈ 𝓝 p₀, ∀ V ∈ 𝓝 (p₀, l₀), ∀ᶠ x in 𝓝 x₀, ∃ p l, p ∈ U ∧ (p, l) ∈ V ∧
      IsNondegenerateSQPStep E (g x) (B x) (cx x) (a x) A p l ∧
      ∀ q ∈ U, ∀ m, IsSQPStep E (g x) (B x) (cx x) (a x) q m → q = p ∧ m = l := by
  classical
  have : FiniteDimensional ℝ H := .of_locallyCompactSpace ℝ
  set T : X → (H × (A → ℝ)) →L[ℝ] (H × (A → ℝ)) := fun x ↦ kktMatrix (B x) fun i : A ↦ a x i
  have hTc : Tendsto T (𝓝 x₀) (𝓝 (T x₀)) := tendsto_kktMatrix hB fun i ↦ ha i
  obtain ⟨C, hC⟩ := exists_eventually_norm_le_of_tendsto
    (isInvertible_kktMatrix h.linearIndependent fun w hw ↦ h.inner_pos w fun i hi ↦ hw ⟨i, hi⟩) hTc
  -- the residual of `(p₀, l₀)` in the system at `x`, evaluated at `q`
  set z₀ : H × (A → ℝ) := (p₀, fun i ↦ l₀ i)
  set s : X → H := fun x ↦ -g x - B x p₀ + ∑ i : A, l₀ i • a x i
  have hs0 : s x₀ = 0 := by
    have := congrArg (fun z : H × (A → ℝ) ↦ z.1) (h.toIsSQPStep.kktMatrix_eq (A := A)
      (fun i hi ↦ h.eq_zero_of_mem hi) fun i hi ↦ h.multiplier_eq_zero hi)
    simp only [kktMatrix_apply] at this
    simp only [s, ← this]
    abel
  have hsc : ContinuousAt s x₀ :=
    (hg.neg.sub (hB.clm_apply continuousAt_const)).add
      (tendsto_finsetSum Finset.univ fun i _ ↦ (ha i).const_smul (l₀ i))
  -- (a) the existence of a solution near `z₀`
  have hrhs : Tendsto (fun x ↦ C * ‖(s x, fun i : A ↦ -cx x i - ⟪a x i, p₀⟫_ℝ)‖) (𝓝 x₀)
      (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ (s x, fun i : A ↦ -cx x i - ⟪a x i, p₀⟫_ℝ)) (𝓝 x₀) (𝓝 0) := by
      refine (hs0 ▸ hsc.tendsto).prodMk_nhds (tendsto_pi_nhds.2 fun i ↦ ?_)
      have h2 : Tendsto (fun x ↦ -cx x i - ⟪a x i, p₀⟫_ℝ) (𝓝 x₀)
          (𝓝 (-cx x₀ i - ⟪a x₀ i, p₀⟫_ℝ)) :=
        (hcx i).neg.sub ((ha i).inner continuousAt_const)
      have h3 := h.eq_zero_of_mem i.2
      rwa [show -cx x₀ i - ⟪a x₀ i, p₀⟫_ℝ = 0 by linarith] at h2
    simpa using h1.norm.const_mul C
  -- (b) the conditions on `(x, q)` near `(x₀, p₀)`
  have hI : ∀ᶠ z : X × H in 𝓝 (x₀, p₀), ∀ i ∉ A, 0 < cx z.1 i + ⟪a z.1 i, z.2⟫_ℝ := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : i ∈ A
    · exact .of_forall fun _ h' ↦ absurd hi h'
    have h1 : ContinuousAt (fun z : X × H ↦ cx z.1 i + ⟪a z.1 i, z.2⟫_ℝ) (x₀, p₀) :=
      (hcx i).fst'.fun_add (ContinuousAt.inner (𝕜 := ℝ) (ha i).fst' continuousAt_snd)
    exact (h1.eventually (lt_mem_nhds (h.pos_of_notMem hi))).mono fun _ h' _ ↦ h'
  have hR : ∀ᶠ z : X × H in 𝓝 (x₀, p₀), ∀ i : A, (i : ι) ∉ E →
      C * ‖(s z.1, fun i : A ↦ ⟪a z.1 i, z.2 - p₀⟫_ℝ)‖ < l₀ i := by
    have h1 : Tendsto (fun z : X × H ↦ C * ‖(s z.1, fun i : A ↦ ⟪a z.1 i, z.2 - p₀⟫_ℝ)‖)
        (𝓝 (x₀, p₀)) (𝓝 0) := by
      have h2 : Tendsto (fun z : X × H ↦ (s z.1, fun i : A ↦ ⟪a z.1 i, z.2 - p₀⟫_ℝ))
          (𝓝 (x₀, p₀)) (𝓝 0) := by
        refine (hs0 ▸ hsc.tendsto.comp (continuousAt_fst (p := (x₀, p₀)))).prodMk_nhds
          (tendsto_pi_nhds.2 fun i ↦ ?_)
        have h3 : ContinuousAt (fun z : X × H ↦ ⟪a z.1 i, z.2 - p₀⟫_ℝ) (x₀, p₀) :=
          ContinuousAt.inner (𝕜 := ℝ) (ha i).fst' (continuousAt_snd.fun_sub continuousAt_const)
        simpa [ContinuousAt] using h3
      simpa using h2.norm.const_mul C
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : (i : ι) ∈ E
    · exact .of_forall fun _ h' ↦ absurd hi h'
    exact (h1.eventually (gt_mem_nhds (h.multiplier_pos i i.2 hi))).mono fun _ h' _ ↦ h'
  obtain ⟨S, hS, U, hU, hSU⟩ := mem_nhds_prod_iff.1 (hI.and hR)
  refine ⟨U, hU, fun V hV ↦ ?_⟩
  -- a neighborhood of `z₀` for the solution
  have hW : ∀ᶠ z : H × (A → ℝ) in 𝓝 z₀, z.1 ∈ U ∧
      (z.1, fun i ↦ if hi : i ∈ A then z.2 ⟨i, hi⟩ else 0) ∈ V ∧
      ∀ i : A, (i : ι) ∉ E → 0 < z.2 i := by
    refine ((continuousAt_fst (p := z₀)).eventually_mem hU).and (.and ?_ ?_)
    · have h1 : ContinuousAt (fun z : H × (A → ℝ) ↦
          ((z.1, fun i ↦ if hi : i ∈ A then z.2 ⟨i, hi⟩ else 0) : H × (ι → ℝ))) z₀ := by
        refine continuousAt_fst.prodMk (continuousAt_pi.2 fun i ↦ ?_)
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceDIte]
          exact ((continuous_apply (⟨i, hi⟩ : A)).comp continuous_snd).continuousAt
        · simpa [hi] using continuousAt_const
      refine h1.eventually_mem ?_
      convert hV using 3
      funext i
      by_cases hi : i ∈ A
      · simp [z₀, hi]
      · simp [hi, h.multiplier_eq_zero hi]
    · refine eventually_all.2 fun i ↦ ?_
      by_cases hi : (i : ι) ∈ E
      · exact .of_forall fun _ h' ↦ absurd hi h'
      have h1 : ContinuousAt (fun z : H × (A → ℝ) ↦ z.2 i) z₀ :=
        ((continuous_apply i).comp continuous_snd).continuousAt
      exact (h1.eventually (lt_mem_nhds (h.multiplier_pos i i.2 hi))).mono fun _ h' _ ↦ h'
  obtain ⟨ε, hε, hεW⟩ := Metric.eventually_nhds_iff.1 hW
  have hpos := eventually_forall_inner_pos (a := fun x (i : A) ↦ a x i) hB (fun i ↦ ha i)
    fun w hw ↦ h.inner_pos w fun i hi ↦ hw ⟨i, hi⟩
  filter_upwards [hC, hrhs.eventually (gt_mem_nhds hε), hpos, hS] with x hCx hεx hposx hxS
  have hinj : Function.Injective (T x) := (injective_iff_map_eq_zero (T x)).2 fun z hz ↦ by
    have := hCx z
    rw [hz, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective (f := (T x : _ →ₗ[ℝ] _))).1 hinj
    (-g x, fun i : A ↦ -cx x i)
  replace hz : T x z = (-g x, fun i : A ↦ -cx x i) := hz
  have hzd : dist z z₀ < ε := by
    rw [dist_eq_norm]
    have h1 : T x (z - z₀) = (s x, fun i : A ↦ -cx x i - ⟪a x i, p₀⟫_ℝ) := by
      rw [map_sub, hz]
      simp only [T, z₀, s, kktMatrix_apply]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub]
        abel
      · funext i
        simp only [Prod.snd_sub, Pi.sub_apply]
    have h2 := hCx (z - z₀)
    rw [h1] at h2
    exact h2.trans_lt hεx
  obtain ⟨hzU, hzV, hzpos⟩ := hεW hzd
  set l : ι → ℝ := fun i ↦ if hi : i ∈ A then z.2 ⟨i, hi⟩ else 0
  have hlA : ∀ i : A, l i = z.2 i := fun i ↦ by simp [l]
  have hl0 : ∀ i ∉ A, l i = 0 := fun i hi ↦ by simp [l, hi]
  have hzl : (z.1, fun i : A ↦ l i) = z := by simp only [hlA]
  have hIz : ∀ i ∉ A, 0 < cx x i + ⟪a x i, z.1⟫_ℝ := (hSU (mk_mem_prod hxS hzU)).1
  have hstep : IsSQPStep E (g x) (B x) (cx x) (a x) z.1 l := by
    refine isSQPStep_of_kktMatrix_eq (A := A) h.subset_activeSet (by rw [hzl]; exact hz) hl0
      (fun i hi hiE ↦ ?_) fun i hi ↦ (hIz i hi).le
    rw [hlA ⟨i, hi⟩]
    exact (hzpos ⟨i, hi⟩ hiE).le
  have hAz : ∀ i ∈ A, cx x i + ⟪a x i, z.1⟫_ℝ = 0 := fun i hi ↦ by
    have := congrFun (congrArg (fun z : H × (A → ℝ) ↦ z.2) hz) ⟨i, hi⟩
    simp only [T, kktMatrix_apply] at this
    linarith
  refine ⟨z.1, l, hzU, hzV, ⟨hstep, ?_, fun i hi hiE ↦ ?_,
    linearIndependent_of_injective_kktMatrix hinj, fun w hw ↦ hposx w fun i ↦ hw i i.2⟩, ?_⟩
  · ext i
    refine ⟨fun hi ↦ by_contra fun hiA ↦ ?_, fun hi ↦ Or.inr (hAz i hi)⟩
    exact hi.elim (fun h' ↦ hiA (h.subset_activeSet h')) (hIz i hiA).ne'
  · rw [hlA ⟨i, hi⟩]
    exact hzpos ⟨i, hi⟩ hiE
  -- uniqueness
  intro q hq m hm
  obtain ⟨hq1, hq2⟩ := hSU (mk_mem_prod hxS hq)
  have hm0 : ∀ i ∉ A, m i = 0 := fun i hi ↦
    (mul_eq_zero.1 (hm.complementary i)).resolve_right (hq1 i hi).ne'
  have hTq : T x (q - p₀, fun i : A ↦ m i - l₀ i) = (s x, fun i : A ↦ ⟪a x i, q - p₀⟫_ℝ) := by
    have h1 : g x + B x q = ∑ i : A, m i • a x i := by
      rw [sum_subtype_eq (u := fun i ↦ m i • a x i) fun i hi ↦ by rw [hm0 i hi, zero_smul]]
      exact hm.stationary
    simp only [T, kktMatrix_apply, sub_smul, Finset.sum_sub_distrib, map_sub, ← h1, s]
    simp only [Prod.mk.injEq, and_true]
    abel
  have hmpos : ∀ i ∈ A, i ∉ E → 0 < m i := fun i hi hiE ↦ by
    have h1 := hCx (q - p₀, fun i : A ↦ m i - l₀ i)
    rw [hTq] at h1
    have h2 := (h1.trans_lt (hq2 ⟨i, hi⟩ hiE))
    have h3 : |m i - l₀ i| ≤ ‖(q - p₀, fun i : A ↦ m i - l₀ i)‖ :=
      (norm_le_pi_norm (fun i : A ↦ m i - l₀ i) ⟨i, hi⟩).trans
        (norm_snd_le (q - p₀, fun i : A ↦ m i - l₀ i))
    have h4 := neg_abs_le (m i - l₀ i)
    simp only at h2
    linarith
  have hqA : ∀ i ∈ A, cx x i + ⟪a x i, q⟫_ℝ = 0 := fun i hi ↦ by
    by_cases hiE : i ∈ E
    · exact hm.eq_zero i hiE
    · exact (mul_eq_zero.1 (hm.complementary i)).resolve_left (hmpos i hi hiE).ne'
  have h5 : (q, fun i : A ↦ m i) = z := hinj ((hm.kktMatrix_eq hqA hm0).trans hz.symm)
  refine ⟨congrArg (fun z : H × (A → ℝ) ↦ z.1) h5, funext fun i ↦ ?_⟩
  by_cases hi : i ∈ A
  · rw [hlA ⟨i, hi⟩, ← h5]
  · rw [hm0 i hi, hl0 i hi]

end Stability

/-! ### Theorem 18.1 -/

section Robinson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {xs : H}
  {lams : ι → ℝ} {HL : H →L[ℝ] H} {Hf : H → H →L[ℝ] H} {Hc : ι → H → H →L[ℝ] H}

/-- Under strict complementarity the second-order sufficient conditions on the critical cone say
that the Hessian of the Lagrangian is positive definite on the null space of the active
gradients. -/
private theorem inner_pos_of_criticalCone [CompleteSpace H]
    (hsosc : ∀ w ∈ criticalCone E c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y) (hf : HasFDerivAt f' (Hf xs) xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, HasFDerivAt (c' i) (Hc i xs) xs) :
    ∀ w, (∀ i ∈ activeSet E c xs, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 →
      0 < ⟪(Hf xs - ∑ i, lams i • Hc i xs) w, w⟫_ℝ := fun w hw hw0 ↦ by
  have hgr : ∀ i ∈ activeSet E c xs, ⟪gradient (c i) xs, w⟫_ℝ = 0 := fun i hi ↦ by
    rw [(hcg i).self_of_nhds.gradient, hw i hi]
  rw [← fderiv_fderiv_nlpLagrangian_apply_eq hfg hcg hf hc']
  exact hsosc w ⟨⟨fun i hi ↦ hgr i (Or.inl hi), fun i _ hi ↦ (hgr i (Or.inr hi)).ge⟩,
    fun i _ hi _ ↦ hgr i (Or.inr hi)⟩ hw0

/-- **A nondegenerate KKT point of the nonlinear program gives a nondegenerate KKT point of the
subproblem at the solution**: at a KKT point `(x⋆, λ⋆)` with LICQ and strict complementarity, and
for `B` positive definite on the null space of the active gradients, `(0, λ⋆)` is a nondegenerate
KKT point of (18.11) at `x⋆`, with the active set `A(x⋆)`. -/
theorem IsKKTPoint.isNondegenerateSQPStep [CompleteSpace H] (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hpos : ∀ w, (∀ i ∈ activeSet E c xs, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪HL w, w⟫_ℝ)
    (hfg : HasGradientAt f (f' xs) xs)
    (hcg : ∀ i ∈ activeSet E c xs, HasGradientAt (c i) (c' i xs) xs) :
    IsNondegenerateSQPStep E (f' xs) HL (fun i ↦ c i xs) (fun i ↦ c' i xs) (activeSet E c xs)
      0 lams where
  eq_zero i hi := by rw [inner_zero_right, add_zero, hKKT.mem_feasibleSet.1 i hi]
  nonneg i hi := by rw [inner_zero_right, add_zero]; exact hKKT.mem_feasibleSet.2 i hi
  stationary := by
    rw [map_zero, add_zero, ← hfg.gradient, hKKT.gradient_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : lams i = 0
    · rw [hi, zero_smul, zero_smul]
    · rw [(hcg i (hKKT.mem_activeSet hi)).gradient]
  multiplier_nonneg := hKKT.nonneg
  complementary i := by rw [inner_zero_right, add_zero, hKKT.complementary]
  activeSet_eq := by simp [activeSet]
  multiplier_pos i hi hiE := hsc i hiE (hi.resolve_left hiE)
  linearIndependent := by
    have : (fun i : activeSet E c xs ↦ c' i xs) = fun i : activeSet E c xs ↦ gradient (c i) xs :=
      funext fun i ↦ (hcg i i.2).gradient.symm
    rw [this]
    exact hLICQ
  inner_pos := hpos

variable [ProperSpace H]

/-- **Robinson's theorem with an approximate Hessian** ([NW, Theorem 18.1][NW], for any Hessian
model `B` near `HL`): let `(x⋆, λ⋆)` be a KKT point at which LICQ and strict complementarity hold,
and let `HL` be positive definite on the null space of the active constraint gradients. If the
gradients `f'`, `c' i` and the `c i` are continuous at `x⋆`, there is a neighborhood `U` of `0` such
that for all `(x, B)` near `(x⋆, HL)` the subproblem (18.11) with Hessian `B` has exactly one KKT
point `(p, l)` with `p ∈ U`; its active set is `A(x⋆)`, it is nondegenerate, and it tends to
`(0, λ⋆)` as `(x, B) → (x⋆, HL)`. The multiplier estimate of the method enters only through `B`. -/
theorem IsKKTPoint.exists_forall_eventually_isNondegenerateSQPStep
    (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hpos : ∀ w, (∀ i ∈ activeSet E c xs, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪HL w, w⟫_ℝ)
    (hfg : HasGradientAt f (f' xs) xs)
    (hcg : ∀ i ∈ activeSet E c xs, HasGradientAt (c i) (c' i xs) xs)
    (hf' : ContinuousAt f' xs) (hc : ∀ i, ContinuousAt (c i) xs)
    (hc' : ∀ i, ContinuousAt (c' i) xs) :
    ∃ U ∈ 𝓝 (0 : H), ∀ V ∈ 𝓝 ((0 : H), lams), ∀ᶠ z : H × (H →L[ℝ] H) in 𝓝 (xs, HL),
      ∃ p l, p ∈ U ∧ (p, l) ∈ V ∧
        IsNondegenerateSQPStep E (f' z.1) z.2 (fun i ↦ c i z.1) (fun i ↦ c' i z.1)
          (activeSet E c xs) p l ∧
        ∀ q ∈ U, ∀ m, IsSQPStep E (f' z.1) z.2 (fun i ↦ c i z.1) (fun i ↦ c' i z.1) q m →
          q = p ∧ m = l :=
  IsNondegenerateSQPStep.exists_forall_eventually (x₀ := (xs, HL))
    (g := fun z : H × (H →L[ℝ] H) ↦ f' z.1) (B := fun z ↦ z.2) (cx := fun z i ↦ c i z.1)
    (a := fun z i ↦ c' i z.1) (hKKT.isNondegenerateSQPStep hLICQ hsc hpos hfg hcg)
    hf'.fst' continuousAt_snd (fun i ↦ (hc i).fst') fun i ↦ (hc' i).fst'

/-- **Robinson's theorem with a symmetric approximate Hessian**: in
`ConvexAnalysis.IsKKTPoint.exists_forall_eventually_isNondegenerateSQPStep`, if the model Hessian
`B` is symmetric, `p` is moreover a strict local solution of the subproblem (18.11), and its only
local solution in `U`. -/
theorem IsKKTPoint.exists_forall_eventually_sqpSubproblem_of_isSymmetric
    (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hpos : ∀ w, (∀ i ∈ activeSet E c xs, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪HL w, w⟫_ℝ)
    (hfg : HasGradientAt f (f' xs) xs)
    (hcg : ∀ i ∈ activeSet E c xs, HasGradientAt (c i) (c' i xs) xs)
    (hf' : ContinuousAt f' xs) (hc : ∀ i, ContinuousAt (c i) xs)
    (hc' : ∀ i, ContinuousAt (c' i) xs) :
    ∃ U ∈ 𝓝 (0 : H), ∀ V ∈ 𝓝 ((0 : H), lams), ∀ᶠ z : H × (H →L[ℝ] H) in 𝓝 (xs, HL),
      (z.2 : H →ₗ[ℝ] H).IsSymmetric → ∃ p l, p ∈ U ∧ (p, l) ∈ V ∧
        IsNondegenerateSQPStep E (f' z.1) z.2 (fun i ↦ c i z.1) (fun i ↦ c' i z.1)
          (activeSet E c xs) p l ∧
        (∀ᶠ q in 𝓝[feasibleSet E (fun i q ↦ c i z.1 + ⟪c' i z.1, q⟫_ℝ) \ {p}] p,
          quadraticModel (f z.1) (f' z.1) z.2 p < quadraticModel (f z.1) (f' z.1) z.2 q) ∧
        (∀ q ∈ U, ∀ m, IsSQPStep E (f' z.1) z.2 (fun i ↦ c i z.1) (fun i ↦ c' i z.1) q m →
          q = p ∧ m = l) ∧
        ∀ q ∈ U, q ∈ feasibleSet E (fun i q ↦ c i z.1 + ⟪c' i z.1, q⟫_ℝ) →
          IsLocalMinOn (quadraticModel (f z.1) (f' z.1) z.2)
            (feasibleSet E fun i q ↦ c i z.1 + ⟪c' i z.1, q⟫_ℝ) q → q = p := by
  obtain ⟨U, hU, h⟩ := hKKT.exists_forall_eventually_isNondegenerateSQPStep hLICQ hsc hpos hfg hcg
    hf' hc hc'
  refine ⟨U, hU, fun V hV ↦ (h V hV).mono fun z ⟨p, l, hpU, hplV, hN, huniq⟩ hsym ↦
    ⟨p, l, hpU, hplV, hN, hN.eventually_lt hsym, huniq, fun q hq hqF hqm ↦ ?_⟩⟩
  obtain ⟨m, hm⟩ := exists_isSQPStep_of_isLocalMinOn hsym hqF hqm
  exact (huniq q hq m hm).1

/-- **Active-set identification by the SQP subproblem** (Robinson; [NW, Theorem 18.1][NW]): let
`(x⋆, λ⋆)` be a KKT point of `min f` subject to `c i = 0` (`i ∈ E`), `c i ≥ 0` (`i ∉ E`) in finite
dimension at which LICQ, strict complementarity and the second-order sufficient conditions hold,
for `f`, `c i` twice differentiable near `x⋆` with Hessians continuous at `x⋆`. There is a
neighborhood `U` of `0` such that for all `(x, λ)` near `(x⋆, λ⋆)` the subproblem (18.11) with the
exact Hessian `∇²ₓₓL(x, λ)` has a KKT point `(p, l)` with `p ∈ U`, close to `(0, λ⋆)`, such that
* the active set of the subproblem at `p` is `A(x⋆)`, and `(p, l)` is nondegenerate;
* `p` is a strict local solution of the subproblem;
* `(p, l)` is the only KKT point of the subproblem in `U`, and `p` its only local solution in `U`.

The subproblem may have other local solutions, and even its global solution, outside `U`, with
another active set (`ConvexAnalysis.exists_isMinOn_activeSet_ne`). NW assume in addition that `x⋆`
is a local solution, which the second-order sufficient conditions imply. -/
theorem IsKKTPoint.exists_forall_eventually_sqpSubproblem (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hsosc : ∀ w ∈ criticalCone E c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y) (hHf : ContinuousAt Hf xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hHc : ∀ i, ContinuousAt (Hc i) xs) :
    ∃ U ∈ 𝓝 (0 : H), ∀ V ∈ 𝓝 ((0 : H), lams), ∀ᶠ z : H × (ι → ℝ) in 𝓝 (xs, lams),
      ∃ p l, p ∈ U ∧ (p, l) ∈ V ∧
        IsNondegenerateSQPStep E (f' z.1) (Hf z.1 - ∑ i, z.2 i • Hc i z.1) (fun i ↦ c i z.1)
          (fun i ↦ c' i z.1) (activeSet E c xs) p l ∧
        (∀ᶠ q in 𝓝[feasibleSet E (fun i q ↦ c i z.1 + ⟪c' i z.1, q⟫_ℝ) \ {p}] p,
          quadraticModel (f z.1) (f' z.1) (Hf z.1 - ∑ i, z.2 i • Hc i z.1) p <
            quadraticModel (f z.1) (f' z.1) (Hf z.1 - ∑ i, z.2 i • Hc i z.1) q) ∧
        (∀ q ∈ U, ∀ m, IsSQPStep E (f' z.1) (Hf z.1 - ∑ i, z.2 i • Hc i z.1) (fun i ↦ c i z.1)
          (fun i ↦ c' i z.1) q m → q = p ∧ m = l) ∧
        ∀ q ∈ U, q ∈ feasibleSet E (fun i q ↦ c i z.1 + ⟪c' i z.1, q⟫_ℝ) →
          IsLocalMinOn (quadraticModel (f z.1) (f' z.1) (Hf z.1 - ∑ i, z.2 i • Hc i z.1))
            (feasibleSet E fun i q ↦ c i z.1 + ⟪c' i z.1, q⟫_ℝ) q → q = p := by
  have hB : ContinuousAt (fun z : H × (ι → ℝ) ↦ Hf z.1 - ∑ i, z.2 i • Hc i z.1) (xs, lams) :=
    hHf.fst'.sub (tendsto_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply i).comp continuous_snd).continuousAt (x := (xs, lams))).smul (hHc i).fst')
  obtain ⟨U, hU, h⟩ := hKKT.exists_forall_eventually_sqpSubproblem_of_isSymmetric hLICQ hsc
    (inner_pos_of_criticalCone hsosc hfg hf.self_of_nhds hcg fun i ↦ (hc' i).self_of_nhds)
    hfg.self_of_nhds (fun i _ ↦ (hcg i).self_of_nhds) hf.self_of_nhds.continuousAt
    (fun i ↦ (hcg i).self_of_nhds.differentiableAt.continuousAt)
    fun i ↦ (hc' i).self_of_nhds.continuousAt
  refine ⟨U, hU, fun V hV ↦ ?_⟩
  have hmap : Tendsto (fun z : H × (ι → ℝ) ↦ (z.1, Hf z.1 - ∑ i, z.2 i • Hc i z.1))
      (𝓝 (xs, lams)) (𝓝 (xs, Hf xs - ∑ i, lams i • Hc i xs)) :=
    continuousAt_fst.tendsto.prodMk_nhds hB.tendsto
  have hfst : Tendsto (fun z : H × (ι → ℝ) ↦ z.1) (𝓝 (xs, lams)) (𝓝 xs) :=
    continuousAt_fst.tendsto
  filter_upwards [hmap.eventually (h V hV), hfst.eventually hfg.eventually_nhds, hfst.eventually hf,
    hfst.eventually (eventually_all.2 fun i ↦ (hcg i).eventually_nhds),
    hfst.eventually (eventually_all.2 hc')] with z hz h1 h2 h3 h4
  have s1 : ∀ v w, ⟪Hf z.1 v, w⟫_ℝ = ⟪v, Hf z.1 w⟫_ℝ := isSymmetric_of_hasFDerivAt_gradient h1 h2
  have s2 : ∀ i v w, ⟪Hc i z.1 v, w⟫_ℝ = ⟪v, Hc i z.1 w⟫_ℝ := fun i ↦
    isSymmetric_of_hasFDerivAt_gradient (h3 i) (h4 i)
  have hsym : ((Hf z.1 - ∑ i, z.2 i • Hc i z.1 : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := by
    intro v w
    simp only [ContinuousLinearMap.coe_coe, sub_apply, sum_apply, smul_apply, inner_sub_left,
      inner_sub_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, s1, s2]
  exact hz hsym

end Robinson

/-! ### Local quadratic convergence with inequality constraints -/

section Quadratic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {E A : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {xs : H}
  {lams : ι → ℝ} {Hf : H → H →L[ℝ] H} {Hc : ι → H → H →L[ℝ] H}

omit [InnerProductSpace ℝ H] in
/-- `G y - G x⋆ = O(‖y - x⋆‖)` implies continuity at `x⋆`. -/
private theorem continuousAt_of_isBigO_sub {F : Type*} [NormedAddCommGroup F] {G : H → F}
    (hG : (fun y ↦ G y - G xs) =O[𝓝 xs] fun y ↦ y - xs) : ContinuousAt G xs :=
  tendsto_sub_nhds_zero_iff.1 (hG.trans_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id))

/-- **One step of the SQP method is quadratic**: let `(x⋆, λ⋆)` satisfy `f' x⋆ = ∑ i, λ⋆ i c' i x⋆`,
`c i x⋆ = 0` for `i ∈ A` and `λ⋆ i = 0` for `i ∉ A`, with an invertible KKT matrix of the
constraints in `A`. If the Hessians satisfy `Hf y - Hf x⋆ = O(‖y - x⋆‖)` and likewise `Hc i`, there
is `C` with `‖(x + p, l) - (x⋆, λ⋆)‖ ≤ C ‖(x, λ) - (x⋆, λ⋆)‖²` for all `(x, λ)` near `(x⋆, λ⋆)` and
all nondegenerate steps `(p, l)` of the subproblem at `(x, λ)` with active set `A`. The multipliers
`λ i`, `i ∉ A`, need not vanish; of the constraints `i ∉ A` only the continuity of `Hc i` at `x⋆` is
used. -/
theorem exists_eventually_norm_sqpStep_sub_le [CompleteSpace H] [Fintype A]
    (hstat : f' xs = ∑ i, lams i • c' i xs) (hfeas : ∀ i ∈ A, c i xs = 0)
    (hlams : ∀ i ∉ A, lams i = 0)
    (hK : (kktMatrix (Hf xs - ∑ i, lams i • Hc i xs) fun i : A ↦ c' i xs).IsInvertible)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y)
    (hLf : (fun y ↦ Hf y - Hf xs) =O[𝓝 xs] fun y ↦ y - xs)
    (hcg : ∀ i ∈ A, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i ∈ A, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hLc : ∀ i ∈ A, (fun y ↦ Hc i y - Hc i xs) =O[𝓝 xs] fun y ↦ y - xs)
    (hHc : ∀ i ∉ A, ContinuousAt (Hc i) xs) :
    ∃ C, ∀ᶠ z : H × (ι → ℝ) in 𝓝 (xs, lams), ∀ p l,
      IsNondegenerateSQPStep E (f' z.1) (Hf z.1 - ∑ i, z.2 i • Hc i z.1) (fun i ↦ c i z.1)
        (fun i ↦ c' i z.1) A p l →
      ‖(z.1 + p, l) - (xs, lams)‖ ≤ C * ‖z - (xs, lams)‖ ^ 2 := by
  have hHc' : ∀ i, ContinuousAt (Hc i) xs := fun i ↦ by
    by_cases hi : i ∈ A
    · exact continuousAt_of_isBigO_sub (hLc i hi)
    · exact hHc i hi
  have hfst : Tendsto (fun z : H × (ι → ℝ) ↦ z.1) (𝓝 (xs, lams)) (𝓝 xs) :=
    continuousAt_fst.tendsto
  have hB : ContinuousAt (fun z : H × (ι → ℝ) ↦ Hf z.1 - ∑ i, z.2 i • Hc i z.1) (xs, lams) :=
    (continuousAt_of_isBigO_sub hLf).fst'.sub (tendsto_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply i).comp continuous_snd).continuousAt (x := (xs, lams))).smul
        (hHc' i).fst')
  obtain ⟨C, hC⟩ := exists_eventually_norm_le_of_tendsto hK
    (tendsto_kktMatrix hB.tendsto fun i : A ↦ (hc' i i.2).self_of_nhds.continuousAt.fst'.tendsto)
  -- the orders of the terms of the residual
  have he : (fun z : H × (ι → ℝ) ↦ z.1 - xs) =O[𝓝 (xs, lams)] fun z ↦ z - (xs, lams) :=
    IsBigO.of_bound 1 (.of_forall fun z ↦ by
      rw [one_mul]; exact norm_fst_le (z - (xs, lams)))
  have he2 : (fun z : H × (ι → ℝ) ↦ ‖z.1 - xs‖ ^ 2) =O[𝓝 (xs, lams)]
      fun z ↦ ‖z - (xs, lams)‖ ^ 2 := he.norm_norm.pow 2
  have o1 := ((isBigO_sub_sub_apply_sub hf hLf).comp_tendsto hfst).trans he2
  have o2 : ∀ i, (fun z : H × (ι → ℝ) ↦
      lams i • (c' i z.1 - c' i xs - Hc i z.1 (z.1 - xs)))
      =O[𝓝 (xs, lams)] fun z ↦ ‖z - (xs, lams)‖ ^ 2 := fun i ↦ by
    by_cases hi : i ∈ A
    · exact (((isBigO_sub_sub_apply_sub (hc' i hi) (hLc i hi)).comp_tendsto hfst).trans
        he2).const_smul_left (lams i)
    · simpa only [hlams i hi, zero_smul] using isBigO_zero _ _
  have o3 : ∀ i ∈ A, (fun z : H × (ι → ℝ) ↦ c i z.1 - c i xs - ⟪c' i z.1, z.1 - xs⟫_ℝ)
      =O[𝓝 (xs, lams)] fun z ↦ ‖z - (xs, lams)‖ ^ 2 := fun i hi ↦ by
    have h1 : (fun y ↦ innerSL ℝ (c' i y) - innerSL ℝ (c' i xs)) =O[𝓝 xs] fun y ↦ y - xs := by
      refine IsBigO.trans (IsBigO.of_bound 1 (.of_forall fun y ↦ ?_))
        (hc' i hi).self_of_nhds.isBigO_sub
      rw [← map_sub, innerSL_apply_norm, one_mul]
    have h2 : ∀ᶠ y in 𝓝 xs, HasFDerivAt (c i) (innerSL ℝ (c' i y)) y :=
      (hcg i hi).mono fun y hy ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 hy
    exact ((isBigO_sub_sub_apply_sub h2 h1).comp_tendsto hfst).trans he2
  have o4 : ∀ i, (fun z : H × (ι → ℝ) ↦ (z.2 i - lams i) • Hc i z.1 (z.1 - xs))
      =O[𝓝 (xs, lams)] fun z ↦ ‖z - (xs, lams)‖ ^ 2 := fun i ↦ by
    have h1 : (fun z : H × (ι → ℝ) ↦ z.2 i - lams i) =O[𝓝 (xs, lams)]
        fun z ↦ ‖z - (xs, lams)‖ := IsBigO.of_bound 1 (.of_forall fun z ↦ by
      rw [one_mul, norm_norm]
      exact (norm_le_pi_norm (z.2 - lams) i).trans (norm_snd_le (z - (xs, lams))))
    have h2 : (fun z : H × (ι → ℝ) ↦ Hc i z.1) =O[𝓝 (xs, lams)] fun _ ↦ (1 : ℝ) :=
      ((hHc' i).fst' (y := lams)).tendsto.isBigO_one ℝ
    have h3 : (fun z : H × (ι → ℝ) ↦ Hc i z.1 (z.1 - xs)) =O[𝓝 (xs, lams)]
        fun z ↦ ‖z - (xs, lams)‖ := by
      refine IsBigO.trans (IsBigO.of_bound 1 (.of_forall fun z ↦ ?_))
        ((h2.norm_left.mul he.norm_norm).congr_right fun z ↦ one_mul _)
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact (Hc i z.1).le_opNorm _
    exact (h1.smul h3).congr_right fun z ↦ by rw [smul_eq_mul, sq]
  have o5 : (fun z : H × (ι → ℝ) ↦
      (-(f' z.1 - f' xs - Hf z.1 (z.1 - xs)) +
          ∑ i, lams i • (c' i z.1 - c' i xs - Hc i z.1 (z.1 - xs)) -
          ∑ i, (z.2 i - lams i) • Hc i z.1 (z.1 - xs),
        fun i : A ↦ -(c i z.1 - c i xs - ⟪c' i z.1, z.1 - xs⟫_ℝ))) =O[𝓝 (xs, lams)]
      fun z ↦ ‖z - (xs, lams)‖ ^ 2 :=
    ((o1.neg_left.add (IsBigO.fun_sum fun i _ ↦ o2 i)).sub
      (IsBigO.fun_sum fun i _ ↦ o4 i)).prod_left (isBigO_pi.2 fun i ↦ (o3 i i.2).neg_left)
  obtain ⟨D, hD⟩ := o5.bound
  refine ⟨|C| * D, ?_⟩
  filter_upwards [hC, hD] with z hCz hDz p l hpl
  have hkkt := hpl.toIsSQPStep.kktMatrix_eq (A := A) (fun i hi ↦ hpl.eq_zero_of_mem hi)
    fun i hi ↦ hpl.multiplier_eq_zero hi
  rw [kktMatrix_apply, Prod.mk.injEq] at hkkt
  obtain ⟨hk1, hk2⟩ := hkkt
  have hT : kktMatrix (Hf z.1 - ∑ i, z.2 i • Hc i z.1) (fun i : A ↦ c' i z.1)
      (z.1 + p - xs, fun i : A ↦ l i - lams i) =
      (-(f' z.1 - f' xs - Hf z.1 (z.1 - xs)) +
          ∑ i, lams i • (c' i z.1 - c' i xs - Hc i z.1 (z.1 - xs)) -
          ∑ i, (z.2 i - lams i) • Hc i z.1 (z.1 - xs),
        fun i : A ↦ -(c i z.1 - c i xs - ⟪c' i z.1, z.1 - xs⟫_ℝ)) := by
    rw [kktMatrix_apply]
    refine Prod.ext ?_ ?_
    · have h1 : ∑ i : A, lams i • c' i z.1 = ∑ i, lams i • c' i z.1 :=
        sum_subtype_eq (u := fun i ↦ lams i • c' i z.1) fun i hi ↦ by rw [hlams i hi, zero_smul]
      have h2 : z.1 + p - xs = p + (z.1 - xs) := by abel
      simp only [sub_smul, Finset.sum_sub_distrib, h1, h2, smul_sub, ← hstat]
      rw [sub_eq_iff_eq_add] at hk1
      rw [map_add, hk1]
      simp only [sub_apply, sum_apply, smul_apply]
      abel
    · funext i
      have h3 := congrFun hk2 i
      have h2 : z.1 + p - xs = p + (z.1 - xs) := by abel
      simp only at h3
      simp only [h2, inner_add_right, h3, hfeas i i.2]
      ring
  have h4 := hCz (z.1 + p - xs, fun i : A ↦ l i - lams i)
  rw [hT] at h4
  have h5 : ‖(z.1 + p, l) - (xs, lams)‖ ≤ ‖(z.1 + p - xs, fun i : A ↦ l i - lams i)‖ := by
    rw [Prod.norm_def]
    refine max_le (norm_fst_le (z.1 + p - xs, fun i : A ↦ l i - lams i))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    by_cases hi : i ∈ A
    · exact (norm_le_pi_norm (fun i : A ↦ l i - lams i) ⟨i, hi⟩).trans
        (norm_snd_le (z.1 + p - xs, fun i : A ↦ l i - lams i))
    · simp [hpl.multiplier_eq_zero hi, hlams i hi]
  rw [Real.norm_of_nonneg (by positivity)] at hDz
  calc _ ≤ _ := h5
    _ ≤ _ := h4
    _ ≤ |C| * (D * ‖z - (xs, lams)‖ ^ 2) :=
        mul_le_mul (le_abs_self C) hDz (norm_nonneg _) (abs_nonneg C)
    _ = _ := by ring

variable [ProperSpace H]

/-- **Local quadratic convergence of the SQP method with inequality constraints**
([NW, Section 18.1][NW], Algorithm 18.1 with the subproblem (18.11)): let `(x⋆, λ⋆)` be a KKT point
in finite dimension at which LICQ, strict complementarity and the second-order sufficient
conditions hold, for `f`, `c i` twice differentiable near `x⋆` with `Hf y - Hf x⋆ = O(‖y - x⋆‖)` and
likewise for `Hc i`. There are `ρ, δ > 0` and `C` such that from every `(x₀, λ₀)` within `ρ` of
`(x⋆, λ⋆)` there is a run of the method with steps `‖x (k + 1) - x k‖ ≤ δ`, and every such run,
whose steps and multipliers are KKT points of (18.11) with the exact Hessian and with
`‖x (k + 1) - x k‖ ≤ δ`,
* converges quadratically, `‖(x (k + 1), λ (k + 1)) - (x⋆, λ⋆)‖ ≤ C ‖(x k, λ k) - (x⋆, λ⋆)‖²`;
* identifies the active set in every step: the KKT point of the subproblem is nondegenerate with
  active set `A(x⋆)`, so `λ (k + 1) i = 0` for `i ∉ A(x⋆)`, and the step is the one of the
  equality-constrained method on `A(x⋆)` (`ConvexAnalysis.IsSQPStep.kktMatrix_eq`);
* takes strict local solutions of the subproblems, the only KKT points within `δ` of `0`.

The bound `δ` on the steps selects the solution of (18.11) near `0`; it cannot be dropped, since
(18.11) may have other solutions, from which a run need not return
(`ConvexAnalysis.exists_isMinOn_activeSet_ne`). It comes from an existence proof;
`ConvexAnalysis.IsKKTPoint.sqp_quadratic_of_forall_norm_le` replaces it by the rule to take the KKT
point of (18.11) nearest to `0`. -/
theorem IsKKTPoint.sqp_quadratic_of_strictComplementarity (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hsosc : ∀ w ∈ criticalCone E c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y)
    (hLf : (fun y ↦ Hf y - Hf xs) =O[𝓝 xs] fun y ↦ y - xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hLc : ∀ i, (fun y ↦ Hc i y - Hc i xs) =O[𝓝 xs] fun y ↦ y - xs) :
    ∃ ρ > 0, ∃ δ > 0, ∃ C,
      (∀ z₀ ∈ closedBall (xs, lams) ρ, ∃ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) = z₀ ∧
        ∀ k, ‖x (k + 1) - x k‖ ≤ δ ∧
          IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
            (fun i ↦ c' i (x k)) (x (k + 1) - x k) (lam (k + 1))) ∧
      ∀ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) ∈ closedBall (xs, lams) ρ →
        (∀ k, ‖x (k + 1) - x k‖ ≤ δ ∧
          IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
            (fun i ↦ c' i (x k)) (x (k + 1) - x k) (lam (k + 1))) →
        Tendsto (fun k ↦ (x k, lam k)) atTop (𝓝 (xs, lams)) ∧
          ∀ k, ‖(x (k + 1), lam (k + 1)) - (xs, lams)‖ ≤ C * ‖(x k, lam k) - (xs, lams)‖ ^ 2 ∧
            IsNondegenerateSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k))
              (fun i ↦ c i (x k)) (fun i ↦ c' i (x k)) (activeSet E c xs) (x (k + 1) - x k)
              (lam (k + 1)) ∧
            (∀ᶠ q in 𝓝[feasibleSet E (fun i q ↦ c i (x k) + ⟪c' i (x k), q⟫_ℝ) \
                {x (k + 1) - x k}] (x (k + 1) - x k),
              quadraticModel (f (x k)) (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k))
                  (x (k + 1) - x k) <
                quadraticModel (f (x k)) (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) q) ∧
            ∀ q, ‖q‖ ≤ δ → ∀ m,
              IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
                (fun i ↦ c' i (x k)) q m → q = x (k + 1) - x k ∧ m = lam (k + 1) := by
  classical
  have hpos := inner_pos_of_criticalCone hsosc hfg hf.self_of_nhds hcg
    fun i ↦ (hc' i).self_of_nhds
  have hN := hKKT.isNondegenerateSQPStep hLICQ hsc hpos hfg.self_of_nhds
    fun i _ ↦ (hcg i).self_of_nhds
  obtain ⟨U, hU, hR⟩ := hKKT.exists_forall_eventually_sqpSubproblem hLICQ hsc hsosc hfg hf
    (continuousAt_of_isBigO_sub hLf) hcg hc' fun i ↦ continuousAt_of_isBigO_sub (hLc i)
  obtain ⟨C, hC⟩ := exists_eventually_norm_sqpStep_sub_le (E := E) (A := activeSet E c xs)
    (by simpa using hN.stationary) (fun i hi ↦ by simpa using hN.eq_zero_of_mem hi)
    (fun i hi ↦ hN.multiplier_eq_zero hi)
    (isInvertible_kktMatrix hN.linearIndependent
      fun w hw ↦ hpos w fun i hi ↦ hw ⟨i, hi⟩) hf hLf (fun i _ ↦ hcg i)
    (fun i _ ↦ hc' i) (fun i _ ↦ hLc i) fun i _ ↦ continuousAt_of_isBigO_sub (hLc i)
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have hV : closedBall (0 : H) δ ×ˢ (univ : Set (ι → ℝ)) ∈ 𝓝 ((0 : H), lams) :=
    prod_mem_nhds (closedBall_mem_nhds 0 hδ) univ_mem
  obtain ⟨ε, hε, hεR⟩ := Metric.eventually_nhds_iff.1 ((hR _ hV).and hC)
  set ρ := min (ε / 2) (1 / (2 * (|C| + 1)))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hρC : |C| * ρ ≤ 1 / 2 := by
    calc |C| * ρ ≤ |C| * (1 / (2 * (|C| + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg C]
  have hhalf : ∀ z w : H × (ι → ℝ), z ∈ closedBall (xs, lams) ρ →
      ‖w - (xs, lams)‖ ≤ C * ‖z - (xs, lams)‖ ^ 2 →
      ‖w - (xs, lams)‖ ≤ 1 / 2 * ‖z - (xs, lams)‖ := fun z w hz hw ↦ by
    have h1 : ‖z - (xs, lams)‖ ≤ ρ := mem_closedBall_iff_norm.1 hz
    have h2 : C * ‖z - (xs, lams)‖ ^ 2 ≤ |C| * ‖z - (xs, lams)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg C), norm_nonneg (z - (xs, lams)),
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 (abs_nonneg C)).trans hρC)
        (norm_nonneg (z - (xs, lams)))]
  have hball : ∀ z w : H × (ι → ℝ), z ∈ closedBall (xs, lams) ρ →
      ‖w - (xs, lams)‖ ≤ C * ‖z - (xs, lams)‖ ^ 2 → w ∈ closedBall (xs, lams) ρ :=
    fun z w hz hw ↦ mem_closedBall_iff_norm.2 (by
      have h1 := hhalf z w hz hw
      have h2 : ‖z - (xs, lams)‖ ≤ ρ := mem_closedBall_iff_norm.1 hz
      linarith [norm_nonneg (z - (xs, lams))])
  have hz' : ∀ z ∈ closedBall (xs, lams) ρ, dist z (xs, lams) < ε := fun z hz ↦
    (mem_closedBall.1 hz).trans_lt hρε
  refine ⟨ρ, hρ, δ, hδ, C, fun z₀ hz₀ ↦ ?_, fun x lam h0 hrun ↦ ?_⟩
  · -- existence of runs
    have hex : ∀ z : closedBall (xs, lams) ρ, ∃ w : closedBall (xs, lams) ρ,
        ‖w.1.1 - z.1.1‖ ≤ δ ∧ IsSQPStep E (f' z.1.1) (Hf z.1.1 - ∑ i, z.1.2 i • Hc i z.1.1)
          (fun i ↦ c i z.1.1) (fun i ↦ c' i z.1.1) (w.1.1 - z.1.1) w.1.2 := fun ⟨z, hz⟩ ↦ by
      obtain ⟨⟨p, l, -, hpV, hpl, -⟩, hCz⟩ := hεR (hz' z hz)
      refine ⟨⟨(z.1 + p, l), hball z _ hz (hCz p l hpl)⟩, ?_, ?_⟩
      · simpa using hpV.1
      · simpa using hpl.toIsSQPStep
    choose nxt hnxt using hex
    let w : ℕ → closedBall (xs, lams) ρ := fun k ↦ Nat.rec ⟨z₀, hz₀⟩ (fun _ z ↦ nxt z) k
    exact ⟨fun k ↦ (w k).1.1, fun k ↦ (w k).1.2, rfl, fun k ↦ hnxt (w k)⟩
  · -- every run
    have hstep : ∀ k, (x k, lam k) ∈ closedBall (xs, lams) ρ →
        ‖(x (k + 1), lam (k + 1)) - (xs, lams)‖ ≤ C * ‖(x k, lam k) - (xs, lams)‖ ^ 2 ∧
          IsNondegenerateSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k))
            (fun i ↦ c i (x k)) (fun i ↦ c' i (x k)) (activeSet E c xs) (x (k + 1) - x k)
            (lam (k + 1)) ∧
          (∀ᶠ q in 𝓝[feasibleSet E (fun i q ↦ c i (x k) + ⟪c' i (x k), q⟫_ℝ) \
              {x (k + 1) - x k}] (x (k + 1) - x k),
            quadraticModel (f (x k)) (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k))
                (x (k + 1) - x k) <
              quadraticModel (f (x k)) (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) q) ∧
          ∀ q, ‖q‖ ≤ δ → ∀ m,
            IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
              (fun i ↦ c' i (x k)) q m → q = x (k + 1) - x k ∧ m = lam (k + 1) := fun k hk ↦ by
      obtain ⟨⟨p, l, -, -, hpl, hlt, huniq, -⟩, hCz⟩ := hεR (hz' _ hk)
      have hmem : ∀ q : H, ‖q‖ ≤ δ → q ∈ U := fun q hq ↦ hδU (by simpa using hq)
      obtain ⟨h1, h2⟩ := huniq _ (hmem _ (hrun k).1) _ (hrun k).2
      have h3 := hCz p l hpl
      subst h2
      rw [← h1] at hpl hlt h3
      refine ⟨by simpa using h3, hpl, hlt, fun q hq m hm ↦ ?_⟩
      obtain ⟨h4, h5⟩ := huniq q (hmem q hq) m hm
      exact ⟨h4.trans h1.symm, h5⟩
    have hmem : ∀ k, (x k, lam k) ∈ closedBall (xs, lams) ρ := fun k ↦ by
      induction k with
      | zero => exact h0
      | succ k ih => exact hball _ _ ih (hstep k ih).1
    refine ⟨?_, fun k ↦ hstep k (hmem k)⟩
    have hgeo : ∀ k, ‖(x k, lam k) - (xs, lams)‖ ≤ (1 / 2) ^ k * ‖(x 0, lam 0) - (xs, lams)‖ :=
      fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have := hhalf _ _ (hmem k) (hstep k (hmem k)).1
          rw [pow_succ]
          linarith
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k ↦ norm_nonneg _) hgeo ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ‖(x 0, lam 0) - (xs, lams)‖

/-- **Local quadratic convergence of the SQP method, with Hessians**: the main part of
`ConvexAnalysis.IsKKTPoint.sqp_quadratic_of_strictComplementarity`, where the second-order
sufficient condition is `⟪(Hf x⋆ - ∑ i, λ⋆ i • Hc i x⋆) w, w⟫ > 0` for every nonzero `w` in the
critical cone, as in `ConvexAnalysis.IsKKTPoint.eventually_lt_of_hasGradientAt`, in place of a
condition on `fderiv ℝ (fderiv ℝ L) x⋆`. From every `(x₀, λ₀)` within `ρ` of `(x⋆, λ⋆)` there is a
run with steps of length at most `δ`, and every such run converges quadratically to `(x⋆, λ⋆)`. The
other theorem also says that the active set is the one of `x⋆` in every step, and that the steps are
the only KKT points of the subproblems within `δ` of `0`. -/
theorem IsKKTPoint.sqp_quadratic_of_hasGradientAt (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hpos : ∀ w ∈ criticalCone E c xs lams, w ≠ 0 →
      0 < ⟪(Hf xs - ∑ i, lams i • Hc i xs) w, w⟫_ℝ)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y)
    (hLf : (fun y ↦ Hf y - Hf xs) =O[𝓝 xs] fun y ↦ y - xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hLc : ∀ i, (fun y ↦ Hc i y - Hc i xs) =O[𝓝 xs] fun y ↦ y - xs) :
    ∃ ρ > 0, ∃ δ > 0, ∃ C,
      (∀ z₀ ∈ closedBall (xs, lams) ρ, ∃ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) = z₀ ∧
        ∀ k, ‖x (k + 1) - x k‖ ≤ δ ∧
          IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
            (fun i ↦ c' i (x k)) (x (k + 1) - x k) (lam (k + 1))) ∧
      ∀ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) ∈ closedBall (xs, lams) ρ →
        (∀ k, ‖x (k + 1) - x k‖ ≤ δ ∧
          IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
            (fun i ↦ c' i (x k)) (x (k + 1) - x k) (lam (k + 1))) →
        Tendsto (fun k ↦ (x k, lam k)) atTop (𝓝 (xs, lams)) ∧
          ∀ k, ‖(x (k + 1), lam (k + 1)) - (xs, lams)‖ ≤ C * ‖(x k, lam k) - (xs, lams)‖ ^ 2 := by
  obtain ⟨ρ, hρ, δ, hδ, C, hex, h⟩ := hKKT.sqp_quadratic_of_strictComplementarity hLICQ hsc
    (fun w hw hw0 ↦ by
      rw [fderiv_fderiv_nlpLagrangian_apply_eq hfg hcg hf.self_of_nhds
        fun i ↦ (hc' i).self_of_nhds]
      exact hpos w hw hw0) hfg hf hLf hcg hc' hLc
  exact ⟨ρ, hρ, δ, hδ, C, hex, fun x lam h0 hstep ↦
    ⟨(h x lam h0 hstep).1, fun k ↦ ((h x lam h0 hstep).2 k).1⟩⟩

/-- **Local quadratic convergence for the steps nearest to `0`**: under the hypotheses of
`ConvexAnalysis.IsKKTPoint.sqp_quadratic_of_strictComplementarity`, if each step
`x (k + 1) - x k` is a KKT point of the subproblem (18.11) of smallest norm, the bound on the steps
holds automatically near `(x⋆, λ⋆)`: such runs exist from every `(x₀, λ₀)` near `(x⋆, λ⋆)`, and each
of them converges quadratically and has the active set `A(x⋆)` in every step. This rule needs no
unknown constant. -/
theorem IsKKTPoint.sqp_quadratic_of_forall_norm_le (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hsosc : ∀ w ∈ criticalCone E c xs lams, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f c lams)) xs w w)
    (hfg : ∀ᶠ y in 𝓝 xs, HasGradientAt f (f' y) y)
    (hf : ∀ᶠ y in 𝓝 xs, HasFDerivAt f' (Hf y) y)
    (hLf : (fun y ↦ Hf y - Hf xs) =O[𝓝 xs] fun y ↦ y - xs)
    (hcg : ∀ i, ∀ᶠ y in 𝓝 xs, HasGradientAt (c i) (c' i y) y)
    (hc' : ∀ i, ∀ᶠ y in 𝓝 xs, HasFDerivAt (c' i) (Hc i y) y)
    (hLc : ∀ i, (fun y ↦ Hc i y - Hc i xs) =O[𝓝 xs] fun y ↦ y - xs) :
    ∃ ρ > 0, ∃ C,
      (∀ z₀ ∈ closedBall (xs, lams) ρ, ∃ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) = z₀ ∧
        ∀ k, IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
            (fun i ↦ c' i (x k)) (x (k + 1) - x k) (lam (k + 1)) ∧
          ∀ q m, IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
            (fun i ↦ c' i (x k)) q m → ‖x (k + 1) - x k‖ ≤ ‖q‖) ∧
      ∀ (x : ℕ → H) (lam : ℕ → ι → ℝ), (x 0, lam 0) ∈ closedBall (xs, lams) ρ →
        (∀ k, IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
            (fun i ↦ c' i (x k)) (x (k + 1) - x k) (lam (k + 1)) ∧
          ∀ q m, IsSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k)) (fun i ↦ c i (x k))
            (fun i ↦ c' i (x k)) q m → ‖x (k + 1) - x k‖ ≤ ‖q‖) →
        Tendsto (fun k ↦ (x k, lam k)) atTop (𝓝 (xs, lams)) ∧
          ∀ k, ‖(x (k + 1), lam (k + 1)) - (xs, lams)‖ ≤ C * ‖(x k, lam k) - (xs, lams)‖ ^ 2 ∧
            IsNondegenerateSQPStep E (f' (x k)) (Hf (x k) - ∑ i, lam k i • Hc i (x k))
              (fun i ↦ c i (x k)) (fun i ↦ c' i (x k)) (activeSet E c xs) (x (k + 1) - x k)
              (lam (k + 1)) := by
  obtain ⟨ρ, hρ, δ, -, C, hex, h⟩ := hKKT.sqp_quadratic_of_strictComplementarity hLICQ hsc hsosc hfg
    hf hLf hcg hc' hLc
  set ρ' := min ρ (1 / (|C| + 1))
  have hρ' : 0 < ρ' := lt_min hρ (by positivity)
  have hsub : closedBall (xs, lams) ρ' ⊆ closedBall (xs, lams) ρ :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hCρ : |C| * ρ' ≤ 1 := by
    have h1 := min_le_right ρ (1 / (|C| + 1))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨ρ', hρ', C, fun z₀ hz₀ ↦ ?_, fun x lam h0 hrun ↦ ?_⟩
  · obtain ⟨x, lam, h0, hstep⟩ := hex z₀ (hsub hz₀)
    obtain ⟨-, h1⟩ := h x lam (h0 ▸ hsub hz₀) hstep
    refine ⟨x, lam, h0, fun k ↦ ⟨(hstep k).2, fun q m hq ↦ ?_⟩⟩
    rcases le_or_gt ‖q‖ δ with hqδ | hqδ
    · rw [((h1 k).2.2.2 q hqδ m hq).1]
    · exact (hstep k).1.trans hqδ.le
  · -- by comparison with the run from `(x k, λ k)` with steps at most `δ`
    have key : ∀ k, (x k, lam k) ∈ closedBall (xs, lams) ρ' → ‖x (k + 1) - x k‖ ≤ δ ∧
        (x (k + 1), lam (k + 1)) ∈ closedBall (xs, lams) ρ' := fun k hk ↦ by
      obtain ⟨y, ν, hy0, hy⟩ := hex _ (hsub hk)
      obtain ⟨-, h1⟩ := h y ν (hy0 ▸ hsub hk) hy
      obtain ⟨h2, h3⟩ := Prod.mk.inj hy0
      have hy1 := (hy 0).2
      have hle := (hrun k).2 (y 1 - y 0) (ν 1) (by rw [← h2, ← h3]; exact hy1)
      have hδ := hle.trans (hy 0).1
      obtain ⟨h4, h5⟩ := (h1 0).2.2.2 (x (k + 1) - x k) hδ (lam (k + 1))
        (by rw [h2, h3]; exact (hrun k).1)
      have h6 : x (k + 1) = y (0 + 1) := by rwa [h2, sub_left_inj] at h4
      refine ⟨hδ, ?_⟩
      have h7 := (h1 0).1
      rw [← h6, ← h5, h2, h3] at h7
      rw [mem_closedBall_iff_norm] at hk ⊢
      calc _ ≤ _ := h7
        _ ≤ |C| * ρ' * ρ' := by
            rw [mul_assoc, ← sq]
            exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) hk 2)
              (by positivity) (abs_nonneg C)
        _ ≤ 1 * ρ' := mul_le_mul_of_nonneg_right hCρ hρ'.le
        _ = ρ' := one_mul _
    have hmem : ∀ k, (x k, lam k) ∈ closedBall (xs, lams) ρ' := fun k ↦ by
      induction k with
      | zero => exact h0
      | succ k ih => exact (key k ih).2
    obtain ⟨h1, h2⟩ := h x lam (hsub h0) fun k ↦ ⟨(key k (hmem k)).1, (hrun k).1⟩
    exact ⟨h1, fun k ↦ ⟨(h2 k).1, (h2 k).2.1⟩⟩

end Quadratic

/-! ### Identification along convergent sequences -/

section Identification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]
  {E : Set ι} {f : H → ℝ} {f' : H → H} {c : ι → H → ℝ} {c' : ι → H → H} {xs : H}
  {lams : ι → ℝ} {α : Type*} {l : Filter α} {x p : α → H} {lam : α → ι → ℝ}
  {B : α → H →L[ℝ] H}

/-- **Inactive constraints stay inactive in the subproblem**: if `x k → x⋆` with `x⋆` feasible, the
steps `p k` tend to `0` and the constraints inactive at `x⋆` are continuous there, with gradients
`c' i` continuous at `x⋆`, then the active set of the linearized constraints at `p k` is eventually
contained in `A(x⋆)`. Nothing is assumed on how the steps are computed. -/
theorem eventually_activeSet_linearized_subset (hx : Tendsto x l (𝓝 xs)) (hp : Tendsto p l (𝓝 0))
    (hfeas : xs ∈ feasibleSet E c) (hc : ∀ i ∉ activeSet E c xs, ContinuousAt (c i) xs)
    (hc' : ∀ i ∉ activeSet E c xs, ContinuousAt (c' i) xs) :
    ∀ᶠ k in l, activeSet E (fun i q ↦ c i (x k) + ⟪c' i (x k), q⟫_ℝ) (p k) ⊆
      activeSet E c xs := by
  have h : ∀ᶠ k in l, ∀ i ∉ activeSet E c xs, 0 < c i (x k) + ⟪c' i (x k), p k⟫_ℝ := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : i ∈ activeSet E c xs
    · exact .of_forall fun _ h' ↦ absurd hi h'
    have h1 : Tendsto (fun k ↦ c i (x k) + ⟪c' i (x k), p k⟫_ℝ) l (𝓝 (c i xs + ⟪c' i xs, 0⟫_ℝ)) :=
      ((hc i hi).tendsto.comp hx).add (((hc' i hi).tendsto.comp hx).inner hp)
    rw [inner_zero_right, add_zero] at h1
    have h2 : 0 < c i xs := lt_of_le_of_ne (hfeas.2 i fun h' ↦ hi (Or.inl h'))
      fun h' ↦ hi (Or.inr h'.symm)
    exact (h1.eventually (lt_mem_nhds h2)).mono fun _ h' _ ↦ h'
  filter_upwards [h] with k hk i hi
  by_contra hiA
  exact hi.elim (fun h' ↦ hiA (Or.inl h')) (hk i hiA).ne'

/-- **Strongly active constraints are active in the subproblem**: if the multipliers `λ k` of the
subproblems [NW, (18.11)][NW] tend to `λ⋆`, every `i ∈ E` and every `i` with `λ⋆ i ≠ 0` is
eventually active at the steps `p k`. -/
theorem eventually_subset_activeSet_linearized (hlam : Tendsto lam l (𝓝 lams))
    (hstep : ∀ᶠ k in l, IsSQPStep E (f' (x k)) (B k) (fun i ↦ c i (x k)) (fun i ↦ c' i (x k))
      (p k) (lam k)) :
    ∀ᶠ k in l, {i | i ∈ E ∨ lams i ≠ 0} ⊆
      activeSet E (fun i q ↦ c i (x k) + ⟪c' i (x k), q⟫_ℝ) (p k) := by
  have h : ∀ᶠ k in l, ∀ i, lams i ≠ 0 → lam k i ≠ 0 := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : lams i = 0
    · exact .of_forall fun _ h' ↦ absurd hi h'
    exact ((tendsto_pi_nhds.1 hlam i).eventually_ne hi).mono fun _ h' _ ↦ h'
  filter_upwards [h, hstep] with k hk hs i hi
  exact hi.elim Or.inl fun h' ↦ Or.inr ((mul_eq_zero.1 (hs.complementary i)).resolve_left (hk i h'))

/-- **Identification of the active set by convergence**: if `x k → x⋆` and `λ k → λ⋆`, where
`(p k, λ k)` are KKT points of the subproblems (18.11) with arbitrary Hessians `B k` and `p k → 0`,
and strict complementarity holds at the feasible point `x⋆`, then the active set of the subproblem
is `A(x⋆)` for all large `k`. No constraint qualification or second-order condition is needed.
Without strict complementarity only the inclusions
`ConvexAnalysis.eventually_subset_activeSet_linearized` and
`ConvexAnalysis.eventually_activeSet_linearized_subset` hold
(`ConvexAnalysis.exists_sqpRun_activeSet_eq_empty`). -/
theorem eventually_activeSet_linearized_eq (hx : Tendsto x l (𝓝 xs)) (hp : Tendsto p l (𝓝 0))
    (hlam : Tendsto lam l (𝓝 lams)) (hfeas : xs ∈ feasibleSet E c)
    (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hc : ∀ i ∉ activeSet E c xs, ContinuousAt (c i) xs)
    (hc' : ∀ i ∉ activeSet E c xs, ContinuousAt (c' i) xs)
    (hstep : ∀ᶠ k in l, IsSQPStep E (f' (x k)) (B k) (fun i ↦ c i (x k)) (fun i ↦ c' i (x k))
      (p k) (lam k)) :
    ∀ᶠ k in l, activeSet E (fun i q ↦ c i (x k) + ⟪c' i (x k), q⟫_ℝ) (p k) =
      activeSet E c xs := by
  filter_upwards [eventually_activeSet_linearized_subset hx hp hfeas hc hc',
    eventually_subset_activeSet_linearized hlam hstep] with k h1 h2
  refine h1.antisymm fun i hi ↦ h2 ?_
  by_cases hiE : i ∈ E
  · exact Or.inl hiE
  · exact Or.inr (hsc i hiE (hi.resolve_left hiE)).ne'

/-- **Under LICQ the multipliers of the subproblems converge**: let `(x⋆, λ⋆)` be a KKT point with
LICQ, let `x k → x⋆`, and let `(p k, λ k)` be KKT points of the subproblems (18.11) with `p k → 0`
and `B k (p k) → 0` (for example bounded `B k`). Then `λ k → λ⋆`. The inactive constraints, `f'` and
all `c' i` are assumed to be continuous at `x⋆`. -/
theorem IsKKTPoint.tendsto_multiplier_of_isSQPStep [CompleteSpace H]
    (hKKT : IsKKTPoint E f c xs lams) (hLICQ : LICQAt E c xs) (hfg : HasGradientAt f (f' xs) xs)
    (hcg : ∀ i ∈ activeSet E c xs, HasGradientAt (c i) (c' i xs) xs)
    (hf' : ContinuousAt f' xs) (hc : ∀ i ∉ activeSet E c xs, ContinuousAt (c i) xs)
    (hc' : ∀ i, ContinuousAt (c' i) xs) (hx : Tendsto x l (𝓝 xs)) (hp : Tendsto p l (𝓝 0))
    (hB : Tendsto (fun k ↦ B k (p k)) l (𝓝 0))
    (hstep : ∀ᶠ k in l, IsSQPStep E (f' (x k)) (B k) (fun i ↦ c i (x k)) (fun i ↦ c' i (x k))
      (p k) (lam k)) : Tendsto lam l (𝓝 lams) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hLI : LinearIndependent ℝ fun i : activeSet E c xs ↦ c' i xs := by
    have : (fun i : activeSet E c xs ↦ c' i xs) = fun i : activeSet E c xs ↦ gradient (c i) xs :=
      funext fun i ↦ (hcg i i.2).gradient.symm
    rw [this]
    exact hLICQ
  obtain ⟨m, hm, hsum, hm0⟩ := exists_tendsto_of_tendsto_sub_sum_smul
    (S := activeSet E c xs) (u := fun k ↦ f' (x k)) (a := fun k i ↦ c' i (x k)) (ν := lam)
    (hf'.tendsto.comp hx) (fun i _ ↦ (hc' i).tendsto.comp hx) hLI
    (fun i hi ↦ by
      filter_upwards [hstep, eventually_activeSet_linearized_subset hx hp hKKT.mem_feasibleSet hc
        fun i _ ↦ hc' i] with k hs hk
      exact (mul_eq_zero.1 (hs.complementary i)).resolve_right fun h' ↦ hi (hk (Or.inr h')))
    (by
      have h1 := hB.neg
      rw [neg_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hstep] with k hs
      rw [← hs.stationary]
      abel)
  have hKm : IsKKTPoint E f c xs m := by
    refine ⟨hKKT.mem_feasibleSet, ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
    · rw [hfg.gradient, hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ activeSet E c xs
      · rw [(hcg i hi).gradient]
      · rw [hm0 i hi, zero_smul, zero_smul]
    · exact ge_of_tendsto (tendsto_pi_nhds.1 hm i)
        (hstep.mono fun k hs ↦ hs.multiplier_nonneg i hi)
    · by_cases hi : i ∈ activeSet E c xs
      · rw [(mem_activeSet_iff_of_mem_feasibleSet hKKT.mem_feasibleSet).1 hi, mul_zero]
      · rw [hm0 i hi, zero_mul]
  rwa [hLICQ.eq_of_isKKTPoint hKm hKKT] at hm

/-- **Superlinear convergence of quasi-Newton SQP methods with inequality constraints**, for
convergent multipliers: let `(x⋆, λ⋆)` be a KKT point in finite dimension with LICQ and strict
complementarity, at which `∇ₓL(·, λ⋆)` has the derivative `HL`, positive definite on the null space
of the active gradients. If a sequence `(x k, λ k) → (x⋆, λ⋆)` has KKT points
`(x (k + 1) - x k, λ (k + 1))` of the subproblems (18.11) with Hessians `B k` as steps and
multipliers, then `x k` converges superlinearly iff the projected Dennis–Moré condition
[NW, (18.63)][NW] holds for the constraints in `A(x⋆)`. The inactive constraints and all constraint
gradients are assumed to be continuous at `x⋆`; nothing else is assumed on the `B k`. This is
[NW, Theorem 18.5][NW] after the active set has settled. -/
theorem IsKKTPoint.sqp_isLittleO_sub_iff_nullSpaceProj_activeSet_of_tendsto [ProperSpace H]
    {HL : H →L[ℝ] H} {x : ℕ → H} {lam : ℕ → ι → ℝ}
    {B : ℕ → H →L[ℝ] H} (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hpos : ∀ w, (∀ i ∈ activeSet E c xs, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪HL w, w⟫_ℝ)
    (hfg : HasGradientAt f (f' xs) xs)
    (hcg : ∀ i ∈ activeSet E c xs, HasGradientAt (c i) (c' i xs) xs)
    (hL : HasFDerivAt (fun y ↦ f' y - ∑ i, lams i • c' i y) HL xs)
    (hc : ∀ i ∉ activeSet E c xs, ContinuousAt (c i) xs)
    (hc' : ∀ i, ContinuousAt (c' i) xs) (hx : Tendsto x atTop (𝓝 xs))
    (hlams : Tendsto lam atTop (𝓝 lams))
    (hstep : ∀ᶠ k in atTop, IsSQPStep E (f' (x k)) (B k) (fun i ↦ c i (x k))
      (fun i ↦ c' i (x k)) (x (k + 1) - x k) (lam (k + 1))) :
    ((fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs) ↔
      (fun k ↦ nullSpaceProj (fun i : activeSet E c xs ↦ c' i (x k))
        ((B k - HL) (x (k + 1) - x k))) =o[atTop] fun k ↦ x (k + 1) - x k := by
  have := Fintype.ofFinite (activeSet E c xs)
  have hN := hKKT.isNondegenerateSQPStep hLICQ hsc hpos hfg hcg
  have hp : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    have h1 := (hx.comp (tendsto_add_atTop_nat 1)).sub hx
    rwa [sub_self] at h1
  have hlam := hlams.comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN'⟩ := eventually_atTop.1 (hstep.and (eventually_activeSet_linearized_eq hx hp hlam
    hKKT.mem_feasibleSet hsc hc (fun i _ ↦ hc' i) hstep))
  have hact : ∀ k, N ≤ k → kktMatrix (B k) (fun i : activeSet E c xs ↦ c' i (x k))
      (x (k + 1) - x k, fun i : activeSet E c xs ↦ lam (k + 1) i) =
        (-f' (x k), fun i : activeSet E c xs ↦ -c i (x k)) := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := hN' k hk
    refine h1.kktMatrix_eq (A := activeSet E c xs) (fun i hi ↦ ?_) fun i hi ↦ ?_
    · rw [← h2] at hi
      exact hi.elim (h1.eq_zero i) id
    · rw [← h2] at hi
      exact (mul_eq_zero.1 (h1.complementary i)).resolve_right fun h' ↦ hi (Or.inr h')
  have hsumA : ∀ y, ∑ i : activeSet E c xs, lams i • c' i y = ∑ i, lams i • c' i y := fun y ↦
    sum_subtype_eq (u := fun i ↦ lams i • c' i y) fun i hi ↦ by
      rw [hN.multiplier_eq_zero hi, zero_smul]
  have key := sqp_isLittleO_sub_iff_nullSpaceProj (ι := activeSet E c xs) (f' := f')
    (c := fun i ↦ c i) (c' := fun i ↦ c' i) (HL := HL) (xs := xs) (lams := fun i ↦ lams i)
    (x := fun k ↦ x (k + N)) (lam := fun k i ↦ lam (k + N) i) (B := fun k ↦ B (k + N))
    (by simpa only [hsumA] using hL)
    (fun i ↦ hasGradientAt_iff_hasFDerivAt_innerSL.1 (hcg i i.2))
    (fun i ↦ hc' i) (by rw [hsumA]; simpa using hN.stationary)
    (fun i ↦ (mem_activeSet_iff_of_mem_feasibleSet hKKT.mem_feasibleSet).1 i.2)
    (hx.comp (tendsto_add_atTop_nat N))
    (fun k ↦ by
      have := hact (k + N) (Nat.le_add_left N k)
      rwa [show k + N + 1 = k + 1 + N by ring] at this)
    (isInvertible_kktMatrix hN.linearIndependent fun w hw ↦ hpos w fun i hi ↦ hw ⟨i, hi⟩)
  have hshift : ∀ {u v : ℕ → H}, (u =o[atTop] v) ↔
      (fun k ↦ u (k + N)) =o[atTop] fun k ↦ v (k + N) := fun {u v} ↦ by
    conv_lhs => rw [← map_add_atTop_eq_nat N]
    exact isLittleO_map
  rw [hshift, hshift (u := fun k ↦ nullSpaceProj _ _)]
  simp only [show ∀ k, k + N + 1 = k + 1 + N from fun k ↦ by ring]
  exact key

/-- **Superlinear convergence of quasi-Newton SQP methods with inequality constraints**, without
an assumption on the multipliers: as
`ConvexAnalysis.IsKKTPoint.sqp_isLittleO_sub_iff_nullSpaceProj_activeSet_of_tendsto`, for iterates
`x k → x⋆` with `B k (x (k + 1) - x k) → 0`, for example bounded `B k`. This hypothesis is an
addition to those of [NW, Theorem 18.5][NW], where the constraints are equations; it serves to
obtain `λ k → λ⋆` (`ConvexAnalysis.IsKKTPoint.tendsto_multiplier_of_isSQPStep`), on which the
identification of the active set rests. -/
theorem IsKKTPoint.sqp_isLittleO_sub_iff_nullSpaceProj_activeSet [ProperSpace H]
    {HL : H →L[ℝ] H} {x : ℕ → H} {lam : ℕ → ι → ℝ}
    {B : ℕ → H →L[ℝ] H} (hKKT : IsKKTPoint E f c xs lams)
    (hLICQ : LICQAt E c xs) (hsc : ∀ i ∉ E, c i xs = 0 → 0 < lams i)
    (hpos : ∀ w, (∀ i ∈ activeSet E c xs, ⟪c' i xs, w⟫_ℝ = 0) → w ≠ 0 → 0 < ⟪HL w, w⟫_ℝ)
    (hfg : HasGradientAt f (f' xs) xs)
    (hcg : ∀ i ∈ activeSet E c xs, HasGradientAt (c i) (c' i xs) xs)
    (hL : HasFDerivAt (fun y ↦ f' y - ∑ i, lams i • c' i y) HL xs)
    (hc : ∀ i ∉ activeSet E c xs, ContinuousAt (c i) xs)
    (hc' : ∀ i, ContinuousAt (c' i) xs) (hx : Tendsto x atTop (𝓝 xs))
    (hB : Tendsto (fun k ↦ B k (x (k + 1) - x k)) atTop (𝓝 0))
    (hstep : ∀ᶠ k in atTop, IsSQPStep E (f' (x k)) (B k) (fun i ↦ c i (x k))
      (fun i ↦ c' i (x k)) (x (k + 1) - x k) (lam (k + 1))) :
    ((fun k ↦ x (k + 1) - xs) =o[atTop] fun k ↦ x k - xs) ↔
      (fun k ↦ nullSpaceProj (fun i : activeSet E c xs ↦ c' i (x k))
        ((B k - HL) (x (k + 1) - x k))) =o[atTop] fun k ↦ x (k + 1) - x k := by
  have hp : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    have h1 := (hx.comp (tendsto_add_atTop_nat 1)).sub hx
    rwa [sub_self] at h1
  have hf' : ContinuousAt f' xs := by
    simpa only [sub_add_cancel] using hL.continuousAt.fun_add
      (tendsto_finsetSum Finset.univ fun i _ ↦ (hc' i).tendsto.const_smul (lams i))
  exact hKKT.sqp_isLittleO_sub_iff_nullSpaceProj_activeSet_of_tendsto hLICQ hsc hpos hfg hcg hL hc
    hc' hx ((tendsto_add_atTop_iff_nat 1).1
      (hKKT.tendsto_multiplier_of_isSQPStep hLICQ hfg hcg hf' hc hc' hx hp hB hstep)) hstep

end Identification

/-! ### Examples -/

section Examples

/-- **Identification can fail without strict complementarity**: for `min x² / 2 + x³ / 3` subject to
`x ≥ 0` on `ℝ` (one inequality constraint, active at the solution `0` with multiplier `0`), LICQ and
the second-order sufficient conditions hold at the KKT point `(0, 0)`. The SQP method with the
exact Hessian started at `x 0 = 1` takes the unique KKT points of its subproblems, and `x k → 0`,
`λ k → 0`, but the constraint is inactive in every subproblem. As the iterates come arbitrarily
close to the solution, this also shows that [NW, Theorem 18.1][NW] needs strict complementarity. -/
theorem exists_sqpRun_activeSet_eq_empty :
    ∃ (f f' : ℝ → ℝ) (Hf : ℝ → ℝ →L[ℝ] ℝ) (x : ℕ → ℝ) (lam : ℕ → Unit → ℝ),
      (∀ y, HasGradientAt f (f' y) y) ∧ (∀ y, HasFDerivAt f' (Hf y) y) ∧ Continuous Hf ∧
      IsKKTPoint ∅ f (fun (_ : Unit) y ↦ y) 0 0 ∧ LICQAt ∅ (fun (_ : Unit) (y : ℝ) ↦ y) 0 ∧
      (∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ (nlpLagrangian f (fun (_ : Unit) y ↦ y) 0)) 0 w w) ∧
      activeSet ∅ (fun (_ : Unit) (y : ℝ) ↦ y) 0 = univ ∧
      x 0 = 1 ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto lam atTop (𝓝 0) ∧
      ∀ k, IsSQPStep ∅ (f' (x k)) (Hf (x k)) (fun _ ↦ x k) (fun _ ↦ 1) (x (k + 1) - x k)
          (lam (k + 1)) ∧
        (∀ q m, IsSQPStep ∅ (f' (x k)) (Hf (x k)) (fun _ ↦ x k) (fun _ ↦ 1) q m →
          q = x (k + 1) - x k ∧ m = lam (k + 1)) ∧
        activeSet ∅ (fun (_ : Unit) q ↦ x k + ⟪(1 : ℝ), q⟫_ℝ) (x (k + 1) - x k) = ∅ := by
  set f : ℝ → ℝ := fun y ↦ y ^ 2 / 2 + y ^ 3 / 3
  set f' : ℝ → ℝ := fun y ↦ y + y ^ 2
  set Hf : ℝ → ℝ →L[ℝ] ℝ := fun y ↦ (1 + 2 * y) • ContinuousLinearMap.id ℝ ℝ
  set x : ℕ → ℝ := fun k ↦ Nat.rec 1 (fun _ y ↦ y ^ 2 / (1 + 2 * y)) k
  have hxs : ∀ k, x (k + 1) = x k ^ 2 / (1 + 2 * x k) := fun k ↦ rfl
  have hx0 : ∀ k, 0 < x k := fun k ↦ by
    induction k with
    | zero => exact one_pos
    | succ k ih => rw [hxs]; positivity
  have hfg : ∀ y, HasGradientAt f (f' y) y := fun y ↦ by
    have h1 : HasDerivAt f (2 * y / 2 + 3 * y ^ 2 / 3) y := by
      simpa using ((hasDerivAt_pow 2 y).div_const 2).fun_add ((hasDerivAt_pow 3 y).div_const 3)
    convert h1.hasGradientAt using 1
    simp only [f', conj_trivial]
    ring
  have hf' : ∀ y, HasFDerivAt f' (Hf y) y := fun y ↦ by
    have h1 : HasDerivAt f' (1 + 2 * y) y := by
      simpa using (hasDerivAt_id' y).fun_add (hasDerivAt_pow 2 y)
    convert h1.hasFDerivAt using 1
    ext
    simp [Hf]
  have hcg : ∀ y : ℝ, HasGradientAt (fun y : ℝ ↦ y) 1 y := fun y ↦ (hasDerivAt_id y).hasGradientAt
  have hsolve : ∀ y > 0, ∀ q (m : Unit → ℝ), IsSQPStep ∅ (f' y) (Hf y) (fun _ ↦ y) (fun _ ↦ 1) q m ↔
      q = y ^ 2 / (1 + 2 * y) - y ∧ m = 0 := fun y hy q m ↦ by
    have hy1 : (0 : ℝ) < 1 + 2 * y := by positivity
    constructor
    · intro h
      have h1 : y + y ^ 2 + (1 + 2 * y) * q = m () := by simpa [f', Hf] using h.stationary
      have h2 : m () * (y + q) = 0 := by simpa using h.complementary ()
      have h3 : 0 ≤ m () := h.multiplier_nonneg () (notMem_empty _)
      have h4 : m () = 0 := (mul_eq_zero.1 h2).resolve_right fun h' ↦ by
        have : q = -y := by linarith
        subst this
        nlinarith [pow_pos hy 2]
      refine ⟨?_, funext fun _ ↦ h4⟩
      rw [h4] at h1
      field_simp
      linarith
    · rintro ⟨rfl, rfl⟩
      have h1 : y + (y ^ 2 / (1 + 2 * y) - y) = y ^ 2 / (1 + 2 * y) := by ring
      refine ⟨fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ ?_, ?_, fun i _ ↦ le_rfl,
        fun i ↦ by simp⟩
      · simp only [RCLike.inner_apply, conj_trivial, mul_one, h1]
        positivity
      · simp only [f', Hf, smul_apply, ContinuousLinearMap.coe_id', id, smul_eq_mul, Pi.zero_apply,
          zero_mul, Finset.sum_const_zero]
        field_simp
        ring
  refine ⟨f, f', Hf, x, fun _ ↦ 0, hfg, hf', ?_, ?_, ?_, fun w hw ↦ ?_, ?_, rfl, ?_,
    tendsto_const_nhds,
    fun k ↦ ⟨(hsolve _ (hx0 k) _ _).2 ⟨by rw [hxs], rfl⟩, fun q m h ↦ ?_, ?_⟩⟩
  · exact (continuous_const.add (continuous_const.mul continuous_id)).smul continuous_const
  · refine ⟨⟨fun i hi ↦ absurd hi (notMem_empty i), fun _ _ ↦ le_rfl⟩, ?_, fun _ _ ↦ le_rfl,
      fun _ ↦ by simp⟩
    rw [(hfg 0).gradient]
    simp [f']
  · have := Fintype.ofFinite (activeSet ∅ (fun (_ : Unit) (y : ℝ) ↦ y) 0)
    refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
    simp only [(hcg 0).gradient, smul_eq_mul, mul_one] at hg
    rwa [Fintype.sum_subsingleton _ i] at hg
  · rw [fderiv_fderiv_nlpLagrangian_apply_eq (Hf := Hf) (Hc := fun _ _ ↦ 0) (.of_forall hfg)
      (fun i ↦ .of_forall hcg) (hf' 0) fun i ↦ hasFDerivAt_const _ _]
    have : 0 < w * w := mul_self_pos.2 hw
    simp only [Hf, smul_zero, Finset.sum_const_zero, sub_zero, mul_zero, add_zero, one_smul,
      ContinuousLinearMap.coe_id', id, RCLike.inner_apply, conj_trivial]
    exact this
  · ext
    simp [activeSet]
  · have hb : ∀ k, x k ≤ (1 / 2) ^ k := fun k ↦ by
      induction k with
      | zero => simp [x]
      | succ k ih =>
        have h1 := hx0 k
        have h2 : x k ^ 2 / (1 + 2 * x k) ≤ 1 / 2 * x k := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have h3 : ((1 : ℝ) / 2) ^ (k + 1) = 1 / 2 * (1 / 2) ^ k := pow_succ' _ _
        rw [hxs, h3]
        exact h2.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    exact squeeze_zero (fun k ↦ (hx0 k).le) hb
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · obtain ⟨h1, h2⟩ := (hsolve _ (hx0 k) q m).1 h
    exact ⟨by rw [h1, hxs], h2⟩
  · refine eq_empty_iff_forall_notMem.2 fun i hi ↦ (hx0 (k + 1)).ne' ?_
    have := hi.resolve_left (notMem_empty i)
    simpa using this

/-- **The subproblem can have a better solution far away, with another active set**: for
`min x - 2 x²` subject to `x ≥ 0`, `1 - x ≥ 0` on `ℝ`, the point `x⋆ = 0` with `λ⋆ = (1, 0)` is a
KKT point with LICQ and strict complementarity, and the second-order sufficient conditions hold (the
critical cone is `{0}`). At `(x⋆, λ⋆)` itself the subproblem (18.11) with the exact Hessian `-4` has
the nondegenerate KKT point `p = 0` with active set `A(x⋆) = {0}`, but its global minimizer is
`p = 1`, a KKT point with active set `{1}` and a smaller value. So [NW, Theorem 18.1][NW] is about
the local solution near `0`. The step `p = 1` leads from `(x⋆, λ⋆)` to `(1, (0, 3))`, where `p = 0`
with the multipliers `(0, 3)` is a KKT point of the subproblem; so the run that takes these steps
stays at `1`, and the bound on the steps in
`ConvexAnalysis.IsKKTPoint.sqp_quadratic_of_strictComplementarity` cannot be dropped. -/
theorem exists_isMinOn_activeSet_ne :
    ∃ (f : ℝ → ℝ) (g : ℝ) (B : ℝ →L[ℝ] ℝ) (c : Fin 2 → ℝ → ℝ) (a : Fin 2 → ℝ) (lams m : Fin 2 → ℝ),
      (∀ y, HasGradientAt f (g + B y) y) ∧ (∀ i y, HasGradientAt (c i) (a i) y) ∧
      IsKKTPoint ∅ f c 0 lams ∧ LICQAt ∅ c 0 ∧ (∀ i, c i 0 = 0 → 0 < lams i) ∧
      criticalCone ∅ c 0 lams = {0} ∧ activeSet ∅ c 0 = {0} ∧
      IsNondegenerateSQPStep ∅ g B (fun i ↦ c i 0) a {0} 0 lams ∧
      IsSQPStep ∅ g B (fun i ↦ c i 0) a 1 m ∧ IsSQPStep ∅ (g + B 1) B (fun i ↦ c i 1) a 0 m ∧
      IsMinOn (quadraticModel (f 0) g B) (feasibleSet ∅ fun i q ↦ c i 0 + ⟪a i, q⟫_ℝ) 1 ∧
      quadraticModel (f 0) g B 1 < quadraticModel (f 0) g B 0 ∧
      activeSet ∅ (fun i q ↦ c i 0 + ⟪a i, q⟫_ℝ) 1 = {1} := by
  set f : ℝ → ℝ := fun y ↦ y - 2 * y ^ 2
  set B : ℝ →L[ℝ] ℝ := (-4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  set c : Fin 2 → ℝ → ℝ := ![fun y ↦ y, fun y ↦ 1 - y]
  set a : Fin 2 → ℝ := ![1, -1]
  have hfg : ∀ y, HasGradientAt f (1 + B y) y := fun y ↦ by
    have h1 : HasDerivAt f (1 - 2 * (2 * y)) y := by
      simpa using (hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 2 y).const_mul 2)
    convert h1.hasGradientAt using 1
    simp [B]
    ring
  have hcg : ∀ i y, HasGradientAt (c i) (a i) y := fun i y ↦ by
    fin_cases i
    · exact (hasDerivAt_id y).hasGradientAt
    · have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub 1
      exact h1.hasGradientAt
  have hact : activeSet ∅ c 0 = {0} := by
    ext i
    fin_cases i <;> simp [activeSet, c]
  have hKKT : IsKKTPoint ∅ f c 0 ![1, 0] := by
    refine ⟨⟨fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ ?_⟩, ?_, fun i _ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [c]
    · simp [(hfg 0).gradient, (hcg _ 0).gradient, a]
    · fin_cases i <;> simp
    · fin_cases i <;> simp [c]
  have hsc : ∀ i, c i 0 = 0 → 0 < (![1, 0] : Fin 2 → ℝ) i := fun i hi ↦ by
    fin_cases i
    · simp
    · simp [c] at hi
  have hLICQ : LICQAt ∅ c 0 := by
    have := Fintype.ofFinite (activeSet ∅ c 0)
    refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
    have h0 : ∀ i : activeSet ∅ c 0, (i : Fin 2) = 0 := fun i ↦ hact.subset i.2
    have : Subsingleton (activeSet ∅ c 0) := ⟨fun i j ↦ Subtype.ext ((h0 i).trans (h0 j).symm)⟩
    rw [Fintype.sum_subsingleton _ i, (hcg _ 0).gradient, h0 i] at hg
    simpa [a] using hg
  have hnull : ∀ w : ℝ, (∀ i ∈ activeSet ∅ c 0, ⟪a i, w⟫_ℝ = 0) → w = 0 := fun w hw ↦ by
    simpa [a] using hw 0 (by rw [hact]; rfl)
  have hN := hKKT.isNondegenerateSQPStep (f' := fun y ↦ 1 + B y) (c' := fun i _ ↦ a i) (HL := B)
    hLICQ (fun i _ ↦ hsc i) (fun w hw hw0 ↦ absurd (hnull w hw) hw0) (hfg 0) fun i _ ↦ hcg i 0
  rw [hact] at hN
  refine ⟨f, 1, B, c, a, ![1, 0], ![0, 3], hfg, hcg, hKKT, hLICQ, hsc, ?_, hact, by simpa using hN,
    ?_, ?_, isMinOn_iff.2 fun q hq ↦ ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 ⟨⟨by simp, by simp⟩, by simp⟩)
    refine hnull w fun i hi ↦ ?_
    rw [← (hcg i 0).gradient]
    have h1 := hi.resolve_left (notMem_empty i)
    exact hw.2 i (notMem_empty i) h1 (hsc i h1)
  · refine ⟨fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ ?_, ?_, fun i _ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [c, a]
    · norm_num [B, a]
    · fin_cases i <;> simp
    · fin_cases i <;> simp [c, a]
  · refine ⟨fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ ?_, ?_, fun i _ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [c, a]
    · norm_num [B, a]
    · fin_cases i <;> simp
    · fin_cases i <;> simp [c, a]
  · have h0 : 0 ≤ q := by simpa [c, a] using hq.2 0 (notMem_empty _)
    have h1 : q ≤ 1 := by simpa [c, a] using hq.2 1 (notMem_empty _)
    simp only [quadraticModel, B, smul_apply, ContinuousLinearMap.coe_id', id, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    nlinarith
  · norm_num [quadraticModel, B]
  · ext i
    fin_cases i <;> simp [activeSet, c, a]

end Examples

end ConvexAnalysis
