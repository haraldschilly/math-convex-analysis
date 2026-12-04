/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.PenaltyMethods
public import ConvexAnalysis.InteriorPointQP

/-!
# Interior-point methods for nonlinear programming

The primal–dual interior-point framework of [NW, Chapter 19][NW] for the nonlinear program
`min f x` subject to `c i x = 0` (`i ∈ E`) and `c i x ≥ 0` (`i ∉ E`) on a real Hilbert space, in
the setting of `ConvexAnalysis.NonlinearProgramming`: the error function (19.10) of the perturbed
KKT system (19.2), the convergence theorem [NW, Theorem 19.1][NW] for iterates obtained by any
means ([NW, Exercise 19.2][NW]) with equality and inequality constraints, under LICQ and under
MFCQ, the primal–dual system (19.6) and the step (19.8) with the fraction-to-the-boundary rule
(19.9), [NW, Algorithm 19.1][NW] as a step relation with Theorem 19.1 for its runs, an example
showing that Theorem 19.1 holds only for the outer iterates, and the failure of the method on
the example of Wächter and Biegler [NW, Example 19.2][NW].

## Main definitions

* `ConvexAnalysis.ipDualResidual f c x λ`, `ConvexAnalysis.ipComplementarity E μ s λ`,
  `ConvexAnalysis.ipPrimalResidual E c x s`: the blocks `∇f - ∑ i, λ i ∇c i`, `s i λ i - μ`
  (`i ∉ E`) and `c i x` (`i ∈ E`), `c i x - s i` (`i ∉ E`) of the perturbed KKT system (19.2).
* `ConvexAnalysis.ipError E f c μ x s λ`: the error function `E(x, s, y, z; μ)` (19.10), the
  maximum of the norms of the three blocks (sup norms on `ι → ℝ`).
* `ConvexAnalysis.IPTriple H ι`: the iterates `(x, s, λ)`.
* `ConvexAnalysis.IsIPDirection E f c W μ v d`: `d` solves the primal–dual system (19.6) with the
  matrix `W` in place of `∇²ₓₓL`; `ConvexAnalysis.lagrangianHessian f c λ x` is NW's `∇²ₓₓL`.
* `ConvexAnalysis.ipStep v d αs αz`, `ConvexAnalysis.IsIPStep E f c W τ μ v w`: the step (19.8)
  and a step with the largest step lengths of the fraction-to-the-boundary rule (19.9).
* `ConvexAnalysis.IPInnerStopTest E f c`, `ConvexAnalysis.IsBasicIPStep E f c B σ τ`: the inner
  stop test `E(x, s, λ; μ) ≤ μ` and one step of Algorithm 19.1 on states `(v, μ)`.

## Main statements

* `ConvexAnalysis.mem_feasibleSet_of_ipError_le`,
  `ConvexAnalysis.isKKTPoint_of_mapClusterPt_of_ipError_le`,
  `ConvexAnalysis.LICQAt.exists_isKKTPoint_of_ipError_le`,
  `ConvexAnalysis.MFCQAt.exists_isKKTPoint_of_ipError_le`,
  `ConvexAnalysis.exists_isKKTPoint_of_mapClusterPt_of_ipError_le`: **[NW, Theorem 19.1][NW]**
  for iterates obtained by any means, with equality constraints ([NW, Exercise 19.2][NW]): if
  `E(x a, s a, λ a; μ a) ≤ ε a` with `s a i, λ a i ≥ 0` (`i ∉ E`), `μ a → 0` and `ε a → 0`, every
  limit point `x̂` of the `x a` is feasible; under LICQ at `x̂` it is a KKT point and the
  multipliers converge; under MFCQ at `x̂` the multipliers stay bounded and `x̂` is a KKT point;
  every cluster point of the multipliers is a KKT multiplier, without a constraint qualification.
* `ConvexAnalysis.IsIPStep.pos`, `ConvexAnalysis.exists_isIPStep`,
  `ConvexAnalysis.IsIPDirection.linearization`, `ConvexAnalysis.neg_div_add_eq_zero_iff`,
  `ConvexAnalysis.ipError_zero_eq_zero_iff`: **the primal–dual step**: `s, z > 0` is invariant,
  the step exists for every direction, the direction satisfies the linearized constraints,
  (19.5b) multiplied by `S` is (19.2b), and `E(·; 0) = 0` characterizes the KKT points
  ([NW, Exercise 19.1 (a), (b)][NW]).
* `ConvexAnalysis.basicIP_pos`, `ConvexAnalysis.basicIP_frequently_innerStopTest`,
  `ConvexAnalysis.basicIP_exists_isKKTPoint`: **Theorem 19.1 for the runs of Algorithm 19.1**,
  for the cluster points of the outer iterates.
* `ConvexAnalysis.exists_basicIP_mapClusterPt_notMem_feasibleSet`: **the inner iterates can have
  an infeasible limit point** when the primal–dual matrix is singular, so Theorem 19.1 ("all limit
  points of `{x_k}`") is false if `k` counts all iterations, as in Algorithm 19.1.
* `ConvexAnalysis.waechterBiegler_lt_neg_one`, `ConvexAnalysis.basicIP_waechterBiegler`:
  **[NW, Example 19.2][NW]**: every run of Algorithm 19.1 from the region `x < 0`,
  `x² - s₁ - 1 ≥ 0` stays at `x < -1`, never becomes feasible and never drives `μ` to `0`; the
  invariance holds for any sequence of steps that satisfy the linearization of the first
  constraint. `ConvexAnalysis.waechterBiegler_feasible_mem_region`: the region (19.54) as written
  contains feasible points.

## Implementation notes

The library's NLP data `(E, f, c)` are kept, so that the conclusions are
`ConvexAnalysis.IsKKTPoint E f c x λ` and `x ∈ ConvexAnalysis.feasibleSet E c`. NW's slack form
(19.1) has slacks `s` for the inequalities and multipliers `y` (equalities) and `z`
(inequalities); here one multiplier vector `λ : ι → ℝ` (as in `ConvexAnalysis.IsKKTPoint`) and
one slack vector `s : ι → ℝ` whose entries for `i ∈ E` are not used (the residuals ignore them,
and the steps (19.8) move them along without effect). This avoids subtypes of `ι` and product
spaces. The error function (19.10) uses "some vector norm"; the maximum of the norms of the
blocks is used here, and the statements do not depend on the choice, since all norms on the
finite-dimensional residual space are equivalent and the hypotheses are of the form
`E ≤ ε → 0`. The Hessian of the Lagrangian is data `W : H →L[ℝ] H` of the direction predicate,
as in `ConvexAnalysis.SQP`; NW's exact Hessian is `ConvexAnalysis.lagrangianHessian`, and
Section 19.3 of [NW] also allows modified Hessians and quasi-Newton approximations. The theorems
assume that the constraints and the gradients of `f` and of the constraints are continuous at the
limit point `x̂` (NW: `f` and `c` continuously differentiable).

*Reading of Theorem 19.1.* In Algorithm 19.1 the index `k` counts the inner iterations too, and
the theorem speaks of "all limit points `x̂` of `{x_k}`". NW's proof uses
`E(x_k, s_k, y_k, z_k; μ_k) ≤ μ_k`, which holds only at the outer iterates, where the inner stop
test is met. Under the natural reading (all iterates) the first claim is false: for
`min 0` subject to `x₀ + x₁² = 0` on `ℝ²` with the exact Hessian (which vanishes, so the
primal–dual matrix is singular and (19.6) has many solutions; Algorithm 19.1 says "Solve (19.6)",
and NW concede in Section 19.3 that the matrix can be singular, which motivates their inertia
correction), the iterates
`(1, 0), (0, 1 - δ), (δ² - 1, 1), (δ² - 1, 1), (1, 0), …` with `δ → 0` form a run with `μ_k → 0`
and LICQ everywhere whose limit point `(1, 0)` is infeasible
(`ConvexAnalysis.exists_basicIP_mapClusterPt_notMem_feasibleSet`). Under the charitable reading
(the outer iterates, or iterates with `E ≤ ε_k → 0`), which the proof and Exercise 19.2 (b)
("the condition `E(x_k, s_k, y_k, z_k) ≤ μ_k`") support, the theorem holds, and the library
states it in this form. Whether a counterexample exists in which every primal–dual
matrix is nonsingular is not settled here.

*MFCQ.* NW assume LICQ; under MFCQ at `x̂` the multipliers stay bounded (normalize an unbounded
subsequence and use that the KKT multipliers of the objective `0` form a bounded cone,
`ConvexAnalysis.MFCQAt.isBounded_setOf_isKKTPoint`), and `x̂` is a KKT point. This is known in
the literature on sequential (approximate-KKT) optimality conditions
([AndreaniHaeserMartinez2011], [AndreaniMartinezSvaiter2010]); MFCQ is equivalent to a nonempty
bounded set of multipliers at a local minimizer [Gauvin1977]. NW's Exercise 19.1 (d) mentions
MFCQ only for the slack reformulation.

*Example 19.2.* NW describe the region (19.54), `x² - s₁ - 1 ≥ 0`, `s₁ ≥ 0`, as "to the left of
the parabola"; as written it also contains the right branch and feasible points such as
`(2, 3, 3/2)`. The invariant region of the argument is (19.54) with `x < 0`
(`ConvexAnalysis.waechterBiegler_feasible_mem_region`); a remark, not a finding. NW's text
refers to "the fraction to the boundary rule (19.8)"; the rule is (19.9). NW's further
claim that the limit points `(-β, 0, 0)` are not stationary for a feasibility measure is not
formalized.

Left out: the trust-region method of Section 19.5 (Algorithm 19.4) and Theorem 19.2 (proved in
NW's reference, not in NW), the superlinear rate of Section 19.8 (no theorem in NW), the linear
algebra (19.12)–(19.17), the inertia correction (19.24), (19.25) and Algorithm B.1, the
barrier-update heuristics (19.19)–(19.22), quasi-Newton variants, filters, the adaptive variant
of Algorithm 19.1 (it only changes the `μ` rule), and the optional items: the nonsingularity of
(19.6) at a solution with LICQ, strict complementarity and the second-order sufficient
conditions, the local central path through the implicit function theorem, and the descent
property of the merit function (19.26). The primal log-barrier method of Section 19.6 is in
`ConvexAnalysis.BarrierMethods`.

Mathlib (master, 2026-12-04) has no interior-point or barrier methods, no central path and no
constraint qualifications; open pull requests found by `gh search prs` for barrier, interior
point, central path, Mangasarian, constraint qualification, KKT, penalty function and log barrier
do not cover the topic. optlib and ReasBook have no interior-point methods for nonlinear programs;
nothing is adapted.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Chapter 19.
* [R. Andreani, G. Haeser, J. M. Martínez, *On sequential optimality conditions for smooth
  constrained optimization*][AndreaniHaeserMartinez2011], Optimization 60 (2011), 627–641.
* [R. Andreani, J. M. Martínez, B. F. Svaiter, *A new sequential optimality condition for
  constrained optimization and algorithmic consequences*][AndreaniMartinezSvaiter2010],
  SIAM J. Optim. 20 (2010), 3533–3554.
* [J. Gauvin, *A necessary and sufficient regularity condition to have bounded multipliers in
  nonconvex programming*][Gauvin1977], Math. Programming 12 (1977), 136–138.

## Tags

interior-point method, primal–dual method, barrier parameter, perturbed KKT conditions,
fraction to the boundary, constraint qualification, Wächter–Biegler example
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section Error

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι]

/-- The **dual residual** `∇f x - ∑ i, λ i ∇c i x = ∇ₓL(x, λ)`, the first block of the perturbed
KKT system [NW, (19.2a)][NW]: `λ i` is the multiplier `y i` of an equality constraint (`i ∈ E`)
or `z i` of an inequality constraint (`i ∉ E`). -/
noncomputable def ipDualResidual (f : H → ℝ) (c : ι → H → ℝ) (x : H) (lam : ι → ℝ) : H :=
  gradient f x - ∑ i, lam i • gradient (c i) x

open Classical in
/-- The **complementarity residual** `s i λ i - μ` of the inequality constraints (`i ∉ E`), the
block `S z - μ e` of [NW, (19.2b)][NW]; it is `0` for `i ∈ E`, where the slack is not used. -/
noncomputable def ipComplementarity (E : Set ι) (μ : ℝ) (s lam : ι → ℝ) : ι → ℝ :=
  fun i ↦ if i ∈ E then 0 else s i * lam i - μ

open Classical in
/-- The **primal residual**: `c i x` for an equality constraint and `c i x - s i` for an
inequality constraint with slack `s i`, the blocks `c_E(x)` and `c_I(x) - s` of
[NW, (19.2c), (19.2d)][NW]. -/
noncomputable def ipPrimalResidual (E : Set ι) (c : ι → H → ℝ) (x : H) (s : ι → ℝ) : ι → ℝ :=
  fun i ↦ if i ∈ E then c i x else c i x - s i

/-- The **error function** `E(x, s, λ; μ)` of [NW, (19.10)][NW]: the largest of the norms of the
dual residual, the complementarity residual and the primal residual. NW allow "some vector norm";
here the residual vectors on `ι → ℝ` carry the sup norm, so the maximum of the norms of NW's
blocks `c_E(x)` and `c_I(x) - s` is the norm of `ConvexAnalysis.ipPrimalResidual`. The
convergence statements of this file do not depend on the choice of the norms. -/
noncomputable def ipError (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) (μ : ℝ) (x : H)
    (s lam : ι → ℝ) : ℝ :=
  max ‖ipDualResidual f c x lam‖ (max ‖ipComplementarity E μ s lam‖ ‖ipPrimalResidual E c x s‖)

variable {E : Set ι} {f : H → ℝ} {c : ι → H → ℝ} {μ : ℝ} {x : H} {s lam : ι → ℝ} {i : ι}

omit [CompleteSpace H] [Fintype ι] in
/-- The complementarity residual of an inequality constraint is `s i λ i - μ`. -/
theorem ipComplementarity_of_notMem (hi : i ∉ E) :
    ipComplementarity E μ s lam i = s i * lam i - μ := by
  simp [ipComplementarity, hi]

omit [CompleteSpace H] [Fintype ι] in
/-- The complementarity residual of an equality constraint is `0`. -/
theorem ipComplementarity_of_mem (hi : i ∈ E) : ipComplementarity E μ s lam i = 0 := by
  simp [ipComplementarity, hi]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] in
/-- The primal residual of an equality constraint is `c i x`. -/
theorem ipPrimalResidual_of_mem (hi : i ∈ E) : ipPrimalResidual E c x s i = c i x := by
  simp [ipPrimalResidual, hi]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] in
/-- The primal residual of an inequality constraint is `c i x - s i`. -/
theorem ipPrimalResidual_of_notMem (hi : i ∉ E) : ipPrimalResidual E c x s i = c i x - s i := by
  simp [ipPrimalResidual, hi]

/-- The error function is nonnegative. -/
theorem ipError_nonneg : 0 ≤ ipError E f c μ x s lam :=
  (norm_nonneg _).trans (le_max_left _ _)

/-- The dual residual is bounded by the error function. -/
theorem norm_ipDualResidual_le : ‖ipDualResidual f c x lam‖ ≤ ipError E f c μ x s lam :=
  le_max_left _ _

/-- Each complementarity residual is bounded by the error function. -/
theorem abs_ipComplementarity_le (i : ι) :
    |ipComplementarity E μ s lam i| ≤ ipError E f c μ x s lam :=
  ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

/-- Each primal residual is bounded by the error function. -/
theorem abs_ipPrimalResidual_le (i : ι) :
    |ipPrimalResidual E c x s i| ≤ ipError E f c μ x s lam :=
  ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end Error

section TheoremOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {E : Set ι} {f : H → ℝ} {c : ι → H → ℝ} {α : Type*} {l : Filter α} {x : α → H}
  {s lam : α → ι → ℝ} {μ ε : α → ℝ} {xhat : H}

/-- If the error functions are bounded by `ε a → 0`, the three residuals tend to `0`. -/
theorem tendsto_residuals_of_ipError_le (hε : Tendsto ε l (𝓝 0))
    (herr : ∀ᶠ a in l, ipError E f c (μ a) (x a) (s a) (lam a) ≤ ε a) :
    Tendsto (fun a ↦ ipDualResidual f c (x a) (lam a)) l (𝓝 0) ∧
      (∀ i, Tendsto (fun a ↦ ipComplementarity E (μ a) (s a) (lam a) i) l (𝓝 0)) ∧
      ∀ i, Tendsto (fun a ↦ ipPrimalResidual E c (x a) (s a) i) l (𝓝 0) := by
  refine ⟨squeeze_zero_norm' (herr.mono fun a h ↦ norm_ipDualResidual_le.trans h) hε,
    fun i ↦ squeeze_zero_norm' (herr.mono fun a h ↦ ?_) hε,
    fun i ↦ squeeze_zero_norm' (herr.mono fun a h ↦ ?_) hε⟩
  · rw [Real.norm_eq_abs]
    exact (abs_ipComplementarity_le (f := f) (c := c) (x := x a) i).trans h
  · rw [Real.norm_eq_abs]
    exact (abs_ipPrimalResidual_le (f := f) (μ := μ a) (lam := lam a) i).trans h

/-- **Limit points are feasible** [NW, Theorem 19.1][NW], first part, for iterates obtained by any
means [NW, Exercise 19.2][NW]: if `s a i ≥ 0` for the inequality constraints, the error function
is at most `ε a → 0` and `x a → x̂` with the constraints continuous at `x̂`, then `x̂` is feasible
and the slacks converge, `s a i → c i x̂` for `i ∉ E`. -/
theorem mem_feasibleSet_of_ipError_le [l.NeBot] (hx : Tendsto x l (𝓝 xhat))
    (hc : ∀ i, ContinuousAt (c i) xhat) (hs : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ s a i)
    (hε : Tendsto ε l (𝓝 0)) (herr : ∀ᶠ a in l, ipError E f c (μ a) (x a) (s a) (lam a) ≤ ε a) :
    xhat ∈ feasibleSet E c ∧ ∀ i ∉ E, Tendsto (fun a ↦ s a i) l (𝓝 (c i xhat)) := by
  obtain ⟨-, -, hP⟩ := tendsto_residuals_of_ipError_le hε herr
  have hcx : ∀ i, Tendsto (fun a ↦ c i (x a)) l (𝓝 (c i xhat)) := fun i ↦ (hc i).tendsto.comp hx
  have hsl : ∀ i ∉ E, Tendsto (fun a ↦ s a i) l (𝓝 (c i xhat)) := fun i hi ↦ by
    have := (hcx i).sub (hP i)
    rw [sub_zero] at this
    exact this.congr fun a ↦ by rw [ipPrimalResidual_of_notMem hi, sub_sub_cancel]
  refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, hsl⟩
  · exact tendsto_nhds_unique (hcx i) ((hP i).congr fun a ↦ ipPrimalResidual_of_mem hi)
  · exact ge_of_tendsto (hsl i hi) (hs.mono fun a ha ↦ ha i hi)

/-- The limit step of [NW, Theorem 19.1][NW]: if along `l` the vectors `g a - ∑ i, ν a i ∇c i (x a)`
tend to `0` with `g a → ĝ`, `ν a → ν̂`, `ν a i ≥ 0` and `s a i ν a i → 0` for `i ∉ E`, where the
slacks `s a i` tend to `c i x̂`, and the equality constraints vanish at `x̂`, then
`ĝ = ∑ i, ν̂ i ∇c i x̂`, `ν̂ i ≥ 0` for `i ∉ E` and `ν̂ i c i x̂ = 0`. The gradients of the
constraints are continuous at `x̂`. -/
theorem kkt_of_tendsto_sub_sum_smul [l.NeBot] {g : α → H} {ghat : H} {ν : α → ι → ℝ}
    {νhat : ι → ℝ} (hx : Tendsto x l (𝓝 xhat)) (hcc : ∀ i, ContinuousAt (gradient (c i)) xhat)
    (hg : Tendsto g l (𝓝 ghat)) (hν : Tendsto ν l (𝓝 νhat))
    (hres : Tendsto (fun a ↦ g a - ∑ i, ν a i • gradient (c i) (x a)) l (𝓝 0))
    (hnn : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ ν a i)
    (hsl : ∀ i ∉ E, Tendsto (fun a ↦ s a i) l (𝓝 (c i xhat)))
    (hcompl : ∀ i ∉ E, Tendsto (fun a ↦ s a i * ν a i) l (𝓝 0)) (hE : ∀ i ∈ E, c i xhat = 0) :
    ghat = ∑ i, νhat i • gradient (c i) xhat ∧ (∀ i ∉ E, 0 ≤ νhat i) ∧
      ∀ i, νhat i * c i xhat = 0 := by
  refine ⟨?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · have : Tendsto (fun a ↦ g a - ∑ i, ν a i • gradient (c i) (x a)) l
        (𝓝 (ghat - ∑ i, νhat i • gradient (c i) xhat)) :=
      hg.sub (tendsto_finsetSum _ fun i _ ↦
        (tendsto_pi_nhds.1 hν i).smul ((hcc i).tendsto.comp hx))
    exact sub_eq_zero.1 (tendsto_nhds_unique this hres)
  · exact ge_of_tendsto (tendsto_pi_nhds.1 hν i) (hnn.mono fun a ha ↦ ha i hi)
  · by_cases hi : i ∈ E
    · rw [hE i hi, mul_zero]
    · rw [mul_comm]
      exact tendsto_nhds_unique ((hsl i hi).mul (tendsto_pi_nhds.1 hν i)) (hcompl i hi)

omit [CompleteSpace H] in
/-- A cluster point of `u` along `l` gives the nontrivial filter `l ⊓ comap u (𝓝 y)`, along which
`u → y`. -/
theorem MapClusterPt.neBot_inf_comap {β : Type*} [TopologicalSpace β] {u : α → β} {y : β}
    (h : MapClusterPt y l u) : (l ⊓ comap u (𝓝 y)).NeBot := by
  rw [Filter.neBot_inf_comap_iff_map, inf_comm]
  exact h

/-- **Cluster points of the multipliers are KKT multipliers** ([NW, Theorem 19.1][NW], second part,
without a constraint qualification): if `s a i, λ a i ≥ 0` for the inequality constraints, the
error functions `E(x a, s a, λ a; μ a)` are at most `ε a → 0`, `μ a → 0` and `x a → x̂`, then every
cluster point `λ̂` of `λ` along `l` is a KKT multiplier at `x̂`. The constraints are continuous at
`x̂`, and the gradients of `f` and of the constraints are continuous at `x̂`. -/
theorem isKKTPoint_of_mapClusterPt_of_ipError_le (hx : Tendsto x l (𝓝 xhat))
    (hc : ∀ i, ContinuousAt (c i) xhat) (hfc : ContinuousAt (gradient f) xhat)
    (hcc : ∀ i, ContinuousAt (gradient (c i)) xhat) (hs : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ s a i)
    (hlam : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ lam a i) (hμ : Tendsto μ l (𝓝 0)) (hε : Tendsto ε l (𝓝 0))
    (herr : ∀ᶠ a in l, ipError E f c (μ a) (x a) (s a) (lam a) ≤ ε a) {lamhat : ι → ℝ}
    (hcl : MapClusterPt lamhat l lam) : IsKKTPoint E f c xhat lamhat := by
  set l' := l ⊓ comap lam (𝓝 lamhat)
  have : l'.NeBot := MapClusterPt.neBot_inf_comap hcl
  have : l.NeBot := this.mono inf_le_left
  have hl' : l' ≤ l := inf_le_left
  obtain ⟨hfeas, hsl⟩ := mem_feasibleSet_of_ipError_le hx hc hs hε herr
  obtain ⟨hD, hC, -⟩ := tendsto_residuals_of_ipError_le hε herr
  obtain ⟨h1, h2, h3⟩ := kkt_of_tendsto_sub_sum_smul (l := l') (s := s) (hx.mono_left hl') hcc
    ((hfc.tendsto.comp hx).mono_left hl') (tendsto_comap.mono_left inf_le_right)
    (hD.mono_left hl') (hlam.filter_mono hl') (fun i hi ↦ (hsl i hi).mono_left hl')
    (fun i hi ↦ by
      have := ((hC i).add hμ).mono_left hl'
      rw [add_zero] at this
      exact this.congr fun a ↦ by rw [ipComplementarity_of_notMem hi, sub_add_cancel])
    hfeas.1
  exact ⟨hfeas, h1, h2, h3⟩

/-- **Bounded multipliers under MFCQ**: under the hypotheses of
`ConvexAnalysis.isKKTPoint_of_mapClusterPt_of_ipError_le` and MFCQ at the limit point `x̂`, the
multipliers `λ a` are eventually bounded along `l`. If not, the normalized multipliers
`λ a / ‖λ a‖` have a cluster point `ν̂` of norm `1` along a filter on which `‖λ a‖ → ∞`, and `ν̂`
is a KKT multiplier for the objective `0`; the KKT multipliers for `0` form a cone, which is bounded
under MFCQ (`ConvexAnalysis.MFCQAt.isBounded_setOf_isKKTPoint`), so `ν̂ = 0`. -/
theorem MFCQAt.exists_eventually_norm_le_of_ipError_le [l.NeBot] (hM : MFCQAt E c xhat)
    (hx : Tendsto x l (𝓝 xhat)) (hc : ∀ i, ContinuousAt (c i) xhat)
    (hfc : ContinuousAt (gradient f) xhat) (hcc : ∀ i, ContinuousAt (gradient (c i)) xhat)
    (hs : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ s a i) (hlam : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ lam a i)
    (hμ : Tendsto μ l (𝓝 0)) (hε : Tendsto ε l (𝓝 0))
    (herr : ∀ᶠ a in l, ipError E f c (μ a) (x a) (s a) (lam a) ≤ ε a) :
    ∃ M, ∀ᶠ a in l, ‖lam a‖ ≤ M := by
  by_contra hcon
  push Not at hcon
  have hfr : ∀ M : ℝ, ∃ᶠ a in l, M < ‖lam a‖ := hcon
  set l₁ := l ⊓ comap (fun a ↦ ‖lam a‖) atTop
  have hl₁ : l₁.NeBot := by
    refine Filter.inf_neBot_iff_frequently_right.2 fun {p} hp ↦ ?_
    obtain ⟨M, -, hM⟩ := (atTop_basis.comap fun a ↦ ‖lam a‖).eventually_iff.1 hp
    exact (hfr M).mono fun a ha ↦ hM (show M ≤ ‖lam a‖ from le_of_lt ha)
  have hnorm : Tendsto (fun a ↦ ‖lam a‖) l₁ atTop := tendsto_comap.mono_left inf_le_right
  have hl₁l : l₁ ≤ l := inf_le_left
  -- the normalized multipliers lie on the unit sphere
  set ν : α → ι → ℝ := fun a ↦ ‖lam a‖⁻¹ • lam a
  have hsph : ∀ᶠ a in l₁, ν a ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    filter_upwards [hnorm.eventually_gt_atTop 0] with a ha
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
  obtain ⟨νhat, hνhat, hcl⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_mapClusterPt
    (tendsto_principal.2 hsph)
  set l₂ := l₁ ⊓ comap ν (𝓝 νhat)
  have hl₂ : l₂.NeBot := MapClusterPt.neBot_inf_comap hcl
  have hl₂l : l₂ ≤ l := inf_le_left.trans hl₁l
  have hinv : Tendsto (fun a ↦ ‖lam a‖⁻¹) l₂ (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hnorm).mono_left inf_le_left
  obtain ⟨hfeas, hsl⟩ := mem_feasibleSet_of_ipError_le hx hc hs hε herr
  obtain ⟨hD, hC, -⟩ := tendsto_residuals_of_ipError_le hε herr
  have hfx : Tendsto (fun a ↦ gradient f (x a)) l (𝓝 (gradient f xhat)) :=
    hfc.tendsto.comp hx
  obtain ⟨h1, h2, h3⟩ := kkt_of_tendsto_sub_sum_smul (l := l₂) (s := s) (ν := ν)
    (g := fun a ↦ ‖lam a‖⁻¹ • gradient f (x a)) (ghat := 0) (hx.mono_left hl₂l) hcc
    (by simpa using hinv.smul (hfx.mono_left hl₂l)) (tendsto_comap.mono_left inf_le_right)
    (by
      have := hinv.smul (hD.mono_left hl₂l)
      rw [zero_smul] at this
      refine this.congr fun a ↦ ?_
      simp only [ipDualResidual, smul_sub, Finset.smul_sum, smul_smul, ν, Pi.smul_apply,
        smul_eq_mul])
    ((hlam.filter_mono hl₂l).mono fun a ha i hi ↦
      mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (ha i hi))
    (fun i hi ↦ (hsl i hi).mono_left hl₂l)
    (fun i hi ↦ by
      have h0 : Tendsto (fun a ↦ s a i * lam a i) l (𝓝 0) := by
        have := (hC i).add hμ
        rw [add_zero] at this
        exact this.congr fun a ↦ by rw [ipComplementarity_of_notMem hi, sub_add_cancel]
      have := hinv.mul (h0.mono_left hl₂l)
      rw [zero_mul] at this
      refine this.congr fun a ↦ ?_
      simp only [ν, Pi.smul_apply, smul_eq_mul]
      ring)
    hfeas.1
  -- `t ν̂` is a KKT multiplier of the objective `0` for every `t ≥ 0`
  have hK : ∀ t : ℝ, 0 ≤ t → IsKKTPoint E (fun _ : H ↦ (0 : ℝ)) c xhat (t • νhat) := by
    intro t ht
    refine ⟨hfeas, ?_, fun i hi ↦ mul_nonneg ht (h2 i hi), fun i ↦ ?_⟩
    · rw [gradient_fun_const]
      simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, ← h1, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, h3 i, mul_zero]
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
    (hM.isBounded_setOf_isKKTPoint (f := fun _ : H ↦ (0 : ℝ)))
  have := hR _ (hK (|R| + 1) (by positivity))
  rw [norm_smul, mem_sphere_zero_iff_norm.1 hνhat, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at this
  linarith [le_abs_self R]

/-- **[NW, Theorem 19.1][NW] under MFCQ**: for iterates obtained by any means with `s a i,
λ a i ≥ 0` for the inequality constraints, error functions `E(x a, s a, λ a; μ a) ≤ ε a`,
`μ a → 0`, `ε a → 0` and `x a → x̂`, where MFCQ holds at `x̂`, the limit `x̂` is feasible, the
multipliers stay bounded, and `x̂` is a KKT point with a multiplier that is a cluster point of
`λ`; every cluster point of `λ` is a KKT multiplier
(`ConvexAnalysis.isKKTPoint_of_mapClusterPt_of_ipError_le`). NW assume LICQ. -/
theorem MFCQAt.exists_isKKTPoint_of_ipError_le [l.NeBot] (hM : MFCQAt E c xhat)
    (hx : Tendsto x l (𝓝 xhat)) (hc : ∀ i, ContinuousAt (c i) xhat)
    (hfc : ContinuousAt (gradient f) xhat) (hcc : ∀ i, ContinuousAt (gradient (c i)) xhat)
    (hs : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ s a i) (hlam : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ lam a i)
    (hμ : Tendsto μ l (𝓝 0)) (hε : Tendsto ε l (𝓝 0))
    (herr : ∀ᶠ a in l, ipError E f c (μ a) (x a) (s a) (lam a) ≤ ε a) :
    (∃ M, ∀ᶠ a in l, ‖lam a‖ ≤ M) ∧
      ∃ lamhat, IsKKTPoint E f c xhat lamhat ∧ MapClusterPt lamhat l lam := by
  obtain ⟨M, hMb⟩ := hM.exists_eventually_norm_le_of_ipError_le hx hc hfc hcc hs hlam hμ hε herr
  obtain ⟨lamhat, -, hcl⟩ := (isCompact_closedBall (0 : ι → ℝ) M).exists_mapClusterPt
    (tendsto_principal.2 (hMb.mono fun a ha ↦ mem_closedBall_zero_iff.2 ha))
  exact ⟨⟨M, hMb⟩, lamhat,
    isKKTPoint_of_mapClusterPt_of_ipError_le hx hc hfc hcc hs hlam hμ hε herr hcl, hcl⟩

/-- **[NW, Theorem 19.1][NW]** for iterates obtained by any means ([NW, Exercise 19.2][NW]), with
equality and inequality constraints: if `s a i, λ a i ≥ 0` for the inequality constraints, the
error functions satisfy `E(x a, s a, λ a; μ a) ≤ ε a` with `μ a → 0`, `ε a → 0`, and `x a → x̂`
with LICQ at `x̂`, then `x̂` is a KKT point and the multipliers converge, `λ a → λ̂`; the slacks
converge to `c i x̂` (`ConvexAnalysis.mem_feasibleSet_of_ipError_le`). The constraints are
continuous at `x̂` and the gradients of `f` and of the constraints are continuous at `x̂`; NW
assume `f` and `c` continuously differentiable. Along a convergent subsequence `x (φ k) → x̂`
take `l = map φ atTop`; `ConvexAnalysis.exists_isKKTPoint_of_mapClusterPt_of_ipError_le` is the
form for cluster points. -/
theorem LICQAt.exists_isKKTPoint_of_ipError_le [l.NeBot] (hL : LICQAt E c xhat)
    (hx : Tendsto x l (𝓝 xhat)) (hc : ∀ i, ContinuousAt (c i) xhat)
    (hfc : ContinuousAt (gradient f) xhat) (hcc : ∀ i, ContinuousAt (gradient (c i)) xhat)
    (hs : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ s a i) (hlam : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ lam a i)
    (hμ : Tendsto μ l (𝓝 0)) (hε : Tendsto ε l (𝓝 0))
    (herr : ∀ᶠ a in l, ipError E f c (μ a) (x a) (s a) (lam a) ≤ ε a) :
    ∃ lamhat, IsKKTPoint E f c xhat lamhat ∧ Tendsto lam l (𝓝 lamhat) := by
  obtain ⟨⟨M, hMb⟩, lamhat, hK, -⟩ :=
    hL.mfcqAt.exists_isKKTPoint_of_ipError_le hx hc hfc hcc hs hlam hμ hε herr
  refine ⟨lamhat, hK, (isCompact_closedBall (0 : ι → ℝ) M).tendsto_nhds_of_unique_mapClusterPt
    (hMb.mono fun a ha ↦ mem_closedBall_zero_iff.2 ha) fun lam' _ hcl ↦ ?_⟩
  exact hL.eq_of_isKKTPoint
    (isKKTPoint_of_mapClusterPt_of_ipError_le hx hc hfc hcc hs hlam hμ hε herr hcl) hK

/-- **[NW, Theorem 19.1][NW] for cluster points**: if `x̂` is a cluster point of `x` along `l`
(for a sequence, `l = atTop`), with `s a i, λ a i ≥ 0` for the inequality constraints and
`E(x a, s a, λ a; μ a) ≤ ε a`, `μ a → 0`, `ε a → 0` along `l`, then `x̂` is feasible; under LICQ
at `x̂` it is a KKT point and the multipliers converge to its multiplier along the iterates that
approach `x̂` (the filter `l ⊓ comap x (𝓝 x̂)`; for `l = atTop`, along every subsequence that
converges to `x̂`); under MFCQ at `x̂` it is a KKT point with a multiplier that is a cluster
point of the multipliers along these iterates. -/
theorem exists_isKKTPoint_of_mapClusterPt_of_ipError_le (hx : MapClusterPt xhat l x)
    (hc : ∀ i, ContinuousAt (c i) xhat) (hfc : ContinuousAt (gradient f) xhat)
    (hcc : ∀ i, ContinuousAt (gradient (c i)) xhat) (hs : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ s a i)
    (hlam : ∀ᶠ a in l, ∀ i ∉ E, 0 ≤ lam a i) (hμ : Tendsto μ l (𝓝 0)) (hε : Tendsto ε l (𝓝 0))
    (herr : ∀ᶠ a in l, ipError E f c (μ a) (x a) (s a) (lam a) ≤ ε a) :
    xhat ∈ feasibleSet E c ∧
      (LICQAt E c xhat → ∃ lamhat, IsKKTPoint E f c xhat lamhat ∧
        Tendsto lam (l ⊓ comap x (𝓝 xhat)) (𝓝 lamhat)) ∧
      (MFCQAt E c xhat → ∃ lamhat, IsKKTPoint E f c xhat lamhat ∧
        MapClusterPt lamhat (l ⊓ comap x (𝓝 xhat)) lam) := by
  have : (l ⊓ comap x (𝓝 xhat)).NeBot := MapClusterPt.neBot_inf_comap hx
  have hle : l ⊓ comap x (𝓝 xhat) ≤ l := inf_le_left
  have hx' : Tendsto x (l ⊓ comap x (𝓝 xhat)) (𝓝 xhat) := tendsto_comap.mono_left inf_le_right
  refine ⟨(mem_feasibleSet_of_ipError_le hx' hc (hs.filter_mono hle) (hε.mono_left hle)
    (herr.filter_mono hle)).1, fun hL ↦ ?_, fun hM ↦ ?_⟩
  · exact hL.exists_isKKTPoint_of_ipError_le hx' hc hfc hcc (hs.filter_mono hle)
      (hlam.filter_mono hle) (hμ.mono_left hle) (hε.mono_left hle) (herr.filter_mono hle)
  · exact (hM.exists_isKKTPoint_of_ipError_le hx' hc hfc hcc (hs.filter_mono hle)
      (hlam.filter_mono hle) (hμ.mono_left hle) (hε.mono_left hle) (herr.filter_mono hle)).2

end TheoremOne

section Algorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {E : Set ι} {f : H → ℝ} {c : ι → H → ℝ}

/-- The iterates `(x, s, λ)` of a primal–dual interior-point method: the primal variable, the
slacks (used for the inequality constraints `i ∉ E`) and the multipliers (`y` for `i ∈ E`, `z` for
`i ∉ E` in [NW, (19.2)][NW]). -/
abbrev IPTriple (H ι : Type*) := H × (ι → ℝ) × (ι → ℝ)

/-- `d = (pₓ, pₛ, p_λ)` solves the **primal–dual system** [NW, (19.6)][NW] at `v = (x, s, λ)` with
barrier parameter `μ` and the matrix `W` in place of the Hessian `∇²ₓₓL` of the Lagrangian:
`W pₓ - ∑ i, p_λ i ∇c i x = -(∇f x - ∑ i, λ i ∇c i x)`, `λ i pₛ i + s i p_λ i = -(s i λ i - μ)` and
`⟪∇c i x, pₓ⟫ - pₛ i = -(c i x - s i)` for `i ∉ E`, and `⟪∇c i x, pₓ⟫ = -c i x` for `i ∈ E`.
The unused slack directions `pₛ i` for `i ∈ E` are `0`, so that the slack vector carries no hidden
state and a nonsingular system (19.6) determines `d` uniquely. NW
use the exact Hessian `ConvexAnalysis.lagrangianHessian`; Section 19.3 of [NW] also allows
quasi-Newton approximations and modified Hessians. -/
structure IsIPDirection (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) (W : H →L[ℝ] H) (μ : ℝ)
    (v d : IPTriple H ι) : Prop where
  /-- The first block row: the linearized stationarity condition. -/
  dual : W d.1 - ∑ i, d.2.2 i • gradient (c i) v.1 = -ipDualResidual f c v.1 v.2.2
  /-- The second block row: the linearized complementarity condition. -/
  compl : ∀ i ∉ E, v.2.2 i * d.2.1 i + v.2.1 i * d.2.2 i = -(v.2.1 i * v.2.2 i - μ)
  /-- The third block row: the linearized equality constraints. -/
  eq : ∀ i ∈ E, ⟪gradient (c i) v.1, d.1⟫_ℝ = -c i v.1
  /-- The fourth block row: the linearized inequality constraints with slacks. -/
  ineq : ∀ i ∉ E, ⟪gradient (c i) v.1, d.1⟫_ℝ - d.2.1 i = -(c i v.1 - v.2.1 i)
  /-- The slacks of the equality constraints, which are not used, do not move. -/
  slack : ∀ i ∈ E, d.2.1 i = 0

/-- The **Hessian of the Lagrangian** `∇²ₓₓL(x, λ)`, the derivative of `∇ₓL(·, λ)` at `x`, the
matrix of the primal–dual system [NW, (19.6)][NW] of Algorithm 19.1. -/
noncomputable def lagrangianHessian (f : H → ℝ) (c : ι → H → ℝ) (lam : ι → ℝ) (x : H) :
    H →L[ℝ] H :=
  fderiv ℝ (gradient (nlpLagrangian f c lam)) x

omit [CompleteSpace H] [Fintype ι] in
/-- The **step** [NW, (19.8)][NW]: `x⁺ = x + αₛ pₓ`, `s⁺ = s + αₛ pₛ`, `λ⁺ = λ + α_z p_λ`. -/
def ipStep (v d : IPTriple H ι) (αs αz : ℝ) : IPTriple H ι :=
  (v.1 + αs • d.1, v.2.1 + αs • d.2.1, v.2.2 + αz • d.2.2)

/-- A **step of the primal–dual interior-point iteration** [NW, (19.6)–(19.9)][NW]: a solution
`d` of the primal–dual system with matrix `W` and the step (19.8) with the largest step lengths
allowed by the fraction-to-the-boundary rule (19.9) for the slacks and the multipliers of the
inequality constraints. -/
def IsIPStep (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) (W : H →L[ℝ] H) (τ μ : ℝ)
    (v w : IPTriple H ι) : Prop :=
  ∃ d, IsIPDirection E f c W μ v d ∧ ∃ αs αz,
    IsGreatest (fractionToBoundarySet τ (fun i : {i // i ∉ E} ↦ v.2.1 i)
      (fun i : {i // i ∉ E} ↦ d.2.1 i)) αs ∧
    IsGreatest (fractionToBoundarySet τ (fun i : {i // i ∉ E} ↦ v.2.2 i)
      (fun i : {i // i ∉ E} ↦ d.2.2 i)) αz ∧
    w = ipStep v d αs αz

/-- The **inner stop test** `E(x, s, λ; μ) ≤ μ` of [NW, Algorithm 19.1][NW] at a state
`(v, μ)`. -/
def IPInnerStopTest (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) (p : IPTriple H ι × ℝ) : Prop :=
  ipError E f c p.2 p.1.1 p.1.2.1 p.1.2.2 ≤ p.2

/-- One step of **[NW, Algorithm 19.1][NW]** on states `(v, μ)`: if the inner stop test holds,
the barrier parameter is decreased to some `μ⁺ ∈ (0, σ μ)` and `v` is kept; otherwise a step of
the primal–dual iteration is taken with `μ` fixed, with the matrix `B v` (NW:
`B v = ∇²ₓₓL(x, λ)`, `ConvexAnalysis.lagrangianHessian`). A run indexes the inner steps as NW's
`k` does, but NW's `k` does not advance at the update of `μ`, while a run repeats the iterate
`v` there with the new `μ`. The set of limit points of the iterates is the same. -/
def IsBasicIPStep (E : Set ι) (f : H → ℝ) (c : ι → H → ℝ) (B : IPTriple H ι → H →L[ℝ] H)
    (σ τ : ℝ) (p q : IPTriple H ι × ℝ) : Prop :=
  (IPInnerStopTest E f c p ∧ q.1 = p.1 ∧ 0 < q.2 ∧ q.2 < σ * p.2) ∨
    (¬ IPInnerStopTest E f c p ∧ q.2 = p.2 ∧ IsIPStep E f c (B p.1) τ p.2 p.1 q.1)

variable {W : H →L[ℝ] H} {τ μ : ℝ} {v d w : IPTriple H ι}

/-- **The fraction-to-the-boundary rule keeps `s` and `z` positive** [NW, (19.9)][NW]: for
`τ < 1`, a step from a triple with `s i, λ i > 0` for `i ∉ E` has the same property. -/
theorem IsIPStep.pos (h : IsIPStep E f c W τ μ v w) (hτ : τ < 1) (hs : ∀ i ∉ E, 0 < v.2.1 i)
    (hz : ∀ i ∉ E, 0 < v.2.2 i) : (∀ i ∉ E, 0 < w.2.1 i) ∧ ∀ i ∉ E, 0 < w.2.2 i := by
  obtain ⟨d, -, αs, αz, hαs, hαz, rfl⟩ := h
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simpa [ipStep] using pos_of_mem_fractionToBoundarySet hτ (fun j : {j // j ∉ E} ↦ hs j j.2)
      hαs.1 ⟨i, hi⟩
  · simpa [ipStep] using pos_of_mem_fractionToBoundarySet hτ (fun j : {j // j ∉ E} ↦ hz j j.2)
      hαz.1 ⟨i, hi⟩

/-- **The step exists** for every solution of the primal–dual system: for `τ > 0` and `s i,
λ i > 0` for `i ∉ E`, the largest step lengths of the fraction-to-the-boundary rule exist
(`ConvexAnalysis.exists_isGreatest_fractionToBoundarySet`). -/
theorem exists_isIPStep (hd : IsIPDirection E f c W μ v d) (hτ : 0 < τ)
    (hs : ∀ i ∉ E, 0 < v.2.1 i) (hz : ∀ i ∉ E, 0 < v.2.2 i) : ∃ w, IsIPStep E f c W τ μ v w := by
  classical
  obtain ⟨αs, hαs⟩ := exists_isGreatest_fractionToBoundarySet hτ
    (fun j : {j // j ∉ E} ↦ hs j j.2) fun j : {j // j ∉ E} ↦ d.2.1 j
  obtain ⟨αz, hαz⟩ := exists_isGreatest_fractionToBoundarySet hτ
    (fun j : {j // j ∉ E} ↦ hz j j.2) fun j : {j // j ∉ E} ↦ d.2.2 j
  exact ⟨_, d, hd, αs, αz, hαs, hαz, rfl⟩

/-- **The direction satisfies the linearized conditions**: along `v + α d`, the linearizations of
the constraints are reduced by the factor `1 - α`,
`c i x + α ⟪∇c i x, pₓ⟫ - (s i + α pₛ i) = (1 - α) (c i x - s i)` for `i ∉ E` and
`c i x + α ⟪∇c i x, pₓ⟫ = (1 - α) c i x` for `i ∈ E`, and the linearization of `s i λ i` at a full
step is `μ`. -/
theorem IsIPDirection.linearization (hd : IsIPDirection E f c W μ v d) (α : ℝ) :
    (∀ i ∈ E, c i v.1 + α * ⟪gradient (c i) v.1, d.1⟫_ℝ = (1 - α) * c i v.1) ∧
      (∀ i ∉ E, c i v.1 + α * ⟪gradient (c i) v.1, d.1⟫_ℝ - (v.2.1 i + α * d.2.1 i) =
        (1 - α) * (c i v.1 - v.2.1 i)) ∧
      ∀ i ∉ E, v.2.1 i * v.2.2 i + (v.2.2 i * d.2.1 i + v.2.1 i * d.2.2 i) = μ := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hd.eq i hi]; ring
  · have := hd.ineq i hi
    linear_combination α * this
  · rw [hd.compl i hi]; ring

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] in
/-- **The barrier and the perturbed KKT conditions** [NW, Section 19.1][NW]: for positive slacks,
the condition (19.5b) `-μ / s i + λ i = 0` of the barrier problem (19.4), multiplied by `s i`, is
the condition (19.2b) `s i λ i - μ = 0`. -/
theorem neg_div_add_eq_zero_iff {s lam : ι → ℝ} (hs : ∀ i ∉ E, 0 < s i) :
    (∀ i ∉ E, -μ / s i + lam i = 0) ↔ ∀ i, ipComplementarity E μ s lam i = 0 := by
  refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
  · by_cases hi : i ∈ E
    · exact ipComplementarity_of_mem hi
    · rw [ipComplementarity_of_notMem hi]
      have := h i hi
      field_simp [(hs i hi).ne'] at this
      linarith
  · have := h i
    rw [ipComplementarity_of_notMem hi] at this
    field_simp [(hs i hi).ne']
    linarith

/-- **The error at `μ = 0` vanishes exactly at the KKT points** ([NW, Exercise 19.1 (a), (b)][NW],
without product spaces): `E(x, s, λ; 0) = 0` with `s i, λ i ≥ 0` for `i ∉ E` iff `(x, λ)` is a KKT
point of the nonlinear program (19.59) and the slacks are `s i = c i x` for `i ∉ E`. So the
multipliers `z` of the slack equations `c_I(x) - s = 0` in (19.1) are the multipliers of the
inequalities `c_I(x) ≥ 0`. -/
theorem ipError_zero_eq_zero_iff {x : H} {s lam : ι → ℝ} :
    (ipError E f c 0 x s lam = 0 ∧ (∀ i ∉ E, 0 ≤ s i) ∧ ∀ i ∉ E, 0 ≤ lam i) ↔
      IsKKTPoint E f c x lam ∧ ∀ i ∉ E, s i = c i x := by
  have hE : ipError E f c 0 x s lam = 0 ↔ ipDualResidual f c x lam = 0 ∧
      ipComplementarity E 0 s lam = 0 ∧ ipPrimalResidual E c x s = 0 := by
    simp only [ipError]
    constructor
    · intro h
      have h0 : ∀ y : ℝ, 0 ≤ y → y ≤ 0 → y = 0 := fun y h1 h2 ↦ le_antisymm h2 h1
      refine ⟨norm_eq_zero.1 (h0 _ (norm_nonneg _) ((le_max_left _ _).trans h.le)),
        norm_eq_zero.1 (h0 _ (norm_nonneg _)
          (((le_max_left _ _).trans (le_max_right _ _)).trans h.le)),
        norm_eq_zero.1 (h0 _ (norm_nonneg _)
          (((le_max_right _ _).trans (le_max_right _ _)).trans h.le))⟩
    · rintro ⟨h1, h2, h3⟩
      simp [h1, h2, h3]
  rw [hE]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hs, hl⟩
    have hsc : ∀ i ∉ E, s i = c i x := fun i hi ↦ by
      have := congrFun h3 i
      rw [ipPrimalResidual_of_notMem hi, Pi.zero_apply] at this
      linarith
    refine ⟨⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, sub_eq_zero.1 h1, hl, fun i ↦ ?_⟩, hsc⟩
    · simpa [ipPrimalResidual_of_mem hi] using congrFun h3 i
    · rw [← hsc i hi]; exact hs i hi
    · by_cases hi : i ∈ E
      · have := congrFun h3 i
        rw [ipPrimalResidual_of_mem hi, Pi.zero_apply] at this
        rw [this, mul_zero]
      · have := congrFun h2 i
        rw [ipComplementarity_of_notMem hi, Pi.zero_apply, sub_zero, hsc i hi] at this
        rw [mul_comm, this]
  · rintro ⟨hK, hsc⟩
    refine ⟨⟨sub_eq_zero.2 hK.gradient_eq, funext fun i ↦ ?_, funext fun i ↦ ?_⟩,
      fun i hi ↦ hsc i hi ▸ hK.mem_feasibleSet.2 i hi, hK.nonneg⟩
    · by_cases hi : i ∈ E
      · exact ipComplementarity_of_mem hi
      · rw [ipComplementarity_of_notMem hi, hsc i hi, mul_comm, sub_zero, hK.complementary i,
          Pi.zero_apply]
    · by_cases hi : i ∈ E
      · rw [ipPrimalResidual_of_mem hi, hK.mem_feasibleSet.1 i hi, Pi.zero_apply]
      · rw [ipPrimalResidual_of_notMem hi, hsc i hi, sub_self, Pi.zero_apply]

variable {B : IPTriple H ι → H →L[ℝ] H} {σ : ℝ} {p : ℕ → IPTriple H ι × ℝ}

/-- Along a run of [NW, Algorithm 19.1][NW] with `τ < 1` started at `s i, λ i > 0` (`i ∉ E`) and
`μ > 0`, the slacks and multipliers of the inequality constraints and the barrier parameters stay
positive. -/
theorem basicIP_pos (hrun : ∀ k, IsBasicIPStep E f c B σ τ (p k) (p (k + 1))) (hτ : τ < 1)
    (hs : ∀ i ∉ E, 0 < (p 0).1.2.1 i) (hz : ∀ i ∉ E, 0 < (p 0).1.2.2 i) (hμ : 0 < (p 0).2)
    (k : ℕ) : (∀ i ∉ E, 0 < (p k).1.2.1 i) ∧ (∀ i ∉ E, 0 < (p k).1.2.2 i) ∧ 0 < (p k).2 := by
  induction k with
  | zero => exact ⟨hs, hz, hμ⟩
  | succ k ih =>
    rcases hrun k with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2⟩
    · rw [h1]; exact ⟨ih.1, ih.2.1, h2⟩
    · obtain ⟨h3, h4⟩ := h2.pos hτ ih.1 ih.2.1
      exact ⟨h3, h4, h1 ▸ ih.2.2⟩

/-- **Infinitely many outer iterations**: along a run of [NW, Algorithm 19.1][NW] with positive
barrier parameters `μ k → 0`, the inner stop test holds infinitely often (`μ` changes only at the
outer iterations), as NW's parenthesis in Theorem 19.1 says. -/
theorem basicIP_frequently_innerStopTest (hrun : ∀ k, IsBasicIPStep E f c B σ τ (p k) (p (k + 1)))
    (hpos : ∀ k, 0 < (p k).2) (hμ : Tendsto (fun k ↦ (p k).2) atTop (𝓝 0)) :
    ∃ᶠ k in atTop, IPInnerStopTest E f c (p k) := by
  by_contra h
  rw [Filter.not_frequently, eventually_atTop] at h
  obtain ⟨K, hK⟩ := h
  have hconst : ∀ n, (p (K + n)).2 = (p K).2 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases hrun (K + n) with ⟨h1, -⟩ | ⟨-, h2, -⟩
      · exact absurd h1 (hK _ (Nat.le_add_right K n))
      · rw [← Nat.add_assoc, h2, ih]
  have h0 : Tendsto (fun n ↦ (p (K + n)).2) atTop (𝓝 0) :=
    hμ.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.add_le_add_left h K)
      fun n ↦ ⟨n, Nat.le_add_left n K⟩)
  simp only [hconst] at h0
  exact (hpos K).ne' (tendsto_nhds_unique tendsto_const_nhds h0)

/-- **[NW, Theorem 19.1][NW] for the runs of Algorithm 19.1**, for any matrices `B v` in the
primal–dual system (NW: the exact Hessian `ConvexAnalysis.lagrangianHessian`), any `σ` and
`τ < 1`, started at `s i, λ i > 0` (`i ∉ E`) and `μ > 0`, with barrier parameters `μ k → 0`: the
outer iterates (the iterates at which the inner stop test `E(x k, s k, λ k; μ k) ≤ μ k` holds)
come infinitely often (`ConvexAnalysis.basicIP_frequently_innerStopTest`), every cluster point
`x̂` of the primal outer iterates is feasible, a KKT point under LICQ at `x̂` with converging
multipliers (along the outer iterates near `x̂`), and a KKT point under MFCQ at `x̂`. The
constraints and the gradients of `f` and of the constraints are continuous at `x̂`.

NW's index `k` also counts the inner iterations, and NW state the theorem for "all limit points
`x̂` of `{x_k}`"; their proof uses `E(x k, s k, y k, z k; μ k) ≤ μ k`, which holds at the outer
iterates only. For all iterates the first claim is false
(`ConvexAnalysis.exists_basicIP_mapClusterPt_notMem_feasibleSet`). -/
theorem basicIP_exists_isKKTPoint (hrun : ∀ k, IsBasicIPStep E f c B σ τ (p k) (p (k + 1)))
    (hτ : τ < 1) (hs : ∀ i ∉ E, 0 < (p 0).1.2.1 i) (hz : ∀ i ∉ E, 0 < (p 0).1.2.2 i)
    (hμ0 : 0 < (p 0).2) (hμ : Tendsto (fun k ↦ (p k).2) atTop (𝓝 0)) {xhat : H}
    (hx : MapClusterPt xhat (atTop ⊓ 𝓟 {k | IPInnerStopTest E f c (p k)}) fun k ↦ (p k).1.1)
    (hc : ∀ i, ContinuousAt (c i) xhat) (hfc : ContinuousAt (gradient f) xhat)
    (hcc : ∀ i, ContinuousAt (gradient (c i)) xhat) :
    xhat ∈ feasibleSet E c ∧
      (LICQAt E c xhat → ∃ lamhat, IsKKTPoint E f c xhat lamhat ∧
        Tendsto (fun k ↦ (p k).1.2.2) (atTop ⊓ 𝓟 {k | IPInnerStopTest E f c (p k)} ⊓
          comap (fun k ↦ (p k).1.1) (𝓝 xhat)) (𝓝 lamhat)) ∧
      (MFCQAt E c xhat → ∃ lamhat, IsKKTPoint E f c xhat lamhat ∧
        MapClusterPt lamhat (atTop ⊓ 𝓟 {k | IPInnerStopTest E f c (p k)} ⊓
          comap (fun k ↦ (p k).1.1) (𝓝 xhat)) fun k ↦ (p k).1.2.2) := by
  have hpos := basicIP_pos hrun hτ hs hz hμ0
  have hle : atTop ⊓ 𝓟 {k | IPInnerStopTest E f c (p k)} ≤ atTop := inf_le_left
  exact exists_isKKTPoint_of_mapClusterPt_of_ipError_le (μ := fun k ↦ (p k).2)
    (ε := fun k ↦ (p k).2) hx hc hfc hcc (.of_forall fun k i hi ↦ ((hpos k).1 i hi).le)
    (.of_forall fun k i hi ↦ ((hpos k).2.1 i hi).le) (hμ.mono_left hle) (hμ.mono_left hle)
    (mem_inf_of_right (mem_principal_self _))

end Algorithm

section InnerIterates

/-- The equality constraint `c x = x₀ + x₁² = 0` on `ℝ²` of the example in which inner iterates of
[NW, Algorithm 19.1][NW] have an infeasible limit point
(`ConvexAnalysis.exists_basicIP_mapClusterPt_notMem_feasibleSet`). -/
noncomputable def innerIterC : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 + x 1 ^ 2

/-- The gradient of `x₀ + x₁²` is `(1, 2 x₁)`. -/
theorem gradient_innerIterC (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (innerIterC ()) x = !₂[(1 : ℝ), 2 * x 1] := by
  have h : HasFDerivAt (innerIterC ())
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).pow 2
    convert (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.add h1 using 1
    · funext z
      simp [innerIterC]
    · simp [nsmul_eq_mul]
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  convert h using 1
  ext z
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The Hessian of the Lagrangian of `min 0` subject to `x₀ + x₁² = 0` at the multiplier `0` is
`0`. -/
theorem lagrangianHessian_innerIterC_zero (x : EuclideanSpace ℝ (Fin 2)) :
    lagrangianHessian (fun _ ↦ 0) innerIterC 0 x = 0 := by
  have : nlpLagrangian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) innerIterC 0 = fun _ ↦ 0 :=
    funext fun y ↦ by simp [nlpLagrangian]
  simp [lagrangianHessian, this]

/-- The error function of `min 0` subject to `x₀ + x₁² = 0` at the multiplier `0` is `|c x|`. -/
theorem ipError_innerIterC (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (s : Unit → ℝ) :
    ipError univ (fun _ ↦ 0) innerIterC μ x s 0 = |x 0 + x 1 ^ 2| := by
  have h1 : ipDualResidual (fun _ ↦ 0) innerIterC x 0 = 0 := by
    simp [ipDualResidual, gradient_fun_const]
  have h2 : ipComplementarity univ μ s 0 = 0 := funext fun i ↦ ipComplementarity_of_mem (mem_univ i)
  have h3 : ipPrimalResidual univ innerIterC x s = fun _ ↦ x 0 + x 1 ^ 2 :=
    funext fun i ↦ ipPrimalResidual_of_mem (mem_univ i)
  rw [ipError, h1, h2, h3, norm_zero, norm_zero, pi_norm_const, Real.norm_eq_abs]
  simp

/-- A step of the primal–dual iteration for `min 0` subject to `x₀ + x₁² = 0` with the exact
Hessian, from `(x, s, 0)` to `(y, s, 0)`, whenever `y` satisfies the linearization
`c x + ⟪∇c x, y - x⟫ = 0` of the constraint: the Hessian of the Lagrangian vanishes, so the
primal–dual matrix is singular and every such `y - x` solves (19.6). -/
theorem isIPStep_innerIterC {τ μ : ℝ} {x y : EuclideanSpace ℝ (Fin 2)} {s : Unit → ℝ}
    (hlin : x 0 + x 1 ^ 2 + (y 0 - x 0) + 2 * x 1 * (y 1 - x 1) = 0) :
    IsIPStep univ (fun _ ↦ 0) innerIterC (lagrangianHessian (fun _ ↦ 0) innerIterC 0 x) τ μ
      (x, s, 0) (y, s, 0) := by
  refine ⟨(y - x, 0, 0), ⟨?_, fun i hi ↦ absurd (mem_univ i) hi, fun i _ ↦ ?_,
    fun i hi ↦ absurd (mem_univ i) hi, fun _ _ ↦ rfl⟩, 1, 1, ?_, ?_, ?_⟩
  · simp [lagrangianHessian_innerIterC_zero, ipDualResidual, gradient_fun_const]
  · rw [gradient_innerIterC]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, innerIterC, PiLp.sub_apply]
    simp
    linarith
  · exact ⟨⟨⟨one_pos, le_rfl⟩, fun i ↦ absurd (mem_univ _) i.2⟩, fun α hα ↦ hα.1.2⟩
  · exact ⟨⟨⟨one_pos, le_rfl⟩, fun i ↦ absurd (mem_univ _) i.2⟩, fun α hα ↦ hα.1.2⟩
  · simp [ipStep]

/-- The step sizes `δ j = 2^(-(j + 2))` of the example. -/
noncomputable def innerIterδ (j : ℕ) : ℝ := (1 / 2) ^ (j + 2)

/-- The primal iterates of the example: `B = (1, 0)`, `C j = (0, 1 - δ j)`,
`A j = (δ j² - 1, 1)` and `A j` again, for `k = 4 j, 4 j + 1, 4 j + 2, 4 j + 3`. -/
noncomputable def innerIterX (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k % 4 = 0 then !₂[1, 0] else if k % 4 = 1 then !₂[0, 1 - innerIterδ (k / 4)]
  else !₂[innerIterδ (k / 4) ^ 2 - 1, 1]

/-- The barrier parameters of the example: `δ j²` for `k = 4 j, …, 4 j + 2` and `δ (j + 1)²` for
`k = 4 j + 3` (after the outer iteration at `A j`). -/
noncomputable def innerIterμ (k : ℕ) : ℝ :=
  if k % 4 = 3 then innerIterδ (k / 4 + 1) ^ 2 else innerIterδ (k / 4) ^ 2

/-- **The inner iterates of Algorithm 19.1 can have an infeasible limit point**, so
[NW, Theorem 19.1][NW] holds only for the outer iterates (which its proof and
[NW, Exercise 19.2 (b)][NW] use), not for all iterates `k` of the algorithm: for
`min 0` subject to `x₀ + x₁² = 0` on `ℝ²`, the iterates `B, C 0, A 0, A 0, B, C 1, A 1, A 1, …`
with multipliers `0` and barrier parameters `μ k → 0` form a run of Algorithm 19.1 with the exact
Hessian, `σ = 1/2` and any `τ` (the outer iterations are at `A j`, where
`E = c (A j) = δ j² ≤ μ`); `B = (1, 0)` is a cluster point of the primal iterates with
`c B = 1 ≠ 0`. The Hessian of the Lagrangian vanishes, so the primal–dual matrix is singular,
and each step takes one of the solutions of the consistent system (19.6); this is a run of
Algorithm 19.1, which says "Solve (19.6)", and NW concede that the matrix can be singular
(Section 19.3, "Handling nonconvexity and singularity", which motivates the inertia correction).
Whether the inner iterates can have an infeasible limit point when every primal–dual matrix is
nonsingular is not settled here. The outer iterates `A j` converge to the KKT point `(-1, 1)`,
as `ConvexAnalysis.basicIP_exists_isKKTPoint` says. -/
theorem exists_basicIP_mapClusterPt_notMem_feasibleSet (τ : ℝ) :
    ∃ p : ℕ → IPTriple (EuclideanSpace ℝ (Fin 2)) Unit × ℝ,
      (∀ k, IsBasicIPStep univ (fun _ ↦ 0) innerIterC
        (fun v ↦ lagrangianHessian (fun _ ↦ 0) innerIterC v.2.2 v.1) (1 / 2) τ (p k) (p (k + 1))) ∧
      0 < (p 0).2 ∧ Tendsto (fun k ↦ (p k).2) atTop (𝓝 0) ∧
      MapClusterPt !₂[(1 : ℝ), 0] atTop (fun k ↦ (p k).1.1) ∧
      !₂[(1 : ℝ), 0] ∉ feasibleSet univ innerIterC := by
  set B : IPTriple (EuclideanSpace ℝ (Fin 2)) Unit → _ :=
    fun v ↦ lagrangianHessian (fun _ ↦ 0) innerIterC v.2.2 v.1
  set p : ℕ → IPTriple (EuclideanSpace ℝ (Fin 2)) Unit × ℝ :=
    fun k ↦ ((innerIterX k, 0, 0), innerIterμ k) with hp
  have hδ : ∀ j, 0 < innerIterδ j := fun j ↦ by unfold innerIterδ; positivity
  have hδ4 : ∀ j, innerIterδ j ≤ 1 / 4 := fun j ↦ by
    unfold innerIterδ
    calc (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hδs : ∀ j, innerIterδ (j + 1) = innerIterδ j / 2 := fun j ↦ by
    unfold innerIterδ; rw [pow_succ]; ring
  -- an inner step that solves (19.6) with unit step lengths
  have hinner : ∀ k, innerIterμ k < |innerIterX k 0 + innerIterX k 1 ^ 2| →
      innerIterμ (k + 1) = innerIterμ k →
      innerIterX k 0 + innerIterX k 1 ^ 2 + (innerIterX (k + 1) 0 - innerIterX k 0) +
        2 * innerIterX k 1 * (innerIterX (k + 1) 1 - innerIterX k 1) = 0 →
      IsBasicIPStep univ (fun _ ↦ 0) innerIterC B (1 / 2) τ (p k) (p (k + 1)) := by
    intro k h1 h2 h3
    refine Or.inr ⟨?_, h2, isIPStep_innerIterC h3⟩
    simp only [IPInnerStopTest, hp, ipError_innerIterC]
    exact not_le.2 h1
  -- an outer step: the stop test holds and `μ` decreases
  have houter : ∀ k, |innerIterX k 0 + innerIterX k 1 ^ 2| ≤ innerIterμ k →
      0 < innerIterμ (k + 1) → innerIterμ (k + 1) < 1 / 2 * innerIterμ k →
      innerIterX (k + 1) = innerIterX k →
      IsBasicIPStep univ (fun _ ↦ 0) innerIterC B (1 / 2) τ (p k) (p (k + 1)) := by
    intro k h1 h2 h3 h4
    refine Or.inl ⟨?_, ?_, h2, h3⟩
    · simp only [IPInnerStopTest, hp, ipError_innerIterC]
      exact h1
    · simp only [hp, h4]
  refine ⟨p, fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hj := hδ (k / 4)
    have hj4 := hδ4 (k / 4)
    rcases hk with hk | hk | hk | hk
    · -- from `B` to `C j`
      have h1 : (k + 1) % 4 = 1 := by omega
      have h2 : (k + 1) / 4 = k / 4 := by omega
      refine hinner k ?_ ?_ ?_ <;>
        simp only [innerIterX, innerIterμ, hk, h1, h2] <;> norm_num
      rw [abs_of_pos hj]
      linarith
    · -- from `C j` to `A j`
      have h1 : (k + 1) % 4 = 2 := by omega
      have h2 : (k + 1) / 4 = k / 4 := by omega
      refine hinner k ?_ ?_ ?_ <;>
        simp only [innerIterX, innerIterμ, hk, h1, h2] <;> norm_num
      · nlinarith
      · ring
    · -- the outer iteration at `A j`
      have h1 : (k + 1) % 4 = 3 := by omega
      have h2 : (k + 1) / 4 = k / 4 := by omega
      refine houter k ?_ ?_ ?_ ?_ <;>
        simp only [innerIterX, innerIterμ, hk, h1, h2] <;> norm_num
      · exact pow_pos (hδ _) 2
      · rw [hδs]
        nlinarith
    · -- from `A j` back to `B`
      have h1 : (k + 1) % 4 = 0 := by omega
      have h2 : (k + 1) / 4 = k / 4 + 1 := by omega
      refine hinner k ?_ ?_ ?_ <;>
        simp only [innerIterX, innerIterμ, hk, h1, h2] <;> norm_num
      · rw [hδs]
        nlinarith
      · ring
  · simp only [hp, innerIterμ]
    norm_num
    exact pow_pos (hδ 0) 2
  · have h0 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k / 4)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Nat.tendsto_div_const_atTop (by norm_num))
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) h0
    · simp only [hp, innerIterμ]; split_ifs <;> positivity
    · have hle : ∀ j, k / 4 ≤ j → innerIterδ j ^ 2 ≤ (1 / 2) ^ (k / 4) := fun j hj ↦ by
        unfold innerIterδ
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
      simp only [hp, innerIterμ]
      split_ifs
      · exact hle _ (Nat.le_succ _)
      · exact hle _ le_rfl
  · rw [mapClusterPt_iff_frequently]
    intro t ht
    refine frequently_atTop.2 fun N ↦ ⟨4 * N, by omega, ?_⟩
    simp only [hp, innerIterX, Nat.mul_mod_right, ite_true]
    exact mem_of_mem_nhds ht
  · intro h
    have := h.1 () (mem_univ _)
    simp [innerIterC] at this

end InnerIterates

section WaechterBiegler

/-- One step of the **Wächter–Biegler argument** [NW, Example 19.2][NW]: if `x < 0`,
`g = x² - s₁ - 1 ≥ 0`, `s₁ > 0`, and the step `(p, q)` satisfies the linearization
`2 x p - q = -g` of the constraint `x² - s₁ - 1 = 0`, then for every step length `α ∈ [0, 1]` with
`s₁ + α q > 0` the new point has `x + α p < -1` and `(x + α p)² - (s₁ + α q) - 1 ≥ 0`. (The new
value of `g` is `(1 - α) g + α² p² ≥ 0`, so `|x| > 1` along the whole segment.) -/
theorem waechterBiegler_step {x s₁ p q α : ℝ} (hx : x < 0) (hg : 0 ≤ x ^ 2 - s₁ - 1)
    (hs : 0 < s₁) (hα : α ∈ Icc (0 : ℝ) 1) (hlin : 2 * x * p - q = -(x ^ 2 - s₁ - 1))
    (hs' : 0 < s₁ + α * q) :
    x + α * p < -1 ∧ 0 ≤ (x + α * p) ^ 2 - (s₁ + α * q) - 1 := by
  obtain ⟨hα0, hα1⟩ := hα
  -- the new value of `g`
  have key : ∀ t : ℝ, (x + t * p) ^ 2 - (s₁ + t * q) - 1 =
      (1 - t) * (x ^ 2 - s₁ - 1) + t ^ 2 * p ^ 2 := fun t ↦ by linear_combination t * hlin
  have hg' : 0 ≤ (x + α * p) ^ 2 - (s₁ + α * q) - 1 := by
    rw [key]; nlinarith [sq_nonneg (α * p)]
  refine ⟨?_, hg'⟩
  by_contra hcon
  push Not at hcon
  have hsq : 1 < (x + α * p) ^ 2 := by linarith
  have hy : 1 < x + α * p := by nlinarith
  -- the segment crosses `0` at `t₀ = -x / p`, where `g` would be negative
  have hαp : 0 < α * p := by linarith
  have hα' : 0 < α := lt_of_le_of_ne hα0 fun h ↦ by rw [← h, zero_mul] at hαp; exact lt_irrefl _ hαp
  have hp : 0 < p := pos_of_mul_pos_right hαp hα0
  set t₀ := -x / p
  have ht₀ : 0 < t₀ := div_pos (neg_pos.2 hx) hp
  have ht₀α : t₀ < α := by rw [div_lt_iff₀ hp]; linarith
  have hx0 : x + t₀ * p = 0 := by simp only [t₀]; field_simp; ring
  have hst : 0 < s₁ + t₀ * q := by
    have h1 : s₁ + t₀ * q = (1 - t₀ / α) * s₁ + t₀ / α * (s₁ + α * q) := by
      field_simp; ring
    have h2 : 0 < 1 - t₀ / α := by rw [sub_pos, div_lt_one hα']; exact ht₀α
    rw [h1]
    exact add_pos_of_pos_of_nonneg (mul_pos h2 hs) (mul_nonneg (div_pos ht₀ hα').le hs'.le)
  have := key t₀
  rw [hx0] at this
  nlinarith [sq_nonneg (t₀ * p), mul_nonneg (sub_nonneg.2 (ht₀α.le.trans hα1)) hg]

/-- **[NW, Example 19.2][NW] (Wächter–Biegler), for any sequence of steps**: if the points
`(x k, s₁ k)` are obtained by steps `(p k, q k)` that satisfy the linearization
`2 x p - q = -(x² - s₁ - 1)` of the constraint `x² - s₁ - 1 = 0`, with step lengths in `[0, 1]`,
and `s₁ k > 0` for all `k`, starting at `x 0 < 0` with `x 0² - s₁ 0 - 1 ≥ 0`, then `x k < -1`
and `x k² - s₁ k - 1 ≥ 0` for all `k`. No merit function or rule for the barrier parameter enters,
as NW say. -/
theorem waechterBiegler_lt_neg_one {x s₁ p q α : ℕ → ℝ} (hx : ∀ k, x (k + 1) = x k + α k * p k)
    (hs : ∀ k, s₁ (k + 1) = s₁ k + α k * q k) (hα : ∀ k, α k ∈ Icc (0 : ℝ) 1)
    (hlin : ∀ k, 2 * x k * p k - q k = -(x k ^ 2 - s₁ k - 1)) (hpos : ∀ k, 0 < s₁ k)
    (hx0 : x 0 < 0) (hg0 : 0 ≤ x 0 ^ 2 - s₁ 0 - 1) (k : ℕ) :
    x k < -1 ∧ 0 ≤ x k ^ 2 - s₁ k - 1 := by
  induction k with
  | zero =>
    refine ⟨?_, hg0⟩
    nlinarith [hpos 0]
  | succ k ih =>
    rw [hx, hs]
    exact waechterBiegler_step (ih.1.trans (by norm_num)) ih.2 (hpos k) (hα k) (hlin k)
      (by have := hpos (k + 1); rwa [hs] at this)

/-- The constraints `c₁ x = x² - 1 ≥ 0` and `c₂ x = x - 1/2 ≥ 0` of [NW, Example 19.2][NW]
(problem (19.53) with the slacks `s₁`, `s₂`); NW minimize `x`. -/
noncomputable def waechterBieglerC : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 2 - 1, fun x ↦ x - 1 / 2]

/-- The gradient of `c₁ x = x² - 1` is `2 x`. -/
theorem gradient_waechterBieglerC_zero (x : ℝ) : gradient (waechterBieglerC 0) x = 2 * x := by
  have h := ((hasDerivAt_pow 2 x).sub_const 1).hasGradientAt.gradient
  simp only [waechterBieglerC, Matrix.cons_val_zero] at h ⊢
  rw [h]
  simp

/-- **The region (19.54) as written contains feasible points**: `(x, s₁, s₂) = (2, 3, 3/2)` has
`x² - s₁ - 1 ≥ 0` and `s₁ ≥ 0`, and `2` is feasible for (19.53) with these slacks, although NW
describe (19.54) as the region "to the left of the parabola" from which no iterate becomes
feasible. The invariant region of the argument is (19.54) with `x < 0`
(`ConvexAnalysis.waechterBiegler_lt_neg_one`). -/
theorem waechterBiegler_feasible_mem_region :
    (2 : ℝ) ^ 2 - 3 - 1 ≥ 0 ∧ (0 : ℝ) ≤ 3 ∧ (0 : ℝ) ≤ 3 / 2 ∧
      (2 : ℝ) ∈ feasibleSet ∅ waechterBieglerC ∧ waechterBieglerC 0 2 = 3 ∧
      waechterBieglerC 1 2 = 3 / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨fun i hi ↦ absurd hi (notMem_empty i),
    fun i _ ↦ ?_⟩, by norm_num [waechterBieglerC], by norm_num [waechterBieglerC]⟩
  fin_cases i <;> norm_num [waechterBieglerC]

/-- In the region `x < -1`, `s₂ ≥ 0`, the error function of [NW, Example 19.2][NW] exceeds
`3/2` for every `μ`, since `|c₂ x - s₂| = s₂ + 1/2 - x > 3/2`; and `x` is infeasible. -/
theorem waechterBiegler_ipError_gt {f : ℝ → ℝ} {μ x : ℝ} {s lam : Fin 2 → ℝ} (hx : x < -1)
    (hs : 0 ≤ s 1) : 3 / 2 < ipError ∅ f waechterBieglerC μ x s lam ∧
      x ∉ feasibleSet ∅ waechterBieglerC := by
  refine ⟨lt_of_lt_of_le ?_ (abs_ipPrimalResidual_le (f := f) (μ := μ) (lam := lam) 1),
    fun h ↦ ?_⟩
  · rw [ipPrimalResidual_of_notMem (notMem_empty _)]
    simp only [waechterBieglerC, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [abs_of_neg (by linarith)]
    linarith
  · have := h.2 1 (notMem_empty _)
    simp only [waechterBieglerC, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    linarith

/-- A step of the primal–dual iteration for [NW, Example 19.2][NW], with any matrix `W`, any `μ`
and `τ < 1`, from `x < 0` with `x² - s₁ - 1 ≥ 0` and `s, z > 0`, stays in this region: the
direction satisfies the linearization of `x² - s₁ - 1 = 0`, `x` and `s₁` move with the same step
length `αₛ ∈ (0, 1]`, and the fraction-to-the-boundary rule (19.9) keeps `s₁` positive (NW's
text says "(19.8)"). -/
theorem IsIPStep.waechterBiegler {f : ℝ → ℝ} {W : ℝ →L[ℝ] ℝ} {τ μ : ℝ}
    {v w : IPTriple ℝ (Fin 2)} (h : IsIPStep ∅ f waechterBieglerC W τ μ v w) (hτ : τ < 1)
    (hx : v.1 < 0) (hg : 0 ≤ v.1 ^ 2 - v.2.1 0 - 1) (hs : ∀ i, 0 < v.2.1 i)
    (hz : ∀ i, 0 < v.2.2 i) : w.1 < -1 ∧ 0 ≤ w.1 ^ 2 - w.2.1 0 - 1 := by
  have hpos := h.pos hτ (fun i _ ↦ hs i) fun i _ ↦ hz i
  obtain ⟨d, hd, αs, αz, hαs, -, rfl⟩ := h
  have hlin := hd.ineq 0 (notMem_empty _)
  rw [gradient_waechterBieglerC_zero, Real.inner_apply] at hlin
  simp only [waechterBieglerC, Matrix.cons_val_zero] at hlin
  have := waechterBiegler_step hx hg (hs 0) ⟨hαs.1.1.1.le, hαs.1.1.2⟩
    (q := d.2.1 0) (p := d.1) (by linear_combination hlin)
    (by simpa [ipStep] using hpos.1 0 (notMem_empty _))
  simpa [ipStep] using this

/-- **Failure of Algorithm 19.1 on [NW, Example 19.2][NW]** (Wächter–Biegler): every run of
[NW, Algorithm 19.1][NW] for the constraints `x² - 1 ≥ 0`, `x - 1/2 ≥ 0` (any objective `f`, any
matrices `B v`, any `σ`, `τ < 1`) started at `x < 0` with `x² - s₁ - 1 ≥ 0`, `s, z > 0` and
`μ > 0` keeps `x k < -1`; no iterate and no cluster point of the iterates is feasible, the error
function exceeds `3/2` at every iterate for every `μ`, so the inner stop test fails as soon as
`μ < 3/2`, and the barrier parameters do not tend to `0` (the hypothesis `μ k → 0` of
Theorem 19.1 fails). -/
theorem basicIP_waechterBiegler {f : ℝ → ℝ} {B : IPTriple ℝ (Fin 2) → ℝ →L[ℝ] ℝ} {σ τ : ℝ}
    {p : ℕ → IPTriple ℝ (Fin 2) × ℝ}
    (hrun : ∀ k, IsBasicIPStep ∅ f waechterBieglerC B σ τ (p k) (p (k + 1))) (hτ : τ < 1)
    (hx : (p 0).1.1 < 0) (hg : 0 ≤ (p 0).1.1 ^ 2 - (p 0).1.2.1 0 - 1)
    (hs : ∀ i, 0 < (p 0).1.2.1 i) (hz : ∀ i, 0 < (p 0).1.2.2 i) (hμ : 0 < (p 0).2) :
    (∀ k, (p k).1.1 < -1 ∧ (p k).1.1 ∉ feasibleSet ∅ waechterBieglerC ∧
      ∀ μ, 3 / 2 < ipError ∅ f waechterBieglerC μ (p k).1.1 (p k).1.2.1 (p k).1.2.2) ∧
      (∀ xhat, MapClusterPt xhat atTop (fun k ↦ (p k).1.1) →
        xhat ∉ feasibleSet ∅ waechterBieglerC) ∧
      ¬ Tendsto (fun k ↦ (p k).2) atTop (𝓝 0) := by
  have hpos := basicIP_pos hrun hτ (fun i _ ↦ hs i) (fun i _ ↦ hz i) hμ
  have hreg : ∀ k, (p k).1.1 < -1 ∧ 0 ≤ (p k).1.1 ^ 2 - (p k).1.2.1 0 - 1 := by
    intro k
    induction k with
    | zero => exact ⟨by nlinarith [hs 0], hg⟩
    | succ k ih =>
      rcases hrun k with ⟨-, h1, -⟩ | ⟨-, -, h2⟩
      · rw [h1]; exact ih
      · exact h2.waechterBiegler hτ (ih.1.trans (by norm_num)) ih.2
          (fun i ↦ (hpos k).1 i (notMem_empty _)) fun i ↦ (hpos k).2.1 i (notMem_empty _)
  have hall : ∀ k, (p k).1.1 < -1 ∧ (p k).1.1 ∉ feasibleSet ∅ waechterBieglerC ∧
      ∀ μ, 3 / 2 < ipError ∅ f waechterBieglerC μ (p k).1.1 (p k).1.2.1 (p k).1.2.2 :=
    fun k ↦ ⟨(hreg k).1, (waechterBiegler_ipError_gt (f := f) (μ := 0) (lam := (p k).1.2.2)
      (hreg k).1 ((hpos k).1 1 (notMem_empty _)).le).2,
      fun μ ↦ (waechterBiegler_ipError_gt (hreg k).1 ((hpos k).1 1 (notMem_empty _)).le).1⟩
  refine ⟨hall, fun xhat hcl hfeas ↦ ?_, fun hlim ↦ ?_⟩
  · have hle : xhat ∈ Iic (-1 : ℝ) :=
      isClosed_Iic.mem_of_mapClusterPt hcl (.of_forall fun k ↦ (hall k).1.le)
    have := hfeas.2 1 (notMem_empty _)
    simp only [waechterBieglerC, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    linarith [mem_Iic.1 hle]
  · obtain ⟨k, hk1, hk2⟩ := ((basicIP_frequently_innerStopTest hrun (fun k ↦ (hpos k).2.2)
      hlim).and_eventually (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)))).exists
    exact absurd ((hall k).2.2 (p k).2) (not_lt.2 (hk1.trans hk2.le))

end WaechterBiegler

end ConvexAnalysis
