/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.InteriorPointNLP

/-!
# Primal barrier and penalty function methods

The primal logarithmic barrier method of [NW, Section 19.6][NW] for `min f x` subject to
`c i x ≥ 0` on a real Hilbert space: the barrier function `P(x; μ) = f x - μ ∑ i, log (c i x)`
(19.44), its gradient (19.46), the multiplier estimates (19.47) and the equivalence of `∇P = 0`
with the perturbed KKT system (19.50); [NW, Framework 19.5][NW] as a corollary of
[NW, Theorem 19.1][NW] (`ConvexAnalysis.InteriorPointNLP`); the gap bound `m μ` of barrier
minimizers in the convex case ([BV, Section 11.2.2][BV]); existence of barrier minimizers; and the
barrier and penalty function methods of [Nesterov, Section 1.3.3][Nesterov] for global
minimizers: Theorem 1.3.4 with a counterexample, its corrected form and a cluster-point form, and
Theorem 1.3.3.

## Main definitions

* `ConvexAnalysis.strictFeasibleSet c`: the points with `c i x > 0` for all `i`.
* `ConvexAnalysis.logBarrier f c μ`: the logarithmic barrier function `P(·; μ)` (19.44).
* `ConvexAnalysis.nesterovF1`: the constraint `x (x + 1) (x - 1)² ≤ 0` of the counterexample to
  [Nesterov, Theorem 1.3.4][Nesterov].

## Main statements

* `ConvexAnalysis.hasGradientAt_logBarrier`, `ConvexAnalysis.gradient_logBarrier`,
  `ConvexAnalysis.gradient_logBarrier_eq_zero_iff`, `ConvexAnalysis.ipError_logBarrier`: **the
  gradient (19.46)** `∇P = ∇f - ∑ i, (μ / c i) ∇c i`; `∇P = 0` iff `(x, z)` with `z i c i = μ`
  solves the perturbed KKT system (19.50), with the multiplier estimates `z i = μ / c i x`
  (19.47); `‖∇P‖` is the error function (19.10) of the primal–dual view.
* `ConvexAnalysis.exists_isKKTPoint_of_norm_gradient_logBarrier_le`: **Framework 19.5**: limit
  points of approximate barrier minimizers (`‖∇P(x k; μ k)‖ ≤ τ k → 0`, `μ k → 0`) are feasible,
  KKT points under LICQ with converging multiplier estimates, and KKT points under MFCQ.
* `ConvexAnalysis.add_inner_gradient_logBarrier_le`,
  `ConvexAnalysis.le_add_card_mul_add_norm_gradient_logBarrier`,
  `ConvexAnalysis.le_add_card_mul_of_gradient_logBarrier_eq_zero`,
  `ConvexAnalysis.le_add_card_mul_of_isMinOn_logBarrier`: **the convex gap bound**: for convex
  `f` and concave `c i`, `f x + ⟪∇P(x; μ), y - x⟫ ≤ f y + m μ`, hence
  `f x ≤ f y + m μ + ‖∇P(x; μ)‖ ‖y - x‖`, for all feasible `y`; barrier
  minimizers are `m μ`-optimal ([BV, Section 11.2.2][BV]: `m / t`).
* `ConvexAnalysis.exists_isMinOn_logBarrier`: **barrier minimizers exist** for every `μ > 0` if
  the feasible set is compact and has a strictly feasible point.
* `ConvexAnalysis.not_tendsto_iInf_nesterovBarrier`: **[Nesterov, Theorem 1.3.4][Nesterov] is
  false as stated**: the optimal values of the auxiliary problems need not tend to the optimal
  value `f*` of the problem.
* `ConvexAnalysis.tendsto_iInf_add_div`, `ConvexAnalysis.tendsto_iInf_add_div_of_subset_closure`,
  `ConvexAnalysis.isMinOn_of_mapClusterPt_barrier`: **the corrected Theorem 1.3.4**: the optimal
  values tend to `inf_{F₀} f₀`, which is `f*` when the feasible set lies in the closure of `F₀`;
  then cluster points of global barrier minimizers are global solutions.
  `ConvexAnalysis.inter_subset_closure_inter_interior`: the closure condition holds in the convex
  case.
* `ConvexAnalysis.tendsto_penaltyMethod`: **[Nesterov, Theorem 1.3.3][Nesterov]**, the penalty
  function method, with cluster points.

## Implementation notes

The barrier problem has inequality constraints only (`E = ∅` in the setting of
`ConvexAnalysis.NonlinearProgramming`), as in [NW, (19.43)][NW]. `ConvexAnalysis.logBarrier` is
defined everywhere with `Real.log`; the statements restrict to the strictly feasible set. The
gradient results assume differentiability at the point. NW state no convergence theorem for
Framework 19.5; the library's version assumes `f` and the constraints differentiable near the limit
point `x̂` with gradients continuous at `x̂` (near `x̂` so that the gradient of `P` at the iterates
is given by (19.46)), while Theorem 19.1 in `ConvexAnalysis.InteriorPointNLP` needs only the
continuity of the constraints and of the gradients at `x̂` (NW: `f` and `c` continuously
differentiable).

*Two conventions.* NW write the barrier function as `P(x; μ) = f x - μ ∑ i, log (c i x)` for
constraints `c i x ≥ 0` and let `μ → 0`; Nesterov writes `Ψ_k = f₀ + F / t_k` for constraints
`f_j ≤ 0` with a barrier `F`, for example the logarithmic barrier `F = -∑ j, log (-f_j)`, and lets
`t_k → ∞`. With `c j = -f j` and `μ = 1 / t` the two agree: `P(·; 1 / t) = f₀ + F / t`. The
statements on Nesterov's method take any barrier `F` bounded below on `F₀`.

*Nesterov's Theorem 1.3.4.* Nesterov sets `F = {x ∈ ℝⁿ | f_j x ≤ 0 for all j}` (without the basic
set `Q`; the feasible set of (1.3.5) is `Q ∩ F`) and `F₀ = Q ∩ int F`, assumes the Slater
condition (1.3.11) and a barrier bounded below on `F₀`, and claims `lim Ψ*_k = f*`, the optimal
value of (1.3.5). The Slater condition asks for a point `x̄ ∈ ℝⁿ` with `f_j x̄ < 0`, not
`x̄ ∈ Q`, so `F₀` may even be empty, while the scheme starts at `x₀ ∈ F₀`. The proof bounds
`lim sup Ψ*_k` by `f₀ x̄` for `x̄ ∈ F₀` and concludes `lim sup Ψ*_k ≤ f*`, which needs
`inf_{F₀} f₀ ≤ f*`, that is, solutions (or minimizing sequences) in the closure of `F₀`. The
Slater condition does not give this: for `f₀ x = -x` and `f₁ x = x (x + 1) (x - 1)²` on `Q = ℝ`,
the feasible set is `[-1, 0] ∪ {1}`, `f* = -1` at the isolated point `1`, `F₀ = (-1, 0)`, the
logarithmic barrier is nonnegative on `F₀`, the auxiliary minima are attained, and
`Ψ*_k → inf_{F₀} f₀ = 0 ≠ f*` (`ConvexAnalysis.not_tendsto_iInf_nesterovBarrier`). The corrected
statement (limit `inf_{F₀} f₀` in general, `f*` if the feasible set lies in `closure F₀`) is
`ConvexAnalysis.tendsto_iInf_add_div` and `ConvexAnalysis.tendsto_iInf_add_div_of_subset_closure`;
neither needs Nesterov's monotonicity of `t k` or the continuity of the barrier, and both assume
that `f₀` is bounded below on `F₀` (so `f* = -∞` is excluded, where the limit is `-∞` as well).
The density condition holds in the convex case: if `Q` and `F` are convex (for example, convex
`f_j`) and `Q ∩ int F` is nonempty, then `Q ∩ F ⊆ closure (Q ∩ int F)`
(`ConvexAnalysis.inter_subset_closure_inter_interior`). ReasBook's formalization of Nesterov's
book states the theorem (its Theorem 1.10.23) with the optimal value of `f₀` on `F₀`, the
corrected form. NW mention the global convergence of barrier minimizers only in words ("under
certain conditions"); `ConvexAnalysis.isMinOn_of_mapClusterPt_barrier` is a form of it under the
density condition.

*Nesterov's Theorem 1.3.3.* The proof is correct. The step `lim f₀ (x k) = f₀ x⋆` uses that all
cluster points of the bounded sequence are global solutions; the library proves it this way. The
penalty coefficients need not increase, and only the part of the sublevel set in `Q` need be
bounded. `ConvexAnalysis.isMinOn_of_tendsto_quadraticPenalty` ([NW, Theorem 17.1][NW]) is the
quadratic-penalty case for convergent approximate minimizers; it needs neither a global solution
nor a bounded sublevel set, but assumes that the iterates converge.

*The convex gap bound.* [BV, Section 11.2.2][BV] prove `f₀(x*(t)) - p* ≤ m / t` for the central
path through the dual feasible point `λ i = 1 / (t (-f i (x*(t))))`; with `μ = 1 / t` and
`c i = -f i` this is `ConvexAnalysis.le_add_card_mul_of_isMinOn_logBarrier`. The library proves
the approximate form `ConvexAnalysis.le_add_card_mul_add_norm_gradient_logBarrier` directly from
the gradient inequalities of `f` and of the `c i`, without Lagrangian duality.

Mathlib (master, 2026-12-04) has no barrier or penalty methods; no open pull request covers them
(searched for barrier, interior point, central path, Mangasarian, constraint qualification, KKT,
log barrier, penalty function; the only hits, #46209 on rational barrier potentials and #39168 on
subgradients, are unrelated). ReasBook formalizes Nesterov's
Theorems 1.3.3 and 1.3.4 (its Theorems 1.10.22, 1.10.23) and Sun–Yuan's interior-point penalty
functions (its Section 10.3) in its own framework; optlib has no barrier methods. Nothing is
adapted.

Self-concordant barriers ([Nesterov, Section 5.3][Nesterov]) and their path-following scheme are in
`SelfConcordantBarrier.lean`. Left out: the
barrier-update heuristics and the Newton steps on the barrier function of [NW, Section 19.6][NW]
(the Hessian (19.51) of `P`, its asymptotic form (19.52) and the ill-conditioning), and the power
and exponential barriers of [Nesterov, Example 1.3.4][Nesterov] (the theorems take any barrier
bounded below on `F₀`).

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006,
  Section 19.6.
* [Y. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 1.3.3.
* [S. Boyd, L. Vandenberghe, *Convex Optimization*][BV], Cambridge University Press, 2004,
  Section 11.2.

## Tags

barrier method, logarithmic barrier, penalty function method, central path, interior-point
method, Framework 19.5
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section Definitions

variable {X : Type*} {ι : Type*}

/-- The **strictly feasible set** `{x | c i x > 0 for all i}` of the inequality constraints
`c i x ≥ 0`, on which the logarithmic barrier is defined. -/
def strictFeasibleSet (c : ι → X → ℝ) : Set X :=
  {x | ∀ i, 0 < c i x}

/-- The **logarithmic barrier function** `P(x; μ) = f x - μ ∑ i, log (c i x)` of the problem
`min f x` subject to `c i x ≥ 0` [NW, (19.44)][NW]. It is meant on the strictly feasible set
(`Real.log` is `log |·|` elsewhere, with `log 0 = 0`). -/
noncomputable def logBarrier [Fintype ι] (f : X → ℝ) (c : ι → X → ℝ) (μ : ℝ) (x : X) : ℝ :=
  f x - μ * ∑ i, Real.log (c i x)

/-- The strictly feasible points are feasible for the inequality constraints (`E = ∅`). -/
theorem strictFeasibleSet_subset_feasibleSet {c : ι → X → ℝ} :
    strictFeasibleSet c ⊆ feasibleSet ∅ c :=
  fun _ hx ↦ ⟨fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ (hx i).le⟩

end Definitions

section Gradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {f : H → ℝ} {c : ι → H → ℝ} {μ : ℝ} {x : H}

/-- **The gradient of the barrier function** [NW, (19.46)][NW]:
`∇P(x; μ) = ∇f x - ∑ i, (μ / c i x) ∇c i x` at a strictly feasible point where `f` and the
constraints are differentiable. -/
theorem hasGradientAt_logBarrier (hf : DifferentiableAt ℝ f x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x) (hx : x ∈ strictFeasibleSet c) :
    HasGradientAt (logBarrier f c μ) (gradient f x - ∑ i, (μ / c i x) • gradient (c i) x) x := by
  have hs : HasFDerivAt (fun y ↦ ∑ i, Real.log (c i y))
      (∑ i, (c i x)⁻¹ • fderiv ℝ (c i) x) x := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i y ↦ Real.log (c i y))
      fun i _ ↦ (hc i).hasFDerivAt.log (hx i).ne'
    simpa using this
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf.hasFDerivAt.sub (hs.const_mul μ) using 1
  · rfl
  rw [map_sub, map_sum, Finset.smul_sum]
  congr 1
  · exact (InnerProductSpace.toDual ℝ H).apply_symm_apply _
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_smul, gradient, (InnerProductSpace.toDual ℝ H).apply_symm_apply,
      div_eq_mul_inv]

/-- The gradient of the barrier function [NW, (19.46)][NW]. -/
theorem gradient_logBarrier (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (hx : x ∈ strictFeasibleSet c) :
    gradient (logBarrier f c μ) x = gradient f x - ∑ i, (μ / c i x) • gradient (c i) x :=
  (hasGradientAt_logBarrier hf hc hx).gradient

/-- **Stationary points of the barrier function solve the perturbed KKT system**
[NW, (19.50)][NW]: at a strictly feasible point, `∇P(x; μ) = 0` iff some `z` has
`∇f x - ∑ i, z i ∇c i x = 0` and `c i x z i = μ`; then `z i = μ / c i x` is the multiplier
estimate [NW, (19.47)][NW]. -/
theorem gradient_logBarrier_eq_zero_iff (hf : DifferentiableAt ℝ f x)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x) (hx : x ∈ strictFeasibleSet c) :
    gradient (logBarrier f c μ) x = 0 ↔
      ∃ z : ι → ℝ, gradient f x - ∑ i, z i • gradient (c i) x = 0 ∧ ∀ i, c i x * z i = μ := by
  rw [gradient_logBarrier hf hc hx]
  refine ⟨fun h ↦ ⟨fun i ↦ μ / c i x, h, fun i ↦ mul_div_cancel₀ μ (hx i).ne'⟩, ?_⟩
  rintro ⟨z, h1, h2⟩
  have : z = fun i ↦ μ / c i x := funext fun i ↦ by
    rw [eq_div_iff (hx i).ne', mul_comm, h2]
  rwa [this] at h1

/-- **The barrier gradient is the error function of the primal–dual view**: with slacks
`s i = c i x` and multipliers `z i = μ / c i x` [NW, (19.47)][NW], the error function (19.10) of
the problem with inequality constraints only is `‖∇P(x; μ)‖`. -/
theorem ipError_logBarrier (hf : DifferentiableAt ℝ f x) (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (hx : x ∈ strictFeasibleSet c) :
    ipError ∅ f c μ x (fun i ↦ c i x) (fun i ↦ μ / c i x) =
      ‖gradient (logBarrier f c μ) x‖ := by
  have h1 : ipComplementarity ∅ μ (fun i ↦ c i x) (fun i ↦ μ / c i x) = 0 := funext fun i ↦ by
    rw [ipComplementarity_of_notMem (notMem_empty i), mul_div_cancel₀ μ (hx i).ne', sub_self,
      Pi.zero_apply]
  have h2 : ipPrimalResidual ∅ c x (fun i ↦ c i x) = 0 := funext fun i ↦ by
    rw [ipPrimalResidual_of_notMem (notMem_empty i), sub_self, Pi.zero_apply]
  rw [ipError, h1, h2, norm_zero, max_self, gradient_logBarrier hf hc hx]
  exact max_eq_left (norm_nonneg _)

end Gradient

section Framework

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {f : H → ℝ} {c : ι → H → ℝ} {α : Type*} {l : Filter α} {x : α → H}
  {μ τ : α → ℝ} {xhat : H}

/-- **The primal barrier method** [NW, Framework 19.5][NW]: if `x a` is strictly feasible with
`‖∇P(x a; μ a)‖ ≤ τ a`, `τ a → 0`, `μ a ≥ 0`, `μ a → 0` and `x a → x̂`, then `x̂` is feasible;
under LICQ at `x̂` it is a KKT point and the multiplier estimates `μ a / c i (x a)` (19.47)
converge to its multiplier; under MFCQ at `x̂` it is a KKT point with a multiplier that is a
cluster point of the estimates. Here `f` and the constraints are differentiable near `x̂` with
gradients continuous at `x̂`. A corollary of [NW, Theorem 19.1][NW] in the form
`ConvexAnalysis.LICQAt.exists_isKKTPoint_of_ipError_le`, through
`ConvexAnalysis.ipError_logBarrier`. -/
theorem exists_isKKTPoint_of_norm_gradient_logBarrier_le [l.NeBot] (hx : Tendsto x l (𝓝 xhat))
    (hfd : ∀ᶠ y in 𝓝 xhat, DifferentiableAt ℝ f y)
    (hcd : ∀ i, ∀ᶠ y in 𝓝 xhat, DifferentiableAt ℝ (c i) y)
    (hfc : ContinuousAt (gradient f) xhat) (hcc : ∀ i, ContinuousAt (gradient (c i)) xhat)
    (hxs : ∀ᶠ a in l, x a ∈ strictFeasibleSet c) (hμ0 : ∀ᶠ a in l, 0 ≤ μ a)
    (hμ : Tendsto μ l (𝓝 0)) (hτ : Tendsto τ l (𝓝 0))
    (hP : ∀ᶠ a in l, ‖gradient (logBarrier f c (μ a)) (x a)‖ ≤ τ a) :
    xhat ∈ feasibleSet ∅ c ∧
      (LICQAt ∅ c xhat → ∃ z, IsKKTPoint ∅ f c xhat z ∧
        Tendsto (fun a i ↦ μ a / c i (x a)) l (𝓝 z)) ∧
      (MFCQAt ∅ c xhat → ∃ z, IsKKTPoint ∅ f c xhat z ∧
        MapClusterPt z l fun a i ↦ μ a / c i (x a)) := by
  have hc : ∀ i, ContinuousAt (c i) xhat := fun i ↦ (hcd i).self_of_nhds.continuousAt
  have hcd' : ∀ᶠ y in 𝓝 xhat, ∀ i, DifferentiableAt ℝ (c i) y := eventually_all.2 hcd
  have herr : ∀ᶠ a in l, ipError ∅ f c (μ a) (x a) (fun i ↦ c i (x a))
      (fun i ↦ μ a / c i (x a)) ≤ τ a := by
    filter_upwards [hP, hxs, hx.eventually hfd, hx.eventually hcd'] with a h1 h2 h3 h4
    rwa [ipError_logBarrier h3 h4 h2]
  have hs : ∀ᶠ a in l, ∀ i ∉ (∅ : Set ι), 0 ≤ c i (x a) :=
    hxs.mono fun a ha i _ ↦ (ha i).le
  have hz : ∀ᶠ a in l, ∀ i ∉ (∅ : Set ι), 0 ≤ μ a / c i (x a) := by
    filter_upwards [hxs, hμ0] with a h1 h2 i _
    exact div_nonneg h2 (h1 i).le
  refine ⟨(mem_feasibleSet_of_ipError_le hx hc hs hτ herr).1, fun hL ↦ ?_, fun hM ↦ ?_⟩
  · exact hL.exists_isKKTPoint_of_ipError_le hx hc hfc hcc hs hz hμ hτ herr
  · exact (hM.exists_isKKTPoint_of_ipError_le hx hc hfc hcc hs hz hμ hτ herr).2

end Framework

section Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι : Type*}
  [Fintype ι] {f : H → ℝ} {c : ι → H → ℝ} {μ : ℝ} {x : H}

/-- **The convex gap bound, inner-product form**: for `f` convex and the `c i` concave,
differentiable at a strictly feasible `x`, and `μ ≥ 0`,
`f x + ⟪∇P(x; μ), y - x⟫ ≤ f y + m μ` for every feasible `y`, where `m` is the number of
constraints. The multiplier estimates `z i = μ / c i x` [NW, (19.47)][NW] are dual feasible:
`x` almost minimizes the convex Lagrangian `f - ∑ i, z i c i`, whose value at `x` is
`f x - m μ`. -/
theorem add_inner_gradient_logBarrier_le (hf : ConvexOn ℝ univ f)
    (hc : ∀ i, ConcaveOn ℝ univ (c i)) (hfd : DifferentiableAt ℝ f x)
    (hcd : ∀ i, DifferentiableAt ℝ (c i) x) (hx : x ∈ strictFeasibleSet c) (hμ : 0 ≤ μ) {y : H}
    (hy : y ∈ feasibleSet ∅ c) :
    f x + ⟪gradient (logBarrier f c μ) x, y - x⟫_ℝ ≤ f y + Fintype.card ι * μ := by
  have h1 : f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y :=
    ConvexOn.add_hasGradientAt_le hf (mem_univ x) (mem_univ y) hfd.hasGradientAt
  have h2 : ∀ i, μ / c i x * c i y ≤ μ / c i x * (c i x + ⟪gradient (c i) x, y - x⟫_ℝ) :=
    fun i ↦ mul_le_mul_of_nonneg_left (ConcaveOn.le_add_inner_gradient (hc i) (hcd i) y)
      (div_nonneg hμ (hx i).le)
  have h3 : 0 ≤ ∑ i, μ / c i x * c i y :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg hμ (hx i).le) (hy.2 i (notMem_empty i))
  have h4 : ∑ i, μ / c i x * (c i x + ⟪gradient (c i) x, y - x⟫_ℝ) =
      Fintype.card ι * μ + ⟪∑ i, (μ / c i x) • gradient (c i) x, y - x⟫_ℝ := by
    rw [sum_inner, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, div_mul_cancel₀ μ (hx i).ne', real_inner_smul_left]
  rw [gradient_logBarrier hfd hcd hx, inner_sub_left]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i
  linarith

/-- **Suboptimality of approximate barrier minimizers in the convex case**: for `f` convex and the
`c i` concave, differentiable at a strictly feasible `x`, and `μ ≥ 0`,
`f x ≤ f y + m μ + ‖∇P(x; μ)‖ ‖y - x‖` for every feasible `y`, where `m` is the number of
constraints (from `ConvexAnalysis.add_inner_gradient_logBarrier_le` by Cauchy–Schwarz). -/
theorem le_add_card_mul_add_norm_gradient_logBarrier (hf : ConvexOn ℝ univ f)
    (hc : ∀ i, ConcaveOn ℝ univ (c i)) (hfd : DifferentiableAt ℝ f x)
    (hcd : ∀ i, DifferentiableAt ℝ (c i) x) (hx : x ∈ strictFeasibleSet c) (hμ : 0 ≤ μ) {y : H}
    (hy : y ∈ feasibleSet ∅ c) :
    f x ≤ f y + Fintype.card ι * μ + ‖gradient (logBarrier f c μ) x‖ * ‖y - x‖ := by
  have h := add_inner_gradient_logBarrier_le hf hc hfd hcd hx hμ hy
  have := real_inner_le_norm (gradient (logBarrier f c μ) x) (y - x)
  have := neg_abs_le ⟪gradient (logBarrier f c μ) x, y - x⟫_ℝ
  have := abs_real_inner_le_norm (gradient (logBarrier f c μ) x) (y - x)
  linarith

/-- **The barrier minimizers are `m μ`-optimal in the convex case** (the bound `m / t` of
[BV, Section 11.2.2][BV], with `t = 1 / μ`): for `f` convex and the `c i` concave, if `x` is
strictly feasible, `f` and the `c i` are differentiable at `x` and `∇P(x; μ) = 0`, then
`f x ≤ f y + m μ` for every feasible `y`. -/
theorem le_add_card_mul_of_gradient_logBarrier_eq_zero (hf : ConvexOn ℝ univ f)
    (hc : ∀ i, ConcaveOn ℝ univ (c i)) (hfd : DifferentiableAt ℝ f x)
    (hcd : ∀ i, DifferentiableAt ℝ (c i) x) (hx : x ∈ strictFeasibleSet c) (hμ : 0 ≤ μ)
    (h0 : gradient (logBarrier f c μ) x = 0) {y : H} (hy : y ∈ feasibleSet ∅ c) :
    f x ≤ f y + Fintype.card ι * μ := by
  have := le_add_card_mul_add_norm_gradient_logBarrier hf hc hfd hcd hx hμ hy
  rwa [h0, norm_zero, zero_mul, add_zero] at this

/-- **Minimizers of the barrier function are `m μ`-optimal in the convex case**
([BV, Section 11.2.2][BV]): if `x` minimizes `P(·; μ)` on the strictly feasible set, with `f`
convex, the `c i` concave, all differentiable at `x`, then `f x ≤ f y + m μ` for every feasible
`y`. -/
theorem le_add_card_mul_of_isMinOn_logBarrier (hf : ConvexOn ℝ univ f)
    (hc : ∀ i, ConcaveOn ℝ univ (c i)) (hfd : DifferentiableAt ℝ f x)
    (hcd : ∀ i, DifferentiableAt ℝ (c i) x) (hx : x ∈ strictFeasibleSet c) (hμ : 0 ≤ μ)
    (hmin : IsMinOn (logBarrier f c μ) (strictFeasibleSet c) x) {y : H}
    (hy : y ∈ feasibleSet ∅ c) : f x ≤ f y + Fintype.card ι * μ := by
  have hnhds : strictFeasibleSet c ∈ 𝓝 x := by
    have : ∀ᶠ z in 𝓝 x, ∀ i, 0 < c i z := eventually_all.2 fun i ↦
      (hcd i).continuousAt.eventually (lt_mem_nhds (hx i))
    exact this
  have hloc : IsLocalMin (logBarrier f c μ) x := (hmin.isLocalMin hnhds)
  have h0 : gradient (logBarrier f c μ) x = 0 := by
    have := hloc.hasFDerivAt_eq_zero (hasGradientAt_logBarrier hfd hcd hx).hasFDerivAt
    rw [(hasGradientAt_logBarrier (μ := μ) hfd hcd hx).gradient]
    exact (InnerProductSpace.toDual ℝ H).map_eq_zero_iff.1 this
  exact le_add_card_mul_of_gradient_logBarrier_eq_zero hf hc hfd hcd hx hμ h0 hy

end Convex

section Existence

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι] {f : X → ℝ} {c : ι → X → ℝ}

/-- **The barrier problem has a solution** (the primal central path exists): if `f` and the
constraints are continuous, the feasible set `{x | c i x ≥ 0}` is compact and has a strictly
feasible point, then for every `μ > 0` the logarithmic barrier `P(·; μ)` attains its minimum on the
strictly feasible set. On the sublevel set of a strictly feasible point, every `c i` is at least
some `δ > 0`, since `f` is bounded below and the other `c j` are bounded above on the feasible
set; this sublevel set lies in the compact set `{x | c i x ≥ δ}`, on which `P` is continuous. -/
theorem exists_isMinOn_logBarrier (hf : Continuous f) (hc : ∀ i, Continuous (c i))
    (hK : IsCompact (feasibleSet ∅ c)) (hne : (strictFeasibleSet c).Nonempty) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ x ∈ strictFeasibleSet c, IsMinOn (logBarrier f c μ) (strictFeasibleSet c) x := by
  classical
  obtain ⟨xb, hxb⟩ := hne
  have hKne : (feasibleSet ∅ c).Nonempty := ⟨xb, strictFeasibleSet_subset_feasibleSet hxb⟩
  -- bounds on the feasible set
  obtain ⟨mf, hmf⟩ := hK.bddBelow_image hf.continuousOn
  obtain ⟨C, hC⟩ : ∃ C, 1 ≤ C ∧ ∀ i, ∀ x ∈ feasibleSet ∅ c, c i x ≤ C := by
    choose C hC using fun i ↦ hK.bddAbove_image (hc i).continuousOn
    refine ⟨max 1 (∑ i, |C i|), le_max_left _ _, fun i x hx ↦ ?_⟩
    calc c i x ≤ C i := hC i (mem_image_of_mem _ hx)
      _ ≤ |C i| := le_abs_self _
      _ ≤ ∑ j, |C j| := Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i)
      _ ≤ _ := le_max_right _ _
  obtain ⟨hC1, hCc⟩ := hC
  set P := logBarrier f c μ
  set L := (mf - P xb) / μ - Fintype.card ι * Real.log C
  set δ := Real.exp L
  have hδ : 0 < δ := Real.exp_pos L
  -- points of the sublevel set have `c i ≥ δ`
  have hsub : ∀ x ∈ strictFeasibleSet c, P x ≤ P xb → ∀ i, δ ≤ c i x := by
    intro x hx hPx i
    have hxF := strictFeasibleSet_subset_feasibleSet hx
    have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
    have hj : ∑ j ∈ Finset.univ.erase i, Real.log (c j x) ≤ Fintype.card ι * Real.log C := by
      calc ∑ j ∈ Finset.univ.erase i, Real.log (c j x)
          ≤ ∑ j ∈ Finset.univ.erase i, Real.log C := Finset.sum_le_sum fun j _ ↦
            Real.log_le_log (hx j) (hCc j x hxF)
        _ = (Fintype.card ι - 1 : ℕ) * Real.log C := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, nsmul_eq_mul]
        _ ≤ Fintype.card ι * Real.log C := by
            refine mul_le_mul_of_nonneg_right ?_ hlogC
            exact_mod_cast Nat.sub_le _ _
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ Real.log (c j x))
      (Finset.mem_univ i)
    have hfx : mf ≤ f x := hmf (mem_image_of_mem f hxF)
    have hP : P x = f x - μ * ∑ j, Real.log (c j x) := rfl
    have hlog : L ≤ Real.log (c i x) := by
      simp only [L]
      rw [sub_le_iff_le_add, div_le_iff₀ hμ]
      nlinarith
    calc δ = Real.exp L := rfl
      _ ≤ Real.exp (Real.log (c i x)) := Real.exp_le_exp.2 hlog
      _ = c i x := Real.exp_log (hx i)
  -- minimize on the compact set `{x | δ ≤ c i x}`
  set Kδ := {x | ∀ i, δ ≤ c i x}
  have hKδF : Kδ ⊆ feasibleSet ∅ c := fun x hx ↦
    ⟨fun i hi ↦ absurd hi (notMem_empty i), fun i _ ↦ hδ.le.trans (hx i)⟩
  have hKδ : IsCompact Kδ := hK.of_isClosed_subset
    (by
      simp only [Kδ, ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (hc i))
    hKδF
  have hxbK : xb ∈ Kδ := hsub xb hxb le_rfl
  have hPc : ContinuousOn P Kδ := hf.continuousOn.sub (continuousOn_const.mul
    (continuousOn_finsetSum _ fun i _ ↦ (hc i).continuousOn.log fun x hx ↦
      (hδ.trans_le (hx i)).ne'))
  obtain ⟨xs, hxs, hmin⟩ := hKδ.exists_isMinOn ⟨xb, hxbK⟩ hPc
  have hxsS : xs ∈ strictFeasibleSet c := fun i ↦ hδ.trans_le (hxs i)
  refine ⟨xs, hxsS, fun x hx ↦ ?_⟩
  by_cases hPx : P x ≤ P xb
  · exact hmin (hsub x hx hPx)
  · exact (hmin hxbK).trans (lt_of_not_ge hPx).le

end Existence

section BarrierFunctionMethod

variable {X : Type*} {α : Type*} {l : Filter α}

/-- **The barrier function method, corrected** (the corrected form of
[Nesterov, Theorem 1.3.4][Nesterov]): for a nonempty set `F₀`, an objective `f₀` and a barrier `F`
both bounded below on `F₀`, and `t a → ∞`, the optimal values
`Ψ*(a) = inf_{F₀} (f₀ + F / t a)` of the auxiliary problems converge to `inf_{F₀} f₀`.
Nesterov's statement has the optimal value `f*` on the feasible set in place of `inf_{F₀} f₀`;
these agree when the feasible set lies in the closure of `F₀`
(`ConvexAnalysis.tendsto_iInf_add_div_of_subset_closure`), and not in general
(`ConvexAnalysis.not_tendsto_iInf_nesterovBarrier`). No topology is needed. -/
theorem tendsto_iInf_add_div {F₀ : Set X} (hne : F₀.Nonempty) {f₀ F : X → ℝ}
    (hf : BddBelow (f₀ '' F₀)) (hF : BddBelow (F '' F₀)) {t : α → ℝ} (ht : Tendsto t l atTop) :
    Tendsto (fun a ↦ ⨅ x : F₀, f₀ x + F x / t a) l (𝓝 (⨅ x : F₀, f₀ x)) := by
  have : Nonempty F₀ := hne.to_subtype
  obtain ⟨b, hb⟩ := hF
  have hb' : ∀ x ∈ F₀, b ≤ F x := fun x hx ↦ hb (mem_image_of_mem F hx)
  have hfr : BddBelow (range fun x : F₀ ↦ f₀ x) := by rwa [← image_eq_range]
  set m := ⨅ x : F₀, f₀ x
  have hm : ∀ x : F₀, m ≤ f₀ x := fun x ↦ ciInf_le hfr x
  have hbt : Tendsto (fun a ↦ b / t a) l (𝓝 0) := tendsto_const_nhds.div_atTop ht
  -- lower bound `m + b / t a` for `t a > 0`
  have hlow : ∀ a, 0 < t a → m + b / t a ≤ ⨅ x : F₀, f₀ x + F x / t a := fun a ha ↦
    le_ciInf fun x ↦ add_le_add (hm x) (div_le_div_of_nonneg_right (hb' x x.2) ha.le)
  refine tendsto_order.2 ⟨fun a' ha' ↦ ?_, fun a' ha' ↦ ?_⟩
  · filter_upwards [ht.eventually_gt_atTop 0, hbt.eventually (lt_mem_nhds (sub_neg.2 ha'))]
      with a h1 h2
    linarith [hlow a h1]
  · obtain ⟨x₀, hx₀⟩ := exists_lt_of_ciInf_lt ha'
    have hc : Tendsto (fun a ↦ f₀ x₀ + F x₀ / t a) l (𝓝 (f₀ x₀)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ht)
    filter_upwards [ht.eventually_gt_atTop 0, hc.eventually (gt_mem_nhds hx₀)] with a h1 h2
    refine lt_of_le_of_lt (ciInf_le ⟨m + b / t a, ?_⟩ x₀) h2
    rintro _ ⟨x, rfl⟩
    exact add_le_add (hm x) (div_le_div_of_nonneg_right (hb' x x.2) h1.le)

/-- If `F₀ ⊆ F ⊆ closure F₀` and `f₀` is continuous on `F` and bounded below on `F₀`, the infima
of `f₀` on `F₀` and on `F` agree (and `f₀` is bounded below on `F` by the infimum on `F₀`). -/
theorem iInf_eq_iInf_of_subset_closure [TopologicalSpace X] {F₀ F : Set X} (hne : F₀.Nonempty)
    (hsub : F₀ ⊆ F) (hdense : F ⊆ closure F₀) {f₀ : X → ℝ} (hcont : ContinuousOn f₀ F)
    (hf : BddBelow (f₀ '' F₀)) :
    (∀ y ∈ F, ⨅ x : F₀, f₀ x ≤ f₀ y) ∧ ⨅ x : F, f₀ x = ⨅ x : F₀, f₀ x := by
  have : Nonempty F₀ := hne.to_subtype
  have : Nonempty F := (hne.mono hsub).to_subtype
  have hfr : BddBelow (range fun x : F₀ ↦ f₀ x) := by rwa [← image_eq_range]
  have hle : ∀ y ∈ F, ⨅ x : F₀, f₀ x ≤ f₀ y := fun y hy ↦ by
    have : (𝓝[F₀] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense hy)
    exact ge_of_tendsto ((hcont y hy).mono hsub)
      (eventually_nhdsWithin_of_forall fun x hx ↦ ciInf_le hfr ⟨x, hx⟩)
  refine ⟨hle, le_antisymm (le_ciInf fun x ↦ ?_) (le_ciInf fun y ↦ hle y y.2)⟩
  exact ciInf_le (f := fun y : F ↦ f₀ y)
    ⟨⨅ x : F₀, f₀ x, by rintro _ ⟨y, rfl⟩; exact hle y y.2⟩ ⟨x, hsub x.2⟩

/-- **[Nesterov, Theorem 1.3.4][Nesterov] under a density condition**: if the feasible set `F`
lies in the closure of `F₀ ⊆ F` (for example when `F` is the closure of its interior and
`F₀ = int F`), `f₀` is continuous on `F` and bounded below on `F₀`, the barrier `F'` is bounded
below on `F₀` and `t a → ∞`, then the optimal values of the auxiliary problems converge to the
optimal value `f* = inf_F f₀`. -/
theorem tendsto_iInf_add_div_of_subset_closure [TopologicalSpace X] {F₀ F : Set X}
    (hne : F₀.Nonempty) (hsub : F₀ ⊆ F) (hdense : F ⊆ closure F₀) {f₀ F' : X → ℝ}
    (hcont : ContinuousOn f₀ F) (hf : BddBelow (f₀ '' F₀)) (hF : BddBelow (F' '' F₀))
    {t : α → ℝ} (ht : Tendsto t l atTop) :
    Tendsto (fun a ↦ ⨅ x : F₀, f₀ x + F' x / t a) l (𝓝 (⨅ x : F, f₀ x)) := by
  rw [(iInf_eq_iInf_of_subset_closure hne hsub hdense hcont hf).2]
  exact tendsto_iInf_add_div hne hf hF ht

/-- **Cluster points of the barrier function method** ([Nesterov, Section 1.3.3][Nesterov]; NW:
"the minimizers of `P(x; μ)` approach a solution under certain conditions"): if each `x a` is a
global minimizer of `f₀ + F' / t a` on `F₀` (Nesterov's auxiliary problem with `t a → ∞`), the
barrier `F'` is bounded below on `F₀`, `F` is closed with `F₀ ⊆ F ⊆ closure F₀`, and `f₀` is
continuous on `F`, then every cluster point of `x` is a global minimizer of `f₀` on `F`. -/
theorem isMinOn_of_mapClusterPt_barrier [TopologicalSpace X] {F₀ F : Set X} (hF : IsClosed F)
    (hsub : F₀ ⊆ F) (hdense : F ⊆ closure F₀) {f₀ F' : X → ℝ} (hcont : ContinuousOn f₀ F)
    (hB : BddBelow (F' '' F₀)) {t : α → ℝ} (ht : Tendsto t l atTop) {x : α → X}
    (hx : ∀ᶠ a in l, x a ∈ F₀ ∧ ∀ y ∈ F₀, f₀ (x a) + F' (x a) / t a ≤ f₀ y + F' y / t a)
    {xhat : X} (hcl : MapClusterPt xhat l x) : xhat ∈ F ∧ IsMinOn f₀ F xhat := by
  set l' := l ⊓ comap x (𝓝 xhat)
  have : l'.NeBot := MapClusterPt.neBot_inf_comap hcl
  have hl' : l' ≤ l := inf_le_left
  have hxl : Tendsto x l' (𝓝 xhat) := tendsto_comap.mono_left inf_le_right
  have hxF : ∀ᶠ a in l', x a ∈ F := (hx.filter_mono hl').mono fun a ha ↦ hsub ha.1
  have hmem : xhat ∈ F := hF.mem_of_tendsto hxl hxF
  have hfx : Tendsto (fun a ↦ f₀ (x a)) l' (𝓝 (f₀ xhat)) :=
    (hcont xhat hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxl, hxF⟩)
  obtain ⟨b, hb⟩ := hB
  -- `f₀ x̂ ≤ f₀ y` on `F₀`
  have h0 : ∀ y ∈ F₀, f₀ xhat ≤ f₀ y := fun y hy ↦ by
    have hc : Tendsto (fun a ↦ f₀ y + (F' y - b) / t a) l' (𝓝 (f₀ y)) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop ht).mono_left hl')
    refine le_of_tendsto_of_tendsto hfx hc ?_
    filter_upwards [hx.filter_mono hl', (ht.eventually_gt_atTop 0).filter_mono hl'] with a h1 h2
    have h3 : b ≤ F' (x a) := hb (mem_image_of_mem F' h1.1)
    have h4 := h1.2 y hy
    have h5 : b / t a ≤ F' (x a) / t a := div_le_div_of_nonneg_right h3 h2.le
    rw [sub_div]
    linarith
  refine ⟨hmem, fun y hy ↦ ?_⟩
  have : (𝓝[F₀] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense hy)
  exact ge_of_tendsto ((hcont y hy).mono hsub) (eventually_nhdsWithin_of_forall h0)

/-- **The density condition in the convex case**: if `Q` and `F` are convex and `Q ∩ int F` is
nonempty, then `Q ∩ F` lies in the closure of `Q ∩ int F`. For the feasible set
`F = {x | f_j x ≤ 0}` of convex constraints and a convex basic set `Q` of
[Nesterov, Section 1.3.3][Nesterov], this is the condition of
`ConvexAnalysis.tendsto_iInf_add_div_of_subset_closure` and
`ConvexAnalysis.isMinOn_of_mapClusterPt_barrier` (with `F₀ = Q ∩ int F`). -/
theorem inter_subset_closure_inter_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q F : Set E} (hQ : Convex ℝ Q) (hF : Convex ℝ F) (hne : (Q ∩ interior F).Nonempty) :
    Q ∩ F ⊆ closure (Q ∩ interior F) := by
  rintro y ⟨hyQ, hyF⟩
  obtain ⟨xb, hxQ, hxF⟩ := hne
  have hcont : Continuous fun t : ℝ ↦ y + t • (xb - y) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ y + t • (xb - y)) (𝓝[>] 0) (𝓝 y) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact ⟨hQ.add_smul_sub_mem hyQ hxQ ⟨ht.1.le, ht.2⟩,
    hF.add_smul_sub_mem_interior' (subset_closure hyF) hxF ht⟩

/-- The constraint function `f₁ x = x (x + 1) (x - 1)²` of the counterexample to
[Nesterov, Theorem 1.3.4][Nesterov]: the feasible set `{f₁ ≤ 0}` is `[-1, 0] ∪ {1}`. -/
def nesterovF1 (x : ℝ) : ℝ := x * (x + 1) * (x - 1) ^ 2

/-- The feasible set of the counterexample is `[-1, 0] ∪ {1}`. -/
theorem setOf_nesterovF1_nonpos : {x | nesterovF1 x ≤ 0} = Icc (-1) 0 ∪ {1} := by
  ext x
  simp only [nesterovF1, mem_ofPred_eq, mem_union, mem_Icc, mem_singleton_iff]
  constructor
  · intro h
    by_cases h1 : x = 1
    · exact Or.inr h1
    · have h2 : 0 < (x - 1) ^ 2 := by
        have : x - 1 ≠ 0 := sub_ne_zero.2 h1
        positivity
      have h3 : x * (x + 1) ≤ 0 := by
        by_contra h4
        push Not at h4
        nlinarith
      left
      constructor <;> nlinarith
  · rintro (⟨h1, h2⟩ | rfl)
    · have : x * (x + 1) ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (x - 1)]
    · norm_num

/-- The interior of the feasible set of the counterexample is `(-1, 0)`: the isolated feasible
point `1` is not interior. -/
theorem interior_setOf_nesterovF1_nonpos : interior {x | nesterovF1 x ≤ 0} = Ioo (-1) 0 := by
  rw [setOf_nesterovF1_nonpos, interior_union_isClosed_of_interior_empty isClosed_Icc
    (interior_singleton 1), interior_Icc]

/-- **[Nesterov, Theorem 1.3.4][Nesterov] is false as stated.** For `Q = ℝ`, the objective
`f₀ x = -x` and the constraint `f₁ x = x (x + 1) (x - 1)² ≤ 0`, the problem (1.3.5) has the
feasible set `[-1, 0] ∪ {1}` (`ConvexAnalysis.setOf_nesterovF1_nonpos`) with optimal value
`f* = -1`, attained at `1`; the Slater condition (1.3.11) holds (`f₁ (-1/2) < 0`), the interior of
the feasible set is `F₀ = (-1, 0)` (`ConvexAnalysis.interior_setOf_nesterovF1_nonpos`), and the
logarithmic barrier `F x = -log (-f₁ x)` of Nesterov's Example 1.3.4 is nonnegative on `F₀` and
tends to `∞` at the boundary points `-1` and `0` that `F₀` approaches; the auxiliary minima are
attained for every `t > 0`. Still, for every `t k → ∞` the optimal values
`Ψ*_k = inf_{F₀} (f₀ + F / t k)` tend to `inf_{F₀} f₀ = 0`, not to `f* = -1`.
The proof's step `inf_{F₀} f₀ = f*` needs the feasible set in the closure of `F₀`
(`ConvexAnalysis.tendsto_iInf_add_div_of_subset_closure`). -/
theorem not_tendsto_iInf_nesterovBarrier :
    IsMinOn (fun x : ℝ ↦ -x) {x | nesterovF1 x ≤ 0} 1 ∧ nesterovF1 1 ≤ 0 ∧
      nesterovF1 (-1 / 2) < 0 ∧
      (∀ x ∈ Ioo (-1 : ℝ) 0, 0 ≤ -Real.log (-nesterovF1 x)) ∧
      Tendsto (fun x ↦ -Real.log (-nesterovF1 x)) (𝓝[Ioo (-1) 0] (-1)) atTop ∧
      Tendsto (fun x ↦ -Real.log (-nesterovF1 x)) (𝓝[Ioo (-1) 0] 0) atTop ∧
      (∀ t : ℝ, 0 < t → ∃ x ∈ Ioo (-1 : ℝ) 0,
        IsMinOn (fun x ↦ -x + -Real.log (-nesterovF1 x) / t) (Ioo (-1) 0) x) ∧
      ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
        Tendsto (fun k ↦ ⨅ x : Ioo (-1 : ℝ) 0, -(x : ℝ) + -Real.log (-nesterovF1 x) / t k) atTop
          (𝓝 0) ∧
        ¬ Tendsto (fun k ↦ ⨅ x : Ioo (-1 : ℝ) 0, -(x : ℝ) + -Real.log (-nesterovF1 x) / t k)
          atTop (𝓝 (-1)) := by
  have hcont : Continuous fun x ↦ -nesterovF1 x := by unfold nesterovF1; fun_prop
  have hpos : ∀ x ∈ Ioo (-1 : ℝ) 0, 0 < -nesterovF1 x := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hx
    have : 0 < (x - 1) ^ 2 := by nlinarith
    simp only [nesterovF1]
    have : x * (x + 1) < 0 := by nlinarith
    nlinarith
  have hle1 : ∀ x ∈ Ioo (-1 : ℝ) 0, -nesterovF1 x ≤ 1 := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hx
    have h3 : -(x * (x + 1)) ≤ 1 / 4 := by nlinarith [sq_nonneg (x + 1 / 2)]
    have h4 : (x - 1) ^ 2 ≤ 4 := by nlinarith
    have h5 : 0 ≤ -(x * (x + 1)) := by nlinarith
    simp only [nesterovF1]
    nlinarith [mul_le_mul h3 h4 (sq_nonneg _) (by norm_num)]
  have hbar : ∀ x ∈ Ioo (-1 : ℝ) 0, 0 ≤ -Real.log (-nesterovF1 x) := fun x hx ↦
    neg_nonneg.2 (Real.log_nonpos (hpos x hx).le (hle1 x hx))
  -- the barrier tends to `∞` where `-f₁ → 0⁺`
  have hlim : ∀ a ∈ ({-1, 0} : Set ℝ),
      Tendsto (fun x ↦ -Real.log (-nesterovF1 x)) (𝓝[Ioo (-1) 0] a) atTop := by
    intro a ha
    have h0 : -nesterovF1 a = 0 := by
      rcases ha with rfl | rfl <;> norm_num [nesterovF1]
    have hc : Tendsto (fun x ↦ -nesterovF1 x) (𝓝[Ioo (-1) 0] a) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hpos⟩
      rw [← h0]
      exact (hcont.tendsto a).mono_left nhdsWithin_le_nhds
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hc)
  -- the auxiliary minima are attained (`ConvexAnalysis.exists_isMinOn_logBarrier`)
  have hstrict : strictFeasibleSet (fun (_ : Unit) x ↦ -nesterovF1 x) = Ioo (-1) 0 := by
    ext x
    refine ⟨fun h ↦ ?_, fun h _ ↦ hpos x h⟩
    have h1 := h ()
    simp only [nesterovF1] at h1
    have h2 : x * (x + 1) < 0 := by
      by_contra h3
      push Not at h3
      nlinarith [mul_nonneg h3 (sq_nonneg (x - 1))]
    constructor <;> nlinarith
  have hfeas : feasibleSet ∅ (fun (_ : Unit) x ↦ -nesterovF1 x) = {x | nesterovF1 x ≤ 0} := by
    ext x
    simp [feasibleSet]
  have hatt : ∀ t : ℝ, 0 < t → ∃ x ∈ Ioo (-1 : ℝ) 0,
      IsMinOn (fun x ↦ -x + -Real.log (-nesterovF1 x) / t) (Ioo (-1) 0) x := by
    intro t ht
    obtain ⟨x, hx, hmin⟩ := exists_isMinOn_logBarrier (f := fun x : ℝ ↦ -x)
      (c := fun (_ : Unit) x ↦ -nesterovF1 x) continuous_neg (fun _ ↦ hcont)
      (by rw [hfeas, setOf_nesterovF1_nonpos]; exact isCompact_Icc.union isCompact_singleton)
      (by rw [hstrict]; exact ⟨-1 / 2, by norm_num, by norm_num⟩) (one_div_pos.2 ht)
    rw [hstrict] at hx hmin
    have key : ∀ z, logBarrier (fun x : ℝ ↦ -x) (fun (_ : Unit) x ↦ -nesterovF1 x) (1 / t) z =
        -z + -Real.log (-nesterovF1 z) / t := fun z ↦ by
      simp [logBarrier]
      ring
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    have := hmin hy
    simp only [mem_ofPred_eq, key] at this
    exact this
  refine ⟨fun y hy ↦ ?_, by norm_num [nesterovF1], by norm_num [nesterovF1], hbar,
    hlim (-1) (by simp), hlim 0 (by simp), hatt, fun t ht ↦ ?_⟩
  · rw [setOf_nesterovF1_nonpos] at hy
    rcases hy with ⟨h1, h2⟩ | rfl
    · show -(1 : ℝ) ≤ -y; linarith
    · exact le_rfl
  · have hne : (Ioo (-1 : ℝ) 0).Nonempty := ⟨-1 / 2, by norm_num, by norm_num⟩
    have h := tendsto_iInf_add_div (f₀ := fun x : ℝ ↦ -x)
      (F := fun x ↦ -Real.log (-nesterovF1 x)) hne
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact neg_nonneg.2 hx.2.le⟩
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hbar x hx⟩ ht
    have : Nonempty (Ioo (-1 : ℝ) 0) := hne.to_subtype
    have hinf : ⨅ x : Ioo (-1 : ℝ) 0, -(x : ℝ) = (0 : ℝ) := by
      have hbdd : BddBelow ((fun x : ℝ ↦ -x) '' Ioo (-1) 0) :=
        ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact neg_nonneg.2 hx.2.le⟩
      rw [← (iInf_eq_iInf_of_subset_closure hne Ioo_subset_Icc_self
        (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)).symm.subset continuousOn_neg hbdd).2]
      have : Nonempty (Icc (-1 : ℝ) 0) := ⟨⟨0, by norm_num, le_rfl⟩⟩
      refine le_antisymm ?_ (le_ciInf fun x : Icc (-1 : ℝ) 0 ↦ neg_nonneg.2 x.2.2)
      exact (ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact neg_nonneg.2 x.2.2⟩
        (⟨0, by norm_num, le_rfl⟩ : Icc (-1 : ℝ) 0)).trans (by simp)
    rw [hinf] at h
    refine ⟨h, fun h' ↦ ?_⟩
    have := tendsto_nhds_unique h h'
    norm_num at this

end BarrierFunctionMethod

section PenaltyFunctionMethod

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- **The penalty function method** [Nesterov, Theorem 1.3.3][Nesterov]: for a closed set `Q`, a
continuous objective `f₀`, a continuous penalty `Φ ≥ 0` (vanishing exactly on the feasible set
`{Φ = 0}`, Nesterov's Definition 1.3.1), a global solution `x⋆` of `min f₀` on `Q ∩ {Φ = 0}`, a
bounded set `{x ∈ Q | f₀ x + t̄ Φ x ≤ f₀ x⋆}` and penalty coefficients `t k → ∞`, the global
minimizers `x k` of `f₀ + t k Φ` on `Q` satisfy `f₀ (x k) → f₀ x⋆` and `Φ (x k) → 0`; they have
cluster points, and every cluster point is a global solution. Nesterov's proof is correct; the step
`lim f₀ (x k) = f₀ x⋆` uses that all cluster points of the bounded sequence are optimal. The
coefficients need not increase, `t̄` need not be positive, the set need only be bounded within `Q`
(Nesterov: `S = {x ∈ ℝⁿ | f₀ x + t̄ Φ x ≤ f₀ x⋆}`), and `X` is any proper metric space
(Nesterov: `ℝⁿ`). -/
theorem tendsto_penaltyMethod {Q : Set X} {f₀ Φ : X → ℝ} {xstar : X} {tbar : ℝ} {t : ℕ → ℝ}
    {x : ℕ → X} (hQ : IsClosed Q) (hf : Continuous f₀) (hΦ : Continuous Φ) (hΦ0 : ∀ y, 0 ≤ Φ y)
    (hstar : xstar ∈ Q) (hΦstar : Φ xstar = 0) (hopt : ∀ y ∈ Q, Φ y = 0 → f₀ xstar ≤ f₀ y)
    (hS : Bornology.IsBounded {y | y ∈ Q ∧ f₀ y + tbar * Φ y ≤ f₀ xstar})
    (ht : Tendsto t atTop atTop)
    (hx : ∀ k, x k ∈ Q ∧ ∀ y ∈ Q, f₀ (x k) + t k * Φ (x k) ≤ f₀ y + t k * Φ y) :
    Tendsto (fun k ↦ f₀ (x k)) atTop (𝓝 (f₀ xstar)) ∧ Tendsto (fun k ↦ Φ (x k)) atTop (𝓝 0) ∧
      (∃ xhat, MapClusterPt xhat atTop x) ∧
      ∀ xhat, MapClusterPt xhat atTop x → xhat ∈ Q ∧ Φ xhat = 0 ∧ f₀ xhat = f₀ xstar := by
  set S := {y | y ∈ Q ∧ f₀ y + tbar * Φ y ≤ f₀ xstar}
  set K := closure S
  have hK : IsCompact K := hS.isCompact_closure
  -- `Ψ_k(x k) ≤ Ψ_k(x⋆) = f₀ x⋆`
  have hle : ∀ k, f₀ (x k) + t k * Φ (x k) ≤ f₀ xstar := fun k ↦ by
    simpa [hΦstar] using (hx k).2 xstar hstar
  have hS' : ∀ᶠ k in atTop, x k ∈ K := by
    filter_upwards [ht.eventually_ge_atTop tbar] with k hk
    refine subset_closure ?_
    have := hle k
    refine ⟨(hx k).1, ?_⟩
    nlinarith [hΦ0 (x k)]
  obtain ⟨m, hm⟩ := hK.bddBelow_image hf.continuousOn
  -- `Φ (x k) → 0`
  have hΦx : Tendsto (fun k ↦ Φ (x k)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ (f₀ xstar - m) / t k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    refine squeeze_zero' (.of_forall fun k ↦ hΦ0 _) ?_ h0
    filter_upwards [hS', ht.eventually_gt_atTop 0] with k hk htk
    rw [le_div_iff₀ htk]
    have := hm (mem_image_of_mem f₀ hk)
    linarith [hle k]
  have hfle : ∀ᶠ k in atTop, f₀ (x k) ≤ f₀ xstar := by
    filter_upwards [ht.eventually_ge_atTop 0] with k hk
    nlinarith [hle k, hΦ0 (x k)]
  -- cluster points are solutions
  have hcl : ∀ (l : Filter ℕ) xhat, l ≤ atTop → MapClusterPt xhat l x →
      xhat ∈ Q ∧ Φ xhat = 0 ∧ f₀ xstar ≤ f₀ xhat ∧ f₀ xhat ≤ f₀ xstar := by
    intro l xhat hl hcl
    have : (l ⊓ comap x (𝓝 xhat)).NeBot := MapClusterPt.neBot_inf_comap hcl
    have hl' : l ⊓ comap x (𝓝 xhat) ≤ atTop := inf_le_left.trans hl
    have hxl : Tendsto x (l ⊓ comap x (𝓝 xhat)) (𝓝 xhat) := tendsto_comap.mono_left inf_le_right
    have hmemQ : xhat ∈ Q := hQ.mem_of_tendsto hxl (.of_forall fun k ↦ (hx k).1)
    have hΦhat : Φ xhat = 0 :=
      tendsto_nhds_unique ((hΦ.tendsto xhat).comp hxl) (hΦx.mono_left hl')
    exact ⟨hmemQ, hΦhat, hopt xhat hmemQ hΦhat,
      le_of_tendsto ((hf.tendsto xhat).comp hxl) (hfle.filter_mono hl')⟩
  have hexists : ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop → ∃ xhat, MapClusterPt xhat l x := by
    intro l _ hl
    obtain ⟨xhat, -, h⟩ := hK.exists_mapClusterPt (tendsto_principal.2 (hS'.filter_mono hl))
    exact ⟨xhat, h⟩
  refine ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ hfle.mono fun k hk ↦ hk.trans_lt ha⟩, hΦx,
    hexists atTop le_rfl, fun xhat h ↦ ?_⟩
  · -- along the iterates with `f₀ (x k) ≤ a < f₀ x⋆`, a cluster point would beat `x⋆`
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    set l := atTop ⊓ 𝓟 {k | ¬ a < f₀ (x k)}
    have : l.NeBot := frequently_mem_iff_neBot.1 hcon
    obtain ⟨xhat, hxhat⟩ := hexists l inf_le_left
    obtain ⟨-, -, h1, -⟩ := hcl l xhat inf_le_left hxhat
    have : f₀ xhat ≤ a := (isClosed_le hf continuous_const).mem_of_mapClusterPt hxhat
      ((show ∀ᶠ k in l, ¬ a < f₀ (x k) from mem_inf_of_right (mem_principal_self _)).mono
        fun k hk ↦ le_of_not_gt hk)
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hcl atTop xhat le_rfl h
    exact ⟨h1, h2, le_antisymm h4 h3⟩

end PenaltyFunctionMethod

end ConvexAnalysis
