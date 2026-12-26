/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ProxCalculus
public import ConvexAnalysis.SeparableSum
public import ConvexAnalysis.SriQualification
public import ConvexAnalysis.UniformConvexity

/-!
# Dual-based proximal gradient methods

For `min_x f x + g (A x)` with a `σ`-strongly convex `f : H → EReal`, a proper lower semicontinuous
convex `g : K → EReal` and a continuous linear `A : H → K` between real Hilbert spaces, the smooth
part `F w = f* (A† w)` of the dual problem has a Lipschitz gradient, so the proximal gradient method
(ISTA) and its accelerated form (FISTA) apply to the dual problem. This file gives the two methods
in their primal form [Beck, Chapter 12][Beck], in which only the maximizers of `⟪·, A† v⟫ - f` and
the proximal operator of `L g` are evaluated, with the rates of the dual values and of the primal
sequence, and the versions for `min f + ∑ i, G i`. The methods are due to
[Beck and Teboulle][BeckTeboulle2014]; the unaccelerated one also to
[Combettes, Dũng and Vũ][CombettesDungVu2010].

## Main definitions

* `ConvexAnalysis.fenchelDual f g A`: the dual objective `q w = -f* (A† w) - g* (-w)`.
* `ConvexAnalysis.dualProxStep g A L v u`: the step
  `v - (1/L) A u + (1/L) prox_{L g} (A u - L v)`.
* `ConvexAnalysis.IsDualProxGradRun`, `ConvexAnalysis.IsFastDualProxGradRun`: the runs of the dual
  proximal gradient method and of its accelerated form.
* `ConvexAnalysis.diagCLM`: the diagonal map `x ↦ (x, …, x)` into the Hilbert sum.

## Main statements

The dual problem:

* `ConvexAnalysis.StrongConvexFun.exists_gradient_fenchelConjugate_adjoint`: `F` is real valued and
  convex with an `‖A‖² / σ`-Lipschitz gradient, `∇F(v) = A u` for the maximizer `u`.
* `ConvexAnalysis.StrongConvexFun.exists_iSup_fenchelDual_eq`: **zero duality gap** and a primal
  solution, with no qualification condition;
  `ConvexAnalysis.StrongConvexFun.existsUnique_isMinOn_add_comp`: the primal solution is unique.
* `ConvexAnalysis.StrongConvexFun.isMaxOn_fenchelDual_iff`: the dual solutions are the Kuhn–Tucker
  vectors `A† w ∈ ∂f x`, `-w ∈ ∂g (A x)`.
* `ConvexAnalysis.exists_isMaxOn_fenchelDual_of_zero_mem_strongRelativeInterior`,
  `ConvexAnalysis.exists_isMaxOn_fenchelDual_of_intrinsicInterior`: dual solutions with zero duality
  gap exist under a qualification condition.
* `ConvexAnalysis.StrongConvexFun.mul_norm_sq_add_fenchelDual_le`: the **primal–dual relation**
  `σ / 2 ‖x - u‖² + q v ≤ f x + g (A x)`, which turns dual accuracy into primal accuracy.

The methods:

* `ConvexAnalysis.StrongConvexFun.eq_proxGradStep_gradient_iff`: the proximal gradient step of the
  dual problem is `dualProxStep`; `ConvexAnalysis.IsDualProxGradRun.succ_eq_proxGradStep` and
  `ConvexAnalysis.IsFastDualProxGradRun.succ_eq_proxGradStep`: the methods are ISTA and FISTA.
* `ConvexAnalysis.StrongConvexFun.exists_isDualProxGradRun`,
  `ConvexAnalysis.StrongConvexFun.exists_isFastDualProxGradRun`: the runs exist.
* `ConvexAnalysis.IsDualProxGradRun.fenchelDual_le`,
  `ConvexAnalysis.IsFastDualProxGradRun.fenchelDual_le`: the rates of the dual values, against every
  comparison point.
* `ConvexAnalysis.IsDualProxGradRun.mul_norm_sq_add_fenchelDual_le`,
  `ConvexAnalysis.IsFastDualProxGradRun.mul_norm_sq_add_fenchelDual_le`: bounds for the primal error
  with any dual point.
* `ConvexAnalysis.IsDualProxGradRun.norm_sub_sq_le`,
  `ConvexAnalysis.IsFastDualProxGradRun.norm_sub_sq_le`: the **rates of the primal sequence**,
  `‖x (k + 1) - xs‖² ≤ L ‖y 0 - ys‖² / (σ (k + 1))` and `4 L ‖y 0 - ys‖² / (σ (k + 2)²)`.
* `ConvexAnalysis.IsDualProxGradRun.tendsto`, `ConvexAnalysis.IsFastDualProxGradRun.tendsto`: the
  primal sequences converge in norm even if the dual problem has no solution.

Several terms:

* `ConvexAnalysis.isDualProxGradRun_diagCLM_iff`,
  `ConvexAnalysis.isFastDualProxGradRun_diagCLM_iff`: for `min f + ∑ i, G i` every dual block takes
  a step with the proximal operator of its own term;
  `ConvexAnalysis.IsDualProxGradRun.norm_sub_sq_le_sum`,
  `ConvexAnalysis.IsFastDualProxGradRun.norm_sub_sq_le_sum`: the rates with `L ≥ p / σ`;
  `ConvexAnalysis.exists_dual_of_intrinsicInterior`: dual blocks exist.
* `ConvexAnalysis.IsFastDualProxGradRun.norm_sub_sq_le_two`: the accelerated method for two terms,
  which dualizes only one of them and has the step size `σ`.
* `ConvexAnalysis.hasSubgradientAt_norm_sub_sq_div_two_iff`,
  `ConvexAnalysis.hasSubgradientAt_norm_sub_sq_div_two_add_iff`: the subproblems for
  `f = ‖· - d‖² / 2` and `f = ‖· - d‖² / 2 + g` are `u = d + v` and `u = prox_g (d + v)`.

## Implementation notes

The maximizer `u` of the subproblem is given by the inclusion `A† v ∈ ∂f u`
(`ConvexAnalysis.IsProper.hasSubgradientAt_iff_isMaxOn`), so no choice of a maximizer and no
conjugate appears in the methods. The runs are predicates; nothing about `f` or `L` is part of them.
Beck numbers the primal sequence from `k = 1` in the rates, which is `k + 1` here.

A dual solution enters the primal rates as a vector `ys` with `A† ys ∈ ∂f xs` and `-ys ∈ ∂g (A xs)`,
so each application can supply it in its own way (for a polyhedron there is one without a condition
on relative interiors, see `DualProximalGradientExamples.lean`). The convergence theorems do without
a dual solution: the dual values converge to `sup q` because the rates hold against every point, and
`sup q` is the primal value because `f*` is finite and continuous. [Combettes, Dũng and
Vũ][CombettesDungVu2010] prove the convergence in norm for the unaccelerated method, with
relaxation and variable steps, under the qualification condition `0 ∈ sri (A (dom f) - dom g)`.
In return they allow steps up to `2 / ‖A‖²` for `σ = 1`, twice the range `1 / L ≤ σ / ‖A‖²` used
here, and summable errors in the evaluations, and they obtain weak convergence of the dual sequence
to a dual solution.

The accelerated method for two terms is another form of a method of
[Chambolle and Pock][ChambollePock2015] ([Beck, Section 12.5.4][Beck]). The block methods of
[Beck, Section 12.5.2][Beck] and their rates in [Beck, Section 12.5.3][Beck] need the block proximal
gradient method of [Beck, Chapter 11][Beck] and are not covered, except for their step
(`ConvexAnalysis.StrongConvexFun.eq_proxGradStep_gradient_block_iff`).

Mathlib has no proximal operators and no Fenchel duality. ReasBook
(<https://github.com/optpku/ReasBook>, branch `v4.30.0`) formalizes the chapter in finite
dimension, close to the text; nothing is adapted from it.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 12.
* [A. Beck, M. Teboulle, *A fast dual proximal gradient algorithm for convex minimization and
  applications*][BeckTeboulle2014], Oper. Res. Lett. 42 (2014), 1–6.
* [P. L. Combettes, Đinh Dũng, B. C. Vũ, *Dualization of signal recovery
  problems*][CombettesDungVu2010], Set-Valued Var. Anal. 18 (2010), 373–404.
* [A. Chambolle, T. Pock, *A remark on accelerated block coordinate descent for computing the
  proximity operators of a sum of convex functions*][ChambollePock2015], SMAI J. Comput. Math. 1
  (2015), 29–54.

## Tags

dual proximal gradient method, fast dual proximal gradient method, Fenchel dual, FISTA, primal–dual
relation, proximal operator, product space, operator splitting
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

section Maximizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal}

/-- **The conjugate subgradient theorem** for the maximizers in the conjugate, part of
[Beck, Corollary 4.21][Beck] (there for closed convex `f`): for a proper `f`, `u ∈ ∂f x` iff `x`
maximizes `y ↦ ⟪y, u⟫ - f y`. So an inclusion `A† v ∈ ∂f x` says that `x` solves the subproblem
`max_x ⟪x, A† v⟫ - f x` of the dual proximal gradient methods. -/
theorem IsProper.hasSubgradientAt_iff_isMaxOn (hp : IsProper f) {u x : H} :
    HasSubgradientAt f u x ↔ IsMaxOn (fun y ↦ ((⟪y, u⟫_ℝ : ℝ) : EReal) - f y) univ x := by
  constructor
  · intro h y _
    exact (inner_sub_le_fenchelConjugate f y u).trans_eq h.fenchelConjugate_eq
  · intro h
    obtain ⟨z, hz⟩ := hp.nonempty_effectiveDomain
    have hx : f x ≠ ⊤ := fun hx ↦ by
      have h1 : ((⟪z, u⟫_ℝ : ℝ) : EReal) - f z ≤ ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x := h (mem_univ z)
      rw [hx, EReal.sub_top, ← EReal.coe_toReal hz.ne (hp.bot_lt z).ne', ← EReal.coe_sub,
        le_bot_iff] at h1
      exact EReal.coe_ne_bot _ h1
    have hr := (EReal.coe_toReal hx (hp.bot_lt x).ne').symm
    refine (hasSubgradientAt_iff_fenchelConjugate_le hr).2 (iSup_le fun y ↦ ?_)
    rw [EReal.coe_sub, ← hr]
    exact h (mem_univ y)

end Maximizer

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {f : H → EReal} {g : K → EReal} {A : H →L[ℝ] K} {σ L : ℝ}

/-! ### The dual problem -/

section Dual

omit [CompleteSpace H] [CompleteSpace K] in
/-- A bound `‖A x‖² ≤ L ‖x‖²` gives `‖A‖² ≤ L`. -/
theorem opNorm_sq_le_of_forall_norm_sq_le (hL0 : 0 ≤ L) (hL : ∀ x, ‖A x‖ ^ 2 ≤ L * ‖x‖ ^ 2) :
    ‖A‖ ^ 2 ≤ L := by
  have h : ‖A‖ ≤ √L := A.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (A x)), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hL0]
    exact Real.sqrt_le_sqrt (by simpa using hL x)
  calc ‖A‖ ^ 2 ≤ √L ^ 2 := by gcongr
    _ = L := Real.sq_sqrt hL0

/-- The **Fenchel–Rockafellar dual objective** `q w = -f* (A† w) - g* (-w)` of the problem
`min_x f x + g (A x)` ([Beck, (12.4)][Beck]). -/
noncomputable def fenchelDual (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K) (w : K) : EReal :=
  -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)

/-- **Weak duality**: `q w ≤ f x + g (A x)`. -/
theorem fenchelDual_le (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K) (w : K) (x : H) :
    fenchelDual f g A w ≤ f x + g (A x) :=
  neg_fenchelConjugate_sub_le_add_comp f g A x w

/-- **The gradient of the smooth part of the dual objective** (part of
[Beck, Lemma 12.3 (a)][Beck]), with a shift `b`: for a strongly convex `f` and `A† v + b ∈ ∂f u`,
that is, if `u` maximizes `⟪·, A† v + b⟫ - f`, the function `w ↦ f* (A† w + b)` has the gradient
`A u` at `v`. The shift is needed for the steps of [Beck, Lemma 12.5][Beck]. -/
theorem StrongConvexFun.hasGradientAt_fenchelConjugate_adjoint_add (hf : StrongConvexFun σ f)
    (hσ : 0 < σ) {v : K} {b u : H} (hu : HasSubgradientAt f ((A†) v + b) u) :
    HasGradientAt (fun w ↦ (fenchelConjugate f ((A†) w + b)).toReal) (A u) v := by
  have h := hasGradientAt_comp_of_hasFDerivAt (N := fun w ↦ (A†) w + b)
    ((A†).hasFDerivAt.add_const b) (hf.hasGradientAt_fenchelConjugate hσ hu)
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-- **The Lipschitz constant of the gradient of the smooth part** (part of
[Beck, Lemma 12.3 (a)][Beck]): for a `σ`-strongly convex `f`, the maximizers `u`, `u'` of
`⟪·, A† v⟫ - f` and `⟪·, A† v'⟫ - f` satisfy `‖A u - A u'‖ ≤ ‖A‖² / σ ‖v - v'‖`. -/
theorem StrongConvexFun.norm_apply_sub_apply_le (hf : StrongConvexFun σ f) (hσ : 0 < σ)
    {v v' : K} {u u' : H} (hu : HasSubgradientAt f ((A†) v) u)
    (hu' : HasSubgradientAt f ((A†) v') u') : ‖A u - A u'‖ ≤ ‖A‖ ^ 2 / σ * ‖v - v'‖ := by
  have h1 := hf.norm_sub_le_of_hasSubgradientAt hσ hu hu'
  have h2 : ‖(A†) v - (A†) v'‖ ≤ ‖A‖ * ‖v - v'‖ := by
    rw [← map_sub, ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]
    exact (A†).le_opNorm _
  calc ‖A u - A u'‖ ≤ ‖A‖ * ‖u - u'‖ := by
        rw [← map_sub]
        exact A.le_opNorm _
    _ ≤ ‖A‖ * (σ⁻¹ * (‖A‖ * ‖v - v'‖)) := by gcongr; exact h1.trans (by gcongr)
    _ = ‖A‖ ^ 2 / σ * ‖v - v'‖ := by ring

/-- **The smooth part of the dual objective** [Beck, Lemma 12.3 (a)][Beck]: for a proper lower
semicontinuous `σ`-strongly convex `f`, the function `v ↦ f* (A† v)` is real valued and convex, and
it has a gradient `F'` that is `‖A‖² / σ`-Lipschitz, with `F' v = A u` for the maximizer `u` of
`⟪·, A† v⟫ - f`. -/
theorem StrongConvexFun.exists_gradient_fenchelConjugate_adjoint (hf : StrongConvexFun σ f)
    (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (A : H →L[ℝ] K) :
    ConvexOn ℝ univ (fun v ↦ (fenchelConjugate f ((A†) v)).toReal) ∧
      ∃ F' : K → K, (∀ v, HasGradientAt (fun w ↦ (fenchelConjugate f ((A†) w)).toReal) (F' v) v) ∧
        (∀ v w, ‖F' v - F' w‖ ≤ ‖A‖ ^ 2 / σ * ‖v - w‖) ∧
        ∀ v u, HasSubgradientAt f ((A†) v) u → F' v = A u := by
  choose X hX using hf.exists_hasSubgradientAt hσ hflsc hfp
  refine ⟨?_, fun v ↦ A (X ((A†) v)), fun v ↦ ?_, fun v w ↦ ?_, fun v u hu ↦ ?_⟩
  · rw [← convexFun_coe_iff]
    convert (convexFun_fenchelConjugate f).comp_linearMap (A† : K →L[ℝ] H).toLinearMap using 1
    funext v
    exact (hf.fenchelConjugate_eq_coe_toReal hσ hflsc hfp _).symm
  · simpa using hf.hasGradientAt_fenchelConjugate_adjoint_add hσ (b := 0) (v := v) (u := X ((A†) v))
      (by simpa using hX _)
  · exact hf.norm_apply_sub_apply_le hσ (hX _) (hX _)
  · have h := hf.norm_apply_sub_apply_le hσ (hX ((A†) v)) hu
    rw [sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **The primal–dual relation** [Beck, Lemma 12.7][Beck], in the form of a sharper weak duality:
for a `σ`-strongly convex `f` and the maximizer `u` of `⟪·, A† v⟫ - f`,
`σ / 2 ‖x - u‖² + q v ≤ f x + g (A x)` for every `x`. [Beck] states it for the minimizer `x` and
strong duality; no property of `g` is needed. -/
theorem StrongConvexFun.mul_norm_sq_add_fenchelDual_le (hf : StrongConvexFun σ f) (g : K → EReal)
    {v : K} {u : H} (hu : HasSubgradientAt f ((A†) v) u) (x : H) :
    ((σ / 2 * ‖x - u‖ ^ 2 : ℝ) : EReal) + fenchelDual f g A v ≤ f x + g (A x) := by
  obtain ⟨r, hr⟩ := hu.exists_coe
  have h1 := hf.add_inner_add_le hu x
  have h2 : ((⟪A x, -v⟫_ℝ : ℝ) : EReal) - fenchelConjugate g (-v) ≤ g (A x) := by
    rw [ereal_sub_le_comm]
    exact inner_sub_le_fenchelConjugate g (A x) (-v)
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [fenchelDual, hu.fenchelConjugate_eq, hr, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add,
    sub_eq_add_neg _ (fenchelConjugate g (-v)), sub_eq_add_neg _ (fenchelConjugate g (-v)),
    ← add_assoc, ← add_assoc, ← EReal.coe_add, ← EReal.coe_add]
  congr 2
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, map_sub, inner_sub_left]
  ring

/-- **Zero duality gap and a primal solution without a qualification condition**: for a proper
lower semicontinuous `σ`-strongly convex `f`, `σ > 0`, and a proper lower semicontinuous convex `g`,
some `x` satisfies `sup q = f x + g (A x)`; by weak duality it minimizes `f + g ∘ A`. The conjugate
`f*` is finite and continuous, so the strong duality theorem applies to the dual problem. The dual
problem need not have a solution; for that see
`ConvexAnalysis.exists_isMaxOn_fenchelDual_of_zero_mem_strongRelativeInterior`. If `f + g ∘ A` is
nowhere finite, both sides are `⊤`. -/
theorem StrongConvexFun.exists_iSup_fenchelDual_eq (hf : StrongConvexFun σ f) (hσ : 0 < σ)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (A : H →L[ℝ] K) :
    ∃ x, ⨆ w, fenchelDual f g A w = f x + g (A x) := by
  have hgcp := hgp.isProper_fenchelConjugate hg hglsc
  obtain ⟨w₀, hw₀⟩ := hgcp.nonempty_effectiveDomain
  obtain ⟨F', hF', -⟩ := hf.exists_hasGradientAt_fenchelConjugate hσ hflsc hfp
  have hreal := hf.fenchelConjugate_eq_coe_toReal hσ hflsc hfp
  have hev : ∀ᶠ z in 𝓝 ((A†) (-w₀)), fenchelConjugate f z ≤
      (((fenchelConjugate f ((A†) (-w₀))).toReal + 1 : ℝ) : EReal) := by
    filter_upwards [(hF' ((A†) (-w₀))).continuousAt.eventually_lt_const (lt_add_one _)] with z hz
    rw [hreal z]
    exact EReal.coe_le_coe_iff.2 hz.le
  have hGc : ConvexFun fun w ↦ fenchelConjugate g (-w) :=
    (convexFun_fenchelConjugate g).comp_linearMap (-LinearMap.id)
  obtain ⟨x, hx⟩ := exists_neg_fenchelConjugate_sub_eq_iInf_add_comp
    (f := fun w ↦ fenchelConjugate g (-w)) hGc (convexFun_fenchelConjugate f) (A†)
    (x₀ := -w₀) (by simpa [mem_effectiveDomain] using hw₀) hev
  rw [ContinuousLinearMap.adjoint_adjoint, fenchelConjugate_comp_neg,
    hg.fenchelConjugate_fenchelConjugate_eq hglsc hgp.ne_bot,
    (hf.convexFun hσ.le).fenchelConjugate_fenchelConjugate_eq hflsc hfp.ne_bot] at hx
  refine ⟨-x, ?_⟩
  have h1 : ⨆ w, fenchelDual f g A w =
      -⨅ w, (fenchelConjugate g (-w) + fenchelConjugate f ((A†) w)) := by
    rw [show ∀ a : K → EReal, -(⨅ w, a w) = ⨆ w, -a w from fun a ↦ EReal.negOrderIso.map_iInf a]
    refine iSup_congr fun w ↦ ?_
    rw [fenchelDual, EReal.neg_add (.inl (hgcp.bot_lt _).ne')
      (.inr (by rw [hreal]; exact EReal.coe_ne_bot _)), hreal, ← EReal.coe_neg]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_comm, ← EReal.coe_neg]
  rw [h1, ← hx, map_neg, sub_eq_add_neg, EReal.neg_add (.inr (by
    simpa using hfp.ne_bot (-x))) (.inl (by simpa using hgp.ne_bot (-A x))), neg_neg,
    sub_eq_add_neg, neg_neg, add_comm]

/-- **Zero duality gap at the minimizer**, without a qualification condition: if `x` minimizes
`f + g ∘ A`, then `sup q = f x + g (A x)`, for `f` and `g` as in
`ConvexAnalysis.StrongConvexFun.exists_iSup_fenchelDual_eq`. -/
theorem StrongConvexFun.iSup_fenchelDual_eq_of_isMinOn (hf : StrongConvexFun σ f) (hσ : 0 < σ)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x : H}
    (hx : IsMinOn (fun z ↦ f z + g (A z)) univ x) :
    ⨆ w, fenchelDual f g A w = f x + g (A x) := by
  obtain ⟨z, hz⟩ := hf.exists_iSup_fenchelDual_eq hσ hflsc hfp hg hglsc hgp A
  exact le_antisymm (iSup_le fun w ↦ fenchelDual_le f g A w x) (hz ▸ hx (mem_univ z))

omit [CompleteSpace K] in
/-- **Existence and uniqueness of the primal solution** (the remark after
[Beck, Assumption 12.1][Beck]): if `f + g ∘ A` is finite somewhere, it has exactly one minimizer. -/
theorem StrongConvexFun.existsUnique_isMinOn_add_comp (hf : StrongConvexFun σ f) (hσ : 0 < σ)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (h : ∃ x, f x + g (A x) < ⊤) :
    ∃! x, IsMinOn (fun z ↦ f z + g (A z)) univ x := by
  refine (hf.add_convexFun (hg.comp_linearMap A.toLinearMap) hfp.bot_lt
    fun x ↦ hgp.bot_lt _).existsUnique_isMinOn hσ ?_
    ⟨fun x ↦ EReal.bot_lt_add_iff.2 ⟨hfp.bot_lt x, hgp.bot_lt _⟩, h⟩
  exact LowerSemicontinuous.add_ereal hflsc (hglsc.comp A.continuous)

/-- **The dual solutions are the Kuhn–Tucker vectors**: for `f` and `g` as in
`ConvexAnalysis.StrongConvexFun.exists_iSup_fenchelDual_eq` and a minimizer `x` of `f + g ∘ A` with
a finite value, `w` maximizes the dual objective iff `A† w ∈ ∂f x` and `-w ∈ ∂g (A x)`. No
qualification condition is needed, but without one there may be no such `w`. -/
theorem StrongConvexFun.isMaxOn_fenchelDual_iff (hf : StrongConvexFun σ f) (hσ : 0 < σ)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x : H}
    (hx : IsMinOn (fun z ↦ f z + g (A z)) univ x) (hfin : f x + g (A x) < ⊤) {w : K} :
    IsMaxOn (fenchelDual f g A) univ w ↔
      HasSubgradientAt f ((A†) w) x ∧ HasSubgradientAt g (-w) (A x) := by
  have hbot : ⊥ < f x + g (A x) := EReal.bot_lt_add_iff.2 ⟨hfp.bot_lt x, hgp.bot_lt _⟩
  rw [hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq A
    (EReal.coe_toReal hfin.ne hbot.ne').symm, ← fenchelDual,
    ← hf.iSup_fenchelDual_eq_of_isMinOn hσ hflsc hfp hg hglsc hgp hx]
  constructor
  · intro h
    exact le_antisymm (le_iSup (fenchelDual f g A) w) (iSup_le fun v ↦ h (mem_univ v))
  · intro h v _
    exact (le_iSup (fenchelDual f g A) v).trans_eq h.symm

/-- **Strong duality with a dual solution** under the qualification condition
`0 ∈ sri (dom g - A (dom f))`, for lower semicontinuous convex `f` and `g`: some `w` maximizes the
dual objective, and `q w` is the optimal value of the primal problem. This is more general than
[Beck, Theorem 12.2][Beck], whose condition implies this one in finite dimension
(`ConvexAnalysis.exists_isMaxOn_fenchelDual_of_intrinsicInterior`). -/
theorem exists_isMaxOn_fenchelDual_of_zero_mem_strongRelativeInterior (hf : ConvexFun f)
    (hg : ConvexFun g) (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - A '' effectiveDomain f)) :
    ∃ w, IsMaxOn (fenchelDual f g A) univ w ∧ fenchelDual f g A w = ⨅ x, f x + g (A x) := by
  obtain ⟨w, hw⟩ :=
    exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior hf hg
      hflsc hglsc A h
  exact ⟨w, fun v _ ↦ (le_iInf fun x ↦ fenchelDual_le f g A v x).trans_eq hw.symm, hw⟩

/-- **Strong duality with a dual solution in finite dimension**, more general than
[Beck, Theorem 12.2][Beck]: it is enough that `A` maps a relative interior point of `dom f` to a
relative interior point of `dom g`; neither strong convexity nor properness is needed. -/
theorem exists_isMaxOn_fenchelDual_of_intrinsicInterior [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ K] (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) {x : H} (hx : x ∈ intrinsicInterior ℝ (effectiveDomain f))
    (hAx : A x ∈ intrinsicInterior ℝ (effectiveDomain g)) :
    ∃ w, IsMaxOn (fenchelDual f g A) univ w ∧ fenchelDual f g A w = ⨅ x, f x + g (A x) :=
  exists_isMaxOn_fenchelDual_of_zero_mem_strongRelativeInterior hf hg hflsc hglsc
    (zero_mem_strongRelativeInterior_sub_image_of_intrinsicInterior_image A
      hf.convex_effectiveDomain hg.convex_effectiveDomain ⟨A x, hAx, x, hx, rfl⟩)

end Dual

/-! ### The step -/

section Step

/-- **The dual proximal gradient step in primal form**, part of [Beck, Lemma 12.5][Beck]:
`v - (1/L) A u + (1/L) prox_{L g} (A u - L v)`. With `u` the maximizer of `⟪·, A† v⟫ - f` it is a
proximal gradient step with step size `1 / L` for the dual problem; it uses `f` only through `u`,
and `prox_{L g}` instead of the conjugate `g*`. -/
noncomputable def dualProxStep (g : K → EReal) (A : H →L[ℝ] K) (L : ℝ) (v : K) (u : H) : K :=
  v - L⁻¹ • A u + L⁻¹ • prox (fun z ↦ (L : EReal) * g z) (A u - L • v)

/-- **The nonsmooth part of the dual objective** [Beck, Lemma 12.3 (b)][Beck]: the function
`w ↦ g* (-w)` is convex, lower semicontinuous and proper. -/
theorem fenchelConjugate_neg_properties (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) :
    ConvexFun (fun w ↦ fenchelConjugate g (-w)) ∧
      LowerSemicontinuous (fun w ↦ fenchelConjugate g (-w)) ∧
        IsProper fun w ↦ fenchelConjugate g (-w) := by
  refine ⟨(convexFun_fenchelConjugate g).comp_linearMap (-LinearMap.id),
    (lowerSemicontinuous_fenchelConjugate g).comp continuous_neg, fun w ↦ ?_, ?_⟩
  · exact (hgp.isProper_fenchelConjugate hg hglsc).bot_lt _
  · obtain ⟨w, hw⟩ := (hgp.isProper_fenchelConjugate hg hglsc).nonempty_effectiveDomain
    exact ⟨-w, by simpa using hw⟩

/-- **The proximal step for the conjugate**, the identity behind [Beck, Lemma 12.5][Beck]:
`prox_{(1/L) g* (-·)} (v - a / L) = v - a / L + (1/L) prox_{L g} (a - L v)`. -/
theorem ConvexFun.prox_inv_mul_fenchelConjugate_neg (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL : 0 < L) (v a : K) :
    prox (fun w ↦ ((L⁻¹ : ℝ) : EReal) * fenchelConjugate g (-w)) (v - L⁻¹ • a) =
      v - L⁻¹ • a + L⁻¹ • prox (fun z ↦ (L : EReal) * g z) (a - L • v) := by
  have h := ConvexFun.prox_comp_neg (f := fun w ↦ ((L⁻¹ : ℝ) : EReal) * fenchelConjugate g w)
    ((convexFun_fenchelConjugate g).const_mul (inv_nonneg.2 hL.le))
    ((hgp.isProper_fenchelConjugate hg hglsc).const_mul (inv_pos.2 hL)) (v - L⁻¹ • a)
  rw [h, show -(v - L⁻¹ • a) = L⁻¹ • (a - L • v) by
    rw [smul_sub, inv_smul_smul₀ hL.ne', neg_sub], hg.prox_inv_mul_fenchelConjugate hglsc hgp hL,
    smul_sub, smul_sub, inv_smul_smul₀ hL.ne']
  abel

omit [CompleteSpace H] in
/-- The dual proximal gradient step is the proximal gradient step of the dual problem, for every
map `F'` with `F' v = A u`. -/
theorem proxGradStep_eq_dualProxStep (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hL : 0 < L) {F' : K → K} {v : K} {u : H} (h : F' v = A u) :
    proxGradStep F' (fun w ↦ fenchelConjugate g (-w)) L⁻¹ v = dualProxStep g A L v u := by
  rw [proxGradStep, h, hg.prox_inv_mul_fenchelConjugate_neg hglsc hgp hL, dualProxStep]

/-- **The proximal gradient step of the dual problem in primal form** [Beck, Lemma 12.5][Beck],
where `F w = f* (A† w + b)` and `G w = g* (-w)`: if `u` maximizes `⟪·, A† v + b⟫ - f`, then
`y = prox_{(1/L) G} (v - (1/L) ∇F(v))` iff
`y = v - (1/L) A u + (1/L) prox_{L g} (A u - L v)`. The maximizer exists for proper lower
semicontinuous `f` (`ConvexAnalysis.StrongConvexFun.exists_hasSubgradientAt`). -/
theorem StrongConvexFun.eq_proxGradStep_gradient_iff (hf : StrongConvexFun σ f) (hσ : 0 < σ)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL : 0 < L) {y v : K}
    {b u : H} (hu : HasSubgradientAt f ((A†) v + b) u) :
    y = proxGradStep (gradient fun w ↦ (fenchelConjugate f ((A†) w + b)).toReal)
        (fun w ↦ fenchelConjugate g (-w)) L⁻¹ v ↔
      y = dualProxStep g A L v u := by
  rw [proxGradStep_eq_dualProxStep hg hglsc hgp hL
    (hf.hasGradientAt_fenchelConjugate_adjoint_add hσ hu).gradient]

end Step

/-! ### The dual proximal gradient method -/

section Method

variable {t : ℕ → ℝ} {x u : ℕ → H} {y w : ℕ → K} {xs : H} {ys : K}

/-- A run of the **dual proximal gradient method** in primal form
([Beck, Section 12.2][Beck]): `x k` maximizes `⟪·, A† (y k)⟫ - f`
(written `A† (y k) ∈ ∂f (x k)`, see `ConvexAnalysis.IsProper.hasSubgradientAt_iff_isMaxOn`) and
`y (k + 1) = y k - (1/L) A (x k) + (1/L) prox_{L g} (A (x k) - L y k)`. -/
structure IsDualProxGradRun (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K) (L : ℝ) (x : ℕ → H)
    (y : ℕ → K) : Prop where
  /-- `x k` solves the subproblem for `y k`. -/
  subgradient : ∀ k, HasSubgradientAt f ((A†) (y k)) (x k)
  /-- The dual step. -/
  step : ∀ k, y (k + 1) = dualProxStep g A L (y k) (x k)

/-- A run of the **fast dual proximal gradient method** in primal form (the accelerated method of
[Beck, Section 12.3][Beck]) with momentum weights `t`: `w 0 = y 0`, `u k` maximizes
`⟪·, A† (w k)⟫ - f`, `y (k + 1)` is the dual step from `w k`, and
`w (k + 1) = y (k + 1) + ((t k - 1) / t (k + 1)) (y (k + 1) - y k)`. The primal sequence of the rate
theorems is a second one, `A† (y k) ∈ ∂f (x k)`; the method does not use it. -/
structure IsFastDualProxGradRun (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K) (L : ℝ)
    (t : ℕ → ℝ) (u : ℕ → H) (y w : ℕ → K) : Prop where
  /-- The extrapolated sequence starts at `y 0`. -/
  init : w 0 = y 0
  /-- `u k` solves the subproblem for `w k`. -/
  subgradient : ∀ k, HasSubgradientAt f ((A†) (w k)) (u k)
  /-- The dual step. -/
  step : ∀ k, y (k + 1) = dualProxStep g A L (w k) (u k)
  /-- The extrapolation. -/
  extrapolation : ∀ k, w (k + 1) = y (k + 1) + ((t k - 1) / t (k + 1)) • (y (k + 1) - y k)

/-- The dual proximal gradient method can be run from every starting point. -/
theorem StrongConvexFun.exists_isDualProxGradRun (hf : StrongConvexFun σ f) (hσ : 0 < σ)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (g : K → EReal) (A : H →L[ℝ] K) (L : ℝ)
    (y₀ : K) : ∃ x y, y 0 = y₀ ∧ IsDualProxGradRun f g A L x y := by
  choose X hX using hf.exists_hasSubgradientAt hσ hflsc hfp
  let y : ℕ → K := fun k ↦ Nat.rec y₀ (fun _ v ↦ dualProxStep g A L v (X ((A†) v))) k
  exact ⟨fun k ↦ X ((A†) (y k)), y, rfl, fun k ↦ hX _, fun k ↦ rfl⟩

/-- The fast dual proximal gradient method can be run from every starting point and with all
weights, and its primal sequence exists. -/
theorem StrongConvexFun.exists_isFastDualProxGradRun (hf : StrongConvexFun σ f) (hσ : 0 < σ)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (g : K → EReal) (A : H →L[ℝ] K) (L : ℝ)
    (t : ℕ → ℝ) (y₀ : K) :
    ∃ (u : ℕ → H) (y w : ℕ → K) (x : ℕ → H), y 0 = y₀ ∧ IsFastDualProxGradRun f g A L t u y w ∧
      ∀ k, HasSubgradientAt f ((A†) (y k)) (x k) := by
  choose X hX using hf.exists_hasSubgradientAt hσ hflsc hfp
  let D : K → K := fun v ↦ dualProxStep g A L v (X ((A†) v))
  let s : ℕ → K × K := fun k ↦ Nat.rec (y₀, y₀)
    (fun k p ↦ (D p.2, D p.2 + ((t k - 1) / t (k + 1)) • (D p.2 - p.1))) k
  exact ⟨fun k ↦ X ((A†) (s k).2), fun k ↦ (s k).1, fun k ↦ (s k).2, fun k ↦ X ((A†) (s k).1),
    rfl, ⟨rfl, fun k ↦ hX _, fun k ↦ rfl, fun k ↦ rfl⟩, fun k ↦ hX _⟩

/-- **The method is ISTA for the dual problem**: along a run, `y (k + 1)` is the proximal gradient
step from `y k` for `F w = f* (A† w)` and `G w = g* (-w)` with step size `1 / L`, for every map `F'`
as in `ConvexAnalysis.StrongConvexFun.exists_gradient_fenchelConjugate_adjoint`. So all results on
the proximal gradient method (`ConvexAnalysis.ista_rate`, convergence of the iterates) apply. -/
theorem IsDualProxGradRun.succ_eq_proxGradStep (h : IsDualProxGradRun f g A L x y)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL : 0 < L)
    {F' : K → K} (hF' : ∀ v u, HasSubgradientAt f ((A†) v) u → F' v = A u) (k : ℕ) :
    y (k + 1) = proxGradStep F' (fun w ↦ fenchelConjugate g (-w)) L⁻¹ (y k) := by
  rw [h.step, proxGradStep_eq_dualProxStep hg hglsc hgp hL (hF' _ _ (h.subgradient k))]

/-- **The fast method is FISTA for the dual problem**: along a run, `y (k + 1)` is the proximal
gradient step from `w k`; compare `ConvexAnalysis.IsDualProxGradRun.succ_eq_proxGradStep`. -/
theorem IsFastDualProxGradRun.succ_eq_proxGradStep (h : IsFastDualProxGradRun f g A L t u y w)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL : 0 < L)
    {F' : K → K} (hF' : ∀ v u, HasSubgradientAt f ((A†) v) u → F' v = A u) (k : ℕ) :
    y (k + 1) = proxGradStep F' (fun w ↦ fenchelConjugate g (-w)) L⁻¹ (w k) := by
  rw [h.step, proxGradStep_eq_dualProxStep hg hglsc hgp hL (hF' _ _ (h.subgradient k))]

/-- From a rate theorem for the dual problem as a minimization problem to `fenchelDual`. -/
private theorem fenchelDual_le_add_of_rate (hreal : ∀ v, fenchelConjugate f v =
      ((fenchelConjugate f v).toReal : EReal)) (hgp : IsProper fun w ↦ fenchelConjugate g (-w))
    {v z : K} {B : ℝ} (h : ∀ s : ℝ, fenchelConjugate g (-z) = s →
      ∃ r : ℝ, fenchelConjugate g (-v) = r ∧ (fenchelConjugate f ((A†) v)).toReal + r -
        ((fenchelConjugate f ((A†) z)).toReal + s) ≤ B) :
    fenchelDual f g A z ≤ fenchelDual f g A v + B := by
  by_cases hz : fenchelConjugate g (-z) = ⊤
  · rw [fenchelDual, hz, EReal.sub_top]
    exact bot_le
  obtain ⟨r, hr, h1⟩ := h _ (EReal.coe_toReal hz (hgp.bot_lt z).ne').symm
  rw [fenchelDual, fenchelDual, hr, ← EReal.coe_toReal hz (hgp.bot_lt z).ne', hreal, hreal ((A†) v),
    ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith

/-- **Rate of the dual proximal gradient method, dual objective** [Beck, Theorem 12.4][Beck]: with
`q` the dual objective and `L ≥ ‖A‖² / σ`, `q z ≤ q (y (k + 1)) + L ‖y 0 - z‖² / (2 (k + 1))`. Beck
states it for a dual solution `z`; here `z` is any point, and the dual problem need not have a
solution. -/
theorem IsDualProxGradRun.fenchelDual_le (h : IsDualProxGradRun f g A L x y)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L) (z : K)
    (k : ℕ) :
    fenchelDual f g A z ≤
      fenchelDual f g A (y (k + 1)) + ((L * ‖y 0 - z‖ ^ 2 / (2 * (k + 1)) : ℝ) : EReal) := by
  have hfp := (h.subgradient 0).isProper
  obtain ⟨hF, F', hF', hLip, hF'A⟩ :=
    hf.exists_gradient_fenchelConjugate_adjoint hσ hflsc hfp A
  obtain ⟨hG, hGlsc, hGp⟩ := fenchelConjugate_neg_properties hg hglsc hgp
  refine fenchelDual_le_add_of_rate (hf.fenchelConjugate_eq_coe_toReal hσ hflsc hfp) hGp
    fun s hs ↦ ?_
  obtain ⟨r, hr, h1⟩ := ista_rate hF hF' hLip hG hGlsc hGp (inv_pos.2 hL0)
    (by rw [inv_mul_le_iff₀ hL0, mul_one]; exact hL)
    (h.succ_eq_proxGradStep hg hglsc hgp hL0 hF'A) hs k
  refine ⟨r, hr, h1.trans_eq ?_⟩
  field_simp

/-- **Rate of the fast dual proximal gradient method, dual objective**
[Beck, Theorem 12.9][Beck]: with the Beck–Teboulle weights and `L ≥ ‖A‖² / σ`,
`q z ≤ q (y (k + 1)) + 2 L ‖y 0 - z‖² / (k + 2)²`. Beck states it for a dual solution `z`; here `z`
is any point, and the dual problem need not have a solution. -/
theorem IsFastDualProxGradRun.fenchelDual_le (h : IsFastDualProxGradRun f g A L t u y w)
    (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L) (z : K)
    (k : ℕ) :
    fenchelDual f g A z ≤ fenchelDual f g A (y (k + 1)) +
      ((2 * L * ‖y 0 - z‖ ^ 2 / ((k : ℝ) + 2) ^ 2 : ℝ) : EReal) := by
  have hfp := (h.subgradient 0).isProper
  obtain ⟨hF, F', hF', hLip, hF'A⟩ :=
    hf.exists_gradient_fenchelConjugate_adjoint hσ hflsc hfp A
  obtain ⟨hG, hGlsc, hGp⟩ := fenchelConjugate_neg_properties hg hglsc hgp
  exact fenchelDual_le_add_of_rate (hf.fenchelConjugate_eq_coe_toReal hσ hflsc hfp) hGp
    fun s hs ↦ fista_rate_beckTeboulle_of_mem_dom hF hF' hL0
      (fun v v' ↦ (hLip v v').trans (by gcongr)) hG hGlsc hGp ht0 ht h.init
      (h.succ_eq_proxGradStep hg hglsc hgp hL0 hF'A) h.extrapolation hs k

/-- The primal–dual relation together with a bound for the dual values. -/
private theorem mul_norm_sq_add_le_of_fenchelDual_le (hf : StrongConvexFun σ f) {v z : K} {u : H}
    (hu : HasSubgradientAt f ((A†) v) u) {B : ℝ}
    (h : fenchelDual f g A z ≤ fenchelDual f g A v + B) (p : H) :
    ((σ / 2 * ‖p - u‖ ^ 2 : ℝ) : EReal) + fenchelDual f g A z ≤ f p + g (A p) + B :=
  calc _ ≤ ((σ / 2 * ‖p - u‖ ^ 2 : ℝ) : EReal) + (fenchelDual f g A v + B) :=
        add_le_add le_rfl h
    _ = ((σ / 2 * ‖p - u‖ ^ 2 : ℝ) : EReal) + fenchelDual f g A v + B := (add_assoc _ _ _).symm
    _ ≤ _ := add_le_add (hf.mul_norm_sq_add_fenchelDual_le g hu p) le_rfl

/-- **The primal error of the dual proximal gradient method, bounded with any dual point `z`**: for
`L ≥ ‖A‖² / σ` and every `p`,
`σ / 2 ‖p - x (k + 1)‖² + q z ≤ f p + g (A p) + L ‖y 0 - z‖² / (2 (k + 1))`. So a dual point whose
value is close to the optimal value gives an explicit bound even if the dual problem has no
solution; for a dual solution `z` this is the rate
`ConvexAnalysis.IsDualProxGradRun.norm_sub_sq_le`. -/
theorem IsDualProxGradRun.mul_norm_sq_add_fenchelDual_le (h : IsDualProxGradRun f g A L x y)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L) (p : H)
    (z : K) (k : ℕ) :
    ((σ / 2 * ‖p - x (k + 1)‖ ^ 2 : ℝ) : EReal) + fenchelDual f g A z ≤
      f p + g (A p) + ((L * ‖y 0 - z‖ ^ 2 / (2 * (k + 1)) : ℝ) : EReal) :=
  mul_norm_sq_add_le_of_fenchelDual_le hf (h.subgradient (k + 1))
    (h.fenchelDual_le hf hσ hflsc hg hglsc hgp hL0 hL z k) p

/-- **The primal error of the fast dual proximal gradient method, bounded with any dual point `z`**:
compare `ConvexAnalysis.IsDualProxGradRun.mul_norm_sq_add_fenchelDual_le`; the last term is
`2 L ‖y 0 - z‖² / (k + 2)²`. -/
theorem IsFastDualProxGradRun.mul_norm_sq_add_fenchelDual_le
    (h : IsFastDualProxGradRun f g A L t u y w)
    (hx : ∀ k, HasSubgradientAt f ((A†) (y k)) (x k)) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L) (p : H)
    (z : K) (k : ℕ) :
    ((σ / 2 * ‖p - x (k + 1)‖ ^ 2 : ℝ) : EReal) + fenchelDual f g A z ≤
      f p + g (A p) + ((2 * L * ‖y 0 - z‖ ^ 2 / ((k : ℝ) + 2) ^ 2 : ℝ) : EReal) :=
  mul_norm_sq_add_le_of_fenchelDual_le hf (hx (k + 1))
    (h.fenchelDual_le ht0 ht hf hσ hflsc hg hglsc hgp hL0 hL z k) p

/-- For a dual solution `ys` the values in the bounds above cancel. -/
private theorem norm_sub_sq_le_of_mul_norm_sq_add_le (hfxs : HasSubgradientAt f ((A†) ys) xs)
    (hgxs : HasSubgradientAt g (-ys) (A xs)) {p : H} {B : ℝ}
    (h : ((σ / 2 * ‖xs - p‖ ^ 2 : ℝ) : EReal) + fenchelDual f g A ys ≤ f xs + g (A xs) + B) :
    σ / 2 * ‖p - xs‖ ^ 2 ≤ B := by
  obtain ⟨a, ha⟩ := hfxs.exists_coe
  obtain ⟨b, hb⟩ := hgxs.exists_coe
  have hq : fenchelDual f g A ys = f xs + g (A xs) :=
    (hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq A
      (r := a + b) (by rw [ha, hb, EReal.coe_add])).1 ⟨hfxs, hgxs⟩
  rw [hq, ha, hb, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [norm_sub_rev]
  linarith

/-- **Rate of the dual proximal gradient method, primal sequence** [Beck, Theorem 12.8][Beck]: for a
primal solution `xs` and a dual solution `ys`, given as `A† ys ∈ ∂f xs` and `-ys ∈ ∂g (A xs)`
(`ConvexAnalysis.StrongConvexFun.isMaxOn_fenchelDual_iff`), and `L ≥ ‖A‖² / σ`,
`‖x (k + 1) - xs‖² ≤ L ‖y 0 - ys‖² / (σ (k + 1))`. -/
theorem IsDualProxGradRun.norm_sub_sq_le (h : IsDualProxGradRun f g A L x y)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L)
    (hfxs : HasSubgradientAt f ((A†) ys) xs) (hgxs : HasSubgradientAt g (-ys) (A xs)) (k : ℕ) :
    ‖x (k + 1) - xs‖ ^ 2 ≤ L * ‖y 0 - ys‖ ^ 2 / (σ * (k + 1)) := by
  have h1 := norm_sub_sq_le_of_mul_norm_sq_add_le hfxs hgxs
    (h.mul_norm_sq_add_fenchelDual_le hf hσ hflsc hg hglsc hgxs.isProper hL0 hL xs ys k)
  rw [le_div_iff₀ (by positivity)] at h1 ⊢
  nlinarith

/-- **Rate of the fast dual proximal gradient method, primal sequence**
[Beck, Theorem 12.10][Beck]: for a primal solution `xs` and a dual solution `ys`, given as in
`ConvexAnalysis.IsDualProxGradRun.norm_sub_sq_le`, the Beck–Teboulle weights and `L ≥ ‖A‖² / σ`, the
maximizers `x k` of `⟪·, A† (y k)⟫ - f` satisfy
`‖x (k + 1) - xs‖² ≤ 4 L ‖y 0 - ys‖² / (σ (k + 2)²)`. -/
theorem IsFastDualProxGradRun.norm_sub_sq_le (h : IsFastDualProxGradRun f g A L t u y w)
    (hx : ∀ k, HasSubgradientAt f ((A†) (y k)) (x k)) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L)
    (hfxs : HasSubgradientAt f ((A†) ys) xs) (hgxs : HasSubgradientAt g (-ys) (A xs)) (k : ℕ) :
    ‖x (k + 1) - xs‖ ^ 2 ≤ 4 * L * ‖y 0 - ys‖ ^ 2 / (σ * ((k : ℝ) + 2) ^ 2) := by
  have h1 := norm_sub_sq_le_of_mul_norm_sq_add_le hfxs hgxs
    (h.mul_norm_sq_add_fenchelDual_le hx ht0 ht hf hσ hflsc hg hglsc hgxs.isProper hL0 hL xs ys k)
  rw [le_div_iff₀ (by positivity)] at h1 ⊢
  nlinarith

/-- If `q z ≤ q (y (k + 1)) + c k` for every `z`, with `c k → 0` depending on `z`, then
`q (y k) → sup q`. -/
private theorem tendsto_fenchelDual_of_le {c : K → ℕ → ℝ} (hc : ∀ z, Tendsto (c z) atTop (𝓝 0))
    (h : ∀ z k, fenchelDual f g A z ≤ fenchelDual f g A (y (k + 1)) + (c z k : EReal)) :
    Tendsto (fun k ↦ fenchelDual f g A (y k)) atTop (𝓝 (⨆ w, fenchelDual f g A w)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun k ↦
    (le_iSup (fenchelDual f g A) _).trans_lt ha⟩
  obtain ⟨z, hz⟩ := lt_iSup_iff.1 ha
  obtain ⟨b, hab, hbz⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  obtain ⟨b', hbb', hbz'⟩ := EReal.lt_iff_exists_real_btwn.1 hbz
  have hpos : 0 < b' - b := sub_pos.2 (EReal.coe_lt_coe_iff.1 hbb')
  filter_upwards [(hc z).eventually_lt_const hpos] with k hk
  have h1 := hbz'.le.trans (h z k)
  refine hab.trans_le ?_
  by_contra hcon
  rw [not_le] at hcon
  have h2 : fenchelDual f g A (y (k + 1)) + (c z k : EReal) ≤ (b : EReal) + (c z k : EReal) :=
    add_le_add hcon.le le_rfl
  rw [← EReal.coe_add] at h2
  linarith [EReal.coe_le_coe_iff.1 (h1.trans h2)]

/-- If `q (y k) → sup q`, the primal points of `y k` converge to the minimizer. -/
theorem StrongConvexFun.tendsto_of_tendsto_fenchelDual (hf : StrongConvexFun σ f) (hσ : 0 < σ)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hx : ∀ k, HasSubgradientAt f ((A†) (y k)) (x k))
    (h : Tendsto (fun k ↦ fenchelDual f g A (y k)) atTop (𝓝 (⨆ w, fenchelDual f g A w)))
    (hxs : IsMinOn (fun z ↦ f z + g (A z)) univ xs) (hfin : f xs + g (A xs) < ⊤) :
    Tendsto x atTop (𝓝 xs) := by
  have hfp := (hx 0).isProper
  have hbot : ⊥ < f xs + g (A xs) := EReal.bot_lt_add_iff.2 ⟨hfp.bot_lt xs, hgp.bot_lt _⟩
  rw [hf.iSup_fenchelDual_eq_of_isMinOn hσ hflsc hfp hg hglsc hgp hxs] at h
  have hP := EReal.coe_toReal hfin.ne hbot.ne'
  set P := (f xs + g (A xs)).toReal
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hlt : ((P - σ / 2 * ε ^ 2 : ℝ) : EReal) < f xs + g (A xs) := by
    rw [← hP, EReal.coe_lt_coe_iff]
    have := mul_pos hσ (pow_pos hε 2)
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_const_lt hlt)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h2 := hN k hk.le
  have h3 := hf.mul_norm_sq_add_fenchelDual_le g (hx k) xs
  have hv : fenchelDual f g A (y k) ≠ ⊤ := fun hv ↦ by
    rw [hv, EReal.coe_add_top, top_le_iff] at h3
    exact hfin.ne h3
  have hv' := (bot_lt_of_lt h2).ne'
  rw [← EReal.coe_toReal hv hv'] at h2 h3
  rw [← hP, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
  have h4 := EReal.coe_lt_coe_iff.1 h2
  rw [dist_comm, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  nlinarith

private theorem tendsto_div_two_mul_succ (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)

private theorem tendsto_div_add_two_sq (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c / ((k : ℝ) + 2) ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))

/-- **Convergence of the dual proximal gradient method without a dual solution**: for
`L ≥ ‖A‖² / σ` the dual values converge to the optimal value of the dual problem. -/
theorem IsDualProxGradRun.tendsto_fenchelDual (h : IsDualProxGradRun f g A L x y)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L) :
    Tendsto (fun k ↦ fenchelDual f g A (y k)) atTop (𝓝 (⨆ w, fenchelDual f g A w)) :=
  tendsto_fenchelDual_of_le (fun z ↦ tendsto_div_two_mul_succ (L * ‖y 0 - z‖ ^ 2))
    fun z k ↦ h.fenchelDual_le hf hσ hflsc hg hglsc hgp hL0 hL z k

/-- **Convergence of the primal sequence without a dual solution**: for `L ≥ ‖A‖² / σ` the points
`x k` of the dual proximal gradient method converge in norm to the minimizer `xs` of `f + g ∘ A`, if
its value is finite. No qualification condition is needed. -/
theorem IsDualProxGradRun.tendsto (h : IsDualProxGradRun f g A L x y)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L)
    (hxs : IsMinOn (fun z ↦ f z + g (A z)) univ xs) (hfin : f xs + g (A xs) < ⊤) :
    Tendsto x atTop (𝓝 xs) :=
  hf.tendsto_of_tendsto_fenchelDual hσ hflsc hg hglsc hgp h.subgradient
    (h.tendsto_fenchelDual hf hσ hflsc hg hglsc hgp hL0 hL) hxs hfin

/-- The dual values of the fast dual proximal gradient method converge to the optimal value of the
dual problem, which need not have a solution. -/
theorem IsFastDualProxGradRun.tendsto_fenchelDual (h : IsFastDualProxGradRun f g A L t u y w)
    (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L) :
    Tendsto (fun k ↦ fenchelDual f g A (y k)) atTop (𝓝 (⨆ w, fenchelDual f g A w)) :=
  tendsto_fenchelDual_of_le (fun z ↦ tendsto_div_add_two_sq (2 * L * ‖y 0 - z‖ ^ 2))
    fun z k ↦ h.fenchelDual_le ht0 ht hf hσ hflsc hg hglsc hgp hL0 hL z k

/-- **Convergence of the primal sequence of the fast method without a dual solution**: compare
`ConvexAnalysis.IsDualProxGradRun.tendsto`. -/
theorem IsFastDualProxGradRun.tendsto (h : IsFastDualProxGradRun f g A L t u y w)
    (hx : ∀ k, HasSubgradientAt f ((A†) (y k)) (x k)) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL0 : 0 < L) (hL : ‖A‖ ^ 2 / σ ≤ L)
    (hxs : IsMinOn (fun z ↦ f z + g (A z)) univ xs) (hfin : f xs + g (A xs) < ⊤) :
    Tendsto x atTop (𝓝 xs) :=
  hf.tendsto_of_tendsto_fenchelDual hσ hflsc hg hglsc hgp hx
    (h.tendsto_fenchelDual ht0 ht hf hσ hflsc hg hglsc hgp hL0 hL) hxs hfin

end Method

/-! ### A quadratic strongly convex part -/

section Quadratic

variable {d : H}

omit [CompleteSpace H] in
/-- The function `x ↦ ‖x - d‖² / 2` is `1`-strongly convex. -/
theorem strongConvexFun_norm_sub_sq_div_two (d : H) :
    StrongConvexFun 1 fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal) := by
  convert (convexFun_zero (E := H)).strongConvexFun_add_norm_sub_sq 1 d using 2 with x
  rw [Pi.zero_apply, zero_add]
  congr 1
  ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The function `x ↦ ‖x - d‖² / 2` is lower semicontinuous. -/
theorem lowerSemicontinuous_norm_sub_sq_div_two (d : H) :
    LowerSemicontinuous fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal) :=
  lowerSemicontinuous_coe_iff.2
    (by fun_prop : Continuous fun x : H ↦ ‖x - d‖ ^ 2 / 2).lowerSemicontinuous

omit [CompleteSpace H] in
/-- **The subproblem for `f = ‖· - d‖² / 2`**: `x` maximizes `⟪·, v⟫ - f` iff `x = v + d`. -/
theorem hasSubgradientAt_norm_sub_sq_div_two_iff {v x : H} :
    HasSubgradientAt (fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal)) v x ↔ x = v + d := by
  have h1 : HasSubgradientAt (fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal)) v (v + d) := by
    rw [hasSubgradientAt_coe_iff]
    intro y
    have h2 : ‖y - d‖ ^ 2 = ‖y - (v + d)‖ ^ 2 + 2 * ⟪y - (v + d), v⟫_ℝ + ‖v‖ ^ 2 := by
      rw [← norm_add_sq_real]
      congr 2
      abel
    rw [add_sub_cancel_right, h2]
    nlinarith [sq_nonneg ‖y - (v + d)‖]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h1⟩
  have h2 := (strongConvexFun_norm_sub_sq_div_two d).norm_sub_le_of_hasSubgradientAt one_pos h h1
  rw [sub_self, norm_zero, mul_zero] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-- **The subproblem for `f = ‖· - d‖² / 2 + g`** is a proximal step, [Beck, Remark 12.20][Beck]:
for a proper lower semicontinuous convex `g`, `u` maximizes `⟪·, w⟫ - f` iff
`u = prox_g (d + w)`. -/
theorem hasSubgradientAt_norm_sub_sq_div_two_add_iff {g : H → EReal} (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {w u : H} :
    HasSubgradientAt (fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal) + g x) w u ↔
      u = prox g (d + w) := by
  have h1 : HasSubgradientAt (fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal) + g x) w
      (prox g (d + w)) := by
    have h2 := (hasSubgradientAt_norm_sub_sq_div_two_iff (d := d)
      (v := prox g (d + w) - d)).2 (sub_add_cancel _ _).symm
    have h3 := h2.add (hg.hasSubgradientAt_prox hglsc hgp (d + w))
    rwa [show prox g (d + w) - d + (d + w - prox g (d + w)) = w by abel] at h3
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h1⟩
  have h2 := ((strongConvexFun_norm_sub_sq_div_two d).add_convexFun hg
    (fun _ ↦ EReal.bot_lt_coe _) hgp.bot_lt).norm_sub_le_of_hasSubgradientAt one_pos h h1
  rw [sub_self, norm_zero, mul_zero] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

end Quadratic

/-! ### Several nonsmooth terms -/

section Sum

variable {ι : Type*} [Fintype ι] {G : ι → H → EReal}

/-- The **diagonal map** `x ↦ (x, …, x)` from `H` to the Hilbert sum of copies of `H`, which turns
`f x + ∑ i, G i x` into `f x + G (A x)` with a separable `G`. -/
noncomputable def diagCLM (ι H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : H →L[ℝ] PiLp 2 fun _ : ι ↦ H :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ H).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ H)

omit [CompleteSpace H] in
omit [Fintype ι] in
/-- The coordinates of the diagonal map. -/
@[simp]
theorem diagCLM_apply (x : H) (i : ι) : diagCLM ι H x i = x := rfl

/-- The adjoint of the diagonal map is the sum. -/
@[simp]
theorem adjoint_diagCLM_apply (y : PiLp 2 fun _ : ι ↦ H) :
    ((diagCLM ι H)†) y = ∑ i, y i := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  rfl

omit [CompleteSpace H] in
/-- The diagonal map satisfies `‖A x‖² = p ‖x‖²` with the number `p` of copies. -/
theorem norm_diagCLM_apply_sq (x : H) : ‖diagCLM ι H x‖ ^ 2 = Fintype.card ι * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp

omit [CompleteSpace H] in
/-- The norm of the diagonal map satisfies `‖A‖² ≤ p` (with equality if `H ≠ 0`, by
`ConvexAnalysis.norm_diagCLM_apply_sq`). -/
theorem norm_diagCLM_sq_le : ‖diagCLM ι H‖ ^ 2 ≤ Fintype.card ι :=
  opNorm_sq_le_of_forall_norm_sq_le (Nat.cast_nonneg _) fun x ↦ (norm_diagCLM_apply_sq x).le

omit [CompleteSpace H] in
/-- **The step for a separable `g`**: every block takes the step for its own function. -/
theorem dualProxStep_sum {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] {G : ∀ i, E i → EReal}
    (hG : ∀ i, ConvexFun (G i)) (hGlsc : ∀ i, LowerSemicontinuous (G i))
    (hGp : ∀ i, IsProper (G i)) (A : H →L[ℝ] PiLp 2 E) (hL : 0 < L) (v : PiLp 2 E) (u : H) (i : ι) :
    dualProxStep (fun z : PiLp 2 E ↦ ∑ i, G i (z i)) A L v u i =
      v i - L⁻¹ • A u i + L⁻¹ • prox (fun z ↦ (L : EReal) * G i z) (A u i - L • v i) := by
  have h1 : (fun z : PiLp 2 E ↦ (L : EReal) * ∑ i, G i (z i)) =
      fun z ↦ ∑ i, (fun z ↦ (L : EReal) * G i z) (z i) := by
    funext z
    exact EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hL.le) (EReal.coe_ne_top L)
  rw [dualProxStep, h1, prox_sum_piLp (fun i ↦ (hG i).const_mul hL.le)
    (fun i ↦ lowerSemicontinuous_const_mul (hGlsc i) hL.le) fun i ↦ (hGp i).const_mul hL]
  rfl

/-- **The dual proximal gradient method for `min f + ∑ i, G i`**: a run for the diagonal map
consists of the maximizers `x k` of `⟪·, ∑ i, y k i⟫ - f` and, for each term, the step
`y (k + 1) i = y k i - (1/L) x k + (1/L) prox_{L G i} (x k - L y k i)`. This is the unaccelerated
form of the method of [Beck, Section 12.5.1][Beck]
(`ConvexAnalysis.isFastDualProxGradRun_diagCLM_iff`). -/
theorem isDualProxGradRun_diagCLM_iff (hG : ∀ i, ConvexFun (G i))
    (hGlsc : ∀ i, LowerSemicontinuous (G i)) (hGp : ∀ i, IsProper (G i)) (hL : 0 < L)
    {x : ℕ → H} {y : ℕ → PiLp 2 fun _ : ι ↦ H} :
    IsDualProxGradRun f (fun z : PiLp 2 fun _ : ι ↦ H ↦ ∑ i, G i (z i)) (diagCLM ι H) L x y ↔
      (∀ k, HasSubgradientAt f (∑ i, y k i) (x k)) ∧ ∀ k i, y (k + 1) i =
        y k i - L⁻¹ • x k + L⁻¹ • prox (fun z ↦ (L : EReal) * G i z) (x k - L • y k i) := by
  constructor
  · intro h
    refine ⟨fun k ↦ by simpa using h.subgradient k, fun k i ↦ ?_⟩
    rw [h.step, dualProxStep_sum hG hGlsc hGp _ hL, diagCLM_apply]
  · rintro ⟨h1, h2⟩
    refine ⟨fun k ↦ by simpa using h1 k, fun k ↦ ?_⟩
    ext i
    rw [h2, dualProxStep_sum hG hGlsc hGp _ hL, diagCLM_apply]

/-- **The fast dual proximal gradient method for `min f + ∑ i, G i`** ([Beck, Section 12.5][Beck],
Algorithm 9 there): compare `ConvexAnalysis.isDualProxGradRun_diagCLM_iff`. -/
theorem isFastDualProxGradRun_diagCLM_iff (hG : ∀ i, ConvexFun (G i))
    (hGlsc : ∀ i, LowerSemicontinuous (G i)) (hGp : ∀ i, IsProper (G i)) (hL : 0 < L)
    {t : ℕ → ℝ} {u : ℕ → H} {y w : ℕ → PiLp 2 fun _ : ι ↦ H} :
    IsFastDualProxGradRun f (fun z : PiLp 2 fun _ : ι ↦ H ↦ ∑ i, G i (z i)) (diagCLM ι H) L t
        u y w ↔
      w 0 = y 0 ∧ (∀ k, HasSubgradientAt f (∑ i, w k i) (u k)) ∧
        (∀ k i, y (k + 1) i =
          w k i - L⁻¹ • u k + L⁻¹ • prox (fun z ↦ (L : EReal) * G i z) (u k - L • w k i)) ∧
        ∀ k, w (k + 1) = y (k + 1) + ((t k - 1) / t (k + 1)) • (y (k + 1) - y k) := by
  constructor
  · intro h
    refine ⟨h.init, fun k ↦ by simpa using h.subgradient k, fun k i ↦ ?_, h.extrapolation⟩
    rw [h.step, dualProxStep_sum hG hGlsc hGp _ hL, diagCLM_apply]
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, fun k ↦ by simpa using h1 k, fun k ↦ ?_, h3⟩
    ext i
    rw [h2, dualProxStep_sum hG hGlsc hGp _ hL, diagCLM_apply]

/-- **The dual step of one block** [Beck, Lemma 12.15][Beck]: for `f + ∑ i, G i`, with the other
dual blocks fixed, the proximal gradient step in the block `i` of the dual problem is
`y = v i - (1/L) u + (1/L) prox_{L G i} (u - L v i)`, where `u` maximizes `⟪·, ∑ j, v j⟫ - f`. -/
theorem StrongConvexFun.eq_proxGradStep_gradient_block_iff [DecidableEq ι]
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) {i : ι} (hG : ConvexFun (G i))
    (hGlsc : LowerSemicontinuous (G i)) (hGp : IsProper (G i)) (hL : 0 < L) {v : ι → H} {y u : H}
    (hu : HasSubgradientAt f (∑ j, v j) u) :
    y = proxGradStep
        (gradient fun w ↦ (fenchelConjugate f (w + ∑ j ∈ Finset.univ.erase i, v j)).toReal)
        (fun w ↦ fenchelConjugate (G i) (-w)) L⁻¹ (v i) ↔
      y = v i - L⁻¹ • u + L⁻¹ • prox (fun z ↦ (L : EReal) * G i z) (u - L • v i) := by
  have h := hf.eq_proxGradStep_gradient_iff hσ hG hGlsc hGp hL (y := y) (v := v i)
    (A := ContinuousLinearMap.id ℝ H) (b := ∑ j ∈ Finset.univ.erase i, v j) (u := u)
    (by simpa [ContinuousLinearMap.adjoint_id, Finset.add_sum_erase] using hu)
  simpa [ContinuousLinearMap.adjoint_id, dualProxStep] using h

omit [CompleteSpace H] in
/-- **Dual solutions for `min f + ∑ i, G i`**: if `x` minimizes `f + ∑ i, G i` and the sum rule
holds at `x`, there are `ys i` with `∑ i, ys i ∈ ∂f x` and `-ys i ∈ ∂(G i) x`. -/
theorem exists_dual_of_subdifferential_add_sum {x : H}
    (hsum : subdifferential (f + ∑ i, G i) x = subdifferential f x + ∑ i, subdifferential (G i) x)
    (hx : HasSubgradientAt (f + ∑ i, G i) 0 x) :
    ∃ ys : PiLp 2 fun _ : ι ↦ H,
      HasSubgradientAt f (∑ i, ys i) x ∧ ∀ i, HasSubgradientAt (G i) (-ys i) x := by
  rw [← mem_subdifferential, hsum] at hx
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 hx
  obtain ⟨c, hc, rfl⟩ := (Set.mem_fintype_sum _ _).1 hb
  refine ⟨WithLp.toLp 2 fun i ↦ -c i, ?_, fun i ↦ ?_⟩
  · have : ∑ i, -c i = a := by
      rw [Finset.sum_neg_distrib]
      exact (eq_neg_of_add_eq_zero_left hab).symm
    simpa [this] using ha
  · simpa using hc i

omit [CompleteSpace H] in
/-- **Dual solutions for `min f + ∑ i, G i` in finite dimension**, under the qualification condition
in the hypotheses of [Beck, Assumption 12.14][Beck]: the relative interiors of the domains have a
common point. -/
theorem exists_dual_of_intrinsicInterior [FiniteDimensional ℝ H] (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hG : ∀ i, ConvexFun (G i))
    (hGlsc : ∀ i, LowerSemicontinuous (G i)) {z : H}
    (hzf : z ∈ intrinsicInterior ℝ (effectiveDomain f))
    (hzG : ∀ i, z ∈ intrinsicInterior ℝ (effectiveDomain (G i))) {x : H}
    (hx : HasSubgradientAt (f + ∑ i, G i) 0 x) :
    ∃ ys : PiLp 2 fun _ : ι ↦ H,
      HasSubgradientAt f (∑ i, ys i) x ∧ ∀ i, HasSubgradientAt (G i) (-ys i) x := by
  refine exists_dual_of_subdifferential_add_sum ?_ hx
  have h := subdifferential_sum_univ_of_intrinsicInterior (f := fun o : Option ι ↦ o.elim f G)
    (Option.forall.2 ⟨hf, hG⟩) (Option.forall.2 ⟨hflsc, hGlsc⟩)
    ⟨z, mem_iInter.2 (Option.forall.2 ⟨hzf, hzG⟩)⟩ x
  simpa [Fintype.sum_option] using h

/-- **Rate of the dual proximal gradient method for `min f + ∑ i, G i`** with `p` terms: for
`L ≥ p / σ` and dual blocks `ys i`, that is, `∑ i, ys i ∈ ∂f xs` and `-ys i ∈ ∂(G i) xs`,
`‖x (k + 1) - xs‖² ≤ L ∑ i, ‖y 0 i - ys i‖² / (σ (k + 1))`. -/
theorem IsDualProxGradRun.norm_sub_sq_le_sum {x : ℕ → H} {y : ℕ → PiLp 2 fun _ : ι ↦ H}
    (h : IsDualProxGradRun f (fun z : PiLp 2 fun _ : ι ↦ H ↦ ∑ i, G i (z i)) (diagCLM ι H) L x y)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f)
    (hG : ∀ i, ConvexFun (G i)) (hGlsc : ∀ i, LowerSemicontinuous (G i)) (hL0 : 0 < L)
    (hL : Fintype.card ι / σ ≤ L) {xs : H} {ys : PiLp 2 fun _ : ι ↦ H}
    (hfxs : HasSubgradientAt f (∑ i, ys i) xs) (hGxs : ∀ i, HasSubgradientAt (G i) (-ys i) xs)
    (k : ℕ) :
    ‖x (k + 1) - xs‖ ^ 2 ≤ L * (∑ i, ‖y 0 i - ys i‖ ^ 2) / (σ * (k + 1)) := by
  have h1 := h.norm_sub_sq_le (xs := xs) (ys := ys) hf hσ hflsc
    (convexFun_sum_piLp hG fun i ↦ (hGxs i).isProper.bot_lt) (lowerSemicontinuous_sum_piLp hGlsc)
    hL0 ((div_le_div_of_nonneg_right norm_diagCLM_sq_le hσ.le).trans hL) (by simpa using hfxs)
    (hasSubgradientAt_sum_piLp hGxs) k
  rwa [PiLp.norm_sq_eq_of_L2] at h1

/-- **Rate of the fast dual proximal gradient method for `min f + ∑ i, G i`** with `p` terms
([Beck, Theorem 12.10][Beck] for the method of [Beck, Section 12.5.1][Beck], where `L = p / σ`):
for `L ≥ p / σ` and dual blocks `ys i` as in `ConvexAnalysis.IsDualProxGradRun.norm_sub_sq_le_sum`,
`‖x (k + 1) - xs‖² ≤ 4 L ∑ i, ‖y 0 i - ys i‖² / (σ (k + 2)²)`. -/
theorem IsFastDualProxGradRun.norm_sub_sq_le_sum {t : ℕ → ℝ} {x u : ℕ → H}
    {y w : ℕ → PiLp 2 fun _ : ι ↦ H}
    (h : IsFastDualProxGradRun f (fun z : PiLp 2 fun _ : ι ↦ H ↦ ∑ i, G i (z i)) (diagCLM ι H) L
      t u y w)
    (hx : ∀ k, HasSubgradientAt f (∑ i, y k i) (x k)) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f)
    (hG : ∀ i, ConvexFun (G i)) (hGlsc : ∀ i, LowerSemicontinuous (G i)) (hL0 : 0 < L)
    (hL : Fintype.card ι / σ ≤ L) {xs : H} {ys : PiLp 2 fun _ : ι ↦ H}
    (hfxs : HasSubgradientAt f (∑ i, ys i) xs) (hGxs : ∀ i, HasSubgradientAt (G i) (-ys i) xs)
    (k : ℕ) :
    ‖x (k + 1) - xs‖ ^ 2 ≤ 4 * L * (∑ i, ‖y 0 i - ys i‖ ^ 2) / (σ * ((k : ℝ) + 2) ^ 2) := by
  have h1 := h.norm_sub_sq_le (x := x) (xs := xs) (ys := ys) (by simpa using hx) ht0 ht hf hσ
    hflsc (convexFun_sum_piLp hG fun i ↦ (hGxs i).isProper.bot_lt)
    (lowerSemicontinuous_sum_piLp hGlsc) hL0
    ((div_le_div_of_nonneg_right norm_diagCLM_sq_le hσ.le).trans hL) (by simpa using hfxs)
    (hasSubgradientAt_sum_piLp hGxs) k
  rwa [PiLp.norm_sq_eq_of_L2] at h1

end Sum

/-! ### Two nonsmooth terms -/

section Two

/-- **The accelerated method for two nonsmooth terms** [Beck, Theorem 12.19][Beck]: for
`min f + g₁ + g₂` the fast dual proximal gradient method keeps `f + g₁` in the subproblem and
dualizes only `g₂`, with step size `σ`. For a primal solution `xs` and a dual solution `ys`,
`‖x (k + 1) - xs‖² ≤ 4 ‖y 0 - ys‖² / (σ² (k + 2)²)`. For `f = ‖· - d‖² / 2` the subproblem is
`u k = prox_{g₁} (d + w k)` (`ConvexAnalysis.hasSubgradientAt_norm_sub_sq_div_two_add_iff`). -/
theorem IsFastDualProxGradRun.norm_sub_sq_le_two {g₁ g₂ : H → EReal} {t : ℕ → ℝ}
    {x u y w : ℕ → H} (h : IsFastDualProxGradRun (fun z ↦ f z + g₁ z) g₂
      (ContinuousLinearMap.id ℝ H) σ⁻¹ t u y w)
    (hx : ∀ k, HasSubgradientAt (fun z ↦ f z + g₁ z) (y k) (x k)) (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f)
    (hg₁ : ConvexFun g₁) (hg₁lsc : LowerSemicontinuous g₁)
    (hg₂ : ConvexFun g₂) (hg₂lsc : LowerSemicontinuous g₂) {xs ys : H}
    (hfxs : HasSubgradientAt (fun z ↦ f z + g₁ z) ys xs) (hg₂xs : HasSubgradientAt g₂ (-ys) xs)
    (k : ℕ) : ‖x (k + 1) - xs‖ ^ 2 ≤ 4 * ‖y 0 - ys‖ ^ 2 / (σ ^ 2 * ((k : ℝ) + 2) ^ 2) := by
  have hn : ‖ContinuousLinearMap.id ℝ H‖ ^ 2 / σ ≤ σ⁻¹ := by
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.2 hσ.le) (pow_le_one₀ (norm_nonneg _) ?_)
    exact ContinuousLinearMap.norm_id_le
  have hbot := fun z ↦ EReal.bot_lt_add_iff.1 (hfxs.isProper.bot_lt z)
  have h1 := h.norm_sub_sq_le (x := x) (by simpa [ContinuousLinearMap.adjoint_id] using hx) ht0 ht
    (hf.add_convexFun hg₁ (fun z ↦ (hbot z).1) fun z ↦ (hbot z).2) hσ
    (LowerSemicontinuous.add_ereal hflsc hg₁lsc)
    hg₂ hg₂lsc (inv_pos.2 hσ) hn (xs := xs) (ys := ys)
    (by simpa [ContinuousLinearMap.adjoint_id] using hfxs) (by simpa using hg₂xs) k
  refine h1.trans_eq ?_
  field_simp

end Two

end ConvexAnalysis
