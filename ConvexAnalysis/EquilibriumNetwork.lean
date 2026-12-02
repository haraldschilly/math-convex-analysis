/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.LipschitzCertificate
public import ConvexAnalysis.TsengPeacemanRachford
public import ConvexAnalysis.UniformConvexity
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Monotone operator equilibrium networks

An equilibrium (implicit, infinitely deep, weight-tied) network maps an input `x` to the solution
`z` of `z = R (W z + U x + b)`, with bounded linear `W : H →L[ℝ] H` and `U : X →L[ℝ] H`, a bias
`b` and an activation operator `R`; in the library's notation `z` is a fixed point of
`ConvexAnalysis.layer W (U x + b) R`. Winston and Kolter [WinstonKolter2020] observed that for
`R = prox f` this is the monotone inclusion `0 ∈ ∂f z + (I - W) z - (U x + b)`, and that the
equilibrium exists, is unique and is found by operator splitting when `I - W` is strongly
monotone. This file proves their results in real Hilbert spaces, for activations that are
firmly nonexpansive (every proximity operator is, `ConvexAnalysis.IsProx.isFirmlyNonexpansive`)
or resolvents of monotone operators, and the limit of a deep weight-tied network of
Combettes and Pesquet [CombettesPesquet2020a] for one repeated layer.

Throughout, strong monotonicity of `I - W` is the hypothesis `m ‖v‖² ≤ ⟪v - W v, v⟫` for all `v`.

## Main definitions

* `ConvexAnalysis.monDEQWeight m A B`: the weight `(1 - m) I - A† A + B - B†` of
  [WinstonKolter2020, (5)][WinstonKolter2020].

## Main statements

* `ConvexAnalysis.isFixedPt_layer_iff_zero_mem_add`,
  `ConvexAnalysis.isFixedPt_layer_iff_zero_mem_subdifferential_add`: **the equilibrium as a
  monotone inclusion** [WinstonKolter2020, Theorem 1][WinstonKolter2020], `z = R (W z + c)` iff
  `0 ∈ T z + (I - W) z - c` for the resolvent `R` of a monotone `T`, in particular iff
  `0 ∈ ∂f z + (I - W) z - c` for `R = prox f`.
* `ConvexAnalysis.existsUnique_isFixedPt_layer`: **existence and uniqueness of the equilibrium**
  for every bias, for firmly nonexpansive `R` and strongly monotone `I - W`
  [WinstonKolter2020, Section 3.3][WinstonKolter2020];
  `ConvexAnalysis.exists_forall_isFixedPt_layer` gives the equilibrium map `x ↦ z x`.
* `ConvexAnalysis.mul_norm_sub_le_of_isFixedPt_layer`,
  `ConvexAnalysis.norm_sub_le_of_forall_isFixedPt_layer`,
  `ConvexAnalysis.lipschitzWith_of_forall_isFixedPt_layer`: **Lipschitz dependence** on the bias,
  `m ‖z - z'‖ ≤ ‖c - c'‖`, and on the input, `‖z x - z x'‖ ≤ ‖U‖ / m * ‖x - x'‖`.
* `ConvexAnalysis.mul_norm_sq_le_inner_sub_monDEQWeight_apply` and
  `ConvexAnalysis.exists_eq_monDEQWeight`: [WinstonKolter2020, Proposition 1][WinstonKolter2020],
  `I - W` is `m`-strongly monotone if `W = (1 - m) I - A† A + B - B†`, and in finite dimensions
  only then.
* `ConvexAnalysis.forwardBackward_norm_sub_le_of_isFixedPt_layer` and
  `ConvexAnalysis.forwardBackward_tendsto_of_isFixedPt_layer`: **linear convergence of the
  forward–backward iteration** `x (k + 1) = J_{α T} (x k - α ((I - W) x k - c))`
  [WinstonKolter2020, (6)][WinstonKolter2020], `‖x k - z⋆‖ ≤ q ^ k ‖x 0 - z⋆‖` with
  `q = √(1 - 2 α m + α² ‖I - W‖²) < 1` for `0 < α < 2 m / ‖I - W‖²`
  ([BC, Proposition 26.16 (ii)][BC]);
  `ConvexAnalysis.exists_isFixedPt_layer_forwardBackward_prox_tendsto` is the form with
  `prox_{α f}`. For activations whose `T` takes cone values (ReLU), `J_{α T} = R`
  (`ConvexAnalysis.sub_mem_smul_of_forall_smul_mem`).
* `ConvexAnalysis.peacemanRachford_tendsto_of_isFixedPt_layer`: **convergence of the
  Peaceman–Rachford iteration** [WinstonKolter2020, (7)][WinstonKolter2020] for every step
  `α > 0`, from [BC, Proposition 26.13][BC]
  (`ConvexAnalysis.IsMaximalMonotone.peacemanRachford_tendsto_of_uniformlyMonotone`).
* `ConvexAnalysis.IsFirmlyNonexpansive.of_hasFDerivAt`: the derivative of a firmly nonexpansive
  map is firmly nonexpansive; `ConvexAnalysis.IsFirmlyNonexpansive.adjoint`: so is the adjoint of
  a firmly nonexpansive bounded linear map.
* `ConvexAnalysis.isUnit_id_sub_comp`: **`I - D W` is invertible** for firmly nonexpansive
  linear `D` and strongly monotone `I - W` [WinstonKolter2020, Theorem 2][WinstonKolter2020].
* `ConvexAnalysis.hasFDerivAt_of_forall_isFixedPt_layer`: **differentiability of the
  equilibrium** [WinstonKolter2020, Theorem 2][WinstonKolter2020], if `R` has the derivative `D`
  at `W z x₀ + U x₀ + b`, then the equilibrium map has the derivative `(I - D W)⁻¹ D U` at `x₀`;
  it solves `J = D (W J + U)` (`ConvexAnalysis.inverse_comp_eq_comp_add`).
* `ConvexAnalysis.hasGradientAt_comp_of_forall_isFixedPt_layer`: **backpropagation through the
  equilibrium** [WinstonKolter2020, Theorems 2 and 3][WinstonKolter2020], the gradient of
  `ℓ ∘ z` at `x₀` is `U† v`, where `v = D† (W† v + ∇ℓ (z x₀))` is the equilibrium of the
  transposed linear network (`ConvexAnalysis.existsUnique_isFixedPt_layer_adjoint`).
* `ConvexAnalysis.IsFirmlyNonexpansive.isNormAveraged_layer`:
  [CombettesPesquet2020a, Theorem 3.8][CombettesPesquet2020a] for one layer, `P (W · + b)` is
  `α`-averaged if `‖W v - 2 (1 - α) v‖ + ‖W v‖ ≤ 2 α ‖v‖`.
* `ConvexAnalysis.layer_relaxed_exists_tendsto_toWeakSpace`,
  `ConvexAnalysis.layer_iterate_exists_tendsto_toWeakSpace`: **the deep limit**
  [CombettesPesquet2020a, Theorem 4.7 (ii)][CombettesPesquet2020a] for one repeated layer, the
  outputs of the relaxed weight-tied network of depth `k` converge weakly to a solution of the
  variational inequality `b ∈ z - W z + ∂φ z`.

## Implementation notes

The equilibrium is not a definition: the theorems take a point `z` or a map `z : X → H` with
`Function.IsFixedPt (layer W (U x + b) R) (z x)`, and `ConvexAnalysis.existsUnique_isFixedPt_layer`
provides it in complete spaces. The activation is a firmly nonexpansive `R`, which is the
resolvent of the maximal monotone operator `R⁻¹ - id`
(`ConvexAnalysis.IsFirmlyNonexpansive.isMaximalMonotone_inv_sub`, [BC, Proposition 23.8][BC]);
the splitting theorems take a monotone `T` with `y - R y ∈ T (R y)` and a resolvent `Rα` of
`α T` as hypotheses, so that they need no completeness. Existence is
[BC, Proposition 22.11 (ii)][BC] for the maximal monotone and strongly monotone operator
`(R⁻¹ - id) + (I - W) - c`
(`ConvexAnalysis.IsMaximalMonotone.existsUnique_zero_mem_of_isStronglyMonotone`).

Uniqueness and the Lipschitz bounds follow from firm nonexpansiveness alone:
`‖z - z'‖² ≤ ⟪z - z', W (z - z') + c - c'⟫` and strong monotonicity give
`m ‖z - z'‖² ≤ ⟪z - z', c - c'⟫`. The same argument applied to the linear activation `D` (the
derivative of `R`, firmly nonexpansive as a limit of difference quotients) shows that
`(I - D W) v = w` has exactly one solution, `v = w + v'` with `v' = D (W v' + W w)`, so `I - D W`
is invertible by the open mapping theorem (`ContinuousLinearMap.isUnit_iff_bijective`).
[WinstonKolter2020] proves this for diagonal `D` with entries in `[0, 1]` (the Clarke Jacobian of
a separable activation) by an eigenvalue argument in finite dimensions. Differentiability needs
only a Fréchet derivative of `R` at the one point: since the equilibrium map is Lipschitz, the
remainder of `R` composed with it is `o(‖x - x₀‖)`, and no implicit function theorem is needed.
[WinstonKolter2020, Theorem 2][WinstonKolter2020] also allows Clarke generalized Jacobians at
points where `R` is not differentiable; this is not formalized. The backward equilibrium
`v = D† (W† v + g)` is our form of [WinstonKolter2020, Theorem 3][WinstonKolter2020], which
writes `D = (I + D')⁻¹` for diagonal `D` and solves the splitting problem for `D'`.

The forward–backward theorem is [BC, Proposition 26.16 (ii)][BC] with an explicit rate and
without its assumption `m ≤ ‖I - W‖`; the step uses the resolvent of `α T`, which is `R` itself
only when the values of `T` are cones. [WinstonKolter2020] writes `prox_f^α` for it. No linear rate
is proved for Peaceman–Rachford (it holds since `I - W` is strongly monotone and Lipschitz, but the
library's theorem gives convergence only).

From [CombettesPesquet2020a, Sections 3–4][CombettesPesquet2020a] only the case of one repeated
layer (`m = 1` in their Model 4.1) is formalized. The general case composes `m` layers with
weights between different spaces, needs Condition 3.1 on the operators `L_i` of products of
weights and the induction of [CombettesPesquet2020a, Lemma 3.7][CombettesPesquet2020a], and its
variational inequality lives on the product space; [CombettesPesquet2020b] (in
`LipschitzCertificate.lean`) treats related bounds. The norm-convergence results
[CombettesPesquet2020a, Theorem 4.7 (iii)–(vi)][CombettesPesquet2020a] and the non-autonomous
Section 5 are not formalized either.

Mathlib has no monotone operators, no equilibrium networks and no firmly nonexpansive maps, and
no open pull request on them (searched on 2026-12-02 for "equilibrium network", "deep
equilibrium", "firmly nonexpansive", "monotone operator", "strongly monotone", "neural network").

## References

The numbers of results of [WinstonKolter2020] and [CombettesPesquet2020a] are those of their arXiv
versions 2006.08591 and 1808.07526.

* [E. Winston, J. Z. Kolter, *Monotone operator equilibrium networks*][WinstonKolter2020],
  Advances in Neural Information Processing Systems 33 (2020); arXiv:2006.08591.
* [P. L. Combettes, J.-C. Pesquet, *Deep neural network structures solving variational
  inequalities*][CombettesPesquet2020a], Set-Valued Var. Anal. 28 (2020), Sections 3–4;
  arXiv:1808.07526.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 22, 23 and 26.

## Tags

equilibrium network, implicit layer, deep equilibrium model, monotone operator, firmly
nonexpansive, forward–backward splitting, Peaceman–Rachford splitting, implicit differentiation,
backpropagation, averaged operator
-/

@[expose] public section

open Set Filter Function Topology Asymptotics
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

section Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → Set H}
  {R : H → H} {W : H →L[ℝ] H} {c c' z z' : H} {m : ℝ}

/-- **The equilibrium as a monotone inclusion**: if `R` is the resolvent of a monotone `T`
(`y - R y ∈ T (R y)` for all `y`), then `z = R (W z + c)` iff `W z + c - z ∈ T z`. -/
theorem isFixedPt_layer_iff_mem (hT : IsMonotoneOp T) (hR : ∀ y, y - R y ∈ T (R y)) :
    IsFixedPt (layer W c R) z ↔ W z + c - z ∈ T z := by
  constructor
  · intro h
    have h' := hR (W z + c)
    rwa [show R (W z + c) = z from h] at h'
  · exact fun h ↦ hT.resolvent_subsingleton (W z + c) (hR (W z + c)) h

/-- **The equilibrium as a monotone inclusion** [WinstonKolter2020, Theorem 1][WinstonKolter2020]:
if `R` is the resolvent of a monotone `T`, then `z = R (W z + c)` iff
`0 ∈ T z + (I - W) z - c`. -/
theorem isFixedPt_layer_iff_zero_mem_add (hT : IsMonotoneOp T) (hR : ∀ y, y - R y ∈ T (R y)) :
    IsFixedPt (layer W c R) z ↔ 0 ∈ T z + ({z - W z - c} : Set H) := by
  rw [isFixedPt_layer_iff_mem hT hR, zero_mem_add_singleton_iff,
    show -(z - W z - c) = W z + c - z by abel]

/-- **The equilibrium as a monotone inclusion** for a proximity operator
[WinstonKolter2020, Theorem 1][WinstonKolter2020]: if `x - R x ∈ ∂f (R x)` for all `x` (that is,
`R = prox f`, `ConvexAnalysis.IsProx`), then `z = R (W z + c)` iff `0 ∈ ∂f z + (I - W) z - c`. -/
theorem isFixedPt_layer_iff_zero_mem_subdifferential_add {f : H → EReal}
    (hR : ∀ y, HasSubgradientAt f (y - R y) (R y)) :
    IsFixedPt (layer W c R) z ↔ 0 ∈ subdifferential f z + ({z - W z - c} : Set H) :=
  isFixedPt_layer_iff_zero_mem_add (isMonotoneOp_subdifferential f) hR

/-- **Stability of the equilibrium**: if `R` is firmly nonexpansive and
`m ‖v‖² ≤ ⟪(I - W) v, v⟫` for all `v`, then the equilibria `z = R (W z + c)` and
`z' = R (W z' + c')` satisfy `m ‖z - z'‖ ≤ ‖c - c'‖`. -/
theorem mul_norm_sub_le_of_isFixedPt_layer (hR : IsFirmlyNonexpansive R)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : IsFixedPt (layer W c R) z)
    (hz' : IsFixedPt (layer W c' R) z') : m * ‖z - z'‖ ≤ ‖c - c'‖ := by
  have h := hR (W z + c) (W z' + c')
  rw [show R (W z + c) = z from hz, show R (W z' + c') = z' from hz',
    show W z + c - (W z' + c') = W (z - z') + (c - c') by rw [map_sub]; abel,
    inner_add_right] at h
  have h2 := hW (z - z')
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at h2
  have h3 : ⟪z - z', c - c'⟫_ℝ ≤ ‖z - z'‖ * ‖c - c'‖ := real_inner_le_norm _ _
  have key : m * ‖z - z'‖ * ‖z - z'‖ ≤ ‖c - c'‖ * ‖z - z'‖ := by nlinarith
  rcases (norm_nonneg (z - z')).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right key h0

/-- **Lipschitz dependence of the equilibrium on the bias**: if `R` is firmly nonexpansive and
`I - W` is `m`-strongly monotone, `m > 0`, then the equilibria for the biases `c` and `c'` satisfy
`‖z - z'‖ ≤ ‖c - c'‖ / m`. -/
theorem norm_sub_le_of_isFixedPt_layer (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : IsFixedPt (layer W c R) z)
    (hz' : IsFixedPt (layer W c' R) z') : ‖z - z'‖ ≤ ‖c - c'‖ / m := by
  rw [le_div_iff₀ hm, mul_comm]
  exact mul_norm_sub_le_of_isFixedPt_layer hR hW hz hz'

/-- **Uniqueness of the equilibrium**: if `R` is firmly nonexpansive and `I - W` is
`m`-strongly monotone, `m > 0`, then `z = R (W z + c)` has at most one solution. -/
theorem eq_of_isFixedPt_layer (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : IsFixedPt (layer W c R) z)
    (hz' : IsFixedPt (layer W c R) z') : z = z' := by
  have h := norm_sub_le_of_isFixedPt_layer hR hm hW hz hz'
  rw [sub_self, norm_zero, zero_div] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- The operator `T z = {u | R (z + u) = z}`, that is `R⁻¹ - id`, of a firmly nonexpansive `R`
is monotone [BC, Proposition 23.8 (ii)][BC]. -/
theorem IsFirmlyNonexpansive.isMonotoneOp_inv_sub (hR : IsFirmlyNonexpansive R) :
    IsMonotoneOp fun z ↦ {u | R (z + u) = z} := by
  intro x y u v hu hv
  have h := hR (x + u) (y + v)
  have hu : R (x + u) = x := hu
  have hv : R (y + v) = y := hv
  rw [hu, hv, show x + u - (y + v) = (x - y) + (u - v) by abel, inner_add_right,
    real_inner_self_eq_norm_sq] at h
  linarith

omit [InnerProductSpace ℝ H] in
/-- A map `R` is the resolvent of `T z = {u | R (z + u) = z}`: `y - R y ∈ T (R y)`. -/
theorem sub_mem_inv_sub (R : H → H) (y : H) : y - R y ∈ {u | R (R y + u) = R y} :=
  show R (R y + (y - R y)) = R y by rw [add_sub_cancel]

/-- **A firmly nonexpansive map is a resolvent** [BC, Proposition 23.8 (iii)][BC]: if
`R : H → H` is firmly nonexpansive, then `T z = {u | R (z + u) = z}` (that is, `R⁻¹ - id`) is
maximal monotone, and `R` is its resolvent (`ConvexAnalysis.sub_mem_inv_sub`). This direction
needs no completeness. -/
theorem IsFirmlyNonexpansive.isMaximalMonotone_inv_sub (hR : IsFirmlyNonexpansive R) :
    IsMaximalMonotone fun z ↦ {u | R (z + u) = z} :=
  hR.isMonotoneOp_inv_sub.isMaximalMonotone_of_surjective fun y ↦ ⟨R y, sub_mem_inv_sub R y⟩

/-- **Existence and uniqueness of the equilibrium**
[WinstonKolter2020, Section 3.3][WinstonKolter2020]: if `R` is firmly nonexpansive (for example a
proximity operator, `ConvexAnalysis.IsProx.isFirmlyNonexpansive`) and `I - W` is `m`-strongly
monotone, `m ‖v‖² ≤ ⟪(I - W) v, v⟫` with `m > 0`, then for every bias `c` there is exactly one
`z` with `z = R (W z + c)`. -/
theorem existsUnique_isFixedPt_layer [CompleteSpace H] (hR : IsFirmlyNonexpansive R)
    (hm : 0 < m) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (c : H) :
    ∃! z, IsFixedPt (layer W c R) z := by
  have hT := hR.isMaximalMonotone_inv_sub
  have hB : IsStronglyMonotone m fun z ↦ ({z - W z - c} : Set H) :=
    isStronglyMonotone_singleton_iff.2 fun x y ↦ by
      rw [show x - W x - c - (y - W y - c) = (x - y) - W (x - y) by rw [map_sub]; abel,
        real_inner_comm]
      exact hW (x - y)
  have hsum := hT.add_continuous (hB.isMonotoneOp hm.le) (by fun_prop)
  have hs : IsStronglyMonotone m fun z ↦ {u | R (z + u) = z} + ({z - W z - c} : Set H) := by
    rintro x y _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    have h1 := hT.1 ha ha'
    have h2 := hB hb hb'
    rw [show a + b - (a' + b') = (a - a') + (b - b') by abel, inner_add_right]
    linarith
  obtain ⟨z, hz, -⟩ := hsum.existsUnique_zero_mem_of_isStronglyMonotone hs hm
  have hz' : IsFixedPt (layer W c R) z :=
    (isFixedPt_layer_iff_zero_mem_add hT.1 (sub_mem_inv_sub R)).2 hz
  exact ⟨z, hz', fun z' h ↦ eq_of_isFixedPt_layer hR hm hW h hz'⟩

/-- **Existence of the equilibrium map**: under the hypotheses of
`ConvexAnalysis.existsUnique_isFixedPt_layer`, there is a map `z` with `z x = R (W z x + c x)` for
every input `x`. -/
theorem exists_forall_isFixedPt_layer [CompleteSpace H] {X : Type*} (hR : IsFirmlyNonexpansive R)
    (hm : 0 < m) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (c : X → H) :
    ∃ z : X → H, ∀ x, IsFixedPt (layer W (c x) R) (z x) :=
  ⟨fun x ↦ (existsUnique_isFixedPt_layer hR hm hW (c x)).exists.choose,
    fun x ↦ (existsUnique_isFixedPt_layer hR hm hW (c x)).exists.choose_spec⟩

end Equilibrium

section Input

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup X]
  [NormedSpace ℝ X] {R : H → H} {W : H →L[ℝ] H} {U : X →L[ℝ] H} {b : H} {m : ℝ} {z : X → H}

/-- **Lipschitz dependence of the equilibrium on the input**: if `R` is firmly nonexpansive,
`I - W` is `m`-strongly monotone with `m > 0`, and `z x = R (W z x + U x + b)` for all inputs
`x`, then `‖z x - z x'‖ ≤ ‖U‖ / m * ‖x - x'‖`. -/
theorem norm_sub_le_of_forall_isFixedPt_layer (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : ∀ x, IsFixedPt (layer W (U x + b) R) (z x))
    (x x' : X) : ‖z x - z x'‖ ≤ ‖U‖ / m * ‖x - x'‖ := by
  refine (norm_sub_le_of_isFixedPt_layer hR hm hW (hz x) (hz x')).trans ?_
  rw [add_sub_add_right_eq_sub, ← map_sub, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (U.le_opNorm _) hm.le

/-- **Lipschitz dependence of the equilibrium on the input**: the equilibrium map is
`‖U‖ / m`-Lipschitz. -/
theorem lipschitzWith_of_forall_isFixedPt_layer (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : ∀ x, IsFixedPt (layer W (U x + b) R) (z x)) :
    LipschitzWith (‖U‖₊ / Real.toNNReal m) z :=
  LipschitzWith.of_dist_le_mul fun x x' ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, coe_nnNorm, Real.coe_toNNReal _ hm.le]
    exact norm_sub_le_of_forall_isFixedPt_layer hR hm hW hz x x'

end Input

section ForwardBackward

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → Set H}
  {R Rα : H → H} {W : H →L[ℝ] H} {c zs : H} {m α : ℝ} {x : ℕ → H}

/-- The forward step `v ↦ v - α (I - W) v` contracts when `I - W` is `m`-strongly monotone:
`‖v - α (I - W) v‖² ≤ (1 - 2 α m + α² ‖I - W‖²) ‖v‖²` for `α ≥ 0`
([BC, (26.64)][BC]). -/
theorem norm_sub_smul_sub_sq_le (hα : 0 ≤ α) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (v : H) :
    ‖v - α • (v - W v)‖ ^ 2 ≤
      (1 - 2 * α * m + α ^ 2 * ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2) * ‖v‖ ^ 2 := by
  have hL : ‖v - W v‖ ≤ ‖ContinuousLinearMap.id ℝ H - W‖ * ‖v‖ := by
    simpa using (ContinuousLinearMap.id ℝ H - W).le_opNorm v
  have hL2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL 2) (sq_nonneg α)
  have hm := mul_le_mul_of_nonneg_left (hW v) hα
  rw [real_inner_comm] at hm
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_of_nonneg hα]
  nlinarith

/-- The square root of the contraction factor is less than `1` for `0 < α < 2 m / ‖I - W‖²`. -/
theorem forwardBackward_rate_lt_one (hα : 0 < α)
    (hα2 : α < 2 * m / ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2) :
    √(1 - 2 * α * m + α ^ 2 * ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2) < 1 := by
  set L := ‖ContinuousLinearMap.id ℝ H - W‖
  have hL : 0 < L ^ 2 := by
    rcases (sq_nonneg L).eq_or_lt with h | h
    · rw [← h, div_zero] at hα2
      linarith
    · exact h
  rw [lt_div_iff₀ hL] at hα2
  rw [Real.sqrt_lt' one_pos]
  nlinarith

/-- One forward–backward step `v ↦ J_{α T} (v - α ((I - W) v - c))` is Lipschitz with constant
`√(1 - 2 α m + α² ‖I - W‖²)`, for a resolvent `Rα` of `α T` with monotone `T` and `α ≥ 0`
([BC, Proposition 26.16 (ii)][BC]). -/
theorem norm_forwardBackward_sub_le (hT : IsMonotoneOp T) (hα : 0 ≤ α)
    (hRα : ∀ y, y - Rα y ∈ α • T (Rα y)) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (v v' : H) :
    ‖Rα (v - α • (v - W v - c)) - Rα (v' - α • (v' - W v' - c))‖ ≤
      √(1 - 2 * α * m + α ^ 2 * ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2) * ‖v - v'‖ := by
  have h1 := (hT.const_smul hα).norm_sub_le (hRα (v - α • (v - W v - c)))
    (hRα (v' - α • (v' - W v' - c)))
  have e : v - α • (v - W v - c) - (v' - α • (v' - W v' - c)) =
      (v - v') - α • ((v - v') - W (v - v')) := by
    rw [map_sub]
    module
  rw [e] at h1
  refine h1.trans ?_
  rw [← Real.sqrt_sq (norm_nonneg (_ - _)), ← Real.sqrt_sq (norm_nonneg (v - v')),
    ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_sub_smul_sub_sq_le hα hW _)

/-- The equilibrium is a fixed point of the forward–backward step: if `R` is the resolvent of a
monotone `T`, `Rα` that of `α T`, `α ≥ 0`, and `z = R (W z + c)`, then
`Rα (z - α ((I - W) z - c)) = z`. -/
theorem forwardBackward_eq_of_isFixedPt (hT : IsMonotoneOp T) (hR : ∀ y, y - R y ∈ T (R y))
    (hα : 0 ≤ α) (hRα : ∀ y, y - Rα y ∈ α • T (Rα y)) (hz : IsFixedPt (layer W c R) zs) :
    Rα (zs - α • (zs - W zs - c)) = zs := by
  have h := (isFixedPt_layer_iff_mem hT hR).1 hz
  refine (hT.const_smul hα).resolvent_subsingleton _ (hRα _) ?_
  show _ - zs ∈ α • T zs
  rw [show zs - α • (zs - W zs - c) - zs = α • (W zs + c - zs) by module]
  exact smul_mem_smul_set h

/-- The fixed points of the forward–backward step are the equilibria: for `α > 0`,
`Rα (z - α ((I - W) z - c)) = z` iff `z = R (W z + c)` ([BC, Proposition 26.1 (iv)(a)][BC]). -/
theorem forwardBackward_eq_self_iff (hT : IsMonotoneOp T) (hR : ∀ y, y - R y ∈ T (R y))
    (hα : 0 < α) (hRα : ∀ y, y - Rα y ∈ α • T (Rα y)) :
    Rα (zs - α • (zs - W zs - c)) = zs ↔ IsFixedPt (layer W c R) zs := by
  refine ⟨fun h ↦ (isFixedPt_layer_iff_mem hT hR).2 ?_,
    forwardBackward_eq_of_isFixedPt hT hR hα.le hRα⟩
  have h' := hRα (zs - α • (zs - W zs - c))
  rw [h, show zs - α • (zs - W zs - c) - zs = α • (W zs + c - zs) by module] at h'
  exact (smul_mem_smul_set_iff₀ hα.ne' _ _).1 h'

/-- **Linear convergence of the forward–backward iteration** to the equilibrium
[WinstonKolter2020, (6)][WinstonKolter2020], [BC, Proposition 26.16 (ii)][BC]: if `R` is the
resolvent of a monotone `T` (for example `R = prox f` and `T = ∂f`), `Rα` that of `α T`,
`α ≥ 0`, `I - W` is `m`-strongly monotone, `z⋆ = R (W z⋆ + c)`, and
`x (k + 1) = Rα (x k - α ((I - W) x k - c))`, then
`‖x k - z⋆‖ ≤ q ^ k ‖x 0 - z⋆‖` with `q = √(1 - 2 α m + α² ‖I - W‖²)`, which is `< 1` for
`0 < α < 2 m / ‖I - W‖²` (`ConvexAnalysis.forwardBackward_rate_lt_one`). -/
theorem forwardBackward_norm_sub_le_of_isFixedPt_layer (hT : IsMonotoneOp T)
    (hR : ∀ y, y - R y ∈ T (R y)) (hα : 0 ≤ α) (hRα : ∀ y, y - Rα y ∈ α • T (Rα y))
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ)
    (hz : IsFixedPt (layer W c R) zs) (hx : ∀ k, x (k + 1) = Rα (x k - α • (x k - W (x k) - c)))
    (k : ℕ) :
    ‖x k - zs‖ ≤
      √(1 - 2 * α * m + α ^ 2 * ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2) ^ k * ‖x 0 - zs‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := norm_forwardBackward_sub_le (c := c) hT hα hRα hW (x k) zs
    rw [forwardBackward_eq_of_isFixedPt hT hR hα hRα hz, ← hx k] at h
    rw [pow_succ', mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _))

/-- **Convergence of the forward–backward iteration** to the equilibrium for
`0 < α < 2 m / ‖I - W‖²` [WinstonKolter2020, (6)][WinstonKolter2020]. -/
theorem forwardBackward_tendsto_of_isFixedPt_layer (hT : IsMonotoneOp T)
    (hR : ∀ y, y - R y ∈ T (R y)) (hα : 0 < α)
    (hα2 : α < 2 * m / ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2)
    (hRα : ∀ y, y - Rα y ∈ α • T (Rα y)) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ)
    (hz : IsFixedPt (layer W c R) zs) (hx : ∀ k, x (k + 1) = Rα (x k - α • (x k - W (x k) - c))) :
    Tendsto x atTop (𝓝 zs) := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
    (forwardBackward_rate_lt_one (W := W) (m := m) hα hα2)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (forwardBackward_norm_sub_le_of_isFixedPt_layer hT hR hα.le hRα hW hz hx) ?_)
  simpa using hq.mul_const ‖x 0 - zs‖

/-- If every `T z` is a cone, the resolvent `R` of `T` is also the resolvent of `α T` for
`α > 0`; then the forward–backward step is `R (v - α ((I - W) v - c))`, as for ReLU, the
projection onto the nonnegative orthant, whose `T` is a normal cone. -/
theorem sub_mem_smul_of_forall_smul_mem (hR : ∀ y, y - R y ∈ T (R y))
    (hcone : ∀ z, ∀ t : ℝ, 0 < t → ∀ u ∈ T z, t • u ∈ T z) (hα : 0 < α) (y : H) :
    y - R y ∈ α • T (R y) := by
  refine (mem_smul_set_iff_inv_smul_mem₀ hα.ne' _ _).2 ?_
  exact hcone _ _ (inv_pos.2 hα) _ (hR y)

/-- **Convergence of the forward–backward iteration for a proximity operator**: in a Hilbert
space, for a proper lower semicontinuous convex `f`, `I - W` `m`-strongly monotone with `m > 0`,
`0 < α < 2 m / ‖I - W‖²`, and `x (k + 1) = prox_{α f} (x k - α ((I - W) x k - c))`, the iterates
converge linearly to the unique `z⋆` with `z⋆ = prox_f (W z⋆ + c)`
[WinstonKolter2020, (6)][WinstonKolter2020]. -/
theorem exists_isFixedPt_layer_forwardBackward_prox_tendsto [CompleteSpace H] {f : H → EReal}
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hm : 0 < m) (hα : 0 < α)
    (hα2 : α < 2 * m / ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ)
    (hx : ∀ k, x (k + 1) = prox (fun y ↦ (α : EReal) * f y) (x k - α • (x k - W (x k) - c))) :
    ∃ zs, IsFixedPt (layer W c (prox f)) zs ∧ Tendsto x atTop (𝓝 zs) ∧ ∀ k,
      ‖x k - zs‖ ≤
        √(1 - 2 * α * m + α ^ 2 * ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2) ^ k * ‖x 0 - zs‖ := by
  have hR : ∀ y, y - prox f y ∈ subdifferential f (prox f y) :=
    hf.hasSubgradientAt_prox hlsc hp
  have hRα : ∀ y, y - prox (fun y ↦ (α : EReal) * f y) y ∈
      α • subdifferential f (prox (fun y ↦ (α : EReal) * f y) y) := fun y ↦ by
    have h := hf.resolvent_const_smul_subdifferential hlsc hp hα y
    exact (h ▸ mem_singleton _ :
      prox (fun y ↦ (α : EReal) * f y) y ∈
        ConvexAnalysis.resolvent (fun y ↦ α • subdifferential f y) y)
  have hT := isMonotoneOp_subdifferential f
  have hfne : IsFirmlyNonexpansive (prox f) :=
    (show IsProx (prox f) from ⟨f, hf, hlsc, hp, hR⟩).isFirmlyNonexpansive
  obtain ⟨zs, hz, -⟩ := existsUnique_isFixedPt_layer hfne hm hW c
  exact ⟨zs, hz, forwardBackward_tendsto_of_isFixedPt_layer hT hR hα hα2 hRα hW hz hx,
    forwardBackward_norm_sub_le_of_isFixedPt_layer hT hR hα.le hRα hW hz hx⟩

/-- **Convergence of the Peaceman–Rachford iteration** to the equilibrium for every step
`α > 0` [WinstonKolter2020, (7)][WinstonKolter2020]: if `R` is the resolvent of a maximal
monotone `T`, `I - W` is `m`-strongly monotone with `m > 0`, `z⋆ = R (W z⋆ + c)`, and
`x (k + 1) = (2 J_{α T} - id) ((2 J_{α B} - id) (x k))` with `B z = (I - W) z - c`
(`ConvexAnalysis.peacemanRachfordStep`), then `J_{α B} x k → z⋆`. Here
`J_{α B} y = (I + α (I - W))⁻¹ (y + α c)`. The proof is [BC, Proposition 26.13][BC] (`B` is
strongly monotone). -/
theorem peacemanRachford_tendsto_of_isFixedPt_layer [CompleteSpace H] (hT : IsMaximalMonotone T)
    (hR : ∀ y, y - R y ∈ T (R y)) (hm : 0 < m) (hα : 0 < α)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : IsFixedPt (layer W c R) zs)
    (hx : ∀ k, x (k + 1) = peacemanRachfordStep (fun z ↦ {z - W z - c}) T α (x k)) :
    Tendsto (fun k ↦ resolventMap (fun y ↦ α • ({y - W y - c} : Set H)) (x k)) atTop (𝓝 zs) := by
  have hB : IsStronglyMonotone m fun z ↦ ({z - W z - c} : Set H) :=
    isStronglyMonotone_singleton_iff.2 fun x y ↦ by
      rw [show x - W x - c - (y - W y - c) = (x - y) - W (x - y) by rw [map_sub]; abel,
        real_inner_comm]
      exact hW (x - y)
  have hBmax : IsMaximalMonotone fun z ↦ ({z - W z - c} : Set H) :=
    (hB.isMonotoneOp hm.le).isMaximalMonotone_of_continuous (by fun_prop)
  have hzs : 0 ∈ ({zs - W zs - c} : Set H) + T zs := by
    rw [add_comm]
    exact (isFixedPt_layer_iff_zero_mem_add hT.1 hR).1 hz
  obtain ⟨p, hP, hlim⟩ := hBmax.peacemanRachford_tendsto_of_uniformlyMonotone hT hα hx hzs
    (hB.isUniformlyMonotoneOnBounded hm)
  have hp : zs ∈ {z | 0 ∈ ({z - W z - c} : Set H) + T z} := hzs
  rw [hP, mem_singleton_iff] at hp
  rwa [hp]

end ForwardBackward

section Derivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : H → H}
  {W D : H →L[ℝ] H} {m : ℝ}

/-- **The derivative of a firmly nonexpansive map is firmly nonexpansive**:
`‖D h‖² ≤ ⟪D h, h⟫` for the Fréchet derivative `D` of a firmly nonexpansive `R` at any point. -/
theorem IsFirmlyNonexpansive.of_hasFDerivAt (hR : IsFirmlyNonexpansive R) {y : H}
    (hD : HasFDerivAt R D y) : IsFirmlyNonexpansive D := by
  suffices h : ∀ h : H, ‖D h‖ ^ 2 ≤ ⟪D h, h⟫_ℝ by
    intro u v
    rw [← map_sub]
    exact h (u - v)
  intro h
  have hl : HasDerivAt (fun t : ℝ ↦ y + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add y
  have hD' : HasFDerivAt R D (y + (0 : ℝ) • h) := by simpa using hD
  have hs := (hD'.comp_hasDerivAt (0 : ℝ) hl).tendsto_slope_zero
  simp only [Function.comp_def, zero_add, zero_smul, add_zero] at hs
  have hlim := (hs.inner (tendsto_const_nhds (x := h))).sub (hs.norm.pow 2)
  refine sub_nonneg.1 (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_))
  have ht2 : 0 < t ^ 2 := pow_pos (abs_pos.2 ht) 2 |>.trans_eq (sq_abs t)
  have hf := hR (y + t • h) y
  rw [add_sub_cancel_left] at hf
  set d := R (y + t • h) - R y
  have e : d = t • (t⁻¹ • d) := (smul_inv_smul₀ ht d).symm
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← sq] at hf
  rw [sub_nonneg]
  exact le_of_mul_le_mul_left hf ht2

/-- The adjoint of a firmly nonexpansive bounded linear map is firmly nonexpansive: `D` is firmly
nonexpansive iff `2 D - I` is nonexpansive, and `‖(2 D - I)†‖ = ‖2 D - I‖`. -/
theorem IsFirmlyNonexpansive.adjoint [CompleteSpace H] (hD : IsFirmlyNonexpansive D) :
    IsFirmlyNonexpansive (ContinuousLinearMap.adjoint D) := by
  have key : ∀ (A : H →L[ℝ] H) (h : H), ‖A h‖ ^ 2 ≤ ⟪A h, h⟫_ℝ ↔
      ‖(2 : ℝ) • A h - h‖ ^ 2 ≤ ‖h‖ ^ 2 := fun A h ↦ by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_two]
    constructor <;> intro <;> nlinarith
  set N := (2 : ℝ) • D - ContinuousLinearMap.id ℝ H
  have hN : ‖N‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
    have h1 := (key D h).1 (by simpa using hD h 0)
    rw [one_mul]
    simpa [N] using (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  have hN' : ContinuousLinearMap.adjoint N =
      (2 : ℝ) • ContinuousLinearMap.adjoint D - ContinuousLinearMap.id ℝ H := by
    simp [N, map_sub, map_smul]
  intro u v
  rw [← map_sub]
  refine (key _ (u - v)).2 ?_
  have h1 := (ContinuousLinearMap.adjoint N).le_opNorm (u - v)
  rw [LinearIsometryEquiv.norm_map] at h1
  have h2 : ‖ContinuousLinearMap.adjoint N (u - v)‖ ≤ ‖u - v‖ :=
    h1.trans (by nlinarith [norm_nonneg (u - v)])
  rw [hN'] at h2
  simpa using pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- **Invertibility of `I - D W`** [WinstonKolter2020, Theorem 2][WinstonKolter2020]: if `D` is a
firmly nonexpansive bounded linear map (the derivative of a proximity operator, by
`ConvexAnalysis.IsFirmlyNonexpansive.of_hasFDerivAt`) and `I - W` is `m`-strongly monotone with
`m > 0`, then `I - D W` is invertible. The proof solves `(I - D W) v = w` as the equilibrium
`v - w = D (W (v - w) + W w)` of a network with the linear activation `D`
(`ConvexAnalysis.existsUnique_isFixedPt_layer`); [WinstonKolter2020] argues with eigenvalues of
diagonal `D` in finite dimensions. -/
theorem isUnit_id_sub_comp [CompleteSpace H] (hD : IsFirmlyNonexpansive D) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) :
    IsUnit (ContinuousLinearMap.id ℝ H - D ∘L W) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨fun v v' hv ↦ ?_, fun w ↦ ?_⟩
  · have h : IsFixedPt (layer W 0 D) (v - v') := by
      have := sub_eq_zero.2 hv
      simp only [sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply] at this
      show D (W (v - v') + 0) = v - v'
      rw [add_zero, map_sub, map_sub]
      linear_combination (norm := module) -this
    have h0 : IsFixedPt (layer W 0 D) 0 := by
      show D (W 0 + 0) = 0
      simp
    exact sub_eq_zero.1 (eq_of_isFixedPt_layer hD hm hW h h0)
  · obtain ⟨v, hv, -⟩ := existsUnique_isFixedPt_layer hD hm hW (W w)
    refine ⟨v + w, ?_⟩
    have hv : D (W v + W w) = v := hv
    have hv' : D (W v) + D (W w) = v := by rw [← map_add]; exact hv
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_add]
    linear_combination (norm := module) -hv'

end Derivative

section Backward

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {R : H → H} {W D : H →L[ℝ] H} {U : X →L[ℝ] H} {b : H}
  {m : ℝ} {z : X → H} {x₀ : X}

omit [CompleteSpace H] in
/-- The Jacobian `J = (I - D W)⁻¹ D U` of the equilibrium solves the linear equilibrium equation
`J = D (W J + U)` obtained by differentiating `z = R (W z + U x + b)`. -/
theorem inverse_comp_eq_comp_add (hE : IsUnit (ContinuousLinearMap.id ℝ H - D ∘L W)) :
    Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) ∘L D ∘L U =
      D ∘L (W ∘L (Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) ∘L D ∘L U) + U) := by
  have h := Ring.mul_inverse_cancel _ hE
  ext v
  have hv : Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) (D (U v)) -
      D (W (Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) (D (U v)))) = D (U v) :=
    congrArg (fun A : H →L[ℝ] H ↦ A (D (U v))) h
  simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
  linear_combination (norm := module) hv

/-- **Differentiability of the equilibrium** [WinstonKolter2020, Theorem 2][WinstonKolter2020]:
if `R` is firmly nonexpansive, `I - W` is `m`-strongly monotone with `m > 0`,
`z x = R (W z x + U x + b)` for every input `x`, and `R` has the Fréchet derivative `D` at
`W z x₀ + U x₀ + b`, then `I - D W` is invertible (`ConvexAnalysis.isUnit_id_sub_comp`) and `z`
has the derivative `(I - D W)⁻¹ D U` at `x₀`. Only differentiability of `R` at the one point
is assumed; the proof uses that `z` is Lipschitz instead of the implicit function theorem. -/
theorem hasFDerivAt_of_forall_isFixedPt_layer (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : ∀ x, IsFixedPt (layer W (U x + b) R) (z x))
    (hD : HasFDerivAt R D (W (z x₀) + (U x₀ + b))) :
    HasFDerivAt z (Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) ∘L D ∘L U) x₀ := by
  set E := ContinuousLinearMap.id ℝ H - D ∘L W
  have hE : IsUnit E := isUnit_id_sub_comp (hR.of_hasFDerivAt hD) hm hW
  set y : X → H := fun x ↦ W (z x) + (U x + b)
  have hzy : ∀ x, R (y x) = z x := hz
  have hyc : Continuous y := by
    have := (lipschitzWith_of_forall_isFixedPt_layer hR hm hW hz).continuous
    fun_prop
  have e : ∀ x, y x - y x₀ = W (z x - z x₀) + U (x - x₀) := fun x ↦ by
    simp only [y, map_sub]
    abel
  have h1 := hD.isLittleO.comp_tendsto (hyc.tendsto x₀)
  have h2 : (fun x ↦ y x - y x₀) =O[𝓝 x₀] (fun x ↦ x - x₀) := by
    refine IsBigO.of_bound (‖W‖ * (‖U‖ / m) + ‖U‖) (Eventually.of_forall fun x ↦ ?_)
    rw [e]
    calc ‖W (z x - z x₀) + U (x - x₀)‖ ≤ ‖W (z x - z x₀)‖ + ‖U (x - x₀)‖ := norm_add_le _ _
      _ ≤ ‖W‖ * ‖z x - z x₀‖ + ‖U‖ * ‖x - x₀‖ := add_le_add (W.le_opNorm _) (U.le_opNorm _)
      _ ≤ ‖W‖ * (‖U‖ / m * ‖x - x₀‖) + ‖U‖ * ‖x - x₀‖ := by
        gcongr
        exact norm_sub_le_of_forall_isFixedPt_layer hR hm hW hz x x₀
      _ = _ := by ring
  have h3 := ((Ring.inverse E).isBigO_comp _ _).trans_isLittleO (h1.trans_isBigO h2)
  refine HasFDerivAt.of_isLittleO (h3.congr_left fun x ↦ ?_)
  have hinv : Ring.inverse E (E (z x - z x₀)) = z x - z x₀ :=
    congrArg (fun A : H →L[ℝ] H ↦ A (z x - z x₀)) (Ring.inverse_mul_cancel E hE)
  have e2 : R (y x) - R (y x₀) - D (y x - y x₀) = E (z x - z x₀) - D (U (x - x₀)) := by
    simp only [hzy, e, map_add, E, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply]
    abel
  show Ring.inverse E (R (y x) - R (y x₀) - D (y x - y x₀)) = _
  rw [e2, map_sub, hinv]
  rfl

/-- **The backward equilibrium exists**: if `D` is firmly nonexpansive and `I - W` is
`m`-strongly monotone with `m > 0`, then for every `g` there is exactly one `v` with
`v = D† (W† v + g)`, the equilibrium of the network with weight `W†` and linear activation
`D†`, which satisfy the same hypotheses. -/
theorem existsUnique_isFixedPt_layer_adjoint (hD : IsFirmlyNonexpansive D) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (g : H) :
    ∃! v, IsFixedPt (layer (ContinuousLinearMap.adjoint W) g (ContinuousLinearMap.adjoint D)) v :=
  existsUnique_isFixedPt_layer hD.adjoint hm (fun v ↦ by
    have h := hW v
    rw [inner_sub_left, real_inner_comm v (W v)] at h
    rwa [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]) g

end Backward

section Backpropagation

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {R : H → H}
  {W D : H →L[ℝ] H} {U : X →L[ℝ] H} {b : H} {m : ℝ} {z : X → H} {x₀ : X}

/-- **Backpropagation through the equilibrium**
[WinstonKolter2020, Theorems 2 and 3][WinstonKolter2020]: under the hypotheses of
`ConvexAnalysis.hasFDerivAt_of_forall_isFixedPt_layer`, if a loss `ℓ` has the gradient `g` at
`z x₀` and `v = D† (W† v + g)` (the backward equilibrium,
`ConvexAnalysis.existsUnique_isFixedPt_layer_adjoint`), then `ℓ ∘ z` has the gradient `U† v` at
`x₀`. Equivalently `∇(ℓ ∘ z) = U† D† (I - D W)⁻† g`: the vector–Jacobian product is the
equilibrium of a linear network with weight `W†` and activation `D†`, to which the
forward–backward and Peaceman–Rachford iterations apply. -/
theorem hasGradientAt_comp_of_forall_isFixedPt_layer (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : ∀ x, IsFixedPt (layer W (U x + b) R) (z x))
    (hD : HasFDerivAt R D (W (z x₀) + (U x₀ + b))) {ℓ : H → ℝ} {g v : H}
    (hℓ : HasGradientAt ℓ g (z x₀))
    (hv : IsFixedPt (layer (ContinuousLinearMap.adjoint W) g (ContinuousLinearMap.adjoint D)) v) :
    HasGradientAt (ℓ ∘ z) (ContinuousLinearMap.adjoint U v) x₀ := by
  have hzD := hasFDerivAt_of_forall_isFixedPt_layer hR hm hW hz hD
  have hJ := inverse_comp_eq_comp_add (U := U) (isUnit_id_sub_comp (hR.of_hasFDerivAt hD) hm hW)
  set J := Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) ∘L D ∘L U
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hℓ.hasFDerivAt.comp x₀ hzD using 1
  ext h
  have hq : J h = D (W (J h) + U h) := by
    conv_lhs => rw [hJ]
    rfl
  have hv' : ContinuousLinearMap.adjoint D (ContinuousLinearMap.adjoint W v + g) = v := hv
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]
  symm
  calc ⟪g, J h⟫_ℝ = ⟪ContinuousLinearMap.adjoint W v + g, J h⟫_ℝ - ⟪v, W (J h)⟫_ℝ := by
        rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left]
        ring
    _ = ⟪ContinuousLinearMap.adjoint W v + g, D (W (J h) + U h)⟫_ℝ - ⟪v, W (J h)⟫_ℝ := by
        rw [← hq]
    _ = ⟪v, W (J h) + U h⟫_ℝ - ⟪v, W (J h)⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hv']
    _ = ⟪v, U h⟫_ℝ := by
        rw [inner_add_right]
        ring

end Backpropagation

section Parameterization

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The weight `W = (1 - m) I - A† A + B - B†` of a monotone operator equilibrium network
[WinstonKolter2020, (5)][WinstonKolter2020], for `A : H →L[ℝ] K` and `B : H →L[ℝ] H`. -/
noncomputable def monDEQWeight (m : ℝ) (A : H →L[ℝ] K) (B : H →L[ℝ] H) : H →L[ℝ] H :=
  (1 - m) • ContinuousLinearMap.id ℝ H - ContinuousLinearMap.adjoint A ∘L A + B -
    ContinuousLinearMap.adjoint B

/-- For `W = (1 - m) I - A† A + B - B†`, `⟪(I - W) v, v⟫ = m ‖v‖² + ‖A v‖²`. -/
theorem inner_sub_monDEQWeight_apply (m : ℝ) (A : H →L[ℝ] K) (B : H →L[ℝ] H) (v : H) :
    ⟪v - monDEQWeight m A B v, v⟫_ℝ = m * ‖v‖ ^ 2 + ‖A v‖ ^ 2 := by
  simp only [monDEQWeight, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  rw [show v - ((1 - m) • v - ContinuousLinearMap.adjoint A (A v) + B v -
      ContinuousLinearMap.adjoint B v) = m • v + ContinuousLinearMap.adjoint A (A v) - B v +
      ContinuousLinearMap.adjoint B v by module, inner_add_left, inner_sub_left, inner_add_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v (B v)]
  ring

/-- **The weights of a monotone operator equilibrium network are strongly monotone**
[WinstonKolter2020, Proposition 1][WinstonKolter2020] (one direction): for
`W = (1 - m) I - A† A + B - B†`, `I - W` is `m`-strongly monotone,
`m ‖v‖² ≤ ⟪(I - W) v, v⟫`. -/
theorem mul_norm_sq_le_inner_sub_monDEQWeight_apply (m : ℝ) (A : H →L[ℝ] K) (B : H →L[ℝ] H)
    (v : H) : m * ‖v‖ ^ 2 ≤ ⟪v - monDEQWeight m A B v, v⟫_ℝ := by
  rw [inner_sub_monDEQWeight_apply]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Every strongly monotone `I - W` has the form of a monotone operator equilibrium network**
[WinstonKolter2020, Proposition 1][WinstonKolter2020] (the other direction, in finite
dimensions): if `m ‖v‖² ≤ ⟪(I - W) v, v⟫` for all `v`, then
`W = (1 - m) I - A† A + B - B†` for some `A : H →L[ℝ] EuclideanSpace ℝ (Fin n)` and `B`. The
symmetric part of `(1 - m) I - W` is positive, hence a sum of rank-one operators `u i ⊗ u i`
(`ContinuousLinearMap.isPositive_iff_eq_sum_rankOne`), and `A v = (⟪u i, v⟫)ᵢ`. -/
theorem exists_eq_monDEQWeight [FiniteDimensional ℝ H] {W : H →L[ℝ] H} {m : ℝ}
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) :
    ∃ (n : ℕ) (A : H →L[ℝ] EuclideanSpace ℝ (Fin n)) (B : H →L[ℝ] H),
      W = monDEQWeight m A B := by
  set S := (1 - m) • ContinuousLinearMap.id ℝ H - W
  set P := (2 : ℝ)⁻¹ • (S + ContinuousLinearMap.adjoint S)
  have hP : P.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [P, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_add,
        LinearMap.smul_apply, LinearMap.add_apply, ContinuousLinearMap.coe_coe,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      ring
    · have h := hW x
      simp only [P, S, smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply,
        inner_add_left, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, inner_sub_left, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq] at h ⊢
      rw [real_inner_comm x (W x)] at *
      nlinarith
  obtain ⟨n, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1 hP
  set A : H →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i, InnerProductSpace.rankOne ℝ (EuclideanSpace.single i (1 : ℝ)) (u i)
  have hA : ContinuousLinearMap.adjoint A ∘L A = P := by
    rw [hu]
    ext v
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    simp [A, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, PiLp.single_apply, mul_comm]
  refine ⟨n, A, (4 : ℝ)⁻¹ • (ContinuousLinearMap.adjoint S - S), ?_⟩
  ext v
  have hv := congrArg (fun T : H →L[ℝ] H ↦ T v) hA
  simp only [ContinuousLinearMap.comp_apply] at hv
  simp only [monDEQWeight, sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, hv, map_sub, map_smul, ContinuousLinearMap.adjoint_adjoint,
    P, S]
  module

end Parameterization

section DeepLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : H → H}
  {W : H →L[ℝ] H} {b : H} {α : ℝ} {ρ : ℕ → ℝ} {x : ℕ → H}

/-- **A layer with a firmly nonexpansive activation is averaged**
[CombettesPesquet2020a, Theorem 3.8][CombettesPesquet2020a] for one layer (`m = 1`, where
Condition 3.1 reads `‖W v - 2 (1 - α) v‖ + ‖W v‖ ≤ 2 α ‖v‖`): if `P` is firmly nonexpansive and
`α ∈ [0, 1]`, then `x ↦ P (W x + b)` is `α`-averaged (in norm form). The condition holds if
`‖W - 2 (1 - α) I‖ + ‖W‖ ≤ 2 α`
[CombettesPesquet2020a, Proposition 3.6 (iii)][CombettesPesquet2020a], and it forces
`α ≥ 1 / 2` unless `H = 0` [CombettesPesquet2020a, Remark 3.2][CombettesPesquet2020a]. -/
theorem IsFirmlyNonexpansive.isNormAveraged_layer (hP : IsFirmlyNonexpansive P)
    (hα : α ∈ Icc 0 1) (hW : ∀ v, ‖W v - (2 * (1 - α)) • v‖ + ‖W v‖ ≤ 2 * α * ‖v‖) (b : H) :
    IsNormAveraged α (layer W b P) := by
  refine ⟨hα, fun x y ↦ ?_⟩
  set Q := fun u ↦ (2 : ℝ) • P u - u
  have hQ : ‖Q (W x + b) - Q (W y + b)‖ ≤ ‖W (x - y)‖ := by
    have h := hP.lipschitzWith_two_smul_sub.norm_sub_le (W x + b) (W y + b)
    rwa [NNReal.coe_one, one_mul, add_sub_add_right_eq_sub, ← map_sub] at h
  have e : layer W b P x - layer W b P y - (1 - α) • (x - y) =
      (2 : ℝ)⁻¹ • ((W (x - y) - (2 * (1 - α)) • (x - y)) + (Q (W x + b) - Q (W y + b))) := by
    simp only [layer_apply, Q, map_sub]
    module
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h1 := norm_add_le (W (x - y) - (2 * (1 - α)) • (x - y)) (Q (W x + b) - Q (W y + b))
  have h2 := hW (x - y)
  linarith

/-- **Convergence of a deep weight-tied network**
[CombettesPesquet2020a, Theorem 4.7 (ii)][CombettesPesquet2020a] for one repeated layer (their
Model 4.1 with `m = 1`): if `P` is firmly nonexpansive (for example `P = prox φ`,
`ConvexAnalysis.IsProx`), the layer `T = P (W · + b)` satisfies the condition of
`ConvexAnalysis.IsFirmlyNonexpansive.isNormAveraged_layer` with `α ∈ (0, 1]` and has a fixed
point, and `ρ k ∈ [0, 1 / α]` with `∑ ρ k (1 - α ρ k) = ∞`, then the outputs `x k` of the relaxed
network of depth `k`, `x (k + 1) = x k + ρ k (T (x k) - x k)`, converge weakly to a fixed point
`z` of `T`, that is a solution of the variational inequality
`b ∈ z - W z + ∂φ z` [CombettesPesquet2020a, Proposition 4.3 (i)][CombettesPesquet2020a]
(`ConvexAnalysis.isFixedPt_layer_iff_zero_mem_subdifferential_add`). -/
theorem layer_relaxed_exists_tendsto_toWeakSpace [CompleteSpace H] (hP : IsFirmlyNonexpansive P)
    (hα : α ∈ Ioc 0 1) (hW : ∀ v, ‖W v - (2 * (1 - α)) • v‖ + ‖W v‖ ≤ 2 * α * ‖v‖)
    (hfix : ∃ z, IsFixedPt (layer W b P) z) (hρ : ∀ k, ρ k ∈ Icc 0 α⁻¹)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ρ k * (1 - α * ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (layer W b P (x k) - x k)) :
    ∃ z, IsFixedPt (layer W b P) z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨Q, hQ, hTQ⟩ :=
    (hP.isNormAveraged_layer (Ioc_subset_Icc_self hα) hW b).exists_eq hα.1
  have hsub : ∀ u, layer W b P u - u = α • (Q u - u) := fun u ↦ by
    rw [hTQ u]
    module
  have hfixQ : ∀ z, IsFixedPt Q z ↔ IsFixedPt (layer W b P) z := fun z ↦ by
    rw [IsFixedPt, IsFixedPt, ← sub_eq_zero, ← sub_eq_zero (a := layer W b P z), hsub z,
      smul_eq_zero, or_iff_right hα.1.ne']
  have ht : ∀ k, α * ρ k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨mul_nonneg hα.1.le (hρ k).1, by
      have := mul_le_mul_of_nonneg_left (hρ k).2 hα.1.le
      rwa [mul_inv_cancel₀ hα.1.ne'] at this⟩
  have hx' : ∀ k, x (k + 1) = x k + (α * ρ k) • (Q (x k) - x k) := fun k ↦ by
    rw [hx k, hsub, smul_smul, mul_comm]
  have hsum' : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α * ρ k * (1 - α * ρ k)) atTop atTop := by
    have := hsum.const_mul_atTop hα.1
    refine this.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨z0, hz0⟩ := hfix
  obtain ⟨z, hz, hlim⟩ := krasnoselskiiMann_exists_tendsto_toWeakSpace hQ
    ⟨z0, (hfixQ z0).2 hz0⟩ ht hsum' hx'
  exact ⟨z, (hfixQ z).1 hz, hlim⟩

/-- **Convergence of a deep weight-tied network** with the plain layers
`x (k + 1) = P (W x k + b)` (`ρ k = 1`) when the layer is `α`-averaged with `α < 1`
[CombettesPesquet2020a, Theorem 4.7 (ii)][CombettesPesquet2020a]: the outputs converge weakly to
a fixed point of the layer. -/
theorem layer_iterate_exists_tendsto_toWeakSpace [CompleteSpace H] (hP : IsFirmlyNonexpansive P)
    (hα : α ∈ Ioo 0 1) (hW : ∀ v, ‖W v - (2 * (1 - α)) • v‖ + ‖W v‖ ≤ 2 * α * ‖v‖)
    (hfix : ∃ z, IsFixedPt (layer W b P) z) (hx : ∀ k, x (k + 1) = layer W b P (x k)) :
    ∃ z, IsFixedPt (layer W b P) z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  refine layer_relaxed_exists_tendsto_toWeakSpace hP (Ioo_subset_Ioc_self hα) hW hfix (ρ := 1)
    (fun _ ↦ ⟨zero_le_one, one_le_inv₀ hα.1 |>.2 hα.2.le⟩) ?_ fun k ↦ by simp [hx k]
  simp only [Pi.one_apply, one_mul, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hα.2)

end DeepLimit

end ConvexAnalysis
