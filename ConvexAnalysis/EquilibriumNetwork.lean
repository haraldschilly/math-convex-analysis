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
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.CStarAlgebra.Matrix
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
or resolvents of monotone operators, the Lipschitz bound of Pabbaraju, Winston and Kolter
[PabbarajuWinstonKolter2021], and the limit of a deep weight-tied network of Combettes and Pesquet
[CombettesPesquet2020a] for one repeated layer.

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
* `ConvexAnalysis.IsFirmlyNonexpansive.isMaximalMonotone_inv_sub`: a firmly nonexpansive `R` is
  the resolvent of the maximal monotone operator `R⁻¹ - id` [BC, Proposition 23.8][BC].
* `ConvexAnalysis.existsUnique_isFixedPt_layer`: **existence and uniqueness of the equilibrium**
  for every bias, for firmly nonexpansive `R` and strongly monotone `I - W`
  [WinstonKolter2020, Section 3.3][WinstonKolter2020];
  `ConvexAnalysis.exists_forall_isFixedPt_layer` gives the equilibrium map `x ↦ z x`.
* `ConvexAnalysis.mul_norm_sub_le_of_isFixedPt_layer`,
  `ConvexAnalysis.norm_sub_le_of_forall_isFixedPt_layer`,
  `ConvexAnalysis.lipschitzWith_of_forall_isFixedPt_layer`: **Lipschitz dependence** on the bias,
  `m ‖z - z'‖ ≤ ‖c - c'‖`, and on the input, `‖z x - z x'‖ ≤ ‖U‖ / m * ‖x - x'‖`
  [PabbarajuWinstonKolter2021][PabbarajuWinstonKolter2021].
* `ConvexAnalysis.mul_norm_sq_le_inner_sub_monDEQWeight_apply` and
  `ConvexAnalysis.exists_eq_monDEQWeight`: [WinstonKolter2020, Proposition 1][WinstonKolter2020],
  `W = (1 - m) I - A† A + B - B†` makes `I - W` `m`-strongly monotone in every Hilbert space, and
  in finite dimensions every such `W` has this form with `A, B : H →L[ℝ] H`.
* `ConvexAnalysis.forwardBackward_norm_sub_le_of_isFixedPt_layer` and
  `ConvexAnalysis.forwardBackward_tendsto_of_isFixedPt_layer`: **linear convergence of the
  forward–backward iteration** `x (k + 1) = J_{α T} (x k - α ((I - W) x k - c))`
  [WinstonKolter2020, (6)][WinstonKolter2020], `‖x k - z⋆‖ ≤ q ^ k ‖x 0 - z⋆‖` with
  `q = √(1 - 2 α m + α² ‖I - W‖²) < 1` for `0 < α < 2 m / ‖I - W‖²`
  ([BC, Proposition 26.16 (ii)][BC]);
  `ConvexAnalysis.exists_isFixedPt_layer_forwardBackward_prox_tendsto` is the form with
  `prox_{α f}`, and `ConvexAnalysis.exists_isFixedPt_layer_damped_projection_tendsto` the damped
  iteration `z ↦ P_C ((1 - α) z + α (W z + c))` for projections (ReLU, saturation), where
  `prox_{α ι_C} = P_C` (`ConvexAnalysis.prox_const_mul_convexIndicator`). For activations whose
  `T` takes cone values, `J_{α T} = R`
  (`ConvexAnalysis.sub_mem_const_smul_of_resolvent_of_cone`).
* `ConvexAnalysis.peacemanRachford_norm_sub_le_of_isFixedPt_layer`,
  `ConvexAnalysis.peacemanRachford_tendsto_of_isFixedPt_layer` and
  `ConvexAnalysis.exists_isFixedPt_layer_peacemanRachford_prox_tendsto`: **linear convergence of
  the Peaceman–Rachford iteration** of [WinstonKolter2020, (7) and Algorithm 2][WinstonKolter2020]
  for every step `α > 0`, `u (k + 1) = (2 J_{α B} - id) (2 J_{α T} - id) (u k)` with
  `B = (I - W) · - c`, with the factor `√(1 - 4 α m / (1 + α ‖I - W‖)²)` for `u k` and the
  outputs `J_{α T} (u k)`: the reflection in `B` is a contraction
  (`ConvexAnalysis.norm_two_smul_sub_sub_sq_le`), and
  `J_{α B} y = (I + α (I - W))⁻¹ (y + α c)` (`ConvexAnalysis.resolventMap_smul_sub_apply_sub`).
  `ConvexAnalysis.peacemanRachfordStep_tendsto_of_isFixedPt_layer` is the iteration in the order
  of [BC, (26.51)][BC], from [BC, Proposition 26.13][BC].
* `ConvexAnalysis.HasFDerivAt.isFirmlyNonexpansive`: the derivative of a firmly nonexpansive map
  is firmly nonexpansive; `ConvexAnalysis.IsFirmlyNonexpansive.adjoint`: so is the adjoint of a
  firmly nonexpansive bounded linear map; these maps form a closed convex set
  (`ConvexAnalysis.convex_setOf_isFirmlyNonexpansive`,
  `ConvexAnalysis.isClosed_setOf_isFirmlyNonexpansive`), which contains the diagonal maps with
  entries in `[0, 1]` (`ConvexAnalysis.isFirmlyNonexpansive_toEuclideanCLM_diagonal`), the
  derivatives of separable activations (`ConvexAnalysis.hasFDerivAt_euclideanSpace_apply`, a
  case of the chain rule at kinks `ConvexAnalysis.hasFDerivAt_separableActivation_comp`);
  `ConvexAnalysis.continuous_toEuclideanCLM_diagonal` and the coordinatewise derivative of
  curves `ConvexAnalysis.hasDerivAt_euclideanSpace_iff`.
* `ConvexAnalysis.IsFirmlyNonexpansive.isUnit_id_sub_comp`: **`I - D W` is invertible** for
  firmly nonexpansive linear `D` and strongly monotone `I - W`
  [WinstonKolter2020, Theorem 2][WinstonKolter2020], with
  `‖(I - D W)⁻¹‖ ≤ 1 + ‖W‖ / m` (`ConvexAnalysis.IsFirmlyNonexpansive.norm_inverse_id_sub_comp_le`).
* `ConvexAnalysis.hasFDerivAt_of_eventually_isFixedPt_layer`: **differentiability of the
  equilibrium in the parameters** [WinstonKolter2020, Theorem 2][WinstonKolter2020], for weights
  `W θ` and biases `c θ` differentiable at `θ₀`, if `R` has the derivative `D` at the
  equilibrium, then `z` has the derivative `(I - D W θ₀)⁻¹ D (W' (·) z θ₀ + c')`;
  `ConvexAnalysis.hasFDerivAt_of_forall_isFixedPt_layer` is the input derivative
  `(I - D W)⁻¹ D U`, which solves `J = D (W J + U)` (`ConvexAnalysis.inverse_comp_eq_comp_add`).
* `ConvexAnalysis.adjoint_inverse_id_sub_comp_apply` and
  `ConvexAnalysis.inner_inverse_id_sub_comp_apply`: **the backward equilibrium**
  [WinstonKolter2020, Theorems 2 and 3, (11)–(13)][WinstonKolter2020], for `v = D† (W† v + g)`
  (which exists, `ConvexAnalysis.existsUnique_isFixedPt_layer_adjoint`),
  `(I - D W)⁻† g = g + W† v` and `⟪g, (I - D W)⁻¹ D e⟫ = ⟪v, e⟫`, for every firmly nonexpansive
  linear `D`, without derivatives.
* **Backpropagation through the equilibrium**: with `g = ∇ℓ (z⋆)`, the derivative of `ℓ ∘ z` in
  the parameters is `h ↦ ⟪v, W' h z⋆ + c' h⟫`
  (`ConvexAnalysis.hasFDerivAt_comp_of_eventually_isFixedPt_layer`); the gradient in the input is
  `U† v` (`ConvexAnalysis.hasGradientAt_comp_of_forall_isFixedPt_layer`), in the bias `v`
  (`ConvexAnalysis.hasGradientAt_comp_of_forall_isFixedPt_layer_bias`), in `U` the map
  `δU ↦ ⟪v, δU x⟫` (`ConvexAnalysis.hasFDerivAt_comp_of_forall_isFixedPt_layer_inputWeight`),
  and in `W` the map `δW ↦ ⟪v, δW z⋆⟫`
  (`ConvexAnalysis.hasFDerivAt_comp_of_eventually_isFixedPt_layer_weight`).
* `ConvexAnalysis.IsFirmlyNonexpansive.isNormAveraged_layer`:
  [CombettesPesquet2020a, Theorem 3.8][CombettesPesquet2020a] for one layer, `P (W · + b)` is
  `α`-averaged if `‖W v - 2 (1 - α) v‖ + ‖W v‖ ≤ 2 α ‖v‖`, which follows from
  `‖W - 2 (1 - α) I‖ + ‖W‖ ≤ 2 α` (`ConvexAnalysis.norm_apply_sub_smul_add_norm_apply_le`).
* `ConvexAnalysis.layer_relaxed_exists_tendsto_toWeakSpace`,
  `ConvexAnalysis.layer_iterate_exists_tendsto_toWeakSpace`: **the deep limit**
  [CombettesPesquet2020a, Theorem 4.7 (ii)][CombettesPesquet2020a] for one repeated layer, the
  outputs of the relaxed weight-tied network of depth `k` converge weakly to a solution of the
  variational inequality `b ∈ z - W z + ∂φ z`.

## Implementation notes

The equilibrium is not a definition: the theorems take a point `z` or a map `z` with
`Function.IsFixedPt (layer W (U x + b) R) (z x)`, and `ConvexAnalysis.existsUnique_isFixedPt_layer`
provides it in complete spaces. The activation is a firmly nonexpansive `R`, the resolvent of the
maximal monotone operator `R⁻¹ - id`; the splitting theorems take a monotone `T` with
`y - R y ∈ T (R y)` and resolvents `Rα` of `α T` and `J` of `α ((I - W) · - c)` as hypotheses, so
that they need no completeness. Existence is [BC, Proposition 22.11 (ii)][BC] for the maximal
monotone and strongly monotone operator `(R⁻¹ - id) + (I - W) - c`
(`ConvexAnalysis.IsMaximalMonotone.existsUnique_zero_mem_of_isStronglyMonotone`).

Uniqueness and the Lipschitz bounds follow from strong monotonicity of
`(R⁻¹ - id) + (I - W)`, which takes the value `c` at the equilibrium for `c`
(`ConvexAnalysis.IsStronglyMonotone.mul_norm_sub_le`). The same bound applied to the linear
activation `D` (the derivative of `R`, firmly nonexpansive as a limit of difference quotients)
shows that `(I - D W) v = w` has exactly one solution, `v = w + v'` with `v' = D (W v' + W w)`, so
`I - D W` is invertible by the open mapping theorem (`ContinuousLinearMap.isUnit_iff_bijective`).
[WinstonKolter2020] proves this for diagonal `D` with entries in `[0, 1]` (the Clarke Jacobian of
a separable activation) by an eigenvalue argument in finite dimensions. Differentiability needs
only a Fréchet derivative of `R` at the one point: the equilibrium is calm,
`m ‖z θ - z θ₀‖ ≤ ‖c θ - c θ₀ + (W θ - W θ₀) z θ₀‖`, so the remainder of `R` composed with it is
`o(‖θ - θ₀‖)`, and no implicit function theorem is needed.
[WinstonKolter2020, Theorem 2][WinstonKolter2020] also allows Clarke generalized Jacobians at
points where `R` is not differentiable; this is not formalized, but the vector–Jacobian identity
`ConvexAnalysis.inner_inverse_id_sub_comp_apply` holds for every firmly nonexpansive `D`. The
backward equilibrium `v = D† (W† v + g)` is our form of
[WinstonKolter2020, Theorem 3][WinstonKolter2020], which writes `D = (I + D')⁻¹` for diagonal `D`
and solves the splitting problem for `D'`; `(I - D W)⁻† g = g + W† v` is their (13).

The forward–backward theorem is [BC, Proposition 26.16 (ii)][BC] with an explicit rate and
without its assumption `m ≤ ‖I - W‖`; the step uses the resolvent of `α T`, which is `R` itself
only when the values of `T` are cones. [WinstonKolter2020] writes `prox_f^α` for it and allows
`α ≤ 2 m / ‖I - W‖²`, but at equality the factor is `1`; the boundary case is excluded. The
Peaceman–Rachford iteration of [WinstonKolter2020, (7)][WinstonKolter2020] reflects in `T` first
and outputs `z k = J_{α T} (u k)`; the library's `ConvexAnalysis.peacemanRachfordStep` follows
[BC, (26.51)][BC] and reflects in `B` first, and its iterates are `x k = 2 z k - u k`. In (7) the
linear step reads `- α (U x + b)`; Algorithm 2 has `+`, which is correct and agrees with their
(A6), `R_F x = (I + α G)⁻¹ (x - α h)` for `F x = G x + h` with `h = -(U x + b)`.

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
  Advances in Neural Information Processing Systems 33 (2020), 10718–10728; arXiv:2006.08591.
* [C. Pabbaraju, E. Winston, J. Z. Kolter, *Estimating Lipschitz constants of monotone deep
  equilibrium models*][PabbarajuWinstonKolter2021], ICLR 2021.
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

omit [InnerProductSpace ℝ H] in
/-- A map `R` is the resolvent of `T z = {u | R (z + u) = z}`: `y - R y ∈ T (R y)`. -/
theorem sub_mem_inv_sub (R : H → H) (y : H) : y - R y ∈ {u | R (R y + u) = R y} :=
  show R (R y + (y - R y)) = R y by rw [add_sub_cancel]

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

/-- **A firmly nonexpansive map is a resolvent** [BC, Proposition 23.8 (iii)][BC]: if
`R : H → H` is firmly nonexpansive, then `T z = {u | R (z + u) = z}` (that is, `R⁻¹ - id`) is
maximal monotone, and `R` is its resolvent (`ConvexAnalysis.sub_mem_inv_sub`). This direction
needs no completeness. -/
theorem IsFirmlyNonexpansive.isMaximalMonotone_inv_sub (hR : IsFirmlyNonexpansive R) :
    IsMaximalMonotone fun z ↦ {u | R (z + u) = z} :=
  hR.isMonotoneOp_inv_sub.isMaximalMonotone_of_surjective fun y ↦ ⟨R y, sub_mem_inv_sub R y⟩

/-- If `I - W` is `m`-strongly monotone, `m ‖v‖² ≤ ⟪(I - W) v, v⟫`, then so is the affine operator
`z ↦ {(I - W) z - c}`. -/
theorem isStronglyMonotone_sub_apply_sub (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (c : H) :
    IsStronglyMonotone m fun z ↦ ({z - W z - c} : Set H) :=
  isStronglyMonotone_singleton_iff.2 fun x y ↦ by
    rw [show x - W x - c - (y - W y - c) = (x - y) - W (x - y) by rw [map_sub]; abel,
      real_inner_comm]
    exact hW (x - y)

/-- **Stability of the equilibrium**: if `R` is firmly nonexpansive and
`m ‖v‖² ≤ ⟪(I - W) v, v⟫` for all `v`, then the equilibria `z = R (W z + c)` and
`z' = R (W z' + c')` satisfy `m ‖z - z'‖ ≤ ‖c - c'‖`: `c` lies in the value at `z` of the
`m`-strongly monotone operator `(R⁻¹ - id) + (I - W)`. -/
theorem mul_norm_sub_le_of_isFixedPt_layer (hR : IsFirmlyNonexpansive R)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : IsFixedPt (layer W c R) z)
    (hz' : IsFixedPt (layer W c' R) z') : m * ‖z - z'‖ ≤ ‖c - c'‖ := by
  have hS := (isStronglyMonotone_sub_apply_sub hW 0).add_left hR.isMonotoneOp_inv_sub
  have hmem : ∀ {c z : H}, IsFixedPt (layer W c R) z →
      c ∈ {u | R (z + u) = z} + ({z - W z - 0} : Set H) := fun {c z} hz ↦
    ⟨W z + c - z, show R (z + (W z + c - z)) = z by rw [add_sub_cancel]; exact hz,
      z - W z - 0, rfl, by simp⟩
  exact hS.mul_norm_sub_le (hmem hz) (hmem hz')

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

/-- **Existence and uniqueness of the equilibrium**
[WinstonKolter2020, Section 3.3][WinstonKolter2020]: if `R` is firmly nonexpansive (for example a
proximity operator, `ConvexAnalysis.IsProx.isFirmlyNonexpansive`) and `I - W` is `m`-strongly
monotone, `m ‖v‖² ≤ ⟪(I - W) v, v⟫` with `m > 0`, then for every bias `c` there is exactly one
`z` with `z = R (W z + c)`. -/
theorem existsUnique_isFixedPt_layer [CompleteSpace H] (hR : IsFirmlyNonexpansive R)
    (hm : 0 < m) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (c : H) :
    ∃! z, IsFixedPt (layer W c R) z := by
  have hT := hR.isMaximalMonotone_inv_sub
  have hB := isStronglyMonotone_sub_apply_sub hW c
  have hsum := hT.add_continuous (hB.isMonotoneOp hm.le) (by fun_prop)
  have hs := hB.add_left hT.1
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

/-- The square root of the contraction factor is less than `1` for `0 < α < 2 m / ‖I - W‖²`.
[WinstonKolter2020, Section 3.4][WinstonKolter2020] allows `α ≤ 2 m / ‖I - W‖²`, but at equality
the factor is `1`; the boundary case is excluded here. -/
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
theorem sub_mem_const_smul_of_resolvent_of_cone (hR : ∀ y, y - R y ∈ T (R y))
    (hcone : ∀ z, ∀ t : ℝ, 0 < t → ∀ u ∈ T z, t • u ∈ T z) (hα : 0 < α) (y : H) :
    y - R y ∈ α • T (R y) := by
  refine (mem_smul_set_iff_inv_smul_mem₀ hα.ne' _ _).2 ?_
  exact hcone _ _ (inv_pos.2 hα) _ (hR y)

/-- The forward step is a damped layer: `x - α ((I - W) x - c) = (1 - α) x + α (W x + c)`
[WinstonKolter2020, (6)][WinstonKolter2020]. -/
theorem sub_smul_sub_sub_eq (W : H →L[ℝ] H) (c x : H) (α : ℝ) :
    x - α • (x - W x - c) = (1 - α) • x + α • (W x + c) := by
  module

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- A positive multiple of an indicator function is the indicator function: `α ι_C = ι_C`. -/
theorem const_mul_convexIndicator {C : Set H} (hα : 0 < α) :
    (fun y ↦ (α : EReal) * convexIndicator C y) = convexIndicator C := by
  funext y
  by_cases hy : y ∈ C
  · simp [convexIndicator_of_mem hy]
  · rw [convexIndicator_of_notMem hy]
    exact EReal.coe_mul_top_of_pos hα

omit [InnerProductSpace ℝ H] in
/-- The projection onto `C` is the proximity operator of `α ι_C` for every `α > 0`:
`prox_{α ι_C} = prox_{ι_C}`. -/
theorem prox_const_mul_convexIndicator {C : Set H} (hα : 0 < α) :
    prox (fun y ↦ (α : EReal) * convexIndicator C y) = prox (convexIndicator C) := by
  rw [const_mul_convexIndicator hα]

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

/-- **Linear convergence of the damped iteration for projections** (ReLU, saturation): for a
nonempty closed convex `C`, `I - W` `m`-strongly monotone with `m > 0`,
`0 < α < 2 m / ‖I - W‖²`, and the damped layers `x (k + 1) = P_C ((1 - α) x k + α (W x k + c))`,
the iterates converge linearly to the unique `z⋆ = P_C (W z⋆ + c)`
[WinstonKolter2020, (6)][WinstonKolter2020]. Since `prox_{α ι_C} = P_C`, this is the
forward–backward iteration
(`ConvexAnalysis.exists_isFixedPt_layer_forwardBackward_prox_tendsto`). -/
theorem exists_isFixedPt_layer_damped_projection_tendsto [CompleteSpace H] {C : Set H}
    (hC : Convex ℝ C) (hcl : IsClosed C) (hne : C.Nonempty) (hm : 0 < m) (hα : 0 < α)
    (hα2 : α < 2 * m / ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) ((1 - α) • x k + α • (W (x k) + c))) :
    ∃ zs, IsFixedPt (layer W c (prox (convexIndicator C))) zs ∧ Tendsto x atTop (𝓝 zs) ∧ ∀ k,
      ‖x k - zs‖ ≤
        √(1 - 2 * α * m + α ^ 2 * ‖ContinuousLinearMap.id ℝ H - W‖ ^ 2) ^ k * ‖x 0 - zs‖ :=
  exists_isFixedPt_layer_forwardBackward_prox_tendsto (convexFun_convexIndicator_iff.2 hC)
    (lowerSemicontinuous_convexIndicator_iff.2 hcl) (isProper_convexIndicator_iff.2 hne) hm hα
    hα2 hW fun k ↦ (hx k).trans (by rw [prox_const_mul_convexIndicator hα, sub_smul_sub_sub_eq])

/-- The resolvent of the affine operator `α ((I - W) · - c)` is unique: if `I - W` is monotone
(`m ≥ 0`), `α ≥ 0`, `y - p = α ((I - W) p - c)` and `y - p' = α ((I - W) p' - c)`, then
`p = p'`. -/
theorem eq_of_sub_eq_smul_sub_sub (hα : 0 ≤ α) (hm : 0 ≤ m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) {y p p' : H} (hp : y - p = α • (p - W p - c))
    (hp' : y - p' = α • (p' - W p' - c)) : p = p' := by
  have h : -(p - p') = α • ((p - p') - W (p - p')) := by
    rw [map_sub]
    linear_combination (norm := module) hp - hp'
  have h2 := congrArg (fun v ↦ ⟪p - p', v⟫_ℝ) h
  simp only [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have h3 := mul_le_mul_of_nonneg_left (hW (p - p')) hα
  rw [real_inner_comm] at h3
  have h4 : ‖p - p'‖ ^ 2 ≤ 0 := by nlinarith [mul_nonneg hα hm, sq_nonneg ‖p - p'‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h4 (sq_nonneg _))))

/-- **The reflected resolvent of the affine operator is a contraction**: if `I - W` is
`m`-strongly monotone with `m ≥ 0`, `α ≥ 0` and `J` is the resolvent of `α ((I - W) · - c)`,
`y - J y = α ((I - W) (J y) - c)`, then the reflection `2 J - id` satisfies
`‖(2 J u - u) - (2 J u' - u')‖² ≤ (1 - 4 α m / (1 + α ‖I - W‖)²) ‖u - u'‖²`. With `w = (I + α B) v`
and `v = J u - J u'`, this is `‖(I - α B) v‖² = ‖w‖² - 4 α ⟪B v, v⟫` and `‖w‖ ≤ (1 + α ‖B‖) ‖v‖`
for `B = I - W`. -/
theorem norm_two_smul_sub_sub_sq_le {J : H → H} (hα : 0 ≤ α) (hm : 0 ≤ m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hJ : ∀ y, y - J y = α • (J y - W (J y) - c))
    (u u' : H) :
    ‖((2 : ℝ) • J u - u) - ((2 : ℝ) • J u' - u')‖ ^ 2 ≤
      (1 - 4 * α * m / (1 + α * ‖ContinuousLinearMap.id ℝ H - W‖) ^ 2) * ‖u - u'‖ ^ 2 := by
  set L := ‖ContinuousLinearMap.id ℝ H - W‖
  have hw : u - u' = (J u - J u') + α • ((J u - J u') - W (J u - J u')) := by
    rw [map_sub]
    linear_combination (norm := module) hJ u - hJ u'
  have hr : (2 : ℝ) • J u - u - ((2 : ℝ) • J u' - u') =
      (J u - J u') - α • ((J u - J u') - W (J u - J u')) := by
    rw [show (2 : ℝ) • J u - u - ((2 : ℝ) • J u' - u') = (2 : ℝ) • (J u - J u') - (u - u') by
      module, hw]
    module
  set v := J u - J u'
  have hAv : ‖v - W v‖ ≤ L * ‖v‖ := by
    simpa using (ContinuousLinearMap.id ℝ H - W).le_opNorm v
  have hL : 0 ≤ L := norm_nonneg _
  have hwn : ‖u - u'‖ ≤ (1 + α * L) * ‖v‖ := by
    rw [hw]
    calc ‖v + α • (v - W v)‖ ≤ ‖v‖ + α * ‖v - W v‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hα]
      _ ≤ ‖v‖ + α * (L * ‖v‖) := by gcongr
      _ = (1 + α * L) * ‖v‖ := by ring
  have hkey : ‖v - α • (v - W v)‖ ^ 2 = ‖u - u'‖ ^ 2 - 4 * α * ⟪v - W v, v⟫_ℝ := by
    rw [hw, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_comm]
    ring
  have hpos : 0 < 1 + α * L := by positivity
  have h1 : ‖u - u'‖ ^ 2 / (1 + α * L) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow, mul_comm ‖v‖]
    exact pow_le_pow_left₀ (norm_nonneg _) hwn 2
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * α * m)
  have h3 := mul_le_mul_of_nonneg_left (hW v) hα
  have e : (1 - 4 * α * m / (1 + α * L) ^ 2) * ‖u - u'‖ ^ 2 =
      ‖u - u'‖ ^ 2 - 4 * α * m * (‖u - u'‖ ^ 2 / (1 + α * L) ^ 2) := by ring
  rw [hr, hkey, e]
  nlinarith

/-- The Peaceman–Rachford contraction factor is less than `1` for `α > 0` and `m > 0`. -/
theorem peacemanRachford_rate_lt_one (hα : 0 < α) (hm : 0 < m) :
    √(1 - 4 * α * m / (1 + α * ‖ContinuousLinearMap.id ℝ H - W‖) ^ 2) < 1 := by
  rw [Real.sqrt_lt' one_pos]
  have : 0 < 4 * α * m / (1 + α * ‖ContinuousLinearMap.id ℝ H - W‖) ^ 2 := by positivity
  linarith

/-- The linear map `I + α (I - W)` is invertible for `α > 0` when `I - W` is monotone, in a
Hilbert space; its inverse is the `V` of [WinstonKolter2020, Algorithm 2][WinstonKolter2020]. -/
theorem isUnit_id_add_smul_id_sub [CompleteSpace H] (hα : 0 < α) (hm : 0 ≤ m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) :
    IsUnit (ContinuousLinearMap.id ℝ H + α • (ContinuousLinearMap.id ℝ H - W)) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨fun p p' h ↦ ?_, fun y ↦ ?_⟩
  · have h' : p + α • (p - W p) = p' + α • (p' - W p') := h
    refine eq_of_sub_eq_smul_sub_sub (c := 0) hα.le hm hW (y := p + α • (p - W p)) ?_ ?_
    · simp
    · rw [h']
      simp
  · have hmax := (((isStronglyMonotone_sub_apply_sub hW 0).isMonotoneOp
      hm).isMaximalMonotone_of_continuous (by fun_prop)).const_smul hα
    obtain ⟨p, hp⟩ := hmax.resolvent_nonempty y
    rw [mem_resolvent, Set.smul_set_singleton, mem_singleton_iff, sub_zero] at hp
    exact ⟨p, show p + α • (p - W p) = y by rw [← hp]; abel⟩

/-- The resolvent of the affine operator `α ((I - W) · - c)` is
`V (y + α c)` with `V = (I + α (I - W))⁻¹`. -/
theorem sub_inverse_apply_eq_smul [CompleteSpace H] (hα : 0 < α) (hm : 0 ≤ m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (y : H) :
    y - Ring.inverse (ContinuousLinearMap.id ℝ H + α • (ContinuousLinearMap.id ℝ H - W))
        (y + α • c) =
      α • (Ring.inverse (ContinuousLinearMap.id ℝ H + α • (ContinuousLinearMap.id ℝ H - W))
        (y + α • c) - W (Ring.inverse (ContinuousLinearMap.id ℝ H +
          α • (ContinuousLinearMap.id ℝ H - W)) (y + α • c)) - c) := by
  set E := ContinuousLinearMap.id ℝ H + α • (ContinuousLinearMap.id ℝ H - W)
  have h : E (Ring.inverse E (y + α • c)) = y + α • c :=
    congrArg (fun A : H →L[ℝ] H ↦ A (y + α • c)) (Ring.mul_inverse_cancel E
      (isUnit_id_add_smul_id_sub hα hm hW))
  have h' : Ring.inverse E (y + α • c) + α • (Ring.inverse E (y + α • c) -
      W (Ring.inverse E (y + α • c))) = y + α • c := h
  linear_combination (norm := module) -h'

/-- **The resolvent of the affine operator** `B z = (I - W) z - c` with step `α > 0`, for monotone
`I - W` in a Hilbert space: `J_{α B} y = (I + α (I - W))⁻¹ (y + α c)`
[WinstonKolter2020, (7)][WinstonKolter2020]. -/
theorem resolventMap_smul_sub_apply_sub [CompleteSpace H] (hα : 0 < α) (hm : 0 ≤ m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (y : H) :
    resolventMap (fun z ↦ α • ({z - W z - c} : Set H)) y =
      Ring.inverse (ContinuousLinearMap.id ℝ H + α • (ContinuousLinearMap.id ℝ H - W))
        (y + α • c) := by
  refine (((isStronglyMonotone_sub_apply_sub hW c).isMonotoneOp hm).const_smul
    hα.le).resolventMap_eq ?_
  rw [Set.smul_set_singleton, mem_singleton_iff]
  exact sub_inverse_apply_eq_smul hα hm hW y

/-- **Linear convergence of the Peaceman–Rachford iteration** of
[WinstonKolter2020, (7) and Algorithm 2][WinstonKolter2020]: let `R` be the resolvent of a
monotone `T` (`R = prox f`, `T = ∂f`), `Rα` that of `α T`, `J` that of `α B` with
`B z = (I - W) z - c` (`J y = (I + α (I - W))⁻¹ (y + α c)`,
`ConvexAnalysis.sub_inverse_apply_eq_smul`), `I - W` `m`-strongly monotone with `m ≥ 0`,
`α ≥ 0`, and `z⋆ = R (W z⋆ + c)`. The iteration `u (k + 1) = (2 J - id) ((2 Rα - id) (u k))`
reflects in `T` first and outputs `z k = Rα (u k)`. With `u⋆ = z⋆ + α (W z⋆ + c - z⋆)` and
`q = √(1 - 4 α m / (1 + α ‖I - W‖)²)`, `‖u k - u⋆‖ ≤ q ^ k ‖u 0 - u⋆‖` and
`‖Rα (u k) - z⋆‖ ≤ q ^ k ‖u 0 - u⋆‖`; `q < 1` for `α, m > 0`
(`ConvexAnalysis.peacemanRachford_rate_lt_one`), since the reflection in `B` is a contraction
(`ConvexAnalysis.norm_two_smul_sub_sub_sq_le`) and the one in `T` is nonexpansive. -/
theorem peacemanRachford_norm_sub_le_of_isFixedPt_layer (hT : IsMonotoneOp T)
    (hR : ∀ y, y - R y ∈ T (R y)) (hα : 0 ≤ α) (hm : 0 ≤ m)
    (hRα : ∀ y, y - Rα y ∈ α • T (Rα y)) {J : H → H}
    (hJ : ∀ y, y - J y = α • (J y - W (J y) - c)) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ)
    (hz : IsFixedPt (layer W c R) zs) {u : ℕ → H}
    (hu : ∀ k, u (k + 1) = (2 : ℝ) • J ((2 : ℝ) • Rα (u k) - u k) - ((2 : ℝ) • Rα (u k) - u k))
    (k : ℕ) :
    ‖u k - (zs + α • (W zs + c - zs))‖ ≤
        √(1 - 4 * α * m / (1 + α * ‖ContinuousLinearMap.id ℝ H - W‖) ^ 2) ^ k *
          ‖u 0 - (zs + α • (W zs + c - zs))‖ ∧
      ‖Rα (u k) - zs‖ ≤
        √(1 - 4 * α * m / (1 + α * ‖ContinuousLinearMap.id ℝ H - W‖) ^ 2) ^ k *
          ‖u 0 - (zs + α • (W zs + c - zs))‖ := by
  set q := √(1 - 4 * α * m / (1 + α * ‖ContinuousLinearMap.id ℝ H - W‖) ^ 2)
  set us := zs + α • (W zs + c - zs)
  have hfne : IsFirmlyNonexpansive Rα := fun u v ↦
    (hT.const_smul hα).norm_sub_sq_le_inner (hRα u) (hRα v)
  have hRus : Rα us = zs := by
    refine (hT.const_smul hα).resolvent_subsingleton us (hRα us) ?_
    show us - zs ∈ α • T zs
    rw [show us - zs = α • (W zs + c - zs) by simp [us]]
    exact smul_mem_smul_set ((isFixedPt_layer_iff_mem hT hR).1 hz)
  have hJus : J ((2 : ℝ) • zs - us) = zs :=
    eq_of_sub_eq_smul_sub_sub hα hm hW (hJ _) (by simp only [us]; module)
  have hfix : (2 : ℝ) • J ((2 : ℝ) • Rα us - us) - ((2 : ℝ) • Rα us - us) = us := by
    rw [hRus, hJus]
    module
  have hC : ∀ y y' : H, ‖((2 : ℝ) • J y - y) - ((2 : ℝ) • J y' - y')‖ ≤ q * ‖y - y'‖ :=
    fun y y' ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (_ - _)), ← Real.sqrt_sq (norm_nonneg (y - y')),
        ← Real.sqrt_mul' _ (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (norm_two_smul_sub_sub_sq_le hα hm hW hJ y y')
  have hstep : ∀ k, ‖u (k + 1) - us‖ ≤ q * ‖u k - us‖ := fun k ↦ by
    have h := hC ((2 : ℝ) • Rα (u k) - u k) ((2 : ℝ) • Rα us - us)
    rw [hfix, ← hu k] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    simpa [dist_eq_norm] using hfne.lipschitzWith_two_smul_sub.dist_le_mul (u k) us
  have hu' : ∀ k, ‖u k - us‖ ≤ q ^ k * ‖u 0 - us‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep k).trans (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _))
  refine ⟨hu' k, ?_⟩
  have h := hfne.lipschitzWith.dist_le_mul (u k) us
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hRus] at h
  exact h.trans (hu' k)

/-- **Convergence of the Peaceman–Rachford iteration** of
[WinstonKolter2020, (7)][WinstonKolter2020] for every step `α > 0`: under the hypotheses of
`ConvexAnalysis.peacemanRachford_norm_sub_le_of_isFixedPt_layer` with `α, m > 0`, the outputs
`Rα (u k)` converge linearly to the equilibrium `z⋆`. -/
theorem peacemanRachford_tendsto_of_isFixedPt_layer (hT : IsMonotoneOp T)
    (hR : ∀ y, y - R y ∈ T (R y)) (hα : 0 < α) (hm : 0 < m)
    (hRα : ∀ y, y - Rα y ∈ α • T (Rα y)) {J : H → H}
    (hJ : ∀ y, y - J y = α • (J y - W (J y) - c)) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ)
    (hz : IsFixedPt (layer W c R) zs) {u : ℕ → H}
    (hu : ∀ k, u (k + 1) = (2 : ℝ) • J ((2 : ℝ) • Rα (u k) - u k) - ((2 : ℝ) • Rα (u k) - u k)) :
    Tendsto (fun k ↦ Rα (u k)) atTop (𝓝 zs) := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
    (peacemanRachford_rate_lt_one (W := W) hα hm)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (peacemanRachford_norm_sub_le_of_isFixedPt_layer hT hR hα.le hm.le hRα hJ hW hz
      hu k).2) ?_)
  simpa using hq.mul_const ‖u 0 - (zs + α • (W zs + c - zs))‖

/-- **Algorithm 2 of [WinstonKolter2020][WinstonKolter2020]** (Peaceman–Rachford for a proximity
operator): in a Hilbert space, for a proper lower semicontinuous convex `f`, `I - W` `m`-strongly
monotone with `m > 0`, `α > 0`, `V = (I + α (I - W))⁻¹`, and
`u (k + 1) = 2 V (u' + α c) - u'` with `u' = 2 prox_{α f} (u k) - u k`, the outputs
`prox_{α f} (u k)` converge linearly to the unique `z⋆ = prox_f (W z⋆ + c)`.
[WinstonKolter2020, (7)][WinstonKolter2020] writes `- α (U x + b)` in the linear step, a sign
error; Algorithm 2 has `+`, as here. -/
theorem exists_isFixedPt_layer_peacemanRachford_prox_tendsto [CompleteSpace H] {f : H → EReal}
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hm : 0 < m) (hα : 0 < α)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) {u : ℕ → H}
    (hu : ∀ k, u (k + 1) =
      (2 : ℝ) • Ring.inverse (ContinuousLinearMap.id ℝ H + α • (ContinuousLinearMap.id ℝ H - W))
        ((2 : ℝ) • prox (fun y ↦ (α : EReal) * f y) (u k) - u k + α • c) -
      ((2 : ℝ) • prox (fun y ↦ (α : EReal) * f y) (u k) - u k)) :
    ∃ zs, IsFixedPt (layer W c (prox f)) zs ∧
      Tendsto (fun k ↦ prox (fun y ↦ (α : EReal) * f y) (u k)) atTop (𝓝 zs) ∧ ∀ k,
        ‖prox (fun y ↦ (α : EReal) * f y) (u k) - zs‖ ≤
          √(1 - 4 * α * m / (1 + α * ‖ContinuousLinearMap.id ℝ H - W‖) ^ 2) ^ k *
            ‖u 0 - (zs + α • (W zs + c - zs))‖ := by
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
  have hJ := sub_inverse_apply_eq_smul (c := c) hα hm.le hW
  exact ⟨zs, hz, peacemanRachford_tendsto_of_isFixedPt_layer hT hR hα hm hRα (J := fun y ↦
      Ring.inverse (ContinuousLinearMap.id ℝ H + α • (ContinuousLinearMap.id ℝ H - W))
        (y + α • c)) hJ hW hz hu,
    fun k ↦ (peacemanRachford_norm_sub_le_of_isFixedPt_layer hT hR hα.le hm.le hRα hJ hW hz hu
      k).2⟩

/-- **Convergence of the Peaceman–Rachford iteration in the order of [BC, (26.51)][BC]** to the
equilibrium for every step `α > 0`: if `R` is the resolvent of a maximal monotone `T`, `I - W`
is `m`-strongly monotone with `m > 0`, `z⋆ = R (W z⋆ + c)`, and
`x (k + 1) = (2 J_{α T} - id) ((2 J_{α B} - id) (x k))` with `B z = (I - W) z - c`
(`ConvexAnalysis.peacemanRachfordStep`, which reflects in `B` first), then `J_{α B} x k → z⋆`.
This is [BC, Proposition 26.13][BC] (`B` is strongly monotone).
[WinstonKolter2020, (7)][WinstonKolter2020] reflects in `T` first; with their `u k` and
`z k = J_{α T} (u k)`, `x k = 2 z k - u k` and `J_{α B} x k` is their `z^{k+1/2}`. The linear
rate and the convergence of their output `z k` are
`ConvexAnalysis.peacemanRachford_norm_sub_le_of_isFixedPt_layer`. -/
theorem peacemanRachfordStep_tendsto_of_isFixedPt_layer [CompleteSpace H]
    (hT : IsMaximalMonotone T)
    (hR : ∀ y, y - R y ∈ T (R y)) (hm : 0 < m) (hα : 0 < α)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : IsFixedPt (layer W c R) zs)
    (hx : ∀ k, x (k + 1) = peacemanRachfordStep (fun z ↦ {z - W z - c}) T α (x k)) :
    Tendsto (fun k ↦ resolventMap (fun y ↦ α • ({y - W y - c} : Set H)) (x k)) atTop (𝓝 zs) := by
  have hB := isStronglyMonotone_sub_apply_sub hW c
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

/-- A bounded linear map `D` is firmly nonexpansive iff `‖D h‖² ≤ ⟪D h, h⟫` for all `h`. -/
theorem isFirmlyNonexpansive_coe_iff :
    IsFirmlyNonexpansive D ↔ ∀ h, ‖D h‖ ^ 2 ≤ ⟪D h, h⟫_ℝ := by
  refine ⟨fun hD h ↦ by simpa using hD h 0, fun hD u v ↦ ?_⟩
  rw [← map_sub]
  exact hD (u - v)

/-- **The derivative of a firmly nonexpansive map is firmly nonexpansive**:
`‖D h‖² ≤ ⟪D h, h⟫` for the Fréchet derivative `D` of a firmly nonexpansive `R` at any point. -/
theorem HasFDerivAt.isFirmlyNonexpansive {y : H} (hD : HasFDerivAt R D y)
    (hR : IsFirmlyNonexpansive R) : IsFirmlyNonexpansive D := by
  refine isFirmlyNonexpansive_coe_iff.2 fun h ↦ ?_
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
`ConvexAnalysis.HasFDerivAt.isFirmlyNonexpansive`) and `I - W` is `m`-strongly monotone with
`m > 0`, then `I - D W` is invertible. The proof solves `(I - D W) v = w` as the equilibrium
`v - w = D (W (v - w) + W w)` of a network with the linear activation `D`
(`ConvexAnalysis.existsUnique_isFixedPt_layer`); [WinstonKolter2020] argues with eigenvalues of
diagonal `D` in finite dimensions. -/
theorem IsFirmlyNonexpansive.isUnit_id_sub_comp [CompleteSpace H] (hD : IsFirmlyNonexpansive D)
    (hm : 0 < m)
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

/-- **A bound for the inverse**: under the hypotheses of
`ConvexAnalysis.IsFirmlyNonexpansive.isUnit_id_sub_comp`, `‖(I - D W)⁻¹‖ ≤ 1 + ‖W‖ / m`. -/
theorem IsFirmlyNonexpansive.norm_inverse_id_sub_comp_le [CompleteSpace H]
    (hD : IsFirmlyNonexpansive D) (hm : 0 < m) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) :
    ‖Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W)‖ ≤ 1 + ‖W‖ / m := by
  have hE := hD.isUnit_id_sub_comp hm hW
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  set v := Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) w
  have hv : v - D (W v) = w :=
    congrArg (fun A : H →L[ℝ] H ↦ A w) (Ring.mul_inverse_cancel _ hE)
  have h1 : IsFixedPt (layer W (W w) D) (v - w) := by
    show D (W (v - w) + W w) = v - w
    rw [← map_add, sub_add_cancel, ← hv]
    abel
  have h0 : IsFixedPt (layer W 0 D) 0 := by
    show D (W 0 + 0) = 0
    simp
  have h2 := norm_sub_le_of_isFixedPt_layer hD hm hW h1 h0
  rw [sub_zero, sub_zero] at h2
  calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖W w‖ / m + ‖w‖ := by gcongr
    _ ≤ ‖W‖ * ‖w‖ / m + ‖w‖ := by gcongr; exact W.le_opNorm w
    _ = (1 + ‖W‖ / m) * ‖w‖ := by ring

/-- The firmly nonexpansive bounded linear maps form a convex set. -/
theorem convex_setOf_isFirmlyNonexpansive :
    Convex ℝ {D : H →L[ℝ] H | IsFirmlyNonexpansive D} := by
  intro D₁ h₁ D₂ h₂ a b ha hb hab
  have h₁' := isFirmlyNonexpansive_coe_iff.1 h₁
  have h₂' := isFirmlyNonexpansive_coe_iff.1 h₂
  refine isFirmlyNonexpansive_coe_iff.2 fun h ↦ ?_
  have e : (a • D₁ + b • D₂) h = a • D₁ h + b • D₂ h := rfl
  have hn : ‖(a • D₁ + b • D₂) h‖ ≤ a * ‖D₁ h‖ + b * ‖D₂ h‖ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [e] at h3
  have h4 := h₁' h
  have h5 := h₂' h
  have h6 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖D₁ h‖ - ‖D₂ h‖))
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

/-- The firmly nonexpansive bounded linear maps form a closed set. -/
theorem isClosed_setOf_isFirmlyNonexpansive :
    IsClosed {D : H →L[ℝ] H | IsFirmlyNonexpansive D} := by
  have e : {D : H →L[ℝ] H | IsFirmlyNonexpansive D} =
      ⋂ h : H, {D : H →L[ℝ] H | ‖D h‖ ^ 2 ≤ ⟪D h, h⟫_ℝ} := by
    ext D
    simp only [mem_iInter]
    exact isFirmlyNonexpansive_coe_iff
  rw [e]
  exact isClosed_iInter fun h ↦ isClosed_le (by fun_prop) (by fun_prop)

end Derivative

section ZeroDerivative

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `g` has derivative `0` at `x` and `φ` is Lipschitz near `g x`, then `φ ∘ g` has derivative
`0` at `x`; `φ` need not be differentiable at `g x`. -/
theorem HasFDerivAt.comp_of_eq_zero {g : E → F} {φ : F → G} {x : E} {K : NNReal} {U : Set F}
    (hg : HasFDerivAt g (0 : E →L[ℝ] F) x) (hU : U ∈ 𝓝 (g x)) (hφ : LipschitzOnWith K φ U) :
    HasFDerivAt (φ ∘ g) (0 : E →L[ℝ] G) x := by
  have hev : ∀ᶠ y in 𝓝 x, g y ∈ U := hg.continuousAt.preimage_mem_nhds hU
  have hO : (fun y ↦ φ (g y) - φ (g x)) =O[𝓝 x] fun y ↦ g y - g x := by
    refine IsBigO.of_bound K (hev.mono fun y hy ↦ ?_)
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hφ.dist_le_mul _ hy _ (mem_of_mem_nhds hU)
  have ho := hg.isLittleO
  simp only [zero_apply, sub_zero] at ho
  refine HasFDerivAt.of_isLittleO ?_
  simpa only [Function.comp_apply, zero_apply, sub_zero] using hO.trans_isLittleO ho

end ZeroDerivative

section Separable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal map `v ↦ (d i * v i)ᵢ` of `EuclideanSpace ℝ ι`, applied. -/
@[simp]
theorem Matrix.toEuclideanCLM_diagonal_apply (d : ι → ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) v i = d i * v i := by
  simp [Matrix.mulVec_diagonal]

/-- **A diagonal map with entries in `[0, 1]` is firmly nonexpansive**: `v ↦ (d i * v i)ᵢ` on
`EuclideanSpace ℝ ι` with `d i ∈ [0, 1]`, as a matrix `Matrix.toEuclideanCLM (diagonal d)`. It is
the separable activation of the functions `t ↦ d i * t`, which are proximity operators
(`ConvexAnalysis.isProx_iff_real`). This covers the derivatives `relu' t ∈ {0, 1}` and every
choice of `relu' 0 ∈ [0, 1]`. -/
theorem isFirmlyNonexpansive_toEuclideanCLM_diagonal {d : ι → ℝ} (hd : ∀ i, d i ∈ Icc 0 1) :
    IsFirmlyNonexpansive (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) := by
  have e : ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)) =
      separableActivation fun i t ↦ d i * t := by
    funext x
    ext i
    simp
  rw [e]
  refine (IsProx.euclideanSpace fun i ↦
    isProx_iff_real.2 ⟨fun x y hxy ↦ ?_, ?_⟩).isFirmlyNonexpansive
  · exact mul_le_mul_of_nonneg_left hxy (hd i).1
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (hd i).1, NNReal.coe_one,
      one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hd i).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The chain rule through a separable activation at kinks**: let `G` have the derivative `G'`
at `x`. If for every coordinate `i` either `φ i` has the derivative `d i` at `G x i`, or `φ i` is
Lipschitz near `G x i` and the coordinate `G · i` has derivative `0` at `x`, then
`y ↦ (φ i (G y i))ᵢ` has the derivative `diag d ∘ G'` at `x`. In the second case `d i` is
arbitrary: it multiplies a zero row. -/
theorem hasFDerivAt_separableActivation_comp {G : E → EuclideanSpace ℝ ι}
    {G' : E →L[ℝ] EuclideanSpace ℝ ι} {x : E} {φ : ι → ℝ → ℝ} {d : ι → ℝ}
    (hG : HasFDerivAt G G' x)
    (hφ : ∀ i, HasDerivAt (φ i) (d i) (G x i) ∨
      ((∃ K : NNReal, ∃ U ∈ 𝓝 (G x i), LipschitzOnWith K (φ i) U) ∧
        (PiLp.proj 2 (fun _ ↦ ℝ) i).comp G' = 0)) :
    HasFDerivAt (fun y ↦ separableActivation φ (G y))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)).comp G') x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp] at hG ⊢
  intro i
  have hGi := hasFDerivWithinAt_univ.1 (hG i)
  rw [hasFDerivWithinAt_univ]
  have e : (PiLp.proj 2 (fun _ ↦ ℝ) i).comp
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)).comp G') =
      d i • (PiLp.proj 2 (fun _ ↦ ℝ) i).comp G' := by
    ext v
    simp
  rw [e]
  rcases hφ i with h | ⟨⟨K, U, hU, hL⟩, h0⟩
  · exact h.comp_hasFDerivAt x hGi
  · rw [h0, smul_zero]
    rw [h0] at hGi
    exact HasFDerivAt.comp_of_eq_zero hGi hU hL

/-- **The derivative of a separable activation** on `EuclideanSpace ℝ ι`: if every `φ i` has the
derivative `d i` at `y i`, then `separableActivation φ` has the diagonal derivative
`Matrix.toEuclideanCLM (diagonal d)` at `y`; the case `G = id` of
`ConvexAnalysis.hasFDerivAt_separableActivation_comp`. For activation functions that are
proximity operators, `d i ∈ [0, 1]`, and the derivative is firmly nonexpansive
(`ConvexAnalysis.isFirmlyNonexpansive_toEuclideanCLM_diagonal`). -/
theorem hasFDerivAt_euclideanSpace_apply {φ : ι → ℝ → ℝ} {d : ι → ℝ} {y : EuclideanSpace ℝ ι}
    (hφ : ∀ i, HasDerivAt (φ i) (d i) (y i)) :
    HasFDerivAt (separableActivation φ) (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d))
      y := by
  simpa using hasFDerivAt_separableActivation_comp (hasFDerivAt_id y) fun i ↦ Or.inl (hφ i)

omit [DecidableEq ι] in
/-- A curve in `EuclideanSpace ℝ ι` has a derivative iff each coordinate has the corresponding
coordinate as its derivative; the `PiLp` analogue of Mathlib's `hasDerivAt_pi`. -/
theorem hasDerivAt_euclideanSpace_iff {φ : ℝ → EuclideanSpace ℝ ι} {φ' : EuclideanSpace ℝ ι}
    {t : ℝ} : HasDerivAt φ φ' t ↔ ∀ i, HasDerivAt (fun s ↦ φ s i) (φ' i) t := by
  simp only [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ]
  rw [hasFDerivWithinAt_piLp]
  refine forall_congr' fun i ↦ ?_
  have e : (PiLp.proj 2 (fun _ : ι ↦ ℝ) i).comp (ContinuousLinearMap.toSpanSingleton ℝ φ') =
      ContinuousLinearMap.toSpanSingleton ℝ (φ' i) := by
    ext
    simp
  rw [e]

/-- The diagonal maps `diag d` depend continuously on `d`. -/
theorem continuous_toEuclideanCLM_diagonal :
    Continuous fun d : ι → ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) := by
  refine continuous_clm_apply.2 fun y ↦ ?_
  have e : (fun d : ι → ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) y) =
      fun d ↦ WithLp.toLp 2 fun i ↦ d i * y i := by
    funext d
    ext i
    simp [Matrix.toEuclideanCLM_diagonal_apply]
  rw [e]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (continuous_apply i).mul
    continuous_const)

end Separable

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

/-- **The transposed inverse through the backward equilibrium**
[WinstonKolter2020, (11)–(13)][WinstonKolter2020]: if `D` is firmly nonexpansive, `I - W` is
`m`-strongly monotone with `m > 0` and `v = D† (W† v + g)`, then
`(I - D W)⁻† g = g + W† v`. -/
theorem adjoint_inverse_id_sub_comp_apply (hD : IsFirmlyNonexpansive D) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) {g v : H}
    (hv : IsFixedPt (layer (ContinuousLinearMap.adjoint W) g (ContinuousLinearMap.adjoint D)) v) :
    ContinuousLinearMap.adjoint (Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W)) g =
      g + ContinuousLinearMap.adjoint W v := by
  have hE := hD.isUnit_id_sub_comp hm hW
  have hv' : ContinuousLinearMap.adjoint D (ContinuousLinearMap.adjoint W v + g) = v := hv
  refine ext_inner_right ℝ fun e ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  set q := Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) e
  have hq : q - D (W q) = e := congrArg (fun A : H →L[ℝ] H ↦ A e) (Ring.mul_inverse_cancel _ hE)
  rw [← hq, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left D, add_comm g, hv',
    inner_add_left, ContinuousLinearMap.adjoint_inner_left W]
  ring

/-- **The vector–Jacobian identity of the backward pass**
[WinstonKolter2020, Theorems 2 and 3][WinstonKolter2020]: if `D` is firmly nonexpansive, `I - W`
is `m`-strongly monotone with `m > 0` and `v = D† (W† v + g)`, then
`⟪g, (I - D W)⁻¹ D e⟫ = ⟪v, e⟫` for every `e`. No derivative is involved: `D` may be any firmly
nonexpansive linear map, for example an element of a generalized Jacobian of the activation. -/
theorem inner_inverse_id_sub_comp_apply (hD : IsFirmlyNonexpansive D) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) {g v : H}
    (hv : IsFixedPt (layer (ContinuousLinearMap.adjoint W) g (ContinuousLinearMap.adjoint D)) v)
    (e : H) : ⟪g, Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) (D e)⟫_ℝ = ⟪v, e⟫_ℝ := by
  have hv' : ContinuousLinearMap.adjoint D (ContinuousLinearMap.adjoint W v + g) = v := hv
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_inverse_id_sub_comp_apply hD hm hW hv,
    ← ContinuousLinearMap.adjoint_inner_left, add_comm, hv']

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {W : Θ → H →L[ℝ] H} {c : Θ → H}
  {W' : Θ →L[ℝ] H →L[ℝ] H} {c' : Θ →L[ℝ] H} {z : Θ → H} {θ₀ : Θ}

/-- **Differentiability of the equilibrium in the parameters**
[WinstonKolter2020, Theorem 2][WinstonKolter2020]: let the weight `W θ` and the bias `c θ`
depend on a parameter `θ`, with Fréchet derivatives `W'` and `c'` at `θ₀`, let `R` be firmly
nonexpansive, `I - W θ` `m`-strongly monotone with `m > 0` for `θ` near `θ₀`, and
`z θ = R (W θ z θ + c θ)` near `θ₀`. If `R` has the derivative `D` at `W θ₀ z θ₀ + c θ₀`, then `z`
has the derivative `(I - D W θ₀)⁻¹ D (W' (·) z θ₀ + c')` at `θ₀`. The proof uses the calmness
`m ‖z θ - z θ₀‖ ≤ ‖c θ - c θ₀ + (W θ - W θ₀) z θ₀‖` instead of the implicit function theorem. -/
theorem hasFDerivAt_of_eventually_isFixedPt_layer (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ᶠ θ in 𝓝 θ₀, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W θ v, v⟫_ℝ)
    (hz : ∀ᶠ θ in 𝓝 θ₀, IsFixedPt (layer (W θ) (c θ) R) (z θ)) (hWd : HasFDerivAt W W' θ₀)
    (hcd : HasFDerivAt c c' θ₀) (hD : HasFDerivAt R D (W θ₀ (z θ₀) + c θ₀)) :
    HasFDerivAt z (Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W θ₀) ∘L D ∘L
      ((ContinuousLinearMap.apply ℝ H (z θ₀)).comp W' + c')) θ₀ := by
  set z₀ := z θ₀
  set W₀ := W θ₀
  set c₀ := c θ₀
  set E := ContinuousLinearMap.id ℝ H - D ∘L W₀
  set G := (ContinuousLinearMap.apply ℝ H z₀).comp W' + c'
  have hz₀ : IsFixedPt (layer W₀ c₀ R) z₀ := hz.self_of_nhds
  have hE : IsUnit E :=
    (HasFDerivAt.isFirmlyNonexpansive hD hR).isUnit_id_sub_comp hm hW.self_of_nhds
  -- calmness of the equilibrium
  have hcalm : ∀ᶠ θ in 𝓝 θ₀, m * ‖z θ - z₀‖ ≤ ‖c θ - c₀ + (W θ - W₀) z₀‖ := by
    filter_upwards [hW, hz] with θ hWθ hzθ
    have h' : IsFixedPt (layer (W θ) (c₀ + (W₀ - W θ) z₀) R) z₀ := by
      show R (W θ z₀ + (c₀ + (W₀ - W θ) z₀)) = z₀
      rw [show W θ z₀ + (c₀ + (W₀ - W θ) z₀) = W₀ z₀ + c₀ by rw [sub_apply]; abel]
      exact hz₀
    have h := mul_norm_sub_le_of_isFixedPt_layer hR hWθ hzθ h'
    rwa [show c θ - (c₀ + (W₀ - W θ) z₀) = c θ - c₀ + (W θ - W₀) z₀ by
      rw [sub_apply, sub_apply]; abel] at h
  have hWz : (fun θ ↦ (W θ - W₀) z₀) =O[𝓝 θ₀] (fun θ ↦ W θ - W₀) :=
    IsBigO.of_bound ‖z₀‖ (Eventually.of_forall fun θ ↦ by
      rw [mul_comm]
      exact (W θ - W₀).le_opNorm z₀)
  have hgO : (fun θ ↦ c θ - c₀ + (W θ - W₀) z₀) =O[𝓝 θ₀] (fun θ ↦ θ - θ₀) :=
    hcd.isBigO_sub.add (hWz.trans hWd.isBigO_sub)
  have hzO : (fun θ ↦ z θ - z₀) =O[𝓝 θ₀] (fun θ ↦ θ - θ₀) := by
    refine (IsBigO.of_bound m⁻¹ ?_).trans hgO
    filter_upwards [hcalm] with θ h
    exact (le_inv_mul_iff₀ hm).2 h
  have hzc : ContinuousAt z θ₀ := by
    have h := hzO.trans_tendsto (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 θ₀)))
    exact tendsto_sub_nhds_zero_iff.1 h
  set y : Θ → H := fun θ ↦ W θ (z θ) + c θ
  have hyc : ContinuousAt y θ₀ := (hWd.continuousAt.clm_apply hzc).add hcd.continuousAt
  have h1 := hD.isLittleO.comp_tendsto hyc
  -- the remainder of `y`
  have hquad : (fun θ ↦ (W θ - W₀) (z θ - z₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀) := by
    have hWo : (fun θ ↦ ‖W θ - W₀‖) =o[𝓝 θ₀] (fun _ ↦ (1 : ℝ)) := by
      refine (isLittleO_one_iff ℝ).2 ?_
      simpa using (tendsto_sub_nhds_zero_iff.2 hWd.continuousAt).norm
    have h2 := hWo.mul_isBigO hzO.norm_left.norm_right
    simp only [one_mul] at h2
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun θ ↦ ?_)).trans_isLittleO
      (h2.trans_isBigO (isBigO_refl _ _).norm_left)
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (W θ - W₀).le_opNorm _
  have hWrem : (fun θ ↦ (W θ - W₀) z₀ - W' (θ - θ₀) z₀) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀) :=
    (((ContinuousLinearMap.apply ℝ H z₀).isBigO_comp _ _).trans_isLittleO
      hWd.isLittleO).congr_left fun θ ↦ by simp [sub_apply, W₀]
  have he : (fun θ ↦ (W θ - W₀) (z θ - z₀) + ((W θ - W₀) z₀ - W' (θ - θ₀) z₀) +
      (c θ - c₀ - c' (θ - θ₀))) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀) :=
    (hquad.add hWrem).add hcd.isLittleO
  have hy : ∀ θ, y θ - y θ₀ = W₀ (z θ - z₀) + G (θ - θ₀) + ((W θ - W₀) (z θ - z₀) +
      ((W θ - W₀) z₀ - W' (θ - θ₀) z₀) + (c θ - c₀ - c' (θ - θ₀))) := fun θ ↦ by
    simp only [y, G, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, sub_apply, map_sub]
    abel
  have hyO : (fun θ ↦ y θ - y θ₀) =O[𝓝 θ₀] (fun θ ↦ θ - θ₀) :=
    ((((W₀.isBigO_comp _ _).trans hzO).add (G.isBigO_comp _ _)).add he.isBigO).congr_left
      fun θ ↦ (hy θ).symm
  have h3 := ((Ring.inverse E).isBigO_comp _ _).trans_isLittleO
    (((D.isBigO_comp _ _).trans_isLittleO he).add (h1.trans_isBigO hyO))
  refine HasFDerivAt.of_isLittleO (h3.congr' ?_ EventuallyEq.rfl)
  filter_upwards [hz] with θ hzθ
  have hzy : R (y θ) = z θ := hzθ
  have hinv : Ring.inverse E (E (z θ - z₀)) = z θ - z₀ :=
    congrArg (fun A : H →L[ℝ] H ↦ A (z θ - z₀)) (Ring.inverse_mul_cancel E hE)
  have e2 : D ((W θ - W₀) (z θ - z₀) + ((W θ - W₀) z₀ - W' (θ - θ₀) z₀) +
      (c θ - c₀ - c' (θ - θ₀))) + (R (y θ) - R (y θ₀) - D (y θ - y θ₀)) =
      E (z θ - z₀) - D (G (θ - θ₀)) := by
    rw [hzy, show R (y θ₀) = z₀ from hz₀, hy θ]
    simp only [map_add, map_sub, E, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply]
    abel
  show Ring.inverse E (D ((W θ - W₀) (z θ - z₀) + ((W θ - W₀) z₀ - W' (θ - θ₀) z₀) +
      (c θ - c₀ - c' (θ - θ₀))) + (R (y θ) - R (y θ₀) - D (y θ - y θ₀))) = _
  rw [e2, map_sub, hinv]
  rfl

end Backward

section Input

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {R : H → H} {W D : H →L[ℝ] H} {U : X →L[ℝ] H} {b : H}
  {m : ℝ} {z : X → H} {x₀ : X}

/-- **Differentiability of the equilibrium in the input**
[WinstonKolter2020, Theorem 2][WinstonKolter2020]: if `R` is firmly nonexpansive, `I - W` is
`m`-strongly monotone with `m > 0`, `z x = R (W z x + U x + b)` for every input `x`, and `R` has
the Fréchet derivative `D` at `W z x₀ + U x₀ + b`, then `I - D W` is invertible
(`ConvexAnalysis.IsFirmlyNonexpansive.isUnit_id_sub_comp`) and `z` has the derivative
`(I - D W)⁻¹ D U` at `x₀`; the case of constant weights of
`ConvexAnalysis.hasFDerivAt_of_eventually_isFixedPt_layer`. -/
theorem hasFDerivAt_of_forall_isFixedPt_layer (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : ∀ x, IsFixedPt (layer W (U x + b) R) (z x))
    (hD : HasFDerivAt R D (W (z x₀) + (U x₀ + b))) :
    HasFDerivAt z (Ring.inverse (ContinuousLinearMap.id ℝ H - D ∘L W) ∘L D ∘L U) x₀ := by
  have h := hasFDerivAt_of_eventually_isFixedPt_layer (W := fun _ ↦ W) (c := fun x ↦ U x + b)
    (W' := 0) (c' := U) hR hm (Eventually.of_forall fun _ ↦ hW) (Eventually.of_forall hz)
    (hasFDerivAt_const W x₀) (U.hasFDerivAt.add_const b) hD
  simpa using h

end Input

section Backpropagation

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : H → H} {D : H →L[ℝ] H} {m : ℝ} {ℓ : H → ℝ} {g v : H}

/-- **Backpropagation to the parameters**
[WinstonKolter2020, Theorems 2 and 3][WinstonKolter2020]: under the hypotheses of
`ConvexAnalysis.hasFDerivAt_of_eventually_isFixedPt_layer`, if a loss `ℓ` has the gradient `g`
at `z θ₀` and `v = D† (W θ₀† v + g)` (the backward equilibrium), then the derivative of
`ℓ ∘ z` at `θ₀` is `h ↦ ⟪v, W' h z θ₀ + c' h⟫`. -/
theorem hasFDerivAt_comp_of_eventually_isFixedPt_layer {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {W : Θ → H →L[ℝ] H} {c : Θ → H} {W' : Θ →L[ℝ] H →L[ℝ] H}
    {c' : Θ →L[ℝ] H} {z : Θ → H} {θ₀ : Θ} (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ᶠ θ in 𝓝 θ₀, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W θ v, v⟫_ℝ)
    (hz : ∀ᶠ θ in 𝓝 θ₀, IsFixedPt (layer (W θ) (c θ) R) (z θ)) (hWd : HasFDerivAt W W' θ₀)
    (hcd : HasFDerivAt c c' θ₀) (hD : HasFDerivAt R D (W θ₀ (z θ₀) + c θ₀))
    (hℓ : HasGradientAt ℓ g (z θ₀))
    (hv : IsFixedPt (layer (ContinuousLinearMap.adjoint (W θ₀)) g
      (ContinuousLinearMap.adjoint D)) v) :
    HasFDerivAt (ℓ ∘ z) ((innerSL ℝ v).comp
      ((ContinuousLinearMap.apply ℝ H (z θ₀)).comp W' + c')) θ₀ := by
  have hzD := hasFDerivAt_of_eventually_isFixedPt_layer hR hm hW hz hWd hcd hD
  convert hℓ.hasFDerivAt.comp θ₀ hzD using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  exact (inner_inverse_id_sub_comp_apply (HasFDerivAt.isFirmlyNonexpansive hD hR) hm
    hW.self_of_nhds hv _).symm

/-- **The gradient with respect to the bias** is the backward equilibrium:
for `z b = R (W z b + b)`, `∇(ℓ ∘ z) (b₀) = v` with `v = D† (W† v + ∇ℓ (z b₀))`. -/
theorem hasGradientAt_comp_of_forall_isFixedPt_layer_bias {W : H →L[ℝ] H} {z : H → H} {b₀ : H}
    (hR : IsFirmlyNonexpansive R) (hm : 0 < m) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ)
    (hz : ∀ b, IsFixedPt (layer W b R) (z b)) (hD : HasFDerivAt R D (W (z b₀) + b₀))
    (hℓ : HasGradientAt ℓ g (z b₀))
    (hv : IsFixedPt (layer (ContinuousLinearMap.adjoint W) g (ContinuousLinearMap.adjoint D)) v) :
    HasGradientAt (ℓ ∘ z) v b₀ := by
  have h := hasFDerivAt_comp_of_eventually_isFixedPt_layer (W := fun _ ↦ W) (c := id) (W' := 0)
    (c' := ContinuousLinearMap.id ℝ H) hR hm (Eventually.of_forall fun _ ↦ hW)
    (Eventually.of_forall hz) (hasFDerivAt_const W b₀) (hasFDerivAt_id b₀) hD hℓ hv
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext e
  simp

/-- **The gradient with respect to the input weight** `U`, for a fixed input `x`: for
`z U = R (W z U + U x + b)`, the derivative of `ℓ ∘ z` at `U₀` is `δU ↦ ⟪v, δU x⟫`, that is the
gradient `v ⊗ x`, with the backward equilibrium `v = D† (W† v + ∇ℓ (z U₀))`. -/
theorem hasFDerivAt_comp_of_forall_isFixedPt_layer_inputWeight [NormedAddCommGroup X]
    [NormedSpace ℝ X] {W : H →L[ℝ] H} {b : H} {x : X} {z : (X →L[ℝ] H) → H} {U₀ : X →L[ℝ] H}
    (hR : IsFirmlyNonexpansive R) (hm : 0 < m) (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ)
    (hz : ∀ U : X →L[ℝ] H, IsFixedPt (layer W (U x + b) R) (z U))
    (hD : HasFDerivAt R D (W (z U₀) + (U₀ x + b))) (hℓ : HasGradientAt ℓ g (z U₀))
    (hv : IsFixedPt (layer (ContinuousLinearMap.adjoint W) g (ContinuousLinearMap.adjoint D)) v) :
    HasFDerivAt (ℓ ∘ z) ((innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ H x)) U₀ := by
  have h := hasFDerivAt_comp_of_eventually_isFixedPt_layer (W := fun _ ↦ W)
    (c := fun U : X →L[ℝ] H ↦ U x + b) (W' := 0) (c' := ContinuousLinearMap.apply ℝ H x) hR hm
    (Eventually.of_forall fun _ ↦ hW) (Eventually.of_forall hz) (hasFDerivAt_const W U₀)
    ((ContinuousLinearMap.apply ℝ H x).hasFDerivAt.add_const b) hD hℓ hv
  simpa using h

/-- **The gradient with respect to the weight** `W`: if `I - W₀` is `m`-strongly monotone with
`m > 0` and `z W = R (W z W + c)` for `W` near `W₀`, the derivative of `ℓ ∘ z` at `W₀` is
`δW ↦ ⟪v, δW z⋆⟫`, that is the gradient `v ⊗ z⋆` with `z⋆ = z W₀`, and the backward
equilibrium `v = D† (W₀† v + ∇ℓ z⋆)`. Strong monotonicity holds with `m / 2` near `W₀`. -/
theorem hasFDerivAt_comp_of_eventually_isFixedPt_layer_weight {c : H} {z : (H →L[ℝ] H) → H}
    {W₀ : H →L[ℝ] H} (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W₀ v, v⟫_ℝ)
    (hz : ∀ᶠ W in 𝓝 W₀, IsFixedPt (layer W c R) (z W)) (hD : HasFDerivAt R D (W₀ (z W₀) + c))
    (hℓ : HasGradientAt ℓ g (z W₀))
    (hv : IsFixedPt (layer (ContinuousLinearMap.adjoint W₀) g (ContinuousLinearMap.adjoint D)) v) :
    HasFDerivAt (ℓ ∘ z) ((innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ H (z W₀))) W₀ := by
  have hW' : ∀ᶠ W in 𝓝 W₀, ∀ v, m / 2 * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ := by
    filter_upwards [Metric.ball_mem_nhds W₀ (half_pos hm)] with W hWb v
    rw [Metric.mem_ball, dist_eq_norm] at hWb
    have h1 := hW v
    have h2 : ⟪(W - W₀) v, v⟫_ℝ ≤ ‖W - W₀‖ * ‖v‖ ^ 2 := by
      calc ⟪(W - W₀) v, v⟫_ℝ ≤ ‖(W - W₀) v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ ‖W - W₀‖ * ‖v‖ * ‖v‖ := by gcongr; exact (W - W₀).le_opNorm v
        _ = ‖W - W₀‖ * ‖v‖ ^ 2 := by ring
    have e : ⟪v - W v, v⟫_ℝ = ⟪v - W₀ v, v⟫_ℝ - ⟪(W - W₀) v, v⟫_ℝ := by
      rw [sub_apply, ← inner_sub_left]
      congr 1
      abel
    rw [e]
    nlinarith [sq_nonneg ‖v‖]
  have h := hasFDerivAt_comp_of_eventually_isFixedPt_layer (W := id) (c := fun _ ↦ c)
    (W' := ContinuousLinearMap.id ℝ (H →L[ℝ] H)) (c' := 0) hR (half_pos hm) hW' hz
    (hasFDerivAt_id W₀) (hasFDerivAt_const c W₀) hD hℓ hv
  simpa using h

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {W : H →L[ℝ] H}
  {U : X →L[ℝ] H} {b : H} {z : X → H} {x₀ : X}

/-- **Backpropagation through the equilibrium** to the input
[WinstonKolter2020, Theorems 2 and 3][WinstonKolter2020]: under the hypotheses of
`ConvexAnalysis.hasFDerivAt_of_forall_isFixedPt_layer`, if a loss `ℓ` has the gradient `g` at
`z x₀` and `v = D† (W† v + g)` (the backward equilibrium,
`ConvexAnalysis.existsUnique_isFixedPt_layer_adjoint`), then `ℓ ∘ z` has the gradient `U† v` at
`x₀`. Equivalently `∇(ℓ ∘ z) = U† D† (I - D W)⁻† g`
(`ConvexAnalysis.adjoint_inverse_id_sub_comp_apply`): the vector–Jacobian product is the
equilibrium of a linear network with weight `W†` and activation `D†`, to which the
forward–backward and Peaceman–Rachford iterations apply. -/
theorem hasGradientAt_comp_of_forall_isFixedPt_layer (hR : IsFirmlyNonexpansive R) (hm : 0 < m)
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) (hz : ∀ x, IsFixedPt (layer W (U x + b) R) (z x))
    (hD : HasFDerivAt R D (W (z x₀) + (U x₀ + b))) (hℓ : HasGradientAt ℓ g (z x₀))
    (hv : IsFixedPt (layer (ContinuousLinearMap.adjoint W) g (ContinuousLinearMap.adjoint D)) v) :
    HasGradientAt (ℓ ∘ z) (ContinuousLinearMap.adjoint U v) x₀ := by
  have hzD := hasFDerivAt_of_forall_isFixedPt_layer hR hm hW hz hD
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hℓ.hasFDerivAt.comp x₀ hzD using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]
  exact (inner_inverse_id_sub_comp_apply (HasFDerivAt.isFirmlyNonexpansive hD hR) hm hW hv
    _).symm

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
dimensions): if `m ‖v‖² ≤ ⟪(I - W) v, v⟫` for all `v`, then `W = (1 - m) I - A† A + B - B†` for
some `A, B : H →L[ℝ] H`. The symmetric part `P` of `(1 - m) I - W` is positive; `A` is its square
root `∑ i, √λᵢ eᵢ ⊗ eᵢ` in an orthonormal eigenbasis, and `B = ((1 - m) I - W)† - ((1 - m) I - W)`
over `4`. -/
theorem exists_eq_monDEQWeight [FiniteDimensional ℝ H] {W : H →L[ℝ] H} {m : ℝ}
    (hW : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v - W v, v⟫_ℝ) :
    ∃ A B : H →L[ℝ] H, W = monDEQWeight m A B := by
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
  have hsymm := hP.isSymmetric
  set e := hsymm.eigenvectorBasis rfl
  set ev := hsymm.eigenvalues rfl
  have hev : ∀ i, 0 ≤ ev i := fun i ↦ hP.toLinearMap.nonneg_eigenvalues rfl i
  have hPe : ∀ i, P (e i) = ev i • e i := fun i ↦ hsymm.apply_eigenvectorBasis rfl i
  set A : H →L[ℝ] H := ∑ i, √(ev i) • InnerProductSpace.rankOne ℝ (e i) (e i)
  have hA : ContinuousLinearMap.adjoint A ∘L A = P := by
    ext v
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    have hPv : P v = ∑ i, (ev i * ⟪e i, v⟫_ℝ) • e i := by
      conv_lhs => rw [← e.sum_repr' v]
      simp only [map_sum, map_smul, hPe, smul_smul, mul_comm]
    have hAv : ∀ u, A u = ∑ i, (√(ev i) * ⟪e i, u⟫_ℝ) • e i := fun u ↦ by
      simp [A, smul_smul]
    rw [hPv, hAv, hAv, sum_inner]
    simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
      e.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := Real.mul_self_sqrt (hev i)
    linear_combination ⟪e i, v⟫_ℝ * ⟪e i, w⟫_ℝ * this
  refine ⟨A, (4 : ℝ)⁻¹ • (ContinuousLinearMap.adjoint S - S), ?_⟩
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

/-- The operator-norm condition `‖W - 2 (1 - α) I‖ + ‖W‖ ≤ 2 α` implies the condition
`‖W v - 2 (1 - α) v‖ + ‖W v‖ ≤ 2 α ‖v‖` of Theorem 3.8 for one layer
[CombettesPesquet2020a, Proposition 3.6 (iii)][CombettesPesquet2020a] (there with index
`m = 0`, where `θ₁ = ‖W‖`). -/
theorem norm_apply_sub_smul_add_norm_apply_le
    (hW : ‖W - (2 * (1 - α)) • ContinuousLinearMap.id ℝ H‖ + ‖W‖ ≤ 2 * α) (v : H) :
    ‖W v - (2 * (1 - α)) • v‖ + ‖W v‖ ≤ 2 * α * ‖v‖ := by
  have h1 := (W - (2 * (1 - α)) • ContinuousLinearMap.id ℝ H).le_opNorm v
  have h2 := W.le_opNorm v
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at h1
  nlinarith [norm_nonneg v]

/-- **A layer with a firmly nonexpansive activation is averaged**
[CombettesPesquet2020a, Theorem 3.8][CombettesPesquet2020a] for one layer: if `P` is firmly
nonexpansive, `α ∈ [0, 1]` and `‖W v - 2 (1 - α) v‖ + ‖W v‖ ≤ 2 α ‖v‖` for all `v` (Condition 3.1
of [CombettesPesquet2020a] for a single weight, that is with its index `m = 0`), then
`x ↦ P (W x + b)` is `α`-averaged (in norm form). The condition follows from
`‖W - 2 (1 - α) I‖ + ‖W‖ ≤ 2 α` (`ConvexAnalysis.norm_apply_sub_smul_add_norm_apply_le`,
[CombettesPesquet2020a, Proposition 3.6 (iii)][CombettesPesquet2020a]), and it forces
`α ≥ 1 / 2` unless `H = 0` [CombettesPesquet2020a, Remark 3.2][CombettesPesquet2020a].
[CombettesPesquet2020a] assumes `α ∈ [1 / 2, 1]`; `α ≥ 1 / 2` is not needed. -/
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
(`ConvexAnalysis.isFixedPt_layer_iff_zero_mem_subdifferential_add`). Generalizations: a firmly
nonexpansive `P` instead of `prox φ` with `φ` minimal at `0` (their Remark 4.11 suggests firmly
nonexpansive `P` with `P 0 = 0`; `P 0 = 0` is not needed either),
`α ∈ (0, 1]` instead of `[1 / 2, 1]`, and `ρ k ∈ [0, 1 / α]` instead of `(0, 1 / α)`. -/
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
`x (k + 1) = P (W x k + b)` (`ρ k = 1`) when the layer is `α`-averaged with `α ∈ (0, 1)`
[CombettesPesquet2020a, Theorem 4.7 (ii)][CombettesPesquet2020a]: the outputs converge weakly to
a fixed point of the layer. As in `ConvexAnalysis.layer_relaxed_exists_tendsto_toWeakSpace`, `P`
is any firmly nonexpansive map and `α < 1 / 2` is allowed. -/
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
