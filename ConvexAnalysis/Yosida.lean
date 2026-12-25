/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Minty
public import ConvexAnalysis.MoreauEnvelope

/-!
# Resolvent calculus and the Yosida approximation

Identities between the resolvents `J_{γT} = (id + γ T)⁻¹` of a maximal monotone operator
`T : H → Set H` for different `γ` and for the inverse `T⁻¹`, the Yosida approximation
`T_γ = γ⁻¹ (id - J_{γT})`, and a closedness property of maximal monotone operators: the graph is
sequentially closed in the strong × weak topology. That the set of zeros is closed and convex is
in `ConvexAnalysis.MonotoneOperator`.

## Main definitions

* `ConvexAnalysis.yosidaApprox γ T x = γ⁻¹ • (x - J_{γT} x)`: the **Yosida approximation** of `T`
  of index `γ` [BC, Definition 23.1][BC], with `J_{γT} = resolventMap (fun y ↦ γ • T y)`.

## Main statements

For a maximal monotone `T` on a real Hilbert space and `γ > 0`:

* `ConvexAnalysis.IsMaximalMonotone.resolventMap_const_smul_add_smul_resolventMap_inv`:
  `J_{γT} x + γ J_{γ⁻¹ T⁻¹} (γ⁻¹ x) = x` ([BC, Proposition 23.20][BC]).
* `ConvexAnalysis.IsMaximalMonotone.resolventMap_const_smul_smul_add_smul_resolventMap`: the
  **resolvent identity** `J_{γT} x = J_{μT} ((μ/γ) x + (1 - μ/γ) J_{γT} x)` for `γ, μ > 0`
  ([BC, Proposition 23.31 (i)][BC]), with the estimates
  `ConvexAnalysis.IsMaximalMonotone.norm_resolventMap_const_smul_sub_resolventMap_const_smul_le`
  and `ConvexAnalysis.IsMaximalMonotone.norm_resolventMap_const_smul_sub_le` (parts (iii) and (ii)).
* `ConvexAnalysis.IsMaximalMonotone.yosidaApprox_mem`: `T_γ x ∈ T (J_{γT} x)`
  ([BC, Proposition 23.7 (i)][BC]); `ConvexAnalysis.IsMaximalMonotone.yosidaApprox_eq_iff`:
  `T_γ x = u ↔ u ∈ T (x - γ u)` ([BC, Proposition 23.2 (iii)][BC]);
  `ConvexAnalysis.IsMaximalMonotone.yosidaApprox_eq_resolventMap_inv`:
  `T_γ = J_{γ⁻¹ T⁻¹} ∘ γ⁻¹ id` ([BC, Proposition 23.7 (ii)][BC]).
* `ConvexAnalysis.IsMaximalMonotone.mul_norm_yosidaApprox_sub_sq_le_inner`: `T_γ` is
  `γ`-cocoercive, `γ ‖T_γ x - T_γ y‖² ≤ ⟪T_γ x - T_γ y, x - y⟫`, hence `γ⁻¹`-Lipschitz
  (`ConvexAnalysis.IsMaximalMonotone.lipschitzWith_yosidaApprox`) and maximal monotone
  (`ConvexAnalysis.IsMaximalMonotone.isMaximalMonotone_yosidaApprox`)
  ([BC, Corollary 23.11 (iii)–(v)][BC]); the form with `γ⁻¹` on the right, as in the
  forward–backward theorems, is
  `ConvexAnalysis.IsMaximalMonotone.norm_yosidaApprox_sub_sq_le_inv_mul_inner`.
* `ConvexAnalysis.exists_isMaximalMonotone_yosidaApprox_eq`: conversely, every `γ`-cocoercive
  `B : H → H` is the Yosida approximation of index `γ` of a maximal monotone operator, so the
  `γ`-cocoercive maps are exactly these Yosida approximations
  (`ConvexAnalysis.forall_mul_norm_sub_sq_le_inner_iff_exists_yosidaApprox_eq`,
  [BC, Proposition 23.21 (ii)][BC]).
* `ConvexAnalysis.IsMaximalMonotone.norm_yosidaApprox_le`: `‖T_γ x‖ ≤ ‖u‖` for `u ∈ T x`, and
  `ConvexAnalysis.IsMaximalMonotone.norm_yosidaApprox_add_le`: `‖T_γ x‖` decreases in `γ`
  ([BC, Proposition 23.43][BC]).
* `ConvexAnalysis.IsMaximalMonotone.yosidaApprox_eq_zero_iff`: the zeros of `T_γ` are the zeros
  of `T` ([BC, Proposition 23.38][BC]).
* `ConvexAnalysis.IsMaximalMonotone.yosidaApprox_add`: `T_{γ+μ} = (T_μ)_γ`, and
  `ConvexAnalysis.IsMaximalMonotone.resolventMap_const_smul_yosidaApprox`:
  `J_{γ T_μ} = id + γ/(γ+μ) (J_{(γ+μ)T} - id)` ([BC, Proposition 23.7 (iii), (iv)][BC]).
* `ConvexAnalysis.ConvexFun.yosidaApprox_subdifferential`: for proper lower semicontinuous convex
  `f`, the Yosida approximation of `∂f` is the gradient of the Moreau envelope `e_γ f`
  ([BC, Example 23.3][BC]); hence `∇ e_γ f` is `γ`-cocoercive
  (`ConvexAnalysis.ConvexFun.mul_norm_gradient_moreauEnvelope_sub_sq_le_inner`,
  `ConvexAnalysis.ConvexFun.norm_gradient_moreauEnvelope_sub_sq_le_inv_mul_inner`).
* `ConvexAnalysis.IsMaximalMonotone.mem_of_tendsto_of_tendsto_toWeakSpace`: the graph of a maximal
  monotone operator is sequentially closed in `H_strong × H_weak`
  ([BC, Proposition 20.38 (i)][BC]); no completeness is needed. The case `H_weak × H_strong` is
  `ConvexAnalysis.IsMaximalMonotone.mem_of_tendsto_toWeakSpace`.

## Implementation notes

As in `ConvexAnalysis.Minty`, the multiple `γ T` is written `fun y ↦ γ • T y` and the inverse
`T⁻¹` is `fun u ↦ {y | u ∈ T y}`. `ConvexAnalysis.yosidaApprox` is defined for every `T` and `γ`;
the results assume `T` maximal monotone and `γ > 0`, where the resolvent is defined everywhere
(Minty's theorem). A single-valued operator `B : H → H` enters the set-valued results as
`fun x ↦ {B x}`.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 20 and 23.

## Tags

Yosida approximation, resolvent, resolvent identity, maximal monotone operator, cocoercive
operator, Moreau envelope, weak convergence
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → Set H} {γ μ : ℝ}
  {x y : H}

/-- The **Yosida approximation** `γ⁻¹ • (x - J_{γT} x)` of `T` of index `γ`
[BC, Definition 23.1][BC]. It is meant for `γ > 0` and maximal monotone `T`, where the resolvent
`J_{γT} = resolventMap (fun y ↦ γ • T y)` is defined everywhere. -/
noncomputable def yosidaApprox (γ : ℝ) (T : H → Set H) (x : H) : H :=
  γ⁻¹ • (x - resolventMap (fun y ↦ γ • T y) x)

/-- The unfolding of `ConvexAnalysis.yosidaApprox`. -/
theorem yosidaApprox_apply (γ : ℝ) (T : H → Set H) (x : H) :
    yosidaApprox γ T x = γ⁻¹ • (x - resolventMap (fun y ↦ γ • T y) x) :=
  rfl

/-- `J_{γT} x = x - γ T_γ x`, for `γ ≠ 0`. -/
theorem resolventMap_eq_sub_smul_yosidaApprox (hγ : γ ≠ 0) (T : H → Set H) (x : H) :
    resolventMap (fun y ↦ γ • T y) x = x - γ • yosidaApprox γ T x := by
  rw [yosidaApprox_apply, smul_inv_smul₀ hγ, sub_sub_cancel]

section Closed

/-- The graph of a maximal monotone operator is sequentially closed in `H_strong × H_weak`
[BC, Proposition 20.38 (i)][BC]: if `u k ∈ T (x k)`, `x k → x₀` in norm and `u k ⇀ u₀` weakly,
then `u₀ ∈ T x₀`. No completeness is needed. The weak × strong closedness
[BC, Proposition 20.38 (ii)][BC] is `ConvexAnalysis.IsMaximalMonotone.mem_of_tendsto_toWeakSpace`
(in `ConvexAnalysis.IterateConvergence`). -/
theorem IsMaximalMonotone.mem_of_tendsto_of_tendsto_toWeakSpace (hT : IsMaximalMonotone T)
    {x u : ℕ → H} {x₀ u₀ : H} (hx : Tendsto x atTop (𝓝 x₀))
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H u₀)))
    (hmem : ∀ k, u k ∈ T (x k)) : u₀ ∈ T x₀ := by
  refine hT.2 x₀ u₀ fun y v hv ↦ ?_
  have hu' : Tendsto (fun k ↦ toWeakSpace ℝ H (u k - v)) atTop
      (𝓝 (toWeakSpace ℝ H (u₀ - v))) := by
    simp only [map_sub]
    exact hu.sub tendsto_const_nhds
  have h :=
    tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hu' (hx.sub (tendsto_const_nhds (x := y)))
  rw [real_inner_comm]
  refine ge_of_tendsto h (Eventually.of_forall fun k ↦ ?_)
  rw [real_inner_comm]
  exact hT.1 (hmem k) hv

end Closed

section Resolvent

variable [CompleteSpace H]

/-- For a maximal monotone `T` and `γ > 0`, `γ⁻¹ (x - J_{γT} x) ∈ T (J_{γT} x)`; public as
`ConvexAnalysis.IsMaximalMonotone.yosidaApprox_mem`. -/
private theorem IsMaximalMonotone.inv_smul_sub_resolventMap_mem (hT : IsMaximalMonotone T)
    (hγ : 0 < γ) (x : H) :
    γ⁻¹ • (x - resolventMap (fun y ↦ γ • T y) x) ∈ T (resolventMap (fun y ↦ γ • T y) x) :=
  (mem_smul_set_iff_inv_smul_mem₀ hγ.ne' _ _).1 ((hT.const_smul hγ).sub_resolventMap_mem x)

/-- The resolvent of `γ⁻¹ T⁻¹` at `γ⁻¹ x` is `γ⁻¹ (x - J_{γT} x)`, for a maximal monotone `T` and
`γ > 0` [BC, Proposition 23.20][BC]. For `γ = 1` this is
`ConvexAnalysis.IsMaximalMonotone.resolventMap_inv`. -/
theorem IsMaximalMonotone.resolventMap_inv_smul_inv (hT : IsMaximalMonotone T) (hγ : 0 < γ)
    (x : H) :
    resolventMap (fun u ↦ γ⁻¹ • {y | u ∈ T y}) (γ⁻¹ • x) =
      γ⁻¹ • (x - resolventMap (fun y ↦ γ • T y) x) := by
  refine (hT.1.inv.const_smul (inv_nonneg.2 hγ.le)).resolventMap_eq ?_
  rw [← smul_sub, sub_sub_cancel]
  exact smul_mem_smul_set (hT.inv_smul_sub_resolventMap_mem hγ x)

/-- **Decomposition by the inverse** [BC, Proposition 23.20][BC], (23.16): for a maximal monotone
`T` and `γ > 0`, `J_{γT} x + γ J_{γ⁻¹ T⁻¹} (γ⁻¹ x) = x`. -/
theorem IsMaximalMonotone.resolventMap_const_smul_add_smul_resolventMap_inv
    (hT : IsMaximalMonotone T) (hγ : 0 < γ) (x : H) :
    resolventMap (fun y ↦ γ • T y) x +
      γ • resolventMap (fun u ↦ γ⁻¹ • {y | u ∈ T y}) (γ⁻¹ • x) = x := by
  rw [hT.resolventMap_inv_smul_inv hγ, smul_inv_smul₀ hγ.ne', add_sub_cancel]

/-- The **resolvent identity** [BC, Proposition 23.31 (i)][BC] (with `λ = μ / γ`): for a maximal
monotone `T` and `γ, μ > 0`, `J_{γT} x = J_{μT} ((μ/γ) x + (1 - μ/γ) J_{γT} x)`. -/
theorem IsMaximalMonotone.resolventMap_const_smul_smul_add_smul_resolventMap
    (hT : IsMaximalMonotone T) (hγ : 0 < γ) (hμ : 0 < μ) (x : H) :
    resolventMap (fun y ↦ μ • T y)
        ((μ / γ) • x + (1 - μ / γ) • resolventMap (fun y ↦ γ • T y) x) =
      resolventMap (fun y ↦ γ • T y) x := by
  refine (hT.1.const_smul hμ.le).resolventMap_eq ?_
  have e : (μ / γ) • x + (1 - μ / γ) • resolventMap (fun y ↦ γ • T y) x -
      resolventMap (fun y ↦ γ • T y) x =
        μ • γ⁻¹ • (x - resolventMap (fun y ↦ γ • T y) x) := by
    rw [smul_smul, ← div_eq_mul_inv]
    module
  rw [e]
  exact smul_mem_smul_set (hT.inv_smul_sub_resolventMap_mem hγ x)

/-- [BC, Proposition 23.31 (iii)][BC] (with `λ = μ / γ`): for a maximal monotone `T` and
`γ, μ > 0`, `‖J_{γT} x - J_{μT} x‖ ≤ |1 - μ/γ| ‖J_{γT} x - x‖`. -/
theorem IsMaximalMonotone.norm_resolventMap_const_smul_sub_resolventMap_const_smul_le
    (hT : IsMaximalMonotone T) (hγ : 0 < γ) (hμ : 0 < μ) (x : H) :
    ‖resolventMap (fun y ↦ γ • T y) x - resolventMap (fun y ↦ μ • T y) x‖ ≤
      |1 - μ / γ| * ‖resolventMap (fun y ↦ γ • T y) x - x‖ := by
  set p := resolventMap (fun y ↦ γ • T y) x
  have h := (hT.const_smul hμ).norm_resolventMap_sub_resolventMap_le
    ((μ / γ) • x + (1 - μ / γ) • p) x
  rw [hT.resolventMap_const_smul_smul_add_smul_resolventMap hγ hμ x] at h
  refine h.trans_eq ?_
  rw [show (μ / γ) • x + (1 - μ / γ) • p - x = (1 - μ / γ) • (p - x) by module, norm_smul,
    Real.norm_eq_abs]

/-- [BC, Proposition 23.31 (ii)][BC] (with `λ = μ / γ`): for a maximal monotone `T` and
`0 < μ ≤ γ`, `‖J_{μT} x - x‖ ≤ (2 - μ/γ) ‖J_{γT} x - x‖`. -/
theorem IsMaximalMonotone.norm_resolventMap_const_smul_sub_le (hT : IsMaximalMonotone T)
    (hμ : 0 < μ) (hμγ : μ ≤ γ) (x : H) :
    ‖resolventMap (fun y ↦ μ • T y) x - x‖ ≤
      (2 - μ / γ) * ‖resolventMap (fun y ↦ γ • T y) x - x‖ := by
  have hγ := hμ.trans_le hμγ
  have h := hT.norm_resolventMap_const_smul_sub_resolventMap_const_smul_le hγ hμ x
  have h1 : μ / γ ≤ 1 := (div_le_one hγ).2 hμγ
  rw [abs_of_nonneg (sub_nonneg.2 h1)] at h
  calc ‖resolventMap (fun y ↦ μ • T y) x - x‖
      ≤ ‖resolventMap (fun y ↦ γ • T y) x - resolventMap (fun y ↦ μ • T y) x‖ +
          ‖resolventMap (fun y ↦ γ • T y) x - x‖ := by
        rw [norm_sub_rev (resolventMap (fun y ↦ γ • T y) x)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 - μ / γ) * ‖resolventMap (fun y ↦ γ • T y) x - x‖ := by linarith

end Resolvent

section Cocoercive

/-- **A cocoercive map is a Yosida approximation** [BC, Proposition 23.21 (ii)][BC]: if
`B : H → H` is `γ`-cocoercive, `γ ‖B x - B y‖² ≤ ⟪B x - B y, x - y⟫`, with `γ > 0`, then `B` is the
Yosida approximation of index `γ` of a maximal monotone operator, namely of
`T y = {B x | x - γ B x = y}`, whose resolvent `J_{γT} = id - γ B` is defined everywhere. No
completeness is needed. The converse is
`ConvexAnalysis.IsMaximalMonotone.mul_norm_yosidaApprox_sub_sq_le_inner`, and
`ConvexAnalysis.forall_mul_norm_sub_sq_le_inner_iff_exists_yosidaApprox_eq` is the equivalence. -/
theorem exists_isMaximalMonotone_yosidaApprox_eq (hγ : 0 < γ) {B : H → H}
    (hB : ∀ x y, γ * ‖B x - B y‖ ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ) :
    ∃ T : H → Set H, IsMaximalMonotone T ∧ yosidaApprox γ T = B := by
  set T : H → Set H := fun y ↦ B '' {x | x - γ • B x = y}
  have hT : IsMonotoneOp T := by
    rintro _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
    have h := hB x y
    rw [show x - γ • B x - (y - γ • B y) = (x - y) - γ • (B x - B y) by module, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith
  -- the resolvent of `γ T` at `x` is `x - γ B x`
  have hres : ∀ x, x - (x - γ • B x) ∈ γ • T (x - γ • B x) := fun x ↦ by
    rw [sub_sub_cancel]
    exact smul_mem_smul_set ⟨x, rfl, rfl⟩
  have hTγ : IsMaximalMonotone T :=
    (isMaximalMonotone_const_smul_iff hγ).1
      ((hT.const_smul hγ.le).isMaximalMonotone_of_surjective fun x ↦ ⟨_, hres x⟩)
  refine ⟨T, hTγ, funext fun x ↦ ?_⟩
  rw [yosidaApprox_apply, (hT.const_smul hγ.le).resolventMap_eq (hres x), sub_sub_cancel,
    inv_smul_smul₀ hγ.ne']

end Cocoercive

section Yosida

variable [CompleteSpace H]

/-- The Yosida approximation lies in `T` at the resolvent: `T_γ x ∈ T (J_{γT} x)`, for a maximal
monotone `T` and `γ > 0` [BC, Proposition 23.7 (i)][BC]. -/
theorem IsMaximalMonotone.yosidaApprox_mem (hT : IsMaximalMonotone T) (hγ : 0 < γ) (x : H) :
    yosidaApprox γ T x ∈ T (resolventMap (fun y ↦ γ • T y) x) :=
  hT.inv_smul_sub_resolventMap_mem hγ x

/-- `T_γ x ∈ T (x - γ T_γ x)`, for a maximal monotone `T` and `γ > 0`. -/
theorem IsMaximalMonotone.yosidaApprox_mem_sub (hT : IsMaximalMonotone T) (hγ : 0 < γ) (x : H) :
    yosidaApprox γ T x ∈ T (x - γ • yosidaApprox γ T x) := by
  rw [← resolventMap_eq_sub_smul_yosidaApprox hγ.ne']
  exact hT.yosidaApprox_mem hγ x

/-- The Yosida approximation of a maximal monotone `T` is characterized by
`T_γ x = u ↔ u ∈ T (x - γ u)`, for `γ > 0` [BC, Proposition 23.2 (iii)][BC]. -/
theorem IsMaximalMonotone.yosidaApprox_eq_iff (hT : IsMaximalMonotone T) (hγ : 0 < γ) {u : H} :
    yosidaApprox γ T x = u ↔ u ∈ T (x - γ • u) := by
  refine ⟨fun h ↦ h ▸ hT.yosidaApprox_mem_sub hγ x, fun h ↦ ?_⟩
  have hJ : resolventMap (fun y ↦ γ • T y) x = x - γ • u :=
    (hT.const_smul hγ).resolventMap_eq_iff.2 (by rw [sub_sub_cancel]; exact smul_mem_smul_set h)
  rw [yosidaApprox_apply, hJ, sub_sub_cancel, inv_smul_smul₀ hγ.ne']

/-- The Yosida approximation is the resolvent of `γ⁻¹ T⁻¹` at `γ⁻¹ x`, for a maximal monotone `T`
and `γ > 0` [BC, Proposition 23.7 (ii)][BC]. -/
theorem IsMaximalMonotone.yosidaApprox_eq_resolventMap_inv (hT : IsMaximalMonotone T)
    (hγ : 0 < γ) (x : H) :
    yosidaApprox γ T x = resolventMap (fun u ↦ γ⁻¹ • {y | u ∈ T y}) (γ⁻¹ • x) :=
  (hT.resolventMap_inv_smul_inv hγ x).symm

/-- The zeros of the Yosida approximation of a maximal monotone `T` are the zeros of `T`, for
`γ > 0` [BC, Proposition 23.38][BC]. [BC] states it for monotone `T`, with the Yosida
approximation as a set-valued operator; here it is a function, which needs maximality. -/
theorem IsMaximalMonotone.yosidaApprox_eq_zero_iff (hT : IsMaximalMonotone T) (hγ : 0 < γ) :
    yosidaApprox γ T x = 0 ↔ 0 ∈ T x := by
  rw [hT.yosidaApprox_eq_iff hγ, smul_zero, sub_zero]

/-- The Yosida approximation of a maximal monotone `T` is **`γ`-cocoercive**,
`γ ‖T_γ x - T_γ y‖² ≤ ⟪T_γ x - T_γ y, x - y⟫`, for `γ > 0`
[BC, Corollary 23.11 (iii)][BC]. -/
theorem IsMaximalMonotone.mul_norm_yosidaApprox_sub_sq_le_inner (hT : IsMaximalMonotone T)
    (hγ : 0 < γ) (x y : H) :
    γ * ‖yosidaApprox γ T x - yosidaApprox γ T y‖ ^ 2 ≤
      ⟪yosidaApprox γ T x - yosidaApprox γ T y, x - y⟫_ℝ := by
  have h := (hT.const_smul hγ).isFirmlyNonexpansive_resolventMap.id_sub x y
  simp only [yosidaApprox_apply, ← smul_sub, norm_smul, real_inner_smul_left,
    Real.norm_of_nonneg (inv_nonneg.2 hγ.le), mul_pow]
  rw [show γ * (γ⁻¹ ^ 2 * ‖x - resolventMap (fun y ↦ γ • T y) x -
      (y - resolventMap (fun y ↦ γ • T y) y)‖ ^ 2) =
      γ⁻¹ * ‖x - resolventMap (fun y ↦ γ • T y) x -
      (y - resolventMap (fun y ↦ γ • T y) y)‖ ^ 2 by field_simp]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 hγ.le)

/-- **Cocoercive maps are the Yosida approximations** [BC, Proposition 23.21 (ii)][BC]: for
`γ > 0`, a map `B : H → H` is `γ`-cocoercive iff it is the Yosida approximation of index `γ` of a
maximal monotone operator. -/
theorem forall_mul_norm_sub_sq_le_inner_iff_exists_yosidaApprox_eq (hγ : 0 < γ) {B : H → H} :
    (∀ x y, γ * ‖B x - B y‖ ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ) ↔
      ∃ T : H → Set H, IsMaximalMonotone T ∧ yosidaApprox γ T = B := by
  refine ⟨exists_isMaximalMonotone_yosidaApprox_eq hγ, ?_⟩
  rintro ⟨T, hT, rfl⟩
  exact hT.mul_norm_yosidaApprox_sub_sq_le_inner hγ

/-- The Yosida approximation of a maximal monotone `T` is **`γ`-cocoercive**
[BC, Corollary 23.11 (iii)][BC], in the form `‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫` with
`L = γ⁻¹` of the hypotheses of the forward–backward theorems (`ConvexAnalysis.Cocoercive`). -/
theorem IsMaximalMonotone.norm_yosidaApprox_sub_sq_le_inv_mul_inner (hT : IsMaximalMonotone T)
    (hγ : 0 < γ) (x y : H) :
    ‖yosidaApprox γ T x - yosidaApprox γ T y‖ ^ 2 ≤
      γ⁻¹ * ⟪yosidaApprox γ T x - yosidaApprox γ T y, x - y⟫_ℝ := by
  rw [le_inv_mul_iff₀ hγ]
  exact hT.mul_norm_yosidaApprox_sub_sq_le_inner hγ x y

/-- The Yosida approximation of a maximal monotone `T` is `γ⁻¹`-Lipschitz, for `γ > 0`
[BC, Corollary 23.11 (v)][BC]. -/
theorem IsMaximalMonotone.lipschitzWith_yosidaApprox (hT : IsMaximalMonotone T) (hγ : 0 < γ) :
    LipschitzWith ⟨γ⁻¹, (inv_pos.2 hγ).le⟩ (yosidaApprox γ T) := by
  have h := (hT.const_smul hγ).isFirmlyNonexpansive_resolventMap.id_sub.lipschitzWith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, yosidaApprox_apply, yosidaApprox_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hγ.le)
  simpa [dist_eq_norm] using h.dist_le_mul x y

/-- The Yosida approximation of a maximal monotone `T` is continuous, for `γ > 0`. -/
theorem IsMaximalMonotone.continuous_yosidaApprox (hT : IsMaximalMonotone T) (hγ : 0 < γ) :
    Continuous (yosidaApprox γ T) :=
  (hT.lipschitzWith_yosidaApprox hγ).continuous

/-- The Yosida approximation of a maximal monotone `T` is maximal monotone, as the single-valued
operator `x ↦ {T_γ x}`, for `γ > 0` [BC, Corollary 23.11 (iv)][BC]. -/
theorem IsMaximalMonotone.isMaximalMonotone_yosidaApprox (hT : IsMaximalMonotone T)
    (hγ : 0 < γ) : IsMaximalMonotone fun x ↦ {yosidaApprox γ T x} := by
  refine IsMonotoneOp.isMaximalMonotone_of_continuous ?_ (hT.continuous_yosidaApprox hγ)
  refine isMonotoneOp_singleton_iff.2 fun x y ↦ ?_
  rw [real_inner_comm]
  exact (mul_nonneg hγ.le (sq_nonneg _)).trans (hT.mul_norm_yosidaApprox_sub_sq_le_inner hγ x y)

/-- The Yosida approximation is bounded by every element of `T x`: `‖T_γ x‖ ≤ ‖u‖` for
`u ∈ T x`, for a maximal monotone `T` and `γ > 0` [BC, Proposition 23.43 (i)][BC]. -/
theorem IsMaximalMonotone.norm_yosidaApprox_le (hT : IsMaximalMonotone T) (hγ : 0 < γ) {u : H}
    (hu : u ∈ T x) : ‖yosidaApprox γ T x‖ ≤ ‖u‖ := by
  refine norm_le_norm_of_norm_sq_le_inner ?_
  have h := hT.1 hu (hT.yosidaApprox_mem_sub hγ x)
  rw [sub_sub_cancel, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  linarith [(mul_nonneg_iff_of_pos_left hγ).1 h]

/-- **Composition of Yosida approximations** [BC, Proposition 23.7 (iii)][BC]: for a maximal
monotone `T` and `γ, μ > 0`, `T_{γ+μ} = (T_μ)_γ`. -/
theorem IsMaximalMonotone.yosidaApprox_add (hT : IsMaximalMonotone T) (hγ : 0 < γ)
    (hμ : 0 < μ) :
    yosidaApprox (γ + μ) T = yosidaApprox γ fun x ↦ {yosidaApprox μ T x} := by
  funext x
  refine (((hT.isMaximalMonotone_yosidaApprox hμ).yosidaApprox_eq_iff hγ).2 ?_).symm
  rw [mem_singleton_iff, eq_comm, hT.yosidaApprox_eq_iff hμ, sub_sub, ← add_smul]
  exact hT.yosidaApprox_mem_sub (add_pos hγ hμ) x

/-- The norm of the Yosida approximation decreases in the index: `‖T_{γ+μ} x‖ ≤ ‖T_γ x‖` for a
maximal monotone `T` and `γ, μ > 0` [BC, Proposition 23.43 (ii)][BC]. -/
theorem IsMaximalMonotone.norm_yosidaApprox_add_le (hT : IsMaximalMonotone T) (hγ : 0 < γ)
    (hμ : 0 < μ) (x : H) : ‖yosidaApprox (γ + μ) T x‖ ≤ ‖yosidaApprox γ T x‖ := by
  rw [add_comm, hT.yosidaApprox_add hμ hγ]
  exact (hT.isMaximalMonotone_yosidaApprox hγ).norm_yosidaApprox_le hμ (mem_singleton_self _)

/-- The resolvent of `γ` times the Yosida approximation `T_μ` [BC, Proposition 23.7 (iv)][BC]:
for a maximal monotone `T` and `γ, μ > 0`,
`J_{γ T_μ} x = x + γ/(γ+μ) (J_{(γ+μ)T} x - x)`. -/
theorem IsMaximalMonotone.resolventMap_const_smul_yosidaApprox (hT : IsMaximalMonotone T)
    (hγ : 0 < γ) (hμ : 0 < μ) (x : H) :
    resolventMap (fun y ↦ γ • ({yosidaApprox μ T y} : Set H)) x =
      x + (γ / (γ + μ)) • (resolventMap (fun y ↦ (γ + μ) • T y) x - x) := by
  rw [resolventMap_eq_sub_smul_yosidaApprox hγ.ne', ← hT.yosidaApprox_add hγ hμ,
    yosidaApprox_apply, smul_smul, ← div_eq_mul_inv, ← neg_sub x, smul_neg, sub_eq_add_neg]

/-- The Yosida approximation of `∂f` is the gradient of the Moreau envelope,
`(∂f)_γ = ∇ e_γ f = γ⁻¹ (id - prox_{γf})`, for proper lower semicontinuous convex `f` and
`γ > 0` [BC, Example 23.3][BC], (23.4). -/
theorem ConvexFun.yosidaApprox_subdifferential {f : H → EReal} (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hγ : 0 < γ) :
    yosidaApprox γ (subdifferential f) = gradient fun y ↦ (moreauEnvelope γ f y).toReal := by
  rw [hf.gradient_moreauEnvelope hlsc hp hγ]
  funext x
  rw [yosidaApprox_apply, hf.resolventMap_const_smul_subdifferential hlsc hp hγ]

/-- The gradient of the Moreau envelope is **`γ`-cocoercive** [BC, Corollary 23.11 (iii)][BC]
with [BC, Example 23.3][BC]: for proper lower semicontinuous convex `f` and `γ > 0`,
`γ ‖∇ e_γ f x - ∇ e_γ f y‖² ≤ ⟪∇ e_γ f x - ∇ e_γ f y, x - y⟫`. -/
theorem ConvexFun.mul_norm_gradient_moreauEnvelope_sub_sq_le_inner {f : H → EReal}
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hγ : 0 < γ) (x y : H) :
    γ * ‖gradient (fun y ↦ (moreauEnvelope γ f y).toReal) x -
        gradient (fun y ↦ (moreauEnvelope γ f y).toReal) y‖ ^ 2 ≤
      ⟪gradient (fun y ↦ (moreauEnvelope γ f y).toReal) x -
        gradient (fun y ↦ (moreauEnvelope γ f y).toReal) y, x - y⟫_ℝ := by
  rw [← hf.yosidaApprox_subdifferential hlsc hp hγ]
  exact (hf.isMaximalMonotone_subdifferential hlsc hp).mul_norm_yosidaApprox_sub_sq_le_inner hγ x y

/-- The gradient of the Moreau envelope is `γ`-cocoercive, in the form
`‖∇ e_γ f x - ∇ e_γ f y‖² ≤ γ⁻¹ ⟪∇ e_γ f x - ∇ e_γ f y, x - y⟫` of the hypotheses of the
forward–backward theorems (`ConvexAnalysis.Cocoercive`), for proper lower semicontinuous convex
`f` and `γ > 0`. -/
theorem ConvexFun.norm_gradient_moreauEnvelope_sub_sq_le_inv_mul_inner {f : H → EReal}
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hγ : 0 < γ) (x y : H) :
    ‖gradient (fun y ↦ (moreauEnvelope γ f y).toReal) x -
        gradient (fun y ↦ (moreauEnvelope γ f y).toReal) y‖ ^ 2 ≤
      γ⁻¹ * ⟪gradient (fun y ↦ (moreauEnvelope γ f y).toReal) x -
        gradient (fun y ↦ (moreauEnvelope γ f y).toReal) y, x - y⟫_ℝ := by
  rw [le_inv_mul_iff₀ hγ]
  exact hf.mul_norm_gradient_moreauEnvelope_sub_sq_le_inner hlsc hp hγ x y

end Yosida

end ConvexAnalysis
