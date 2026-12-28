/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Clarke

/-!
# Clarke's chain rule for a strictly differentiable outer function

If `Φ : E → Y` is Lipschitz near `u` and `N` is strictly differentiable at `Φ u` with derivative
`N'`, then `N ∘ Φ` may be replaced by `N' ∘ Φ` in every generalized directional derivative and in
every generalized gradient at `u`, also after adding an arbitrary function. So the rule is an
equality, without regularity, and it holds for maps `Φ` into any normed space.

## Main statements

* `ConvexAnalysis.clarkeDeriv_comp_add_of_hasStrictFDerivAt_outer`: `N ∘ Φ + ψ` and `N' ∘ Φ + ψ`
  have the same generalized directional derivatives at `u`.
* `ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_of_hasStrictFDerivAt_outer`,
  `ConvexAnalysis.clarkeSubdifferentialDual_comp_add_eq_of_hasStrictFDerivAt_outer`: they have the
  same generalized gradient;
  `ConvexAnalysis.clarkeSubdifferential_comp_add_eq_of_hasStrictFDerivAt_outer` in inner product
  spaces.
* `ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_smul_of_hasStrictDerivAt`,
  `ConvexAnalysis.clarkeSubdifferential_comp_eq_smul_of_hasStrictDerivAt`:
  `∂_C (φ ∘ f) u = φ' • ∂_C f u`.

## Implementation notes

The difference `N ∘ Φ - N' ∘ Φ` has the strict derivative `0` at `u`
(`ConvexAnalysis.hasStrictFDerivAt_comp_sub_comp`), and a strictly differentiable summand adds its
derivative to `f°(u; ·)` (`ConvexAnalysis.clarkeDeriv_add_of_hasStrictFDerivAt`). The chain rules
in `ClarkeBanach.lean` are for the opposite order, a strictly differentiable inner map.

The equality of [Clarke, Theorem 2.3.9 (ii)][Clarke] is the case `Y = ℝ`; the closed convex hull
in it is not needed, since `φ' • ∂_C f u` is convex and weak-* closed. For `Y = ℝⁿ` the rule
says that `∂_C (N ∘ Φ) u` is the generalized gradient of `∑ i, ∂N/∂yᵢ • Φ i`, which can be smaller
than the sum of the sets `∂N/∂yᵢ • ∂_C (Φ i) u`. The multiplier rule in `ClarkeMultiplierRule.lean`
rests on this.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Section 2.3.

## Tags

Clarke generalized gradient, chain rule, strict derivative, nonsmooth analysis
-/

@[expose] public section

open Set Filter Topology Asymptotics
open scoped NNReal Pointwise

namespace ConvexAnalysis

section NormedSpace

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Φ : E → Y} {u : E} {U : Set E}
  {K : ℝ≥0}

/-- If `Φ` is Lipschitz near `u` and `N` is strictly differentiable at `Φ u` with derivative `N'`,
then `N ∘ Φ` and `N' ∘ Φ` differ near `u` by a function with strict derivative `0` at `u`. The map
`Φ` itself need not be differentiable. -/
theorem hasStrictFDerivAt_comp_sub_comp {N : Y → Z} {N' : Y →L[ℝ] Z} (hU : U ∈ 𝓝 u)
    (hΦ : LipschitzOnWith K Φ U) (hN : HasStrictFDerivAt N N' (Φ u)) :
    HasStrictFDerivAt (N ∘ Φ - N' ∘ Φ) (0 : E →L[ℝ] Z) u := by
  have hc : ContinuousAt Φ u := hΦ.continuousOn.continuousAt hU
  have hO : (fun p : E × E ↦ Φ p.1 - Φ p.2) =O[𝓝 (u, u)] fun p ↦ p.1 - p.2 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [prod_mem_nhds hU hU] with p hp
    simpa [dist_eq_norm] using hΦ.dist_le_mul p.1 hp.1 p.2 hp.2
  have ho := (hN.isLittleO.comp_tendsto
    (hc.fst'.prodMk hc.snd' : ContinuousAt (fun p : E × E ↦ (Φ p.1, Φ p.2)) (u, u))).trans_isBigO hO
  refine .of_isLittleO (ho.congr_left fun p ↦ ?_)
  simp only [Function.comp_apply, map_sub, Pi.sub_apply, zero_apply]
  abel

/-- **The outer function may be linearized**: if `Φ` is Lipschitz near `u` and `N` is strictly
differentiable at `Φ u` with derivative `N'`, then `N ∘ Φ + ψ` and `N' ∘ Φ + ψ` have the same
generalized directional derivatives at `u`. Nothing is assumed on `ψ`. -/
theorem clarkeDeriv_comp_add_of_hasStrictFDerivAt_outer {N : Y → ℝ} {N' : Y →L[ℝ] ℝ}
    (hU : U ∈ 𝓝 u) (hΦ : LipschitzOnWith K Φ U) (hN : HasStrictFDerivAt N N' (Φ u)) (ψ : E → ℝ)
    (v : E) : clarkeDeriv (N ∘ Φ + ψ) u v = clarkeDeriv (N' ∘ Φ + ψ) u v := by
  have h := clarkeDeriv_add_of_hasStrictFDerivAt (f := N' ∘ Φ + ψ)
    (hasStrictFDerivAt_comp_sub_comp hU hΦ hN) v
  rwa [zero_apply, EReal.coe_zero, add_zero,
    show N' ∘ Φ + ψ + (N ∘ Φ - N' ∘ Φ) = N ∘ Φ + ψ by abel] at h

/-- `(N ∘ Φ)°(u; v) = (N' ∘ Φ)°(u; v)` if `Φ` is Lipschitz near `u` and `N` is strictly
differentiable at `Φ u` with derivative `N'`. -/
theorem clarkeDeriv_comp_of_hasStrictFDerivAt_outer {N : Y → ℝ} {N' : Y →L[ℝ] ℝ}
    (hU : U ∈ 𝓝 u) (hΦ : LipschitzOnWith K Φ U) (hN : HasStrictFDerivAt N N' (Φ u)) (v : E) :
    clarkeDeriv (N ∘ Φ) u v = clarkeDeriv (N' ∘ Φ) u v := by
  simpa using clarkeDeriv_comp_add_of_hasStrictFDerivAt_outer hU hΦ hN 0 v

/-- `∂_C (N ∘ Φ + ψ) u = ∂_C (N' ∘ Φ + ψ) u` if `Φ` is Lipschitz near `u` and `N` is strictly
differentiable at `Φ u` with derivative `N'`. Nothing is assumed on `ψ`. -/
theorem clarkeSubdifferentialDual_comp_add_eq_of_hasStrictFDerivAt_outer {N : Y → ℝ}
    {N' : Y →L[ℝ] ℝ} (hU : U ∈ 𝓝 u) (hΦ : LipschitzOnWith K Φ U)
    (hN : HasStrictFDerivAt N N' (Φ u)) (ψ : E → ℝ) :
    clarkeSubdifferentialDual (N ∘ Φ + ψ) u = clarkeSubdifferentialDual (N' ∘ Φ + ψ) u := by
  ext ξ
  simp only [mem_clarkeSubdifferentialDual,
    clarkeDeriv_comp_add_of_hasStrictFDerivAt_outer hU hΦ hN]

/-- **Chain rule with a strictly differentiable outer function**, variant of [Clarke, Theorem
2.3.9][Clarke]: `∂_C (N ∘ Φ) u = ∂_C (N' ∘ Φ) u` if `Φ` is Lipschitz near `u` and `N` is strictly
differentiable at `Φ u` with derivative `N'`. For real-valued `Φ` this is case (ii) of the cited
theorem, see `ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_smul_of_hasStrictDerivAt`. -/
theorem clarkeSubdifferentialDual_comp_eq_of_hasStrictFDerivAt_outer {N : Y → ℝ}
    {N' : Y →L[ℝ] ℝ} (hU : U ∈ 𝓝 u) (hΦ : LipschitzOnWith K Φ U)
    (hN : HasStrictFDerivAt N N' (Φ u)) :
    clarkeSubdifferentialDual (N ∘ Φ) u = clarkeSubdifferentialDual (N' ∘ Φ) u := by
  simpa using clarkeSubdifferentialDual_comp_add_eq_of_hasStrictFDerivAt_outer hU hΦ hN 0

/-- **Chain rule for a function of one real function**, part of [Clarke, Theorem 2.3.9][Clarke],
case (ii): `∂_C (φ ∘ f) u = φ' • ∂_C f u` if `f` is Lipschitz near `u` and `φ` has the strict
derivative `φ'` at `f u`. The sign of `φ'` is arbitrary. -/
theorem clarkeSubdifferentialDual_comp_eq_smul_of_hasStrictDerivAt {φ : ℝ → ℝ} {φ' : ℝ}
    {f : E → ℝ} (hU : U ∈ 𝓝 u) (hf : LipschitzOnWith K f U) (hφ : HasStrictDerivAt φ φ' (f u)) :
    clarkeSubdifferentialDual (φ ∘ f) u = φ' • clarkeSubdifferentialDual f u := by
  rw [clarkeSubdifferentialDual_comp_eq_of_hasStrictFDerivAt_outer hU hf hφ.hasStrictFDerivAt,
    ← clarkeSubdifferentialDual_const_smul hU hf]
  congr 1
  ext y
  simp [mul_comm]

end NormedSpace

/-- The Hilbert-space version of
`ConvexAnalysis.clarkeSubdifferentialDual_comp_add_eq_of_hasStrictFDerivAt_outer`: `∂_C (N ∘ Φ + ψ)
u = ∂_C (N' ∘ Φ + ψ) u`. -/
theorem clarkeSubdifferential_comp_add_eq_of_hasStrictFDerivAt_outer {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : H → Y} {u : H} {U : Set H} {K : ℝ≥0} {N : Y → ℝ} {N' : Y →L[ℝ] ℝ} (hU : U ∈ 𝓝 u)
    (hΦ : LipschitzOnWith K Φ U) (hN : HasStrictFDerivAt N N' (Φ u)) (ψ : H → ℝ) :
    clarkeSubdifferential (N ∘ Φ + ψ) u = clarkeSubdifferential (N' ∘ Φ + ψ) u := by
  simp only [clarkeSubdifferential_eq_preimage_toDualMap,
    clarkeSubdifferentialDual_comp_add_eq_of_hasStrictFDerivAt_outer hU hΦ hN]

/-- The Hilbert-space version of
`ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_of_hasStrictFDerivAt_outer`: `∂_C (N ∘ Φ) u =
∂_C (N' ∘ Φ) u`. -/
theorem clarkeSubdifferential_comp_eq_of_hasStrictFDerivAt_outer {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : H → Y} {u : H} {U : Set H} {K : ℝ≥0} {N : Y → ℝ} {N' : Y →L[ℝ] ℝ} (hU : U ∈ 𝓝 u)
    (hΦ : LipschitzOnWith K Φ U) (hN : HasStrictFDerivAt N N' (Φ u)) :
    clarkeSubdifferential (N ∘ Φ) u = clarkeSubdifferential (N' ∘ Φ) u := by
  simpa using clarkeSubdifferential_comp_add_eq_of_hasStrictFDerivAt_outer hU hΦ hN 0

/-- **Chain rule for a function of one real function** in Hilbert spaces, special case of [Clarke,
Theorem 2.3.9][Clarke], case (ii): `∂_C (φ ∘ f) u = φ' • ∂_C f u` if `f` is Lipschitz near `u` and
`φ` has the strict derivative `φ'` at `f u`. -/
theorem clarkeSubdifferential_comp_eq_smul_of_hasStrictDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {φ : ℝ → ℝ} {φ' : ℝ}
    {f : H → ℝ} {u : H} {U : Set H} {K : ℝ≥0} (hU : U ∈ 𝓝 u) (hf : LipschitzOnWith K f U)
    (hφ : HasStrictDerivAt φ φ' (f u)) :
    clarkeSubdifferential (φ ∘ f) u = φ' • clarkeSubdifferential f u := by
  rw [← clarkeSubdifferential_const_smul hU hf]
  simp only [clarkeSubdifferential_eq_preimage_toDualMap,
    clarkeSubdifferentialDual_comp_eq_smul_of_hasStrictDerivAt hU hf hφ,
    clarkeSubdifferentialDual_const_smul hU hf]

end ConvexAnalysis
