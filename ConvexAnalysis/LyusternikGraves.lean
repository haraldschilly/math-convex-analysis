/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Lyusternik–Graves theorem

Let `h` be strictly differentiable at `x` with surjective derivative. Then the equation `h z = q`
can be solved from every starting point `y` near `x` and for every `q` near `h x`, with a solution
`z` at distance at most `m ‖h y - q‖` from `y`. This linear estimate is what the tangent cones of
level sets and preimages need (`ClarkeLevelSet.lean`).

## Main statements

* `ConvexAnalysis.exists_eq_and_norm_sub_le_of_hasStrictFDerivAt`: **the Lyusternik–Graves
  theorem** in Banach spaces, uniform in the starting point and the right-hand side.
* `ConvexAnalysis.exists_eq_and_norm_sub_le_of_rightInverse`,
  `ConvexAnalysis.exists_eq_and_norm_sub_le_of_finiteDimensional`: if the derivative has a
  continuous linear right inverse, for example for finitely many equations, the domain need not be
  complete.

## Implementation notes

Mathlib has the open mapping form for maps that are approximated by a linear map
(`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`), from which the estimate follows
with the radius `2 N ‖h y - q‖` for a right inverse of norm `N`. Its statement
`HasStrictFDerivAt.map_nhds_eq_of_surj` gives openness at `x` without the estimate. For a domain
that is not complete, the equation is solved on the affine subspace `y + R q` for a linear right
inverse `R`.

For Lipschitz maps between finite-dimensional spaces the same conclusion holds if all elements of
the generalized Jacobian are surjective: `ConvexAnalysis.exists_eq_and_norm_sub_le_of_surjective` in
`LipschitzInverse.lean`.

*Other libraries.* TauCeti (`TauCetiProject/TauCeti`, commit 4deea3d) has the theorem in
`LyusternikGraves.lean` (statement read, nothing adapted).

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Section 6.6.

## Tags

Lyusternik–Graves theorem, metric regularity, strict derivative, surjective, right inverse
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal

namespace ConvexAnalysis

section Solvability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {h : E → F} {h' : E →L[ℝ] F} {x : E}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem eventually_norm_add_lt (hc : ContinuousAt h x) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : E × F in 𝓝 (x, h x), ‖p.1 - x‖ + M * ‖h p.1 - p.2‖ < ε := by
  have h1 : Tendsto (fun p : E × F ↦ (p.1, h p.1, p.2)) (𝓝 (x, h x)) (𝓝 (x, h x, h x)) :=
    (continuous_fst.tendsto _).prodMk_nhds
      ((hc.tendsto.comp (continuous_fst.tendsto _)).prodMk_nhds (continuous_snd.tendsto _))
  have h2 : Continuous fun q : E × F × F ↦ ‖q.1 - x‖ + M * ‖q.2.1 - q.2.2‖ := by fun_prop
  exact ((h2.tendsto _).comp h1).eventually_lt_const (by simpa using hε)

/-- **The Lyusternik–Graves theorem,** in Banach spaces: if `h` is strictly differentiable at `x`
with surjective derivative, then for all `y` near `x` and `q` near `h x` the equation `h z = q` has
a solution `z` with `‖z - y‖ ≤ m ‖h y - q‖`. -/
theorem exists_eq_and_norm_sub_le_of_hasStrictFDerivAt [CompleteSpace E] [CompleteSpace F]
    (hh : HasStrictFDerivAt h h' x) (hsurj : Function.Surjective h') :
    ∃ m > 0, ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖ := by
  have hr : h'.range = ⊤ := LinearMap.range_eq_top.2 hsurj
  set S := h'.nonlinearRightInverseOfSurjective hr
  have hN : 0 < S.nnNorm := h'.nonlinearRightInverseOfSurjective_nnNorm_pos hr
  set N := S.nnNorm
  have hc : (0 : ℝ≥0) < (2 * N)⁻¹ := by positivity
  obtain ⟨s, hs, happ⟩ := hh.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  refine ⟨2 * N, by positivity, ?_⟩
  filter_upwards [eventually_norm_add_lt hh.continuousAt (2 * N) hε] with p hp
  set R := 2 * N * ‖h p.1 - p.2‖ with hR
  have hR0 : 0 ≤ R := by positivity
  have hball : closedBall p.1 R ⊆ s := by
    refine (closedBall_subset_closedBall' ?_).trans hεs
    rw [dist_eq_norm]
    linarith
  have hsol := happ.surjOn_closedBall_of_nonlinearRightInverse S hR0 hball
  have hmem : p.2 ∈ closedBall (h p.1) (((N : ℝ)⁻¹ - ((2 * N)⁻¹ : ℝ≥0)) * R) := by
    rw [mem_closedBall', dist_eq_norm, hR]
    refine le_of_eq ?_
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
    ring
  obtain ⟨z, hz, hzp⟩ := hsol hmem
  exact ⟨z, hzp, by simpa [dist_eq_norm] using hz⟩

/-- **The Lyusternik–Graves theorem with a linear right inverse:** if `h` is strictly differentiable
at `x` and its derivative has a continuous linear right inverse, then the conclusion of
`exists_eq_and_norm_sub_le_of_hasStrictFDerivAt` holds without completeness of the domain. -/
theorem exists_eq_and_norm_sub_le_of_rightInverse [CompleteSpace F]
    (hh : HasStrictFDerivAt h h' x) (R : F →L[ℝ] E) (hR : ∀ q, h' (R q) = q) :
    ∃ m > 0, ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖ := by
  set N : ℝ≥0 := ‖R‖₊ + 1
  have hN : 0 < N := by positivity
  have hRN : ∀ q, ‖R q‖ ≤ N * ‖q‖ := fun q ↦ (R.le_opNorm q).trans (by
    gcongr; simp [N])
  have hc : (0 : ℝ≥0) < (2 * N)⁻¹ := by positivity
  obtain ⟨s, hs, happ⟩ := hh.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  refine ⟨2 * N, by positivity, ?_⟩
  filter_upwards [eventually_norm_add_lt hh.continuousAt (2 * N) hε] with p hp
  -- solve the equation on the affine subspace `p.1 + R q`
  set φ : F → F := fun q ↦ h (p.1 + R q) with hφ
  set ρ := 2 * ‖h p.1 - p.2‖ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hball : ∀ q ∈ closedBall (0 : F) ρ, p.1 + R q ∈ s := fun q hq ↦ hεs (by
    rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
    have h1 := (hRN q).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hq) N.2)
    calc ‖p.1 - x + R q‖ ≤ ‖p.1 - x‖ + ‖R q‖ := norm_add_le _ _
      _ ≤ ‖p.1 - x‖ + 2 * N * ‖h p.1 - p.2‖ := by rw [hρ] at h1; linarith
      _ ≤ ε := hp.le)
  have happ' : ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ F) (closedBall 0 ρ) 2⁻¹ := by
    refine fun q hq q' hq' ↦ ?_
    have h1 := happ _ (hball q hq) _ (hball q' hq')
    rw [add_sub_add_left_eq_sub, ← map_sub, hR] at h1
    refine h1.trans ?_
    have h2 := hRN (q - q')
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    push_cast
    calc (2 * (N : ℝ))⁻¹ * ‖R (q - q')‖ ≤ (2 * (N : ℝ))⁻¹ * (N * ‖q - q'‖) := by gcongr
      _ = 2⁻¹ * ‖q - q'‖ := by field_simp
  have hsol := happ'.surjOn_closedBall_of_nonlinearRightInverse
    ⟨id, 1, by simp, fun _ ↦ rfl⟩ hρ0 Subset.rfl
  have hmem : p.2 ∈ closedBall (φ 0) ((((1 : ℝ≥0) : ℝ)⁻¹ - ((2⁻¹ : ℝ≥0) : ℝ)) * ρ) := by
    rw [mem_closedBall', dist_eq_norm, hφ, hρ]
    refine le_of_eq ?_
    simp only [map_zero, add_zero]
    push_cast
    ring
  obtain ⟨q, hq, hqp⟩ := hsol hmem
  refine ⟨p.1 + R q, hqp, ?_⟩
  rw [add_sub_cancel_left]
  have h1 := (hRN q).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hq) N.2)
  rw [hρ] at h1
  linarith

/-- Finitely many equations have a continuous linear right inverse of the derivative, so
`exists_eq_and_norm_sub_le_of_rightInverse` applies in any normed space. -/
theorem exists_eq_and_norm_sub_le_of_finiteDimensional [FiniteDimensional ℝ F]
    (hh : HasStrictFDerivAt h h' x) (hsurj : Function.Surjective h') :
    ∃ m > 0, ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨R, hR⟩ := h'.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  exact exists_eq_and_norm_sub_le_of_rightInverse hh R.toContinuousLinearMap
    fun q ↦ LinearMap.congr_fun hR q

end Solvability

end ConvexAnalysis
