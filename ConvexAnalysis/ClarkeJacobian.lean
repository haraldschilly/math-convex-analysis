/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ClarkeGradientLimits
public import ConvexAnalysis.Hemicontinuity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Clarke's generalized Jacobian

For a map `F : E → G` between finite-dimensional real normed spaces that is Lipschitz near `x`, the
generalized Jacobian is the convex hull of the limits `lim F'(x k)` along sequences `x k → x` of
points at which `F` is differentiable [Clarke, Definition 2.6.1][Clarke]. This file proves its
topological properties, that null sets of points may be left out in its definition, a mean value
theorem and the rules for compositions, sums and products. The inverse and implicit function
theorems are in `LipschitzInverse.lean`, the relation to conservative Jacobians is in
`ConservativeJacobian.lean`.

## Main definitions

* `ConvexAnalysis.jacobianLimits F x S`: the limits of derivatives along sequences outside `S`.
* `ConvexAnalysis.clarkeJacobian F x`: the generalized Jacobian, a set of continuous linear maps.

## Main statements

*Basic properties.*
* `ConvexAnalysis.nonempty_clarkeJacobian`, `ConvexAnalysis.isCompact_clarkeJacobian`,
  `ConvexAnalysis.convex_clarkeJacobian`, `ConvexAnalysis.norm_le_of_mem_clarkeJacobian`,
  `ConvexAnalysis.upperHemicontinuousAt_clarkeJacobian`,
  `ConvexAnalysis.mem_clarkeJacobian_of_tendsto` (closed graph).
* `ConvexAnalysis.clarkeJacobian_eq_singleton_of_hasStrictFDerivAt`: it is `{F'}` where `F` is
  strictly differentiable;
  `ConvexAnalysis.hasStrictFDerivAt_of_clarkeJacobian_subset_singleton`: the converse.
* `ConvexAnalysis.clarkeJacobian_comp_continuousLinearEquiv_left`,
  `ConvexAnalysis.clarkeJacobian_comp_continuousLinearEquiv_right`,
  `ConvexAnalysis.clarkeJacobian_comp_add_right`: linear changes of coordinates and translations.
* `ConvexAnalysis.clarkeSubdifferentialDual_eq_clarkeJacobian`: for real-valued functions it is the
  generalized gradient.

*Null sets.*
* `ConvexAnalysis.clarkeJacobian_eq_convexHull_jacobianLimits`: **the points of a null set may be
  left out**.
* `ConvexAnalysis.fderiv_mem_of_ae_mem`: a derivative of `F` lies in every closed convex set that
  contains the derivatives at almost all points nearby.

*Mean values.*
* `ConvexAnalysis.exists_mem_convexHull_clarkeJacobian_sub_eq`: **the mean value theorem**,
  `F y - F x = A (y - x)` with `A` in the convex hull of the Jacobians along the segment.

*Calculus.*
* `ConvexAnalysis.exists_mem_clarkeJacobian_fderiv_comp_eq`: a chain rule for derivatives,
  `(g ∘ F)'(x) = B ∘ F'(x)` with `B ∈ clarkeJacobian g (F x)`.
* `ConvexAnalysis.clarkeJacobian_comp_subset`: **the chain rule for matrices**, with the convex hull
  of the products; `ConvexAnalysis.clarkeSubdifferentialDual_comp_subset_convexHull` for real-valued
  `g`.
* `ConvexAnalysis.clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer`: equality for a strictly
  differentiable outer map; `ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_image_clarkeJacobian`
  for a real-valued one, in particular **scalarization** by a functional.
* `ConvexAnalysis.clarkeJacobian_comp_eq_of_surjective`: equality for a strictly differentiable
  inner map with surjective derivative.
* `ConvexAnalysis.clarkeJacobian_add_subset`,
  `ConvexAnalysis.clarkeJacobian_sum_subset`,
  `ConvexAnalysis.clarkeJacobian_add_eq_of_hasStrictFDerivAt`, `ConvexAnalysis.clarkeJacobian_neg`,
  `ConvexAnalysis.clarkeJacobian_const_smul`, `ConvexAnalysis.clarkeJacobian_prodMk_subset`,
  `ConvexAnalysis.clarkeJacobian_prodMk_eq_of_hasStrictFDerivAt`,
  `ConvexAnalysis.clarkeJacobian_prodMap`.

*Examples.*
* `ConvexAnalysis.clarkeJacobian_abs`;
  `ConvexAnalysis.clarkeJacobian_abs_prodMk_abs_ssubset`: the Jacobian can be smaller than the
  product of the Jacobians of the components.

## Implementation notes

*One lemma for null sets and chain rules.* Clarke notes that his definition might depend on the
null sets left out and does not use that it does not
(the remark after [Clarke, Definition 2.6.1][Clarke]).
Fabian and Preiss prove the independence [Fabian–Preiss][FabianPreiss1987] by separation and the
divergence theorem on cubes; [Nazarov et al., Lemma 31][Nazarov2025] credits an earlier proof to
Warga [Warga1981], a paper that was not available to us. Here everything follows from
`ConvexAnalysis.apply_le_of_ae_apply_fderiv_comp_le`: if a functional `Λ` satisfies
`Λ (g'(z) ∘ T) ≤ c` for almost all `z` near `p`, then `Λ D ≤ c` for the derivative `D` at `0` of
`u ↦ g (p + T u)`. Its proof integrates by parts against a smooth bump on the domain of `T`, uses
Fubini's theorem for the null set and scales the bump down to a point. With `T = 1` this gives the
independence of null sets. For general `T` it gives the chain rule at a single point, although the
range of `T` may be a null set at whose points `g` is nowhere differentiable. The chain rule for
matrices is its limit. Clarke obtains his chain rule from the one for real-valued functions, so his
corollary is about the images `A v` of vectors and not about the matrices.

*Hypotheses.* "Lipschitz near `x`" is `U ∈ 𝓝 x` with `LipschitzOnWith K F U`. The definitions make
sense for all maps between normed spaces, and so do the statements of the first section. Compactness
needs finite dimension of both spaces. No norm is preferred: the bound is by the Lipschitz constant
for the given norms, not by the Frobenius norm of the constants of the components as in
[Clarke, Proposition 2.6.2][Clarke].

*Left out.* The bound just mentioned; Jacobians in infinite dimensions, for which limits of
derivatives are not enough.

*Other libraries* (searched on 2026-12-28). Mathlib has
Rademacher's theorem but no generalized Jacobian, and no open pull request on it ("generalized
Jacobian", "Clarke", "Rademacher").
* PaperLib (`google-deepmind/formal-papers`, commit a83cc06),
  `PaperLib/Optimization/VariationalAnalysis`: the same definition with compactness, upper
  semicontinuity and scalarization (`ClarkeJacobian.lean`), the mean value theorem
  (`ClarkeMeanValueExt.lean`), sum and chain rules for matrices and, as a private lemma
  (`clarkeJacobian_subset_convexHull_avoid`, by the fundamental theorem of calculus on cubes), the
  independence of null sets (`ClarkeInverse.lean`).
  Before this file was written we had read the statements and documentation of these files, and
  parts of the proofs in `ClarkeInverse.lean`. No code is copied, but two proofs take the same steps
  as PaperLib's: the passage to the limit in `ConvexAnalysis.clarkeJacobian_comp_subset`
  (there `clarkeJacobian_comp_subset`) and the separation argument in
  `ConvexAnalysis.exists_mem_convexHull_clarkeJacobian_sub_eq`
  (there `sub_mem_convexHull_clarkeJacobian_apply_segment`).
* OptimizationDynamics (`phierhager/OptimizationDynamics`, commit 2cfec3a),
  `OptimizationDynamics/Foundations/Analysis/Calculus/ClarkeJacobian.lean`: definition,
  scalarization, upper semicontinuity and the chain rule for real-valued outer functions; a text
  search for "null", "ae", "Warga" and "Fabian" found no independence of null sets.
* ReasBook (`optpku/ReasBook`, branch `v4.30.0` at 27b1884), after Sun and Yuan,
  `Books/OptimizationTheoryAndMethods_SunYuan_2006/Chap14`: the same definition
  (`Definition_14_8_extra_1.lean`), the singleton for strictly differentiable maps, compactness, a
  closed graph and uniform invertibility near a point with invertible Jacobians
  (`Lemma_14_8_2.lean`), semismooth maps and Newton's method for them (partly with open proofs).
  Among the statements of that chapter on Jacobians there is no mean value theorem, no chain rule
  and no inverse function theorem for Lipschitz maps. A text search of the branches `v4.26.0`
  (1ca46da), `v4.29.0` (48fd4b9), `v4.32.0` (73c2972) and `v4.32.2` (8b8ff89) for generalized and
  Clarke Jacobians and for inverse functions of Lipschitz maps found nothing.
* In optlib (`optsuite/optlib`, commit af1328b) a text search for "Jacobian" and "Clarke" found
  nothing.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Section 2.6.
* [M. Fabian, D. Preiss, *On the Clarke's generalized Jacobian*][FabianPreiss1987], 1987.
* [J. Warga, *Fat homeomorphisms and unbounded derivate containers*][Warga1981], 1981.
* [A. Nazarov et al.][Nazarov2025], 2025.

## Tags

generalized Jacobian, Clarke subdifferential, chain rule, mean value theorem, Rademacher's theorem,
locally Lipschitz map, nonsmooth analysis
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal Pointwise

namespace ConvexAnalysis

/-! ### Integration by parts along a linear map -/

section Core

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] {ν : Measure Y} [ν.IsAddHaarMeasure]

/-- The core of this file, for finitely many Lipschitz functions `f i` on `Y`. If
`∑ i, ∂(f i)(z)/∂(T (e i)) ≤ c` for almost every `z` near `p`, then the same holds at `p` for the
derivatives `D i` of `f i` along the range of `T`, although this range may be a null set. For a
smooth bump `φ` on `E` of mass one, the sum of the difference quotients is averaged with `φ` over
`u ↦ p + r T u`. The derivative is moved from `f i` to `φ` and back, for almost every translate of
the base point by Fubini's theorem and then for all by continuity, and `r → 0` gives the `D i`. -/
private theorem sum_apply_le_of_ae_sum_lineDeriv_le {ι : Type*} [Fintype ι] {f : ι → Y → ℝ}
    {C : ι → ℝ≥0} (hf : ∀ i, LipschitzWith (C i) (f i)) (T : E →L[ℝ] Y) (e : ι → E) {p : Y}
    {V : Set Y} (hV : V ∈ 𝓝 p) {c : ℝ}
    (hc : ∀ᵐ z ∂ν, z ∈ V → ∑ i, lineDeriv ℝ (f i) z (T (e i)) ≤ c) {D : ι → StrongDual ℝ E}
    (hD : ∀ i u, HasLineDerivAt ℝ (f i) (D i u) p (T u)) : ∑ i, D i (e i) ≤ c := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  -- a Lipschitz bump of mass one, supported in the unit ball
  let ψ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : E → ℝ := ψ.normed μ
  have hφs : HasCompactSupport φ := ψ.hasCompactSupport_normed
  obtain ⟨Kφ, hφL⟩ : ∃ Kφ, LipschitzWith Kφ φ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hφs (ψ.contDiff_normed (n := 1)) one_ne_zero
  have hφ0 : ∀ u, 0 ≤ φ u := ψ.nonneg_normed
  have hφ1 : ∫ u, φ u ∂μ = 1 := ψ.integral_normed
  have hφi : Integrable φ μ := hφL.continuous.integrable_of_hasCompactSupport hφs
  have hφz : ∀ u, 1 ≤ ‖u‖ → φ u = 0 := fun u hu ↦ by
    have h : u ∉ Function.support φ := by
      rw [ψ.support_normed_eq]
      simpa using hu
    simpa using h
  -- the derivative of the bump
  have hφC : ContDiff ℝ 1 φ := ψ.contDiff_normed
  have hdφ : ∀ v, Integrable (fun u ↦ lineDeriv ℝ φ u v) μ := fun v ↦ by
    have h : (fun u ↦ lineDeriv ℝ φ u v) = fun u ↦ fderiv ℝ φ u v := by
      ext u
      exact (hφC.differentiable one_ne_zero u).lineDeriv_eq_fderiv
    rw [h]
    exact ((hφC.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (g := fun A : StrongDual ℝ E ↦ A v) (hφs.fderiv ℝ) rfl)
  have hdφz : ∀ v u, 1 < ‖u‖ → lineDeriv ℝ φ u v = 0 := fun v u hu ↦ by
    have h : φ =ᶠ[𝓝 u] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu] with w hw
      exact hφz w (le_of_lt hw)
    rw [h.lineDeriv_eq]
    simp [lineDeriv]
  -- the difference quotients, as Lipschitz functions on `E`
  let h : ℝ → Y → ι → E → ℝ := fun r q i u ↦ r⁻¹ * (f i (q + r • T u) - f i q)
  have hbd : ∀ r > 0, ∀ q i u,
      ‖lineDeriv ℝ φ u (-e i) * h r q i u‖ ≤ ‖lineDeriv ℝ φ u (-e i)‖ * (C i * ‖T‖) := by
    intro r hr q i u
    rcases le_or_gt ‖u‖ 1 with hu | hu
    · rw [norm_mul]
      gcongr
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
      calc ‖f i (q + r • T u) - f i q‖ ≤ C i * ‖q + r • T u - q‖ := (hf i).norm_sub_le _ _
        _ = C i * (r * ‖T u‖) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
        _ ≤ C i * (r * (‖T‖ * 1)) := by gcongr; exact T.le_opNorm_of_le hu
        _ = r * (C i * ‖T‖) := by ring
    · simp [hdφz _ u hu]
  have hmeas : ∀ r q i, AEStronglyMeasurable (fun u ↦ lineDeriv ℝ φ u (-e i) * h r q i u) μ := by
    intro r q i
    have := (hf i).continuous
    exact (hdφ _).aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hhL : ∀ r q i, ∃ L, LipschitzWith L (h r q i) := fun r q i ↦ by
    have h1 := (hf i).comp ((LipschitzWith.const q).add (r • T).lipschitzWith)
    exact ⟨_, (lipschitzWith_smul r⁻¹).comp (h1.sub (LipschitzWith.const (f i q)))⟩
  have hhd : ∀ r > 0, ∀ q i u,
      lineDeriv ℝ (h r q i) u (e i) = lineDeriv ℝ (f i) (q + r • T u) (T (e i)) := by
    intro r hr q i u
    have h1 : lineDeriv ℝ (h r q i) u (e i) =
        r⁻¹ * lineDeriv ℝ (f i) (q + r • T u) (r • T (e i)) := by
      simp only [lineDeriv, h]
      rw [deriv_const_mul_field, deriv_sub_const]
      congr 3
      ext t
      congr 1
      simp only [map_add, map_smul, smul_add]
      rw [smul_comm r t, add_assoc]
    rw [h1, lineDeriv_smul, smul_eq_mul, inv_mul_cancel_left₀ hr.ne']
  -- the integrated inequality, for every base point near `p` and small `r`
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  have key : ∀ r > 0, r * ‖T‖ < δ / 2 →
      ∑ i, ∫ u, lineDeriv ℝ φ u (-e i) * h r p i u ∂μ ≤ c := by
    intro r hr hrδ
    set J : Y → ℝ := fun q ↦ ∑ i, ∫ u, lineDeriv ℝ φ u (-e i) * h r q i u ∂μ
    have hJc : Continuous J := by
      refine continuous_finsetSum _ fun i _ ↦ ?_
      refine continuous_of_dominated (fun q ↦ hmeas r q i)
        (fun q ↦ Eventually.of_forall (hbd r hr q i)) ((hdφ _).norm.mul_const _)
        (Eventually.of_forall fun u ↦ ?_)
      have := (hf i).continuous
      exact Continuous.mul continuous_const (by fun_prop)
    -- for almost every base point
    have hae : ∀ᵐ q ∂ν, q ∈ ball p (δ / 2) → J q ≤ c := by
      set N : Set Y := toMeasurable ν {z | ¬(z ∈ V → ∑ i, lineDeriv ℝ (f i) z (T (e i)) ≤ c)}
      have hN : ν N = 0 := by rw [measure_toMeasurable]; exact hc
      have h1 := (ae_ae_add_linearMap_mem_iff ((r • T : E →L[ℝ] Y) : E →ₗ[ℝ] Y) μ ν
        (measurableSet_toMeasurable _ _).compl).2 (measure_eq_zero_iff_ae_notMem.1 hN)
      filter_upwards [h1] with q hq hqp
      have hint : ∀ i, Integrable (fun u ↦ lineDeriv ℝ (h r q i) u (e i) * φ u) μ := fun i ↦ by
        obtain ⟨L, hL⟩ := hhL r q i
        exact hφi.smul_of_top_right (hL.memLp_lineDeriv (e i))
      calc J q = ∑ i, ∫ u, lineDeriv ℝ (h r q i) u (e i) * φ u ∂μ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            obtain ⟨L, hL⟩ := hhL r q i
            exact (hL.integral_lineDeriv_mul_eq hφL hφs (e i)).symm
        _ = ∫ u, ∑ i, lineDeriv ℝ (h r q i) u (e i) * φ u ∂μ :=
            (integral_finsetSum _ fun i _ ↦ hint i).symm
        _ ≤ ∫ u, c * φ u ∂μ := by
            refine integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hint i)
              (hφi.const_mul c) ?_
            filter_upwards [hq] with u hu
            rw [← Finset.sum_mul]
            rcases lt_or_ge ‖u‖ 1 with hu1 | hu1
            · refine mul_le_mul_of_nonneg_right ?_ (hφ0 u)
              simp_rw [hhd r hr]
              have hzV : q + r • T u ∈ V := by
                refine hδV ?_
                rw [mem_ball, dist_eq_norm]
                calc ‖q + r • T u - p‖ = ‖(q - p) + r • T u‖ := by congr 1; abel
                  _ ≤ ‖q - p‖ + ‖r • T u‖ := norm_add_le _ _
                  _ < δ / 2 + δ / 2 := by
                    refine add_lt_add (by simpa [dist_eq_norm] using hqp) (lt_of_le_of_lt ?_ hrδ)
                    rw [norm_smul, Real.norm_of_nonneg hr.le]
                    gcongr
                    simpa using T.le_opNorm_of_le hu1.le
                  _ = δ := add_halves δ
              by_contra hcon
              exact hu (subset_toMeasurable _ _ fun h' ↦ hcon (h' hzV))
            · simp [hφz u hu1]
        _ = c := by rw [integral_const_mul, hφ1, mul_one]
    by_contra hlt
    push Not at hlt
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := mem_closure_iff_nhds.1 ((Measure.dense_of_ae hae) p) _
      (inter_mem (hJc.continuousAt.eventually (lt_mem_nhds hlt)) (ball_mem_nhds p (half_pos hδ)))
    exact (not_le.2 hq1) (hq3 hq2)
  -- the limit `r → 0`
  have hlim : Tendsto (fun r : ℝ ↦ ∑ i, ∫ u, lineDeriv ℝ φ u (-e i) * h r p i u ∂μ) (𝓝[>] 0)
      (𝓝 (∑ i, ∫ u, lineDeriv ℝ φ u (-e i) * D i u ∂μ)) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun r ↦ hmeas r p i) ?_ ((hdφ (-e i)).norm.mul_const (C i * ‖T‖)) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Eventually.of_forall (hbd r hr p i)
    · refine Eventually.of_forall fun u ↦ tendsto_const_nhds.mul ?_
      simpa using (hD i u).tendsto_slope_zero_right
  -- integration by parts for the linear limit
  have hfin : ∀ i, ∫ u, lineDeriv ℝ φ u (-e i) * D i u ∂μ = D i (e i) := fun i ↦ by
    rw [← (D i).lipschitzWith.integral_lineDeriv_mul_eq hφL hφs]
    have : ∀ u, lineDeriv ℝ (D i) u (e i) = D i (e i) := fun u ↦
      ((D i).hasFDerivAt.hasLineDerivAt (e i)).lineDeriv
    simp_rw [this, integral_const_mul, hφ1, mul_one]
  simp_rw [hfin] at hlim
  refine le_of_tendsto hlim ?_
  have h0 : Tendsto (fun r : ℝ ↦ r * ‖T‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const ‖T‖).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h0.eventually (gt_mem_nhds (half_pos hδ))] with r hr hr2
  exact key r hr hr2

end Core

/-! ### Definition and general properties -/

section General

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {F F₁ F₂ : E → G} {x : E} {S S' U : Set E} {K : ℝ≥0} {A : E →L[ℝ] G}

/-- **Limits of derivatives**: the limits `lim F'(x k)` along sequences `x k → x` of points
outside `S` at which `F` is differentiable, for `S = ∅` part of
[Clarke, Definition 2.6.1][Clarke]: the set whose convex hull is taken. It is the analogue of
`ConvexAnalysis.gradientLimits` for maps. -/
def jacobianLimits (F : E → G) (x : E) (S : Set E) : Set (E →L[ℝ] G) :=
  {A | ∃ xs : ℕ → E, Tendsto xs atTop (𝓝 x) ∧ (∀ k, xs k ∉ S ∧ DifferentiableAt ℝ F (xs k)) ∧
    Tendsto (fun k ↦ fderiv ℝ F (xs k)) atTop (𝓝 A)}

/-- **The generalized Jacobian** [Clarke, Definition 2.6.1][Clarke] of `F` at `x`: the convex hull
of all limits of derivatives `lim F'(x k)` along sequences `x k → x`. The definition is meant for
maps between finite-dimensional spaces that are Lipschitz near `x`; without differentiability near
`x` it is empty. By `ConvexAnalysis.clarkeJacobian_eq_convexHull_jacobianLimits` the points of a
null set may be left out. -/
def clarkeJacobian (F : E → G) (x : E) : Set (E →L[ℝ] G) :=
  convexHull ℝ (jacobianLimits F x ∅)

/-- The definition of `ConvexAnalysis.jacobianLimits`. -/
theorem mem_jacobianLimits : A ∈ jacobianLimits F x S ↔ ∃ xs : ℕ → E, Tendsto xs atTop (𝓝 x) ∧
    (∀ k, xs k ∉ S ∧ DifferentiableAt ℝ F (xs k)) ∧
      Tendsto (fun k ↦ fderiv ℝ F (xs k)) atTop (𝓝 A) :=
  Iff.rfl

/-- A criterion for limits of derivatives without sequences. -/
theorem mem_jacobianLimits_iff_forall_exists : A ∈ jacobianLimits F x S ↔
    ∀ ε > 0, ∃ y, y ∉ S ∧ DifferentiableAt ℝ F y ∧ dist y x < ε ∧ dist (fderiv ℝ F y) A < ε := by
  constructor
  · rintro ⟨xs, hx, hd, hA⟩ ε hε
    obtain ⟨k, hk1, hk2⟩ :=
      ((hx.eventually (ball_mem_nhds x hε)).and (hA.eventually (ball_mem_nhds A hε))).exists
    exact ⟨xs k, (hd k).1, (hd k).2, hk1, hk2⟩
  · intro h
    choose xs hxs using fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨xs, tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hxs n).2.2.1.le) hlim),
      fun k ↦ ⟨(hxs k).1, (hxs k).2.1⟩, tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hxs n).2.2.2.le) hlim)⟩

/-- Leaving out more points gives fewer limits. -/
theorem jacobianLimits_anti (F : E → G) (x : E) (h : S ⊆ S') :
    jacobianLimits F x S' ⊆ jacobianLimits F x S :=
  fun _ ⟨xs, hx, hd, hA⟩ ↦ ⟨xs, hx, fun k ↦ ⟨fun hk ↦ (hd k).1 (h hk), (hd k).2⟩, hA⟩

/-- The limits of derivatives depend only on the map near the point. -/
theorem jacobianLimits_congr (h : F₁ =ᶠ[𝓝 x] F₂) (S : Set E) :
    jacobianLimits F₁ x S = jacobianLimits F₂ x S := by
  suffices H : ∀ {F₁ F₂ : E → G}, F₁ =ᶠ[𝓝 x] F₂ → jacobianLimits F₁ x S ⊆ jacobianLimits F₂ x S from
    (H h).antisymm (H h.symm)
  intro F₁ F₂ h A hA
  rw [mem_jacobianLimits_iff_forall_exists] at hA ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.1 h.eventually_nhds
  obtain ⟨y, hyS, hyd, hyx, hyA⟩ := hA (min ε δ) (lt_min hε hδ)
  have hy : F₁ =ᶠ[𝓝 y] F₂ := hδh (hyx.trans_le (min_le_right _ _))
  exact ⟨y, hyS, hyd.congr_of_eventuallyEq hy.symm, hyx.trans_le (min_le_left _ _),
    by rw [← hy.fderiv_eq]; exact hyA.trans_le (min_le_left _ _)⟩

/-- The set of limits of derivatives is closed. -/
theorem isClosed_jacobianLimits (F : E → G) (x : E) (S : Set E) :
    IsClosed (jacobianLimits F x S) := by
  refine isClosed_of_closure_subset fun A hA ↦ mem_jacobianLimits_iff_forall_exists.2 ?_
  intro ε hε
  obtain ⟨B, hB, hBA⟩ := Metric.mem_closure_iff.1 hA (ε / 2) (half_pos hε)
  obtain ⟨y, hyS, hyd, hyx, hyB⟩ :=
    mem_jacobianLimits_iff_forall_exists.1 hB (ε / 2) (half_pos hε)
  refine ⟨y, hyS, hyd, hyx.trans (half_lt_self hε), ?_⟩
  calc dist (fderiv ℝ F y) A ≤ dist (fderiv ℝ F y) B + dist B A := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hyB (by rwa [dist_comm])
    _ = ε := add_halves ε

/-- The derivative at `x` itself is a limit of derivatives (along a constant sequence), if
`x ∉ S`. -/
theorem fderiv_mem_jacobianLimits (hF : DifferentiableAt ℝ F x) (hx : x ∉ S) :
    fderiv ℝ F x ∈ jacobianLimits F x S :=
  ⟨fun _ ↦ x, tendsto_const_nhds, fun _ ↦ ⟨hx, hF⟩, tendsto_const_nhds⟩

/-- The generalized Jacobian is convex, part of [Clarke, Proposition 2.6.2 (a)][Clarke]. -/
theorem convex_clarkeJacobian (F : E → G) (x : E) : Convex ℝ (clarkeJacobian F x) :=
  convex_convexHull ℝ _

/-- Limits of derivatives lie in the generalized Jacobian. -/
theorem jacobianLimits_subset_clarkeJacobian (F : E → G) (x : E) (S : Set E) :
    jacobianLimits F x S ⊆ clarkeJacobian F x :=
  (jacobianLimits_anti F x (empty_subset S)).trans (subset_convexHull ℝ _)

/-- The derivative of `F` at `x`, if it exists, lies in the generalized Jacobian. No Lipschitz
condition is needed. -/
theorem fderiv_mem_clarkeJacobian (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ F x ∈ clarkeJacobian F x :=
  jacobianLimits_subset_clarkeJacobian F x ∅ (fderiv_mem_jacobianLimits hF (notMem_empty x))

/-- The generalized Jacobian depends only on the map near the point. -/
theorem clarkeJacobian_congr (h : F₁ =ᶠ[𝓝 x] F₂) : clarkeJacobian F₁ x = clarkeJacobian F₂ x := by
  rw [clarkeJacobian, clarkeJacobian, jacobianLimits_congr h]

/-- The elements of the generalized Jacobian are bounded by a Lipschitz constant of `F` near `x`,
a variant of [Clarke, Proposition 2.6.2 (d)][Clarke], where the bound comes from the
constants of the components. -/
theorem norm_le_of_mem_clarkeJacobian (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hA : A ∈ clarkeJacobian F x) : ‖A‖ ≤ K := by
  suffices h : clarkeJacobian F x ⊆ closedBall 0 K from mem_closedBall_zero_iff.1 (h hA)
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro B ⟨xs, hx, -, hB⟩
  refine isClosed_closedBall.mem_of_tendsto hB ?_
  filter_upwards [hx.eventually (eventually_mem_nhds_iff.2 hU)] with k hk
  exact mem_closedBall_zero_iff.2 (norm_fderiv_le_of_lipschitzOn ℝ hk hF)

/-- **Strictly differentiable maps**: the generalized Jacobian is `{F'}`. This holds in all normed
spaces. -/
theorem clarkeJacobian_eq_singleton_of_hasStrictFDerivAt {F' : E →L[ℝ] G}
    (hF : HasStrictFDerivAt F F' x) : clarkeJacobian F x = {F'} := by
  refine Subset.antisymm (convexHull_min ?_ (convex_singleton _)) (singleton_subset_iff.2 ?_)
  · intro A hA
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, (L : ℝ) = ε / 2 := ⟨⟨ε / 2, by positivity⟩, rfl⟩
    have hL0 : 0 < L := by
      rw [← NNReal.coe_pos, hL]
      positivity
    have h0 : HasStrictFDerivAt (F - ⇑F') (0 : E →L[ℝ] G) x := by
      simpa using hF.sub F'.hasStrictFDerivAt
    obtain ⟨V, hV, hVL⟩ := h0.exists_lipschitzOnWith_of_nnNorm_lt L (by simpa using hL0)
    obtain ⟨δ, hδ, hδV⟩ := Metric.eventually_nhds_iff.1 (eventually_mem_nhds_iff.2 hV)
    obtain ⟨y, -, hyd, hyx, hyA⟩ :=
      mem_jacobianLimits_iff_forall_exists.1 hA (min δ (ε / 2)) (lt_min hδ (by positivity))
    have h1 := norm_fderiv_le_of_lipschitzOn ℝ (hδV (hyx.trans_le (min_le_left _ _))) hVL
    rw [fderiv_sub hyd F'.differentiableAt, F'.fderiv, hL, ← dist_eq_norm] at h1
    calc dist A F' ≤ dist A (fderiv ℝ F y) + dist (fderiv ℝ F y) F' := dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ h1
        rw [dist_comm]
        exact (hyA.trans_le (min_le_right _ _)).le
      _ = ε := add_halves ε
  · rw [← hF.hasFDerivAt.fderiv]
    exact fderiv_mem_clarkeJacobian hF.hasFDerivAt.differentiableAt

/-- The generalized Jacobian of a constant map is `{0}`. -/
@[simp]
theorem clarkeJacobian_const (c : G) (x : E) : clarkeJacobian (fun _ ↦ c) x = {0} :=
  clarkeJacobian_eq_singleton_of_hasStrictFDerivAt (hasStrictFDerivAt_const c x)

/-- The generalized Jacobian of a continuous linear map `A` is `{A}`. -/
@[simp]
theorem clarkeJacobian_continuousLinearMap (A : E →L[ℝ] G) (x : E) : clarkeJacobian A x = {A} :=
  clarkeJacobian_eq_singleton_of_hasStrictFDerivAt A.hasStrictFDerivAt

/-- **Changes of coordinates in the range**: `clarkeJacobian (e ∘ F) x` consists of the maps `e ∘ A`
with `A ∈ clarkeJacobian F x`, for a linear isomorphism `e`. As in the next lemmas, `F` need not be
Lipschitz and the spaces need not be finite-dimensional. -/
theorem clarkeJacobian_comp_continuousLinearEquiv_left {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] (e : G ≃L[ℝ] G') (F : E → G) (x : E) :
    clarkeJacobian (e ∘ F) x = (fun A ↦ (e : G →L[ℝ] G').comp A) '' clarkeJacobian F x := by
  let R : (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G') := ContinuousLinearMap.compL ℝ E G G' e
  refine Eq.trans ?_ (R.toLinearMap.image_convexHull _).symm
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro B ⟨xs, hx, hd, hB⟩
    refine ⟨(e.symm : G' →L[ℝ] G).comp B, ⟨xs, hx, fun k ↦ ⟨(hd k).1,
      e.comp_differentiableAt_iff.1 (hd k).2⟩, ?_⟩, by ext; simp [R]⟩
    refine ((ContinuousLinearMap.compL ℝ E G' G e.symm).continuous.tendsto B |>.comp hB).congr
      fun k ↦ ?_
    ext v
    simp [e.comp_fderiv]
  · rintro _ ⟨A, ⟨xs, hx, hd, hA⟩, rfl⟩
    refine ⟨xs, hx, fun k ↦ ⟨(hd k).1, e.comp_differentiableAt_iff.2 (hd k).2⟩, ?_⟩
    exact (R.continuous.tendsto A |>.comp hA).congr fun k ↦ e.comp_fderiv.symm

/-- **Changes of coordinates in the domain**: `clarkeJacobian (F ∘ e) x` consists of the maps
`A ∘ e` with `A ∈ clarkeJacobian F (e x)`, for a linear isomorphism `e`. -/
theorem clarkeJacobian_comp_continuousLinearEquiv_right {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (e : E' ≃L[ℝ] E) (F : E → G) (x : E') :
    clarkeJacobian (F ∘ e) x = (fun A ↦ A.comp (e : E' →L[ℝ] E)) '' clarkeJacobian F (e x) := by
  let R : (E →L[ℝ] G) →L[ℝ] (E' →L[ℝ] G) := (ContinuousLinearMap.compL ℝ E' E G).flip e
  refine Eq.trans ?_ (R.toLinearMap.image_convexHull _).symm
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro B ⟨xs, hx, hd, hB⟩
    refine ⟨B.comp (e.symm : E →L[ℝ] E'), ⟨fun k ↦ e (xs k), (e.continuous.tendsto x).comp hx,
      fun k ↦ ⟨notMem_empty _, e.comp_right_differentiableAt_iff.1 (hd k).2⟩, ?_⟩,
      by ext; simp [R]⟩
    refine (((ContinuousLinearMap.compL ℝ E E' G).flip e.symm).continuous.tendsto B |>.comp
      hB).congr fun k ↦ ?_
    ext v
    simp [e.comp_right_fderiv]
  · rintro _ ⟨A, ⟨xs, hx, hd, hA⟩, rfl⟩
    refine ⟨fun k ↦ e.symm (xs k), ?_, fun k ↦ ⟨notMem_empty _,
      e.comp_right_differentiableAt_iff.2 (by simpa using (hd k).2)⟩, ?_⟩
    · have h := (e.symm.continuous.tendsto (e x)).comp hx
      rwa [e.symm_apply_apply] at h
    · refine (R.continuous.tendsto A |>.comp hA).congr fun k ↦ ?_
      rw [e.comp_right_fderiv]
      simp [R]

/-- **Translations**: the generalized Jacobian of `y ↦ F (y + a)` at `x` is that of `F` at
`x + a`. -/
theorem clarkeJacobian_comp_add_right (F : E → G) (a x : E) :
    clarkeJacobian (fun y ↦ F (y + a)) x = clarkeJacobian F (x + a) := by
  suffices H : ∀ (F : E → G) (a x : E),
      jacobianLimits F (x + a) ∅ ⊆ jacobianLimits (fun y ↦ F (y + a)) x ∅ by
    refine congrArg _ (Subset.antisymm ?_ (H F a x))
    simpa using H (fun y ↦ F (y + a)) (-a) (x + a)
  rintro F a x A ⟨xs, hx, hd, hA⟩
  refine ⟨fun k ↦ xs k - a, by simpa using hx.sub_const a, fun k ↦ ⟨notMem_empty _, ?_⟩, ?_⟩
  · rw [differentiableAt_comp_add_right, sub_add_cancel]
    exact (hd k).2
  · simpa [fderiv_comp_add_right] using hA

/-- The generalized Jacobian of `c • F` for `c ≠ 0`. For `c = 0` it needs
`ConvexAnalysis.clarkeJacobian_const_smul`, since the Jacobian of `F` may be empty. -/
theorem clarkeJacobian_const_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (F : E → G) (x : E) :
    clarkeJacobian (c • F) x = c • clarkeJacobian F x :=
  clarkeJacobian_comp_continuousLinearEquiv_left
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)) F x

/-- The generalized Jacobian of `-F`. -/
@[simp]
theorem clarkeJacobian_neg (F : E → G) (x : E) : clarkeJacobian (-F) x = -clarkeJacobian F x := by
  have h := clarkeJacobian_const_smul_of_ne_zero (neg_ne_zero.2 one_ne_zero : (-1 : ℝ) ≠ 0) F x
  rwa [neg_one_smul, neg_smul_set, one_smul] at h

end General

/-! ### Compactness and hemicontinuity -/

section FiniteDimensional

variable {E G G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {F : E → G} {x : E} {S U : Set E} {K : ℝ≥0} {A : E →L[ℝ] G}

/-- The limits of derivatives form a compact set. -/
theorem isCompact_jacobianLimits (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) (S : Set E) :
    IsCompact (jacobianLimits F x S) := by
  have : ProperSpace (E →L[ℝ] G) := FiniteDimensional.proper_real _
  exact (isCompact_closedBall (0 : E →L[ℝ] G) K).of_isClosed_subset
    (isClosed_jacobianLimits F x S) fun B hB ↦ mem_closedBall_zero_iff.2
      (norm_le_of_mem_clarkeJacobian hU hF (jacobianLimits_subset_clarkeJacobian F x S hB))

/-- **The generalized Jacobian is compact**, part of [Clarke, Proposition 2.6.2 (a)][Clarke]. -/
theorem isCompact_clarkeJacobian (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) :
    IsCompact (clarkeJacobian F x) :=
  isCompact_convexHull (isCompact_jacobianLimits hU hF ∅)

/-- An open set that contains all limits of derivatives contains the derivatives at all points
near `x` (outside `S`, where they exist). -/
theorem eventually_fderiv_mem_of_jacobianLimits_subset (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) {W : Set (E →L[ℝ] G)} (hW : IsOpen W)
    (hS : jacobianLimits F x S ⊆ W) :
    ∀ᶠ y in 𝓝 x, y ∉ S → DifferentiableAt ℝ F y → fderiv ℝ F y ∈ W := by
  have : ProperSpace (E →L[ℝ] G) := FiniteDimensional.proper_real _
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨ys, hys, hP⟩ := exists_seq_forall_of_frequently
    (hne.and_eventually (eventually_mem_nhds_iff.2 hU))
  push Not at hP
  obtain ⟨A, -, φ, hφ, hA⟩ := (isCompact_closedBall (0 : E →L[ℝ] G) K).tendsto_subseq fun k ↦
    mem_closedBall_zero_iff.2 (norm_fderiv_le_of_lipschitzOn ℝ (hP k).2 hF)
  have hAW : A ∈ W := hS ⟨ys ∘ φ, hys.comp hφ.tendsto_atTop,
    fun k ↦ ⟨(hP (φ k)).1.1, (hP (φ k)).1.2.1⟩, hA⟩
  obtain ⟨k, hk⟩ := (hA.eventually (hW.mem_nhds hAW)).exists
  exact (hP (φ k)).1.2.2 hk

/-- **The generalized Jacobian is upper hemicontinuous** [Clarke, Proposition 2.6.2 (c)][Clarke]:
a neighborhood of `clarkeJacobian F x` contains `clarkeJacobian F y` for `y` near `x`. -/
theorem upperHemicontinuousAt_clarkeJacobian (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) :
    UpperHemicontinuousAt (clarkeJacobian F) x := by
  refine .of_forall_isOpen fun W hW hxW ↦ ?_
  obtain ⟨ε, hε, hεW⟩ := (isCompact_clarkeJacobian hU hF).exists_cthickening_subset_open hW hxW
  have h := eventually_fderiv_mem_of_jacobianLimits_subset hU hF (S := ∅)
    (isOpen_thickening (δ := ε) (E := clarkeJacobian F x))
    ((jacobianLimits_subset_clarkeJacobian F x ∅).trans (self_subset_thickening hε _))
  filter_upwards [h.eventually_nhds] with y hy
  refine Subset.trans (convexHull_min ?_ ((convex_clarkeJacobian F x).cthickening ε)) hεW
  rintro A ⟨xs, hxs, hd, hA⟩
  refine isClosed_cthickening.mem_of_tendsto hA ?_
  filter_upwards [hxs.eventually hy] with k hk
  exact thickening_subset_cthickening _ _ (hk (hd k).1 (hd k).2)

/-- **Closed graph** [Clarke, Proposition 2.6.2 (b)][Clarke]: limits of elements of
`clarkeJacobian F (x i)` for `x i → x` lie in `clarkeJacobian F x`. -/
theorem mem_clarkeJacobian_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) {xs : ι → E} {As : ι → E →L[ℝ] G} (hx : Tendsto xs l (𝓝 x))
    (hA : Tendsto As l (𝓝 A)) (hmem : ∀ᶠ i in l, As i ∈ clarkeJacobian F (xs i)) :
    A ∈ clarkeJacobian F x :=
  (upperHemicontinuousAt_clarkeJacobian hU hF).mem_of_tendsto
    (isCompact_clarkeJacobian hU hF).isClosed hx hmem.frequently hA

/-- At a point of strict differentiability the derivatives at nearby points, where they exist, tend
to the derivative. -/
theorem tendsto_fderiv_of_hasStrictFDerivAt {F' : E →L[ℝ] G} (hF : HasStrictFDerivAt F F' x)
    {ι : Type*} {l : Filter ι} {xs : ι → E} (hx : Tendsto xs l (𝓝 x))
    (hd : ∀ᶠ i in l, DifferentiableAt ℝ F (xs i)) :
    Tendsto (fun i ↦ fderiv ℝ F (xs i)) l (𝓝 F') := by
  obtain ⟨L, V, hV, hL⟩ := hF.exists_lipschitzOnWith
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have h := (upperHemicontinuousAt_clarkeJacobian hV hL).forall_isOpen (ball F' ε) isOpen_ball
    (by simp [clarkeJacobian_eq_singleton_of_hasStrictFDerivAt hF, hε])
  filter_upwards [hx.eventually h, hd] with i hi hi'
  exact hi (fderiv_mem_clarkeJacobian hi')

/-- The union of the generalized Jacobians over a compact set is compact. -/
theorem isCompact_biUnion_clarkeJacobian {C : Set E} (hC : IsCompact C)
    (hF : ∀ z ∈ C, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K F U) :
    IsCompact (⋃ z ∈ C, clarkeJacobian F z) := by
  have : ProperSpace (E →L[ℝ] G) := FiniteDimensional.proper_real _
  refine isCompact_iff_isSeqCompact.2 fun As hAs ↦ ?_
  simp only [mem_iUnion, exists_prop] at hAs
  choose zs hzs hAz using hAs
  obtain ⟨z, hz, φ, hφ, hφz⟩ := hC.tendsto_subseq hzs
  obtain ⟨K, U, hU, hK⟩ := hF z hz
  have hb : ∃ᶠ k in atTop, As (φ k) ∈ closedBall (0 : E →L[ℝ] G) K :=
    (Eventually.frequently (by
      filter_upwards [hφz.eventually (eventually_mem_nhds_iff.2 hU)] with k hk
      exact mem_closedBall_zero_iff.2 (norm_le_of_mem_clarkeJacobian hk hK (hAz _))))
  obtain ⟨A, -, χ, hχ, hA⟩ := (isCompact_closedBall _ _).isSeqCompact.subseq_of_frequently_in hb
  exact ⟨A, mem_iUnion₂.2 ⟨z, hz, mem_clarkeJacobian_of_tendsto hU hK
    (hφz.comp hχ.tendsto_atTop) hA (Eventually.of_forall fun k ↦ hAz _)⟩, φ ∘ χ, hφ.comp hχ, hA⟩

omit [FiniteDimensional ℝ G] in
/-- A functional on the space of linear maps `A : E → G` is a finite sum of functionals
`A ↦ w (A e)`. -/
theorem exists_forall_apply_eq_sum (Λ : StrongDual ℝ (E →L[ℝ] G)) :
    ∃ (n : ℕ) (e : Fin n → E) (w : Fin n → StrongDual ℝ G), ∀ A, Λ A = ∑ i, w i (A (e i)) := by
  let b := Module.finBasis ℝ E
  let c : ∀ i, StrongDual ℝ E := fun i ↦ (b.coord i).toContinuousLinearMap
  refine ⟨_, b, fun i ↦ Λ.comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E G (c i)), fun A ↦ ?_⟩
  have hA : A = ∑ i, (c i).smulRight (A (b i)) := by
    ext u
    conv_lhs => rw [← b.sum_repr u, map_sum]
    simp [c]
  conv_lhs => rw [hA, map_sum]
  rfl

/-! ### Null sets and restrictions -/

section Restriction

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [ν.IsAddHaarMeasure]

/-- **Almost all derivatives control the derivative along a linear map.** Let `g` be Lipschitz
near `p`, `T` linear and `Λ` a functional on linear maps. If `Λ (g'(z) ∘ T) ≤ c` for almost every
`z` near `p`, then `Λ D ≤ c` for the derivative `D` of `u ↦ g (p + T u)` at `0`. The range of `T`
can be a null set on which `g` has no derivative. -/
theorem apply_le_of_ae_apply_fderiv_comp_le {g : G → G'} {p : G} {V : Set G} (hV : V ∈ 𝓝 p)
    (hg : LipschitzOnWith K g V) (T : E →L[ℝ] G) (Λ : StrongDual ℝ (E →L[ℝ] G')) {c : ℝ}
    (hc : ∀ᵐ z ∂ν, z ∈ V → DifferentiableAt ℝ g z → Λ ((fderiv ℝ g z).comp T) ≤ c)
    {D : E →L[ℝ] G'} (hD : HasFDerivAt (fun u ↦ g (p + T u)) D 0) : Λ D ≤ c := by
  obtain ⟨n, e, w, hΛ⟩ := exists_forall_apply_eq_sum Λ
  have hw : ∀ i, LipschitzOnWith (‖w i‖₊ * K) (fun z ↦ w i (g z)) V := fun i ↦
    (w i).lipschitzWith.comp_lipschitzOnWith hg
  choose f hf hfe using fun i ↦ (hw i).extend_real
  have hfg : ∀ i, ∀ z ∈ interior V, f i =ᶠ[𝓝 z] fun z ↦ w i (g z) := fun i z hz ↦ by
    filter_upwards [mem_interior_iff_mem_nhds.1 hz] with y hy using (hfe i hy).symm
  rw [hΛ]
  refine sum_apply_le_of_ae_sum_lineDeriv_le (ν := ν) (f := f) hf T e (interior_mem_nhds.2 hV)
    (c := c) ?_ (D := fun i ↦ (w i).comp D) fun i u ↦ ?_
  · filter_upwards [hc, LipschitzOnWith.ae_differentiableAt_of_mem_interior ν hg] with z hz hd hzV
    have hzd := hd hzV
    have h := hz (interior_subset hzV) hzd
    rw [hΛ] at h
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le h
    rw [(hfg i z hzV).lineDeriv_eq]
    exact (((w i).hasFDerivAt.comp z hzd.hasFDerivAt).hasLineDerivAt _).lineDeriv
  · have h1 : HasLineDerivAt ℝ (fun u ↦ w i (g (p + T u))) (w i (D u)) 0 u :=
      ((w i).hasFDerivAt.comp (0 : E) hD).hasLineDerivAt u
    have h2 : HasLineDerivAt ℝ (fun z ↦ w i (g z)) (w i (D u)) p (T u) := by
      simpa [HasLineDerivAt] using h1
    exact h2.congr_of_eventuallyEq (hfg i p (mem_interior_iff_mem_nhds.2 hV))

/-- The derivative of `u ↦ g (p + T u)` at `0` is `A ∘ T` for some `A` in the convex hull of the
limits of derivatives of `g` outside a given null set `S`. -/
theorem exists_mem_convexHull_jacobianLimits_comp_eq {g : G → G'} {p : G} {V S : Set G}
    (hV : V ∈ 𝓝 p) (hg : LipschitzOnWith K g V) (hS : ν S = 0) (T : E →L[ℝ] G) {D : E →L[ℝ] G'}
    (hD : HasFDerivAt (fun u ↦ g (p + T u)) D 0) :
    ∃ A ∈ convexHull ℝ (jacobianLimits g p S), A.comp T = D := by
  let R : (G →L[ℝ] G') →L[ℝ] (E →L[ℝ] G') := (ContinuousLinearMap.compL ℝ E G G').flip T
  by_contra hne
  have hDC : D ∉ R '' convexHull ℝ (jacobianLimits g p S) := fun ⟨A, hA, h⟩ ↦ hne ⟨A, hA, h⟩
  have hCc : IsCompact (R '' convexHull ℝ (jacobianLimits g p S)) :=
    (isCompact_convexHull (isCompact_jacobianLimits hV hg S)).image R.continuous
  obtain ⟨Λ, u, hu, huD⟩ := geometric_hahn_banach_closed_point
    ((convex_convexHull ℝ _).linear_image R.toLinearMap) hCc.isClosed hDC
  have h := eventually_fderiv_mem_of_jacobianLimits_subset hV hg (S := S)
    (isOpen_lt (Λ.comp R).continuous continuous_const : IsOpen {A | (Λ.comp R) A < u})
    fun A hA ↦ hu _ ⟨A, subset_convexHull ℝ _ hA, rfl⟩
  refine not_le.2 huD (apply_le_of_ae_apply_fderiv_comp_le (ν := ν) (inter_mem hV h)
    (hg.mono inter_subset_left) T Λ ?_ hD)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS] with z hz hzV hd
  exact (hzV.2 hz hd).le

end Restriction

section Measure

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- There are limits of derivatives outside every null set, by Rademacher's theorem and
compactness. -/
theorem nonempty_jacobianLimits (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) (hS : μ S = 0) :
    (jacobianLimits F x S).Nonempty := by
  by_contra hne
  have h := eventually_fderiv_mem_of_jacobianLimits_subset hU hF (S := S) isOpen_empty
    (not_nonempty_iff_eq_empty.1 hne).subset
  have h1 : ∀ᵐ y ∂μ, y ∉ S ∧ (y ∈ interior U → DifferentiableAt ℝ F y) :=
    (measure_eq_zero_iff_ae_notMem.1 hS).and
      (LipschitzOnWith.ae_differentiableAt_of_mem_interior μ hF)
  obtain ⟨y, ⟨h2, h3⟩, h4, h5⟩ := mem_closure_iff_nhds.1 (Measure.dense_of_ae h1 x) _
    (inter_mem h (interior_mem_nhds.2 hU))
  exact h2 h4 (h5 h3)

/-- **A Denjoy property of derivatives**: if a closed convex set contains `F'(y)` for almost every
`y` near `x`, then it contains `F'(x)`, if this derivative exists. Compare
[Fabian–Preiss, Remark 2][FabianPreiss1987]. -/
theorem fderiv_mem_of_ae_mem {C : Set (E →L[ℝ] G)} (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hC : Convex ℝ C) (hCc : IsClosed C)
    (hae : ∀ᵐ y ∂μ, y ∈ U → DifferentiableAt ℝ F y → fderiv ℝ F y ∈ C)
    (hd : DifferentiableAt ℝ F x) : fderiv ℝ F x ∈ C := by
  by_contra hne
  obtain ⟨Λ, u, hu, hux⟩ := geometric_hahn_banach_closed_point hC hCc hne
  refine not_le.2 hux (apply_le_of_ae_apply_fderiv_comp_le (ν := μ) hU hF
    (ContinuousLinearMap.id ℝ E) Λ ?_ ?_)
  · filter_upwards [hae] with y hy hyU hyd
    exact (hu _ (hy hyU hyd)).le
  · exact (hasFDerivAt_comp_add_left (f := F) (x := (0 : E)) x).2 (by simpa using hd.hasFDerivAt)

/-- **Null sets do not matter** [Fabian–Preiss][FabianPreiss1987], sharper than
[Clarke, Proposition 2.6.4][Clarke]: the generalized Jacobian is the convex hull of the limits of
derivatives along sequences that avoid a given null set `S`. Clarke has this for the images `A v`
and `w ∘ A` and leaves the question open for the linear maps themselves. For real-valued functions
it is part of [Clarke, Theorem 2.5.1][Clarke]. -/
theorem clarkeJacobian_eq_convexHull_jacobianLimits (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hS : μ S = 0) : clarkeJacobian F x = convexHull ℝ (jacobianLimits F x S) := by
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (jacobianLimits_anti F x (empty_subset S)))
  have hC := isCompact_convexHull (isCompact_jacobianLimits hU hF S)
  rintro A ⟨xs, hx, hd, hA⟩
  rw [← hC.isClosed.closure_eq, closure_eq_iInter_cthickening]
  refine mem_iInter₂.2 fun ε hε ↦ ?_
  have h := eventually_fderiv_mem_of_jacobianLimits_subset hU hF (S := S)
    (isOpen_thickening (δ := ε) (E := convexHull ℝ (jacobianLimits F x S)))
    ((subset_convexHull ℝ _).trans (self_subset_thickening hε _))
  refine isClosed_cthickening.mem_of_tendsto hA ?_
  filter_upwards [hx.eventually h.eventually_nhds,
    hx.eventually (eventually_mem_nhds_iff.2 hU)] with k hk hkU
  refine fderiv_mem_of_ae_mem (μ := μ) (inter_mem hkU hk) (hF.mono inter_subset_left)
    ((convex_convexHull ℝ _).cthickening ε) isClosed_cthickening ?_ (hd k).2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS] with z hz hzV hzd
  exact thickening_subset_cthickening _ _ (hzV.2 hz hzd)

end Measure

/-- **The generalized Jacobian is not empty**, part of [Clarke, Proposition 2.6.2 (a)][Clarke]. -/
theorem nonempty_clarkeJacobian (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) :
    (clarkeJacobian F x).Nonempty := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  exact (nonempty_jacobianLimits (μ := Measure.addHaar) hU hF measure_empty).convexHull

/-- **The generalized Jacobian of a locally Lipschitz map** has nonempty values, a closed graph and
is locally bounded. -/
theorem isLocallyBoundedClosedGraph_clarkeJacobian (hF : LocallyLipschitz F) :
    IsLocallyBoundedClosedGraph (clarkeJacobian F) where
  nonempty x := by
    obtain ⟨K, U, hU, hK⟩ := hF x
    exact nonempty_clarkeJacobian hU hK
  isClosed_graph := by
    refine isClosed_of_closure_subset fun p hp ↦ ?_
    obtain ⟨K, U, hU, hK⟩ := hF p.1
    obtain ⟨q, hq, hqp⟩ := mem_closure_iff_seq_limit.1 hp
    exact mem_clarkeJacobian_of_tendsto hU hK (continuous_fst.continuousAt.tendsto.comp hqp)
      (continuous_snd.continuousAt.tendsto.comp hqp) (Eventually.of_forall hq)
  locallyBounded x := by
    obtain ⟨K, U, hU, hK⟩ := hF x
    refine ⟨interior U, interior_mem_nhds.2 hU, (Metric.isBounded_closedBall (x := 0)
      (r := (K : ℝ))).subset (iUnion₂_subset fun y hy A hA ↦ ?_)⟩
    exact mem_closedBall_zero_iff.2
      (norm_le_of_mem_clarkeJacobian (mem_interior_iff_mem_nhds.1 hy) hK hA)

/-- The graph of the generalized Jacobian of a locally Lipschitz map is closed. -/
theorem isClosed_graph_clarkeJacobian (hF : LocallyLipschitz F) :
    IsClosed {p : E × (E →L[ℝ] G) | p.2 ∈ clarkeJacobian F p.1} :=
  (isLocallyBoundedClosedGraph_clarkeJacobian hF).isClosed_graph

/-! ### Chain rules -/

/-- If `u ↦ g (p + T u)` has the derivative `D` at `0`, then `D = A ∘ T` for some `A` in the
generalized Jacobian of `g` at `p`, although `g` need not be differentiable at any point
`p + T u`. -/
theorem exists_mem_clarkeJacobian_comp_eq {g : G → G'} {p : G} {V : Set G}
    (hV : V ∈ 𝓝 p) (hg : LipschitzOnWith K g V) (T : E →L[ℝ] G) {D : E →L[ℝ] G'}
    (hD : HasFDerivAt (fun u ↦ g (p + T u)) D 0) : ∃ A ∈ clarkeJacobian g p, A.comp T = D := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  exact exists_mem_convexHull_jacobianLimits_comp_eq (ν := Measure.addHaar) hV hg
    measure_empty T hD

/-- **A chain rule at a single point**: if `F` and `g ∘ F` are differentiable at `x` and `g` is
Lipschitz near `F x`, then `(g ∘ F)'(x) = B ∘ F'(x)` for some `B` in the generalized Jacobian of
`g` at `F x`. -/
theorem exists_mem_clarkeJacobian_fderiv_comp_eq {g : G → G'} {V : Set G}
    (hV : V ∈ 𝓝 (F x)) (hg : LipschitzOnWith K g V) (hF : DifferentiableAt ℝ F x)
    (hgF : DifferentiableAt ℝ (g ∘ F) x) :
    ∃ B ∈ clarkeJacobian g (F x), fderiv ℝ (g ∘ F) x = B.comp (fderiv ℝ F x) := by
  set T := fderiv ℝ F x
  suffices hD : HasFDerivAt (fun u ↦ g (F x + T u)) (fderiv ℝ (g ∘ F) x) 0 by
    obtain ⟨B, hB, h⟩ := exists_mem_clarkeJacobian_comp_eq hV hg T hD
    exact ⟨B, hB, h.symm⟩
  have h1 : (fun u ↦ F (x + u) - F x - T u) =o[𝓝 0] fun u ↦ u :=
    hasFDerivAt_iff_isLittleO_nhds_zero.1 hF.hasFDerivAt
  have h2 := hasFDerivAt_iff_isLittleO_nhds_zero.1 hgF.hasFDerivAt
  have hc1 : Tendsto (fun u ↦ F x + T u) (𝓝 0) (𝓝 (F x)) := by
    have : ContinuousAt (fun u ↦ F x + T u) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have hc2 : Tendsto (fun u ↦ F (x + u)) (𝓝 0) (𝓝 (F x)) := by
    have : ContinuousAt (fun u ↦ F (x + u)) 0 :=
      ContinuousAt.comp (f := fun u ↦ x + u) (by simpa using hF.continuousAt) (by fun_prop)
    simpa [ContinuousAt] using this
  have h3 : (fun u ↦ g (F x + T u) - g (F (x + u))) =o[𝓝 0] fun u ↦ u := by
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound K ?_) h1
    filter_upwards [hc1.eventually hV, hc2.eventually hV] with u hu1 hu2
    refine (hg.norm_sub_le hu1 hu2).trans_eq ?_
    rw [← norm_neg (F x + T u - F (x + u))]
    congr 2
    abel
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (h3.add h2).congr_left fun u ↦ ?_
  simp only [Function.comp_apply, map_zero, add_zero, zero_add]
  abel

/-- **The chain rule for generalized Jacobians**, sharper than the corollary to
[Clarke, Theorem 2.6.6][Clarke]: the Jacobian of `g ∘ F` lies in the convex hull of the products
`B ∘ A`. Clarke states it for the images of a vector `v`; that form follows by evaluation. -/
theorem clarkeJacobian_comp_subset {g : G → G'} {V : Set G} {L : ℝ≥0} (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) (hV : V ∈ 𝓝 (F x)) (hg : LipschitzOnWith L g V) :
    clarkeJacobian (g ∘ F) x ⊆ convexHull ℝ
      (image2 (fun B A ↦ B.comp A) (clarkeJacobian g (F x)) (clarkeJacobian F x)) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have : ProperSpace (E →L[ℝ] G) := FiniteDimensional.proper_real _
  have : ProperSpace (G →L[ℝ] G') := FiniteDimensional.proper_real _
  have hFc : ContinuousAt F x := hF.continuousOn.continuousAt hU
  have hUV : U ∩ F ⁻¹' V ∈ 𝓝 x := inter_mem hU (hFc hV)
  have hgF : LipschitzOnWith (L * K) (g ∘ F) (U ∩ F ⁻¹' V) :=
    hg.comp (hF.mono inter_subset_left) fun y hy ↦ hy.2
  let N : Set E := interior U ∩ {y | ¬DifferentiableAt ℝ F y}
  have hN : (Measure.addHaar : Measure E) N = 0 :=
    measure_interior_inter_setOf_not_differentiableAt hF
  rw [clarkeJacobian_eq_convexHull_jacobianLimits hUV hgF hN]
  refine convexHull_mono ?_
  rintro D ⟨xs, hx, hd, hD⟩
  have hgood : ∀ᶠ k in atTop, U ∈ 𝓝 (xs k) ∧ V ∈ 𝓝 (F (xs k)) :=
    (hx.eventually (eventually_mem_nhds_iff.2 hU)).and
      ((hFc.tendsto.comp hx).eventually (eventually_mem_nhds_iff.2 hV))
  obtain ⟨m, hm⟩ := eventually_atTop.1 hgood
  have hFd : ∀ k, DifferentiableAt ℝ F (xs (k + m)) := fun k ↦ by
    by_contra h
    exact (hd (k + m)).1 ⟨mem_interior_iff_mem_nhds.2 (hm _ (Nat.le_add_left m k)).1, h⟩
  choose B hB hBe using fun k ↦ exists_mem_clarkeJacobian_fderiv_comp_eq
    (hm _ (Nat.le_add_left m k)).2 hg (hFd k) (hd (k + m)).2
  have hxm : Tendsto (fun k ↦ xs (k + m)) atTop (𝓝 x) := hx.comp (tendsto_add_atTop_nat m)
  obtain ⟨⟨B₀, A₀⟩, -, φ, hφ, hlim⟩ :=
    ((isCompact_closedBall (0 : G →L[ℝ] G') L).prod
      (isCompact_closedBall (0 : E →L[ℝ] G) K)).tendsto_subseq
      (x := fun k ↦ (B k, fderiv ℝ F (xs (k + m)))) fun k ↦
        ⟨mem_closedBall_zero_iff.2
          (norm_le_of_mem_clarkeJacobian (hm _ (Nat.le_add_left m k)).2 hg (hB k)),
        mem_closedBall_zero_iff.2
          (norm_fderiv_le_of_lipschitzOn ℝ (hm _ (Nat.le_add_left m k)).1 hF)⟩
  rw [nhds_prod_eq] at hlim
  have hB₀ := (tendsto_fst.comp hlim)
  have hA₀ := (tendsto_snd.comp hlim)
  have hxφ := hxm.comp hφ.tendsto_atTop
  refine ⟨B₀, mem_clarkeJacobian_of_tendsto hV hg (hFc.tendsto.comp hxφ) hB₀
    (Eventually.of_forall fun k ↦ hB _), A₀, mem_clarkeJacobian_of_tendsto hU hF hxφ hA₀
    (Eventually.of_forall fun k ↦ fderiv_mem_clarkeJacobian (hFd _)), ?_⟩
  refine tendsto_nhds_unique ?_ ((hD.comp (tendsto_add_atTop_nat m)).comp hφ.tendsto_atTop)
  have h := ((ContinuousLinearMap.compL ℝ E G G').isBoundedBilinearMap.continuous.tendsto
    (B₀, A₀)).comp (hB₀.prodMk_nhds hA₀)
  refine h.congr fun k ↦ ?_
  exact (hBe (φ k)).symm

/-- **The chain rule for a strictly differentiable outer map**, sharper than the corollary to
[Clarke, Theorem 2.6.6][Clarke]: `clarkeJacobian (g ∘ F) x = {g' ∘ A | A ∈ clarkeJacobian F x}`,
with equality and without the convex hull. The case of equality in the book is about images of
vectors, for `g` of class `C¹`. -/
theorem clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer {g : G → G'} {g' : G →L[ℝ] G'}
    (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) (hg : HasStrictFDerivAt g g' (F x)) :
    clarkeJacobian (g ∘ F) x = (fun A ↦ g'.comp A) '' clarkeJacobian F x := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let R : (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G') := ContinuousLinearMap.compL ℝ E G G' g'
  obtain ⟨L, V, hV, hL⟩ := hg.exists_lipschitzOnWith
  refine Subset.antisymm ?_ ?_
  · refine (clarkeJacobian_comp_subset hU hF hV hL).trans ?_
    rw [clarkeJacobian_eq_singleton_of_hasStrictFDerivAt hg, image2_singleton_left]
    exact ((convex_clarkeJacobian F x).linear_image R.toLinearMap).convexHull_eq.subset
  have hFc : ContinuousAt F x := hF.continuousOn.continuousAt hU
  have hUV : U ∩ F ⁻¹' V ∈ 𝓝 x := inter_mem hU (hFc hV)
  have hgF : LipschitzOnWith (L * K) (g ∘ F) (U ∩ F ⁻¹' V) :=
    hL.comp (hF.mono inter_subset_left) fun y hy ↦ hy.2
  let N : Set E := interior (U ∩ F ⁻¹' V) ∩ {y | ¬DifferentiableAt ℝ (g ∘ F) y}
  have hN : (Measure.addHaar : Measure E) N = 0 :=
    measure_interior_inter_setOf_not_differentiableAt hgF
  rw [clarkeJacobian_eq_convexHull_jacobianLimits hU hF hN]
  refine (R.toLinearMap.image_convexHull _).subset.trans (convexHull_min ?_
    (convex_clarkeJacobian _ x))
  rintro _ ⟨A, ⟨xs, hx, hd, hA⟩, rfl⟩
  have hB : ∀ᶠ k in atTop, ∃ B ∈ clarkeJacobian g (F (xs k)),
      fderiv ℝ (g ∘ F) (xs k) = B.comp (fderiv ℝ F (xs k)) := by
    filter_upwards [hx.eventually (interior_mem_nhds.2 hUV),
      (hFc.tendsto.comp hx).eventually (eventually_mem_nhds_iff.2 hV)] with k hk hkV
    refine exists_mem_clarkeJacobian_fderiv_comp_eq hkV hL (hd k).2 ?_
    by_contra h
    exact (hd k).1 ⟨hk, h⟩
  obtain ⟨B, hB'⟩ := hB.choice
  have hBlim : Tendsto B atTop (𝓝 g') := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have h := (upperHemicontinuousAt_clarkeJacobian hV hL).forall_isOpen (ball g' ε) isOpen_ball
      (by simp [clarkeJacobian_eq_singleton_of_hasStrictFDerivAt hg, hε])
    filter_upwards [(hFc.tendsto.comp hx).eventually h, hB'] with k hk hk'
    exact hk hk'.1
  refine mem_clarkeJacobian_of_tendsto hUV hgF hx ?_ (As := fun k ↦ (B k).comp (fderiv ℝ F (xs k)))
    ?_
  · exact ((ContinuousLinearMap.compL ℝ E G G').isBoundedBilinearMap.continuous.tendsto
      (g', A)).comp (hBlim.prodMk_nhds hA)
  · filter_upwards [hB', hx.eventually (interior_mem_nhds.2 hUV)] with k hk hkU
    rw [← hk.2]
    refine fderiv_mem_clarkeJacobian ?_
    by_contra h
    exact (hd k).1 ⟨hkU, h⟩

/-- The chain rule for a strictly differentiable inner map: the convex hull is not needed.
Equality fails in general, for example for the inner map `0`. -/
theorem clarkeJacobian_comp_subset_of_hasStrictFDerivAt_inner {g : G → G'} {V : Set G}
    {F' : E →L[ℝ] G} (hF : HasStrictFDerivAt F F' x) (hV : V ∈ 𝓝 (F x))
    (hg : LipschitzOnWith K g V) :
    clarkeJacobian (g ∘ F) x ⊆ (fun B ↦ B.comp F') '' clarkeJacobian g (F x) := by
  obtain ⟨L, U, hU, hL⟩ := hF.exists_lipschitzOnWith
  refine (clarkeJacobian_comp_subset hU hL hV hg).trans ?_
  rw [clarkeJacobian_eq_singleton_of_hasStrictFDerivAt hF, image2_singleton_right]
  exact (((convex_clarkeJacobian g (F x)).linear_image
    ((ContinuousLinearMap.compL ℝ E G G').flip F').toLinearMap).convexHull_eq).subset

/-- **The chain rule for an inner map with surjective derivative**, with equality: if `F` is
strictly differentiable at `x` and `F'` is surjective, then `clarkeJacobian (g ∘ F) x` consists of
the maps `B ∘ F'` with `B ∈ clarkeJacobian g (F x)`. Examples are projections. For real-valued `g`
on Banach spaces see `ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_of_surjective`. -/
theorem clarkeJacobian_comp_eq_of_surjective {g : G → G'} {V : Set G} {F' : E →L[ℝ] G}
    (hF : HasStrictFDerivAt F F' x) (hF' : Function.Surjective F') (hV : V ∈ 𝓝 (F x))
    (hg : LipschitzOnWith K g V) :
    clarkeJacobian (g ∘ F) x = (fun B ↦ B.comp F') '' clarkeJacobian g (F x) := by
  refine (clarkeJacobian_comp_subset_of_hasStrictFDerivAt_inner hF hV hg).antisymm ?_
  -- a local right inverse of `F`
  obtain ⟨s, hs⟩ := F'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hF')
  have hΦ : HasStrictFDerivAt (fun u ↦ F (x + s u))
      ((ContinuousLinearEquiv.refl ℝ G : G ≃L[ℝ] G) : G →L[ℝ] G) 0 := by
    have h1 : HasStrictFDerivAt (fun u ↦ x + s u) s 0 := s.hasStrictFDerivAt.const_add x
    have h2 : HasStrictFDerivAt F F' (x + s 0) := by simpa using hF
    have h := h2.comp (0 : G) h1
    rw [hs] at h
    exact h
  have h0 : F (x + s 0) = F x := by simp
  let σ : G → E := fun w ↦ x + s (hΦ.localInverse _ _ _ w)
  have hσx : σ (F x) = x := by
    have h := hΦ.localInverse_apply_image
    simp only [h0] at h
    simp [σ, h]
  have hσ : HasStrictFDerivAt σ s (F x) := by
    have h := s.hasStrictFDerivAt.comp _ hΦ.to_localInverse
    simp only [h0] at h
    exact (h.const_add x)
  have hσF : ∀ᶠ w in 𝓝 (F x), F (σ w) = w := by
    have h := hΦ.eventually_right_inverse
    rwa [h0] at h
  obtain ⟨L, U, hU, hL⟩ := hF.exists_lipschitzOnWith
  have hUV : U ∩ F ⁻¹' V ∈ 𝓝 x := inter_mem hU (hF.continuousAt hV)
  have hgF : LipschitzOnWith (K * L) (g ∘ F) (U ∩ F ⁻¹' V) :=
    hg.comp (hL.mono inter_subset_left) fun y hy ↦ hy.2
  rintro _ ⟨B, hB, rfl⟩
  have hB' : B ∈ clarkeJacobian ((g ∘ F) ∘ σ) (F x) :=
    (clarkeJacobian_congr (F₁ := (g ∘ F) ∘ σ) (hσF.mono fun w hw ↦ congrArg g hw)).superset hB
  obtain ⟨C, hC, rfl⟩ := clarkeJacobian_comp_subset_of_hasStrictFDerivAt_inner hσ
    (by rwa [hσx]) hgF hB'
  rw [hσx] at hC
  obtain ⟨B', -, rfl⟩ := clarkeJacobian_comp_subset_of_hasStrictFDerivAt_inner hF hV hg hC
  have h : ((B'.comp F').comp s).comp F' = B'.comp F' := by
    rw [ContinuousLinearMap.comp_assoc B', hs, ContinuousLinearMap.comp_id]
  change ((B'.comp F').comp s).comp F' ∈ _
  rw [h]
  exact hC

/-- **For real-valued functions the generalized Jacobian is the generalized gradient**, part of
[Clarke, Proposition 2.6.2 (e)][Clarke], here in finite-dimensional normed spaces. -/
theorem clarkeSubdifferentialDual_eq_clarkeJacobian {f : E → ℝ} (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) : clarkeSubdifferentialDual f x = clarkeJacobian f x := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  refine Subset.antisymm (fun ξ hξ ↦ ?_) (convexHull_min ?_ (convex_clarkeSubdifferentialDual f x))
  · by_contra hne
    obtain ⟨Λ, u, hu, huξ⟩ := geometric_hahn_banach_closed_point (convex_clarkeJacobian f x)
      (isCompact_clarkeJacobian hU hf).isClosed hne
    -- a functional on the dual is the evaluation at a vector
    obtain ⟨v, hv⟩ : ∃ v : E, ∀ η : StrongDual ℝ E, Λ η = η v := by
      obtain ⟨n, e, w, hw⟩ := exists_forall_apply_eq_sum Λ
      refine ⟨∑ i, w i 1 • e i, fun η ↦ ?_⟩
      rw [hw, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := (w i).map_smul (η (e i)) 1
      rw [smul_eq_mul, mul_one] at h
      rw [h, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have h := eventually_fderiv_mem_of_jacobianLimits_subset hU hf (S := ∅)
      (isOpen_lt Λ.continuous continuous_const : IsOpen {η | Λ η < u})
      fun η hη ↦ hu η (subset_convexHull ℝ _ hη)
    have h2 := clarkeDeriv_le_of_eventually_fderiv_le (μ := Measure.addHaar) (v := v) (c := u) hU hf
      measure_empty (h.mono fun y hy hyS hyd ↦ by
        have h3 : Λ (fderiv ℝ f y) < u := hy hyS hyd
        rw [hv] at h3
        exact h3.le)
    rw [hv] at huξ
    exact not_le.2 huξ (EReal.coe_le_coe_iff.1 ((hξ v).trans h2))
  · rintro ξ ⟨xs, hx, hd, hξ⟩
    exact mem_clarkeSubdifferentialDual_of_tendsto hx
      (fun v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto ξ).comp hξ)
      (Eventually.of_forall fun k ↦
        mem_clarkeSubdifferentialDual_of_hasFDerivAt (hd k).2.hasFDerivAt)

/-- **Scalarization and the chain rule with equality** [Clarke, Theorem 2.6.6][Clarke], corrected:
for `g` strictly differentiable at `F x` the generalized gradient of `g ∘ F` at `x` is
`{g' ∘ A | A ∈ clarkeJacobian F x}`. The book asks for strict differentiability of `g` at `x`; its
proof uses it at `F x`. For a functional `g = w` this describes `∂(w ∘ F)(x)`. -/
theorem clarkeSubdifferentialDual_comp_eq_image_clarkeJacobian {g : G → ℝ} {g' : StrongDual ℝ G}
    (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) (hg : HasStrictFDerivAt g g' (F x)) :
    clarkeSubdifferentialDual (g ∘ F) x = (fun A ↦ g'.comp A) '' clarkeJacobian F x := by
  obtain ⟨L, V, hV, hL⟩ := hg.exists_lipschitzOnWith
  have hFc : ContinuousAt F x := hF.continuousOn.continuousAt hU
  rw [clarkeSubdifferentialDual_eq_clarkeJacobian (inter_mem hU (hFc hV))
    (hL.comp (hF.mono inter_subset_left) fun y hy ↦ hy.2),
    clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer hU hF hg]

/-- **Clarke's chain rule for a real-valued outer function** [Clarke, Theorem 2.6.6][Clarke]: the
generalized gradient of `g ∘ F` lies in the convex hull of the products `ζ ∘ A` with `ζ ∈ ∂g(F x)`
and `A ∈ clarkeJacobian F x`. -/
theorem clarkeSubdifferentialDual_comp_subset_convexHull {g : G → ℝ} {V : Set G} {L : ℝ≥0}
    (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) (hV : V ∈ 𝓝 (F x)) (hg : LipschitzOnWith L g V) :
    clarkeSubdifferentialDual (g ∘ F) x ⊆ convexHull ℝ
      (image2 (fun ζ A ↦ ζ.comp A) (clarkeSubdifferentialDual g (F x)) (clarkeJacobian F x)) := by
  have hFc : ContinuousAt F x := hF.continuousOn.continuousAt hU
  rw [clarkeSubdifferentialDual_eq_clarkeJacobian (inter_mem hU (hFc hV))
    (hg.comp (hF.mono inter_subset_left) fun y hy ↦ hy.2),
    clarkeSubdifferentialDual_eq_clarkeJacobian hV hg]
  exact clarkeJacobian_comp_subset hU hF hV hg

/-! ### Sums and products -/

/-- A strictly differentiable summand shifts the generalized Jacobian by its derivative. -/
theorem clarkeJacobian_add_eq_of_hasStrictFDerivAt {ψ : E → G} {ψ' : E →L[ℝ] G} (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) (hψ : HasStrictFDerivAt ψ ψ' x) :
    clarkeJacobian (F + ψ) x = (fun A ↦ A + ψ') '' clarkeJacobian F x := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have key : ∀ {F : E → G} {U : Set E} {K : ℝ≥0} {ψ : E → G} {ψ' : E →L[ℝ] G}, U ∈ 𝓝 x →
      LipschitzOnWith K F U → HasStrictFDerivAt ψ ψ' x →
      ∀ A ∈ clarkeJacobian F x, A + ψ' ∈ clarkeJacobian (F + ψ) x := by
    intro F U K ψ ψ' hU hF hψ A hA
    obtain ⟨L, V, hV, hL⟩ := hψ.exists_lipschitzOnWith
    have hN : (Measure.addHaar : Measure E) (interior V ∩ {y | ¬DifferentiableAt ℝ ψ y}) = 0 :=
      measure_interior_inter_setOf_not_differentiableAt hL
    rw [clarkeJacobian_eq_convexHull_jacobianLimits hU hF hN] at hA
    have hconv : Convex ℝ ((fun A ↦ A + ψ') ⁻¹' clarkeJacobian (F + ψ) x) :=
      (convex_clarkeJacobian _ x).translate_preimage_left ψ'
    refine convexHull_min ?_ hconv hA
    rintro B ⟨xs, hx, hd, hB⟩
    have hψd : ∀ᶠ k in atTop, DifferentiableAt ℝ ψ (xs k) := by
      filter_upwards [hx.eventually (interior_mem_nhds.2 hV)] with k hk
      by_contra h
      exact (hd k).1 ⟨hk, h⟩
    have hlim := tendsto_fderiv_of_hasStrictFDerivAt hψ hx hψd
    refine mem_clarkeJacobian_of_tendsto (inter_mem hU hV)
      ((hF.mono inter_subset_left).add (hL.mono inter_subset_right)) hx (hB.add hlim) ?_
    filter_upwards [hψd] with k hk
    rw [← fderiv_add (hd k).2 hk]
    exact fderiv_mem_clarkeJacobian ((hd k).2.add hk)
  refine Subset.antisymm (fun A hA ↦ ?_) (image_subset_iff.2 fun A hA ↦ key hU hF hψ A hA)
  obtain ⟨L, V, hV, hL⟩ := hψ.exists_lipschitzOnWith
  have h := key (inter_mem hU hV)
    ((hF.mono inter_subset_left).add (hL.mono inter_subset_right)) hψ.neg A hA
  have h2 : F + ψ + -ψ = F := add_neg_cancel_right F ψ
  change A + -ψ' ∈ clarkeJacobian (F + ψ + -ψ) x at h
  rw [h2] at h
  exact ⟨_, h, by simp⟩

/-- The generalized Jacobian of `y ↦ (F y, F₂ y)` lies in the product of the two Jacobians, a
variant of [Clarke, Proposition 2.6.2 (e)][Clarke]. The inclusion can be strict
(`ConvexAnalysis.clarkeJacobian_abs_prodMk_abs_ssubset`). -/
theorem clarkeJacobian_prodMk_subset {F₂ : E → G'} {U₂ : Set E} {K₂ : ℝ≥0} (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) (hU₂ : U₂ ∈ 𝓝 x) (hF₂ : LipschitzOnWith K₂ F₂ U₂) :
    clarkeJacobian (fun y ↦ (F y, F₂ y)) x ⊆
      image2 ContinuousLinearMap.prod (clarkeJacobian F x) (clarkeJacobian F₂ x) := by
  intro A hA
  have hP := (hF.mono inter_subset_left).prodMk (hF₂.mono (inter_subset_right (s := U)))
  refine ⟨(ContinuousLinearMap.fst ℝ G G').comp A, ?_, (ContinuousLinearMap.snd ℝ G G').comp A, ?_,
    by ext <;> rfl⟩
  · exact (clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer (inter_mem hU hU₂) hP
      (ContinuousLinearMap.fst ℝ G G').hasStrictFDerivAt).superset ⟨A, hA, rfl⟩
  · exact (clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer (inter_mem hU hU₂) hP
      (ContinuousLinearMap.snd ℝ G G').hasStrictFDerivAt).superset ⟨A, hA, rfl⟩

/-- If one component is strictly differentiable, the generalized Jacobian of a pair is the
product. -/
theorem clarkeJacobian_prodMk_eq_of_hasStrictFDerivAt {ψ : E → G'} {ψ' : E →L[ℝ] G'}
    (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) (hψ : HasStrictFDerivAt ψ ψ' x) :
    clarkeJacobian (fun y ↦ (ψ y, F y)) x = (fun A ↦ ψ'.prod A) '' clarkeJacobian F x := by
  have h1 : (fun y ↦ (ψ y, F y)) =
      (ContinuousLinearMap.inr ℝ G' G) ∘ F + (ContinuousLinearMap.inl ℝ G' G) ∘ ψ := by
    ext y <;> simp
  have h2 : HasStrictFDerivAt ((ContinuousLinearMap.inl ℝ G' G) ∘ ψ)
      ((ContinuousLinearMap.inl ℝ G' G).comp ψ') x :=
    (ContinuousLinearMap.inl ℝ G' G).hasStrictFDerivAt.comp x hψ
  rw [h1, clarkeJacobian_add_eq_of_hasStrictFDerivAt hU
    ((ContinuousLinearMap.inr ℝ G' G).lipschitzWith.comp_lipschitzOnWith hF) h2,
    clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer hU hF
      (ContinuousLinearMap.inr ℝ G' G).hasStrictFDerivAt, image_image]
  refine image_congr fun A _ ↦ ?_
  ext <;> simp

/-- The mirror image of `ConvexAnalysis.clarkeJacobian_prodMk_eq_of_hasStrictFDerivAt`, with the
strictly differentiable component in second place. -/
theorem clarkeJacobian_prodMk_eq_of_hasStrictFDerivAt_right {ψ : E → G'} {ψ' : E →L[ℝ] G'}
    (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) (hψ : HasStrictFDerivAt ψ ψ' x) :
    clarkeJacobian (fun y ↦ (F y, ψ y)) x = (fun A ↦ A.prod ψ') '' clarkeJacobian F x := by
  have h := clarkeJacobian_comp_continuousLinearEquiv_left (ContinuousLinearEquiv.prodComm ℝ G' G)
    (fun y ↦ (ψ y, F y)) x
  rw [clarkeJacobian_prodMk_eq_of_hasStrictFDerivAt hU hF hψ, image_image] at h
  exact h

/-- **The sum rule**: the generalized Jacobian of a sum lies in the sum of the Jacobians. -/
theorem clarkeJacobian_add_subset {F₂ : E → G} {U₂ : Set E} {K₂ : ℝ≥0} (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) (hU₂ : U₂ ∈ 𝓝 x) (hF₂ : LipschitzOnWith K₂ F₂ U₂) :
    clarkeJacobian (F + F₂) x ⊆ clarkeJacobian F x + clarkeJacobian F₂ x := by
  have hP := (hF.mono inter_subset_left).prodMk (hF₂.mono (inter_subset_right (s := U)))
  have h := clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer (inter_mem hU hU₂) hP
    (ContinuousLinearMap.fst ℝ G G + ContinuousLinearMap.snd ℝ G G).hasStrictFDerivAt
  intro A hA
  obtain ⟨B, hB, rfl⟩ := h.subset hA
  obtain ⟨B₁, hB₁, B₂, hB₂, rfl⟩ := clarkeJacobian_prodMk_subset hU hF hU₂ hF₂ hB
  exact ⟨B₁, hB₁, B₂, hB₂, by ext; simp⟩

/-- The generalized Jacobian of a difference lies in the difference of the Jacobians. -/
theorem clarkeJacobian_sub_subset {F₂ : E → G} {U₂ : Set E} {K₂ : ℝ≥0} (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) (hU₂ : U₂ ∈ 𝓝 x) (hF₂ : LipschitzOnWith K₂ F₂ U₂) :
    clarkeJacobian (F - F₂) x ⊆ clarkeJacobian F x - clarkeJacobian F₂ x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← clarkeJacobian_neg]
  exact clarkeJacobian_add_subset hU hF hU₂ hF₂.neg

/-- **The sum rule for finite sums.** -/
theorem clarkeJacobian_sum_subset {ι : Type*} {s : Finset ι} {F : ι → E → G}
    (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U) :
    clarkeJacobian (∑ i ∈ s, F i) x ⊆ ∑ i ∈ s, clarkeJacobian (F i) x := by
  classical
  suffices H : (∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (∑ i ∈ s, F i) U) ∧
      clarkeJacobian (∑ i ∈ s, F i) x ⊆ ∑ i ∈ s, clarkeJacobian (F i) x from H.2
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨0, univ, univ_mem, (LipschitzWith.const (0 : G)).lipschitzOnWith⟩,
      (clarkeJacobian_const (0 : G) x).subset⟩
  | insert i s hi ih =>
    obtain ⟨⟨L, V, hV, hL⟩, h⟩ := ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    obtain ⟨K, U, hU, hK⟩ := hF i (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨⟨K + L, U ∩ V, inter_mem hU hV,
      (hK.mono inter_subset_left).add (hL.mono inter_subset_right)⟩,
      (clarkeJacobian_add_subset hU hK hV hL).trans (add_subset_add_left h)⟩

/-- The generalized Jacobian of `c • F` is `c` times that of `F`, for every real `c`. For `c ≠ 0`
no hypothesis on `F` is needed (`ConvexAnalysis.clarkeJacobian_const_smul_of_ne_zero`). -/
theorem clarkeJacobian_const_smul (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U) (c : ℝ) :
    clarkeJacobian (c • F) x = c • clarkeJacobian F x :=
  (clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer hU hF
    (c • ContinuousLinearMap.id ℝ G).hasStrictFDerivAt).trans (image_congr fun A _ ↦ by ext; simp)

/-- The components of an element of the generalized Jacobian lie in the generalized Jacobians of
the components, a variant of [Clarke, Proposition 2.6.2 (e)][Clarke], for components with
values in normed spaces. -/
theorem proj_comp_mem_clarkeJacobian {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, FiniteDimensional ℝ (Y i)]
    {F : E → ∀ i, Y i} {A : E →L[ℝ] ∀ i, Y i} (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    (hA : A ∈ clarkeJacobian F x) (i : ι) :
    (ContinuousLinearMap.proj i).comp A ∈ clarkeJacobian (fun y ↦ F y i) x :=
  (clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer hU hF
    (ContinuousLinearMap.proj (R := ℝ) (φ := Y) i).hasStrictFDerivAt).superset ⟨A, hA, rfl⟩

/-- **Rows** [Clarke, Proposition 2.6.2 (e)][Clarke]: the rows of an element of the
generalized Jacobian are generalized gradients of the components. -/
theorem proj_comp_mem_clarkeSubdifferentialDual {ι : Type*} [Fintype ι]
    {F : E → EuclideanSpace ℝ ι} {A : E →L[ℝ] EuclideanSpace ℝ ι} (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) (hA : A ∈ clarkeJacobian F x) (i : ι) :
    (EuclideanSpace.proj i).comp A ∈ clarkeSubdifferentialDual (fun y ↦ F y i) x := by
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) := EuclideanSpace.proj i
  have h : clarkeSubdifferentialDual (L ∘ F) x = _ :=
    clarkeSubdifferentialDual_comp_eq_image_clarkeJacobian hU hF L.hasStrictFDerivAt
  exact h.superset ⟨A, hA, rfl⟩

/-! ### The mean value theorem -/

/-- **The mean value theorem** [Clarke, Proposition 2.6.5][Clarke]: `F y - F x = A (y - x)` for
some `A` in the convex hull of the generalized Jacobians at the points of the segment `[x, y]`. It
suffices that `F` is Lipschitz near each of these points. -/
theorem exists_mem_convexHull_clarkeJacobian_sub_eq {x y : E}
    (hF : ∀ z ∈ segment ℝ x y, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K F U) :
    ∃ A ∈ convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian F z), F y - F x = A (y - x) := by
  have hseg : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  let R : (E →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G (y - x)
  by_contra hne
  have hD : F y - F x ∉ R '' convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian F z) :=
    fun ⟨A, hA, h⟩ ↦ hne ⟨A, hA, h.symm⟩
  obtain ⟨w, u, hu, huD⟩ := geometric_hahn_banach_closed_point
    ((convex_convexHull ℝ _).linear_image R.toLinearMap)
    ((isCompact_convexHull (isCompact_biUnion_clarkeJacobian hseg hF)).image
      R.continuous).isClosed hD
  obtain ⟨z, hz, ξ, hξ, h⟩ := exists_mem_clarkeSubdifferentialDual_sub_eq (f := w ∘ F)
    fun z hz ↦ by
      obtain ⟨K, U, hU, hK⟩ := hF z hz
      exact ⟨_, U, hU, w.lipschitzWith.comp_lipschitzOnWith hK⟩
  have hz' := openSegment_subset_segment ℝ x y hz
  obtain ⟨K, U, hU, hK⟩ := hF z hz'
  rw [clarkeSubdifferentialDual_comp_eq_image_clarkeJacobian hU hK w.hasStrictFDerivAt] at hξ
  obtain ⟨A, hA, rfl⟩ := hξ
  have h1 := hu _ ⟨A, subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨z, hz', hA⟩), rfl⟩
  have h2 : w (F y - F x) = w (A (y - x)) := by
    rw [map_sub]
    exact h
  rw [h2] at huD
  exact lt_asymm huD h1

/-- **The mean value inequality**: a bound `C` for the norms of the generalized Jacobians along a
segment is a Lipschitz bound for its end points. -/
theorem norm_sub_le_of_forall_mem_clarkeJacobian {x y : E} {C : ℝ}
    (hF : ∀ z ∈ segment ℝ x y, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K F U)
    (hC : ∀ z ∈ segment ℝ x y, ∀ A ∈ clarkeJacobian F z, ‖A‖ ≤ C) :
    ‖F y - F x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨A, hA, h⟩ := exists_mem_convexHull_clarkeJacobian_sub_eq hF
  rw [h]
  refine A.le_of_opNorm_le (mem_closedBall_zero_iff.1
    (convexHull_min ?_ (convex_closedBall _ _) hA)) _
  exact iUnion₂_subset fun z hz B hB ↦ mem_closedBall_zero_iff.2 (hC z hz B hB)

/-- **The converse for strict differentiability**: if the generalized Jacobian of a map that is
Lipschitz near `x` has no element but `F'`, then `F` is strictly differentiable at `x` with the
derivative `F'`. See `ConvexAnalysis.clarkeJacobian_eq_singleton_of_hasStrictFDerivAt`. -/
theorem hasStrictFDerivAt_of_clarkeJacobian_subset_singleton {F' : E →L[ℝ] G} (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) (h : clarkeJacobian F x ⊆ {F'}) : HasStrictFDerivAt F F' x := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 := (upperHemicontinuousAt_clarkeJacobian hU hF).forall_isOpen (ball F' ε) isOpen_ball
    (h.trans (singleton_subset_iff.2 (mem_ball_self hε)))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h1)
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hr) (ball_mem_nhds x hr)] with p hp
  have hseg : segment ℝ p.2 p.1 ⊆ ball x r := (convex_ball x r).segment_subset hp.2 hp.1
  obtain ⟨A, hA, hAe⟩ := exists_mem_convexHull_clarkeJacobian_sub_eq (F := F) fun w hw ↦
    ⟨K, ball x r, isOpen_ball.mem_nhds (hseg hw), hF.mono fun y hy ↦ (hrU hy).1⟩
  have hA' : A ∈ ball F' ε := convexHull_min (iUnion₂_subset fun w hw ↦ (hrU (hseg hw)).2)
    (convex_ball F' ε) hA
  rw [hAe, ← sub_apply]
  exact (A - F').le_of_opNorm_le (by rw [← dist_eq_norm]; exact (mem_ball.1 hA').le) _

/-- **The generalized Jacobian of a product map** `(y, z) ↦ (F y, F₂ z)` is the product of the two
Jacobians. For two maps of the same variable, `y ↦ (F y, F₂ y)`, only the inclusion of
`ConvexAnalysis.clarkeJacobian_prodMk_subset` holds. -/
theorem clarkeJacobian_prodMap {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] {F₂ : E₂ → G'} {y : E₂} {U₂ : Set E₂} {K₂ : ℝ≥0} (hU : U ∈ 𝓝 x)
    (hF : LipschitzOnWith K F U) (hU₂ : U₂ ∈ 𝓝 y) (hF₂ : LipschitzOnWith K₂ F₂ U₂) :
    clarkeJacobian (Prod.map F F₂) (x, y) =
      image2 ContinuousLinearMap.prodMap (clarkeJacobian F x) (clarkeJacobian F₂ y) := by
  have h1 : (Prod.fst : E × E₂ → E) ⁻¹' U ∈ 𝓝 (x, y) := continuousAt_fst.preimage_mem_nhds hU
  have h2 : (Prod.snd : E × E₂ → E₂) ⁻¹' U₂ ∈ 𝓝 (x, y) := continuousAt_snd.preimage_mem_nhds hU₂
  refine Subset.antisymm (fun A hA ↦ ?_) ?_
  · obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := clarkeJacobian_prodMk_subset h1
      (hF.comp LipschitzWith.prod_fst.lipschitzOnWith fun _ h ↦ h) h2
      (hF₂.comp LipschitzWith.prod_snd.lipschitzOnWith fun _ h ↦ h) hA
    obtain ⟨B₁, hB₁, rfl⟩ := clarkeJacobian_comp_subset_of_hasStrictFDerivAt_inner
      (F := Prod.fst) (x := (x, y)) hasStrictFDerivAt_fst hU hF hA₁
    obtain ⟨B₂, hB₂, rfl⟩ := clarkeJacobian_comp_subset_of_hasStrictFDerivAt_inner
      (F := Prod.snd) (x := (x, y)) hasStrictFDerivAt_snd hU₂ hF₂ hA₂
    exact ⟨B₁, hB₁, B₂, hB₂, rfl⟩
  · let L := ContinuousLinearMap.prodMapL ℝ E G E₂ G'
    rw [← image_prod, clarkeJacobian, clarkeJacobian, ← convexHull_prod]
    refine (L.toLinearMap.image_convexHull _).subset.trans
      (convexHull_min ?_ (convex_clarkeJacobian _ _))
    rintro _ ⟨⟨A, B⟩, ⟨⟨xs, hx, hd, hA⟩, ys, hy, hd', hB⟩, rfl⟩
    refine jacobianLimits_subset_clarkeJacobian _ _ ∅ ⟨fun k ↦ (xs k, ys k), hx.prodMk_nhds hy,
      fun k ↦ ⟨notMem_empty _, ?_⟩, ?_⟩
    · exact (HasFDerivAt.prodMap (xs k, ys k) (hd k).2.hasFDerivAt
        (hd' k).2.hasFDerivAt).differentiableAt
    · refine ((L.continuous.tendsto (A, B)).comp (hA.prodMk_nhds hB)).congr fun k ↦ ?_
      exact (HasFDerivAt.prodMap (xs k, ys k) (hd k).2.hasFDerivAt
        (hd' k).2.hasFDerivAt).fderiv.symm

end FiniteDimensional

/-! ### Examples -/

/-- The limits of derivatives of `t ↦ |t|` at `0` are `1` and `-1`. -/
theorem jacobianLimits_abs : jacobianLimits (fun t : ℝ ↦ |t|) 0 ∅ =
    {ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ} := by
  have hpos : ∀ t : ℝ, 0 < t → HasFDerivAt (fun t : ℝ ↦ |t|) (ContinuousLinearMap.id ℝ ℝ) t :=
    fun t ht ↦ (hasFDerivAt_id t).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs ↦ abs_of_pos hs)
  have hneg : ∀ t : ℝ, t < 0 → HasFDerivAt (fun t : ℝ ↦ |t|) (-ContinuousLinearMap.id ℝ ℝ) t :=
    fun t ht ↦ (hasFDerivAt_id t).neg.congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs ↦ abs_of_neg hs)
  refine Subset.antisymm (fun A hA ↦ ?_) (pair_subset ?_ ?_)
  · rw [← ((finite_singleton (-ContinuousLinearMap.id ℝ ℝ)).insert _).isClosed.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨y, -, hyd, -, hyA⟩ := mem_jacobianLimits_iff_forall_exists.1 hA ε hε
    rw [dist_comm] at hyA
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact ⟨_, Or.inr rfl, (hneg y hy).fderiv ▸ hyA⟩
    · exact absurd hyd not_differentiableAt_abs_zero
    · exact ⟨_, Or.inl rfl, (hpos y hy).fderiv ▸ hyA⟩
  · refine mem_jacobianLimits_iff_forall_exists.2 fun ε hε ↦ ⟨ε / 2, notMem_empty _,
      (hpos _ (half_pos hε)).differentiableAt, ?_, ?_⟩
    · rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · rwa [(hpos _ (half_pos hε)).fderiv, dist_self]
  · refine mem_jacobianLimits_iff_forall_exists.2 fun ε hε ↦ ⟨-(ε / 2), notMem_empty _,
      (hneg _ (neg_neg_of_pos (half_pos hε))).differentiableAt, ?_, ?_⟩
    · rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · rwa [(hneg _ (neg_neg_of_pos (half_pos hε))).fderiv, dist_self]

/-- The generalized Jacobian of `t ↦ |t|` at `0` consists of the multiplications by the numbers of
`[-1, 1]`. -/
theorem clarkeJacobian_abs :
    clarkeJacobian (fun t : ℝ ↦ |t|) 0 = {A | |A 1| ≤ 1} := by
  rw [clarkeJacobian, jacobianLimits_abs, convexHull_pair]
  ext A
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rw [mem_ofPred_eq, abs_le]
    change -1 ≤ a * 1 + b * -1 ∧ a * 1 + b * -1 ≤ 1
    constructor <;> linarith
  · intro hA
    have hA' : |A 1| ≤ 1 := hA
    obtain ⟨h1, h2⟩ := abs_le.1 hA'
    refine ⟨(1 + A 1) / 2, (1 - A 1) / 2, by linarith, by linarith, by ring, ?_⟩
    ext
    change (1 + A 1) / 2 * 1 + (1 - A 1) / 2 * -1 = A 1
    ring

/-- The generalized Jacobian of `t ↦ (|t|, |t|)` at `0`: both rows are the same number of
`[-1, 1]`. -/
theorem clarkeJacobian_abs_prodMk_abs : clarkeJacobian (fun t : ℝ ↦ (|t|, |t|)) 0 =
    (fun A ↦ A.prod A) '' {A : ℝ →L[ℝ] ℝ | |A 1| ≤ 1} := by
  let D : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  have habs : LipschitzWith 1 fun t : ℝ ↦ |t| := lipschitzWith_one_norm
  have h := clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer (x := (0 : ℝ)) univ_mem
    habs.lipschitzOnWith D.hasStrictFDerivAt
  rw [clarkeJacobian_abs] at h
  exact h

/-- **The generalized Jacobian can be smaller than the product of the Jacobians of the
components**: for `t ↦ (|t|, |t|)` at `0` the pair `(1, -1)` lies in the product and not in the
Jacobian. So the inclusion `ConvexAnalysis.clarkeJacobian_prodMk_subset` can be strict, and a linear
map all of whose components lie in the Jacobians of the components of `F`
(`ConvexAnalysis.proj_comp_mem_clarkeJacobian`) need not lie in the Jacobian of `F`. -/
theorem clarkeJacobian_abs_prodMk_abs_ssubset :
    clarkeJacobian (fun t : ℝ ↦ (|t|, |t|)) 0 ⊂ image2 ContinuousLinearMap.prod
      (clarkeJacobian (fun t : ℝ ↦ |t|) 0) (clarkeJacobian (fun t : ℝ ↦ |t|) 0) := by
  rw [clarkeJacobian_abs_prodMk_abs, clarkeJacobian_abs]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨A, hA, A, hA, rfl⟩
  · obtain ⟨A, -, hA⟩ := h ⟨ContinuousLinearMap.id ℝ ℝ, by simp,
      -ContinuousLinearMap.id ℝ ℝ, by simp, rfl⟩
    have h1 : A 1 = 1 := congrArg Prod.fst (congrArg (fun B : ℝ →L[ℝ] ℝ × ℝ ↦ B 1) hA)
    have h2 : A 1 = -1 := congrArg Prod.snd (congrArg (fun B : ℝ →L[ℝ] ℝ × ℝ ↦ B 1) hA)
    linarith

end ConvexAnalysis
