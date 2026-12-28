/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ClarkeSublevelSet
public import ConvexAnalysis.ConstraintRegularity
public import ConvexAnalysis.LyusternikGraves

/-!
# Tangent and normal cones of level sets, preimages and constraint sets

Let `h` be strictly differentiable at `x` with surjective derivative `h'`. Then Clarke's tangent
cone of `{y | h y = h x}` at `x` is the kernel of `h'` and the normal cone is the range of
`η ↦ η ∘ h'` (the adjoint of `h'` in Hilbert spaces). The same proof gives the cones of a preimage
`h ⁻¹' D`. Sets given by a closed set, Lipschitz inequalities and equations are treated with the
metric regularity of `ConstraintRegularity.lean`.

## Main statements

*Preimages.*
* `ConvexAnalysis.clarkeTangentCone_preimage_of_surjective`,
  `ConvexAnalysis.clarkeRegularSetAt_preimage_iff_of_surjective`,
  `ConvexAnalysis.clarkeNormalConeDual_preimage_of_surjective`,
  `ConvexAnalysis.posTangentConeAt_preimage_of_surjective`: **the cones of `h ⁻¹' D`** in Banach
  spaces for any set `D`; `ConvexAnalysis.clarkeNormalConeDual_preimage_of_finiteDimensional`: maps
  into a finite-dimensional space, where the domain need not be complete;
  `ConvexAnalysis.clarkeNormalCone_preimage_of_surjective`: Hilbert spaces.
* `ConvexAnalysis.mem_clarkeTangentCone_inter_preimage`: **tangent vectors of `C ∩ h ⁻¹' D`** from
  an error bound. For preimages `C` is the whole space; constraint sets have a lemma of their own,
  because their data are only Lipschitz.

*Level sets.*
* `ConvexAnalysis.clarkeTangentCone_levelSet`, `ConvexAnalysis.clarkeRegularSetAt_levelSet`,
  `ConvexAnalysis.clarkeNormalConeDual_levelSet`, `ConvexAnalysis.clarkeNormalCone_levelSet`: **the
  cones of `{y | h y = h x}`**.
* `ConvexAnalysis.clarkeNormalConeDual_equations`: finitely many equations with linearly independent
  derivatives, in any normed space.

*Constraint sets* `{y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}`.
* `ConvexAnalysis.mem_clarkeTangentCone_constraintSet`: tangent vectors for Lipschitz data without
  abnormal multipliers, if `C` is complete near `x`.
* `ConvexAnalysis.exists_of_mem_clarkeNormalConeDual_constraintSet`: **normal vectors are given by
  multipliers**, for Lipschitz inequalities and strictly differentiable equations;
  `ConvexAnalysis.exists_of_mem_clarkeNormalCone_constraintSet` in Hilbert spaces.
* `ConvexAnalysis.clarkeTangentCone_constraintSet_eq`,
  `ConvexAnalysis.mem_clarkeNormalConeDual_constraintSet_of_clarkeRegularAt`: equality for regular
  data.
* `ConvexAnalysis.clarkeNormalConeDual_constraintSet_of_mfcq`: **smooth constraints under the
  Mangasarian–Fromovitz condition**, with regularity and both cones, in any normed space;
  `ConvexAnalysis.MFCQAt.clarkeTangentCone_feasibleSet` for the smooth programs of
  `NonlinearProgramming.lean`.

*An example.*
* `ConvexAnalysis.clarkeNormalConeDual_sphere`, `ConvexAnalysis.clarkeNormalCone_sphere`: a sphere
  is regular, with a hyperplane and a line as cones, although it is not convex
  (`ConvexAnalysis.not_convex_sphere`).

## Implementation notes

*Proof.* If `h' v` is tangent to `D` at `h x`, then for `y ∈ h ⁻¹' D` near `x` and small `t` there
is a point of `D` near `h y + t h' v`, and the solvability estimate moves `y + t v` by `o(t)` into
`h ⁻¹' D`. The estimate has to hold for all `y` near `x`, not only for `y = x`, because Clarke's
cone asks for all base points. The normal cone follows by factorization through `h'`.

*Solvability.* The statements on preimages without `of_surjective` or `of_finiteDimensional` in
their names take the solvability estimate as a hypothesis, and those on normal vectors also a bound
for preimages under `h'`. The estimate comes from the Lyusternik–Graves theorem
(`LyusternikGraves.lean`) or, between finite-dimensional spaces, from surjective generalized
Jacobians (`ConvexAnalysis.exists_eq_and_norm_sub_le_of_surjective` in `LipschitzInverse.lean`).
Since `h` is strictly differentiable in all of them, the generality lies in the spaces: no
completeness is needed where the estimate is known for another reason.

*Normal vectors of constraint sets.* The linearized problem over the tangent cone of `C` is convex
with affine equations, so that `ConvexAnalysis.exists_fritzJohn_dual_of_convexOn` gives the
multipliers by separation in finite dimension. The space need not be complete, but `C` has to be
complete near `x`, because the tangent vectors come from metric regularity.

*Left out.* An inclusion for the normal vectors of constraint sets whose equations are only
Lipschitz; for these only tangent vectors are given. Preimages `h ⁻¹' D` where the derivative is not
surjective: under a condition on hypertangents of `D` they are in `ClarkeHypertangent.lean`, under
one on the limiting normals of `D` ([RW, Theorems 6.14 and 6.31][RW]) they belong to the calculus of
limiting normals. The formulas for Fréchet and limiting normals of a preimage are in
`ClarkeConeGeometry.lean`.

*Other libraries* (statements read, nothing adapted; searched on 2026-12-28). Mathlib has
Lyusternik's theorem on Lagrange multipliers and the implicit function theorem, but not the cones of
a level set, and no open pull request on them. OptimizationDynamics
(`phierhager/OptimizationDynamics`, commit 2cfec3a), `ClarkeEqIneq.lean`: the kernel lies in the
tangent cone and the normal cone in the span of the derivatives, for finitely many equations in
normed spaces, and from them KKT conditions for a Lipschitz objective with equations and Lipschitz
inequalities under a Mangasarian–Fromovitz condition; we found no equality for the cones there. For
PaperLib (`google-deepmind/formal-papers`, commit a83cc06,
`PaperLib/Optimization/VariationalAnalysis`) a text search found no cones of level sets. ReasBook
(`optpku/ReasBook`, branch `v4.30.0` at 27b1884) has the case of linear equations
(`Proposition_3_22.lean`, after Nesterov).

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Sections 2.4 and 6.6.
* [R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*][RW], Springer, 1998, Chapter 6.

## Tags

level set, preimage, tangent cone, normal cone, Lyusternik–Graves theorem, constraint set, sphere
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Pointwise NNReal InnerProductSpace

namespace ConvexAnalysis

/-! ### Preimages -/

section Preimage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {h : E → F} {h' : E →L[ℝ] F} {D : Set F} {x v : E} {m : ℝ}

/-- For `h` strictly differentiable at `x`, the difference quotients of `h` in directions `w` near
`v` tend to `h' v`, uniformly in the base points near `x`. -/
theorem HasStrictFDerivAt.tendsto_inv_smul_sub (hh : HasStrictFDerivAt h h' x) (v : E) :
    Tendsto (fun q : (E × ℝ) × E ↦ q.1.2⁻¹ • (h (q.1.1 + q.1.2 • q.2) - h q.1.1))
      ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v) (𝓝 (h' v)) := by
  have hpair : Tendsto (fun q : (E × ℝ) × E ↦ (q.1.1 + q.1.2 • q.2, q.1.1))
      ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v) (𝓝 (x, x)) :=
    (tendsto_add_smul_prod x v).prodMk_nhds (tendsto_fst.comp tendsto_fst)
  have h1 : Tendsto (fun q : (E × ℝ) × E ↦
      q.1.2⁻¹ • (h (q.1.1 + q.1.2 • q.2) - h q.1.1) - h' q.2)
      ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hM : ∀ᶠ q : (E × ℝ) × E in (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v, ‖q.2‖ < ‖v‖ + 1 :=
      (tendsto_snd.norm).eventually_lt_const (lt_add_one _)
    have hδ : 0 < ε / (‖v‖ + 1) := by positivity
    filter_upwards [hpair.eventually (hh.isLittleO.def hδ), hM,
      (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin] with q h1 h2 (ht : 0 < q.1.2)
    simp only [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg ht.le] at h1
    rw [dist_zero_right]
    have h3 : q.1.2⁻¹ • (h (q.1.1 + q.1.2 • q.2) - h q.1.1) - h' q.2 =
        q.1.2⁻¹ • (h (q.1.1 + q.1.2 • q.2) - h q.1.1 - q.1.2 • h' q.2) := by
      rw [smul_sub _ _ (q.1.2 • h' q.2), inv_smul_smul₀ ht.ne']
    rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht]
    refine h1.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h4 := mul_lt_mul_of_pos_left h2 (mul_pos hε ht)
    nlinarith
  have h2 : Tendsto (fun q : (E × ℝ) × E ↦ h' q.2) ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v)
      (𝓝 (h' v)) := (h'.continuous.tendsto v).comp tendsto_snd
  simpa using h1.add h2

omit [NormedSpace ℝ F] in
/-- A point `z` that is `t ε / 2` close to `y + t w` lies in a direction from `y` that is `ε` close
to `v`, if `w` is `ε / 2` close to `v`. -/
private theorem inv_smul_sub_mem_ball {y z w : E} {t ε : ℝ} (ht : 0 < t) (hw : w ∈ ball v (ε / 2))
    (hz : ‖z - (y + t • w)‖ ≤ t * (ε / 2)) : t⁻¹ • (z - y) ∈ ball v ε := by
  have h1 : t⁻¹ • (z - y) - v = t⁻¹ • (z - (y + t • w)) + (w - v) := by
    rw [← sub_sub, smul_sub _ _ (t • w), inv_smul_smul₀ ht.ne']
    abel
  rw [mem_ball_iff_norm] at hw ⊢
  rw [h1]
  refine (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ hw).trans_eq (add_halves ε))
  rwa [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]

/-- The step common to both cones, for a set `C` and an estimate for `C ∩ h ⁻¹' D`: near `x`, a
direction near `v` that leads from `y` into `C` and a direction near `h' v` that leads from `h y`
into `D` give a direction near `v` that leads from `y` into `C ∩ h ⁻¹' D`. -/
private theorem exists_nhds_mem_inter_preimage {C : Set E} (hh : HasStrictFDerivAt h h' x)
    (herr : ∀ᶠ p : E × F in 𝓝 (x, h x), p.1 ∈ C → p.2 ∈ D →
      ∃ z ∈ C ∩ h ⁻¹' D, ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖) {V : Set E} (hV : V ∈ 𝓝 v) :
    ∃ O ∈ 𝓝 v, ∃ W ∈ 𝓝 (h' v), ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, ∀ u ∈ O, ∀ w ∈ W,
      p.1 + p.2 • u ∈ C → h p.1 + p.2 • w ∈ D → ∃ u' ∈ V, p.1 + p.2 • u' ∈ C ∩ h ⁻¹' D := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  set M := max m 1
  have hM : 0 < M := lt_max_of_lt_right one_pos
  have hδ : 0 < ε / (4 * M) := by positivity
  -- `y + t u → x` and `h y + t w → h x`, and the difference quotients of `h` tend to `h' v`
  have t1 : Tendsto (fun q : (E × ℝ) × (E × F) ↦ (q.1, q.2.1))
      ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ (𝓝 v ×ˢ 𝓝 (h' v))) ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v) :=
    tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
  have t2 : Tendsto (fun q : (E × ℝ) × (E × F) ↦ h q.1.1 + q.1.2 • q.2.2)
      ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ (𝓝 v ×ˢ 𝓝 (h' v))) (𝓝 (h x)) := by
    have h2 : Tendsto (fun q : (E × ℝ) × (E × F) ↦ (h q.1.1, q.1.2, q.2.2))
        ((𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ (𝓝 v ×ˢ 𝓝 (h' v))) (𝓝 (h x, 0, h' v)) :=
      (hh.continuousAt.tendsto.comp (tendsto_fst.comp tendsto_fst)).prodMk_nhds
        (((tendsto_snd.mono_right nhdsWithin_le_nhds).comp tendsto_fst).prodMk_nhds
          (tendsto_snd.comp tendsto_snd))
    have hc : Continuous fun q : F × ℝ × F ↦ q.1 + q.2.1 • q.2.2 := by fun_prop
    exact (hc.tendsto' (h x, 0, h' v) (h x) (by simp)).comp h2
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_prod_iff.1
    (((((tendsto_add_smul_prod x v).comp t1).prodMk_nhds t2).eventually herr).and
      (((HasStrictFDerivAt.tendsto_inv_smul_sub hh v).comp t1).eventually (ball_mem_nhds _ hδ)))
  obtain ⟨O, hO, W, hW, hOW⟩ := mem_prod_iff.1 hQ
  refine ⟨O ∩ ball v (ε / 2), inter_mem hO (ball_mem_nhds _ (half_pos hε)),
    W ∩ ball (h' v) (ε / (4 * M)), inter_mem hW (ball_mem_nhds _ hδ), ?_⟩
  filter_upwards [hP, tendsto_snd.eventually self_mem_nhdsWithin] with p hp (ht : 0 < p.2)
    u hu w hw huC hwD
  obtain ⟨h1, h2⟩ := hPQ (mk_mem_prod hp (hOW (mk_mem_prod hu.1 hw.1)))
  obtain ⟨z, hz, hzn⟩ := h1 huC hwD
  refine ⟨p.2⁻¹ • (z - p.1), hεV (inv_smul_sub_mem_ball ht hu.2 (hzn.trans ?_)), by
    simpa [ht.ne'] using hz⟩
  have h6 : h (p.1 + p.2 • u) - (h p.1 + p.2 • w) =
      p.2 • ((p.2⁻¹ • (h (p.1 + p.2 • u) - h p.1) - h' v) - (w - h' v)) := by
    rw [sub_sub_sub_cancel_right, smul_sub, smul_inv_smul₀ ht.ne', sub_sub]
  have h7 : ‖(p.2⁻¹ • (h (p.1 + p.2 • u) - h p.1) - h' v) - (w - h' v)‖ ≤
      ε / (4 * M) + ε / (4 * M) :=
    (norm_sub_le _ _).trans (add_le_add (mem_ball_iff_norm.1 h2).le (mem_ball_iff_norm.1 hw.2).le)
  calc m * ‖h (p.1 + p.2 • u) - (h p.1 + p.2 • w)‖
      ≤ M * (p.2 * (ε / (4 * M) + ε / (4 * M))) := by
        rw [h6, norm_smul, Real.norm_of_nonneg ht.le]
        exact mul_le_mul (le_max_left _ _) (by gcongr) (by positivity) hM.le
    _ = p.2 * (ε / 2) := by field_simp; ring

/-- **Tangent vectors of `C ∩ h ⁻¹' D` under an error bound:** let `h` be strictly differentiable at
`x`, and let every `y ∈ C` near `x` and every `q ∈ D` near `h x` have a point of `C ∩ h ⁻¹' D` at
distance at most `m ‖h y - q‖` from `y`. Then every `v` tangent to `C` at `x` with `h' v` tangent to
`D` at `h x` is tangent to `C ∩ h ⁻¹' D`. This is the common step for preimages (`C = univ`) and for
qualifications in terms of normal vectors, compare [RW, Theorem 6.31][RW]. -/
theorem mem_clarkeTangentCone_inter_preimage {C : Set E} (hh : HasStrictFDerivAt h h' x)
    (herr : ∀ᶠ p : E × F in 𝓝 (x, h x), p.1 ∈ C → p.2 ∈ D →
      ∃ z ∈ C ∩ h ⁻¹' D, ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖)
    (hx : x ∈ closure (C ∩ h ⁻¹' D)) (hv : v ∈ clarkeTangentCone C x)
    (hv' : h' v ∈ clarkeTangentCone D (h x)) : v ∈ clarkeTangentCone (C ∩ h ⁻¹' D) x := by
  refine ⟨hx, fun V hV ↦ ?_⟩
  obtain ⟨O, hO, W, hW, hWV⟩ := exists_nhds_mem_inter_preimage hh herr hV
  have h1 : Tendsto (fun p : E × ℝ ↦ (h p.1, p.2)) (𝓝[C ∩ h ⁻¹' D] x ×ˢ 𝓝[>] 0)
      (𝓝[D] (h x) ×ˢ 𝓝[>] 0) := by
    refine ((tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩).comp tendsto_fst).prodMk tendsto_snd
    · exact hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun y hy ↦ hy.2
  have h2 : 𝓝[C ∩ h ⁻¹' D] x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝[C] x ×ˢ 𝓝[>] 0 :=
    prod_mono (nhdsWithin_mono x inter_subset_left) le_rfl
  have h3 : 𝓝[C ∩ h ⁻¹' D] x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 x ×ˢ 𝓝[>] 0 :=
    prod_mono nhdsWithin_le_nhds le_rfl
  filter_upwards [h2 (hv.2 O hO), h1.eventually (hv'.2 W hW), h3 hWV] with p ⟨u, hu, huC⟩
    ⟨w, hw, hwD⟩ hp
  exact hp u hu w hw huC hwD

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Solvability with a linear estimate gives the error bound of
`mem_clarkeTangentCone_inter_preimage` for `C = univ`. -/
private theorem eventually_exists_mem_univ_inter_preimage
    (hreg : ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖) :
    ∀ᶠ p : E × F in 𝓝 (x, h x), p.1 ∈ univ → p.2 ∈ D →
      ∃ z ∈ univ ∩ h ⁻¹' D, ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖ :=
  hreg.mono fun _ ⟨z, hz, hzn⟩ _ hD ↦ ⟨z, ⟨mem_univ z, by simpa [hz] using hD⟩, hzn⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The point `h x` lies in the closure of `D` if and only if `x` lies in that of the preimage. -/
private theorem mem_closure_preimage_iff (hc : ContinuousAt h x)
    (hreg : ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖) :
    x ∈ closure (h ⁻¹' D) ↔ h x ∈ closure D := by
  refine ⟨fun hx ↦ hc.continuousWithinAt.mem_closure hx fun _ hy ↦ hy, fun hx ↦ ?_⟩
  refine mem_closure_iff_nhds.2 fun O hO ↦ ?_
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  have h1 : Tendsto (fun q : F ↦ (x, q)) (𝓝 (h x)) (𝓝 (x, h x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hcont : Continuous fun q : F ↦ m * ‖h x - q‖ := by fun_prop
  obtain ⟨q, ⟨⟨z, hz, hzn⟩, hq⟩, hqD⟩ := mem_closure_iff_nhds.1 hx _
    ((h1.eventually hreg).and ((hcont.tendsto (h x)).eventually_lt_const (by simpa using hε)))
  exact ⟨z, hεO (by rw [mem_ball, dist_eq_norm]; exact hzn.trans_lt hq), by simpa [hz] using hqD⟩

/-- **The tangent cone of a preimage,** more general than [RW, Exercise 6.32][RW]: let `h` be
strictly differentiable at `x`, and let `h z = q` be solvable near `(x, h x)` with a linear
estimate, as it is for a surjective derivative (`exists_eq_and_norm_sub_le_of_hasStrictFDerivAt`,
`exists_eq_and_norm_sub_le_of_finiteDimensional`; for Lipschitz maps see
`exists_eq_and_norm_sub_le_of_surjective`). Then the tangent cone of `h ⁻¹' D` at `x` is the
preimage of the tangent cone of `D` at `h x` under the derivative. -/
theorem clarkeTangentCone_preimage (hh : HasStrictFDerivAt h h' x)
    (hreg : ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖) :
    clarkeTangentCone (h ⁻¹' D) x = h' ⁻¹' clarkeTangentCone D (h x) := by
  ext v
  constructor
  · intro hv
    refine ⟨(mem_closure_preimage_iff hh.continuousAt hreg).1 hv.1, fun W hW ↦ ?_⟩
    obtain ⟨P, hP, V, hV, hPV⟩ := mem_prod_iff.1
      ((HasStrictFDerivAt.tendsto_inv_smul_sub hh v) hW)
    obtain ⟨A, hA, T, hT, hAT⟩ := mem_prod_iff.1 (hv.2 V hV)
    obtain ⟨A', hA', T', hT', hAT'⟩ := mem_prod_iff.1 hP
    obtain ⟨O, hO, hOA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hA
    obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (inter_mem hO hA')
    -- the base point `q ∈ D` near `h x` is the image of a point near `x`
    have h1 : Tendsto (fun q : F ↦ (x, q)) (𝓝 (h x)) (𝓝 (x, h x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hcont : Continuous fun q : F ↦ m * ‖h x - q‖ := by fun_prop
    have h2 : ∀ᶠ q in 𝓝[D] (h x), ∃ y ∈ h ⁻¹' D, y ∈ O ∩ A' ∧ h y = q := by
      filter_upwards [nhdsWithin_le_nhds (h1.eventually hreg), nhdsWithin_le_nhds
        ((hcont.tendsto (h x)).eventually_lt_const
          (show m * ‖h x - h x‖ < ε by simpa using hε)),
        self_mem_nhdsWithin] with q ⟨z, hz, hzn⟩ hq hqD
      exact ⟨z, by simpa [hz] using hqD, hεO (by
        rw [mem_ball, dist_eq_norm]; exact hzn.trans_lt hq), hz⟩
    filter_upwards [tendsto_fst.eventually h2, tendsto_snd.eventually (inter_mem hT hT'),
      tendsto_snd.eventually self_mem_nhdsWithin] with p ⟨y, hyD, hyO, hyp⟩ hpT (ht : 0 < p.2)
    obtain ⟨w, hw, hwD⟩ := hAT (mk_mem_prod (hOA ⟨hyO.1, hyD⟩) hpT.1)
    refine ⟨_, hPV (mk_mem_prod (hAT' (mk_mem_prod hyO.2 hpT.2)) hw), ?_⟩
    simpa [ht.ne', ← hyp] using hwD
  · intro hv
    have h1 := mem_clarkeTangentCone_inter_preimage hh
      (eventually_exists_mem_univ_inter_preimage hreg)
      (by simpa using (mem_closure_preimage_iff hh.continuousAt hreg).2 hv.1) (by simp) hv
    rwa [univ_inter] at h1

/-- **The contingent cone of a preimage** under a map as in `clarkeTangentCone_preimage`; for
tangent vectors, more general than [RW, Exercise 6.7][RW]. -/
theorem posTangentConeAt_preimage (hh : HasStrictFDerivAt h h' x)
    (hreg : ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖) :
    posTangentConeAt (h ⁻¹' D) x = h' ⁻¹' posTangentConeAt D (h x) := by
  have hx : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] 0) :=
    tendsto_const_nhds.prodMk tendsto_id
  ext v
  rw [mem_preimage, mem_posTangentConeAt_iff_frequently, mem_posTangentConeAt_iff_frequently]
  constructor
  · intro hv W hW
    obtain ⟨P, hP, V, hV, hPV⟩ := mem_prod_iff.1
      ((HasStrictFDerivAt.tendsto_inv_smul_sub hh v) hW)
    refine ((hv V hV).and_eventually ((hx.eventually hP).and self_mem_nhdsWithin)).mono ?_
    rintro t ⟨⟨w, hw, hwD⟩, htP, ht : 0 < t⟩
    exact ⟨_, hPV (mk_mem_prod htP hw), by simpa [ht.ne'] using hwD⟩
  · intro hv V hV
    obtain ⟨O, hO, W, hW, hWV⟩ := exists_nhds_mem_inter_preimage hh
      (eventually_exists_mem_univ_inter_preimage hreg) hV
    refine ((hv W hW).and_eventually (hx.eventually hWV)).mono ?_
    rintro t ⟨⟨w, hw, hwD⟩, ht⟩
    simpa using ht v (mem_of_mem_nhds hO) w hw (mem_univ _) hwD

/-- The preimage of a regular set under a map as in `clarkeTangentCone_preimage` is regular. -/
theorem ClarkeRegularSetAt.preimage (hD : ClarkeRegularSetAt D (h x))
    (hh : HasStrictFDerivAt h h' x)
    (hreg : ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖) :
    ClarkeRegularSetAt (h ⁻¹' D) x := by
  rw [ClarkeRegularSetAt, clarkeTangentCone_preimage hh hreg, posTangentConeAt_preimage hh hreg,
    hD.eq]

/-- A set is regular at `h x` if and only if its preimage is regular at `x`, for a map as in
`clarkeTangentCone_preimage` with surjective derivative. -/
theorem clarkeRegularSetAt_preimage_iff (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h')
    (hreg : ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖) :
    ClarkeRegularSetAt (h ⁻¹' D) x ↔ ClarkeRegularSetAt D (h x) := by
  rw [ClarkeRegularSetAt, clarkeTangentCone_preimage hh hreg, posTangentConeAt_preimage hh hreg,
    hsurj.preimage_injective.eq_iff, ClarkeRegularSetAt]

/-- Compositions of normal vectors of `D` with the derivative of `h` are normal vectors of
`h ⁻¹' D`, for a map as in `clarkeTangentCone_preimage`. -/
theorem image_comp_subset_clarkeNormalConeDual_preimage (hh : HasStrictFDerivAt h h' x)
    (hreg : ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖) :
    (fun η : StrongDual ℝ F ↦ η.comp h') '' clarkeNormalConeDual D (h x) ⊆
      clarkeNormalConeDual (h ⁻¹' D) x := by
  rintro _ ⟨η, hη, rfl⟩
  refine ⟨hη.1, fun v hv ↦ hη.2 (h' v) ?_⟩
  rwa [clarkeTangentCone_preimage hh hreg] at hv

/-- **The normal cone of a preimage:** for a map as in `clarkeTangentCone_preimage`, let every
`w : F` have a preimage `v` under the derivative with `‖v‖ ≤ c ‖w‖`. Then the normal vectors of
`h ⁻¹' D` at `x` are the compositions of the normal vectors of `D` at `h x` with the derivative. In
`ℝⁿ` this corresponds to the formula for limiting normal vectors in [RW, Exercise 6.7][RW]. -/
theorem clarkeNormalConeDual_preimage (hh : HasStrictFDerivAt h h' x) {c : ℝ}
    (hc : ∀ w, ∃ v, h' v = w ∧ ‖v‖ ≤ c * ‖w‖)
    (hreg : ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖) :
    clarkeNormalConeDual (h ⁻¹' D) x =
      (fun η : StrongDual ℝ F ↦ η.comp h') '' clarkeNormalConeDual D (h x) := by
  refine Subset.antisymm (fun ζ hζ ↦ ?_) (image_comp_subset_clarkeNormalConeDual_preimage hh hreg)
  have hT := hζ.2
  rw [clarkeTangentCone_preimage hh hreg] at hT
  have h0 : (0 : F) ∈ clarkeTangentCone D (h x) :=
    zero_mem_clarkeTangentCone_iff.2 (subset_closure hζ.1)
  -- `ζ` vanishes on the kernel of `h'` and is bounded by the norm of `h' v`
  have hker : ∀ v, h' v = 0 → ζ v = 0 := fun v hv ↦ by
    have h1 := hT v (by simpa [hv] using h0)
    have h2 := hT (-v) (by simpa [hv] using h0)
    rw [map_neg] at h2
    linarith
  have hle : ∀ v, ζ v ≤ ‖ζ‖ * c * ‖h' v‖ := fun v ↦ by
    obtain ⟨v', hv', hn⟩ := hc (h' v)
    have h1 : ζ v = ζ v' := by
      have := hker (v - v') (by rw [map_sub, hv', sub_self])
      rwa [map_sub, sub_eq_zero] at this
    calc ζ v = ζ v' := h1
      _ ≤ ‖ζ‖ * ‖v'‖ := (le_abs_self _).trans (ζ.le_opNorm v')
      _ ≤ ‖ζ‖ * (c * ‖h' v‖) := by gcongr
      _ = _ := by ring
  rcases le_or_gt 0 c with hc0 | hc0
  · obtain ⟨η, -, hη⟩ := exists_continuous_le_sublinear_comp_eq (p := fun w : F ↦ ‖ζ‖ * c * ‖w‖)
      (C := ‖ζ‖ * c) (fun a ha w ↦ by rw [norm_smul, Real.norm_of_nonneg ha.le]; ring)
      (fun v w ↦ by rw [← mul_add]; gcongr; exact norm_add_le v w) (fun _ ↦ le_rfl)
      h'.toLinearMap ζ.toLinearMap hle
    refine ⟨η, ⟨hζ.1, fun w hw ↦ ?_⟩, ContinuousLinearMap.ext hη⟩
    obtain ⟨v, rfl, -⟩ := hc w
    exact (hη v).trans_le (hT v hw)
  · -- a negative constant is possible only for a trivial `F`
    have hF : ∀ w : F, w = 0 := fun w ↦ by
      obtain ⟨v, -, hv⟩ := hc w
      have := (norm_nonneg v).trans hv
      exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg w]) (norm_nonneg w))
    refine ⟨0, zero_mem_clarkeNormalConeDual_iff.2 hζ.1, ContinuousLinearMap.ext fun v ↦ ?_⟩
    simpa using (hker v (hF _)).symm

section Surjective

variable [CompleteSpace E] [CompleteSpace F]

/-- The tangent cone of the preimage of a set under a map between Banach spaces that is strictly
differentiable at `x` with surjective derivative; more general than [RW, Exercise 6.32][RW]. -/
theorem clarkeTangentCone_preimage_of_surjective (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h') (D : Set F) :
    clarkeTangentCone (h ⁻¹' D) x = h' ⁻¹' clarkeTangentCone D (h x) :=
  let ⟨_, _, hreg⟩ := exists_eq_and_norm_sub_le_of_hasStrictFDerivAt hh hsurj
  clarkeTangentCone_preimage hh hreg

/-- The contingent cone of the preimage of a set under a map between Banach spaces that is strictly
differentiable at `x` with surjective derivative; for tangent vectors, more general than
[RW, Exercise 6.7][RW]. -/
theorem posTangentConeAt_preimage_of_surjective (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h') (D : Set F) :
    posTangentConeAt (h ⁻¹' D) x = h' ⁻¹' posTangentConeAt D (h x) :=
  let ⟨_, _, hreg⟩ := exists_eq_and_norm_sub_le_of_hasStrictFDerivAt hh hsurj
  posTangentConeAt_preimage hh hreg

/-- Regularity of the preimage of a set under a map between Banach spaces that is strictly
differentiable at `x` with surjective derivative. -/
theorem clarkeRegularSetAt_preimage_iff_of_surjective (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h') (D : Set F) :
    ClarkeRegularSetAt (h ⁻¹' D) x ↔ ClarkeRegularSetAt D (h x) :=
  let ⟨_, _, hreg⟩ := exists_eq_and_norm_sub_le_of_hasStrictFDerivAt hh hsurj
  clarkeRegularSetAt_preimage_iff hh hsurj hreg

/-- The normal cone of the preimage of a set under a map between Banach spaces that is strictly
differentiable at `x` with surjective derivative. -/
theorem clarkeNormalConeDual_preimage_of_surjective (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h') (D : Set F) :
    clarkeNormalConeDual (h ⁻¹' D) x =
      (fun η : StrongDual ℝ F ↦ η.comp h') '' clarkeNormalConeDual D (h x) := by
  obtain ⟨m, -, hreg⟩ := exists_eq_and_norm_sub_le_of_hasStrictFDerivAt hh hsurj
  obtain ⟨c, -, hc⟩ := h'.exists_preimage_norm_le hsurj
  exact clarkeNormalConeDual_preimage hh hc hreg

/-- **The tangent cone of a level set:** if `h` is strictly differentiable at `x` with surjective
derivative between Banach spaces, the tangent cone of `{y | h y = h x}` at `x` is the kernel of the
derivative. -/
theorem clarkeTangentCone_levelSet (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h') : clarkeTangentCone {y | h y = h x} x = {v | h' v = 0} := by
  have h1 := clarkeTangentCone_preimage_of_surjective hh hsurj {h x}
  rw [clarkeTangentCone_singleton] at h1
  exact h1

/-- **Level sets are regular** at the points where the map is strictly differentiable with
surjective derivative. -/
theorem clarkeRegularSetAt_levelSet (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h') : ClarkeRegularSetAt {y | h y = h x} x :=
  (clarkeRegularSetAt_preimage_iff_of_surjective hh hsurj {h x}).2
    (Convex.clarkeRegularSetAt (convex_singleton _) _)

/-- **The normal cone of a level set** consists of the functionals `η ∘ h'`, for `h` strictly
differentiable at `x` with surjective derivative `h'` between Banach spaces. -/
theorem clarkeNormalConeDual_levelSet (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h') :
    clarkeNormalConeDual {y | h y = h x} x = range fun η : StrongDual ℝ F ↦ η.comp h' := by
  have h1 := clarkeNormalConeDual_preimage_of_surjective hh hsurj {h x}
  rw [clarkeNormalConeDual_singleton, image_univ] at h1
  exact h1

end Surjective

/-- **The cones of a preimage under a map with finite-dimensional range:** if `h` is strictly
differentiable at `x` with surjective derivative and `F` is finite-dimensional, the formulas for the
tangent and the normal cone of `h ⁻¹' D` hold in every normed space `E`, and `h ⁻¹' D` is regular at
`x` if and only if `D` is regular at `h x`. -/
theorem clarkeNormalConeDual_preimage_of_finiteDimensional [FiniteDimensional ℝ F]
    (hh : HasStrictFDerivAt h h' x) (hsurj : Function.Surjective h') (D : Set F) :
    (ClarkeRegularSetAt (h ⁻¹' D) x ↔ ClarkeRegularSetAt D (h x)) ∧
      clarkeTangentCone (h ⁻¹' D) x = h' ⁻¹' clarkeTangentCone D (h x) ∧
      clarkeNormalConeDual (h ⁻¹' D) x =
        (fun η : StrongDual ℝ F ↦ η.comp h') '' clarkeNormalConeDual D (h x) := by
  obtain ⟨m, -, hreg⟩ := exists_eq_and_norm_sub_le_of_finiteDimensional hh hsurj
  obtain ⟨R, hR⟩ := h'.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  exact ⟨clarkeRegularSetAt_preimage_iff hh hsurj hreg, clarkeTangentCone_preimage hh hreg,
    clarkeNormalConeDual_preimage hh (c := ‖R.toContinuousLinearMap‖) (fun w ↦
      ⟨R w, LinearMap.congr_fun hR w, R.toContinuousLinearMap.le_opNorm w⟩) hreg⟩

end Preimage

/-! ### Preimages in Hilbert spaces -/

section PreimageHilbert

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {h : H → G} {h' : H →L[ℝ] G}
  {x : H}

/-- **The normal cone of a preimage in Hilbert spaces:** for `h` strictly differentiable at `x` with
surjective derivative `h'`, the normal cone of `h ⁻¹' D` at `x` is the image of the normal cone of
`D` at `h x` under the adjoint of `h'`. The formulas for Fréchet and limiting normals
[RW, Exercise 6.7][RW] are `frechetSubdifferential_convexIndicator_preimage` and
`limitingSubdifferential_convexIndicator_preimage` in `ClarkeConeGeometry.lean`. -/
theorem clarkeNormalCone_preimage_of_surjective (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h') (D : Set G) :
    clarkeNormalCone (h ⁻¹' D) x =
      (ContinuousLinearMap.adjoint h') '' clarkeNormalCone D (h x) := by
  have e : ∀ w, InnerProductSpace.toDualMap ℝ H (ContinuousLinearMap.adjoint h' w) =
      (InnerProductSpace.toDualMap ℝ G w).comp h' := fun w ↦
    ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.adjoint_inner_left]
  ext u
  rw [← toDualMap_mem_clarkeNormalConeDual_iff,
    clarkeNormalConeDual_preimage_of_surjective hh hsurj]
  constructor
  · rintro ⟨η, hη, he⟩
    obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ G).surjective η
    exact ⟨w, toDualMap_mem_clarkeNormalConeDual_iff.1 hη,
      (InnerProductSpace.toDualMap ℝ H).injective ((e w).trans he)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, toDualMap_mem_clarkeNormalConeDual_iff.2 hw, (e w).symm⟩

/-- **The normal cone of a level set in Hilbert spaces** is the range of the adjoint of the
derivative, for a surjective derivative. -/
theorem clarkeNormalCone_levelSet (hh : HasStrictFDerivAt h h' x)
    (hsurj : Function.Surjective h') :
    clarkeNormalCone {y | h y = h x} x = range (ContinuousLinearMap.adjoint h') := by
  have h1 := clarkeNormalCone_preimage_of_surjective hh hsurj {h x}
  rwa [clarkeNormalCone_singleton, image_univ] at h1

end PreimageHilbert

/-! ### Finitely many equations -/

section Equations

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] {h : κ → E → ℝ}
  {h' : κ → StrongDual ℝ E} {x : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem apply_eq_sum_single [DecidableEq κ] (φ : (κ → ℝ) →ₗ[ℝ] ℝ) (w : κ → ℝ) :
    φ w = ∑ j, w j * φ (Pi.single j 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul]
  congr 2
  ext i
  simp [Pi.single_apply, eq_comm]

/-- Linearly independent functionals form a surjective map to `ℝ^κ`. -/
theorem surjective_pi_of_linearIndependent (hind : LinearIndependent ℝ h') :
    Function.Surjective (ContinuousLinearMap.pi h') := by
  classical
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have h1 : ∑ j, φ (Pi.single j 1) • h' j = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h2 : φ (ContinuousLinearMap.pi h' v) = 0 := hle ⟨v, rfl⟩
    rw [apply_eq_sum_single] at h2
    simpa [mul_comm] using h2
  have h3 := Fintype.linearIndependent_iff.1 hind _ h1
  exact hφ (LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring (by simpa using h3 j))

/-- **Finitely many equations with independent derivatives,** in any normed space: let the
functions `h j` be strictly differentiable at `x` with linearly independent derivatives `h' j`. Then
the set `{y | ∀ j, h j y = h j x}` is regular at `x`, its tangent cone is the common kernel of the
`h' j`, and its normal vectors are their linear combinations. Completeness is not needed, since the
derivative has a continuous right inverse. -/
theorem clarkeNormalConeDual_equations (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hind : LinearIndependent ℝ h') :
    ClarkeRegularSetAt {y | ∀ j, h j y = h j x} x ∧
      clarkeTangentCone {y | ∀ j, h j y = h j x} x = {v | ∀ j, h' j v = 0} ∧
      clarkeNormalConeDual {y | ∀ j, h j y = h j x} x = range fun s : κ → ℝ ↦ ∑ j, s j • h' j := by
  classical
  set Φ : E → κ → ℝ := fun y j ↦ h j y
  have hΦ : HasStrictFDerivAt Φ (ContinuousLinearMap.pi h') x := hasStrictFDerivAt_pi.2 hh
  have hsurj := surjective_pi_of_linearIndependent hind
  have hset : {y | ∀ j, h j y = h j x} = Φ ⁻¹' {Φ x} := by
    ext y; simp [Φ, funext_iff]
  obtain ⟨h1, h2, h3⟩ := clarkeNormalConeDual_preimage_of_finiteDimensional hΦ hsurj {Φ x}
  rw [hset]
  refine ⟨h1.2 (Convex.clarkeRegularSetAt (convex_singleton _) _), ?_, ?_⟩
  · rw [h2, clarkeTangentCone_singleton]
    ext v
    simp [funext_iff]
  · rw [h3, clarkeNormalConeDual_singleton, image_univ]
    ext ξ
    constructor
    · rintro ⟨η, rfl⟩
      refine ⟨fun j ↦ η (Pi.single j 1), ContinuousLinearMap.ext fun v ↦ ?_⟩
      have h1 := apply_eq_sum_single η.toLinearMap (ContinuousLinearMap.pi h' v)
      simpa [mul_comm] using h1.symm
    · rintro ⟨s, rfl⟩
      exact ⟨∑ j, s j • ContinuousLinearMap.proj j, ContinuousLinearMap.ext fun v ↦ by simp⟩

end Equations

/-! ### Sets with inequality and equality constraints -/

section ConstraintSet

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]
  {g : ι → E → ℝ} {h : κ → E → ℝ} {h' : κ → StrongDual ℝ E} {C : Set E} {x v : E} {m : ℝ}
  {ξ : StrongDual ℝ E}

/-- **Tangent vectors of a set with constraints under an error bound:** let the distance from the
points `y ∈ C` near `x` to `{y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}` be at most `m` times the
constraint residual. Then every `v` tangent to `C` with `g i °(x; v) ≤ 0` for the active `i` and
`h j °(x; ±v) ≤ 0` for all `j` is tangent to this set. All functions are only Lipschitz near `x`,
also the `h j`. -/
theorem mem_clarkeTangentCone_constraintSet_of_error_bound (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hhx : ∀ j, h j x = 0) (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (herr : ∀ᶠ y in 𝓝 x, y ∈ C → ∃ z ∈ C, (∀ i, g i z ≤ 0) ∧ (∀ j, h j z = 0) ∧
      dist z y ≤ m * constraintResidual (constraintMap g h y))
    (hv : v ∈ clarkeTangentCone C x) (hgv : ∀ i, g i x = 0 → clarkeDeriv (g i) x v ≤ 0)
    (hhv : ∀ j, clarkeDeriv (h j) x v ≤ 0) (hhv' : ∀ j, clarkeDeriv (h j) x (-v) ≤ 0) :
    v ∈ clarkeTangentCone {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x := by
  refine ⟨subset_closure ⟨hx, hgx, hhx⟩, fun V hV ↦ ?_⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  set M := max m 1
  have hM : 0 < M := lt_max_of_lt_right one_pos
  set n : ℝ := Fintype.card ι + Fintype.card κ
  have hn : 0 ≤ n := by positivity
  set δ := ε / (2 * M * (n + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ' : ∀ {a : EReal}, a ≤ 0 → a < (δ : EReal) := fun ha ↦
    ha.trans_lt (by exact_mod_cast hδ0)
  -- the constraints grow by less than `δ t` in directions near `v`
  have hG : ∀ i, ∀ᶠ q : (E × ℝ) × E in (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v,
      g i q.1.1 ≤ 0 → g i (q.1.1 + q.1.2 • q.2) ≤ δ * q.1.2 := fun i ↦ by
    obtain ⟨K, U, hU, hK⟩ := hg i
    rcases (hgx i).lt_or_eq with hi | hi
    · filter_upwards [((hK.continuousOn.continuousAt hU).tendsto.comp
        (tendsto_add_smul_prod x v)).eventually_lt_const hi,
        (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin] with q hq (ht : 0 < q.1.2) _
      exact (le_of_lt hq).trans (by positivity)
    · filter_upwards [eventually_div_lt_of_clarkeDeriv_lt hU hK (hδ' (hgv i hi)),
        (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin] with q hq (ht : 0 < q.1.2) h
      rw [div_lt_iff₀ ht] at hq
      linarith
  have hH : ∀ j, ∀ᶠ q : (E × ℝ) × E in (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v,
      h j q.1.1 = 0 → |h j (q.1.1 + q.1.2 • q.2)| ≤ δ * q.1.2 := fun j ↦ by
    obtain ⟨K, U, hU, hK⟩ := hh j
    have hK' : LipschitzOnWith K (-h j) U := hK.neg
    filter_upwards [eventually_div_lt_of_clarkeDeriv_lt hU hK (hδ' (hhv j)),
      eventually_div_lt_of_clarkeDeriv_lt hU hK' (v := v)
        (hδ' ((clarkeDeriv_neg (h j) x v).trans_le (hhv' j))),
      (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin] with q h1 h2 (ht : 0 < q.1.2) h
    rw [div_lt_iff₀ ht] at h1 h2
    simp only [Pi.neg_apply] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have herr' := (tendsto_add_smul_prod x v).eventually herr
  obtain ⟨P, hP, W, hW, hPW⟩ := mem_prod_iff.1
    ((eventually_all.2 hG).and ((eventually_all.2 hH).and herr'))
  set S := {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}
  have hle : 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝[C] x ×ˢ 𝓝[>] 0 :=
    prod_mono (nhdsWithin_mono x fun _ h ↦ h.1) le_rfl
  have hle' : 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 x ×ˢ 𝓝[>] 0 := prod_mono nhdsWithin_le_nhds le_rfl
  filter_upwards [hle (hv.2 _ (inter_mem hW (ball_mem_nhds v (half_pos hε)))), hle' hP,
    tendsto_fst.eventually self_mem_nhdsWithin, tendsto_snd.eventually self_mem_nhdsWithin]
    with p ⟨w, hw, hpC⟩ hpP hpS (ht : 0 < p.2)
  obtain ⟨h1, h2, h3⟩ := hPW (mk_mem_prod hpP hw.1)
  obtain ⟨z, hzC, hzg, hzh, hz⟩ := h3 hpC
  refine ⟨p.2⁻¹ • (z - p.1), hεV (inv_smul_sub_mem_ball ht hw.2 ?_), by
    simpa [ht.ne'] using ⟨hzC, hzg, hzh⟩⟩
  have hres : constraintResidual (constraintMap g h (p.1 + p.2 • w)) ≤ n * (δ * p.2) := by
    refine (constraintResidual_le_sum _).trans ?_
    have h4 : ∑ i, max (constraintMap g h (p.1 + p.2 • w) (.inl i)) 0 ≤ ∑ _ : ι, δ * p.2 :=
      Finset.sum_le_sum fun i _ ↦ max_le (h1 i (hpS.2.1 i)) (by positivity)
    have h5 : ∑ j, |constraintMap g h (p.1 + p.2 • w) (.inr j)| ≤ ∑ _ : κ, δ * p.2 :=
      Finset.sum_le_sum fun j _ ↦ h2 j (hpS.2.2 j)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4 h5
    calc _ ≤ _ := add_le_add h4 h5
      _ = n * (δ * p.2) := by simp only [n]; ring
  rw [← dist_eq_norm]
  calc dist z (p.1 + p.2 • w) ≤ m * constraintResidual (constraintMap g h (p.1 + p.2 • w)) := hz
    _ ≤ M * (n * (δ * p.2)) :=
        mul_le_mul (le_max_left _ _) hres (constraintResidual_nonneg _) hM.le
    _ ≤ M * ((n + 1) * (δ * p.2)) := by gcongr; linarith
    _ = p.2 * (ε / 2) := by rw [hδ]; field_simp

/-- **Tangent vectors of a set with constraints:** the conclusion of
`mem_clarkeTangentCone_constraintSet_of_error_bound` holds if `C` is complete near `x` and there is
no abnormal multiplier. -/
theorem mem_clarkeTangentCone_constraintSet (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hhx : ∀ j, h j x = 0) (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∀ k, 0 ≤ k → NoAbnormalMultiplierAt g h C k x)
    (hv : v ∈ clarkeTangentCone C x) (hgv : ∀ i, g i x = 0 → clarkeDeriv (g i) x v ≤ 0)
    (hhv : ∀ j, clarkeDeriv (h j) x v ≤ 0) (hhv' : ∀ j, clarkeDeriv (h j) x (-v) ≤ 0) :
    v ∈ clarkeTangentCone {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x := by
  obtain ⟨m, -, herr⟩ := exists_dist_le_mul_constraintResidual_of_forall_nonneg hgx hhx hC hg hh hcq
  exact mem_clarkeTangentCone_constraintSet_of_error_bound hx hgx hhx hg hh herr hv hgv hhv hhv'

/-- **Normal vectors of a set with constraints,** in normed spaces: let `C` be complete near `x`,
the `g i` Lipschitz near `x`, the `h j` strictly differentiable at `x`, and let
`-(∑ i, r i • η i + ∑ j, s j • h' j)` be normal to `C` at `x`, with `r i ≥ 0` that vanish for the
inactive `g i` and generalized gradients `η i` of the `g i`, only if `r = 0` and `s = 0`. Then every
normal vector of `{y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}` at `x` is the sum of a normal vector
of `C` and of such a combination. -/
theorem exists_of_mem_clarkeNormalConeDual_constraintSet
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hcq : ∀ (r : ι → ℝ) (s : κ → ℝ) (η : ι → StrongDual ℝ E), (∀ i, 0 ≤ r i) →
      (∀ i, r i * g i x = 0) → (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) →
      -(∑ i, r i • η i + ∑ j, s j • h' j) ∈ clarkeNormalConeDual C x → r = 0 ∧ s = 0)
    (hξ : ξ ∈ clarkeNormalConeDual {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x) :
    ∃ (r : ι → ℝ) (s : κ → ℝ) (η : ι → StrongDual ℝ E), (∀ i, 0 ≤ r i) ∧
      (∀ i, r i * g i x = 0) ∧ (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
      ξ - (∑ i, r i • η i + ∑ j, s j • h' j) ∈ clarkeNormalConeDual C x := by
  obtain ⟨hx, hgx, hhx⟩ := hξ.1
  have hhL := fun j ↦ (hh j).exists_lipschitzOnWith
  -- the linearized problem at `0` over the tangent cone of `C`
  obtain ⟨G, hGc, hGL, hG0, hGg, hGs, hGv⟩ := exists_linearized_inequalities hgx hg
  have h0 : (0 : E) ∈ clarkeTangentCone C x := zero_mem_clarkeTangentCone_iff.2 (subset_closure hx)
  obtain ⟨l, r, s, ζ, η, hl, hr, hrG, hne, hζ, hη, hn⟩ := exists_fritzJohn_dual_of_convexOn
    (f := fun v ↦ (-ξ) v) (h' := h') (convex_clarkeTangentCone C x) h0 hG0
    ((-ξ).toLinearMap.convexOn convex_univ) hGc
    ⟨‖-ξ‖₊, univ, univ_mem, (-ξ).lipschitzWith.lipschitzOnWith⟩ hGL fun v hv hGv0 hhv ↦ by
      have hhv : ∀ j, h' j v = 0 := by simpa using hhv
      simpa using hξ.2 v (mem_clarkeTangentCone_constraintSet hx hgx hhx hC hg hhL
        (fun k hk ↦ noAbnormalMultiplierAt_of_forall_of_hasStrictFDerivAt hk hx hg hh hcq) hv
        (hGv v hGv0) (fun j ↦ by simp [clarkeDeriv_eq_of_hasStrictFDerivAt (hh j), hhv j])
        fun j ↦ by simp [clarkeDeriv_eq_of_hasStrictFDerivAt (hh j), hhv j])
  obtain ⟨η', hη', hηη'⟩ := exists_congr_smul_of_active hg hGg hGs hrG hη
  have hrg : ∀ i, r i * g i x = 0 := fun i ↦ by
    rcases mul_eq_zero.1 (hrG i) with h | h
    · simp [h]
    · simp [(hGg i).1 h]
  rw [clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt (-ξ).hasStrictFDerivAt,
    mem_singleton_iff] at hζ
  simp only [hηη', hζ] at hn
  have hN : -(l • -ξ + ∑ i, r i • η' i + ∑ j, s j • h' j) ∈ clarkeNormalConeDual C x :=
    ⟨hx, fun v hv ↦ hn.2 v (clarkeTangentCone_subset_clarkeTangentCone_zero C x hv)⟩
  have hl0 : 0 < l := hl.lt_of_ne' fun h ↦
    hne ⟨h, hcq r s η' hr hrg hη' (by simpa [h] using hN)⟩
  refine ⟨l⁻¹ • r, l⁻¹ • s, η', fun i ↦ mul_nonneg (inv_nonneg.2 hl) (hr i), fun i ↦ ?_, hη', ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, mul_assoc, hrg, mul_zero]
  · convert smul_mem_clarkeNormalConeDual hN (inv_nonneg.2 hl) using 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [neg_add, neg_add, smul_neg, neg_neg, smul_add, smul_add, inv_smul_smul₀ hl0.ne', smul_neg,
      smul_neg]
    abel

omit [Fintype ι] [Fintype κ] in
/-- A vector contingent to a set with constraints is contingent to `C` and satisfies the linearized
constraints, for regular active `g i` and strictly differentiable `h j`. No constraint
qualification is needed. -/
theorem mem_posTangentConeAt_and_of_mem_constraintSet (hhx : ∀ j, h j x = 0)
    (hg : ∀ i, g i x = 0 → ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hr : ∀ i, g i x = 0 → ClarkeRegularAt (g i) x) (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hv : v ∈ posTangentConeAt {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x) :
    v ∈ posTangentConeAt C x ∧ (∀ i, g i x = 0 → clarkeDeriv (g i) x v ≤ 0) ∧ ∀ j, h' j v = 0 := by
  obtain ⟨h1, h2⟩ := mem_posTangentConeAt_and_clarkeDeriv_le_of_mem_inequalities (C := C) hg hr
    (posTangentConeAt_mono (show {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} ⊆
      {y ∈ C | ∀ i, g i y ≤ 0} from fun y hy ↦ ⟨hy.1, hy.2.1⟩) hv)
  have hle : ∀ (φ : E → ℝ), (∀ y ∈ C, (∀ j, h j y = 0) → φ y ≤ φ x) →
      v ∈ posTangentConeAt {y | φ y ≤ φ x} x := fun φ hφ ↦
    posTangentConeAt_mono (show {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} ⊆
      {y | φ y ≤ φ x} from fun y hy ↦ hφ y hy.1 hy.2.2) hv
  refine ⟨h1, h2, fun j ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨K, U, hU, hK⟩ := (hh j).exists_lipschitzOnWith
    have h3 := ClarkeRegularAt.clarkeDeriv_le_zero_of_mem_posTangentConeAt_sublevelSet
      hU hK (clarkeRegularAt_of_hasStrictFDerivAt (hh j)) (hle _ fun y _ hy ↦ by simp [hy j, hhx j])
    rw [clarkeDeriv_eq_of_hasStrictFDerivAt (hh j)] at h3
    exact_mod_cast h3
  · have hn : HasStrictFDerivAt (-h j) (-h' j) x := (hh j).neg
    obtain ⟨K, U, hU, hK⟩ := hn.exists_lipschitzOnWith
    have h3 := ClarkeRegularAt.clarkeDeriv_le_zero_of_mem_posTangentConeAt_sublevelSet
      hU hK (clarkeRegularAt_of_hasStrictFDerivAt hn) (hle _ fun y _ hy ↦ by simp [hy j, hhx j])
    rw [clarkeDeriv_eq_of_hasStrictFDerivAt hn] at h3
    have h4 : (-h' j) v ≤ 0 := by exact_mod_cast h3
    simpa using h4

/-- **The tangent cone of a regular set with constraints:** let `C` be complete near `x`, let `C`
and the active `g i` be regular at `x`, let the `h j` be strictly differentiable at `x`, and let
there be no abnormal multiplier. Then `S = {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}` is regular
at `x`, and its tangent cone consists of the `v` tangent to `C` with `g i °(x; v) ≤ 0` for the
active `i` and `h' j v = 0` for all `j`. -/
theorem clarkeTangentCone_constraintSet_eq (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hhx : ∀ j, h j x = 0) (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hcq : ∀ k, 0 ≤ k → NoAbnormalMultiplierAt g h C k x)
    (hCr : ClarkeRegularSetAt C x) (hr : ∀ i, g i x = 0 → ClarkeRegularAt (g i) x) :
    ClarkeRegularSetAt {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x ∧
      clarkeTangentCone {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x =
        {v ∈ clarkeTangentCone C x | (∀ i, g i x = 0 → clarkeDeriv (g i) x v ≤ 0) ∧
          ∀ j, h' j v = 0} := by
  set S := {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}
  set T := {v ∈ clarkeTangentCone C x | (∀ i, g i x = 0 → clarkeDeriv (g i) x v ≤ 0) ∧
    ∀ j, h' j v = 0}
  have h1 : posTangentConeAt S x ⊆ T := fun v hv ↦ by
    obtain ⟨h1, h2⟩ := mem_posTangentConeAt_and_of_mem_constraintSet hhx (fun i _ ↦ hg i) hr hh hv
    exact ⟨hCr.eq ▸ h1, h2⟩
  have h2 : T ⊆ clarkeTangentCone S x := fun v hv ↦
    mem_clarkeTangentCone_constraintSet hx hgx hhx hC hg
      (fun j ↦ (hh j).exists_lipschitzOnWith) hcq hv.1 hv.2.1
      (fun j ↦ by simp [clarkeDeriv_eq_of_hasStrictFDerivAt (hh j), hv.2.2 j])
      fun j ↦ by simp [clarkeDeriv_eq_of_hasStrictFDerivAt (hh j), hv.2.2 j]
  exact ⟨clarkeRegularSetAt_iff_subset.2 (h1.trans h2),
    ((clarkeTangentCone_subset_posTangentConeAt S x).trans h1).antisymm h2⟩

/-- The converse of `exists_of_mem_clarkeNormalConeDual_constraintSet` for regular data: a normal
vector of `C` plus `∑ i, r i • η i + ∑ j, s j • h' j` is a normal vector of the set with
constraints. No constraint qualification is needed. -/
theorem mem_clarkeNormalConeDual_constraintSet_of_clarkeRegularAt (hx : x ∈ C)
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hg : ∀ i, g i x = 0 → ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x) (hC : ClarkeRegularSetAt C x)
    (hr : ∀ i, g i x = 0 → ClarkeRegularAt (g i) x) {r : ι → ℝ} {s : κ → ℝ}
    {η : ι → StrongDual ℝ E} (hr0 : ∀ i, 0 ≤ r i) (hrg : ∀ i, r i * g i x = 0)
    (hη : ∀ i, g i x = 0 → η i ∈ clarkeSubdifferentialDual (g i) x)
    (hξ : ξ - (∑ i, r i • η i + ∑ j, s j • h' j) ∈ clarkeNormalConeDual C x) :
    ξ ∈ clarkeNormalConeDual {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x := by
  refine ⟨⟨hx, hgx, hhx⟩, fun v hv ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_posTangentConeAt_and_of_mem_constraintSet hhx hg hr hh
    (clarkeTangentCone_subset_posTangentConeAt _ x hv)
  have h4 : ξ v - (∑ i, r i * η i v + ∑ j, s j * h' j v) ≤ 0 := by
    simpa using hξ.2 v (hC.eq ▸ h1)
  have h5 : ∑ i, r i * η i v ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
    rcases mul_eq_zero.1 (hrg i) with h | h
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos (hr0 i)
        (EReal.coe_nonpos.1 ((hη i h v).trans (h2 i h)))
  have h6 : ∑ j, s j * h' j v = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [h3 j]
  linarith

/-- **Smooth constraints under the Mangasarian–Fromovitz condition,** in any normed space: let the
`g i` and `h j` be strictly differentiable at `x` with `g i x ≤ 0` and `h j x = 0`, let the `h' j`
be linearly independent, and let some `v₀` satisfy `h' j v₀ = 0` for all `j` and `g' i v₀ < 0` for
all active `i`, as in `noAbnormalMultiplierAt_of_mfcq`. Then
`{y | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}` is regular at `x`, its tangent cone is given by the
linearized constraints, and its normal vectors are the sums `∑ i, r i • g' i + ∑ j, s j • h' j` with
`r i ≥ 0` that vanish for the inactive `g i`. In `ℝⁿ` compare [RW, Example 6.40][RW]. -/
theorem clarkeNormalConeDual_constraintSet_of_mfcq {g' : ι → StrongDual ℝ E}
    (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0) (hg : ∀ i, HasStrictFDerivAt (g i) (g' i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x) (hind : LinearIndependent ℝ h')
    (hv : ∃ v, (∀ i, g i x = 0 → g' i v < 0) ∧ ∀ j, h' j v = 0) :
    ClarkeRegularSetAt {y | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x ∧
      clarkeTangentCone {y | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x =
        {v | (∀ i, g i x = 0 → g' i v ≤ 0) ∧ ∀ j, h' j v = 0} ∧
      clarkeNormalConeDual {y | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x =
        {ξ | ∃ (r : ι → ℝ) (s : κ → ℝ), (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
          ∑ i, r i • g' i + ∑ j, s j • h' j = ξ} := by
  obtain ⟨v₀, hgv₀, hhv₀⟩ := hv
  obtain ⟨h1, h2, h3⟩ := clarkeNormalConeDual_equations hh hind
  obtain ⟨h4, h5, h6⟩ := ClarkeRegularSetAt.inequalities_of_hasStrictFDerivAt h1 (fun _ ↦ rfl) hgx
    hg (h2 ▸ hhv₀ : v₀ ∈ clarkeTangentCone {y | ∀ j, h j y = h j x} x) hgv₀
  have hset : {y | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} =
      {y ∈ {y | ∀ j, h j y = h j x} | ∀ i, g i y ≤ 0} := by
    ext y; simp [hhx, and_comm]
  rw [hset]
  refine ⟨h4, ?_, ?_⟩
  · rw [h5, h2]
    ext v; exact and_comm
  · rw [h6, h3]
    ext ξ
    refine exists_congr fun r ↦ ⟨fun ⟨hr, hrg, s, hs⟩ ↦ ⟨s, hr, hrg, ?_⟩,
      fun ⟨s, hr, hrg, hs⟩ ↦ ⟨hr, hrg, s, ?_⟩⟩
    · rw [show ∑ j, s j • h' j = ξ - ∑ i, r i • g' i from hs, add_sub_cancel]
    · exact eq_sub_of_add_eq' hs

end ConstraintSet

/-! ### Constraint sets in Hilbert spaces -/

section ConstraintSetHilbert

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype ι] {C : Set H} {x u : H}

/-- **Normal vectors of a set with constraints in a Hilbert space,** the form of
`exists_of_mem_clarkeNormalConeDual_constraintSet` with generalized gradients and gradients in the
space: `a j` is the gradient of `h j` at `x`. -/
theorem exists_of_mem_clarkeNormalCone_constraintSet [Fintype κ] {g : ι → H → ℝ} {h : κ → H → ℝ}
    {a : κ → H} (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, HasStrictFDerivAt (h j) (InnerProductSpace.toDual ℝ H (a j)) x)
    (hcq : ∀ (r : ι → ℝ) (s : κ → ℝ) (w : ι → H), (∀ i, 0 ≤ r i) → (∀ i, r i * g i x = 0) →
      (∀ i, w i ∈ clarkeSubdifferential (g i) x) →
      -(∑ i, r i • w i + ∑ j, s j • a j) ∈ clarkeNormalCone C x → r = 0 ∧ s = 0)
    (hu : u ∈ clarkeNormalCone {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x) :
    ∃ (r : ι → ℝ) (s : κ → ℝ) (w : ι → H), (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
      (∀ i, w i ∈ clarkeSubdifferential (g i) x) ∧
      u - (∑ i, r i • w i + ∑ j, s j • a j) ∈ clarkeNormalCone C x := by
  have hN : ∀ {S : Set H} {ξ : StrongDual ℝ H}, ξ ∈ clarkeNormalConeDual S x →
      (InnerProductSpace.toDual ℝ H).symm ξ ∈ clarkeNormalCone S x := fun {S ξ} hξ ↦ by
    obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective ξ
    simpa using toDualMap_mem_clarkeNormalConeDual_iff.1 hξ
  obtain ⟨r, s, η, hr, hrg, hη, hn⟩ := exists_of_mem_clarkeNormalConeDual_constraintSet hC hg hh
    (fun r s η hr hrg hη hn ↦ hcq r s (fun i ↦ (InnerProductSpace.toDual ℝ H).symm (η i)) hr hrg
      (fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hη i)) (by simpa using hN hn))
    (toDualMap_mem_clarkeNormalConeDual_iff.2 hu)
  refine ⟨r, s, fun i ↦ (InnerProductSpace.toDual ℝ H).symm (η i), hr, hrg,
    fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hη i), ?_⟩
  have h1 : InnerProductSpace.toDualMap ℝ H u = InnerProductSpace.toDual ℝ H u := rfl
  simpa [h1] using hN hn

/-- **The feasible set of a smooth program under MFCQ:** for constraints `c i` strictly
differentiable at the feasible point `x`, the Mangasarian–Fromovitz condition `MFCQAt` implies that
the feasible set is regular at `x`, and its tangent cone is the linearized cone. This is stronger
than the equality for the contingent cone in `MFCQAt.abadieCQAt`. -/
theorem MFCQAt.clarkeTangentCone_feasibleSet {E : Set ι} {c : ι → H → ℝ} (hM : MFCQAt E c x)
    (hx : x ∈ feasibleSet E c) (hc : ∀ i, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x) :
    ClarkeRegularSetAt (feasibleSet E c) x ∧
      clarkeTangentCone (feasibleSet E c) x = linearizedCone E c x := by
  classical
  obtain ⟨hind, w, hwE, hwI⟩ := hM
  have hin : ∀ i v, ⟪gradient (c i) x, v⟫_ℝ = fderiv ℝ (c i) x v := fun i v ↦ by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hind' : LinearIndependent ℝ fun j : {i // i ∈ E} ↦ fderiv ℝ (c j) x := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    refine fun s hs ↦ hind s ?_
    have := congrArg (InnerProductSpace.toDual ℝ H).symm hs
    simpa [map_sum, gradient] using this
  have hset : feasibleSet E c = {y | (∀ i : {i // i ∉ E}, -c i y ≤ 0) ∧
      ∀ j : {i // i ∈ E}, c j y = 0} := by
    ext y; simp [feasibleSet, and_comm]
  obtain ⟨h1, h2, -⟩ := clarkeNormalConeDual_constraintSet_of_mfcq
    (g := fun (i : {i // i ∉ E}) y ↦ -c i y) (h := fun (j : {i // i ∈ E}) ↦ c j)
    (fun i ↦ neg_nonpos.2 (hx.2 i i.2)) (fun j ↦ hx.1 j j.2) (fun i ↦ (hc i).neg) (fun j ↦ hc j)
    hind' ⟨w, fun i hi ↦ by simpa [hin] using hwI i i.2 (by simpa using hi),
      fun j ↦ by simpa [hin] using hwE j j.2⟩
  rw [hset]
  refine ⟨h1, h2.trans ?_⟩
  ext v
  simp [linearizedCone, hin, and_comm]

end ConstraintSetHilbert

/-! ### The sphere -/

section Sphere

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x : H}

/-- **The sphere** through `x ≠ 0` in an inner product space, with the normal cone in the dual: it
is regular at `x`, its tangent cone is the orthogonal complement of `x`, and its normal vectors are
the multiples of the functional `⟪x, ·⟫`. The space need not be complete. -/
theorem clarkeNormalConeDual_sphere (hx : x ≠ 0) :
    ClarkeRegularSetAt (sphere (0 : H) ‖x‖) x ∧
      clarkeTangentCone (sphere (0 : H) ‖x‖) x = {v | ⟪x, v⟫_ℝ = 0} ∧
      clarkeNormalConeDual (sphere (0 : H) ‖x‖) x = ℝ ∙ innerSL ℝ x := by
  have hd : HasStrictFDerivAt (fun y : H ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    hasStrictFDerivAt_norm_sq x
  have hx0 : ⟪x, x⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hx
  have hind : LinearIndependent ℝ fun _ : Unit ↦ 2 • innerSL ℝ x := by
    refine LinearIndependent.of_subsingleton () fun h0 ↦ hx0 ?_
    have h1 := congr_arg (fun η : StrongDual ℝ H ↦ η x) h0
    simpa using h1
  have hset : sphere (0 : H) ‖x‖ = {y | ∀ _ : Unit, ‖y‖ ^ 2 = ‖x‖ ^ 2} := by
    ext y
    simp
  obtain ⟨h1, h2, h3⟩ := clarkeNormalConeDual_equations (h := fun (_ : Unit) (y : H) ↦ ‖y‖ ^ 2)
    (fun _ ↦ hd) hind
  rw [hset]
  refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
  · ext v; simp
  · ext ξ
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨2 * s (), by ext v; simp; ring⟩
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ ↦ a / 2, by ext v; simp; ring⟩

/-- **The normal cone of the sphere** through `x ≠ 0` in an inner product space is the line through
`x`; compare `clarkeNormalConeDual_sphere`. -/
theorem clarkeNormalCone_sphere (hx : x ≠ 0) :
    ClarkeRegularSetAt (sphere (0 : H) ‖x‖) x ∧
      clarkeTangentCone (sphere (0 : H) ‖x‖) x = {v | ⟪x, v⟫_ℝ = 0} ∧
      clarkeNormalCone (sphere (0 : H) ‖x‖) x = ℝ ∙ x := by
  obtain ⟨h1, h2, h3⟩ := clarkeNormalConeDual_sphere hx
  refine ⟨h1, h2, ?_⟩
  ext u
  rw [← toDualMap_mem_clarkeNormalConeDual_iff, h3, SetLike.mem_coe, SetLike.mem_coe,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  refine exists_congr fun a ↦ ?_
  rw [← (InnerProductSpace.toDualMap ℝ H).injective.eq_iff, map_smul]
  rfl

/-- The sphere through `x ≠ 0` is not convex, although it is regular at each point by
`clarkeNormalCone_sphere`. -/
theorem not_convex_sphere (hx : x ≠ 0) : ¬Convex ℝ (sphere (0 : H) ‖x‖) := fun h ↦ by
  have h1 := h (x := x) (by simp) (y := -x) (by simp) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp [eq_comm, hx] at h1

end Sphere

end ConvexAnalysis
