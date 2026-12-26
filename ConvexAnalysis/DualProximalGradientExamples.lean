/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.DualProximalGradient
public import ConvexAnalysis.Lasso
public import ConvexAnalysis.LineSearchRates
public import ConvexAnalysis.PolyhedralDuality

/-!
# Projections and total variation denoising by dual proximal gradient methods

The dual proximal gradient methods of `DualProximalGradient.lean` with every step in explicit form:
for `f = ‖· - d‖² / 2`, the projection of `d` onto a polyhedron or onto an intersection of closed
convex sets and the denoising of a signal `d` with a total variation term
[Beck, Sections 12.4 and 12.6][Beck], and for a strongly convex `f`, for example a quadratic, an
`ℓ₁` term behind a linear map.

## Main definitions

* `ConvexAnalysis.rowCLM a`: the map `x ↦ (⟪a k, x⟫)_k`.
* `ConvexAnalysis.edgeDiffCLM a b`: the difference map `(D x) e = x (a e) - x (b e)` of a graph with
  edges from `a e` to `b e`.

## Main statements

* `ConvexAnalysis.projection_polyhedron_rate`, `ConvexAnalysis.projection_polyhedron_rate_fast`: the
  **projection onto a polyhedron** `{x | ∀ k, ⟪a k, x⟫ ≤ β k}`, with
  `ConvexAnalysis.exists_dual_projection_polyhedron` for the dual solution, which exists for every
  nonempty polyhedron.
* `ConvexAnalysis.projection_iInter_tendsto`, `ConvexAnalysis.projection_iInter_tendsto_fast`: the
  **projection onto an intersection** of closed convex sets by projections onto the single sets,
  for every nonempty intersection in a Hilbert space; `ConvexAnalysis.projection_iInter_rate`,
  `ConvexAnalysis.projection_iInter_rate_fast`: the rates, given a dual solution;
  `ConvexAnalysis.exists_dual_projection_iInter`,
  `ConvexAnalysis.exists_dual_projection_iInter_halfSpace`: dual solutions in finite dimension, and
  for half-spaces in every Hilbert space.
* `ConvexAnalysis.l1_comp_rate`, `ConvexAnalysis.l1_comp_rate_fast`: **an `ℓ₁` term behind a linear
  map**, `min f + τ ‖D ·‖₁` for a strongly convex `f`, with
  `ConvexAnalysis.exists_dual_l1` for the dual solution and its size;
  `ConvexAnalysis.strongConvexFun_quadratic`, `ConvexAnalysis.hasSubgradientAt_quadratic_iff`: the
  quadratic `f`.
* `ConvexAnalysis.tv_denoising_rate`, `ConvexAnalysis.tv_denoising_rate_fast`: **total variation
  denoising on a graph** with explicit constants; `ConvexAnalysis.tv_denoising_path_rate`,
  `ConvexAnalysis.tv_denoising_path_rate_fast`: **one-dimensional signals**;
  `ConvexAnalysis.existsUnique_isMinOn_tv`: the minimizer exists and is unique.
* `ConvexAnalysis.tv_denoising_rate_two`, `ConvexAnalysis.tv_denoising_path_rate_two`: the
  accelerated method for two terms, with the edges split into two matchings (even and odd edges of a
  path), and `ConvexAnalysis.prox_mul_sum_abs_edge_of_injective`: the proximal operator for a
  matching.

## Implementation notes

The iterations are written out in the hypotheses, so that they can be compared with a program. Each
is defined by recursion, so the hypotheses can be met for all data. The dual steps are written with
the proximal operator of `g`, as in the book; `ConvexAnalysis.sub_add_inv_mul_min_eq` and
`ConvexAnalysis.sub_add_inv_mul_softThreshold_eq` turn them into projections onto `(-∞, 0]` and
`[-τ, τ]`.

For a polyhedron the condition on relative interiors in the hypotheses of
[Beck, Assumption 12.1][Beck] asks for a point with `⟪a k, x⟫ < β k` for all `k`, which a nonempty
polyhedron need not have. Dual solutions exist all the same
(`ConvexAnalysis.exists_dual_projection_polyhedron`), by polyhedral duality.

For the total variation the dual solutions satisfy `|ys e| ≤ τ`, so with `y 0 = 0` the constants of
the rates depend only on the number of edges, `τ` and the largest degree. A grid with horizontal and
vertical edges has degree at most `4`, so `ConvexAnalysis.tv_denoising_rate_fast` with `L = 8` is
the method of [Beck, Section 12.4.4][Beck] for the anisotropic two-dimensional total variation. The
isotropic one is not covered.

In (12.31) of [Beck, Example 12.22][Beck] the differences of the one-dimensional total variation are
printed with the indices shifted by one, so that `x 0` occurs, which does not exist;
`ConvexAnalysis.tv_denoising_path_rate_two` uses the intended ones.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 12.
* [A. Beck, M. Teboulle, *A fast dual proximal gradient algorithm for convex minimization and
  applications*][BeckTeboulle2014], Oper. Res. Lett. 42 (2014), 1–6.

## Tags

projection onto a polyhedron, projection onto an intersection, total variation, denoising, soft
thresholding, dual proximal gradient method
-/

@[expose] public section

open Set Filter Topology
open scoped Finset
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {d : H}
  {L : ℝ}

/-! ### Projection onto a polyhedron -/

section Polyhedron

variable {κ : Type*} [Fintype κ] {a : κ → H} {β : κ → ℝ}

/-- The map `x ↦ (⟪a k, x⟫)_k` with the rows `a k`. -/
noncomputable def rowCLM (a : κ → H) : H →L[ℝ] EuclideanSpace ℝ κ :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k ↦ innerSL ℝ (a k))

omit [CompleteSpace H] [Fintype κ] in
/-- The coordinates of `ConvexAnalysis.rowCLM`. -/
@[simp]
theorem rowCLM_apply (a : κ → H) (x : H) (k : κ) : rowCLM a x k = ⟪a k, x⟫_ℝ := rfl

/-- The adjoint of `ConvexAnalysis.rowCLM` is `y ↦ ∑ k, y k • a k`. -/
@[simp]
theorem adjoint_rowCLM_apply (a : κ → H) (y : EuclideanSpace ℝ κ) :
    ((rowCLM a)†) y = ∑ k, y k • a k := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [rowCLM_apply, real_inner_smul_left, Real.inner_apply]

omit [CompleteSpace H] in
/-- The sum of the squared row norms is always a possible constant `L`:
`∑ k, ⟪a k, x⟫² ≤ (∑ k, ‖a k‖²) ‖x‖²`. -/
theorem sum_inner_sq_le (a : κ → H) (x : H) :
    ∑ k, ⟪a k, x⟫_ℝ ^ 2 ≤ (∑ k, ‖a k‖ ^ 2) * ‖x‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← mul_pow, ← sq_abs]
  gcongr
  exact abs_real_inner_le_norm _ _

/-- The indicator of `{z | z ≤ β}` as a separable sum. -/
private theorem box_props (β : κ → ℝ) :
    let g : EuclideanSpace ℝ κ → EReal := fun z ↦ ∑ k, convexIndicator (Iic (β k)) (z k)
    ConvexFun g ∧ LowerSemicontinuous g ∧ IsProper g :=
  ⟨convexFun_sum_piLp (fun k ↦ convexFun_convexIndicator_iff.2 (convex_Iic (β k)))
      fun _ x ↦ (convexIndicator_ne_bot _ x).bot_lt,
    lowerSemicontinuous_sum_piLp fun _ ↦ lowerSemicontinuous_convexIndicator_iff.2 isClosed_Iic,
    isProper_sum_piLp fun k ↦ isProper_convexIndicator_iff.2 ⟨β k, le_rfl⟩⟩

private theorem prox_mul_convexIndicator_Iic (hL : 0 < L) (b s : ℝ) :
    prox (fun z ↦ (L : EReal) * convexIndicator (Iic b) z) s = min s b := by
  rw [prox_const_mul_convexIndicator hL]
  refine prox_convexIndicator_eq_of_inner_le (min_le_right _ _) fun y hy ↦ ?_
  rw [Real.inner_apply]
  rcases le_total s b with h | h
  · simp [min_eq_left h]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (show y ≤ b from hy))]

omit [CompleteSpace H] in
/-- The dual step for the projection onto a polyhedron. -/
private theorem dualProxStep_box (hL : 0 < L) (v : EuclideanSpace ℝ κ) (u : H) (k : κ) :
    dualProxStep (fun z : EuclideanSpace ℝ κ ↦ ∑ k, convexIndicator (Iic (β k)) (z k)) (rowCLM a) L
        v u k =
      v k - L⁻¹ * ⟪a k, u⟫_ℝ + L⁻¹ * min (⟪a k, u⟫_ℝ - L * v k) (β k) := by
  have h := dualProxStep_sum (G := fun k ↦ convexIndicator (Iic (β k)))
    (fun k ↦ convexFun_convexIndicator_iff.2 (convex_Iic (β k)))
    (fun k ↦ lowerSemicontinuous_convexIndicator_iff.2 isClosed_Iic)
    (fun k ↦ isProper_convexIndicator_iff.2 ⟨β k, le_rfl⟩) (rowCLM a) hL v u k
  rw [h, prox_mul_convexIndicator_Iic hL]
  simp [smul_eq_mul]

/-- **Dual solutions for the projection onto a polyhedron** `S = {x | ∀ k, ⟪a k, x⟫ ≤ β k}`: if
`S` is not empty, there are multipliers `ys ≤ 0` for the projection `xs = P_S d` with
`xs = ∑ k, ys k • a k + d` and `ys k = 0` for the inactive constraints. No Slater condition is
needed; these are the hypotheses of `ConvexAnalysis.projection_polyhedron_rate`. -/
theorem exists_dual_projection_polyhedron (a : κ → H) (β : κ → ℝ) (d : H)
    (hne : {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k}.Nonempty) :
    ∃ (ys : EuclideanSpace ℝ κ) (xs : H),
      xs = prox (convexIndicator {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k}) d ∧ (∀ k, ys k ≤ 0) ∧
        (∀ k, ys k * (⟪a k, xs⟫_ℝ - β k) = 0) ∧ (∀ k, ⟪a k, xs⟫_ℝ ≤ β k) ∧
          xs = ∑ k, ys k • a k + d := by
  set S := {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k} with hS
  have hSeq : S = ⋂ k, {x | ⟪a k, x⟫_ℝ ≤ β k} := by
    ext x
    simp [hS]
  have hconv : Convex ℝ S := hSeq ▸ convex_iInter fun k ↦
    convex_halfSpace_le (innerSL ℝ (a k)).toLinearMap.isLinear (β k)
  have hcl : IsClosed S := hSeq ▸ isClosed_iInter fun k ↦
    isClosed_le (by fun_prop) continuous_const
  obtain ⟨h1, h2⟩ := (Convex.prox_convexIndicator_eq_iff hconv hcl hne (x := d)).1 rfl
  set p := prox (convexIndicator S) d
  have h3 : d - p ∈ normalCone S p := mem_normalCone.2 ⟨h1, h2⟩
  rw [normalCone_polyhedron a β h1] at h3
  obtain ⟨μ, h4, h5, h6⟩ := h3
  refine ⟨WithLp.toLp 2 fun k ↦ -μ k, p, rfl, fun k ↦ neg_nonpos.2 (h4 k), fun k ↦ ?_, h1, ?_⟩
  · simp [h5 k]
  · simp only [neg_smul, Finset.sum_neg_distrib, h6]
    abel

omit [CompleteSpace H] in
/-- Multipliers as in `ConvexAnalysis.exists_dual_projection_polyhedron` form a dual solution. -/
private theorem hasSubgradientAt_box {ys : EuclideanSpace ℝ κ} {xs : H} (hys : ∀ k, ys k ≤ 0)
    (hc : ∀ k, ys k * (⟪a k, xs⟫_ℝ - β k) = 0) (hxs : ∀ k, ⟪a k, xs⟫_ℝ ≤ β k) :
    HasSubgradientAt (fun z : EuclideanSpace ℝ κ ↦ ∑ k, convexIndicator (Iic (β k)) (z k)) (-ys)
      (rowCLM a xs) := by
  refine hasSubgradientAt_sum_piLp fun k ↦ ?_
  rw [← mem_subdifferential, subdifferential_convexIndicator]
  refine mem_normalCone.2 ⟨hxs k, fun z hz ↦ ?_⟩
  rw [Real.inner_apply, rowCLM_apply, PiLp.neg_apply]
  nlinarith [mul_nonneg (neg_nonneg.2 (hys k)) (sub_nonneg.2 (show z ≤ β k from hz)), hc k]

omit [CompleteSpace H] in
private theorem sq_div_one_le_of_rows (hL0 : 0 ≤ L)
    (hL : ∀ x, ∑ k, ⟪a k, x⟫_ℝ ^ 2 ≤ L * ‖x‖ ^ 2) : ‖rowCLM a‖ ^ 2 / 1 ≤ L := by
  rw [div_one]
  refine opNorm_sq_le_of_forall_norm_sq_le hL0 fun x ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact hL x

omit [CompleteSpace H] in
/-- A point with multipliers as in `ConvexAnalysis.exists_dual_projection_polyhedron` is the
projection. -/
private theorem prox_convexIndicator_polyhedron_eq {ys : EuclideanSpace ℝ κ} {xs : H}
    (hys : ∀ k, ys k ≤ 0) (hc : ∀ k, ys k * (⟪a k, xs⟫_ℝ - β k) = 0)
    (hxs : ∀ k, ⟪a k, xs⟫_ℝ ≤ β k) (hxd : xs = ∑ k, ys k • a k + d) :
    prox (convexIndicator {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k}) d = xs := by
  refine prox_convexIndicator_eq_of_inner_le hxs fun z hz ↦ ?_
  rw [show d - xs = ∑ k, -ys k • a k by
    simp only [neg_smul, Finset.sum_neg_distrib]
    nth_rw 1 [hxd]
    abel, inner_sum]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  rw [real_inner_smul_right, inner_sub_left, real_inner_comm (a k), real_inner_comm (a k)]
  nlinarith [mul_nonneg (neg_nonneg.2 (hys k)) (sub_nonneg.2 (hz k)), hc k]

/-- **The dual step for the projection onto a polyhedron is a projected gradient step**: for `L > 0`
the step of `ConvexAnalysis.projection_polyhedron_rate` is `min 0 (y - (s - β) / L)`, where
`s = ⟪a k, x⟫`. -/
theorem sub_add_inv_mul_min_eq (hL : 0 < L) (y s β : ℝ) :
    y - L⁻¹ * s + L⁻¹ * min (s - L * y) β = min 0 (y - L⁻¹ * (s - β)) := by
  have h1 : L⁻¹ * (L * y) = y := inv_mul_cancel_left₀ hL.ne' y
  rw [mul_min_of_nonneg _ _ (inv_nonneg.2 hL.le), ← min_add_add_left]
  congr 1
  · rw [mul_sub, h1]
    ring
  · ring

/-- **Projection onto a polyhedron by the dual proximal gradient method**
([Beck, Section 12.4.1][Beck], Algorithm 1 there): for `S = {x | ∀ k, ⟪a k, x⟫ ≤ β k}` and `L > 0`
with `∑ k, ⟪a k, x⟫² ≤ L ‖x‖²` (for example `L = ∑ k, ‖a k‖²`, `ConvexAnalysis.sum_inner_sq_le`),
the iteration `x n = ∑ k, y n k • a k + d`,
`y (n + 1) k = y n k - ⟪a k, x n⟫ / L + min (⟪a k, x n⟫ - L y n k) (β k) / L` satisfies
`‖x (n + 1) - xs‖² ≤ L ‖y 0 - ys‖² / (n + 1)` for multipliers `ys` and `xs` as in
`ConvexAnalysis.exists_dual_projection_polyhedron`, which exist if `S` is not empty; `xs` is the
projection of `d` onto `S`. A simpler form of the step is `ConvexAnalysis.sub_add_inv_mul_min_eq`.
-/
theorem projection_polyhedron_rate (hL0 : 0 < L) (hL : ∀ x, ∑ k, ⟪a k, x⟫_ℝ ^ 2 ≤ L * ‖x‖ ^ 2)
    {x : ℕ → H} {y : ℕ → EuclideanSpace ℝ κ} (hx : ∀ n, x n = ∑ k, y n k • a k + d)
    (hy : ∀ n k, y (n + 1) k =
      y n k - L⁻¹ * ⟪a k, x n⟫_ℝ + L⁻¹ * min (⟪a k, x n⟫_ℝ - L * y n k) (β k))
    {ys : EuclideanSpace ℝ κ} {xs : H} (hys : ∀ k, ys k ≤ 0)
    (hc : ∀ k, ys k * (⟪a k, xs⟫_ℝ - β k) = 0) (hxs : ∀ k, ⟪a k, xs⟫_ℝ ≤ β k)
    (hxd : xs = ∑ k, ys k • a k + d) :
    prox (convexIndicator {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k}) d = xs ∧ ∀ n : ℕ,
      ‖x (n + 1) - xs‖ ^ 2 ≤ L * ‖y 0 - ys‖ ^ 2 / (n + 1) := by
  refine ⟨prox_convexIndicator_polyhedron_eq hys hc hxs hxd, fun n ↦ ?_⟩
  obtain ⟨hg, hglsc, -⟩ := box_props β
  have hrun : IsDualProxGradRun (fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal))
      (fun z : EuclideanSpace ℝ κ ↦ ∑ k, convexIndicator (Iic (β k)) (z k)) (rowCLM a) L x y :=
    ⟨fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by simpa using hx n), fun n ↦ by
      ext k
      rw [hy, dualProxStep_box hL0]⟩
  simpa using hrun.norm_sub_sq_le (strongConvexFun_norm_sub_sq_div_two d) one_pos
    (lowerSemicontinuous_norm_sub_sq_div_two d) hg hglsc hL0 (sq_div_one_le_of_rows hL0.le hL)
    (hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by simpa using hxd))
    (hasSubgradientAt_box hys hc hxs) n

/-- **Projection onto a polyhedron by the fast dual proximal gradient method**
([Beck, Section 12.4.1][Beck], Algorithm 2 there): compare
`ConvexAnalysis.projection_polyhedron_rate`; the bound is `4 L ‖y 0 - ys‖² / (n + 2)²`. -/
theorem projection_polyhedron_rate_fast (hL0 : 0 < L)
    (hL : ∀ x, ∑ k, ⟪a k, x⟫_ℝ ^ 2 ≤ L * ‖x‖ ^ 2) {t : ℕ → ℝ} {x u : ℕ → H}
    {y w : ℕ → EuclideanSpace ℝ κ} (ht0 : t 0 = 1)
    (ht : ∀ n, t (n + 1) = (1 + √(1 + 4 * t n ^ 2)) / 2) (hw0 : w 0 = y 0)
    (hu : ∀ n, u n = ∑ k, w n k • a k + d)
    (hy : ∀ n k, y (n + 1) k =
      w n k - L⁻¹ * ⟪a k, u n⟫_ℝ + L⁻¹ * min (⟪a k, u n⟫_ℝ - L * w n k) (β k))
    (hw : ∀ n, w (n + 1) = y (n + 1) + ((t n - 1) / t (n + 1)) • (y (n + 1) - y n))
    (hx : ∀ n, x n = ∑ k, y n k • a k + d)
    {ys : EuclideanSpace ℝ κ} {xs : H} (hys : ∀ k, ys k ≤ 0)
    (hc : ∀ k, ys k * (⟪a k, xs⟫_ℝ - β k) = 0) (hxs : ∀ k, ⟪a k, xs⟫_ℝ ≤ β k)
    (hxd : xs = ∑ k, ys k • a k + d) :
    prox (convexIndicator {x | ∀ k, ⟪a k, x⟫_ℝ ≤ β k}) d = xs ∧ ∀ n : ℕ,
      ‖x (n + 1) - xs‖ ^ 2 ≤ 4 * L * ‖y 0 - ys‖ ^ 2 / ((n : ℝ) + 2) ^ 2 := by
  refine ⟨prox_convexIndicator_polyhedron_eq hys hc hxs hxd, fun n ↦ ?_⟩
  obtain ⟨hg, hglsc, -⟩ := box_props β
  have hrun : IsFastDualProxGradRun (fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal))
      (fun z : EuclideanSpace ℝ κ ↦ ∑ k, convexIndicator (Iic (β k)) (z k)) (rowCLM a) L t u y w :=
    ⟨hw0, fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by simpa using hu n), fun n ↦ by
      ext k
      rw [hy, dualProxStep_box hL0], hw⟩
  simpa using hrun.norm_sub_sq_le (x := x)
    (fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by simpa using hx n)) ht0 ht
    (strongConvexFun_norm_sub_sq_div_two d) one_pos
    (lowerSemicontinuous_norm_sub_sq_div_two d) hg hglsc hL0 (sq_div_one_le_of_rows hL0.le hL)
    (hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by simpa using hxd))
    (hasSubgradientAt_box hys hc hxs) n

end Polyhedron

/-! ### Projection onto an intersection of convex sets -/

section Intersection

variable {ι : Type*} [Fintype ι] {C : ι → Set H}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The minimizer of `‖· - d‖² / 2 + ∑ i, ι_{C i}` is the projection of `d` onto `⋂ i, C i`. -/
private theorem isMinOn_add_sum_convexIndicator {p : H} (hp : p ∈ ⋂ i, C i)
    (hmin : IsProxAt (convexIndicator (⋂ i, C i)) p d) :
    IsMinOn (fun z ↦ ((‖z - d‖ ^ 2 / 2 : ℝ) : EReal) + ∑ i, convexIndicator (C i) z) univ p ∧
      ((‖p - d‖ ^ 2 / 2 : ℝ) : EReal) + ∑ i, convexIndicator (C i) p < ⊤ := by
  have h1 : ∀ z, z ∈ ⋂ i, C i → ∑ i, convexIndicator (C i) z = 0 := fun z hz ↦
    Finset.sum_eq_zero fun i _ ↦ convexIndicator_of_mem (mem_iInter.1 hz i)
  refine ⟨fun z _ ↦ ?_, by rw [h1 p hp, add_zero]; exact EReal.coe_lt_top _⟩
  by_cases hz : z ∈ ⋂ i, C i
  · have h := hmin z
    rw [convexIndicator_of_mem hp, convexIndicator_of_mem hz, zero_add, zero_add] at h
    simpa only [mem_ofPred_eq, h1 p hp, h1 z hz, add_zero] using h
  · obtain ⟨i, hi⟩ : ∃ i, z ∉ C i := by simpa using hz
    have h2 : (⊤ : EReal) ≤ ∑ i, convexIndicator (C i) z := by
      rw [← convexIndicator_of_notMem hi]
      exact Finset.single_le_sum (fun j _ ↦ convexIndicator_nonneg _ _) (Finset.mem_univ i)
    change _ ≤ ((‖z - d‖ ^ 2 / 2 : ℝ) : EReal) + ∑ i, convexIndicator (C i) z
    rw [top_le_iff.1 h2, EReal.coe_add_top]
    exact le_top

/-- **Projection onto an intersection by the dual proximal gradient method**
([Beck, Section 12.4.2][Beck], Algorithm 3 there): for closed convex sets `C i` with
`⋂ i, C i ≠ ∅` and `L` at least the number of sets, the iteration `x n = ∑ i, y n i + d`,
`y (n + 1) i = y n i - x n / L + P_{C i} (x n - L y n i) / L`, which projects only onto the single
sets, converges in norm to the projection of `d` onto the intersection. [Beck] asks for a common
point of the relative interiors, which is used only for a rate
(`ConvexAnalysis.projection_iInter_rate`). -/
theorem projection_iInter_tendsto (hC : ∀ i, Convex ℝ (C i)) (hcl : ∀ i, IsClosed (C i))
    (hne : (⋂ i, C i).Nonempty) (hL0 : 0 < L) (hL : Fintype.card ι ≤ L) {x : ℕ → H}
    {y : ℕ → PiLp 2 fun _ : ι ↦ H} (hx : ∀ n, x n = ∑ i, y n i + d)
    (hy : ∀ n i, y (n + 1) i =
      y n i - L⁻¹ • x n + L⁻¹ • prox (convexIndicator (C i)) (x n - L • y n i)) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (⋂ i, C i)) d)) := by
  have hi : ∀ i, (C i).Nonempty := fun i ↦ hne.mono (iInter_subset C i)
  have hG := fun i ↦ convexFun_convexIndicator_iff.2 (hC i)
  have hGlsc := fun i ↦ lowerSemicontinuous_convexIndicator_iff.2 (hcl i)
  have hGp := fun i ↦ isProper_convexIndicator_iff.2 (hi i)
  have hrun := (isDualProxGradRun_diagCLM_iff
    (f := fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal)) hG hGlsc hGp hL0 (x := x) (y := y)).2
    ⟨fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (hx n), fun n i ↦ by
      rw [hy, prox_const_mul_convexIndicator hL0]⟩
  obtain ⟨h1, h2⟩ := isMinOn_add_sum_convexIndicator (d := d)
    (Convex.prox_convexIndicator_mem (convex_iInter hC) (isClosed_iInter hcl) hne d)
    (Convex.isProxAt_prox_convexIndicator (convex_iInter hC) (isClosed_iInter hcl) d)
  exact hrun.tendsto (strongConvexFun_norm_sub_sq_div_two d) one_pos
    (lowerSemicontinuous_norm_sub_sq_div_two d)
    (convexFun_sum_piLp hG fun i ↦ (hGp i).bot_lt) (lowerSemicontinuous_sum_piLp hGlsc)
    (isProper_sum_piLp hGp) hL0 (by rw [div_one]; exact norm_diagCLM_sq_le.trans hL) h1 h2

/-- **Projection onto an intersection by the fast dual proximal gradient method**
([Beck, Section 12.4.2][Beck], Algorithm 4 there): convergence as in
`ConvexAnalysis.projection_iInter_tendsto`, with only `⋂ i, C i ≠ ∅`. -/
theorem projection_iInter_tendsto_fast (hC : ∀ i, Convex ℝ (C i)) (hcl : ∀ i, IsClosed (C i))
    (hne : (⋂ i, C i).Nonempty) (hL0 : 0 < L) (hL : Fintype.card ι ≤ L) {t : ℕ → ℝ} {x u : ℕ → H}
    {y w : ℕ → PiLp 2 fun _ : ι ↦ H} (ht0 : t 0 = 1)
    (ht : ∀ n, t (n + 1) = (1 + √(1 + 4 * t n ^ 2)) / 2) (hw0 : w 0 = y 0)
    (hu : ∀ n, u n = ∑ i, w n i + d)
    (hy : ∀ n i, y (n + 1) i =
      w n i - L⁻¹ • u n + L⁻¹ • prox (convexIndicator (C i)) (u n - L • w n i))
    (hw : ∀ n, w (n + 1) = y (n + 1) + ((t n - 1) / t (n + 1)) • (y (n + 1) - y n))
    (hx : ∀ n, x n = ∑ i, y n i + d) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (⋂ i, C i)) d)) := by
  have hi : ∀ i, (C i).Nonempty := fun i ↦ hne.mono (iInter_subset C i)
  have hG := fun i ↦ convexFun_convexIndicator_iff.2 (hC i)
  have hGlsc := fun i ↦ lowerSemicontinuous_convexIndicator_iff.2 (hcl i)
  have hGp := fun i ↦ isProper_convexIndicator_iff.2 (hi i)
  have hrun := (isFastDualProxGradRun_diagCLM_iff
    (f := fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal)) hG hGlsc hGp hL0 (t := t) (u := u) (y := y)
    (w := w)).2 ⟨hw0, fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (hu n), fun n i ↦ by
      rw [hy, prox_const_mul_convexIndicator hL0], hw⟩
  obtain ⟨h1, h2⟩ := isMinOn_add_sum_convexIndicator (d := d)
    (Convex.prox_convexIndicator_mem (convex_iInter hC) (isClosed_iInter hcl) hne d)
    (Convex.isProxAt_prox_convexIndicator (convex_iInter hC) (isClosed_iInter hcl) d)
  exact hrun.tendsto (x := x)
    (fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by simpa using hx n)) ht0 ht
    (strongConvexFun_norm_sub_sq_div_two d) one_pos
    (lowerSemicontinuous_norm_sub_sq_div_two d)
    (convexFun_sum_piLp hG fun i ↦ (hGp i).bot_lt) (lowerSemicontinuous_sum_piLp hGlsc)
    (isProper_sum_piLp hGp) hL0 (by rw [div_one]; exact norm_diagCLM_sq_le.trans hL) h1 h2

omit [CompleteSpace H] in
/-- A point with dual blocks in the normal cones is the projection onto the intersection. -/
private theorem prox_convexIndicator_iInter_eq {xs : H} {ys : PiLp 2 fun _ : ι ↦ H}
    (hxs : xs = ∑ i, ys i + d) (hys : ∀ i, -ys i ∈ normalCone (C i) xs) :
    prox (convexIndicator (⋂ i, C i)) d = xs := by
  refine prox_convexIndicator_eq_of_inner_le
    (mem_iInter.2 fun i ↦ (mem_normalCone.1 (hys i)).1) fun z hz ↦ ?_
  rw [show d - xs = ∑ i, -ys i by rw [hxs, Finset.sum_neg_distrib]; abel, inner_sum]
  exact Finset.sum_nonpos fun i _ ↦ (mem_normalCone.1 (hys i)).2 z (mem_iInter.1 hz i)

/-- **Rate for the projection onto an intersection** (part of [Beck, Section 12.4.2][Beck],
Algorithm 3 there), for the iteration of `ConvexAnalysis.projection_iInter_tendsto`: if
`xs = ∑ i, ys i + d` with `-ys i` in the normal cone of `C i` at `xs`, then `xs` is the projection
of `d` onto the intersection and `‖x (n + 1) - xs‖² ≤ L ∑ i, ‖y 0 i - ys i‖² / (n + 1)`. Such `ys`
exist if the relative interiors have a common point
(`ConvexAnalysis.exists_dual_projection_iInter`), and for half-spaces whenever the intersection is
not empty (`ConvexAnalysis.exists_dual_projection_iInter_halfSpace`). -/
theorem projection_iInter_rate (hC : ∀ i, Convex ℝ (C i)) (hcl : ∀ i, IsClosed (C i))
    (hL0 : 0 < L) (hL : Fintype.card ι ≤ L) {x : ℕ → H} {y : ℕ → PiLp 2 fun _ : ι ↦ H}
    (hx : ∀ n, x n = ∑ i, y n i + d)
    (hy : ∀ n i, y (n + 1) i =
      y n i - L⁻¹ • x n + L⁻¹ • prox (convexIndicator (C i)) (x n - L • y n i))
    {xs : H} {ys : PiLp 2 fun _ : ι ↦ H} (hxs : xs = ∑ i, ys i + d)
    (hys : ∀ i, -ys i ∈ normalCone (C i) xs) :
    prox (convexIndicator (⋂ i, C i)) d = xs ∧ ∀ n : ℕ,
      ‖x (n + 1) - xs‖ ^ 2 ≤ L * (∑ i, ‖y 0 i - ys i‖ ^ 2) / (n + 1) := by
  have hG := fun i ↦ convexFun_convexIndicator_iff.2 (hC i)
  have hGlsc := fun i ↦ lowerSemicontinuous_convexIndicator_iff.2 (hcl i)
  have hGp := fun i ↦ isProper_convexIndicator_iff.2 ⟨xs, (mem_normalCone.1 (hys i)).1⟩
  have hrun := (isDualProxGradRun_diagCLM_iff
    (f := fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal)) hG hGlsc hGp hL0 (x := x) (y := y)).2
    ⟨fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (hx n), fun n i ↦ by
      rw [hy, prox_const_mul_convexIndicator hL0]⟩
  refine ⟨prox_convexIndicator_iInter_eq hxs hys, fun n ↦ ?_⟩
  simpa using hrun.norm_sub_sq_le_sum (strongConvexFun_norm_sub_sq_div_two d) one_pos
    (lowerSemicontinuous_norm_sub_sq_div_two d) hG hGlsc hL0 (by rwa [div_one])
    (hasSubgradientAt_norm_sub_sq_div_two_iff.2 hxs) (fun i ↦ by
      rw [← mem_subdifferential, subdifferential_convexIndicator]
      exact hys i) n

/-- **Fast rate for the projection onto an intersection** (part of [Beck, Section 12.4.2][Beck],
Algorithm 4 there), for the iteration of `ConvexAnalysis.projection_iInter_tendsto_fast` and `xs`,
`ys` as in `ConvexAnalysis.projection_iInter_rate`:
`‖x (n + 1) - xs‖² ≤ 4 L ∑ i, ‖y 0 i - ys i‖² / (n + 2)²`. -/
theorem projection_iInter_rate_fast (hC : ∀ i, Convex ℝ (C i)) (hcl : ∀ i, IsClosed (C i))
    (hL0 : 0 < L) (hL : Fintype.card ι ≤ L) {t : ℕ → ℝ} {x u : ℕ → H}
    {y w : ℕ → PiLp 2 fun _ : ι ↦ H} (ht0 : t 0 = 1)
    (ht : ∀ n, t (n + 1) = (1 + √(1 + 4 * t n ^ 2)) / 2) (hw0 : w 0 = y 0)
    (hu : ∀ n, u n = ∑ i, w n i + d)
    (hy : ∀ n i, y (n + 1) i =
      w n i - L⁻¹ • u n + L⁻¹ • prox (convexIndicator (C i)) (u n - L • w n i))
    (hw : ∀ n, w (n + 1) = y (n + 1) + ((t n - 1) / t (n + 1)) • (y (n + 1) - y n))
    (hx : ∀ n, x n = ∑ i, y n i + d) {xs : H} {ys : PiLp 2 fun _ : ι ↦ H}
    (hxs : xs = ∑ i, ys i + d) (hys : ∀ i, -ys i ∈ normalCone (C i) xs) :
    prox (convexIndicator (⋂ i, C i)) d = xs ∧ ∀ n : ℕ,
      ‖x (n + 1) - xs‖ ^ 2 ≤ 4 * L * (∑ i, ‖y 0 i - ys i‖ ^ 2) / ((n : ℝ) + 2) ^ 2 := by
  have hG := fun i ↦ convexFun_convexIndicator_iff.2 (hC i)
  have hGlsc := fun i ↦ lowerSemicontinuous_convexIndicator_iff.2 (hcl i)
  have hGp := fun i ↦ isProper_convexIndicator_iff.2 ⟨xs, (mem_normalCone.1 (hys i)).1⟩
  have hrun := (isFastDualProxGradRun_diagCLM_iff
    (f := fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal)) hG hGlsc hGp hL0 (t := t) (u := u) (y := y)
    (w := w)).2 ⟨hw0, fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (hu n), fun n i ↦ by
      rw [hy, prox_const_mul_convexIndicator hL0], hw⟩
  refine ⟨prox_convexIndicator_iInter_eq hxs hys, fun n ↦ ?_⟩
  simpa using hrun.norm_sub_sq_le_sum (x := x)
    (fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (hx n)) ht0 ht
    (strongConvexFun_norm_sub_sq_div_two d) one_pos (lowerSemicontinuous_norm_sub_sq_div_two d)
    hG hGlsc hL0 (by rwa [div_one]) (hasSubgradientAt_norm_sub_sq_div_two_iff.2 hxs) (fun i ↦ by
      rw [← mem_subdifferential, subdifferential_convexIndicator]
      exact hys i) n

/-- **Dual solutions for the projection onto an intersection of half-spaces**
`C i = {x | ⟪a i, x⟫ ≤ β i}`: if the intersection is not empty, the projection of `d` is
`∑ i, ys i + d` with `-ys i` in the normal cone of `C i` at it, in every Hilbert space and without
a condition on relative interiors. With `ConvexAnalysis.projection_iInter_rate_fast` this gives the
rate for the second method of [Beck, Example 12.11][Beck], which projects onto the single
half-spaces and has `L = |ι|`. -/
theorem exists_dual_projection_iInter_halfSpace (a : ι → H) (β : ι → ℝ) (d : H)
    (hne : (⋂ i, {x | ⟪a i, x⟫_ℝ ≤ β i}).Nonempty) :
    ∃ ys : PiLp 2 fun _ : ι ↦ H,
      prox (convexIndicator (⋂ i, {x | ⟪a i, x⟫_ℝ ≤ β i})) d = ∑ i, ys i + d ∧
        ∀ i, -ys i ∈ normalCone {x | ⟪a i, x⟫_ℝ ≤ β i}
          (prox (convexIndicator (⋂ i, {x | ⟪a i, x⟫_ℝ ≤ β i})) d) := by
  have hS : (⋂ i, {x | ⟪a i, x⟫_ℝ ≤ β i}) = {x | ∀ i, ⟪a i, x⟫_ℝ ≤ β i} := by
    ext x
    simp
  rw [hS] at hne ⊢
  obtain ⟨ys, xs, h1, h2, h3, h4, h5⟩ := exists_dual_projection_polyhedron a β d hne
  rw [← h1]
  refine ⟨WithLp.toLp 2 fun i ↦ ys i • a i, h5, fun i ↦ mem_normalCone.2 ⟨h4 i, fun z hz ↦ ?_⟩⟩
  rw [← neg_smul, real_inner_smul_right, inner_sub_left, real_inner_comm (a i),
    real_inner_comm (a i)]
  nlinarith [mul_nonneg (neg_nonneg.2 (h2 i)) (sub_nonneg.2 (show ⟪a i, z⟫_ℝ ≤ β i from hz)), h3 i]

omit [CompleteSpace H] in
/-- **Dual solutions for the projection onto an intersection** in finite dimension: if the relative
interiors of the closed convex sets `C i` have a common point (the condition of
[Beck, Section 12.4.2][Beck]), then the projection `xs` of `d` onto `⋂ i, C i` is
`∑ i, ys i + d` with `-ys i` in the normal cone of `C i` at `xs`. -/
theorem exists_dual_projection_iInter [FiniteDimensional ℝ H] (hC : ∀ i, Convex ℝ (C i))
    (hcl : ∀ i, IsClosed (C i)) (hri : (⋂ i, intrinsicInterior ℝ (C i)).Nonempty) (d : H) :
    ∃ ys : PiLp 2 fun _ : ι ↦ H,
      prox (convexIndicator (⋂ i, C i)) d = ∑ i, ys i + d ∧
        ∀ i, -ys i ∈ normalCone (C i) (prox (convexIndicator (⋂ i, C i)) d) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  obtain ⟨z, hz⟩ := hri
  rw [mem_iInter] at hz
  have hne : (⋂ i, C i).Nonempty := ⟨z, mem_iInter.2 fun i ↦ intrinsicInterior_subset (hz i)⟩
  obtain ⟨h1, h2⟩ := isMinOn_add_sum_convexIndicator (d := d)
    (Convex.prox_convexIndicator_mem (convex_iInter hC) (isClosed_iInter hcl) hne d)
    (Convex.isProxAt_prox_convexIndicator (convex_iInter hC) (isClosed_iInter hcl) d)
  set p := prox (convexIndicator (⋂ i, C i)) d
  have hF : (fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal)) + ∑ i, convexIndicator (C i) =
      fun z ↦ ((‖z - d‖ ^ 2 / 2 : ℝ) : EReal) + ∑ i, convexIndicator (C i) z := by
    funext z
    rw [Pi.add_apply, Finset.sum_apply]
  obtain ⟨ys, h3, h4⟩ := exists_dual_of_intrinsicInterior
    (f := fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal)) (G := fun i ↦ convexIndicator (C i))
    ((strongConvexFun_norm_sub_sq_div_two d).convexFun zero_le_one)
    (lowerSemicontinuous_norm_sub_sq_div_two d) (fun i ↦ convexFun_convexIndicator_iff.2 (hC i))
    (fun i ↦ lowerSemicontinuous_convexIndicator_iff.2 (hcl i)) (z := z) (x := p)
    (by
      have h : effectiveDomain (fun x ↦ ((‖x - d‖ ^ 2 / 2 : ℝ) : EReal)) = univ :=
        eq_univ_of_forall fun x ↦ EReal.coe_lt_top _
      rw [h]
      exact interior_subset_intrinsicInterior (by simp))
    (fun i ↦ by rw [effectiveDomain_convexIndicator]; exact hz i) (by
      rw [hF, hasSubgradientAt_zero_iff]
      refine ⟨h2, ?_, h1⟩
      exact EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, EReal.bot_lt_zero.trans_le
        (Finset.sum_nonneg fun i _ ↦ convexIndicator_nonneg _ _)⟩)
  refine ⟨ys, hasSubgradientAt_norm_sub_sq_div_two_iff.1 h3, fun i ↦ ?_⟩
  rw [← subdifferential_convexIndicator]
  exact h4 i

end Intersection

/-! ### An `ℓ₁` term behind a linear map -/

section L1

variable {κ : Type*} [Fintype κ] {f : H → EReal} {D : H →L[ℝ] EuclideanSpace ℝ κ} {xs : H}
  {σ τ : ℝ}

private theorem l1_props (hτ : 0 ≤ τ) :
    let g : EuclideanSpace ℝ κ → EReal := fun z ↦ ((τ * ∑ e, |z e| : ℝ) : EReal)
    ConvexFun g ∧ LowerSemicontinuous g ∧ IsProper g :=
  ⟨convexFun_coe_iff.2 (convexOn_mul_sum_abs hτ),
    lowerSemicontinuous_coe_iff.2 (continuous_mul_sum_abs τ).lowerSemicontinuous,
    isProper_coe _⟩

/-- **Dual solutions for `f + τ ‖D ·‖₁`** and their size: for a proper convex `f`, a continuous
linear map `D` into `ℝ^κ` and a minimizer `xs` of `f + τ ‖D ·‖₁` there is a `ys` with
`D† ys ∈ ∂f xs` and `-ys ∈ ∂(τ ‖·‖₁) (D xs)`, and `‖ys‖² ≤ |κ| τ²`. No qualification condition is
needed, because the `ℓ₁` norm is continuous. -/
theorem exists_dual_l1 (hf : ConvexFun f) (hfp : IsProper f) (hτ : 0 ≤ τ)
    (D : H →L[ℝ] EuclideanSpace ℝ κ)
    (hmin : IsMinOn (fun z ↦ f z + ((τ * ∑ e, |D z e| : ℝ) : EReal)) univ xs) :
    ∃ ys : EuclideanSpace ℝ κ, HasSubgradientAt f ((D†) ys) xs ∧
      HasSubgradientAt (fun z : EuclideanSpace ℝ κ ↦ ((τ * ∑ e, |z e| : ℝ) : EReal)) (-ys) (D xs) ∧
        ‖ys‖ ^ 2 ≤ Fintype.card κ * τ ^ 2 := by
  obtain ⟨hg, -, -⟩ := l1_props (κ := κ) hτ
  obtain ⟨x₀, hx₀⟩ := hfp.nonempty_effectiveDomain
  have hc := (continuous_mul_sum_abs (ι := κ) τ).tendsto (D x₀)
  have hev : ∀ᶠ z in 𝓝 (D x₀), ((τ * ∑ e, |z e| : ℝ) : EReal) ≤
      ((τ * ∑ e, |D x₀ e| + 1 : ℝ) : EReal) := by
    filter_upwards [hc.eventually_lt_const (lt_add_one _)] with z hz
    exact EReal.coe_le_coe_iff.2 hz.le
  obtain ⟨w, hw, hw'⟩ := (isMinOn_add_comp_iff hf hg D hx₀ hev (x := xs)
    (EReal.bot_lt_add_iff.2 ⟨hfp.bot_lt _, EReal.bot_lt_coe _⟩)).1 hmin
  refine ⟨-w, by simpa using hw', by simpa using hw, ?_⟩
  rw [norm_neg, EuclideanSpace.real_norm_sq_eq, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun e _ ↦
    sq_le_sq' (abs_le.1 (hasSubgradientAt_mul_sum_abs_iff.1 hw e).1).1
      (abs_le.1 (hasSubgradientAt_mul_sum_abs_iff.1 hw e).1).2

private theorem prox_mul_l1 (hL : 0 < L) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ κ) :
    prox (fun z : EuclideanSpace ℝ κ ↦ (L : EReal) * ((τ * ∑ e, |z e| : ℝ) : EReal)) z =
      WithLp.toLp 2 fun e ↦ softThreshold (L * τ) (z e) := by
  rw [← prox_mul_sum_abs (mul_nonneg hL.le hτ)]
  congr 1
  funext z
  rw [← EReal.coe_mul, mul_assoc]

/-- **The dual step for an `ℓ₁` term is a clamp**: for `L > 0` and `τ ≥ 0` the step of
`ConvexAnalysis.l1_comp_rate` is `max (-τ) (min τ (y - δ / L))`, the projection of `y - δ / L` onto
`[-τ, τ]`, where `δ = D x e`. -/
theorem sub_add_inv_mul_softThreshold_eq (hL : 0 < L) (hτ : 0 ≤ τ) (y δ : ℝ) :
    y - L⁻¹ * δ + L⁻¹ * softThreshold (L * τ) (δ - L * y) =
      max (-τ) (min τ (y - L⁻¹ * δ)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = L⁻¹ * (δ - L * y) := ⟨_, rfl⟩
  have h1 : δ - L * y = L * c := by rw [hc, mul_inv_cancel_left₀ hL.ne']
  have h2 : y - L⁻¹ * δ = -c := by
    rw [hc, mul_sub, inv_mul_cancel_left₀ hL.ne', neg_sub]
  rw [softThreshold, h1, h2, ← mul_min_of_nonneg _ _ hL.le, ← mul_neg,
    ← mul_max_of_nonneg _ _ hL.le, ← mul_sub, inv_mul_cancel_left₀ hL.ne']
  rcases le_total c τ with h | h <;> rcases le_total (-τ) c with h' | h' <;>
    rcases le_total τ (-c) with h'' | h'' <;> simp [h, h', h''] <;> grind

/-- **The dual proximal gradient method for `f + τ ‖D ·‖₁`**, special case of
[Beck, Theorem 12.8][Beck]: for a `σ`-strongly convex lower semicontinuous `f` and `L ≥ ‖D‖² / σ`,
let `x n` maximize `⟪·, D† (y n)⟫ - f` and
`y (n + 1) e = y n e - δ / L + S_{L τ} (δ - L y n e) / L` with `δ = D (x n) e` and soft
thresholding `S`, from `y 0 = 0`. Then `‖x (n + 1) - xs‖² ≤ L |κ| τ² / (σ (n + 1))` for the
minimizer `xs`. The constant is explicit because of the bound in `ConvexAnalysis.exists_dual_l1`.
The subproblem for a quadratic `f` is `ConvexAnalysis.hasSubgradientAt_quadratic_iff`; a simpler
form of the step is `ConvexAnalysis.sub_add_inv_mul_softThreshold_eq`. -/
theorem l1_comp_rate (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f)
    (hτ : 0 ≤ τ) (hL0 : 0 < L) (hL : ‖D‖ ^ 2 / σ ≤ L) {x : ℕ → H} {y : ℕ → EuclideanSpace ℝ κ}
    (hy0 : y 0 = 0) (hx : ∀ n, HasSubgradientAt f ((D†) (y n)) (x n))
    (hy : ∀ n e, y (n + 1) e = y n e - L⁻¹ * D (x n) e +
      L⁻¹ * softThreshold (L * τ) (D (x n) e - L * y n e))
    (hxs : IsMinOn (fun z ↦ f z + ((τ * ∑ e, |D z e| : ℝ) : EReal)) univ xs) (n : ℕ) :
    ‖x (n + 1) - xs‖ ^ 2 ≤ L * (Fintype.card κ * τ ^ 2) / (σ * (n + 1)) := by
  obtain ⟨hg, hglsc, -⟩ := l1_props (κ := κ) hτ
  obtain ⟨ys, h1, h2, h3⟩ := exists_dual_l1 (hf.convexFun hσ.le) (hx 0).isProper hτ D hxs
  have hrun : IsDualProxGradRun f (fun z : EuclideanSpace ℝ κ ↦ ((τ * ∑ e, |z e| : ℝ) : EReal)) D
      L x y := ⟨hx, fun n ↦ by
    ext e
    rw [hy, dualProxStep, prox_mul_l1 hL0 hτ]
    simp⟩
  have h4 := hrun.norm_sub_sq_le hf hσ hflsc hg hglsc hL0 hL h1 h2 n
  rw [hy0, zero_sub, norm_neg] at h4
  exact h4.trans (by gcongr)

/-- **The fast dual proximal gradient method for `f + τ ‖D ·‖₁`**, special case of
[Beck, Theorem 12.10][Beck]: compare `ConvexAnalysis.l1_comp_rate`; from `y 0 = w 0 = 0`,
`‖x (n + 1) - xs‖² ≤ 4 L |κ| τ² / (σ (n + 2)²)`. -/
theorem l1_comp_rate_fast (hf : StrongConvexFun σ f) (hσ : 0 < σ) (hflsc : LowerSemicontinuous f)
    (hτ : 0 ≤ τ) (hL0 : 0 < L) (hL : ‖D‖ ^ 2 / σ ≤ L) {t : ℕ → ℝ} {x u : ℕ → H}
    {y w : ℕ → EuclideanSpace ℝ κ} (ht0 : t 0 = 1)
    (ht : ∀ n, t (n + 1) = (1 + √(1 + 4 * t n ^ 2)) / 2) (hy0 : y 0 = 0) (hw0 : w 0 = 0)
    (hu : ∀ n, HasSubgradientAt f ((D†) (w n)) (u n))
    (hy : ∀ n e, y (n + 1) e = w n e - L⁻¹ * D (u n) e +
      L⁻¹ * softThreshold (L * τ) (D (u n) e - L * w n e))
    (hw : ∀ n, w (n + 1) = y (n + 1) + ((t n - 1) / t (n + 1)) • (y (n + 1) - y n))
    (hx : ∀ n, HasSubgradientAt f ((D†) (y n)) (x n))
    (hxs : IsMinOn (fun z ↦ f z + ((τ * ∑ e, |D z e| : ℝ) : EReal)) univ xs) (n : ℕ) :
    ‖x (n + 1) - xs‖ ^ 2 ≤ 4 * L * (Fintype.card κ * τ ^ 2) / (σ * ((n : ℝ) + 2) ^ 2) := by
  obtain ⟨hg, hglsc, -⟩ := l1_props (κ := κ) hτ
  obtain ⟨ys, h1, h2, h3⟩ := exists_dual_l1 (hf.convexFun hσ.le) (hx 0).isProper hτ D hxs
  have hrun : IsFastDualProxGradRun f
      (fun z : EuclideanSpace ℝ κ ↦ ((τ * ∑ e, |z e| : ℝ) : EReal)) D L t u y w :=
    ⟨hw0.trans hy0.symm, hu, fun n ↦ by
      ext e
      rw [hy, dualProxStep, prox_mul_l1 hL0 hτ]
      simp, hw⟩
  have h4 := hrun.norm_sub_sq_le hx ht0 ht hf hσ hflsc hg hglsc hL0 hL h1 h2 n
  rw [hy0, zero_sub, norm_neg] at h4
  exact h4.trans (by gcongr)

/-- A quadratic `x ↦ ⟪Q x, x⟫ / 2 - ⟪q, x⟫` with symmetric `Q` and `⟪Q z, z⟫ ≥ σ ‖z‖²` is
`σ`-strongly convex. -/
theorem strongConvexFun_quadratic {Q : H →L[ℝ] H} (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hQσ : ∀ z, σ * ‖z‖ ^ 2 ≤ ⟪Q z, z⟫_ℝ) (q : H) :
    StrongConvexFun σ fun x ↦ ((⟪Q x, x⟫_ℝ / 2 - ⟪q, x⟫_ℝ : ℝ) : EReal) := by
  refine strongConvexFun_coe_iff.2 (strongConvexOn_of_mul_norm_sub_sq_le_inner convex_univ
    (fun x _ ↦ HasGradientAt.hasGradientWithinAt
      (hasGradientAt_quadratic hQ (b := q) (fun _ ↦ rfl) x)) fun x _ y _ ↦ ?_)
  rw [sub_sub_sub_cancel_right, ← map_sub, real_inner_comm]
  exact hQσ _

/-- **The subproblem for a quadratic `f`** is a linear equation: for symmetric positive semidefinite
`Q`, `u` maximizes `⟪·, v⟫ - f`, `f x = ⟪Q x, x⟫ / 2 - ⟪q, x⟫`, iff `Q u - q = v`. -/
theorem hasSubgradientAt_quadratic_iff {Q : H →L[ℝ] H} (hQ : (Q : H →ₗ[ℝ] H).IsSymmetric)
    (hQ0 : ∀ z, 0 ≤ ⟪Q z, z⟫_ℝ) {q u v : H} :
    HasSubgradientAt (fun x ↦ ((⟪Q x, x⟫_ℝ / 2 - ⟪q, x⟫_ℝ : ℝ) : EReal)) v u ↔ Q u - q = v := by
  have hg := hasGradientAt_quadratic hQ (b := q) (fun _ ↦ rfl) u
  refine ⟨fun h ↦ (h.eq_of_hasGradientAt hg).symm, fun h ↦ h ▸
    hasSubgradientAt_coe_of_hasGradientAt (convexFun_coe_iff.1 ?_) hg⟩
  exact (strongConvexFun_quadratic (σ := 0) hQ (by simpa using hQ0) q).convexFun le_rfl

end L1

/-! ### Total variation denoising -/

section TotalVariation

/-- The **difference map of a graph** with edges `κ` from `a e` to `b e`:
`(D x) e = x (a e) - x (b e)`.
`∑ e, |(D x) e|` is the (anisotropic) total variation of `x` on the graph; a path gives the
one-dimensional total variation. -/
noncomputable def edgeDiffCLM {ι κ : Type*} [Fintype ι] [Fintype κ] (a b : κ → ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun e ↦ (EuclideanSpace.proj (a e) - EuclideanSpace.proj (b e) :
      EuclideanSpace ℝ ι →L[ℝ] ℝ))

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {a b : κ → ι}
  {a' b' : κ' → ι} {τ : ℝ} {d xs : EuclideanSpace ℝ ι}

omit [DecidableEq ι] in
/-- The coordinates of the difference map. -/
@[simp]
theorem edgeDiffCLM_apply (a b : κ → ι) (x : EuclideanSpace ℝ ι) (e : κ) :
    edgeDiffCLM a b x e = x (a e) - x (b e) := rfl

/-- The adjoint of the difference map: `(D† y) i` is the sum of the `y e` over the edges that start
at `i` minus the sum over the edges that end at `i`. -/
theorem adjoint_edgeDiffCLM_apply (a b : κ → ι) (y : EuclideanSpace ℝ κ) (i : ι) :
    ((edgeDiffCLM a b)†) y i = ∑ e with a e = i, y e - ∑ e with b e = i, y e := by
  have h1 : ((edgeDiffCLM a b)†) y i =
      ⟪((edgeDiffCLM a b)†) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Real.inner_apply, edgeDiffCLM_apply, PiLp.single_apply, PiLp.single_apply]
  split_ifs <;> simp

/-- **The norm of the difference map**: if every vertex belongs to at most `m` edges, then
`∑ e, (x (a e) - x (b e))² ≤ 2 m ‖x‖²`. For a path this is the bound `4` of
[Beck, Section 12.4.3][Beck]. -/
theorem sum_edge_sub_sq_le {m : ℕ} (hm : ∀ i, #{e | a e = i} + #{e | b e = i} ≤ m)
    (x : EuclideanSpace ℝ ι) : ∑ e, (x (a e) - x (b e)) ^ 2 ≤ 2 * m * ‖x‖ ^ 2 := by
  have key : ∀ c : κ → ι, ∑ e, x (c e) ^ 2 = ∑ i, (#{e | c e = i} : ℝ) * x i ^ 2 := fun c ↦ by
    rw [← Finset.sum_fiberwise Finset.univ c]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.1 he).2]
  calc ∑ e, (x (a e) - x (b e)) ^ 2 ≤ ∑ e, 2 * (x (a e) ^ 2 + x (b e) ^ 2) :=
        Finset.sum_le_sum fun e _ ↦ by nlinarith [sq_nonneg (x (a e) + x (b e))]
    _ = 2 * ∑ i, ((#{e | a e = i} + #{e | b e = i} : ℕ) : ℝ) * x i ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, key a, key b, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    _ ≤ 2 * ∑ i, (m : ℝ) * x i ^ 2 := by
        gcongr with i
        exact hm i
    _ = 2 * m * ‖x‖ ^ 2 := by
        rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
        ring

omit [DecidableEq ι] in
private theorem isMinOn_tv_coe_iff :
    IsMinOn (fun z ↦ ((‖z - d‖ ^ 2 / 2 : ℝ) : EReal) +
      ((τ * ∑ e, |edgeDiffCLM a b z e| : ℝ) : EReal)) univ xs ↔
    IsMinOn (fun z : EuclideanSpace ℝ ι ↦
      ‖z - d‖ ^ 2 / 2 + τ * ∑ e, |z (a e) - z (b e)|) univ xs := by
  simp only [isMinOn_univ_iff, edgeDiffCLM_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]

omit [DecidableEq ι] in
/-- **The minimizer in total variation denoising exists and is unique**, for every graph and
`τ ≥ 0`. -/
theorem existsUnique_isMinOn_tv (a b : κ → ι) (hτ : 0 ≤ τ) (d : EuclideanSpace ℝ ι) :
    ∃! xs, IsMinOn (fun z : EuclideanSpace ℝ ι ↦
      ‖z - d‖ ^ 2 / 2 + τ * ∑ e, |z (a e) - z (b e)|) univ xs := by
  obtain ⟨hg, hglsc, hgp⟩ := l1_props (κ := κ) hτ
  simpa only [isMinOn_tv_coe_iff] using
    (strongConvexFun_norm_sub_sq_div_two d).existsUnique_isMinOn_add_comp one_pos
      (lowerSemicontinuous_norm_sub_sq_div_two d) (isProper_coe _) hg hglsc hgp
      (A := edgeDiffCLM a b) ⟨0, by rw [← EReal.coe_add]; exact EReal.coe_lt_top _⟩

/-- **The norm of the difference map**: `‖D‖² ≤ 2 m` if every vertex belongs to at most `m` edges;
compare `ConvexAnalysis.sum_edge_sub_sq_le`. -/
theorem norm_edgeDiffCLM_sq_le {m : ℕ} (hm : ∀ i, #{e | a e = i} + #{e | b e = i} ≤ m) :
    ‖edgeDiffCLM a b‖ ^ 2 ≤ 2 * m := by
  refine opNorm_sq_le_of_forall_norm_sq_le (by positivity) fun x ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_edge_sub_sq_le hm x

/-- **Total variation denoising on a graph by the dual proximal gradient method** (more general than
[Beck, Section 12.4.3][Beck], Algorithm 6 there, the case of a path with `L = 4`): let every vertex
belong to at most `m` edges `(a e, b e)` and `L ≥ 2 m`. From `y 0 = 0`, the iteration
`x n i = d i + ∑_{a e = i} y n e - ∑_{b e = i} y n e`,
`y (n + 1) e = y n e - δ / L + S_{L τ} (δ - L y n e) / L` with `δ = x n (a e) - x n (b e)` and soft
thresholding `S` converges to the minimizer `xs` of `‖x - d‖² / 2 + τ ∑ e, |x (a e) - x (b e)|` with
`‖x (n + 1) - xs‖² ≤ L |κ| τ² / (n + 1)`. The constant is explicit because the dual solutions
satisfy `|ys e| ≤ τ`. The minimizer exists (`ConvexAnalysis.existsUnique_isMinOn_tv`). -/
theorem tv_denoising_rate {m : ℕ} (hm : ∀ i, #{e | a e = i} + #{e | b e = i} ≤ m) (hτ : 0 ≤ τ)
    (hL0 : 0 < L) (hL : 2 * m ≤ L) {x : ℕ → EuclideanSpace ℝ ι} {y : ℕ → EuclideanSpace ℝ κ}
    (hy0 : y 0 = 0)
    (hx : ∀ n i, x n i = d i + (∑ e with a e = i, y n e - ∑ e with b e = i, y n e))
    (hy : ∀ n e, y (n + 1) e = y n e - L⁻¹ * (x n (a e) - x n (b e)) +
      L⁻¹ * softThreshold (L * τ) (x n (a e) - x n (b e) - L * y n e))
    (hxs : IsMinOn (fun z : EuclideanSpace ℝ ι ↦
      ‖z - d‖ ^ 2 / 2 + τ * ∑ e, |z (a e) - z (b e)|) univ xs) (n : ℕ) :
    ‖x (n + 1) - xs‖ ^ 2 ≤ L * (Fintype.card κ * τ ^ 2) / (n + 1) := by
  simpa using l1_comp_rate (D := edgeDiffCLM a b) (strongConvexFun_norm_sub_sq_div_two d) one_pos
    (lowerSemicontinuous_norm_sub_sq_div_two d) hτ hL0
    (by rw [div_one]; exact (norm_edgeDiffCLM_sq_le hm).trans hL) hy0
    (fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by
      ext i
      rw [hx, PiLp.add_apply, adjoint_edgeDiffCLM_apply, add_comm])) hy
    (isMinOn_tv_coe_iff.2 hxs) n

/-- **Total variation denoising on a graph by the fast dual proximal gradient method** (more general
than [Beck, Section 12.4.3][Beck], Algorithm 7 there): compare `ConvexAnalysis.tv_denoising_rate`;
from `y 0 = 0`, `‖x (n + 1) - xs‖² ≤ 4 L |κ| τ² / (n + 2)²`. -/
theorem tv_denoising_rate_fast {m : ℕ} (hm : ∀ i, #{e | a e = i} + #{e | b e = i} ≤ m)
    (hτ : 0 ≤ τ) (hL0 : 0 < L) (hL : 2 * m ≤ L) {t : ℕ → ℝ} {x u : ℕ → EuclideanSpace ℝ ι}
    {y w : ℕ → EuclideanSpace ℝ κ} (ht0 : t 0 = 1)
    (ht : ∀ n, t (n + 1) = (1 + √(1 + 4 * t n ^ 2)) / 2) (hy0 : y 0 = 0) (hw0 : w 0 = 0)
    (hu : ∀ n i, u n i = d i + (∑ e with a e = i, w n e - ∑ e with b e = i, w n e))
    (hy : ∀ n e, y (n + 1) e = w n e - L⁻¹ * (u n (a e) - u n (b e)) +
      L⁻¹ * softThreshold (L * τ) (u n (a e) - u n (b e) - L * w n e))
    (hw : ∀ n, w (n + 1) = y (n + 1) + ((t n - 1) / t (n + 1)) • (y (n + 1) - y n))
    (hx : ∀ n i, x n i = d i + (∑ e with a e = i, y n e - ∑ e with b e = i, y n e))
    (hxs : IsMinOn (fun z : EuclideanSpace ℝ ι ↦
      ‖z - d‖ ^ 2 / 2 + τ * ∑ e, |z (a e) - z (b e)|) univ xs) (n : ℕ) :
    ‖x (n + 1) - xs‖ ^ 2 ≤ 4 * L * (Fintype.card κ * τ ^ 2) / ((n : ℝ) + 2) ^ 2 := by
  simpa using l1_comp_rate_fast (D := edgeDiffCLM a b) (strongConvexFun_norm_sub_sq_div_two d)
    one_pos (lowerSemicontinuous_norm_sub_sq_div_two d) hτ hL0
    (by rw [div_one]; exact (norm_edgeDiffCLM_sq_le hm).trans hL) ht0 ht hy0 hw0
    (fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by
      ext i
      rw [hu, PiLp.add_apply, adjoint_edgeDiffCLM_apply, add_comm])) hy hw
    (fun n ↦ hasSubgradientAt_norm_sub_sq_div_two_iff.2 (by
      ext i
      rw [hx, PiLp.add_apply, adjoint_edgeDiffCLM_apply, add_comm]))
    (isMinOn_tv_coe_iff.2 hxs) n

/-! #### The one-dimensional case -/

variable {N : ℕ}

private theorem sum_castSucc_eq (y : Fin N → ℝ) (i : Fin (N + 1)) :
    ∑ e with Fin.castSucc e = i, y e = (Fin.snoc y 0 : Fin (N + 1) → ℝ) i := by
  induction i using Fin.lastCases with
  | last => simp [Fin.castSucc_ne_last]
  | cast j => simp [Finset.filter_eq']

private theorem sum_succ_eq (y : Fin N → ℝ) (i : Fin (N + 1)) :
    ∑ e with Fin.succ e = i, y e = (Fin.cons 0 y : Fin (N + 1) → ℝ) i := by
  induction i using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ j => simp [Finset.filter_eq']

private theorem card_path_le (i : Fin (N + 1)) :
    #{e : Fin N | Fin.castSucc e = i} + #{e : Fin N | Fin.succ e = i} ≤ 2 := by
  have h1 : #{e : Fin N | Fin.castSucc e = i} ≤ 1 := Finset.card_le_one.2 fun e he e' he' ↦
    Fin.castSucc_injective N ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm)
  have h2 : #{e : Fin N | Fin.succ e = i} ≤ 1 := Finset.card_le_one.2 fun e he e' he' ↦
    Fin.succ_injective N ((Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm)
  omega

/-- **One-dimensional total variation denoising by the dual proximal gradient method**
([Beck, Section 12.4.3][Beck], Algorithm 6 there), for signals with `N + 1` entries: from `y 0 = 0`,
with `x n i = d i + y n i - y n (i - 1)` (where `y n (-1) = y n N = 0`) and
`y (n + 1) e = y n e - δ / 4 + S_{4 τ} (δ - 4 y n e) / 4`, `δ = x n e - x n (e + 1)`,
`‖x (n + 1) - xs‖² ≤ 4 N τ² / (n + 1)` for the minimizer `xs`. -/
theorem tv_denoising_path_rate {d xs : EuclideanSpace ℝ (Fin (N + 1))} (hτ : 0 ≤ τ)
    {x : ℕ → EuclideanSpace ℝ (Fin (N + 1))} {y : ℕ → EuclideanSpace ℝ (Fin N)} (hy0 : y 0 = 0)
    (hx : ∀ n i, x n i = d i + ((Fin.snoc (y n).ofLp 0 : Fin (N + 1) → ℝ) i -
      (Fin.cons 0 (y n).ofLp : Fin (N + 1) → ℝ) i))
    (hy : ∀ n e, y (n + 1) e = y n e - 4⁻¹ * (x n e.castSucc - x n e.succ) +
      4⁻¹ * softThreshold (4 * τ) (x n e.castSucc - x n e.succ - 4 * y n e))
    (hxs : IsMinOn (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
      ‖z - d‖ ^ 2 / 2 + τ * ∑ e : Fin N, |z e.castSucc - z e.succ|) univ xs) (n : ℕ) :
    ‖x (n + 1) - xs‖ ^ 2 ≤ 4 * N * τ ^ 2 / (n + 1) := by
  have h := tv_denoising_rate (a := Fin.castSucc) (b := Fin.succ) (m := 2) card_path_le hτ
    (L := 4) (by norm_num) (by norm_num) hy0
    (fun n i ↦ by rw [hx, sum_castSucc_eq, sum_succ_eq]) hy hxs n
  rwa [Fintype.card_fin, ← mul_assoc] at h

/-- **One-dimensional total variation denoising by the fast dual proximal gradient method**
([Beck, Section 12.4.3][Beck], Algorithm 7 there): compare `ConvexAnalysis.tv_denoising_path_rate`;
from `y 0 = w 0 = 0`, `‖x (n + 1) - xs‖² ≤ 16 N τ² / (n + 2)²`. -/
theorem tv_denoising_path_rate_fast {d xs : EuclideanSpace ℝ (Fin (N + 1))} (hτ : 0 ≤ τ)
    {t : ℕ → ℝ} {x u : ℕ → EuclideanSpace ℝ (Fin (N + 1))} {y w : ℕ → EuclideanSpace ℝ (Fin N)}
    (ht0 : t 0 = 1) (ht : ∀ n, t (n + 1) = (1 + √(1 + 4 * t n ^ 2)) / 2) (hy0 : y 0 = 0)
    (hw0 : w 0 = 0)
    (hu : ∀ n i, u n i = d i + ((Fin.snoc (w n).ofLp 0 : Fin (N + 1) → ℝ) i -
      (Fin.cons 0 (w n).ofLp : Fin (N + 1) → ℝ) i))
    (hy : ∀ n e, y (n + 1) e = w n e - 4⁻¹ * (u n e.castSucc - u n e.succ) +
      4⁻¹ * softThreshold (4 * τ) (u n e.castSucc - u n e.succ - 4 * w n e))
    (hw : ∀ n, w (n + 1) = y (n + 1) + ((t n - 1) / t (n + 1)) • (y (n + 1) - y n))
    (hx : ∀ n i, x n i = d i + ((Fin.snoc (y n).ofLp 0 : Fin (N + 1) → ℝ) i -
      (Fin.cons 0 (y n).ofLp : Fin (N + 1) → ℝ) i))
    (hxs : IsMinOn (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
      ‖z - d‖ ^ 2 / 2 + τ * ∑ e : Fin N, |z e.castSucc - z e.succ|) univ xs) (n : ℕ) :
    ‖x (n + 1) - xs‖ ^ 2 ≤ 16 * N * τ ^ 2 / ((n : ℝ) + 2) ^ 2 := by
  have h := tv_denoising_rate_fast (a := Fin.castSucc) (b := Fin.succ) (m := 2) card_path_le hτ
    (L := 4) (by norm_num) (by norm_num) ht0 ht hy0 hw0
    (fun n i ↦ by rw [hu, sum_castSucc_eq, sum_succ_eq]) hy hw
    (fun n i ↦ by rw [hx, sum_castSucc_eq, sum_succ_eq]) hxs n
  refine h.trans_eq ?_
  rw [Fintype.card_fin]
  ring

/-! #### Splitting the edges into two matchings -/

/-- If no two edges share a vertex, the difference map satisfies `D D† = 2 Id`. -/
theorem edgeDiffCLM_adjoint_apply_of_injective (hab : Function.Injective (Sum.elim a b))
    (y : EuclideanSpace ℝ κ) :
    edgeDiffCLM a b (((edgeDiffCLM a b)†) y) = (2 : ℝ) • y := by
  classical
  have h1 : ∀ e e', a e' = a e ↔ e' = e := fun e e' ↦
    ⟨fun h ↦ Sum.inl_injective (hab (a₁ := .inl e') (a₂ := .inl e) h), fun h ↦ h ▸ rfl⟩
  have h2 : ∀ e e', b e' = b e ↔ e' = e := fun e e' ↦
    ⟨fun h ↦ Sum.inr_injective (hab (a₁ := .inr e') (a₂ := .inr e) h), fun h ↦ h ▸ rfl⟩
  have h3 : ∀ e e', a e' ≠ b e := fun e e' h ↦
    Sum.inl_ne_inr (hab (a₁ := .inl e') (a₂ := .inr e) h)
  ext e
  rw [edgeDiffCLM_apply, adjoint_edgeDiffCLM_apply, adjoint_edgeDiffCLM_apply]
  simp only [Finset.sum_filter, h1, h2, h3, fun e e' ↦ (h3 e e').symm]
  simp
  ring

/-- **The proximal operator of the total variation of a matching** (special case of
[Beck, Theorem 6.15][Beck], applied as in [Beck, Example 12.22][Beck]): if no two edges share a
vertex, `prox_{τ ‖D ·‖₁}` only changes the two ends of each edge, by half of `S_{2 τ} δ - δ`,
`δ = x (a e) - x (b e)`:
`prox x = x + D† (S_{2 τ} (D x) - D x) / 2`. -/
theorem prox_mul_sum_abs_edge_of_injective (hab : Function.Injective (Sum.elim a b)) (hτ : 0 ≤ τ)
    (x : EuclideanSpace ℝ ι) :
    prox (fun z : EuclideanSpace ℝ ι ↦ ((τ * ∑ e, |z (a e) - z (b e)| : ℝ) : EReal)) x =
      x + (2 : ℝ)⁻¹ • ((edgeDiffCLM a b)†) (WithLp.toLp 2 fun e ↦
        softThreshold (2 * τ) (x (a e) - x (b e)) - (x (a e) - x (b e))) := by
  obtain ⟨hg, hglsc, hgp⟩ := l1_props (κ := κ) hτ
  have h := hg.prox_comp_of_comp_adjoint_eq_smul hglsc hgp (edgeDiffCLM a b) two_pos
    (edgeDiffCLM_adjoint_apply_of_injective hab) x
  rw [prox_mul_l1 two_pos hτ] at h
  exact h

omit [DecidableEq ι] in
private theorem tv_props (hτ : 0 ≤ τ) :
    ConvexFun (fun z : EuclideanSpace ℝ ι ↦ ((τ * ∑ e, |z (a e) - z (b e)| : ℝ) : EReal)) ∧
      LowerSemicontinuous
        (fun z : EuclideanSpace ℝ ι ↦ ((τ * ∑ e, |z (a e) - z (b e)| : ℝ) : EReal)) :=
  ⟨(l1_props hτ).1.comp_linearMap (edgeDiffCLM a b).toLinearMap,
    (l1_props hτ).2.1.comp (edgeDiffCLM a b).continuous⟩

/-- **Total variation denoising with two matchings** ([Beck, Example 12.22][Beck], the method of
[Beck, Theorem 12.19][Beck]): the edges are split into two families, `g₁` and `g₂` are the total
variations of the two families, and no two edges of the second family share a vertex. The method
dualizes only `g₂` and needs one proximal step for each of the two functions, explicit by
`ConvexAnalysis.prox_mul_sum_abs_edge_of_injective` if the first family is a matching as well. From
`y 0 = w 0 = 0`, `‖x (n + 1) - xs‖² ≤ 8 |κ'| τ² / (n + 2)²` with the number `|κ'|` of edges of the
second family. -/
theorem tv_denoising_rate_two (hab : Function.Injective (Sum.elim a' b')) (hτ : 0 ≤ τ)
    {g₁ g₂ : EuclideanSpace ℝ ι → EReal}
    (hg₁ : g₁ = fun z ↦ ((τ * ∑ e, |z (a e) - z (b e)| : ℝ) : EReal))
    (hg₂ : g₂ = fun z ↦ ((τ * ∑ e, |z (a' e) - z (b' e)| : ℝ) : EReal)) {t : ℕ → ℝ}
    {x u y w : ℕ → EuclideanSpace ℝ ι} (ht0 : t 0 = 1)
    (ht : ∀ n, t (n + 1) = (1 + √(1 + 4 * t n ^ 2)) / 2) (hy0 : y 0 = 0) (hw0 : w 0 = 0)
    (hu : ∀ n, u n = prox g₁ (d + w n)) (hy : ∀ n, y (n + 1) = w n - u n + prox g₂ (u n - w n))
    (hw : ∀ n, w (n + 1) = y (n + 1) + ((t n - 1) / t (n + 1)) • (y (n + 1) - y n))
    (hx : ∀ n, x n = prox g₁ (d + y n))
    (hxs : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ ‖z - d‖ ^ 2 / 2 +
      τ * (∑ e, |z (a e) - z (b e)| + ∑ e, |z (a' e) - z (b' e)|)) univ xs) (n : ℕ) :
    ‖x (n + 1) - xs‖ ^ 2 ≤ 8 * (Fintype.card κ' * τ ^ 2) / ((n : ℝ) + 2) ^ 2 := by
  obtain ⟨h1c, h1l⟩ := tv_props (a := a) (b := b) hτ
  obtain ⟨h2c, h2l⟩ := tv_props (a := a') (b := b') hτ
  rw [← hg₁] at h1c h1l
  rw [← hg₂] at h2c h2l
  have h1p : IsProper g₁ := hg₁ ▸ isProper_coe _
  have hF : StrongConvexFun 1 fun z ↦ ((‖z - d‖ ^ 2 / 2 : ℝ) : EReal) + g₁ z :=
    (strongConvexFun_norm_sub_sq_div_two d).add_convexFun h1c (fun _ ↦ EReal.bot_lt_coe _)
      h1p.bot_lt
  obtain ⟨ys, h1, h2, h3⟩ := exists_dual_l1 (κ := κ') (hF.convexFun zero_le_one)
    ⟨fun z ↦ EReal.bot_lt_add_iff.2 ⟨EReal.bot_lt_coe _, h1p.bot_lt z⟩, 0, by
      rw [hg₁, mem_effectiveDomain, ← EReal.coe_add]
      exact EReal.coe_lt_top _⟩ hτ (edgeDiffCLM a' b') (xs := xs) (fun z _ ↦ by
      have h := hxs (mem_univ z)
      simp only [mem_ofPred_eq, edgeDiffCLM_apply, hg₁] at h ⊢
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
      refine EReal.coe_le_coe_iff.2 ?_
      linarith)
  have h2' : HasSubgradientAt g₂ (-((edgeDiffCLM a' b')†) ys) xs := by
    have := HasSubgradientAt.comp_continuousLinearMap (edgeDiffCLM a' b') h2
    rw [map_neg] at this
    rw [hg₂]
    exact this
  have hrun : IsFastDualProxGradRun (fun z ↦ ((‖z - d‖ ^ 2 / 2 : ℝ) : EReal) + g₁ z) g₂
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) (1 : ℝ)⁻¹ t u y w :=
    ⟨hw0.trans hy0.symm, fun n ↦ by
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        hasSubgradientAt_norm_sub_sq_div_two_add_iff h1c h1l h1p]
      exact hu n, fun n ↦ by simp [hy, dualProxStep], hw⟩
  have h4 := hrun.norm_sub_sq_le_two (x := x)
    (fun n ↦ (hasSubgradientAt_norm_sub_sq_div_two_add_iff h1c h1l h1p).2 (hx n)) ht0 ht
    (strongConvexFun_norm_sub_sq_div_two d) one_pos
    (lowerSemicontinuous_norm_sub_sq_div_two d) h1c h1l h2c h2l h1 h2' n
  have h5 : ‖((edgeDiffCLM a' b')†) ys‖ ^ 2 = 2 * ‖ys‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left,
      edgeDiffCLM_adjoint_apply_of_injective hab, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [hy0, zero_sub, norm_neg, h5, one_pow, one_mul] at h4
  refine h4.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  linarith

/-- The edges of a path whose number has a fixed parity do not share vertices. -/
theorem injective_sumElim_castSucc_succ (N r : ℕ) :
    Function.Injective (Sum.elim (fun e : {e : Fin N // e.val % 2 = r} ↦ e.1.castSucc)
      fun e : {e : Fin N // e.val % 2 = r} ↦ e.1.succ) := by
  rintro (⟨e, he⟩ | ⟨e, he⟩) (⟨e', he'⟩ | ⟨e', he'⟩) h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
  · simp [Fin.ext_iff, h]
  · omega
  · omega
  · simp [Fin.ext_iff, Nat.succ_injective h]

/-- **One-dimensional total variation denoising with even and odd edges**
[Beck, Example 12.22][Beck]: `g₁` contains the differences `x e - x (e + 1)` with even `e` and `g₂`
those with odd `e` (indices from `0`). For signals with `N + 1` entries the bound of
`ConvexAnalysis.tv_denoising_rate_two` is `4 N τ² / (n + 2)²`, a quarter of the bound of
`ConvexAnalysis.tv_denoising_path_rate_fast`. -/
theorem tv_denoising_path_rate_two {d xs : EuclideanSpace ℝ (Fin (N + 1))} (hτ : 0 ≤ τ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (N + 1)) → EReal}
    (hg₁ : g₁ = fun z ↦ ((τ * ∑ e : {e : Fin N // e.val % 2 = 0},
      |z e.1.castSucc - z e.1.succ| : ℝ) : EReal))
    (hg₂ : g₂ = fun z ↦ ((τ * ∑ e : {e : Fin N // e.val % 2 = 1},
      |z e.1.castSucc - z e.1.succ| : ℝ) : EReal)) {t : ℕ → ℝ}
    {x u y w : ℕ → EuclideanSpace ℝ (Fin (N + 1))} (ht0 : t 0 = 1)
    (ht : ∀ n, t (n + 1) = (1 + √(1 + 4 * t n ^ 2)) / 2) (hy0 : y 0 = 0) (hw0 : w 0 = 0)
    (hu : ∀ n, u n = prox g₁ (d + w n))
    (hy : ∀ n, y (n + 1) = w n - u n + prox g₂ (u n - w n))
    (hw : ∀ n, w (n + 1) = y (n + 1) + ((t n - 1) / t (n + 1)) • (y (n + 1) - y n))
    (hx : ∀ n, x n = prox g₁ (d + y n))
    (hxs : IsMinOn (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
      ‖z - d‖ ^ 2 / 2 + τ * ∑ e : Fin N, |z e.castSucc - z e.succ|) univ xs) (n : ℕ) :
    ‖x (n + 1) - xs‖ ^ 2 ≤ 4 * N * τ ^ 2 / ((n : ℝ) + 2) ^ 2 := by
  have hsplit : ∀ F : Fin N → ℝ, ∑ e, F e =
      ∑ e : {e : Fin N // e.val % 2 = 0}, F e + ∑ e : {e : Fin N // e.val % 2 = 1}, F e :=
    fun F ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Fin N ↦ e.val % 2 = 0) F,
        Finset.sum_subtype (p := fun e : Fin N ↦ e.val % 2 = 0) _ (by simp),
        Finset.sum_subtype (p := fun e : Fin N ↦ e.val % 2 = 1) _ (by simp)]
  have hcard : Fintype.card {e : Fin N // e.val % 2 = 1} ≤ N / 2 := by
    rw [← Fintype.card_fin (N / 2)]
    refine Fintype.card_le_of_injective (fun e ↦ ⟨e.1.val / 2, by have := e.2; omega⟩)
      fun e e' h ↦ ?_
    have h1 := e.2
    have h2 := e'.2
    have h3 : e.1.val / 2 = e'.1.val / 2 := congrArg Fin.val h
    exact Subtype.ext (Fin.ext (by omega))
  have hcard' : (2 : ℝ) * Fintype.card {e : Fin N // e.val % 2 = 1} ≤ N := by
    exact_mod_cast (by omega : 2 * Fintype.card {e : Fin N // e.val % 2 = 1} ≤ N)
  have h := tv_denoising_rate_two (injective_sumElim_castSucc_succ N 1) hτ hg₁ hg₂ ht0 ht
    hy0 hw0 hu hy hw hx (by simpa only [hsplit] using hxs) n
  refine h.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_right hcard' (sq_nonneg τ)]

end TotalVariation

end ConvexAnalysis
