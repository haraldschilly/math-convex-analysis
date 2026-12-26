/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.McCormick
public import ConvexAnalysis.DCFunctions
public import ConvexAnalysis.IntervalNewton
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.TangentCone.Pi
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# αBB underestimators

The **αBB underestimator** of a function `f` on a box `[l, u] ⊆ ℝⁿ` is
`L x = f x + ∑ i, α i (l i - x i) (u i - x i)`. For `α ≥ 0` it lies below `f` on the box and
agrees with `f` at the vertices; the separation `f - L = ∑ i, α i (x i - l i) (u i - x i)` does
not depend on `f` and is at most `∑ i, α i (u i - l i)² / 4`, the value at the center of the box.
If `∇²f x + 2 diag α ⪰ 0` on the box, `L` is convex there, so minimizing `L` gives a lower bound
on the minimum of `f` by a convex program. Valid parameters come from an interval Hessian
`[H₁, H₂]` by Gerschgorin's theorem:
`α i ≥ -(H₁ i i - ∑ j ≠ i, max |H₁ i j| |H₂ i j| d j / d i) / 2` for any `d > 0`. Since the
separation shrinks with the square of the diameter of the box, the αBB underestimators form a box
relaxation (`ConvexAnalysis.BranchAndBound.IsBoxRelaxation`), and branch and bound with αBB
bounds converges by the theory of `ConvexAnalysis.BranchAndBound`.
For a bilinear term `x i * x j`, αBB is weaker than McCormick's envelope.

## Main definitions

* `ConvexAnalysis.alphaBB f α l u`: the **αBB underestimator** of `f` on `Icc l u` with the
  parameters `α : ι → ℝ` (uniform αBB for constant `α`).
* `ConvexAnalysis.gerschgorinAlpha H₁ H₂ d`: the **scaled Gerschgorin parameters** of the
  interval Hessian `[H₁, H₂]` with the scaling `d`.
* `ConvexAnalysis.BranchAndBound.alphaBBBound D f α a b`: the lower bound of **αBB branch and
  bound** on the longest-edge bisection tree of `Icc a b`, with parameters `α B` for each box `B`.

## Main statements

* `ConvexAnalysis.alphaBB_le`, `ConvexAnalysis.alphaBB_eq_of_forall_eq_or_eq`: for `α ≥ 0`, `L`
  lies below `f` on the box and agrees with `f` at its vertices.
* `ConvexAnalysis.sub_alphaBB`, `ConvexAnalysis.sub_alphaBB_le`,
  `ConvexAnalysis.sub_alphaBB_midpoint`, `ConvexAnalysis.isMaxOn_sub_alphaBB`: **the maximal
  separation** `max (f - L) = ∑ i, α i (u i - l i)² / 4`, attained at the center
  (Maranas–Floudas [MaranasFloudas1994]); `ConvexAnalysis.sub_alphaBB_le_norm`: in terms of the
  diameter, `(∑ i, α i) / 4 · ‖u - l‖²`; `ConvexAnalysis.alphaBB_le_alphaBB`: the underestimator
  increases when the box shrinks and the parameters do not increase.
* `ConvexAnalysis.convexOn_of_hasFDerivWithinAt2_nonneg`: a function with positive semidefinite
  second derivative (in the directions of the set) on a convex set in a real normed space is
  convex there; `ConvexAnalysis.convexOn_of_hasFDerivAt2_nonneg_interior`: the same with
  derivatives on the interior only, for `f` continuous on the set, via
  `ConvexAnalysis.ConvexOn.of_interior`.
* `ConvexAnalysis.convexOn_alphaBB`: **convexity** of `L` on a convex set `s` if
  `0 ≤ f'' x v v + 2 ∑ i, α i v i²` on `s`; `ConvexAnalysis.convexOn_alphaBB_of_le_hessian`: if
  `m ∑ i, v i² ≤ f'' x v v` and `α i ≥ -m / 2`, the quadratic-form version of the condition
  `α ≥ max (0, -λ_min / 2)` of Androulakis–Maranas–Floudas [AndroulakisMaranasFloudas1995].
* `ConvexAnalysis.alphaBB_le_convexEnvelope`: a convex αBB underestimator lies below the convex
  envelope; `ConvexAnalysis.isDC_of_convexOn_alphaBB`: it gives a d.c. decomposition of `f`.
* `ConvexAnalysis.sum_mul_sq_le_sum_sum_mul_mul`, `ConvexAnalysis.sum_mul_sq_le_of_mem_matrixIcc`,
  `ConvexAnalysis.sum_mul_sq_le_of_mem_matrixIcc_of_isSymm`: the **scaled Gerschgorin bound** for
  the quadratic forms of the matrices of an interval matrix;
  `ConvexAnalysis.le_of_hasEigenvalue_of_mem_matrixIcc`: the extended Gerschgorin bound on the
  eigenvalues, from Mathlib's `eigenvalue_mem_ball`.
* `ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc`,
  `ConvexAnalysis.convexOn_alphaBB_of_contDiffOn`,
  `ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc_of_le`: **rigorous parameters from an
  interval Hessian** (Adjiman–Dallwig–Floudas–Neumaier [AdjimanDallwigFloudasNeumaier1998]): the
  scaled Gerschgorin parameters, and the uniform parameter from the extended Gerschgorin bound,
  make `L` convex; `ConvexAnalysis.convexOn_of_mem_matrixIcc`: the convexity test for `f` itself;
  `ConvexAnalysis.gerschgorinAlpha_le_gerschgorinAlpha`: the parameters are monotone under
  inclusion of interval matrices; `ConvexAnalysis.gerschgorinAlpha_mul_sq_div_four_le`: with the
  scaling by the box widths, their separation is quadratic in the diameter.
* `ConvexAnalysis.alphaBB_mul_le_convexEnvelope`, `ConvexAnalysis.convexOn_alphaBB_mul`: for
  `x i * x j`, `i ≠ j`, the uniform αBB underestimator with the least valid parameter `α = 1/2` is
  convex and lies below the convex envelope, the McCormick underestimator.
* `ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB`: the αBB underestimators with
  parameters `α B ≥ 0` whose maximal separation is at most `ω (diam)` are a box relaxation;
  `ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB_of_le`: so are those with bounded
  parameters `0 ≤ α B ≤ A`, with the gap `(∑ i, A i) / 4 · diam²`;
  `ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB_gerschgorinAlpha`,
  `ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB_gerschgorinAlpha_sub`: so are those with
  the scaled Gerschgorin parameters of nested interval Hessians, for a fixed scaling and for the
  scaling by the box widths.
* `ConvexAnalysis.BranchAndBound.isLowerBound_alphaBBBound`,
  `ConvexAnalysis.BranchAndBound.isConsistent_alphaBBBound`,
  `ConvexAnalysis.BranchAndBound.alphaBBBound_le_cons`,
  `ConvexAnalysis.BranchAndBound.monotone_alphaBBBound`: the αBB bounds are valid, consistent, and
  increase along the tree for parameters that do not increase;
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_alphaBB`,
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_alphaBB`,
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_of_le_incumbent_alphaBB`,
  `ConvexAnalysis.BranchAndBound.exists_incumbent_sub_bound_le_alphaBB`: **convergence of αBB
  branch and bound** for `f` continuous on the box over a closed feasible set in the box;
  `ConvexAnalysis.BranchAndBound.isRun_alphaBB`: such runs exist.
* `ConvexAnalysis.BranchAndBound.convexOn_and_exists_isMinOn_and_tendsto_alphaBB`: **rigorous αBB
  branch and bound**: with interval Hessians on the nodes, every node relaxation is a convex
  underestimator, and the method converges.

## Implementation notes

* Points are `ι → ℝ` with the sup norm, as the boxes of `ConvexAnalysis.BranchAndBound`. The
  Hessian is a second derivative `f'' x : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ`, the derivative of the
  derivative `f'`, both within the set `s` (one-sided on the boundary of a box, so `f` need only
  be twice differentiable on the box). Positive semidefiniteness is the inequality of quadratic
  forms `0 ≤ f'' x v v + 2 ∑ i, α i v i²`, which needs no eigenvalues; the interval Hessian is a
  condition on the matrices `(f'' x eᵢ eⱼ)`, related to the quadratic form by
  `ConvexAnalysis.apply_apply_eq_sum_sum`. Mathlib proves convexity from the second derivative
  only on `ℝ` (`convexOn_of_hasDerivWithinAt2_nonneg`);
  `ConvexAnalysis.convexOn_of_hasFDerivWithinAt2_nonneg` reduces to it along segments.
* The Gerschgorin bound for quadratic forms holds for symmetric matrices, and for all matrices of
  an interval matrix with symmetric bounds (the symmetric part of a matrix has the same quadratic
  form). The convexity theorems from interval Hessians therefore ask for symmetric bounds, not for
  symmetric second derivatives, which on the boundary of a box are only one-sided. The eigenvalue
  bound needs no symmetry. Only sufficient conditions for convexity are formalized.
* In αBB the parameters are computed on each box from an interval Hessian on that box, so the
  relaxation of a box `B` has its own parameters `α B`. Convergence needs only that the maximal
  separation `∑ i, α B i (B.2 i - B.1 i)² / 4` is at most `ω (diam B)` with `ω t → 0`, not
  convexity: convexity makes the subproblems convex programs, the gap bound makes the bounds
  consistent. Bounded parameters `0 ≤ α B ≤ A` give this; for interval Hessians computed by an
  inclusion isotone interval arithmetic, the scaled Gerschgorin parameters of a box with a fixed
  scaling `d` are at most those of the root (`ConvexAnalysis.gerschgorinAlpha_le_gerschgorinAlpha`).
  With the scaling `d = u - l` by the edge lengths of each box the parameters are unbounded on thin
  boxes, but the separation is still at most a constant times `diam²`
  (`ConvexAnalysis.gerschgorinAlpha_mul_sq_div_four_le`). Convexity needs `d > 0`, which holds on
  the bisection tree of a box with `a < b` (`ConvexAnalysis.Box.bisectionTree_fst_lt_snd`).
  Monotone bounds along the tree (`ConvexAnalysis.BranchAndBound.alphaBBBound_le_cons`) need
  parameters that do not increase, which the scaling by the box widths need not give.
* The bound of a node minimizes the relaxation over the exact feasible part of its box
  (`ConvexAnalysis.BranchAndBound.relaxationBoxBound`), so the convergence theorems are for
  box-constrained problems over any closed feasible set; the relaxation of nonconvex constraints
  by αBB underestimators, whose feasible sets depend on the box, is not covered.
* For `x i * x j` (Hessian with the eigenvalues `±1`), αBB with the least uniform parameter
  `α = 1/2` lies below the McCormick underestimator, which is the convex envelope; it is strictly
  below at points of an edge of the box where the McCormick underestimator is exact, and its
  maximal separation `∑ k, (u k - l k)² / 8` is at least McCormick's
  `(u i - l i) (u j - l j) / 4`, with equality only for a square in the coordinates `i`, `j` and
  degenerate other coordinates.
* Literature. The papers of Maranas–Floudas [MaranasFloudas1994], Androulakis–Maranas–Floudas
  [AndroulakisMaranasFloudas1995] and Adjiman–Dallwig–Floudas–Neumaier
  [AdjimanDallwigFloudasNeumaier1998] are not freely accessible; they are cited for the results
  without theorem or equation numbers, and the statements here are proved from first principles.
  The convergence theorems are the box-relaxation theorems of `ConvexAnalysis.BranchAndBound`,
  not a transcription of a theorem of these papers.
* Mathlib (master `07be4be`, searched 2026-12-15 for alphaBB, Gershgorin, convex underestimator,
  Hessian eigenvalue, second derivative convex, convexOn fderiv) has Gershgorin's circle theorem
  (`eigenvalue_mem_ball`), which is used, but no αBB, no convexity criterion from the second
  Fréchet derivative and no Gerschgorin bound for quadratic forms or interval matrices; no open
  pull request covers them. optlib has nothing. ReasBook has the Gershgorin bounds for the
  eigenvalues of a Hermitian matrix ([Sun–Yuan, Theorem 1.2.14][SunYuan2006]); a text search of its
  version branches (2026-12-26) found no αBB and no interval Hessians. Nothing is adapted.

## References

* [C. S. Adjiman, S. Dallwig, C. A. Floudas, A. Neumaier, *A global optimization method, αBB, for
  general twice-differentiable constrained NLPs — I. Theoretical
  advances*][AdjimanDallwigFloudasNeumaier1998], Comput. Chem. Eng. 22 (1998), 1137–1158.
* [I. P. Androulakis, C. D. Maranas, C. A. Floudas, *αBB: A global optimization method for
  general constrained nonconvex problems*][AndroulakisMaranasFloudas1995], J. Global Optim. 7
  (1995), 337–363.
* [C. D. Maranas, C. A. Floudas, *Global minimum potential energy conformations of small
  molecules*][MaranasFloudas1994], J. Global Optim. 4 (1994), 135–170.

## Tags

αBB, convex underestimator, global optimization, branch and bound, interval Hessian,
Gerschgorin, maximal separation, McCormick relaxation
-/

@[expose] public section

open Set Filter Topology

namespace ConvexAnalysis

/-! ### Convexity from a nonnegative second derivative -/

section SecondDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ}
  {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- **Convexity from a positive semidefinite second derivative**: if `f` has the derivative
`f' x` and `f'` the derivative `f'' x` within the convex set `s` at its points, and
`0 ≤ f'' x (z - y) (z - y)` for `x, y, z ∈ s` (positive semidefiniteness in the directions of
`s`; on sets with nonempty interior this is `0 ≤ f'' x v v` for all `v`), then `f` is convex on
`s`. The proof restricts `f` to segments and applies Mathlib's one-dimensional
`convexOn_of_hasDerivWithinAt2_nonneg`. The derivatives are needed at the boundary points of `s`
as well; `ConvexAnalysis.convexOn_of_hasFDerivAt2_nonneg_interior` asks for them on the interior
only. `ConvexAnalysis.strongConvexOn_of_hessian` is the strongly convex form in Hilbert spaces, in
the gradient convention. -/
theorem convexOn_of_hasFDerivWithinAt2_nonneg (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f' (f'' x) s x)
    (hf'' : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, 0 ≤ f'' x (z - y) (z - y)) : ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set g : ℝ → E := fun t ↦ x + t • (y - x) with hg_def
  have hg : ∀ t, HasDerivWithinAt g (y - x) (Icc 0 1) t := fun t ↦ by
    rw [hg_def]
    simpa only [id, one_smul] using
      (((hasDerivAt_id t).smul_const (y - x)).const_add x).hasDerivWithinAt
  have hmaps : MapsTo g (Icc 0 1) s := fun t ht ↦ hs.add_smul_sub_mem hx hy ht
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (f ∘ g) (f' (g t) (y - x)) (Icc 0 1) t :=
    fun t ht ↦ HasFDerivWithinAt.comp_hasDerivWithinAt t (hf _ (hmaps ht)) (hg t) hmaps
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ f' (g t) (y - x))
      (f'' (g t) (y - x) (y - x)) (Icc 0 1) t := fun t ht ↦ by
    have h := (HasFDerivWithinAt.comp_hasDerivWithinAt t (hf' _ (hmaps ht)) (hg t) hmaps).clm_apply
      (hasDerivWithinAt_const t _ (y - x))
    simpa using h
  have hc : ConvexOn ℝ (Icc 0 1) (f ∘ g) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (h1 t ht).continuousWithinAt)
      (fun t ht ↦ (h1 t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ (h2 t (interior_subset ht)).mono interior_subset)
      fun t ht ↦ hf'' _ (hmaps (interior_subset ht)) _ hx _ hy
  have h := hc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have e : (1 - b) • x + b • y = x + b • (y - x) := by module
  rw [e]
  simpa [hg_def] using h

/-- A function continuous on a convex set `s` with `s ⊆ closure (interior s)` that is convex on
the interior of `s` is convex on `s`. -/
theorem ConvexOn.of_interior (hs : Convex ℝ s) (hsi : s ⊆ closure (interior s))
    (hc : ContinuousOn f s) (hi : ConvexOn ℝ (interior s) f) : ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set F : E × E → ℝ := fun p ↦ a * f p.1 + b * f p.2 - f (a • p.1 + b • p.2) with hF_def
  have hT : MapsTo (fun p : E × E ↦ a • p.1 + b • p.2) (s ×ˢ s) s :=
    fun p hp ↦ hs hp.1 hp.2 ha hb hab
  have hF : ContinuousOn F (s ×ˢ s) :=
    ((continuousOn_const.mul (hc.comp continuousOn_fst fun p (hp : p ∈ s ×ˢ s) ↦ hp.1)).add
      (continuousOn_const.mul (hc.comp continuousOn_snd fun p (hp : p ∈ s ×ˢ s) ↦ hp.2))).sub
      (hc.comp (((continuous_const_smul a).comp continuous_fst).add
        ((continuous_const_smul b).comp continuous_snd)).continuousOn hT)
  have hmem : (x, y) ∈ closure (interior s ×ˢ interior s) := by
    rw [closure_prod_eq]
    exact ⟨hsi hx, hsi hy⟩
  have hne := mem_closure_iff_nhdsWithin_neBot.1 hmem
  have hlim : Tendsto F (𝓝[interior s ×ˢ interior s] (x, y)) (𝓝 (F (x, y))) :=
    ((hF (x, y) ⟨hx, hy⟩).mono (prod_mono interior_subset interior_subset)).tendsto
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun p hp ↦
    sub_nonneg.2 (by simpa only [smul_eq_mul] using hi.2 hp.1 hp.2 ha hb hab))
  simp only [hF_def, sub_nonneg] at h
  simpa only [smul_eq_mul] using h

/-- **Convexity from a positive semidefinite second derivative on the interior**: if `f` is
continuous on the convex set `s ⊆ closure (interior s)` and has a first and a second derivative
with `0 ≤ f'' x v v` at the points of the interior, then `f` is convex on `s`. As in Mathlib's
one-dimensional `convexOn_of_hasDerivWithinAt2_nonneg`, nothing is asked at the boundary (for
example `x ^ (3/2)` on `[0, 1]`). -/
theorem convexOn_of_hasFDerivAt2_nonneg_interior (hs : Convex ℝ s)
    (hsi : s ⊆ closure (interior s)) (hc : ContinuousOn f s)
    (hf : ∀ x ∈ interior s, HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ interior s, HasFDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ interior s, ∀ v, 0 ≤ f'' x v v) : ConvexOn ℝ s f :=
  ConvexOn.of_interior hs hsi hc <| convexOn_of_hasFDerivWithinAt2_nonneg hs.interior
    (fun x hx ↦ (hf x hx).hasFDerivWithinAt) (fun x hx ↦ (hf' x hx).hasFDerivWithinAt)
    fun x hx _ _ _ _ ↦ hf'' x hx _

end SecondDerivative

/-! ### The αBB underestimator -/

section AlphaBB

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {α l u x : ι → ℝ}

/-- The **αBB underestimator** of `f` on the box `Icc l u` with the parameters `α`:
`f x + ∑ i, α i (l i - x i) (u i - x i)`. For `α ≥ 0` it lies below `f` on the box
(`ConvexAnalysis.alphaBB_le`), and it is convex on the box if `α` is large enough for the
Hessian of `f` (`ConvexAnalysis.convexOn_alphaBB`). The uniform αBB of Androulakis, Maranas and
Floudas is the case of a constant `α`. -/
def alphaBB (f : (ι → ℝ) → ℝ) (α l u : ι → ℝ) (x : ι → ℝ) : ℝ :=
  f x + ∑ i, α i * ((l i - x i) * (u i - x i))

/-- The **separation** of the αBB underestimator, `f x - L x = ∑ i, α i (x i - l i) (u i - x i)`;
it does not depend on `f`. -/
theorem sub_alphaBB (f : (ι → ℝ) → ℝ) (α l u x : ι → ℝ) :
    f x - alphaBB f α l u x = ∑ i, α i * ((x i - l i) * (u i - x i)) := by
  rw [alphaBB, sub_add_cancel_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The αBB underestimator with `α ≥ 0` lies **below `f` on the box**. -/
theorem alphaBB_le (hα : 0 ≤ α) (hx : x ∈ Icc l u) : alphaBB f α l u x ≤ f x := by
  have h := sub_alphaBB f α l u x
  have : 0 ≤ ∑ i, α i * ((x i - l i) * (u i - x i)) := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hα i) (mul_nonneg (sub_nonneg.2 (hx.1 i)) (sub_nonneg.2 (hx.2 i)))
  linarith

/-- The αBB underestimator **agrees with `f` at the vertices** of the box. -/
theorem alphaBB_eq_of_forall_eq_or_eq (hx : ∀ i, x i = l i ∨ x i = u i) :
    alphaBB f α l u x = f x := by
  rw [alphaBB, add_eq_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases hx i with h | h <;> simp [h]

/-- **The maximal separation** is at most `∑ i, α i (u i - l i)² / 4`, for `α ≥ 0` and every
`x` (Maranas–Floudas [MaranasFloudas1994]). -/
theorem sub_alphaBB_le (hα : 0 ≤ α) (x : ι → ℝ) :
    f x - alphaBB f α l u x ≤ ∑ i, α i * (u i - l i) ^ 2 / 4 := by
  rw [sub_alphaBB]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * x i - l i - u i)]) (hα i)

/-- At the **center** of the box the separation is `∑ i, α i (u i - l i)² / 4`. -/
theorem sub_alphaBB_midpoint (f : (ι → ℝ) → ℝ) (α l u : ι → ℝ) :
    f (midpoint ℝ l u) - alphaBB f α l u (midpoint ℝ l u) = ∑ i, α i * (u i - l i) ^ 2 / 4 := by
  rw [sub_alphaBB]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, invOf_eq_inv]
  ring

/-- **The maximal separation is attained at the center**: for `α ≥ 0`, the separation
`f - L` of the αBB underestimator is maximal at the center of the box, with the value
`∑ i, α i (u i - l i)² / 4` (`ConvexAnalysis.sub_alphaBB_midpoint`), over all points, in
particular over the box (Maranas–Floudas [MaranasFloudas1994]). -/
theorem isMaxOn_sub_alphaBB (hα : 0 ≤ α) :
    IsMaxOn (fun x ↦ f x - alphaBB f α l u x) univ (midpoint ℝ l u) := fun x _ ↦ by
  simp only [mem_ofPred_eq]
  rw [sub_alphaBB_midpoint]
  exact sub_alphaBB_le hα x

/-- `∑ i, α i w i² / 4 ≤ (∑ i, α i) / 4 · ‖w‖²` in the sup norm, for `α ≥ 0`. -/
theorem sum_mul_sq_div_four_le (hα : 0 ≤ α) (w : ι → ℝ) :
    ∑ i, α i * w i ^ 2 / 4 ≤ (∑ i, α i) / 4 * ‖w‖ ^ 2 := by
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : w i ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm w i) 2
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left h (div_nonneg (hα i) (by norm_num))

/-- The separation in terms of the diameter `‖u - l‖` of the box in the sup norm:
`f x - L x ≤ (∑ i, α i) / 4 · ‖u - l‖²`, for `α ≥ 0`. -/
theorem sub_alphaBB_le_norm (hα : 0 ≤ α) (x : ι → ℝ) :
    f x - alphaBB f α l u x ≤ (∑ i, α i) / 4 * ‖u - l‖ ^ 2 :=
  (sub_alphaBB_le hα x).trans (sum_mul_sq_div_four_le hα (u - l))

/-- With the parameters `0`, the αBB underestimator is `f` itself. -/
@[simp]
theorem alphaBB_zero (f : (ι → ℝ) → ℝ) (l u : ι → ℝ) : alphaBB f 0 l u = f := by
  ext x
  simp [alphaBB]

/-- **Monotonicity under refinement**: on a subbox `Icc l' u'` of `Icc l u`, the αBB
underestimator with parameters `0 ≤ α' ≤ α` lies above the one of the larger box. -/
theorem alphaBB_le_alphaBB {α' l' u' : ι → ℝ} (hα' : 0 ≤ α') (hαα' : α' ≤ α) (hl : l ≤ l')
    (hu : u' ≤ u) (hx : x ∈ Icc l' u') : alphaBB f α l u x ≤ alphaBB f α' l' u' x := by
  have h1 := sub_alphaBB f α l u x
  have h2 := sub_alphaBB f α' l' u' x
  have : ∑ i, α' i * ((x i - l' i) * (u' i - x i)) ≤ ∑ i, α i * ((x i - l i) * (u i - x i)) :=
    Finset.sum_le_sum fun i _ ↦ by
      have a1 := sub_nonneg.2 (hx.1 i)
      have a2 := sub_nonneg.2 (hx.2 i)
      have a3 := sub_nonneg.2 (hl i)
      have a4 := sub_nonneg.2 (hu i)
      have hp : (x i - l' i) * (u' i - x i) ≤ (x i - l i) * (u i - x i) := by nlinarith
      exact mul_le_mul (hαα' i) hp (mul_nonneg a1 a2) ((hα' i).trans (hαα' i))
  linarith

/-! #### Convexity -/

private theorem hasFDerivAt_alphaBB_term (α l u x : ι → ℝ) (i : ι) :
    HasFDerivAt (fun y : ι → ℝ ↦ α i * ((l i - y i) * (u i - y i)))
      ((α i * (2 * x i - l i - u i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  have hx : HasFDerivAt (fun y : ι → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x :=
    hasFDerivAt_apply i x
  have h1 := hx.const_sub (l i)
  have h2 := hx.const_sub (u i)
  have h := (h1.mul h2).const_mul (α i)
  convert h using 1
  ext v
  simp
  ring

private theorem hasFDerivAt_alphaBB_sum (α l u x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ ∑ i, α i * ((l i - y i) * (u i - y i)))
      (∑ i, (α i * (2 * x i - l i - u i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
  have h := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) fun i _ ↦
    hasFDerivAt_alphaBB_term α l u x i
  convert h using 1
  ext y
  simp

private theorem hasFDerivAt_alphaBB_sum' (α l u x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦
        ∑ i, (α i * (2 * y i - l i - u i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      (∑ i, ((2 * α i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)) x := by
  refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun i _ ↦ ?_
  have hx : HasFDerivAt (fun y : ι → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x :=
    hasFDerivAt_apply i x
  have h1 := hx.const_mul 2
  have h := ((h1.sub_const (l i)).sub_const (u i)).const_mul (α i)
  have h' : HasFDerivAt (fun y : ι → ℝ ↦ α i * (2 * y i - l i - u i))
      ((2 * α i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) x := by
    convert h using 1
    ext v
    simp
    ring
  exact h'.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)

/-- **Convexity of the αBB underestimator** (Androulakis–Maranas–Floudas
[AndroulakisMaranasFloudas1995]; for nonuniform `α`, Adjiman–Dallwig–Floudas–Neumaier
[AdjimanDallwigFloudasNeumaier1998]): if `f` has the derivative `f' x` and the second
derivative `f'' x` within the convex set `s` and `∇²f x + 2 diag α ⪰ 0` on `s`, in the form
`0 ≤ f'' x v v + 2 ∑ i, α i v i²`, then `L` is convex on `s` (typically `s = Icc l u`). -/
theorem convexOn_alphaBB {s : Set (ι → ℝ)} {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    {f'' : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f' (f'' x) s x)
    (hα : ∀ x ∈ s, ∀ v, 0 ≤ f'' x v v + 2 * ∑ i, α i * v i ^ 2) :
    ConvexOn ℝ s (alphaBB f α l u) := by
  refine convexOn_of_hasFDerivWithinAt2_nonneg hs
    (fun x hx ↦ (hf x hx).add (hasFDerivAt_alphaBB_sum α l u x).hasFDerivWithinAt)
    (fun x hx ↦ (hf' x hx).add (hasFDerivAt_alphaBB_sum' α l u x).hasFDerivWithinAt)
    fun x hx y _ z _ ↦ ?_
  convert hα x hx (z - y) using 2
  simp [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Convexity of the αBB underestimator from a lower Hessian bound**: if
`m ∑ i, v i² ≤ f'' x v v` on `s` and `α i ≥ -m / 2` for all `i`, then `L` is convex on `s`. The
hypothesis is the quadratic-form version of `λ_min ≥ m` for the Hessians (equivalent to it for
symmetric Hessians by the spectral theorem, which is not used here); with `α ≥ 0` for `L ≤ f`,
the theorem is the condition `α ≥ max (0, -λ_min / 2)` of Androulakis–Maranas–Floudas
[AndroulakisMaranasFloudas1995]. -/
theorem convexOn_alphaBB_of_le_hessian {s : Set (ι → ℝ)} {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    {f'' : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} {m : ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f' (f'' x) s x)
    (hm : ∀ x ∈ s, ∀ v, m * ∑ i, v i ^ 2 ≤ f'' x v v) (hα : ∀ i, -m / 2 ≤ α i) :
    ConvexOn ℝ s (alphaBB f α l u) := by
  refine convexOn_alphaBB hs hf hf' fun x hx v ↦ ?_
  have h1 := hm x hx v
  have h2 : 0 ≤ ∑ i, (m + 2 * α i) * v i ^ 2 := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (by linarith [hα i]) (sq_nonneg _)
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] at h2
  linarith

/-- **A convex αBB underestimator lies below the convex envelope**: for `α ≥ 0` and `L` convex on
the box, `L ≤ convexEnvelope (Icc l u) f` there, as every convex minorant. -/
theorem alphaBB_le_convexEnvelope (hα : 0 ≤ α) (hc : ConvexOn ℝ (Icc l u) (alphaBB f α l u))
    (hx : x ∈ Icc l u) : alphaBB f α l u x ≤ convexEnvelope (Icc l u) f x :=
  le_convexEnvelope ⟨hc, fun _ hy ↦ alphaBB_le hα hy⟩ hx

/-- **αBB gives a d.c. decomposition**: if the αBB underestimator with `α ≥ 0` is convex on the
box, then `f = L - ∑ i, α i (l i - x i) (u i - x i)` is a difference of convex functions there. -/
theorem isDC_of_convexOn_alphaBB (hα : 0 ≤ α) (hc : ConvexOn ℝ (Icc l u) (alphaBB f α l u)) :
    IsDC (Icc l u) f := by
  refine ⟨alphaBB f α l u, alphaBB 0 α l u, hc, ?_, fun x _ ↦ by simp [alphaBB]⟩
  refine convexOn_alphaBB (f' := 0) (f'' := 0) (convex_Icc l u)
    (fun x _ ↦ hasFDerivWithinAt_const 0 x _) (fun x _ ↦ hasFDerivWithinAt_const 0 x _)
    fun x _ v ↦ ?_
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hα i) (sq_nonneg (v i))
  simpa using this

end AlphaBB

/-! ### Rigorous parameters from interval Hessians -/

section Gerschgorin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The scaled Gerschgorin bound for a quadratic form**: for a symmetric matrix `H` and
`d > 0`, `∑ i, (H i i - ∑ j ≠ i, |H i j| d j / d i) v i² ≤ vᵀ H v`. For `d = 1` this is the
Gerschgorin bound on the least eigenvalue in the form of a quadratic form. -/
theorem sum_mul_sq_le_sum_sum_mul_mul {H : Matrix ι ι ℝ} (hH : H.IsSymm) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (v : ι → ℝ) :
    ∑ i, (H i i - ∑ j ∈ Finset.univ.erase i, |H i j| * d j / d i) * v i ^ 2 ≤
      ∑ i, ∑ j, H i j * (v i * v j) := by
  set K : ι → ι → ℝ := fun i j ↦ |H i j| * d j / d i * v i ^ 2 with hK
  have key : ∀ i j, (if i = j then H i i * v i ^ 2 + K i i else 0) ≤
      H i j * (v i * v j) + (K i j + K j i) / 2 := by
    intro i j
    have hdi := hd i
    have hdj := hd j
    split_ifs with h
    · subst h
      apply le_of_eq
      simp only [hK]
      field_simp
      ring
    · have e : H i j * (v i * v j) + (K i j + K j i) / 2 =
          (2 * H i j * (v i * v j) * (d i * d j) +
            |H i j| * ((d j * v i) ^ 2 + (d i * v j) ^ 2)) / (2 * (d i * d j)) := by
        simp only [hK, hH.apply i j]
        field_simp
      rw [e]
      refine div_nonneg ?_ (by positivity)
      rcases le_total 0 (H i j) with h0 | h0
      · rw [abs_of_nonneg h0]
        nlinarith [mul_nonneg h0 (sq_nonneg (d j * v i + d i * v j))]
      · rw [abs_of_nonpos h0]
        nlinarith [mul_nonneg (neg_nonneg.2 h0) (sq_nonneg (d j * v i - d i * v j))]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ key i j
  have h1 : ∑ i, ∑ j, (if i = j then H i i * v i ^ 2 + K i i else 0) =
      ∑ i, (H i i * v i ^ 2 + K i i) := by simp
  have h2 : ∑ i, ∑ j, (H i j * (v i * v j) + (K i j + K j i) / 2) =
      ∑ i, ∑ j, H i j * (v i * v j) + ∑ i, ∑ j, K i j := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun i j ↦ K j i)]
    ring
  have hL : ∑ i, (H i i - ∑ j ∈ Finset.univ.erase i, |H i j| * d j / d i) * v i ^ 2 =
      ∑ i, (H i i * v i ^ 2 + K i i) - ∑ i, ∑ j, K i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp only [hK, ← Finset.sum_mul]
    ring
  rw [h1, h2] at hsum
  linarith

/-- **The Gerschgorin bound for an interval matrix**: every symmetric matrix `H` in the interval
matrix `[H₁, H₂]` satisfies
`∑ i, (H₁ i i - ∑ j ≠ i, max |H₁ i j| |H₂ i j| d j / d i) v i² ≤ vᵀ H v` for `d > 0`
(Adjiman–Dallwig–Floudas–Neumaier [AdjimanDallwigFloudasNeumaier1998], the scaled Gerschgorin
method). For `d = 1` the rows give the unscaled bounds, whose minimum over `i` is the extended
Gerschgorin bound of the uniform parameter
(`ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc_of_le`).
`ConvexAnalysis.sum_mul_sq_le_of_mem_matrixIcc_of_isSymm` asks for symmetric bounds instead of a
symmetric `H`. -/
theorem sum_mul_sq_le_of_mem_matrixIcc {H H₁ H₂ : Matrix ι ι ℝ} (hH : H.IsSymm)
    (hmem : H ∈ matrixIcc H₁ H₂) {d : ι → ℝ} (hd : ∀ i, 0 < d i) (v : ι → ℝ) :
    ∑ i, (H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i) * v i ^ 2 ≤
      ∑ i, ∑ j, H i j * (v i * v j) := by
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (sum_mul_sq_le_sum_sum_mul_mul hH hd v)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 := (mem_matrixIcc.1 hmem i i).1
  have h2 : ∑ j ∈ Finset.univ.erase i, |H i j| * d j / d i ≤
      ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (abs_le_max_abs_abs (mem_matrixIcc.1 hmem i j).1
        (mem_matrixIcc.1 hmem i j).2) (div_nonneg (hd j).le (hd i).le)
  linarith

/-- **Gerschgorin's eigenvalue bound for an interval matrix**: every real eigenvalue `μ` of a
matrix `H` in `[H₁, H₂]` is at least `min_i (H₁ i i - ∑ j ≠ i, max |H₁ i j| |H₂ i j|)`
(Adjiman–Dallwig–Floudas–Neumaier [AdjimanDallwigFloudasNeumaier1998], the extended Gerschgorin
method), from Mathlib's Gershgorin circle theorem `eigenvalue_mem_ball`; no symmetry is
needed. -/
theorem le_of_hasEigenvalue_of_mem_matrixIcc {H H₁ H₂ : Matrix ι ι ℝ}
    (hmem : H ∈ matrixIcc H₁ H₂) {μ m : ℝ} (hμ : Module.End.HasEigenvalue H.mulVecLin μ)
    (hm : ∀ i, m ≤ H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j|) : m ≤ μ := by
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have h1 : ∑ j ∈ Finset.univ.erase k, ‖H k j‖ ≤
      ∑ j ∈ Finset.univ.erase k, max |H₁ k j| |H₂ k j| :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs (mem_matrixIcc.1 hmem k j).1 (mem_matrixIcc.1 hmem k j).2
  have h2 := (mem_matrixIcc.1 hmem k k).1
  have h3 := hm k
  have h4 := neg_abs_le (μ - H k k)
  linarith

/-- A continuous bilinear form on `ι → ℝ` in coordinates:
`B v w = ∑ i, ∑ j, B eᵢ eⱼ v i w j`. -/
theorem apply_apply_eq_sum_sum (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (v w : ι → ℝ) :
    B v w = ∑ i, ∑ j, B (Pi.single i 1) (Pi.single j 1) * (v i * w j) := by
  conv_lhs => rw [pi_eq_sum_univ' v, pi_eq_sum_univ' w]
  simp only [map_sum, map_smul]
  simp [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The **scaled Gerschgorin parameters** of Adjiman, Dallwig, Floudas and Neumaier
[AdjimanDallwigFloudasNeumaier1998] for the interval Hessian `[H₁, H₂]` and a scaling `d > 0`
(typically `d = u - l` or `d = 1`):
`αᵢ = max (0, -(H₁ i i - ∑ j ≠ i, max |H₁ i j| |H₂ i j| d j / d i) / 2)`. They make the αBB
underestimator convex (`ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc`). -/
noncomputable def gerschgorinAlpha (H₁ H₂ : Matrix ι ι ℝ) (d : ι → ℝ) : ι → ℝ :=
  fun i ↦ max 0 (-(H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i) / 2)

/-- The scaled Gerschgorin parameters are nonnegative. -/
theorem gerschgorinAlpha_nonneg (H₁ H₂ : Matrix ι ι ℝ) (d : ι → ℝ) :
    0 ≤ gerschgorinAlpha H₁ H₂ d :=
  fun _ ↦ le_max_left _ _

/-- The scaled Gerschgorin parameters are **monotone under inclusion** of interval matrices: if
both bounds of `[G₁, G₂]` lie in `[H₁, H₂]` (as for interval Hessians on a subbox computed by an
inclusion isotone interval arithmetic), the parameters of `[G₁, G₂]` are at most those of
`[H₁, H₂]`, for `d ≥ 0`. -/
theorem gerschgorinAlpha_le_gerschgorinAlpha {G₁ G₂ H₁ H₂ : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : 0 ≤ d) (h₁ : G₁ ∈ matrixIcc H₁ H₂) (h₂ : G₂ ∈ matrixIcc H₁ H₂) :
    gerschgorinAlpha G₁ G₂ d ≤ gerschgorinAlpha H₁ H₂ d := fun i ↦ by
  refine max_le_max le_rfl ?_
  have hs : ∑ j ∈ Finset.univ.erase i, max |G₁ i j| |G₂ i j| * d j / d i ≤
      ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (max_le
        (abs_le_max_abs_abs (mem_matrixIcc.1 h₁ i j).1 (mem_matrixIcc.1 h₁ i j).2)
        (abs_le_max_abs_abs (mem_matrixIcc.1 h₂ i j).1 (mem_matrixIcc.1 h₂ i j).2))
        (div_nonneg (hd j) (hd i))
  have := (mem_matrixIcc.1 h₁ i i).1
  linarith

/-- **The separation of the scaled Gerschgorin parameters with the box widths**: for `w ≥ 0`
(the edge lengths `u - l` of a box) and `G₁, G₂` in `[H₁, H₂]`,
`gerschgorinAlpha G₁ G₂ w i · w i² / 4 ≤ c i / 8 · ‖w‖²` with
`c i = max 0 (-H₁ i i) + ∑ j ≠ i, max |H₁ i j| |H₂ i j|`.
The parameters with the scaling `d = u - l` of Adjiman–Dallwig–Floudas–Neumaier
[AdjimanDallwigFloudasNeumaier1998] are unbounded on thin boxes, but their separation shrinks with
the square of the diameter. For `w i = 0` the left side is `0`. -/
theorem gerschgorinAlpha_mul_sq_div_four_le {G₁ G₂ H₁ H₂ : Matrix ι ι ℝ}
    (h₁ : G₁ ∈ matrixIcc H₁ H₂) (h₂ : G₂ ∈ matrixIcc H₁ H₂) {w : ι → ℝ} (hw : 0 ≤ w) (i : ι) :
    gerschgorinAlpha G₁ G₂ w i * w i ^ 2 / 4 ≤
      (max 0 (-H₁ i i) + ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j|) / 8 * ‖w‖ ^ 2 := by
  have hM : ∀ j, 0 ≤ max |H₁ i j| |H₂ i j| := fun j ↦ (abs_nonneg _).trans (le_max_left _ _)
  have hc : 0 ≤ max 0 (-H₁ i i) + ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| :=
    add_nonneg (le_max_left _ _) (Finset.sum_nonneg fun j _ ↦ hM j)
  rcases (hw i).eq_or_lt with h0 | hpos
  · have h2 : w i ^ 2 = 0 := by rw [← h0]; simp
    rw [h2, mul_zero, zero_div]
    exact mul_nonneg (div_nonneg hc (by norm_num)) (sq_nonneg _)
  have hwt : ∀ j, w j ≤ ‖w‖ := fun j ↦ (le_abs_self _).trans (norm_le_pi_norm w j)
  have hm := gerschgorinAlpha_le_gerschgorinAlpha hw h₁ h₂ i
  have hS : (∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * w j / w i) * w i ^ 2 ≤
      (∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j|) * ‖w‖ ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have e : max |H₁ i j| |H₂ i j| * w j / w i * w i ^ 2 =
        max |H₁ i j| |H₂ i j| * (w j * w i) := by
      field_simp
    rw [e, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hwt j) (hwt i) hpos.le ((hw j).trans (hwt j)))
      (hM j)
  have hD : -H₁ i i * w i ^ 2 ≤ max 0 (-H₁ i i) * ‖w‖ ^ 2 :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hpos.le (hwt i) 2) (sq_nonneg _)
      (le_max_left _ _)
  have hH : gerschgorinAlpha H₁ H₂ w i * w i ^ 2 ≤
      (max 0 (-H₁ i i) + ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j|) / 2 * ‖w‖ ^ 2 := by
    simp only [gerschgorinAlpha]
    rw [max_mul_of_nonneg _ _ (sq_nonneg _), zero_mul]
    exact max_le (mul_nonneg (div_nonneg hc (by norm_num)) (sq_nonneg _)) (by linarith)
  have := mul_le_mul_of_nonneg_right hm (sq_nonneg (w i))
  linarith

/-- **The Gerschgorin bound for a symmetric interval matrix**: if the bounds `H₁, H₂` are
symmetric, every matrix `H` in `[H₁, H₂]`, symmetric or not, satisfies the bound of
`ConvexAnalysis.sum_mul_sq_le_of_mem_matrixIcc`, since its symmetric part `(H + Hᵀ) / 2` lies in
`[H₁, H₂]` and has the same quadratic form. Bounds can always be made symmetric: the symmetric
matrices of `[H₁, H₂]` lie in `[max H₁ H₁ᵀ, min H₂ H₂ᵀ]`, whose entries have no larger absolute
values. -/
theorem sum_mul_sq_le_of_mem_matrixIcc_of_isSymm {H H₁ H₂ : Matrix ι ι ℝ} (h₁ : H₁.IsSymm)
    (h₂ : H₂.IsSymm) (hmem : H ∈ matrixIcc H₁ H₂) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (v : ι → ℝ) :
    ∑ i, (H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i) * v i ^ 2 ≤
      ∑ i, ∑ j, H i j * (v i * v j) := by
  set S : Matrix ι ι ℝ := Matrix.of fun i j ↦ (H i j + H j i) / 2 with hS
  have hSs : S.IsSymm := Matrix.IsSymm.ext fun i j ↦ by simp [hS, add_comm]
  have hSm : S ∈ matrixIcc H₁ H₂ := mem_matrixIcc.2 fun i j ↦ by
    have a := mem_matrixIcc.1 hmem i j
    have b := mem_matrixIcc.1 hmem j i
    rw [h₁.apply i j, h₂.apply i j] at b
    simp only [hS, Matrix.of_apply]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hc : ∑ i, ∑ j, H j i * (v i * v j) = ∑ i, ∑ j, H i j * (v i * v j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hq : ∑ i, ∑ j, S i j * (v i * v j) = ∑ i, ∑ j, H i j * (v i * v j) := by
    calc ∑ i, ∑ j, S i j * (v i * v j)
        = (∑ i, ∑ j, H i j * (v i * v j) + ∑ i, ∑ j, H j i * (v i * v j)) / 2 := by
          simp only [hS, Matrix.of_apply, ← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [hc]; ring
  exact (sum_mul_sq_le_of_mem_matrixIcc hSs hSm hd v).trans hq.le

variable {f : (ι → ℝ) → ℝ} {α l u : ι → ℝ} {s : Set (ι → ℝ)}
  {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {f'' : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ}
  {H₁ H₂ : Matrix ι ι ℝ}

/-- **Rigorous αBB parameters from an interval Hessian** (Adjiman–Dallwig–Floudas–Neumaier
[AdjimanDallwigFloudasNeumaier1998], the scaled Gerschgorin method): if the second derivatives of
`f` on the convex set `s` have their matrices `(f'' x eᵢ eⱼ)` in the interval matrix `[H₁, H₂]`
with symmetric bounds, then for `d > 0` (for example the edge lengths `u - l` of the box) and
`α ≥ gerschgorinAlpha H₁ H₂ d` the αBB underestimator is convex on `s`. The second derivatives
need not be symmetric (`ConvexAnalysis.sum_mul_sq_le_of_mem_matrixIcc_of_isSymm`). -/
theorem convexOn_alphaBB_of_mem_matrixIcc {d : ι → ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f' (f'' x) s x)
    (hH : ∀ x ∈ s, Matrix.of (fun i j ↦ f'' x (Pi.single i 1) (Pi.single j 1)) ∈ matrixIcc H₁ H₂)
    (h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm) (hd : ∀ i, 0 < d i) (hα : gerschgorinAlpha H₁ H₂ d ≤ α) :
    ConvexOn ℝ s (alphaBB f α l u) := by
  refine convexOn_alphaBB hs hf hf' fun x hx v ↦ ?_
  have h1 := sum_mul_sq_le_of_mem_matrixIcc_of_isSymm h₁ h₂ (hH x hx) hd v
  simp only [Matrix.of_apply, ← apply_apply_eq_sum_sum] at h1
  have h2 : 0 ≤ ∑ i, ((H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i) +
      2 * α i) * v i ^ 2 := Finset.sum_nonneg fun i _ ↦ by
    have h3 : -(H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i) / 2 ≤
        α i := (le_max_right _ _).trans (hα i)
    exact mul_nonneg (by linarith) (sq_nonneg _)
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at h2
  linarith

/-- **Rigorous αBB parameters for a `C²` function on a box**: if `f` is `C²` on the box
`Icc l u` with `l < u`, and the matrices of its second derivative (within the box) lie in an
interval matrix `[H₁, H₂]` with symmetric bounds, then for `d > 0` and
`α ≥ gerschgorinAlpha H₁ H₂ d` the αBB underestimator is convex on the box. A convenience form of
`ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc`. -/
theorem convexOn_alphaBB_of_contDiffOn {d : ι → ℝ} (hf : ContDiffOn ℝ 2 f (Icc l u))
    (hlu : ∀ i, l i < u i)
    (hH : ∀ x ∈ Icc l u, Matrix.of (fun i j ↦ fderivWithin ℝ (fderivWithin ℝ f (Icc l u))
      (Icc l u) x (Pi.single i 1) (Pi.single j 1)) ∈ matrixIcc H₁ H₂)
    (h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm) (hd : ∀ i, 0 < d i) (hα : gerschgorinAlpha H₁ H₂ d ≤ α) :
    ConvexOn ℝ (Icc l u) (alphaBB f α l u) := by
  have hu : UniqueDiffOn ℝ (Icc l u) := by
    rw [← Set.pi_univ_Icc]
    exact UniqueDiffOn.univ_pi fun i ↦ uniqueDiffOn_Icc (hlu i)
  exact convexOn_alphaBB_of_mem_matrixIcc (convex_Icc l u)
    (fun x hx ↦ (hf.differentiableOn (by norm_num) x hx).hasFDerivWithinAt)
    (fun x hx ↦ ((hf.fderivWithin hu (m := 1) (by norm_num)).differentiableOn (by norm_num) x
      hx).hasFDerivWithinAt) hH h₁ h₂ hd hα

/-- **Convexity test from an interval Hessian**: if the second derivatives of `f` on the convex
set `s` have their matrices in `[H₁, H₂]` with symmetric bounds, and the scaled rows are
diagonally dominant, `∑ j ≠ i, max |H₁ i j| |H₂ i j| d j / d i ≤ H₁ i i` for some `d > 0`, then
`f` itself is convex on `s` (the scaled Gerschgorin parameters are `0`). -/
theorem convexOn_of_mem_matrixIcc {d : ι → ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f' (f'' x) s x)
    (hH : ∀ x ∈ s, Matrix.of (fun i j ↦ f'' x (Pi.single i 1) (Pi.single j 1)) ∈ matrixIcc H₁ H₂)
    (h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm) (hd : ∀ i, 0 < d i)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i ≤ H₁ i i) :
    ConvexOn ℝ s f := by
  have h := convexOn_alphaBB_of_mem_matrixIcc (α := 0) (l := 0) (u := 0) hs hf hf' hH h₁ h₂ hd
    fun i ↦ max_le le_rfl (by rw [Pi.zero_apply]; linarith [hdom i])
  rwa [alphaBB_zero] at h

/-- **Uniform αBB parameter from an interval Hessian** (the extended Gerschgorin method of
Adjiman–Dallwig–Floudas–Neumaier [AdjimanDallwigFloudasNeumaier1998]): if the second derivatives
of `f` on `s` have their matrices in `[H₁, H₂]` with symmetric bounds and
`m ≤ H₁ i i - ∑ j ≠ i, max |H₁ i j| |H₂ i j|` for all `i` (so `m` bounds the eigenvalues of all
matrices of `[H₁, H₂]` from below, `ConvexAnalysis.le_of_hasEigenvalue_of_mem_matrixIcc`), then
`α i ≥ -m / 2` makes the αBB underestimator convex on `s`. -/
theorem convexOn_alphaBB_of_mem_matrixIcc_of_le {m : ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f' (f'' x) s x)
    (hH : ∀ x ∈ s, Matrix.of (fun i j ↦ f'' x (Pi.single i 1) (Pi.single j 1)) ∈ matrixIcc H₁ H₂)
    (h₁ : H₁.IsSymm) (h₂ : H₂.IsSymm)
    (hm : ∀ i, m ≤ H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j|)
    (hα : ∀ i, -m / 2 ≤ α i) : ConvexOn ℝ s (alphaBB f α l u) := by
  refine convexOn_alphaBB_of_le_hessian hs hf hf' (fun x hx v ↦ ?_) hα
  have h1 := sum_mul_sq_le_of_mem_matrixIcc_of_isSymm h₁ h₂ (hH x hx)
    (d := fun _ ↦ 1) (fun _ ↦ one_pos) v
  simp only [Matrix.of_apply, ← apply_apply_eq_sum_sum, div_one, mul_one] at h1
  refine le_trans ?_ h1
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

end Gerschgorin

/-! ### Comparison with the McCormick envelope -/

section McCormick

variable {ι : Type*} [Fintype ι] {l u x : ι → ℝ} {i j : ι}

/-- The uniform αBB underestimator of `x i * x j` with `α = 1/2` is convex, for `i ≠ j`: the
Hessian `eᵢ eⱼᵀ + eⱼ eᵢᵀ` has the least eigenvalue `-1`, and `α = 1/2 = -(-1) / 2` is valid. -/
theorem convexOn_alphaBB_mul (hij : i ≠ j) :
    ConvexOn ℝ univ (alphaBB (fun y ↦ y i * y j) (fun _ ↦ 1 / 2) l u) := by
  classical
  set P : ι → (ι → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : ι ↦ ℝ) k with hP
  have hd : ∀ k (y : ι → ℝ), HasFDerivAt (fun y : ι → ℝ ↦ y k) (P k) y := fun k y ↦
    hasFDerivAt_apply k y
  refine convexOn_alphaBB (f' := fun y ↦ y i • P j + y j • P i)
    (f'' := fun _ ↦ (P i).smulRight (P j) + (P j).smulRight (P i)) convex_univ
    (fun y _ ↦ ?_) (fun y _ ↦ ?_) fun y _ v ↦ ?_
  · exact ((hd i y).mul (hd j y)).hasFDerivWithinAt
  · exact (((hd i y).smul_const (P j)).add ((hd j y).smul_const (P i))).hasFDerivWithinAt
  · have hpair : v i ^ 2 + v j ^ 2 ≤ ∑ k, v k ^ 2 := by
      rw [← Finset.sum_pair (f := fun k ↦ v k ^ 2) hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
        sq_nonneg _
    simp [hP, ← Finset.mul_sum]
    nlinarith [sq_nonneg (v i + v j)]

/-- **αBB is weaker than McCormick for a bilinear term**: for `i ≠ j`, the uniform αBB
underestimator of `x i * x j` with `α = 1/2` (the least uniform parameter, as the Hessian has
the eigenvalues `±1`; it is convex, `ConvexAnalysis.convexOn_alphaBB_mul`) lies below the
convex envelope of `x i * x j` on the box, which is the McCormick underestimator
(`ConvexAnalysis.convexEnvelope_apply_mul_apply`). A case of
`ConvexAnalysis.alphaBB_le_convexEnvelope`. -/
theorem alphaBB_mul_le_convexEnvelope (hij : i ≠ j) (hx : x ∈ Icc l u) :
    alphaBB (fun y ↦ y i * y j) (fun _ ↦ 1 / 2) l u x ≤
      convexEnvelope (Icc l u) (fun y ↦ y i * y j) x :=
  alphaBB_le_convexEnvelope (fun _ ↦ by norm_num)
    ((convexOn_alphaBB_mul hij).subset (subset_univ _) (convex_Icc l u)) hx

end McCormick

/-! ### Branch and bound with αBB bounds -/

namespace BranchAndBound

open Box

section AlphaBB

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} {a b : ι → ℝ}
  {α : (ι → ℝ) × (ι → ℝ) → ι → ℝ} {ω : ℝ → ℝ} {A : ι → ℝ}

/-- **The αBB underestimators are a box relaxation**: with parameters `α B ≥ 0` for the box `B`
(computed on each box, as in αBB) whose maximal separation `∑ i, α B i (B.2 i - B.1 i)² / 4`
(`ConvexAnalysis.sub_alphaBB_le`) is at most `ω ‖B.2 - B.1‖` on the boxes in `Icc a b`, the αBB
underestimators form a box relaxation of `f` with the gap `ω`. Convexity of the underestimators is
not needed for this. -/
theorem isBoxRelaxation_alphaBB
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hsep : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
      ∑ i, α B i * (B.2 i - B.1 i) ^ 2 / 4 ≤ ω ‖B.2 - B.1‖) :
    IsBoxRelaxation f a b (fun B ↦ alphaBB f (α B) B.1 B.2) ω where
  le B hB hBab _ hy := alphaBB_le (hα B hB hBab) hy
  sub_le B hB hBab y _ := (sub_alphaBB_le (hα B hB hBab) y).trans (hsep B hB hBab)

/-- **Bounded parameters give a box relaxation**: with parameters `0 ≤ α B ≤ A` on the boxes in
`Icc a b`, the αBB underestimators form a box relaxation of `f` with the gap
`(∑ i, A i) / 4 · diam²`. -/
theorem isBoxRelaxation_alphaBB_of_le
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A) :
    IsBoxRelaxation f a b (fun B ↦ alphaBB f (α B) B.1 B.2) fun t ↦ (∑ i, A i) / 4 * t ^ 2 :=
  isBoxRelaxation_alphaBB hα fun B hB hBab ↦ (sum_mul_sq_div_four_le (hα B hB hBab) _).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ hαA B hB hBab i) (by norm_num)) (sq_nonneg _))

/-- The gap `c · t²` of the αBB underestimators tends to `0` with the diameter `t`. -/
theorem tendsto_alphaBBGap (c : ℝ) : Tendsto (fun t : ℝ ↦ c * t ^ 2) (𝓝 0) (𝓝 0) := by
  simpa using ((continuous_pow 2).tendsto 0).const_mul c

/-- **Rigorous αBB on all boxes, fixed scaling**: if `[G₁ B, G₂ B]` is an interval Hessian on the
box `B` whose bounds lie in the interval Hessian `[H₁, H₂]` of the root box (as interval
arithmetic gives), the scaled Gerschgorin parameters `gerschgorinAlpha (G₁ B) (G₂ B) d` of the
boxes, for a fixed `d ≥ 0`, give a box relaxation with the gap
`(∑ i, gerschgorinAlpha H₁ H₂ d i) / 4 · diam²`. If `[G₁ B, G₂ B]` contains the Hessians on `B`
and `d > 0`, the relaxation of every box is convex on it
(`ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc`). -/
theorem isBoxRelaxation_alphaBB_gerschgorinAlpha [DecidableEq ι]
    {G₁ G₂ : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {H₁ H₂ : Matrix ι ι ℝ} {d : ι → ℝ} (hd : 0 ≤ d)
    (hG₁ : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
      G₁ B ∈ matrixIcc H₁ H₂)
    (hG₂ : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
      G₂ B ∈ matrixIcc H₁ H₂) :
    IsBoxRelaxation f a b (fun B ↦ alphaBB f (gerschgorinAlpha (G₁ B) (G₂ B) d) B.1 B.2)
      fun t ↦ (∑ i, gerschgorinAlpha H₁ H₂ d i) / 4 * t ^ 2 :=
  isBoxRelaxation_alphaBB_of_le (fun _ _ _ ↦ gerschgorinAlpha_nonneg _ _ _) fun B hB hBab ↦
    gerschgorinAlpha_le_gerschgorinAlpha hd (hG₁ B hB hBab) (hG₂ B hB hBab)

/-- **Rigorous αBB on all boxes, scaled by the box**: with the scaling `d = B.2 - B.1` of
Adjiman–Dallwig–Floudas–Neumaier [AdjimanDallwigFloudasNeumaier1998] by the edge lengths of each
box, and interval Hessians `[G₁ B, G₂ B]` whose bounds lie in `[H₁, H₂]`, the scaled Gerschgorin
parameters give a box relaxation with the gap
`(∑ i, (max 0 (-H₁ i i) + ∑ j ≠ i, max |H₁ i j| |H₂ i j|)) / 8 · diam²`
(`ConvexAnalysis.gerschgorinAlpha_mul_sq_div_four_le`), although the parameters are unbounded on
thin boxes. -/
theorem isBoxRelaxation_alphaBB_gerschgorinAlpha_sub [DecidableEq ι]
    {G₁ G₂ : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {H₁ H₂ : Matrix ι ι ℝ}
    (hG₁ : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
      G₁ B ∈ matrixIcc H₁ H₂)
    (hG₂ : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
      G₂ B ∈ matrixIcc H₁ H₂) :
    IsBoxRelaxation f a b
      (fun B ↦ alphaBB f (gerschgorinAlpha (G₁ B) (G₂ B) (B.2 - B.1)) B.1 B.2)
      fun t ↦ (∑ i, (max 0 (-H₁ i i) + ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j|)) / 8 *
        t ^ 2 :=
  isBoxRelaxation_alphaBB (fun _ _ _ ↦ gerschgorinAlpha_nonneg _ _ _) fun B hB hBab ↦ by
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      gerschgorinAlpha_mul_sq_div_four_le (hG₁ B hB hBab) (hG₂ B hB hBab) (sub_nonneg.2 hB) i

/-- The αBB underestimator with `α ≥ 0` on a box in `Icc a b` is bounded below on the box, for
`f` continuous on `Icc a b`. -/
theorem bddBelow_image_alphaBB (hf : ContinuousOn f (Icc a b)) {c : ι → ℝ} (hc : 0 ≤ c)
    {B : (ι → ℝ) × (ι → ℝ)} (hBab : Icc B.1 B.2 ⊆ Icc a b) :
    BddBelow (alphaBB f c B.1 B.2 '' (Icc B.1 B.2 ∩ D)) := by
  obtain ⟨m, hm⟩ := isCompact_Icc.bddBelow_image hf
  refine ⟨m - ∑ i, c i * (B.2 i - B.1 i) ^ 2 / 4, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have h1 := hm (mem_image_of_mem f (hBab hw.1))
  have h2 := sub_alphaBB_le (f := f) (l := B.1) (u := B.2) hc w
  linarith

variable [Nonempty ι] [DecidableEq ι]

/-- The **αBB bound** of the node `p` of the bisection tree of `Icc a b`: the infimum, over the
feasible part of the box `B` of `p`, of the αBB underestimator of `f` on `B` with the parameters
`α B`, the relaxation bound `ConvexAnalysis.BranchAndBound.relaxationBoxBound` of the αBB
underestimators. For convex underestimators (`ConvexAnalysis.convexOn_alphaBB`) and a convex
feasible set it is the optimal value of a convex program. On a node without a feasible point it
is the junk value `sInf ∅ = 0`; no theorem depends on it, and runs delete such nodes. -/
noncomputable def alphaBBBound (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ)
    (α : (ι → ℝ) × (ι → ℝ) → ι → ℝ) (a b : ι → ℝ) (p : List Bool) : ℝ :=
  relaxationBoxBound D (fun B ↦ alphaBB f (α B) B.1 B.2) (bisectionTree a b p)

/-- The αBB bounds are **lower bounds** of `f` on the feasible part of every node, for `f`
continuous on the box and nonnegative parameters on the nodes. -/
theorem isLowerBound_alphaBBBound (hα : ∀ p, 0 ≤ α (bisectionTree a b p)) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    IsLowerBound D f (bisectionSet a b) (alphaBBBound D f α a b) := fun p _ hy ↦
  (csInf_le (bddBelow_image_alphaBB hf (hα p) (bisectionSet_subset hab p))
    (mem_image_of_mem _ hy)).trans (alphaBB_le (hα p) hy.1)

/-- **Consistency of the αBB bounds**: for `f` continuous on the box and parameters that make the
αBB underestimators a box relaxation with a gap `ω t → 0` (for example
`ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB_of_le`), the αBB bound of a node is within
`ω (diam)` of the infimum of `f` on its feasible part. -/
theorem isConsistent_alphaBBBound
    (hR : IsBoxRelaxation f a b (fun B ↦ alphaBB f (α B) B.1 B.2) ω)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IsConsistent D f (bisectionSet a b) (alphaBBBound D f α a b) :=
  isConsistent_relaxationBoxBound hR hω hf (bisectionTree_fst_le_snd hab)
    (bisectionSet_subset hab)

/-- **The αBB bounds increase along the tree** when the parameters do not increase from a box to
its children (as for the scaled Gerschgorin parameters of nested interval Hessians with a fixed
scaling, `ConvexAnalysis.gerschgorinAlpha_le_gerschgorinAlpha`): the bound of a child with a
feasible point is at least the bound of its parent. -/
theorem alphaBBBound_le_cons (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {p : List Bool}
    {c : Bool} (hα : 0 ≤ α (bisectionTree a b (c :: p)))
    (hmono : α (bisectionTree a b (c :: p)) ≤ α (bisectionTree a b p))
    (hne : (bisectionSet a b (c :: p) ∩ D).Nonempty) :
    alphaBBBound D f α a b p ≤ alphaBBBound D f α a b (c :: p) := by
  have hsub : Icc (bisectionTree a b (c :: p)).1 (bisectionTree a b (c :: p)).2 ⊆
      Icc (bisectionTree a b p).1 (bisectionTree a b p).2 :=
    Icc_bisect_subset (bisectionTree_fst_le_snd hab p) c
  have hlu := (Icc_subset_Icc_iff (bisectionTree_fst_le_snd hab (c :: p))).1 hsub
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (csInf_le (bddBelow_image_alphaBB hf (hα.trans hmono) (bisectionSet_subset hab p))
    (mem_image_of_mem _ ⟨hsub hy.1, hy.2⟩)).trans (alphaBB_le_alphaBB hα hmono hlu.1 hlu.2 hy.1)

/-- **αBB branch and bound** is a branch and bound run: the best-first run that deletes by bound
and by infeasibility, for a nonempty `D` in the box, `f` continuous on the box, nonnegative
parameters on the nodes, and any choice `pt p` of a feasible point of every node that has one. -/
theorem isRun_alphaBB (hα : ∀ p, 0 ≤ α (bisectionTree a b p)) (hab : a ≤ b) (hD : D ⊆ Icc a b)
    (hne : D.Nonempty) (hf : ContinuousOn f (Icc a b)) {pt : List Bool → ι → ℝ}
    (hpt : ∀ p, (bisectionSet a b p ∩ D).Nonempty → pt p ∈ bisectionSet a b p ∩ D) :
    IsRun D f (bisectionSet a b) (alphaBBBound D f α a b)
      (bestFirstPrunedPartition D f (bisectionSet a b) (alphaBBBound D f α a b) pt)
      (bestFirstPrunedNode D f (bisectionSet a b) (alphaBBBound D f α a b) pt)
      fun k ↦ pt (bestFirstPrunedNode D f (bisectionSet a b) (alphaBBBound D f α a b) pt k) :=
  isRun_bestFirstPruned ((isSubdivision_bisectionSet hab).mono hD)
    (isLowerBound_alphaBBBound hα hab hf) hne hpt

variable {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool} {x : ℕ → ι → ℝ}

/-- On every run of αBB branch and bound whose parameters do not increase from a node to its
children, the bounds of the selected nodes **increase**. -/
theorem monotone_alphaBBBound (h : IsRun D f (bisectionSet a b) (alphaBBBound D f α a b) P sel x)
    (hα : ∀ p, 0 ≤ α (bisectionTree a b p)) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hmono : ∀ p c, α (bisectionTree a b (c :: p)) ≤ α (bisectionTree a b p)) :
    Monotone fun k ↦ alphaBBBound D f α a b (sel k) :=
  h.monotone_bound fun p c hne ↦ alphaBBBound_le_cons hab hf (hα _) (hmono p c) hne

/-- **Convergence of αBB branch and bound**: for `f` continuous on the box `Icc a b`, parameters
that make the αBB underestimators a box relaxation with a gap `ω t → 0` (for example
`ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB_of_le` for bounded parameters, or
`ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB_gerschgorinAlpha_sub`) and a closed
feasible set `D` in the box, on every run `f` has a minimizer `z` on `D`, and the αBB bounds of
the selected boxes and the incumbent values tend to `f z`. Convergence of αBB is proved by
Androulakis–Maranas–Floudas [AndroulakisMaranasFloudas1995]; here `f` need only be continuous,
convexity of the relaxations is not used, and the bound minimizes over the exact feasible part of
each box (relaxed nonconvex constraints are not covered). -/
theorem exists_isMinOn_and_tendsto_alphaBB
    (h : IsRun D f (bisectionSet a b) (alphaBBBound D f α a b) P sel x)
    (hR : IsBoxRelaxation f a b (fun B ↦ alphaBB f (α B) B.1 B.2) ω)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ z ∈ D, IsMinOn f D z ∧
      Tendsto (fun k ↦ alphaBBBound D f α a b (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (bestValue f x) atTop (𝓝 (f z)) :=
  exists_isMinOn_and_tendsto_relaxationBoxBound h hR hω hab hD hDc hf

/-- Every cluster point of the points evaluated by αBB branch and bound minimizes `f` on the
closed set `D`. -/
theorem isMinOn_of_mapClusterPt_alphaBB
    (h : IsRun D f (bisectionSet a b) (alphaBBBound D f α a b) P sel x)
    (hR : IsBoxRelaxation f a b (fun B ↦ alphaBB f (α B) B.1 B.2) ω)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D)
    (hf : ContinuousOn f (Icc a b)) {z : ι → ℝ} (hz : MapClusterPt z atTop x) :
    z ∈ D ∧ IsMinOn f D z :=
  isMinOn_of_mapClusterPt_relaxationBoxBound h hR hω hab hD hDc hf hz

/-- For feasible points `y k` at least as good as the incumbent value after step `k`, for
example the best points found so far, cluster points exist, and every one of them minimizes `f`
on the closed set `D`, for αBB branch and bound. -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent_alphaBB
    (h : IsRun D f (bisectionSet a b) (alphaBBBound D f α a b) P sel x)
    (hR : IsBoxRelaxation f a b (fun B ↦ alphaBB f (α B) B.1 B.2) ω)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D)
    (hf : ContinuousOn f (Icc a b)) {y : ℕ → ι → ℝ} (hyD : ∀ k, y k ∈ D)
    (hy : ∀ k, f (y k) ≤ bestValue f x k) :
    (∃ z, MapClusterPt z atTop y) ∧ ∀ z, MapClusterPt z atTop y → z ∈ D ∧ IsMinOn f D z :=
  isMinOn_of_mapClusterPt_of_le_incumbent_relaxationBoxBound h hR hω hab hD hDc hf hyD hy

/-- **Finite termination of αBB branch and bound**: for every `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds at some step, and then one of the evaluated points is
`ε`-optimal. -/
theorem exists_incumbent_sub_bound_le_alphaBB
    (h : IsRun D f (bisectionSet a b) (alphaBBBound D f α a b) P sel x)
    (hR : IsBoxRelaxation f a b (fun B ↦ alphaBB f (α B) B.1 B.2) ω)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) (hab : a ≤ b) (hD : D ⊆ Icc a b)
    (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, bestValue f x k - alphaBBBound D f α a b (sel k) ≤ ε ∧
      ∃ j ≤ k, ∀ y ∈ D, f (x j) ≤ f y + ε :=
  exists_incumbent_sub_bound_le_relaxationBoxBound h hR hω hab hD hf hε

/-- **Rigorous αBB branch and bound**: let `[G₁ B, G₂ B]` be interval Hessians with symmetric
bounds that contain the Hessian matrices `(f'' y eᵢ eⱼ)` of `f` on every box `B` of the bisection
tree, let `d B > 0` be scalings on these boxes (fixed, or the edge lengths `B.2 - B.1`, which are
positive on the tree of a box with `a < b`, `ConvexAnalysis.Box.bisectionTree_fst_lt_snd`), and
let the αBB underestimators with the scaled Gerschgorin parameters be a box relaxation with a gap
`ω t → 0` (`ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB_gerschgorinAlpha` and
`ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB_gerschgorinAlpha_sub` give it for interval
Hessians in that of the root box). Then the relaxation of every node is a convex underestimator
of `f` on its box, so every bound is the value of a convex program over a convex feasible set,
and on every run `f` has a minimizer `z` on the closed set `D`, and the bounds of the selected
nodes and the incumbent values tend to `f z`. -/
theorem convexOn_and_exists_isMinOn_and_tendsto_alphaBB
    {G₁ G₂ : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {d : (ι → ℝ) × (ι → ℝ) → ι → ℝ}
    {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {f'' : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ}
    (h : IsRun D f (bisectionSet a b)
      (alphaBBBound D f (fun B ↦ gerschgorinAlpha (G₁ B) (G₂ B) (d B)) a b) P sel x)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D)
    (hf : ∀ y ∈ Icc a b, HasFDerivWithinAt f (f' y) (Icc a b) y)
    (hf' : ∀ y ∈ Icc a b, HasFDerivWithinAt f' (f'' y) (Icc a b) y)
    (hG : ∀ p, ∀ y ∈ bisectionSet a b p,
      Matrix.of (fun i j ↦ f'' y (Pi.single i 1) (Pi.single j 1)) ∈
        matrixIcc (G₁ (bisectionTree a b p)) (G₂ (bisectionTree a b p)))
    (hG₁ : ∀ p, (G₁ (bisectionTree a b p)).IsSymm) (hG₂ : ∀ p, (G₂ (bisectionTree a b p)).IsSymm)
    (hd : ∀ p i, 0 < d (bisectionTree a b p) i)
    (hR : IsBoxRelaxation f a b
      (fun B ↦ alphaBB f (gerschgorinAlpha (G₁ B) (G₂ B) (d B)) B.1 B.2) ω)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) :
    (∀ p, ConvexOn ℝ (bisectionSet a b p) (alphaBB f
        (gerschgorinAlpha (G₁ (bisectionTree a b p)) (G₂ (bisectionTree a b p))
          (d (bisectionTree a b p))) (bisectionTree a b p).1 (bisectionTree a b p).2) ∧
      ∀ y ∈ bisectionSet a b p, alphaBB f
        (gerschgorinAlpha (G₁ (bisectionTree a b p)) (G₂ (bisectionTree a b p))
          (d (bisectionTree a b p))) (bisectionTree a b p).1 (bisectionTree a b p).2 y ≤ f y) ∧
    ∃ z ∈ D, IsMinOn f D z ∧
      Tendsto (fun k ↦ alphaBBBound D f (fun B ↦ gerschgorinAlpha (G₁ B) (G₂ B) (d B)) a b
        (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (bestValue f x) atTop (𝓝 (f z)) := by
  refine ⟨fun p ↦ ⟨?_, fun y hy ↦ alphaBB_le (gerschgorinAlpha_nonneg _ _ _) hy⟩,
    exists_isMinOn_and_tendsto_alphaBB h hR hω hab hD hDc
      fun y hy ↦ (hf y hy).continuousWithinAt⟩
  have hs := bisectionSet_subset hab p
  exact convexOn_alphaBB_of_mem_matrixIcc (convex_Icc _ _)
    (fun y hy ↦ (hf y (hs hy)).mono hs) (fun y hy ↦ (hf' y (hs hy)).mono hs) (hG p)
    (hG₁ p) (hG₂ p) (hd p) le_rfl

end AlphaBB

end BranchAndBound

end ConvexAnalysis
