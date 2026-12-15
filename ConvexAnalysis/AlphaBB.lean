/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.McCormick
public import ConvexAnalysis.IntervalNewton
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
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
  second derivative on a convex set in a real normed space is convex there.
* `ConvexAnalysis.convexOn_alphaBB`: **convexity** of `L` on a convex set `s` if
  `0 ≤ f'' x v v + 2 ∑ i, α i v i²` on `s`; `ConvexAnalysis.convexOn_alphaBB_of_le_hessian`: if
  `m ∑ i, v i² ≤ f'' x v v` and `α i ≥ -m / 2`, the condition `α ≥ max (0, -λ_min / 2)` of
  Androulakis–Maranas–Floudas [AndroulakisMaranasFloudas1995].
* `ConvexAnalysis.sum_mul_sq_le_sum_sum_mul_mul`, `ConvexAnalysis.sum_mul_sq_le_of_mem_matrixIcc`:
  the **scaled Gerschgorin bound** for the quadratic forms of the symmetric matrices of an
  interval matrix; `ConvexAnalysis.le_of_hasEigenvalue_of_mem_matrixIcc`: the extended
  Gerschgorin bound on the eigenvalues, from Mathlib's `eigenvalue_mem_ball`.
* `ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc`,
  `ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc_of_le`: **rigorous parameters from an
  interval Hessian** (Adjiman–Dallwig–Floudas–Neumaier [AdjimanDallwigFloudasNeumaier1998]): the
  scaled Gerschgorin parameters, and the uniform parameter from the extended Gerschgorin bound,
  make `L` convex; `ConvexAnalysis.gerschgorinAlpha_le_gerschgorinAlpha`: the parameters are
  monotone under inclusion of interval matrices.
* `ConvexAnalysis.alphaBB_mul_le_convexEnvelope`, `ConvexAnalysis.convexOn_alphaBB_mul`: for
  `x i * x j`, `i ≠ j`, the uniform αBB underestimator with the least valid parameter `α = 1/2` is
  convex and lies below the convex envelope, the McCormick underestimator.
* `ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB`: the αBB underestimators with
  parameters `0 ≤ α B ≤ A` are a box relaxation with the gap `(∑ i, A i) / 4 · diam²`;
  `ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB_gerschgorinAlpha`: so are those with the
  scaled Gerschgorin parameters of nested interval Hessians.
* `ConvexAnalysis.BranchAndBound.isLowerBound_alphaBBBound`,
  `ConvexAnalysis.BranchAndBound.isConsistent_alphaBBBound`,
  `ConvexAnalysis.BranchAndBound.alphaBBBound_le_cons`: the αBB bounds are valid, consistent, and
  increase along the tree for parameters that do not increase;
  `ConvexAnalysis.BranchAndBound.exists_isMinOn_and_tendsto_alphaBB`,
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_alphaBB`,
  `ConvexAnalysis.BranchAndBound.isMinOn_of_mapClusterPt_of_le_incumbent_alphaBB`,
  `ConvexAnalysis.BranchAndBound.exists_incumbent_sub_bound_le_alphaBB`: **convergence of αBB
  branch and bound** for `f` continuous on the box over a closed feasible set in the box;
  `ConvexAnalysis.BranchAndBound.isRun_alphaBB`: such runs exist.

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
* The Gerschgorin bounds for quadratic forms assume symmetric matrices, and the convexity theorems
  from interval Hessians assume `f'' x v w = f'' x w v`, which holds for `C²` functions (Mathlib's
  `ContDiffAt.isSymmSndFDerivAt`). The eigenvalue bound needs no symmetry. Only sufficient
  conditions for convexity are formalized.
* In αBB the parameters are computed on each box from an interval Hessian on that box, so the
  relaxation of a box `B` has its own parameters `α B`. Convergence needs only a uniform bound
  `0 ≤ α B ≤ A` on the boxes in the root box, not convexity: convexity makes the subproblems
  convex programs, the gap bound makes the bounds consistent. For interval Hessians computed by
  an inclusion isotone interval arithmetic, the scaled Gerschgorin parameters of a box are at most
  those of the root (`ConvexAnalysis.gerschgorinAlpha_le_gerschgorinAlpha`) for a fixed scaling
  `d`; the scaling `d = u - l` of the boxes themselves is not covered by this bound.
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
  pull request covers them. optlib and ReasBook (default branches) have nothing. Nothing is
  adapted.

## References

* [I. P. Androulakis, C. D. Maranas, C. A. Floudas, *αBB: A global optimization method for
  general constrained nonconvex problems*][AndroulakisMaranasFloudas1995], J. Global Optim. 7
  (1995).
* [C. D. Maranas, C. A. Floudas, *Global minimum potential energy conformations of small
  molecules*][MaranasFloudas1994], J. Global Optim. 4 (1994).
* [C. S. Adjiman, S. Dallwig, C. A. Floudas, A. Neumaier, *A global optimization method, αBB, for
  general twice-differentiable constrained NLPs — I. Theoretical
  advances*][AdjimanDallwigFloudasNeumaier1998], Comput. Chem. Eng. 22 (1998).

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
`0 ≤ f'' x v v` for `x ∈ s` and all `v`, then `f` is convex on `s`. The proof restricts `f` to
segments and applies Mathlib's one-dimensional `convexOn_of_hasDerivWithinAt2_nonneg`. -/
theorem convexOn_of_hasFDerivWithinAt2_nonneg (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f' (f'' x) s x)
    (hf'' : ∀ x ∈ s, ∀ v, 0 ≤ f'' x v v) : ConvexOn ℝ s f := by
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
      fun t ht ↦ hf'' _ (hmaps (interior_subset ht)) _
  have h := hc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have e : (1 - b) • x + b • y = x + b • (y - x) := by module
  rw [e]
  simpa [hg_def] using h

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

/-- The separation in terms of the diameter `‖u - l‖` of the box in the sup norm:
`f x - L x ≤ (∑ i, α i) / 4 · ‖u - l‖²`, for `α ≥ 0`. -/
theorem sub_alphaBB_le_norm (hα : 0 ≤ α) (x : ι → ℝ) :
    f x - alphaBB f α l u x ≤ (∑ i, α i) / 4 * ‖u - l‖ ^ 2 := by
  refine (sub_alphaBB_le hα x).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : (u i - l i) ^ 2 ≤ ‖u - l‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (u - l) i) 2
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left h (div_nonneg (hα i) (by norm_num))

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
    fun x hx v ↦ ?_
  convert hα x hx v using 2
  simp [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Convexity of the αBB underestimator from a lower Hessian bound**: if
`m ∑ i, v i² ≤ f'' x v v` on `s` (a lower bound `m` on the eigenvalues of the Hessian) and
`α i ≥ -m / 2` for all `i`, then `L` is convex on `s`. With `α ≥ 0` for `L ≤ f`, this is the
condition `α ≥ max (0, -λ_min / 2)` of Androulakis–Maranas–Floudas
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
method; `d = 1` is the extended Gerschgorin method). -/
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
  have hs : ∀ (z : ι → ℝ) (i : ι), Pi.single i (z i) = z i • (Pi.single i 1 : ι → ℝ) :=
    fun z i ↦ by
      ext k
      by_cases h : k = i
      · subst h
        simp
      · simp [h]
  have hv : ∀ z : ι → ℝ, z = ∑ i, z i • (Pi.single i 1 : ι → ℝ) := fun z ↦ by
    conv_lhs => rw [← Finset.univ_sum_single z]
    simp only [hs z]
  conv_lhs => rw [hv v, hv w]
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

variable {f : (ι → ℝ) → ℝ} {α l u : ι → ℝ} {s : Set (ι → ℝ)}
  {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {f'' : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ}
  {H₁ H₂ : Matrix ι ι ℝ}

omit [Fintype ι] in
/-- The Hessian matrices `(f'' x eᵢ eⱼ)` are symmetric if the second derivatives are. -/
private theorem isSymm_of_hessian (hsymm : ∀ x ∈ s, ∀ v w, f'' x v w = f'' x w v)
    {x : ι → ℝ} (hx : x ∈ s) :
    (Matrix.of fun i j ↦ f'' x (Pi.single i 1) (Pi.single j 1)).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [hsymm x hx (Pi.single j 1)]

/-- **Rigorous αBB parameters from an interval Hessian** (Adjiman–Dallwig–Floudas–Neumaier
[AdjimanDallwigFloudasNeumaier1998], the scaled Gerschgorin method): if the (symmetric) second
derivatives of `f` on the convex set `s` have their matrices `(f'' x eᵢ eⱼ)` in the interval
matrix `[H₁, H₂]`, then for `d > 0` and `α ≥ gerschgorinAlpha H₁ H₂ d` the αBB underestimator is
convex on `s`. -/
theorem convexOn_alphaBB_of_mem_matrixIcc {d : ι → ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f' (f'' x) s x)
    (hsymm : ∀ x ∈ s, ∀ v w, f'' x v w = f'' x w v)
    (hH : ∀ x ∈ s, Matrix.of (fun i j ↦ f'' x (Pi.single i 1) (Pi.single j 1)) ∈ matrixIcc H₁ H₂)
    (hd : ∀ i, 0 < d i) (hα : gerschgorinAlpha H₁ H₂ d ≤ α) :
    ConvexOn ℝ s (alphaBB f α l u) := by
  refine convexOn_alphaBB hs hf hf' fun x hx v ↦ ?_
  have h1 := sum_mul_sq_le_of_mem_matrixIcc (isSymm_of_hessian hsymm hx) (hH x hx) hd v
  simp only [Matrix.of_apply, ← apply_apply_eq_sum_sum] at h1
  have h2 : 0 ≤ ∑ i, ((H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i) +
      2 * α i) * v i ^ 2 := Finset.sum_nonneg fun i _ ↦ by
    have h3 : -(H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j| * d j / d i) / 2 ≤
        α i := (le_max_right _ _).trans (hα i)
    exact mul_nonneg (by linarith) (sq_nonneg _)
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at h2
  linarith

/-- **Uniform αBB parameter from an interval Hessian** (the extended Gerschgorin method of
Adjiman–Dallwig–Floudas–Neumaier [AdjimanDallwigFloudasNeumaier1998]): if the (symmetric) second
derivatives of `f` on `s` have their matrices in `[H₁, H₂]` and
`m ≤ H₁ i i - ∑ j ≠ i, max |H₁ i j| |H₂ i j|` for all `i` (a lower bound on the eigenvalues of all
Hessians), then `α i ≥ -m / 2` makes the αBB underestimator convex on `s`. -/
theorem convexOn_alphaBB_of_mem_matrixIcc_of_le {m : ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f' (f'' x) s x)
    (hsymm : ∀ x ∈ s, ∀ v w, f'' x v w = f'' x w v)
    (hH : ∀ x ∈ s, Matrix.of (fun i j ↦ f'' x (Pi.single i 1) (Pi.single j 1)) ∈ matrixIcc H₁ H₂)
    (hm : ∀ i, m ≤ H₁ i i - ∑ j ∈ Finset.univ.erase i, max |H₁ i j| |H₂ i j|)
    (hα : ∀ i, -m / 2 ≤ α i) : ConvexOn ℝ s (alphaBB f α l u) := by
  refine convexOn_alphaBB_of_le_hessian hs hf hf' (fun x hx v ↦ ?_) hα
  have h1 := sum_mul_sq_le_of_mem_matrixIcc (isSymm_of_hessian hsymm hx) (hH x hx)
    (d := fun _ ↦ 1) (fun _ ↦ one_pos) v
  simp only [Matrix.of_apply, ← apply_apply_eq_sum_sum, div_one, mul_one] at h1
  refine le_trans ?_ h1
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

end Gerschgorin

/-! ### Comparison with the McCormick envelope -/

section McCormick

variable {ι : Type*} [Fintype ι] {l u x : ι → ℝ} {i j : ι}

private theorem min_mul_le_add {a a' b b' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b)
    (hb' : 0 ≤ b') (h : a * b ≤ a' * b') : a * b ≤ (a * a' + b * b') / 2 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hG : 0 ≤ (a * a' + b * b') / 2 := by positivity
  have h2 : (a * b) ^ 2 ≤ ((a * a' + b * b') / 2) ^ 2 := by
    nlinarith [sq_nonneg (a * a' - b * b'), mul_le_mul_of_nonneg_left h hab]
  exact (pow_le_pow_iff_left₀ hab hG two_ne_zero).1 h2

/-- **αBB is weaker than McCormick for a bilinear term**: for `i ≠ j`, the uniform αBB
underestimator of `x i * x j` with `α = 1/2` (the least uniform parameter, as the Hessian has
the eigenvalues `±1`; it is convex, `ConvexAnalysis.convexOn_alphaBB_mul`) lies below the
convex envelope of `x i * x j` on the box, which is the McCormick underestimator
(`ConvexAnalysis.convexEnvelope_apply_mul_apply`). -/
theorem alphaBB_mul_le_convexEnvelope (hij : i ≠ j) (hx : x ∈ Icc l u) :
    alphaBB (fun y ↦ y i * y j) (fun _ ↦ 1 / 2) l u x ≤
      convexEnvelope (Icc l u) (fun y ↦ y i * y j) x := by
  classical
  rw [convexEnvelope_apply_mul_apply hij hx, mcCormickLower]
  have hsep := sub_alphaBB (fun y ↦ y i * y j) (fun _ ↦ 1 / 2) l u x
  have hpair : 1 / 2 * ((x i - l i) * (u i - x i)) + 1 / 2 * ((x j - l j) * (u j - x j)) ≤
      ∑ k, 1 / 2 * ((x k - l k) * (u k - x k)) := by
    rw [← Finset.sum_pair (f := fun k ↦ 1 / 2 * ((x k - l k) * (u k - x k))) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
      mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.2 (hx.1 k)) (sub_nonneg.2 (hx.2 k)))
  have a1 := sub_nonneg.2 (hx.1 i)
  have a2 := sub_nonneg.2 (hx.2 i)
  have a3 := sub_nonneg.2 (hx.1 j)
  have a4 := sub_nonneg.2 (hx.2 j)
  rcases le_total ((x i - l i) * (x j - l j)) ((u i - x i) * (u j - x j)) with h | h
  · have := min_mul_le_add a1 a2 a3 a4 h
    exact le_max_of_le_left (by nlinarith)
  · have := min_mul_le_add a2 a1 a4 a3 h
    exact le_max_of_le_right (by nlinarith)

/-- The uniform αBB underestimator of `x i * x j` with `α = 1/2` is convex, for `i ≠ j`: the
Hessian `eᵢ eⱼᵀ + eⱼ eᵢᵀ` has the least eigenvalue `-1`, and `α = 1/2 = -(-1) / 2` is valid. -/
theorem convexOn_alphaBB_mul [DecidableEq ι] (hij : i ≠ j) :
    ConvexOn ℝ univ (alphaBB (fun y ↦ y i * y j) (fun _ ↦ 1 / 2) l u) := by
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

end McCormick

/-! ### Branch and bound with αBB bounds -/

namespace BranchAndBound

open Box

section AlphaBB

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {D : Set (ι → ℝ)} {a b : ι → ℝ}
  {α : (ι → ℝ) × (ι → ℝ) → ι → ℝ} {A : ι → ℝ}

/-- **The αBB underestimators are a box relaxation**: with parameters `α B` for the box `B`
(computed on each box, as in αBB) that are nonnegative and bounded by `A` on the boxes in
`Icc a b`, the αBB underestimators form a box relaxation of `f` with the gap
`(∑ i, A i) / 4 · diam²` (the maximal separation, `ConvexAnalysis.sub_alphaBB_le`). Convexity of
the underestimators is not needed for this. -/
theorem isBoxRelaxation_alphaBB
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A) :
    IsBoxRelaxation f a b (fun B ↦ alphaBB f (α B) B.1 B.2) fun t ↦ (∑ i, A i) / 4 * t ^ 2 where
  le B hB hBab _ hy := alphaBB_le (hα B hB hBab) hy
  sub_le B hB hBab y _ := (sub_alphaBB_le_norm (hα B hB hBab) y).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ hαA B hB hBab i) (by norm_num)) (sq_nonneg _))

/-- The gap `c · t²` of the αBB underestimators tends to `0` with the diameter `t`. -/
theorem tendsto_alphaBBGap (A : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ (∑ i, A i) / 4 * t ^ 2) (𝓝 0) (𝓝 0) := by
  simpa using ((continuous_pow 2).tendsto 0).const_mul ((∑ i, A i) / 4)

/-- **Rigorous αBB on all boxes**: if `[G₁ B, G₂ B]` is an interval Hessian on the box `B` whose
bounds lie in the interval Hessian `[H₁, H₂]` of the root box (as interval arithmetic gives), the
scaled Gerschgorin parameters `gerschgorinAlpha (G₁ B) (G₂ B) d` of the boxes give a box
relaxation with the gap `(∑ i, gerschgorinAlpha H₁ H₂ d i) / 4 · diam²`. If `[G₁ B, G₂ B]`
contains the Hessians on `B` and `d > 0`, the relaxation of every box is convex on it
(`ConvexAnalysis.convexOn_alphaBB_of_mem_matrixIcc`). -/
theorem isBoxRelaxation_alphaBB_gerschgorinAlpha [DecidableEq ι]
    {G₁ G₂ : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {H₁ H₂ : Matrix ι ι ℝ} {d : ι → ℝ} (hd : 0 ≤ d)
    (hG₁ : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
      G₁ B ∈ matrixIcc H₁ H₂)
    (hG₂ : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b →
      G₂ B ∈ matrixIcc H₁ H₂) :
    IsBoxRelaxation f a b (fun B ↦ alphaBB f (gerschgorinAlpha (G₁ B) (G₂ B) d) B.1 B.2)
      fun t ↦ (∑ i, gerschgorinAlpha H₁ H₂ d i) / 4 * t ^ 2 :=
  isBoxRelaxation_alphaBB (fun _ _ _ ↦ gerschgorinAlpha_nonneg _ _ _) fun B hB hBab ↦
    gerschgorinAlpha_le_gerschgorinAlpha hd (hG₁ B hB hBab) (hG₂ B hB hBab)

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
continuous on the box and parameters as in
`ConvexAnalysis.BranchAndBound.isBoxRelaxation_alphaBB`. -/
theorem isLowerBound_alphaBBBound
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IsLowerBound D f (bisectionSet a b) (alphaBBBound D f α a b) :=
  isLowerBound_relaxationBoxBound (isBoxRelaxation_alphaBB hα hαA) hf
    (bisectionTree_fst_le_snd hab) (bisectionSet_subset hab)

/-- **Consistency of the αBB bounds**: for `f` continuous on the box and bounded parameters, the
αBB bound of a node is within `(∑ i, A i) / 4 · diam²` of the infimum of `f` on its feasible
part. -/
theorem isConsistent_alphaBBBound
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IsConsistent D f (bisectionSet a b) (alphaBBBound D f α a b) :=
  isConsistent_relaxationBoxBound (isBoxRelaxation_alphaBB hα hαA) (tendsto_alphaBBGap A) hf
    (bisectionTree_fst_le_snd hab) (bisectionSet_subset hab)

/-- **The αBB bounds increase along the tree** when the parameters do not increase from a box to
its children (as for the scaled Gerschgorin parameters of nested interval Hessians,
`ConvexAnalysis.gerschgorinAlpha_le_gerschgorinAlpha`): the bound of a child with a feasible
point is at least the bound of its parent. -/
theorem alphaBBBound_le_cons
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {p : List Bool} {c : Bool}
    (hne : (bisectionSet a b (c :: p) ∩ D).Nonempty)
    (hmono : α (bisectionTree a b (c :: p)) ≤ α (bisectionTree a b p)) :
    alphaBBBound D f α a b p ≤ alphaBBBound D f α a b (c :: p) := by
  have hsub : Icc (bisectionTree a b (c :: p)).1 (bisectionTree a b (c :: p)).2 ⊆
      Icc (bisectionTree a b p).1 (bisectionTree a b p).2 :=
    Icc_bisect_subset (bisectionTree_fst_le_snd hab p) c
  have hlu := (Icc_subset_Icc_iff (bisectionTree_fst_le_snd hab (c :: p))).1 hsub
  exact relaxationBoxBound_le_relaxationBoxBound (isBoxRelaxation_alphaBB hα hαA) hf
    (bisectionTree_fst_le_snd hab p) (bisectionSet_subset hab p) hsub hne fun y hy ↦
      alphaBB_le_alphaBB (hα _ (bisectionTree_fst_le_snd hab _) (bisectionSet_subset hab _))
        hmono hlu.1 hlu.2 hy.1

/-- **αBB branch and bound** is a branch and bound run: the best-first run that deletes by bound
and by infeasibility, for a nonempty `D` in the box, `f` continuous on the box, and any choice
`pt p` of a feasible point of every node that has one. -/
theorem isRun_alphaBB
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hne : D.Nonempty) (hf : ContinuousOn f (Icc a b))
    {pt : List Bool → ι → ℝ}
    (hpt : ∀ p, (bisectionSet a b p ∩ D).Nonempty → pt p ∈ bisectionSet a b p ∩ D) :
    IsRun D f (bisectionSet a b) (alphaBBBound D f α a b)
      (bestFirstPrunedPartition D f (bisectionSet a b) (alphaBBBound D f α a b) pt)
      (bestFirstPrunedNode D f (bisectionSet a b) (alphaBBBound D f α a b) pt)
      fun k ↦ pt (bestFirstPrunedNode D f (bisectionSet a b) (alphaBBBound D f α a b) pt k) :=
  isRun_relaxationBoxBound (isBoxRelaxation_alphaBB hα hαA) hab hD hne hf hpt

variable {P : ℕ → Finset (List Bool)} {sel : ℕ → List Bool} {x : ℕ → ι → ℝ}

/-- **Convergence of αBB branch and bound**: for `f` continuous on the box `Icc a b`, parameters
`0 ≤ α B ≤ A` on the boxes in `Icc a b` and a closed feasible set `D` in the box, on every run
`f` has a minimizer `z` on `D`, and the αBB bounds of the selected boxes and the incumbent values
tend to `f z` (Androulakis–Maranas–Floudas [AndroulakisMaranasFloudas1995], for the
box-constrained problem). -/
theorem exists_isMinOn_and_tendsto_alphaBB
    (h : IsRun D f (bisectionSet a b) (alphaBBBound D f α a b) P sel x)
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hf : ContinuousOn f (Icc a b)) :
    ∃ z ∈ D, IsMinOn f D z ∧
      Tendsto (fun k ↦ alphaBBBound D f α a b (sel k)) atTop (𝓝 (f z)) ∧
      Tendsto (incumbent f x) atTop (𝓝 (f z)) :=
  exists_isMinOn_and_tendsto_relaxationBoxBound h (isBoxRelaxation_alphaBB hα hαA)
    (tendsto_alphaBBGap A) hab hD hDc hf

/-- Every cluster point of the points evaluated by αBB branch and bound minimizes `f` on the
closed set `D`. -/
theorem isMinOn_of_mapClusterPt_alphaBB
    (h : IsRun D f (bisectionSet a b) (alphaBBBound D f α a b) P sel x)
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hf : ContinuousOn f (Icc a b))
    {z : ι → ℝ} (hz : MapClusterPt z atTop x) : z ∈ D ∧ IsMinOn f D z :=
  isMinOn_of_mapClusterPt_relaxationBoxBound h (isBoxRelaxation_alphaBB hα hαA)
    (tendsto_alphaBBGap A) hab hD hDc hf hz

/-- For feasible points `y k` at least as good as the incumbent value after step `k`, for
example the best points found so far, cluster points exist, and every one of them minimizes `f`
on the closed set `D`, for αBB branch and bound. -/
theorem isMinOn_of_mapClusterPt_of_le_incumbent_alphaBB
    (h : IsRun D f (bisectionSet a b) (alphaBBBound D f α a b) P sel x)
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hDc : IsClosed D) (hf : ContinuousOn f (Icc a b))
    {y : ℕ → ι → ℝ} (hyD : ∀ k, y k ∈ D) (hy : ∀ k, f (y k) ≤ incumbent f x k) :
    (∃ z, MapClusterPt z atTop y) ∧ ∀ z, MapClusterPt z atTop y → z ∈ D ∧ IsMinOn f D z :=
  isMinOn_of_mapClusterPt_of_le_incumbent_relaxationBoxBound h (isBoxRelaxation_alphaBB hα hαA)
    (tendsto_alphaBBGap A) hab hD hDc hf hyD hy

/-- **Finite termination of αBB branch and bound**: for every `ε > 0`, the stopping test
`incumbent - bound ≤ ε` holds at some step, and then one of the evaluated points is
`ε`-optimal. -/
theorem exists_incumbent_sub_bound_le_alphaBB
    (h : IsRun D f (bisectionSet a b) (alphaBBBound D f α a b) P sel x)
    (hα : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → 0 ≤ α B)
    (hαA : ∀ B : (ι → ℝ) × (ι → ℝ), B.1 ≤ B.2 → Icc B.1 B.2 ⊆ Icc a b → α B ≤ A)
    (hab : a ≤ b) (hD : D ⊆ Icc a b) (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, incumbent f x k - alphaBBBound D f α a b (sel k) ≤ ε ∧
      ∃ j ≤ k, ∀ y ∈ D, f (x j) ≤ f y + ε :=
  exists_incumbent_sub_bound_le_relaxationBoxBound h (isBoxRelaxation_alphaBB hα hαA)
    (tendsto_alphaBBGap A) hab hD hf hε

end AlphaBB

end BranchAndBound

end ConvexAnalysis
