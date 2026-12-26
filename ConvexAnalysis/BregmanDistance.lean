/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Bregman distances

For a function `w` on a real normed space `E` with derivative `w'`, the Bregman distance is
`B(x, y) = w x - w y - w' y (x - y)`, the error at `x` of the linearization of `w` at `y`. It
replaces `‖x - y‖² / 2` in first-order methods for norms that do not come from an inner product.
This file defines it and proves the facts that these methods use: its sign, the lower bound for
strongly convex `w`, and the three-points identity.

## Main definitions

* `ConvexAnalysis.bregmanDist w w' x y`: the Bregman distance `w x - w y - w' y (x - y)`.

## Main statements

* `ConvexAnalysis.bregmanDist_add_bregmanDist_sub`: the **three-points identity**
  `B(c, a) + B(a, b) - B(c, b) = (w' b - w' a) (c - a)`, for any `w` and `w'`
  [Beck, Lemma 9.11][Beck].
* `ConvexAnalysis.StrongConvexOn.le_bregmanDist`: `σ / 2 ‖x - y‖² ≤ B(x, y)` for `x, y ∈ C`, if `w`
  is `σ`-strongly convex on `C` and `w' y` is its derivative within `C` at `y`
  [Beck, Lemma 9.4 (a)][Beck]; for `σ > 0`, `B(x, y) = 0` iff `x = y`
  (`ConvexAnalysis.StrongConvexOn.bregmanDist_eq_zero_iff`, [Beck, Lemma 9.4 (b)][Beck]).
* `ConvexAnalysis.ConvexOn.bregmanDist_nonneg`: `0 ≤ B(x, y)` if `w` is only convex on `C`, and
  conversely (`ConvexAnalysis.convexOn_iff_forall_bregmanDist_nonneg`).
* `ConvexAnalysis.strongConvexOn_bregmanDist`: `B(·, y)` is as strongly convex as `w`; with
  derivative `w' x - w' y` at `x` (`ConvexAnalysis.hasFDerivWithinAt_bregmanDist`).
* `ConvexAnalysis.tendsto_bregmanDist_of_norm_le`,
  `ConvexAnalysis.tendsto_bregmanDist_of_continuousWithinAt`: `B(z, y n) → 0` for `y n → z`, if `w`
  is continuous at `z` and the derivatives `w' (y n)` are bounded, or `w'` is continuous at `z`.
* `ConvexAnalysis.bregmanDist_half_norm_sq`: `B(x, y) = ‖x - y‖² / 2` for `w = ‖·‖² / 2` in a real
  inner product space.
* `ConvexAnalysis.half_dotProduct_mulVec_add_sub`,
  `ConvexAnalysis.hasFDerivAt_half_dotProduct_mulVec_add`,
  `ConvexAnalysis.convexOn_half_dotProduct_mulVec_add`: expansion, derivative and convexity of the
  quadratic function `½ xᵀ A x + bᵀ x` on `ι → ℝ`, whose Bregman distance is
  `½ (x - y)ᵀ A (x - y)`.

## Implementation notes

**The derivative is an argument.** `w : E → ℝ` and `w' : E → StrongDual ℝ E` are arbitrary maps, and
that `w' y` is a derivative of `w` is a hypothesis of the theorems, at the points where they need
it. Beck takes an extended valued `ω`, differentiable at the points where it has subgradients, and
defines `B` on `dom ω × dom ∂ω`. Here the domain is carried by the set `C` in the theorems (values
of `w` outside `C` do not matter), and an extended valued `ω` enters as `fun x ↦ (ω x).toReal`. With
an explicit `w'` a formula such as `log y + 1` for the entropy can be used at every point, although
it is a derivative only where all `y i > 0`. Mathlib's `fderiv ℝ w` is a possible choice of `w'`; it
is `0` where `w` is not differentiable.

The derivatives are taken within `C` (`HasFDerivWithinAt w (w' y) C y`), so `w` need not be
differentiable on a neighbourhood of `y` in `E`, and its values outside `C` do not matter.

**Mathlib.** There is no Bregman distance in Mathlib, and no pull request mentions one (searched on
2026-12-26 for Bregman, mirror descent, Legendre function). optlib has none either.
ReasBook formalizes [Beck, Chapter 9][Beck] (branch `v4.30.0`, on finite-dimensional spaces):
Bregman distances, the three-points lemma and mirror descent with its rates; see `BregmanProx.lean`
and `MirrorDescent.lean`. Nothing is adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Sections 9.1 and 9.2. Beck
  works in finite-dimensional normed spaces.
* [G. Chen, M. Teboulle, *Convergence analysis of a proximal-like minimization algorithm using
  Bregman functions*][ChenTeboulle1993], SIAM J. Optim. 3, 1993.

## Tags

Bregman distance, Bregman divergence, three-points lemma, strongly convex
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Bregman distance** `B(x, y) = w x - w y - w' y (x - y)` of a function `w : E → ℝ` with
derivative `w'` [Beck, Definition 9.2][Beck]. The map `w'` is arbitrary; that `w' y` is a derivative
of `w` at `y` is a hypothesis of the theorems. It is not symmetric in general. -/
def bregmanDist (w : E → ℝ) (w' : E → StrongDual ℝ E) (x y : E) : ℝ :=
  w x - w y - w' y (x - y)

variable {w ψ : E → ℝ} {w' : E → StrongDual ℝ E} {C : Set E} {σ : ℝ} {x y : E}

/-- The Bregman distance of a point to itself is `0`. -/
@[simp]
theorem bregmanDist_self (w : E → ℝ) (w' : E → StrongDual ℝ E) (x : E) :
    bregmanDist w w' x x = 0 := by
  simp [bregmanDist]

/-- The **three-points identity** [Beck, Lemma 9.11][Beck], due to
Chen and Teboulle [ChenTeboulle1993]:
`B(c, a) + B(a, b) - B(c, b) = (w' b - w' a) (c - a)`. It is algebra and needs no property of `w`
and `w'`. For `w = ‖·‖² / 2` it is the law of cosines. -/
theorem bregmanDist_add_bregmanDist_sub (w : E → ℝ) (w' : E → StrongDual ℝ E) (a b c : E) :
    bregmanDist w w' c a + bregmanDist w w' a b - bregmanDist w w' c b = (w' b - w' a) (c - a) := by
  have h : c - b = (c - a) + (a - b) := by abel
  simp only [bregmanDist, sub_apply]
  rw [h, map_add]
  ring

/-- The symmetrized Bregman distance: `B(x, y) + B(y, x) = (w' x - w' y) (x - y)`. -/
theorem bregmanDist_add_bregmanDist_swap (w : E → ℝ) (w' : E → StrongDual ℝ E) (x y : E) :
    bregmanDist w w' x y + bregmanDist w w' y x = (w' x - w' y) (x - y) := by
  simpa using bregmanDist_add_bregmanDist_sub w w' y x x

/-- The derivative of `B(·, y)` within `C` at `x` is `w' x - w' y`, if that of `w` is `w' x`. -/
theorem hasFDerivWithinAt_bregmanDist (hw' : HasFDerivWithinAt w (w' x) C x) (y : E) :
    HasFDerivWithinAt (fun z ↦ bregmanDist w w' z y) (w' x - w' y) C x := by
  have h := (hw'.sub_const (w y)).sub ((w' y).hasFDerivWithinAt.sub_const (w' y y))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) ?_ <;>
    simp [bregmanDist, map_sub]

/-- The difference quotients of `w` at `y ∈ C` along a segment of the convex set `C` converge to the
derivative within `C`. -/
theorem tendsto_slope_of_hasFDerivWithinAt {L : StrongDual ℝ E} (hC : Convex ℝ C) (hx : x ∈ C)
    (hy : y ∈ C) (hw : HasFDerivWithinAt w L C y) :
    Tendsto (fun s : ℝ ↦ (w (y + s • (x - y)) - w y) / s) (𝓝[>] 0) (𝓝 (L (x - y))) := by
  have h : HasDerivWithinAt (fun s : ℝ ↦ w (y + s • (x - y))) (L (x - y))
      ((fun s : ℝ ↦ y + s • (x - y)) ⁻¹' C) 0 := hw.hasLineDerivWithinAt (x - y)
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ w (y + s • (x - y))) (L (x - y)) (Ioo 0 1) 0 :=
    h.mono fun s hs ↦ hC.add_smul_sub_mem hy hx ⟨hs.1.le, hs.2.le⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), nhdsWithin_Ioo_eq_nhdsGT one_pos] at h1
  refine h1.congr fun s ↦ ?_
  simp [slope_def_field]

/-- The **lower bound of the Bregman distance** [Beck, Lemma 9.4 (a)][Beck]: if `w` is `σ`-strongly
convex on `C` and `w' y` is its derivative within `C` at `y ∈ C`, then `σ / 2 ‖x - y‖² ≤ B(x, y)`
for every `x ∈ C`. The norm is that of `E`, and `σ` may have any sign. -/
theorem StrongConvexOn.le_bregmanDist (hw : StrongConvexOn C σ w) (hx : x ∈ C) (hy : y ∈ C)
    (hw' : HasFDerivWithinAt w (w' y) C y) : σ / 2 * ‖x - y‖ ^ 2 ≤ bregmanDist w w' x y := by
  have h1 := tendsto_slope_of_hasFDerivWithinAt hw.1 hx hy hw'
  have h2 : Tendsto (fun s : ℝ ↦ w x - w y - (1 - s) * (σ / 2 * ‖x - y‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (w x - w y - (1 - 0) * (σ / 2 * ‖x - y‖ ^ 2))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    have h := hw.2 hx hy hs.1.le (sub_nonneg.2 hs.2.le) (by ring)
    rw [show s • x + (1 - s) • y = y + s • (x - y) by module] at h
    simp only [smul_eq_mul] at h
    rw [div_le_iff₀ hs.1]
    linarith)
  rw [bregmanDist]
  linarith

/-- The Bregman distance of a convex function is nonnegative: `0 ≤ B(x, y)` for `x, y ∈ C`, if `w`
is convex on `C` and `w' y` is its derivative within `C` at `y`. -/
theorem ConvexOn.bregmanDist_nonneg (hw : ConvexOn ℝ C w) (hx : x ∈ C) (hy : y ∈ C)
    (hw' : HasFDerivWithinAt w (w' y) C y) : 0 ≤ bregmanDist w w' x y := by
  simpa using StrongConvexOn.le_bregmanDist (strongConvexOn_zero.2 hw) hx hy hw'

/-- **Converse of the gradient inequality** in a normed space: if `0 ≤ B(x, y)` for all `x, y` in
the convex set `C`, then `w` is convex on `C`. The map `w'` is arbitrary. The form with an inner
product is `ConvexAnalysis.convexOn_of_forall_add_inner_le`. -/
theorem convexOn_of_forall_bregmanDist_nonneg (hC : Convex ℝ C)
    (h : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ bregmanDist w w' x y) : ConvexOn ℝ C w := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  set z := (1 - b) • x + b • y
  have hz : z ∈ C := hC hx hy ha hb hab
  have hzx : x - z = b • (x - y) := by
    simp only [z]
    module
  have hzy : y - z = -((1 - b) • (x - y)) := by
    simp only [z]
    module
  have h1 := h x hx z hz
  have h2 := h y hy z hz
  rw [bregmanDist, hzx, map_smul, smul_eq_mul] at h1
  rw [bregmanDist, hzy, map_neg, map_smul, smul_eq_mul] at h2
  simp only [smul_eq_mul]
  linear_combination (1 - b) * h1 + b * h2

/-- **First-order characterization of convexity** in a normed space: if `w` has the derivative
`w' y` within the convex set `C` at every `y ∈ C`, then `w` is convex on `C` iff `0 ≤ B(x, y)` for
all `x, y ∈ C`. -/
theorem convexOn_iff_forall_bregmanDist_nonneg (hC : Convex ℝ C)
    (hw' : ∀ y ∈ C, HasFDerivWithinAt w (w' y) C y) :
    ConvexOn ℝ C w ↔ ∀ x ∈ C, ∀ y ∈ C, 0 ≤ bregmanDist w w' x y :=
  ⟨fun h _ hx y hy ↦ ConvexOn.bregmanDist_nonneg h hx hy (hw' y hy),
    convexOn_of_forall_bregmanDist_nonneg hC⟩

/-- For `σ`-strongly convex `w`, `σ > 0`, the Bregman distance vanishes only on the diagonal
[Beck, Lemma 9.4 (b)][Beck]. -/
theorem StrongConvexOn.bregmanDist_eq_zero_iff (hw : StrongConvexOn C σ w) (hσ : 0 < σ) (hx : x ∈ C)
    (hy : y ∈ C) (hw' : HasFDerivWithinAt w (w' y) C y) : bregmanDist w w' x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, bregmanDist_self]⟩
  have h1 := StrongConvexOn.le_bregmanDist hw hx hy hw'
  rw [h] at h1
  have h2 : ‖x - y‖ ^ 2 ≤ 0 := by
    by_contra h2
    linarith [mul_pos (half_pos hσ) (not_le.1 h2)]
  exact sub_eq_zero.1 (norm_eq_zero.1
    ((pow_eq_zero_iff two_ne_zero).1 (h2.antisymm (sq_nonneg _))))

/-- The Bregman distance `B(·, y)`, plus a convex function `ψ`, is as strongly convex on `C` as `w`,
since `B(·, y)` differs from `w` by an affine function. -/
theorem strongConvexOn_bregmanDist (hw : StrongConvexOn C σ w) (hψ : ConvexOn ℝ C ψ)
    (w' : E → StrongDual ℝ E) (y : E) :
    StrongConvexOn C σ fun x ↦ ψ x + bregmanDist w w' x y := by
  refine ⟨hw.1, fun x hx z hz a b ha hb hab ↦ ?_⟩
  have h1 := hw.2 hx hz ha hb hab
  have h2 := hψ.2 hx hz ha hb hab
  have h3 : w' y (a • x + b • z - y) = a * w' y (x - y) + b * w' y (z - y) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    obtain rfl : a = 1 - b := by linarith
    module
  simp only [smul_eq_mul, bregmanDist] at h1 h2 ⊢
  rw [h3]
  obtain rfl : a = 1 - b := by linarith
  linarith

/-- The Bregman distance `B(·, y)` of a function that is convex on `C` is convex on `C`. -/
theorem convexOn_bregmanDist (hw : ConvexOn ℝ C w) (w' : E → StrongDual ℝ E) (y : E) :
    ConvexOn ℝ C fun x ↦ bregmanDist w w' x y := by
  simpa using strongConvexOn_bregmanDist (strongConvexOn_zero.2 hw)
    (convexOn_const (0 : ℝ) hw.1) w' y

/-- **The Bregman distance tends to `0` along a convergent family**: if `w` is continuous within `C`
at `z`, `y n → z` within `C` and `‖w' (y n)‖ ≤ M` eventually, then `B(z, y n) → 0`. No relation
between `w` and `w'` is needed. -/
theorem tendsto_bregmanDist_of_norm_le {α : Type*} {l : Filter α} {y : α → E} {z : E}
    (hw : ContinuousWithinAt w C z) (hy : Tendsto y l (𝓝[C] z)) {M : ℝ}
    (hM : ∀ᶠ n in l, ‖w' (y n)‖ ≤ M) : Tendsto (fun n ↦ bregmanDist w w' z (y n)) l (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ z - y n) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := z)).sub (tendsto_nhds_of_tendsto_nhdsWithin hy)
  have h2 : Tendsto (fun n ↦ w' (y n) (z - y n)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n ↦ M * ‖z - y n‖) ?_ (by simpa using h1.norm.const_mul M)
    filter_upwards [hM] with n hn
    exact ((w' (y n)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  simpa [bregmanDist] using ((tendsto_const_nhds (x := w z)).sub (hw.tendsto.comp hy)).sub h2

/-- `B(z, y n) → 0` if `y n → z` within `C`, and `w` and `w'` are continuous within `C` at `z`. This
gives the hypothesis on the Bregman distance in
`ConvexAnalysis.bregmanProxGrad_exists_tendsto` at such minimizers `z`. -/
theorem tendsto_bregmanDist_of_continuousWithinAt {α : Type*} {l : Filter α} {y : α → E} {z : E}
    (hw : ContinuousWithinAt w C z) (hw' : ContinuousWithinAt w' C z)
    (hy : Tendsto y l (𝓝[C] z)) : Tendsto (fun n ↦ bregmanDist w w' z (y n)) l (𝓝 0) :=
  tendsto_bregmanDist_of_norm_le hw hy ((hw'.tendsto.comp hy).norm.eventually_le_const
    (lt_add_one ‖w' z‖))

end Normed

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The Euclidean case**: for `w = ‖·‖² / 2`, with derivative `⟪y, ·⟫` at `y`, the Bregman
distance is `‖x - y‖² / 2`. -/
theorem bregmanDist_half_norm_sq (x y : H) :
    bregmanDist (fun z : H ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ) x y = ‖x - y‖ ^ 2 / 2 := by
  rw [bregmanDist, innerSL_apply_apply, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm]
  ring

/-- The derivative of `‖·‖² / 2` at `y` is `⟪y, ·⟫`. -/
theorem hasFDerivAt_half_norm_sq (y : H) :
    HasFDerivAt (fun z : H ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ y) y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)
  convert h using 1
  · ext z
    ring
  · ext z
    simp

end InnerProduct

/-! ### Quadratic functions on `ι → ℝ` -/

section Quadratic

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- The expansion of the quadratic function `f x = ½ xᵀ A x + bᵀ x`, `A` symmetric, at `z`:
`f y - f z = (A z + b)ᵀ (y - z) + ½ (y - z)ᵀ A (y - z)`. -/
theorem half_dotProduct_mulVec_add_sub {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b y z : ι → ℝ) :
    y ⬝ᵥ A *ᵥ y / 2 + b ⬝ᵥ y - (z ⬝ᵥ A *ᵥ z / 2 + b ⬝ᵥ z) =
      (A *ᵥ z + b) ⬝ᵥ (y - z) + (y - z) ⬝ᵥ A *ᵥ (y - z) / 2 := by
  have h : z ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ z := hA.dotProduct_mulVec_comm
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_sub,
    add_dotProduct, add_dotProduct, dotProduct_comm (A *ᵥ z) y, dotProduct_comm (A *ᵥ z) z, h]
  ring

/-- The derivative of `½ xᵀ A x + bᵀ x`, `A` symmetric: the partial derivatives are the entries of
`A x + b`, in the form that `ConvexAnalysis.greedyCoordinateDescent_sub_le` and
`ConvexAnalysis.exponentiatedGradient_sub_le` take. -/
theorem hasFDerivAt_half_dotProduct_mulVec_add {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b y : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ ↦ z ⬝ᵥ A *ᵥ z / 2 + b ⬝ᵥ z)
      (∑ i, (A *ᵥ y + b) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y := by
  have h1 : ∀ i, HasFDerivAt (fun z : ι → ℝ ↦ z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y := fun i ↦
    hasFDerivAt_apply i y
  have h2 : ∀ i, HasFDerivAt (fun z : ι → ℝ ↦ (A *ᵥ z) i)
      (∑ j, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := fun i ↦
    HasFDerivAt.fun_sum fun j _ ↦ (h1 j).const_mul (A i j)
  have h3 := ((HasFDerivAt.fun_sum (u := univ) fun i _ ↦ (h1 i).mul (h2 i)).mul_const
    (2⁻¹ : ℝ)).add (HasFDerivAt.fun_sum (u := univ) fun i _ ↦ (h1 i).const_mul (b i))
  refine h3.congr_fderiv ?_
  ext w
  have h4 : y ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ y := hA.dotProduct_mulVec_comm
  simp only [dotProduct, mulVec, mul_sum] at h4
  simp only [mulVec, dotProduct, add_apply, smul_apply, sum_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, sum_add_distrib, add_mul, mul_sum, sum_mul, mul_add,
    Pi.add_apply] at h4 ⊢
  have h5 : ∑ i, ∑ j, w i * (A i j * y j) = ∑ i, ∑ j, A i j * y j * w i :=
    sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  simp only [← mul_sum] at h4 h5 ⊢
  linarith

/-- `½ xᵀ A x + bᵀ x` is convex for a positive semidefinite matrix `A`. -/
theorem convexOn_half_dotProduct_mulVec_add {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b : ι → ℝ) :
    ConvexOn ℝ univ fun z : ι → ℝ ↦ z ⬝ᵥ A *ᵥ z / 2 + b ⬝ᵥ z := by
  have hs : A.IsSymm := (conjTranspose_eq_transpose_of_trivial A).symm.trans hA.isHermitian
  refine (convexOn_iff_forall_bregmanDist_nonneg convex_univ
    fun y _ ↦ (hasFDerivAt_half_dotProduct_mulVec_add hs b y).hasFDerivWithinAt).2
      fun y _ z _ ↦ ?_
  have h1 : 0 ≤ (y - z) ⬝ᵥ A *ᵥ (y - z) := by simpa using hA.dotProduct_mulVec_nonneg (y - z)
  have h2 : (∑ i, (A *ᵥ z + b) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      (y - z) = (A *ᵥ z + b) ⬝ᵥ (y - z) := by
    simp [sum_apply, dotProduct]
  rw [bregmanDist, h2, half_dotProduct_mulVec_add_sub hs]
  linarith

end Quadratic

end ConvexAnalysis
