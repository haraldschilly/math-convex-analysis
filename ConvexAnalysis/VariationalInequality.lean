/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.KyFan
public import ConvexAnalysis.MonotoneOperator
public import ConvexAnalysis.WeakConvergence

/-!
# Variational inequalities

The variational inequality of `F : H → H` on a set `K` of a real inner product space asks for
`x ∈ K` with `⟪F x, y - x⟫ ≥ 0` for all `y ∈ K`. This file proves the existence theorems of
Hartman and Stampacchia, for continuous `F` on compact convex sets and on closed convex sets under
a coercivity condition, and of Browder and Minty, for monotone hemicontinuous `F` on closed convex
sets of a Hilbert space, together with Minty's lemma, the structure of the solution set, and
Stampacchia's theorem for coercive bilinear forms.

## Main definitions

* `ConvexAnalysis.IsVISolution K F x`: `x ∈ K` and `⟪F x, y - x⟫ ≥ 0` for all `y ∈ K`, a solution
  of the (Stampacchia) variational inequality.
* `ConvexAnalysis.IsMintySolution K F x`: `x ∈ K` and `⟪F y, y - x⟫ ≥ 0` for all `y ∈ K`, a
  solution of Minty's variational inequality.
* `ConvexAnalysis.IsHemicontinuousOn K F`: for `x, y ∈ K`, `t ↦ ⟪F (x + t (y - x)), y - x⟫` is
  continuous at `0` within `[0, 1]` [Granas–Dugundji, Section 4.4][GranasDugundji2003].

## Main statements

* `ConvexAnalysis.isVISolution_iff_neg_mem_normalCone`,
  `ConvexAnalysis.isVISolution_iff_zero_mem_add_normalCone`: `x` solves the variational
  inequality iff `-F x ∈ N_K x`, iff `0 ∈ F x + N_K x`.
  `ConvexAnalysis.isVISolution_iff_isProxAt` and `ConvexAnalysis.isVISolution_iff_prox_eq`: for
  convex `K` and `γ > 0`, iff `x` is the projection of `x - γ F x` onto `K`, a fixed point of
  `P_K ∘ (id - γ F)`.
* `ConvexAnalysis.exists_isVISolution_of_isCompact`: **Hartman–Stampacchia theorem** on compact
  sets ([Granas–Dugundji, Theorem (5.8.3)][GranasDugundji2003]): a continuous `F` on a nonempty
  compact convex set has a solution, in every real inner product space; from Ky Fan's minimax
  inequality. The fixed point theorem (5.8.4) is
  `ConvexAnalysis.exists_isFixedPt_of_isCompact_of_exists_add_smul_mem`, in normed spaces.
* `ConvexAnalysis.exists_isVISolution_of_continuousOn_of_coercive`: the **Hartman–Stampacchia
  theorem** on a closed convex set `K` of a finite-dimensional space (`ProperSpace`) for continuous
  `F` with `{x ∈ K | ⟪F x, x - x₀⟫ < 0}` bounded;
  `ConvexAnalysis.exists_isVISolution_of_continuousOn_of_sphere` with `⟪F x, x - x₀⟫ ≥ 0` on a
  sphere `dist x x₀ = R` only.
* `ConvexAnalysis.IsVISolution.isMintySolution`, `ConvexAnalysis.IsMintySolution.isVISolution`,
  `ConvexAnalysis.isVISolution_iff_isMintySolution`: **Minty's lemma**. For monotone `F` every
  solution solves Minty's inequality; for hemicontinuous `F` on a convex `K` the converse holds.
  Hence the solution set is convex, and closed for closed `K`
  (`ConvexAnalysis.convex_setOf_isVISolution`, `ConvexAnalysis.isClosed_setOf_isVISolution`), and
  it has at most one point for strictly monotone `F`
  (`ConvexAnalysis.subsingleton_setOf_isVISolution`).
* `ConvexAnalysis.exists_isVISolution_of_monotoneOn_of_isBounded` and
  `ConvexAnalysis.exists_isVISolution_of_monotoneOn_of_coercive`: the **Hartman–Stampacchia
  theorem** for monotone hemicontinuous `F` on a nonempty bounded closed convex set of a Hilbert
  space, and on a closed convex set with `{x ∈ K | ⟪F x, x - x₀⟫ < 0}` bounded.
  `ConvexAnalysis.exists_isVISolution_sub_of_monotoneOn_of_coercive` is
  [Granas–Dugundji, Theorem (4.4.6)][GranasDugundji2003] as stated there: under their coercivity,
  `F - u` has a solution for every `u` (their linear form `l` is `⟪u, ·⟫`).
  `ConvexAnalysis.existsUnique_isVISolution_of_stronglyMonotoneOn`: a unique solution for strongly
  monotone hemicontinuous `F` on a nonempty closed convex set.
* `ConvexAnalysis.exists_isFixedPt_of_lipschitzOnWith_of_exists_add_smul_mem`: a nonexpansive map
  of a bounded closed convex set of a Hilbert space that points into the set has a fixed point
  ([Granas–Dugundji, Theorem (4.4.8)][GranasDugundji2003], a form of the Browder–Göhde–Kirk
  theorem (4.1.3)).
* `ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_of_isHemicontinuousOn`: a monotone hemicontinuous
  `F : H → H` is maximal monotone; `ConvexAnalysis.surjective_of_monotone_of_coercive`: the
  **Minty–Browder theorem** ([Granas–Dugundji, Theorem (4.4.7)][GranasDugundji2003]): a monotone
  hemicontinuous coercive `F : H → H` on a Hilbert space is surjective.
* `ConvexAnalysis.existsUnique_le_of_isCoercive`: **Stampacchia's theorem**
  ([Granas–Dugundji, Theorem (4.4.4)][GranasDugundji2003]) for a continuous coercive bilinear form
  (Mathlib's `IsCoercive`) on a nonempty closed convex set; for `K = H` it is the Lax–Milgram
  theorem, which Mathlib has (`IsCoercive.continuousLinearEquivOfBilin`).

## Implementation notes

Monotonicity on `K` is the explicit hypothesis `0 ≤ ⟪x - y, F x - F y⟫` for `x, y ∈ K`, in the
argument order of `ConvexAnalysis.isMonotoneOp_singleton_iff`; on all of `H` it is
`IsMonotoneOp fun x ↦ {F x}`. Hemicontinuity is the predicate `ConvexAnalysis.IsHemicontinuousOn`;
`ContinuousOn.isHemicontinuousOn` gives it for `F` continuous on a convex `K`. Mathlib's
hemicontinuity (`UpperHemicontinuous`) is a different notion, for set-valued maps.

The compact case applies Ky Fan's inequality
(`ConvexAnalysis.exists_forall_le_of_lowerSemicontinuousOn_of_quasiconcaveOn`) to
`φ x y = ⟪F y, y - x⟫`; no completeness of `H` is needed. For unbounded `K` the solution on
`K ∩ closedBall x₀ R` is a solution on `K` if `⟪F x, x - x₀⟫ ≥ 0` on the sphere
(`ConvexAnalysis.IsVISolution.of_inter_closedBall`); this sphere condition is weaker than the
coercivity of [Granas–Dugundji, Section 4.4][GranasDugundji2003]. For monotone `F`, the Minty sets
`{x | ⟪F y, y - x⟫ ≥ 0}` form a KKM map (by monotonicity, as in the proof of
[Granas–Dugundji, Theorem (4.4.6)][GranasDugundji2003]); they are closed half-spaces, hence weakly
closed, and `K` is weakly compact (`ConvexAnalysis.Convex.isCompact_image_toWeakSpace`), so the KKM
lemma in a compact convex set (`ConvexAnalysis.IsKKMMap.inter_iInter_nonempty_of_isCompact`),
applied in Mathlib's `WeakSpace ℝ H`, gives a Minty solution. This is the route of the hint to
[Granas–Dugundji, Section 4.6, (D.4)][GranasDugundji2003] (reflexive Banach spaces); in the proof of
Theorem (4.4.6) they use their elementary KKM principle in Hilbert spaces (Theorem (4.4.3)).

Mathlib has no variational inequalities, no Hartman–Stampacchia, Stampacchia or Minty–Browder
theorem; no open pull request covers them (searched 2026-12-03 for variational inequality,
Stampacchia, Hartman Stampacchia, Minty, Browder, monotone operator, hemicontinuous). optlib has
none. ReasBook has the characterization of projections by a variational inequality ([BC, Theorem
3.16][BC]) and the gap function of affine variational inequalities (Nesterov's smoothing technique,
in its formalization of his book); a text search of its version branches (2026-12-26) found no
existence theorem of the kind proved here. Nothing is adapted.

## References

* [P. Hartman, G. Stampacchia, *On some non-linear elliptic differential-functional
  equations*][HartmanStampacchia1966], Acta Math. 115 (1966), 271–310.
* [G. J. Minty, *Monotone (nonlinear) operators in Hilbert space*][Minty1962], Duke Math. J. 29
  (1962), 341–346.
* [A. Granas, J. Dugundji, *Fixed Point Theory*][GranasDugundji2003], Springer, 2003,
  Sections 4.4 and 5.8.

## Tags

variational inequality, Hartman–Stampacchia theorem, Minty's lemma, Minty–Browder theorem,
Stampacchia's theorem, monotone operator, hemicontinuous, normal cone, projection
-/

@[expose] public section

open Set Function Metric Filter Topology Bornology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Set H} {F : H → H}
  {x y : H}

/-! ### Definitions and reformulations -/

/-- `x` **solves the variational inequality** of `F` on `K` (Stampacchia's form): `x ∈ K` and
`⟪F x, y - x⟫ ≥ 0` for all `y ∈ K`. Equivalently `-F x ∈ N_K x`
(`ConvexAnalysis.isVISolution_iff_neg_mem_normalCone`). -/
def IsVISolution (K : Set H) (F : H → H) (x : H) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, 0 ≤ ⟪F x, y - x⟫_ℝ

/-- `x` **solves Minty's variational inequality** of `F` on `K`: `x ∈ K` and `⟪F y, y - x⟫ ≥ 0`
for all `y ∈ K`. For monotone hemicontinuous `F` on a convex `K` this is the same as
`ConvexAnalysis.IsVISolution` (`ConvexAnalysis.isVISolution_iff_isMintySolution`). -/
def IsMintySolution (K : Set H) (F : H → H) (x : H) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, 0 ≤ ⟪F y, y - x⟫_ℝ

/-- `F` is **hemicontinuous on `K`** [Granas–Dugundji, Section 4.4][GranasDugundji2003]: for
`x, y ∈ K`, the function `t ↦ ⟪F (x + t (y - x)), y - x⟫` is continuous at `0` within `[0, 1]`.
Continuous functions on a convex `K` are hemicontinuous (`ContinuousOn.isHemicontinuousOn`). -/
def IsHemicontinuousOn (K : Set H) (F : H → H) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ContinuousWithinAt (fun t : ℝ ↦ ⟪F (x + t • (y - x)), y - x⟫_ℝ) (Icc 0 1) 0

/-- Unfolding `ConvexAnalysis.IsHemicontinuousOn`. -/
theorem isHemicontinuousOn_iff : IsHemicontinuousOn K F ↔ ∀ x ∈ K, ∀ y ∈ K,
    ContinuousWithinAt (fun t : ℝ ↦ ⟪F (x + t • (y - x)), y - x⟫_ℝ) (Icc 0 1) 0 :=
  Iff.rfl

/-- A function continuous on a convex set `K` is hemicontinuous on `K`. -/
theorem ContinuousOn.isHemicontinuousOn (hF : ContinuousOn F K) (hKc : Convex ℝ K) :
    IsHemicontinuousOn K F := fun x hx y hy ↦ by
  have hpath : ContinuousOn (fun t : ℝ ↦ x + t • (y - x)) (Icc 0 1) := by fun_prop
  have hmaps : MapsTo (fun t : ℝ ↦ x + t • (y - x)) (Icc 0 1) K := fun t ht ↦
    hKc.add_smul_sub_mem hx hy ht
  exact ((hF.comp hpath hmaps).inner continuousOn_const) 0 (left_mem_Icc.2 zero_le_one)

/-- Hemicontinuity passes to subsets. -/
theorem IsHemicontinuousOn.mono {L : Set H} (h : IsHemicontinuousOn K F) (hLK : L ⊆ K) :
    IsHemicontinuousOn L F := fun x hx y hy ↦ h x (hLK hx) y (hLK hy)

/-- `F - u` is hemicontinuous where `F` is. -/
theorem IsHemicontinuousOn.sub_const (h : IsHemicontinuousOn K F) (u : H) :
    IsHemicontinuousOn K fun x ↦ F x - u := fun x hx y hy ↦
  ((h x hx y hy).sub (continuousWithinAt_const (b := ⟪u, y - x⟫_ℝ))).congr
    (fun t _ ↦ by simp [inner_sub_left]) (by simp [inner_sub_left])

/-- `x` solves the variational inequality iff `-F x ∈ N_K x`. -/
theorem isVISolution_iff_neg_mem_normalCone : IsVISolution K F x ↔ -F x ∈ normalCone K x := by
  simp only [IsVISolution, mem_normalCone, inner_neg_right, neg_nonpos, real_inner_comm (F x)]

/-- `x` solves the variational inequality iff `0 ∈ F x + N_K x`. -/
theorem isVISolution_iff_zero_mem_add_normalCone :
    IsVISolution K F x ↔ (0 : H) ∈ ({F x} : Set H) + normalCone K x := by
  rw [isVISolution_iff_neg_mem_normalCone, singleton_add]
  constructor
  · exact fun h ↦ ⟨-F x, h, add_neg_cancel _⟩
  · rintro ⟨u, hu, h⟩
    rwa [eq_neg_of_add_eq_zero_right h] at hu

/-- For a nonempty convex `K` and `γ > 0`, `x` solves the variational inequality iff `x` is the
nearest point of `K` to `x - γ F x`. No completeness or closedness is needed. -/
theorem isVISolution_iff_isProxAt (hKc : Convex ℝ K) (hne : K.Nonempty) {γ : ℝ} (hγ : 0 < γ) :
    IsVISolution K F x ↔ IsProxAt (convexIndicator K) x (x - γ • F x) := by
  rw [isProxAt_convexIndicator_iff_mem_normalCone hKc hne, sub_sub_cancel_left, ← smul_neg,
    isVISolution_iff_neg_mem_normalCone]
  refine ⟨fun h ↦ smul_mem_normalCone h hγ.le, fun h ↦ ?_⟩
  simpa [smul_smul, inv_mul_cancel₀ hγ.ne'] using smul_mem_normalCone h (inv_nonneg.2 hγ.le)

/-- For a nonempty closed convex `K` of a Hilbert space and `γ > 0`, `x` solves the variational
inequality iff `x = P_K (x - γ F x)`: the solutions are the fixed points of `P_K ∘ (id - γ F)`. -/
theorem isVISolution_iff_prox_eq [CompleteSpace H] (hK : IsClosed K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {γ : ℝ} (hγ : 0 < γ) :
    IsVISolution K F x ↔ prox (convexIndicator K) (x - γ • F x) = x := by
  rw [Convex.prox_convexIndicator_eq_iff hKc hK hne, ← mem_normalCone,
    ← isProxAt_convexIndicator_iff_mem_normalCone hKc hne, isVISolution_iff_isProxAt hKc hne hγ]

/-! ### Existence on compact sets -/

/-- The **Hartman–Stampacchia theorem** on compact sets
([Granas–Dugundji, Theorem (5.8.3)][GranasDugundji2003];
[Hartman–Stampacchia][HartmanStampacchia1966] for `ℝⁿ`): a function `F` continuous on a nonempty
compact convex set `K` of a real inner product space has a solution `x ∈ K` of the variational
inequality, `⟪F x, y - x⟫ ≥ 0` for all `y ∈ K`. Proved from Ky Fan's minimax inequality; the
space need not be complete. -/
theorem exists_isVISolution_of_isCompact (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty)
    (hF : ContinuousOn F K) : ∃ x, IsVISolution K F x := by
  -- `y ↦ ⟪F x, x - y⟫` is affine, so its upper level sets in `K` are convex
  have hqc : ∀ x ∈ K, QuasiconcaveOn ℝ K fun y ↦ ⟪F x, x - y⟫_ℝ := fun x _ r ↦ by
    have : {y ∈ K | r ≤ ⟪F x, x - y⟫_ℝ} = K ∩ {y | ⟪F x, y⟫_ℝ ≤ ⟪F x, x⟫_ℝ - r} := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, inner_sub_right]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [this]
    exact hKc.inter (convex_halfSpace_le (innerₗ H (F x)).isLinear _)
  obtain ⟨x, hx, h⟩ := exists_forall_le_of_lowerSemicontinuousOn_of_quasiconcaveOn hK hKc hne
    (φ := fun y x ↦ ⟪F x, x - y⟫_ℝ) (c := 0)
    (fun y _ ↦ (hF.inner (continuousOn_id.sub continuousOn_const)).lowerSemicontinuousOn)
    hqc (fun x _ ↦ by simp)
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have := h y hy
  rw [← neg_sub, inner_neg_right] at this
  linarith

/-- A solution `x` of the variational inequality of `id - G` on `K` is a fixed point of `G` if,
when `G x ≠ x`, some point `x + t (G x - x)` with `t > 0` lies in `K`. This is the last step of
[Granas–Dugundji, Theorems (4.4.8) and (5.8.4)][GranasDugundji2003]. -/
theorem IsVISolution.isFixedPt_of_exists_add_smul_mem {G : H → H}
    (hx : IsVISolution K (fun x ↦ x - G x) x)
    (hin : G x ≠ x → ∃ t > (0 : ℝ), x + t • (G x - x) ∈ K) : IsFixedPt G x := by
  by_contra hfix
  obtain ⟨t, ht, htK⟩ := hin hfix
  have h : 0 ≤ ⟪x - G x, x + t • (G x - x) - x⟫_ℝ := hx.2 _ htK
  rw [add_sub_cancel_left, inner_smul_right, ← neg_sub x (G x), inner_neg_right,
    real_inner_self_eq_norm_sq, mul_neg, neg_nonneg] at h
  have h' : ‖x - G x‖ ^ 2 ≤ 0 := by
    by_contra! hc
    linarith [mul_pos ht hc]
  have h0 : ‖x - G x‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h' (by positivity))
  exact hfix (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm

/-! ### Unbounded sets -/

/-- From a point `a` inside `closedBall x₀ R`, a short step in the direction `d` stays in the
ball. -/
private theorem exists_pos_add_smul_mem_closedBall {a d x₀ : H} {R : ℝ} (h : dist a x₀ < R) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ a + t • d ∈ closedBall x₀ R := by
  have hpos : 0 < (R - dist a x₀) / (‖d‖ + 1) := div_pos (by linarith) (by positivity)
  set t := min 1 ((R - dist a x₀) / (‖d‖ + 1))
  have ht : 0 < t := lt_min one_pos hpos
  refine ⟨t, ht, min_le_left _ _, ?_⟩
  rw [mem_closedBall]
  calc dist (a + t • d) x₀ ≤ dist (a + t • d) a + dist a x₀ := dist_triangle _ _ _
    _ = t * ‖d‖ + dist a x₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    _ ≤ (R - dist a x₀) / (‖d‖ + 1) * (‖d‖ + 1) + dist a x₀ := by
      gcongr
      · exact min_le_right _ _
      · linarith
    _ = R := by field_simp; ring

/-- **From a ball to the whole set**: a solution `x` of the variational inequality on
`K ∩ closedBall x₀ R`, with `x₀ ∈ K`, `R > 0` and `⟪F x, x - x₀⟫ ≥ 0` if `dist x x₀ = R`,
solves it on the convex set `K`. -/
theorem IsVISolution.of_inter_closedBall (hKc : Convex ℝ K) {x₀ : H} (hx₀ : x₀ ∈ K) {R : ℝ}
    (hR : 0 < R) (hx : IsVISolution (K ∩ closedBall x₀ R) F x)
    (hsph : dist x x₀ = R → 0 ≤ ⟪F x, x - x₀⟫_ℝ) : IsVISolution K F x := by
  obtain ⟨⟨hxK, hxB⟩, hsol⟩ := hx
  refine ⟨hxK, fun y hy ↦ ?_⟩
  rcases (mem_closedBall.1 hxB).lt_or_eq with hlt | heq
  · -- inside the ball: a short step from `x` towards `y`
    obtain ⟨t, ht0, ht1, htB⟩ := exists_pos_add_smul_mem_closedBall (d := y - x) hlt
    have h := hsol _ ⟨hKc.add_smul_sub_mem hxK hy ⟨ht0.le, ht1⟩, htB⟩
    rw [add_sub_cancel_left, inner_smul_right] at h
    exact (mul_nonneg_iff_of_pos_left ht0).1 h
  · -- on the sphere: `⟪F x, x₀ - x⟫ = 0`, and a short step from `x₀` towards `y`
    have h0 : 0 ≤ ⟪F x, x₀ - x⟫_ℝ := hsol x₀ ⟨hx₀, mem_closedBall_self hR.le⟩
    have h1 := hsph heq
    have h2 : ⟪F x, x₀ - x⟫_ℝ = -⟪F x, x - x₀⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    obtain ⟨t, ht0, ht1, htB⟩ :=
      exists_pos_add_smul_mem_closedBall (a := x₀) (d := y - x₀) (by rwa [dist_self])
    have h := hsol _ ⟨hKc.add_smul_sub_mem hx₀ hy ⟨ht0.le, ht1⟩, htB⟩
    rw [show x₀ + t • (y - x₀) - x = (x₀ - x) + t • (y - x₀) by abel, inner_add_right,
      inner_smul_right] at h
    have h3 : 0 ≤ ⟪F x, y - x₀⟫_ℝ := (mul_nonneg_iff_of_pos_left ht0).1 (by linarith)
    rw [show y - x = (y - x₀) + (x₀ - x) by abel, inner_add_right]
    linarith

/-- A bounded set `{x ∈ K | ⟪F x, x - x₀⟫ < 0}` gives a sphere `dist x x₀ = R` on which
`⟪F x, x - x₀⟫ ≥ 0`. -/
private theorem exists_sphere_of_isBounded {x₀ : H}
    (hcoer : IsBounded {x ∈ K | ⟪F x, x - x₀⟫_ℝ < 0}) :
    ∃ R, 0 < R ∧ ∀ x ∈ K, dist x x₀ = R → 0 ≤ ⟪F x, x - x₀⟫_ℝ := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall x₀).1 hcoer
  refine ⟨max r 0 + 1, by positivity, fun x hx hd ↦ ?_⟩
  by_contra! hlt
  have := mem_closedBall.1 (hr ⟨hx, hlt⟩)
  rw [hd] at this
  linarith [le_max_left r 0]

/-- The **Hartman–Stampacchia theorem** on closed convex sets of a finite-dimensional space
(`ProperSpace`), with the sphere condition: if `F` is continuous on `K`, `x₀ ∈ K`, `R > 0` and
`⟪F x, x - x₀⟫ ≥ 0` for `x ∈ K` with `dist x x₀ = R`, the variational inequality has a
solution. -/
theorem exists_isVISolution_of_continuousOn_of_sphere [ProperSpace H] (hK : IsClosed K)
    (hKc : Convex ℝ K) (hF : ContinuousOn F K) {x₀ : H} (hx₀ : x₀ ∈ K) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ x ∈ K, dist x x₀ = R → 0 ≤ ⟪F x, x - x₀⟫_ℝ) : ∃ x, IsVISolution K F x := by
  obtain ⟨x, hx⟩ := exists_isVISolution_of_isCompact ((isCompact_closedBall x₀ R).inter_left hK)
    (hKc.inter (convex_closedBall x₀ R)) ⟨x₀, hx₀, mem_closedBall_self hR.le⟩
    (hF.mono inter_subset_left)
  exact ⟨x, hx.of_inter_closedBall hKc hx₀ hR (hsph x hx.1.1)⟩

/-- The **Hartman–Stampacchia theorem** on closed convex sets of a finite-dimensional space
(`ProperSpace`): if `F` is continuous on `K` and `{x ∈ K | ⟪F x, x - x₀⟫ < 0}` is bounded for
some `x₀ ∈ K`, the variational inequality has a solution. The coercivity of
[Granas–Dugundji, Section 4.4][GranasDugundji2003] (bounded sets
`{x | ⟪F x, x - x₀⟫ ≤ r ‖x - x₀‖}`) implies the hypothesis, and so does `F = 0`. -/
theorem exists_isVISolution_of_continuousOn_of_coercive [ProperSpace H] (hK : IsClosed K)
    (hKc : Convex ℝ K) (hF : ContinuousOn F K) {x₀ : H} (hx₀ : x₀ ∈ K)
    (hcoer : IsBounded {x ∈ K | ⟪F x, x - x₀⟫_ℝ < 0}) : ∃ x, IsVISolution K F x := by
  obtain ⟨R, hR, hsph⟩ := exists_sphere_of_isBounded hcoer
  exact exists_isVISolution_of_continuousOn_of_sphere hK hKc hF hx₀ hR hsph

/-! ### Monotone variational inequalities -/

/-- **Minty's lemma**, first half: for `F` monotone on `K`, a solution of the variational
inequality solves Minty's variational inequality. -/
theorem IsVISolution.isMintySolution (hmono : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪x - y, F x - F y⟫_ℝ)
    (hx : IsVISolution K F x) : IsMintySolution K F x := by
  refine ⟨hx.1, fun y hy ↦ ?_⟩
  have h1 := hx.2 y hy
  have h2 := hmono y hy x hx.1
  rw [inner_sub_right, real_inner_comm (F y), real_inner_comm (F x)] at h2
  linarith

/-- **Minty's lemma**, second half: a solution `x` of Minty's variational inequality on a convex
`K` solves the variational inequality if `F` is hemicontinuous at `x` along the segments to the
points of `K`. No monotonicity is needed. -/
theorem IsMintySolution.isVISolution (hKc : Convex ℝ K)
    (hhemi : ∀ y ∈ K, ContinuousWithinAt (fun t : ℝ ↦ ⟪F (x + t • (y - x)), y - x⟫_ℝ) (Icc 0 1) 0)
    (hx : IsMintySolution K F x) : IsVISolution K F x := by
  refine ⟨hx.1, fun y hy ↦ ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ ⟪F (x + t • (y - x)), y - x⟫_ℝ) (𝓝[Ioo 0 1] 0)
      (𝓝 ⟪F x, y - x⟫_ℝ) := by
    simpa using ((hhemi y hy).mono Ioo_subset_Icc_self).tendsto
  have hev : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ ⟪F (x + t • (y - x)), y - x⟫_ℝ := fun t ht ↦ by
    have h := hx.2 _ (hKc.add_smul_sub_mem hx.1 hy (Ioo_subset_Icc_self ht))
    rw [add_sub_cancel_left, inner_smul_right] at h
    exact (mul_nonneg_iff_of_pos_left ht.1).1 h
  have := left_nhdsWithin_Ioo_neBot (zero_lt_one' ℝ)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hev)

/-- **Minty's lemma** [Minty][Minty1962]: for `F` monotone and hemicontinuous on a convex `K`, the
solutions of the variational inequality are the solutions of Minty's variational inequality. -/
theorem isVISolution_iff_isMintySolution (hKc : Convex ℝ K)
    (hmono : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪x - y, F x - F y⟫_ℝ) (hhemi : IsHemicontinuousOn K F) :
    IsVISolution K F x ↔ IsMintySolution K F x :=
  ⟨fun h ↦ h.isMintySolution hmono, fun h ↦ h.isVISolution hKc (hhemi x h.1)⟩

/-- The solutions of Minty's variational inequality are `K` intersected with closed half-spaces. -/
theorem setOf_isMintySolution_eq :
    {x | IsMintySolution K F x} = K ∩ ⋂ y ∈ K, {x | ⟪F y, x⟫_ℝ ≤ ⟪F y, y⟫_ℝ} := by
  ext x
  simp only [IsMintySolution, mem_ofPred_eq, mem_inter_iff, mem_iInter, inner_sub_right,
    sub_nonneg]

/-- The solution set of Minty's variational inequality on a convex `K` is convex. -/
theorem convex_setOf_isMintySolution (hKc : Convex ℝ K) : Convex ℝ {x | IsMintySolution K F x} := by
  rw [setOf_isMintySolution_eq]
  exact hKc.inter (convex_iInter₂ fun y _ ↦ convex_halfSpace_le (innerₗ H (F y)).isLinear _)

/-- The solution set of Minty's variational inequality on a closed `K` is closed. -/
theorem isClosed_setOf_isMintySolution (hK : IsClosed K) :
    IsClosed {x | IsMintySolution K F x} := by
  rw [setOf_isMintySolution_eq]
  exact hK.inter (isClosed_biInter fun y _ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const)

/-- For `F` monotone and hemicontinuous on a convex `K`, the solution set of the variational
inequality is convex. -/
theorem convex_setOf_isVISolution (hKc : Convex ℝ K)
    (hmono : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪x - y, F x - F y⟫_ℝ) (hhemi : IsHemicontinuousOn K F) :
    Convex ℝ {x | IsVISolution K F x} := by
  simpa only [isVISolution_iff_isMintySolution hKc hmono hhemi] using
    convex_setOf_isMintySolution hKc

/-- For `F` monotone and hemicontinuous on a closed convex `K`, the solution set of the variational
inequality is closed. -/
theorem isClosed_setOf_isVISolution (hK : IsClosed K) (hKc : Convex ℝ K)
    (hmono : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪x - y, F x - F y⟫_ℝ) (hhemi : IsHemicontinuousOn K F) :
    IsClosed {x | IsVISolution K F x} := by
  simpa only [isVISolution_iff_isMintySolution hKc hmono hhemi] using
    isClosed_setOf_isMintySolution hK

/-- For `F` strictly monotone on `K`, the variational inequality has at most one solution. -/
theorem subsingleton_setOf_isVISolution
    (hstrict : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < ⟪x - y, F x - F y⟫_ℝ) :
    {x | IsVISolution K F x}.Subsingleton := by
  intro x hx y hy
  by_contra hne
  have h1 := hx.2 y hy.1
  have h2 := hy.2 x hx.1
  have h3 := hstrict x hx.1 y hy.1 hne
  have e : ⟪F x, x - y⟫_ℝ = -⟪F x, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [inner_sub_right, real_inner_comm (F x), real_inner_comm (F y), e] at h3
  linarith

/-- The **Hartman–Stampacchia theorem for monotone operators** on bounded sets
([Granas–Dugundji, Theorem (4.4.6)][GranasDugundji2003], the bounded case): a monotone
hemicontinuous `F` on a nonempty bounded closed convex set `K` of a Hilbert space has a solution
of the variational inequality. The Minty sets form a KKM map of weakly closed sets in the weakly
compact set `K`. -/
theorem exists_isVISolution_of_monotoneOn_of_isBounded [CompleteSpace H] (hK : IsClosed K)
    (hKc : Convex ℝ K) (hKb : IsBounded K) (hne : K.Nonempty)
    (hmono : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪x - y, F x - F y⟫_ℝ) (hhemi : IsHemicontinuousOn K F) :
    ∃ x, IsVISolution K F x := by
  set e := toWeakSpace ℝ H
  -- the Minty half-spaces, as weakly closed sets
  set G : K → Set (WeakSpace ℝ H) := fun y ↦ e '' {x | 0 ≤ ⟪F y, y - x⟫_ℝ}
  have hGc : ∀ y, IsClosed (G y) := fun y ↦ by
    have hset : {x | 0 ≤ ⟪F y, y - x⟫_ℝ} = {x | ⟪F y, x⟫_ℝ ≤ ⟪F y, y⟫_ℝ} := by
      ext x
      simp [inner_sub_right]
    refine Convex.isClosed_image_toWeakSpace ?_ ?_
    · rw [hset]
      exact convex_halfSpace_le (innerₗ H (F y)).isLinear _
    · rw [hset]
      exact isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hKKM : IsKKMMap (fun y : K ↦ e y) G := by
    intro J w hw
    have himage : (fun y : K ↦ e y) '' J = e.toLinearMap '' ((↑) '' (J : Set K)) := by
      rw [image_image]
      rfl
    rw [himage, ← LinearMap.image_convexHull] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    have hxK : x ∈ K := convexHull_min (by rintro _ ⟨y, -, rfl⟩; exact y.2) hKc hx
    by_contra hxJ
    -- by monotonicity, the points of `J` lie in the open half-space `⟪F x, · - x⟫ < 0`
    have hsub : (↑) '' (J : Set K) ⊆ {z | ⟪F x, z⟫_ℝ < ⟪F x, x⟫_ℝ} := by
      rintro _ ⟨y, hyJ, rfl⟩
      have hy : ⟪F y, y - x⟫_ℝ < 0 := by
        by_contra! h
        exact hxJ (mem_iUnion₂.2 ⟨y, hyJ, x, h, rfl⟩)
      have hm := hmono y y.2 x hxK
      rw [real_inner_comm] at hm
      simp only [inner_sub_left, inner_sub_right] at hm hy
      show ⟪F x, (y : H)⟫_ℝ < ⟪F x, x⟫_ℝ
      linarith
    exact lt_irrefl _ (show ⟪F x, x⟫_ℝ < ⟪F x, x⟫_ℝ from
      convexHull_min hsub (convex_halfSpace_lt (innerₗ H (F x)).isLinear _) hx)
  obtain ⟨w, ⟨x, hxK, rfl⟩, hw⟩ := hKKM.inter_iInter_nonempty_of_isCompact hGc
    (Convex.isCompact_image_toWeakSpace hKc hK hKb) (hKc.linear_image e.toLinearMap)
    (hne.image _) fun y ↦ mem_image_of_mem _ y.2
  refine ⟨x, IsMintySolution.isVISolution hKc (hhemi x hxK) ⟨hxK, fun y hy ↦ ?_⟩⟩
  obtain ⟨z, hz, hzx⟩ := mem_iInter.1 hw ⟨y, hy⟩
  rwa [e.injective hzx] at hz

/-- The **Hartman–Stampacchia theorem for monotone operators** with the sphere condition: a monotone
hemicontinuous `F` on a closed convex set `K` of a Hilbert space with `x₀ ∈ K`, `R > 0` and
`⟪F x, x - x₀⟫ ≥ 0` for `x ∈ K` with `dist x x₀ = R` has a solution of the variational
inequality. -/
theorem exists_isVISolution_of_monotoneOn_of_sphere [CompleteSpace H] (hK : IsClosed K)
    (hKc : Convex ℝ K) (hmono : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪x - y, F x - F y⟫_ℝ)
    (hhemi : IsHemicontinuousOn K F) {x₀ : H} (hx₀ : x₀ ∈ K) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ x ∈ K, dist x x₀ = R → 0 ≤ ⟪F x, x - x₀⟫_ℝ) : ∃ x, IsVISolution K F x := by
  obtain ⟨x, hx⟩ := exists_isVISolution_of_monotoneOn_of_isBounded
    (hK.inter isClosed_closedBall) (hKc.inter (convex_closedBall x₀ R))
    (isBounded_closedBall.subset inter_subset_right) ⟨x₀, hx₀, mem_closedBall_self hR.le⟩
    (fun x hx y hy ↦ hmono x hx.1 y hy.1) (hhemi.mono inter_subset_left)
  exact ⟨x, hx.of_inter_closedBall hKc hx₀ hR (hsph x hx.1.1)⟩

/-- The **Hartman–Stampacchia theorem for monotone operators**: a monotone hemicontinuous `F` on a
closed convex set `K` of a Hilbert space such that `{x ∈ K | ⟪F x, x - x₀⟫ < 0}` is bounded for
some `x₀ ∈ K` has a solution of the variational inequality. The coercivity of Granas and
Dugundji implies the hypothesis, also for `F - u`
(`ConvexAnalysis.exists_isVISolution_sub_of_monotoneOn_of_coercive`). -/
theorem exists_isVISolution_of_monotoneOn_of_coercive [CompleteSpace H] (hK : IsClosed K)
    (hKc : Convex ℝ K) (hmono : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪x - y, F x - F y⟫_ℝ)
    (hhemi : IsHemicontinuousOn K F) {x₀ : H} (hx₀ : x₀ ∈ K)
    (hcoer : IsBounded {x ∈ K | ⟪F x, x - x₀⟫_ℝ < 0}) : ∃ x, IsVISolution K F x := by
  obtain ⟨R, hR, hsph⟩ := exists_sphere_of_isBounded hcoer
  exact exists_isVISolution_of_monotoneOn_of_sphere hK hKc hmono hhemi hx₀ hR hsph

/-- The **Hartman–Stampacchia theorem for monotone operators** in the form of
[Granas–Dugundji, Theorem (4.4.6)][GranasDugundji2003]: let `F` be monotone and hemicontinuous on a
closed convex set `K` of a Hilbert space and coercive (`{x ∈ K | ⟪F x, x - x₀⟫ ≤ r ‖x - x₀‖}`
bounded for every `r`, for some `x₀ ∈ K`). Then for every `u` the variational inequality of
`F - u` has a solution: `⟪F x, y - x⟫ ≥ ⟪u, y - x⟫` for all `y ∈ K` (their `l` is `⟪u, ·⟫`). -/
theorem exists_isVISolution_sub_of_monotoneOn_of_coercive [CompleteSpace H] (hK : IsClosed K)
    (hKc : Convex ℝ K) (hmono : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪x - y, F x - F y⟫_ℝ)
    (hhemi : IsHemicontinuousOn K F) {x₀ : H} (hx₀ : x₀ ∈ K)
    (hcoer : ∀ r, IsBounded {x ∈ K | ⟪F x, x - x₀⟫_ℝ ≤ r * ‖x - x₀‖}) (u : H) :
    ∃ x, IsVISolution K (fun x ↦ F x - u) x :=
  exists_isVISolution_of_monotoneOn_of_coercive hK hKc
    (fun x hx y hy ↦ by simpa using hmono x hx y hy) (hhemi.sub_const u) hx₀
    ((hcoer ‖u‖).subset fun x ⟨hxK, hx⟩ ↦ ⟨hxK, by
      rw [inner_sub_left] at hx
      linarith [real_inner_le_norm u (x - x₀)]⟩)

/-- For `β > 0` and `F` `β`-strongly monotone and hemicontinuous on a nonempty closed convex set `K`
of a Hilbert space, the variational inequality has a **unique solution**. -/
theorem existsUnique_isVISolution_of_stronglyMonotoneOn [CompleteSpace H] (hK : IsClosed K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) {β : ℝ} (hβ : 0 < β)
    (hmono : ∀ x ∈ K, ∀ y ∈ K, β * ‖x - y‖ ^ 2 ≤ ⟪x - y, F x - F y⟫_ℝ)
    (hhemi : IsHemicontinuousOn K F) : ∃! x, IsVISolution K F x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hcoer : IsBounded {x ∈ K | ⟪F x, x - x₀⟫_ℝ < 0} := by
    refine isBounded_closedBall (x := x₀) (r := ‖F x₀‖ / β) |>.subset fun x ⟨hxK, hle⟩ ↦ ?_
    rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hβ]
    have h := hmono x hxK x₀ hx₀
    rw [real_inner_comm, inner_sub_left] at h
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (F x₀) (x - x₀))
    have hn := norm_nonneg (x - x₀)
    rcases hn.lt_or_eq with hpos | hzero
    · nlinarith
    · rw [← hzero]
      simp
  obtain ⟨x, hx⟩ := exists_isVISolution_of_monotoneOn_of_coercive hK hKc
    (fun x hx y hy ↦ (by positivity : (0 : ℝ) ≤ β * ‖x - y‖ ^ 2).trans (hmono x hx y hy))
    hhemi hx₀ hcoer
  refine ⟨x, hx, fun y hy ↦ subsingleton_setOf_isVISolution (fun a ha b hb hab ↦ ?_) hy hx⟩
  exact (by have := norm_pos_iff.2 (sub_ne_zero.2 hab); positivity : 0 < β * ‖a - b‖ ^ 2).trans_le
    (hmono a ha b hb)

/-- A fixed point theorem for nonexpansive maps pointing into `K`
([Granas–Dugundji, Theorem (4.4.8)][GranasDugundji2003]): a nonexpansive map `G` on a nonempty
bounded closed convex set `K` of a Hilbert space such that, for every `x ∈ K` with `G x ≠ x`, some
point `x + t (G x - x)` with `t > 0` lies in `K`, has a fixed point in `K`. For self-maps of `K`
this is the Browder–Göhde–Kirk theorem [Granas–Dugundji, Theorem (4.1.3)][GranasDugundji2003] in
Hilbert spaces. -/
theorem exists_isFixedPt_of_lipschitzOnWith_of_exists_add_smul_mem [CompleteSpace H]
    (hK : IsClosed K) (hKc : Convex ℝ K) (hKb : IsBounded K) (hne : K.Nonempty) {G : H → H}
    (hG : LipschitzOnWith 1 G K)
    (hin : ∀ x ∈ K, G x ≠ x → ∃ t > (0 : ℝ), x + t • (G x - x) ∈ K) :
    ∃ x ∈ K, IsFixedPt G x := by
  -- `id - G` is monotone and continuous on `K`
  have hmono : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪x - y, (x - G x) - (y - G y)⟫_ℝ := fun x hx y hy ↦ by
    rw [show (x - G x) - (y - G y) = (x - y) - (G x - G y) by abel, inner_sub_right,
      real_inner_self_eq_norm_sq]
    have h1 := real_inner_le_norm (x - y) (G x - G y)
    have h2 : ‖G x - G y‖ ≤ ‖x - y‖ := by
      simpa [dist_eq_norm] using hG.dist_le_mul x hx y hy
    nlinarith [norm_nonneg (x - y), norm_nonneg (G x - G y)]
  obtain ⟨x, hx⟩ := exists_isVISolution_of_monotoneOn_of_isBounded (F := fun x ↦ x - G x) hK hKc
    hKb hne hmono (ContinuousOn.isHemicontinuousOn (continuousOn_id.sub hG.continuousOn) hKc)
  exact ⟨x, hx.1, hx.isFixedPt_of_exists_add_smul_mem (hin x hx.1)⟩

/-- A monotone operator `x ↦ {B x}` with `B` hemicontinuous on `H` is **maximal monotone**; this
extends `ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_of_continuous`. -/
theorem IsMonotoneOp.isMaximalMonotone_of_isHemicontinuousOn {B : H → H}
    (hB : IsMonotoneOp fun x ↦ {B x}) (hh : IsHemicontinuousOn univ B) :
    IsMaximalMonotone fun x ↦ {B x} := by
  refine ⟨hB, fun x u hrel ↦ ?_⟩
  set w := B x - u
  have e1 : ∀ t : ℝ, x + t • ((x - w) - x) = x - t • w := fun t ↦ by module
  have e2 : ∀ z, ⟪B z, (x - w) - x⟫_ℝ = -⟪w, B z⟫_ℝ := fun z ↦ by
    rw [show (x - w) - x = -w by abel, inner_neg_right, real_inner_comm]
  -- `⟪w, u - B (x - t • w)⟫ ≥ 0` for `t > 0`, hence for `t = 0`
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ ⟪B (x + t • ((x - w) - x)), (x - w) - x⟫_ℝ + ⟪w, u⟫_ℝ :=
    fun t ht ↦ by
      have h := hrel (x - t • w) _ rfl
      rw [sub_sub_cancel, real_inner_smul_left] at h
      have h' := (mul_nonneg_iff_of_pos_left ht.1).1 h
      rw [inner_sub_right] at h'
      rw [e1, e2]
      linarith
  have hlim := (((hh x (mem_univ _) (x - w) (mem_univ _)).mono Ioo_subset_Icc_self).tendsto).add
    (tendsto_const_nhds (x := ⟪w, u⟫_ℝ))
  have := left_nhdsWithin_Ioo_neBot (zero_lt_one' ℝ)
  have h0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hpos)
  rw [zero_smul, add_zero, e2] at h0
  have h3 : ⟪w, u⟫_ℝ - ⟪w, B x⟫_ℝ = -‖w‖ ^ 2 := by
    rw [← inner_sub_right, show u - B x = -w by simp [w], inner_neg_right,
      real_inner_self_eq_norm_sq]
  have hw : ‖w‖ ^ 2 ≤ 0 := by linarith
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm hw (sq_nonneg _))))).symm

/-- The **Minty–Browder theorem** ([Granas–Dugundji, Theorem (4.4.7)][GranasDugundji2003]): a
monotone (`IsMonotoneOp fun x ↦ {F x}`) hemicontinuous operator `F : H → H` on a Hilbert space that
is coercive in the sense of Granas and Dugundji (`{x | ⟪F x, x - x₀⟫ ≤ r ‖x - x₀‖}` bounded for
every `r`) is surjective. Granas and Dugundji state it as `⟪F y, x⟫ = l x` for a continuous linear
form `l`, which is `F y = u` with `l = ⟪u, ·⟫`. -/
theorem surjective_of_monotone_of_coercive [CompleteSpace H] (hmono : IsMonotoneOp fun x ↦ {F x})
    (hhemi : IsHemicontinuousOn univ F) {x₀ : H}
    (hcoer : ∀ r, IsBounded {x | ⟪F x, x - x₀⟫_ℝ ≤ r * ‖x - x₀‖}) : Surjective F := by
  intro u
  obtain ⟨x, -, hx⟩ := exists_isVISolution_sub_of_monotoneOn_of_coercive isClosed_univ convex_univ
    (fun x _ y _ ↦ isMonotoneOp_singleton_iff.1 hmono x y) hhemi (mem_univ x₀)
    (fun r ↦ by simpa using hcoer r) u
  refine ⟨x, ?_⟩
  have h := hx (x - (F x - u)) (mem_univ _)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at h
  have h0 : ‖F x - u‖ = 0 := by nlinarith [norm_nonneg (F x - u)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- **Stampacchia's theorem** ([Granas–Dugundji, Theorem (4.4.4)][GranasDugundji2003]): for a
continuous coercive bilinear form `a`, a continuous linear form `l` and a nonempty closed convex
set `K` of a Hilbert space, there is a unique `y ∈ K` with `a y (y - x) ≤ l (y - x)` for all
`x ∈ K`. Coercivity is Mathlib's `IsCoercive` (`a x x ≥ C ‖x‖²` with `C > 0`), which by
homogeneity is equivalent to Granas and Dugundji's (bounded sublevel sets of `a x x / ‖x‖` on
`H \ {0}`). For `K = H` this is the Lax–Milgram theorem (Mathlib's
`IsCoercive.continuousLinearEquivOfBilin`). -/
theorem existsUnique_le_of_isCoercive [CompleteSpace H] {a : H →L[ℝ] H →L[ℝ] ℝ}
    (ha : IsCoercive a) (l : H →L[ℝ] ℝ) (hK : IsClosed K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) : ∃! y, y ∈ K ∧ ∀ x ∈ K, a y (y - x) ≤ l (y - x) := by
  obtain ⟨c, hc, hcoer⟩ := ha
  set R := InnerProductSpace.toDual ℝ H
  set G : H → H := fun y ↦ R.symm (a y - l)
  have hG : ∀ y z, ⟪G y, z⟫_ℝ = a y z - l z := fun y z ↦ by
    simp only [G, R, map_sub, inner_sub_left, InnerProductSpace.toDual_symm_apply]
  have hGc : Continuous G := R.symm.continuous.comp (a.continuous.sub continuous_const)
  have hiff : ∀ y, IsVISolution K G y ↔ y ∈ K ∧ ∀ x ∈ K, a y (y - x) ≤ l (y - x) := fun y ↦ by
    refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
    rw [hG, ← neg_sub y x, map_neg, map_neg]
    constructor <;> intro h <;> linarith
  have hex := existsUnique_isVISolution_of_stronglyMonotoneOn hK hKc hne hc (F := G)
    (fun x _ y _ ↦ by
      have e : a (x - y) (x - y) = a x (x - y) - a y (x - y) := by
        rw [map_sub a x y]
        rfl
      rw [real_inner_comm, inner_sub_left, hG, hG]
      linarith [hcoer (x - y), show c * ‖x - y‖ * ‖x - y‖ = c * ‖x - y‖ ^ 2 by ring])
    (ContinuousOn.isHemicontinuousOn hGc.continuousOn hKc)
  simpa only [hiff] using hex

end ConvexAnalysis
