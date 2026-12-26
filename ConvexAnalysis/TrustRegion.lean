/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.LineSearchRates
public import ConvexAnalysis.CubicNewton
public import Mathlib.Order.Monotone.Union

/-!
# Trust-region methods

Trust-region methods [NW, Chapter 4][NW] in a real inner product space: the quadratic model
`m (p) = f + ⟪g, p⟫ + ⟪B p, p⟫ / 2` (NW's (4.2)), the Cauchy point and its decrease, the dogleg
method, the characterization of the exact solutions of the trust-region subproblem by Moré and
Sorensen, and global convergence of the trust-region algorithm (NW's Algorithm 4.1).

## Main definitions

* `ConvexAnalysis.quadraticModel c g B p`: the model `c + ⟪g, p⟫ + ⟪B p, p⟫ / 2` (NW's (4.2)).
* `ConvexAnalysis.cauchyPoint g B Δ`: the Cauchy point (NW's (4.11), (4.12)), with step parameter
  `ConvexAnalysis.cauchyTau g B Δ`.
* `ConvexAnalysis.doglegPU g B`, `ConvexAnalysis.doglegPath pU pB τ`: the steepest descent
  minimizer `p^U` (4.15) and the dogleg path (4.16); `ConvexAnalysis.IsDoglegStep g B pB Δ p`:
  `p` minimizes the model on the part of the path in the trust region.
* `ConvexAnalysis.reductionRatio f g B x p`: the ratio `ρ` of actual to predicted reduction (4.4).
* `ConvexAnalysis.IsTrustRegionRun f f' B Δmax η x p Δ`: a run of Algorithm 4.1.

## Main statements

* `ConvexAnalysis.cauchyPoint_decrease`: **Cauchy decrease** [NW, Lemma 4.3][NW],
  `m (0) - m (p^C) ≥ ‖g‖ min (Δ, ‖g‖ / β) / 2` whenever `⟪B g, g⟫ ≤ β ‖g‖²`;
  `ConvexAnalysis.quadraticModel_cauchyPoint_le`: the Cauchy point minimizes the model along `-g` in
  the trust region ((4.9), (4.10)); `ConvexAnalysis.decrease_of_cauchyPoint`,
  `ConvexAnalysis.decrease_of_isMinOn`: a fraction of the Cauchy decrease, and the exact
  solution, satisfy NW's condition (4.20) [NW, Theorem 4.4][NW].
* `ConvexAnalysis.monotoneOn_norm_doglegPath`,
  `ConvexAnalysis.antitoneOn_quadraticModel_doglegPath`: **along the dogleg path the norm
  increases and the model decreases** [NW, Lemma 4.2][NW], for positive semidefinite `B`;
  `ConvexAnalysis.IsDoglegStep.decrease`: dogleg steps satisfy (4.20) with `c₁ = 1/2`;
  `ConvexAnalysis.exists_isDoglegStep`, `ConvexAnalysis.isDoglegStep_of_norm_le`,
  `ConvexAnalysis.exists_isDoglegStep_norm_eq`: dogleg steps exist, the full step `p^B` is one if
  it lies in the trust region, and otherwise some dogleg step lies on the boundary.
* `ConvexAnalysis.isMinOn_quadraticModel_iff`: **the Moré–Sorensen theorem**
  [NW, Theorem 4.1][NW]: `p` solves the subproblem iff `(B + λ I) p = -g`, `λ (Δ - ‖p‖) = 0` and
  `B + λ I ⪰ 0` for some `λ ≥ 0`, in every real inner product space
  (`ConvexAnalysis.isMinOn_quadraticModel_iff_isPositive` with Mathlib's
  `ContinuousLinearMap.IsPositive`); `ConvexAnalysis.isMinOn_univ_quadraticModel_iff`: the
  unconstrained case [NW, Lemma 4.7 (i)][NW].
* `ConvexAnalysis.IsTrustRegionRun.frequently_norm_lt`: **global convergence for `η = 0`**
  [NW, Theorem 4.5][NW], `liminf ‖∇f (x k)‖ = 0` (for `η > 0` this also follows from Theorem 4.6);
  `ConvexAnalysis.IsTrustRegionRun.tendsto_gradient`: **global convergence for `η > 0`**
  [NW, Theorem 4.6][NW], `∇f (x k) → 0`.

## Implementation notes

Model Hessians are continuous linear maps `B : E →L[ℝ] E`, symmetric as
`(B : E →ₗ[ℝ] E).IsSymmetric` and positive semidefinite as `∀ z, 0 ≤ ⟪B z, z⟫` (for `B + λ I`:
`0 ≤ ⟪B z, z⟫ + λ ‖z‖²`), as in `QuasiNewton.lean`. NW's `‖B‖` in (4.20) and Lemma 4.3 enters
through a bound `β`: Lemma 4.3 needs only `⟪B g, g⟫ ≤ β ‖g‖²`
(`ConvexAnalysis.inner_apply_self_le_of_norm_le` gives it from `‖B‖ ≤ β`), and the convergence
theorems take (4.20) with the uniform bound `β` of `‖B k‖`, which NW's (4.20) implies. With
Lean's `‖g‖ / 0 = 0`, (4.20) with `β = 0` would be void, so `β > 0` is assumed.

The full step is given implicitly, `B p^B = -g`, as `Q y = x` in Kantorovich's inequality. NW
state Lemma 4.2 for positive definite `B`; positive semidefiniteness suffices once `p^B` exists
(then `⟪B g, g⟫ > 0` unless `g = 0`,
`ConvexAnalysis.inner_apply_self_pos_of_apply_eq_neg`), and the key inequality
`⟪p^U, p^B - p^U⟫ ≥ 0` is the Cauchy–Schwarz inequality for `⟪B ·, ·⟫`
(`ConvexAnalysis.inner_map_sq_le_mul`). For singular `B`, `p^B` is determined only up to
`ker B`, and the path depends on the chosen solution; all results hold for every solution. A
dogleg step is defined as a minimizer of the model on the feasible part of the path. It need not
be unique for singular `B`: for `B = diag (1, 0)`, `g = (1, 0)`, `p^B = (-1, 5)` the model is
constant on the second segment. NW's description (the full step if it is feasible, otherwise the
intersection of the path with the boundary) is `ConvexAnalysis.isDoglegStep_of_norm_le` and
`ConvexAnalysis.exists_isDoglegStep_norm_eq`, whose step is the path at the supremum of the
feasible parameters; for positive definite `B` it is the only dogleg step (formalized only for
`‖p^B‖ ≤ Δ`, `ConvexAnalysis.IsDoglegStep.eq_of_norm_le` in `TrustRegionLocal.lean`).

NW prove the necessity in Theorem 4.1 in `ℝⁿ` through the Lagrange multiplier rule and a density
argument on the unit sphere. Here it is proved directly in every real inner product space: the
first-order condition along the directions into the ball gives `g + B p = -λ p` with `λ ≥ 0`, and
the identity `m (q) - m (p) = ⟪(B + λ I) (q - p), q - p⟫ / 2` for `‖q‖ = ‖p‖ = Δ` gives
`⟪(B + λ I) w, w⟫ ≥ 0` for `⟪w, p⟫ ≠ 0`, and for all `w` by continuity
(`ConvexAnalysis.nonneg_of_forall_inner_ne_zero`, shared with `CubicNewton.lean`). The
necessity needs `Δ > 0`: for `Δ = 0` the point `0` solves the subproblem for every `g`.

A run of Algorithm 4.1 is the predicate `ConvexAnalysis.IsTrustRegionRun` with NW's constants
`1/4`, `3/4`, `2` and the radius bound `Δmax` (NW's `Δ̂`); the steps are arbitrary, and the
convergence theorems assume (4.20) and `‖p k‖ ≤ γ Δ k` (4.25). Where the predicted reduction is
`0`, NW's `ρ` is undefined and Lean's is `0`; under (4.20) this happens only at `∇f (x k) = 0`.
The convergence theorems are stated in real Hilbert spaces (gradients `HasGradientAt` need
completeness) with NW's neighbourhood `S (R₀)` of the level set as `Metric.thickening R₀ S`; they
need neither NW's `c₁ ≤ 1` nor `γ ≥ 1`, nor symmetric `B k`. Since `min (Δ, ‖g‖ / β)` is
antitone in `β > 0`, (4.20) with `‖B k‖` (or any smaller bound) implies (4.20) with `β`.
Theorem 4.5 is stated for `0 ≤ η < 1/4` (NW: `η = 0`); for `η > 0` it also follows from Theorem
4.6, but its core `ConvexAnalysis.IsTrustRegionRun.not_eventually_le_norm` is needed for all
these `η` in the proof of Theorem 4.6. The thresholds are chosen with `R₀ / (2 γ)` and `R₀ / 2`
so that all expansions stay inside the open set `S (R₀)`. NW's proof of Theorem 4.6 has three
slips, avoided here: the bound (4.34) `f (x m) - f (x (l + 1)) ≥ η c₁ ε R` sums the radii as if
`‖p k‖ ≤ Δ k`, while only `‖p k‖ ≤ γ Δ k` is assumed (the proof here has `R / γ`); the case split
between (4.34) and (4.35) must run over the steps taken only (a rejected step with a large `Δ k`
gives no decrease; here each taken step is bounded by `min (‖p k‖ / γ, ε / β)`); and
`R = min (ε / β₁, R₀)` may equal `R₀`, but the closed ball `B (x m, R₀)` need not lie in the
open set `S (R₀)` (here `R ≤ R₀ / 2`). None affects the conclusion.

The local convergence of the trust-region Newton method [NW, Theorem 4.9][NW], with dogleg and
exact steps, is in `TrustRegionLocal.lean`
(`ConvexAnalysis.IsTrustRegionRun.convergesQSuperlinearly_of_hessian`). Left out: Theorem 4.8
(convergence to second-order points, proved only by reference to Moré and Sorensen); the
two-dimensional subspace minimization (Section 4.1); the iterative solution of the subproblem
(Algorithm 4.3, the hard case); Lemma 4.7 (ii); and the enhancements of Section 4.5 (scaling, other
norms, Algorithm 4.4). Steihaug's conjugate gradient method [NW, Algorithm 7.2][NW] is in
`NewtonCG.lean`.

Mathlib has no trust-region methods, and no open Mathlib PR proposes them (searched on
2026-12-03 for trust region, trust-region, Cauchy point, dogleg, More Sorensen). optlib has none.
ReasBook's formalization of [Sun–Yuan][SunYuan2006] (branch v4.30.0) treats trust-region methods
in its Chapter 6 with matrices on `EuclideanSpace ℝ (Fin n)`: the characterization of the
subproblem solutions (its Theorem 6.1.2), Cauchy decrease (Lemmas 6.1.3–6.1.5), the double dogleg
path (Theorem 6.1.11) and Steihaug's method; its global convergence theorem (Theorem 6.1.10, with
Lemmas 6.1.6, 6.1.7) contains `sorry` there and is proved, with changed hypotheses, on its later
branch `book/optimization-lean432`. Nothing is adapted from it.

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Chapter 4
  (Algorithm 4.1, (4.2)–(4.25), Lemmas 4.2, 4.3, 4.7, Theorems 4.1, 4.4, 4.5, 4.6).
* [J. J. Moré, D. C. Sorensen, *Computing a trust region step*][MoreSorensen1983], SIAM J. Sci.
  Stat. Comput. 4 (1983), 553–572.
* [G. A. Shultz, R. B. Schnabel, R. H. Byrd, *A family of trust-region-based algorithms for
  unconstrained minimization with strong global convergence properties*][ShultzSchnabelByrd1985],
  SIAM J. Numer. Anal. 22 (1985), 47–67.
* [W. Sun, Y.-X. Yuan, *Optimization Theory and Methods: Nonlinear Programming*][SunYuan2006],
  Springer, 2006, Chapter 6.

## Tags

trust region, Cauchy point, dogleg method, Moré–Sorensen theorem, trust-region subproblem,
global convergence
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The model and the Cauchy point -/

section Model

/-- The quadratic model `m (p) = c + ⟪g, p⟫ + ⟪B p, p⟫ / 2` of a trust-region method
[NW, (4.2)][NW], with `c = f (x k)`, `g = ∇f (x k)` and `B` the model Hessian. -/
noncomputable def quadraticModel (c : ℝ) (g : E) (B : E →L[ℝ] E) (p : E) : ℝ :=
  c + ⟪g, p⟫_ℝ + ⟪B p, p⟫_ℝ / 2

variable {c : ℝ} {g : E} {B : E →L[ℝ] E}

/-- `m (0) = c`. -/
@[simp]
theorem quadraticModel_zero : quadraticModel c g B 0 = c := by simp [quadraticModel]

/-- The model is continuous. -/
theorem continuous_quadraticModel : Continuous (quadraticModel c g B) := by
  unfold quadraticModel
  fun_prop

/-- The predicted reduction `m (0) - m (p)`. -/
theorem quadraticModel_zero_sub_quadraticModel (p : E) :
    quadraticModel c g B 0 - quadraticModel c g B p = -(⟪g, p⟫_ℝ + ⟪B p, p⟫_ℝ / 2) := by
  simp only [quadraticModel, map_zero, inner_zero_right]
  ring

/-- Differences of model values do not depend on the constant `c`. -/
theorem quadraticModel_sub_quadraticModel (c' : ℝ) (p q : E) :
    quadraticModel c g B p - quadraticModel c g B q =
      quadraticModel c' g B p - quadraticModel c' g B q := by
  simp only [quadraticModel]
  ring

/-- The model along `-g`: `m (-t g) = c - t ‖g‖² + t² ⟪B g, g⟫ / 2`. -/
theorem quadraticModel_neg_smul (t : ℝ) :
    quadraticModel c g B (-(t • g)) = c - t * ‖g‖ ^ 2 + t ^ 2 * ⟪B g, g⟫_ℝ / 2 := by
  simp only [quadraticModel, map_neg, map_smul, inner_neg_left, inner_neg_right, inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  ring

/-- The expansion of the model at `p`: for symmetric `B`,
`m (p + q) = m (p) + ⟪g + B p, q⟫ + ⟪B q, q⟫ / 2`. -/
theorem quadraticModel_add (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (p q : E) :
    quadraticModel c g B (p + q) = quadraticModel c g B p + ⟪g + B p, q⟫_ℝ + ⟪B q, q⟫_ℝ / 2 := by
  have h : ⟪B q, p⟫_ℝ = ⟪B p, q⟫_ℝ := by
    rw [← ContinuousLinearMap.coe_coe B, hB q p, real_inner_comm]
  simp only [quadraticModel, map_add, inner_add_left, inner_add_right, h]
  ring

/-- The gradient of the model `f_k + ⟪g, p⟫ + ⟪B p, p⟫ / 2` is `g + B p` for symmetric `B`. -/
theorem hasGradientAt_quadraticModel [CompleteSpace E] (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (p : E) : HasGradientAt (quadraticModel c g B) (g + B p) p := by
  have h := hasGradientAt_quadratic (b := -g) (f := fun q ↦ quadraticModel c g B q - c) hB
    (fun z ↦ by simp only [quadraticModel, inner_neg_left]; ring) p
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  convert h.add_const c using 1
  · ext q
    simp
  · rw [sub_neg_eq_add, add_comm]

/-- `|⟪B z, z⟫| ≤ β ‖z‖²` for `‖B‖ ≤ β`. -/
theorem abs_inner_apply_self_le_of_norm_le {β : ℝ} (hB : ‖B‖ ≤ β) (z : E) :
    |⟪B z, z⟫_ℝ| ≤ β * ‖z‖ ^ 2 :=
  (abs_real_inner_le_norm _ _).trans (by
    calc ‖B z‖ * ‖z‖ ≤ ‖B‖ * ‖z‖ * ‖z‖ := by gcongr; exact B.le_opNorm z
      _ ≤ β * ‖z‖ * ‖z‖ := by gcongr
      _ = β * ‖z‖ ^ 2 := by ring)

/-- NW's bound `‖B‖` gives the curvature bound `⟪B g, g⟫ ≤ β ‖g‖²` used by
`ConvexAnalysis.cauchyPoint_decrease`. -/
theorem inner_apply_self_le_of_norm_le {β : ℝ} (hB : ‖B‖ ≤ β) (z : E) :
    ⟪B z, z⟫_ℝ ≤ β * ‖z‖ ^ 2 :=
  (le_abs_self _).trans (abs_inner_apply_self_le_of_norm_le hB z)

/-- The step length parameter `τ` of the Cauchy point [NW, (4.12)][NW]: `1` if
`⟪B g, g⟫ ≤ 0`, and `min (‖g‖³ / (Δ ⟪B g, g⟫)) 1` otherwise. -/
noncomputable def cauchyTau (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : ℝ :=
  if ⟪B g, g⟫_ℝ ≤ 0 then 1 else min (‖g‖ ^ 3 / (Δ * ⟪B g, g⟫_ℝ)) 1

/-- The Cauchy point `p^C = -τ (Δ / ‖g‖) g` [NW, (4.11)][NW], the minimizer of the model along
`-g` within the trust region of radius `Δ` ([NW, Algorithm 4.2][NW];
`ConvexAnalysis.quadraticModel_cauchyPoint_le`). For `g = 0` it is `0`. -/
noncomputable def cauchyPoint (g : E) (B : E →L[ℝ] E) (Δ : ℝ) : E :=
  -((cauchyTau g B Δ * Δ / ‖g‖) • g)

/-- `τ ≥ 0` for `Δ ≥ 0`. -/
theorem cauchyTau_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) : 0 ≤ cauchyTau g B Δ := by
  unfold cauchyTau
  split_ifs with h
  · exact zero_le_one
  · exact le_min (div_nonneg (by positivity) (mul_nonneg hΔ (le_of_lt (not_le.1 h))))
      zero_le_one

/-- `τ ≤ 1`. -/
theorem cauchyTau_le_one {Δ : ℝ} : cauchyTau g B Δ ≤ 1 := by
  unfold cauchyTau
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- The Cauchy point lies in the trust region. -/
theorem norm_cauchyPoint_le {Δ : ℝ} (hΔ : 0 ≤ Δ) : ‖cauchyPoint g B Δ‖ ≤ Δ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [cauchyPoint] using hΔ
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  rw [cauchyPoint, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg (cauchyTau_nonneg hΔ) hΔ) hn.le),
    div_mul_cancel₀ _ hn.ne']
  calc cauchyTau g B Δ * Δ ≤ 1 * Δ := mul_le_mul_of_nonneg_right cauchyTau_le_one hΔ
    _ = Δ := one_mul Δ

/-- The Cauchy point for `⟪B g, g⟫ ≤ 0`: `p^C = -(Δ / ‖g‖) g`. -/
theorem cauchyPoint_eq_of_nonpos {Δ : ℝ} (h : ⟪B g, g⟫_ℝ ≤ 0) :
    cauchyPoint g B Δ = -((Δ / ‖g‖) • g) := by
  simp [cauchyPoint, cauchyTau, h]

/-- The Cauchy point for `⟪B g, g⟫ > 0`: `p^C = -s g` with
`s = min (‖g‖² / ⟪B g, g⟫) (Δ / ‖g‖)`. -/
theorem cauchyPoint_eq_of_pos {Δ : ℝ} (hΔ : 0 < Δ) (h : 0 < ⟪B g, g⟫_ℝ) :
    cauchyPoint g B Δ = -(min (‖g‖ ^ 2 / ⟪B g, g⟫_ℝ) (Δ / ‖g‖) • g) := by
  have hg : g ≠ 0 := by rintro rfl; simp at h
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  simp only [cauchyPoint, cauchyTau, not_le.2 h, ite_false]
  congr 2
  rw [min_mul_of_nonneg _ _ hΔ.le, one_mul, ← min_div_div_right hn.le]
  congr 1
  field_simp

/-- The scalar inequality behind Lemma 4.3 and the minimizing property of the Cauchy point. -/
private theorem cauchy_scalar {n a Δ β : ℝ} (hn : 0 < n) (hΔ : 0 ≤ Δ) (hβ : a ≤ β * n ^ 2) :
    (a ≤ 0 → n * min Δ (n / β) / 2 ≤ Δ / n * n ^ 2 - (Δ / n) ^ 2 * a / 2) ∧
    (0 < a → 0 < Δ → n * min Δ (n / β) / 2 ≤
      min (n ^ 2 / a) (Δ / n) * n ^ 2 - (min (n ^ 2 / a) (Δ / n)) ^ 2 * a / 2) := by
  constructor
  · intro ha
    have h1 : n * min Δ (n / β) / 2 ≤ n * Δ / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hn.le) zero_le_two
    have h2 : 0 ≤ -((Δ / n) ^ 2 * a / 2) := by
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Δ / n)) ha
      linarith
    have h3 : Δ / n * n ^ 2 = n * Δ := by field_simp
    nlinarith [mul_nonneg hn.le hΔ]
  · intro ha hΔ'
    have hβ0 : 0 < β := by
      by_contra hb
      have : β * n ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hb) (sq_nonneg n)
      linarith
    rcases le_total (n ^ 2 / a) (Δ / n) with h | h
    · rw [min_eq_left h]
      have e : n ^ 2 / a * n ^ 2 - (n ^ 2 / a) ^ 2 * a / 2 = n ^ 4 / (2 * a) := by
        field_simp
        ring
      rw [e]
      calc n * min Δ (n / β) / 2 ≤ n * (n / β) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hn.le)
              zero_le_two
        _ = n ^ 4 / (2 * (β * n ^ 2)) := by field_simp
        _ ≤ n ^ 4 / (2 * a) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            linarith
    · rw [min_eq_right h]
      -- `Δ / n ≤ n² / a` gives `Δ a ≤ n³`
      have h' : Δ * a ≤ n ^ 3 := by
        rw [div_le_div_iff₀ hn ha] at h
        nlinarith
      have e : Δ / n * n ^ 2 - (Δ / n) ^ 2 * a / 2 = n * Δ - Δ * (Δ * a) / (2 * n ^ 2) := by
        field_simp
      rw [e]
      have h4 : Δ * (Δ * a) / (2 * n ^ 2) ≤ n * Δ / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [mul_le_mul_of_nonneg_left h' hΔ]
      have h1 : n * min Δ (n / β) / 2 ≤ n * Δ / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hn.le)
          zero_le_two
      linarith

/-- **Cauchy decrease** [NW, Lemma 4.3][NW]: the Cauchy point reduces the model by at least
`‖g‖ min (Δ, ‖g‖ / β) / 2`, for every `β` with `⟪B g, g⟫ ≤ β ‖g‖²` (NW: `β = ‖B‖`). For
`β ≤ 0` the bound is at most `0`; Lean's `‖g‖ / 0 = 0` makes the case `β = 0` trivial, and
`cauchyPoint_decrease_of_nonpos` covers it. -/
theorem cauchyPoint_decrease {Δ β : ℝ} (hΔ : 0 ≤ Δ) (hβ : ⟪B g, g⟫_ℝ ≤ β * ‖g‖ ^ 2) :
    ‖g‖ * min Δ (‖g‖ / β) / 2 ≤
      quadraticModel c g B 0 - quadraticModel c g B (cauchyPoint g B Δ) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [cauchyPoint]
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hs := cauchy_scalar (Δ := Δ) hn hΔ hβ
  rw [quadraticModel_zero]
  rcases le_or_gt ⟪B g, g⟫_ℝ 0 with ha | ha
  · rw [cauchyPoint_eq_of_nonpos ha, quadraticModel_neg_smul]
    linarith [hs.1 ha]
  rcases hΔ.eq_or_lt with rfl | hΔ'
  · have := min_le_left 0 (‖g‖ / β)
    simp only [cauchyPoint, mul_zero, zero_div, zero_smul, neg_zero, quadraticModel_zero, sub_self]
    nlinarith
  rw [cauchyPoint_eq_of_pos hΔ' ha, quadraticModel_neg_smul]
  linarith [hs.2 ha hΔ']

/-- The Cauchy decrease `m (0) - m (p^C) ≥ Δ ‖g‖` when `⟪B g, g⟫ ≤ 0`, for every `Δ`. -/
theorem cauchyPoint_decrease_of_nonpos {Δ : ℝ} (h : ⟪B g, g⟫_ℝ ≤ 0) :
    Δ * ‖g‖ ≤ quadraticModel c g B 0 - quadraticModel c g B (cauchyPoint g B Δ) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [cauchyPoint]
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  rw [quadraticModel_zero, cauchyPoint_eq_of_nonpos h, quadraticModel_neg_smul]
  have h3 : Δ / ‖g‖ * ‖g‖ ^ 2 = Δ * ‖g‖ := by field_simp
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Δ / ‖g‖)) h]

/-- **The Cauchy point minimizes the model along `-g` in the trust region** [NW, (4.9),
(4.10)][NW]: `m (p^C) ≤ m (-t g)` for all `t ≥ 0` with `t ‖g‖ ≤ Δ`. -/
theorem quadraticModel_cauchyPoint_le {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : 0 ≤ t) (htΔ : t * ‖g‖ ≤ Δ) :
    quadraticModel c g B (cauchyPoint g B Δ) ≤ quadraticModel c g B (-(t • g)) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [cauchyPoint]
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  have ht' : t ≤ Δ / ‖g‖ := by rwa [le_div_iff₀ hn]
  set a := ⟪B g, g⟫_ℝ
  rcases le_or_gt a 0 with ha | ha
  · rw [cauchyPoint_eq_of_nonpos ha, quadraticModel_neg_smul, quadraticModel_neg_smul]
    -- `(s - t) (-‖g‖² + (s + t) a / 2) ≤ 0` for `s = Δ / ‖g‖ ≥ t`
    nlinarith [mul_nonneg (sub_nonneg.2 ht') (sq_nonneg ‖g‖),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.2 ht')
        (add_nonneg (ht.trans ht') ht)) ha]
  rcases hΔ.eq_or_lt with rfl | hΔ'
  · have : t = 0 := le_antisymm (by simpa using ht') ht
    simp [cauchyPoint, this]
  rw [cauchyPoint_eq_of_pos hΔ' ha, quadraticModel_neg_smul, quadraticModel_neg_smul]
  rcases le_total (‖g‖ ^ 2 / a) (Δ / ‖g‖) with h | h
  · rw [min_eq_left h]
    have e : ‖g‖ ^ 2 = ‖g‖ ^ 2 / a * a := by field_simp
    set s := ‖g‖ ^ 2 / a
    -- `m (-t g) - m (-s g) = a (t - s)² / 2`
    nlinarith [mul_nonneg ha.le (sq_nonneg (t - s))]
  · rw [min_eq_right h]
    set s := Δ / ‖g‖
    have h' : s * a ≤ ‖g‖ ^ 2 := by rwa [le_div_iff₀ ha] at h
    nlinarith [mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 h'),
      mul_nonneg (mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 ht')) ha.le]

/-- **A fraction of the Cauchy decrease suffices** [NW, Theorem 4.4][NW]: if
`m (0) - m (p) ≥ c₂ (m (0) - m (p^C))` with `c₂ ≥ 0`, then `p` satisfies NW's condition (4.20)
with `c₁ = c₂ / 2`. NW also assume `‖p‖ ≤ Δ`, which is not needed. -/
theorem decrease_of_cauchyPoint {Δ β c₂ : ℝ} {p : E} (hΔ : 0 ≤ Δ)
    (hβ : ⟪B g, g⟫_ℝ ≤ β * ‖g‖ ^ 2) (hc₂ : 0 ≤ c₂)
    (hp : c₂ * (quadraticModel c g B 0 - quadraticModel c g B (cauchyPoint g B Δ)) ≤
      quadraticModel c g B 0 - quadraticModel c g B p) :
    c₂ / 2 * ‖g‖ * min Δ (‖g‖ / β) ≤ quadraticModel c g B 0 - quadraticModel c g B p := by
  have h := mul_le_mul_of_nonneg_left (cauchyPoint_decrease (c := c) hΔ hβ) hc₂
  calc c₂ / 2 * ‖g‖ * min Δ (‖g‖ / β) = c₂ * (‖g‖ * min Δ (‖g‖ / β) / 2) := by ring
    _ ≤ _ := h.trans hp

/-- **The exact solution of the trust-region subproblem achieves the Cauchy decrease**
[NW, Theorem 4.4][NW]: every minimizer of the model on the ball of radius `Δ` satisfies NW's
condition (4.20) with `c₁ = 1/2`. -/
theorem decrease_of_isMinOn {Δ β : ℝ} {p : E} (hΔ : 0 ≤ Δ) (hβ : ⟪B g, g⟫_ℝ ≤ β * ‖g‖ ^ 2)
    (hp : IsMinOn (quadraticModel c g B) (closedBall 0 Δ) p) :
    1 / 2 * ‖g‖ * min Δ (‖g‖ / β) ≤ quadraticModel c g B 0 - quadraticModel c g B p := by
  have h := isMinOn_iff.1 hp _
    (mem_closedBall_zero_iff.2 (norm_cauchyPoint_le (g := g) (B := B) hΔ))
  have := cauchyPoint_decrease (c := c) hΔ hβ
  linarith

end Model

/-! ### The dogleg method -/

section Dogleg

variable {g pU pB : E} {B : E →L[ℝ] E} {c Δ : ℝ}

/-- The minimizer `p^U = -(‖g‖² / ⟪B g, g⟫) g` of the model along the steepest descent direction
[NW, (4.15)][NW] (meaningful for `⟪B g, g⟫ > 0`). -/
noncomputable def doglegPU (g : E) (B : E →L[ℝ] E) : E := -((‖g‖ ^ 2 / ⟪B g, g⟫_ℝ) • g)

/-- The dogleg path [NW, (4.16)][NW]: `τ p^U` for `τ ≤ 1`, and
`p^U + (τ - 1) (p^B - p^U)` for `τ ≥ 1`; it is used for `τ ∈ [0, 2]`. -/
noncomputable def doglegPath (pU pB : E) (τ : ℝ) : E :=
  if τ ≤ 1 then τ • pU else pU + (τ - 1) • (pB - pU)

/-- The first segment of the dogleg path. -/
theorem doglegPath_of_le_one {τ : ℝ} (h : τ ≤ 1) : doglegPath pU pB τ = τ • pU := by
  simp [doglegPath, h]

/-- The second segment of the dogleg path. -/
theorem doglegPath_of_one_le {τ : ℝ} (h : 1 ≤ τ) :
    doglegPath pU pB τ = pU + (τ - 1) • (pB - pU) := by
  unfold doglegPath
  split_ifs with h'
  · obtain rfl : τ = 1 := le_antisymm h' h
    simp
  · rfl

/-- The dogleg path starts at `0`. -/
@[simp]
theorem doglegPath_zero : doglegPath pU pB 0 = 0 := by simp [doglegPath]

/-- The dogleg path ends at `p^B`. -/
@[simp]
theorem doglegPath_two : doglegPath pU pB 2 = pB := by
  rw [doglegPath_of_one_le one_le_two]
  norm_num

/-- The dogleg path is continuous. -/
theorem continuous_doglegPath : Continuous (doglegPath pU pB) :=
  Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    (fun τ h ↦ by simp [show τ = 1 from h])

/-- For a positive semidefinite `B` with `B p^B = -g`, `⟪B g, g⟫ > 0` unless `g = 0`. -/
theorem inner_apply_self_pos_of_apply_eq_neg (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hpB : B pB = -g) (hg : g ≠ 0) : 0 < ⟪B g, g⟫_ℝ := by
  refine (hB0 g).lt_of_ne fun h ↦ hg ?_
  have hcs := inner_map_sq_le_mul hB hB0 pB g
  have e1 : ⟪B pB, g⟫_ℝ = -‖g‖ ^ 2 := by rw [hpB, inner_neg_left, real_inner_self_eq_norm_sq]
  simp only [ContinuousLinearMap.coe_coe] at hcs
  rw [e1, ← h, mul_zero, neg_sq] at hcs
  have : ‖g‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖g‖ ^ 2)]
  simpa using this

/-- The key inequality of [NW, Lemma 4.2 (i)][NW]: `⟪p^U, p^B - p^U⟫ ≥ 0`, from the
Cauchy–Schwarz inequality `‖g‖⁴ ≤ ⟪B g, g⟫ ⟪B p^B, p^B⟫` for the form `⟪B ·, ·⟫`. -/
theorem inner_doglegPU_sub_nonneg (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ)
    (hpB : B pB = -g) : 0 ≤ ⟪doglegPU g B, pB - doglegPU g B⟫_ℝ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [doglegPU]
  have ha := inner_apply_self_pos_of_apply_eq_neg hB hB0 hpB hg
  have hcs := inner_map_sq_le_mul hB hB0 pB g
  have e1 : ⟪B pB, g⟫_ℝ = -‖g‖ ^ 2 := by rw [hpB, inner_neg_left, real_inner_self_eq_norm_sq]
  simp only [ContinuousLinearMap.coe_coe] at hcs
  rw [e1, neg_sq] at hcs
  have hgp : ⟪g, pB⟫_ℝ = -⟪B pB, pB⟫_ℝ := by rw [hpB, inner_neg_left, neg_neg]
  have e : ⟪doglegPU g B, pB - doglegPU g B⟫_ℝ =
      ‖g‖ ^ 2 * (⟪B pB, pB⟫_ℝ * ⟪B g, g⟫_ℝ - (‖g‖ ^ 2) ^ 2) / ⟪B g, g⟫_ℝ ^ 2 := by
    simp only [doglegPU, inner_sub_right, inner_neg_left, inner_neg_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hgp]
    field_simp
  rw [e]
  have := sub_nonneg.2 hcs
  positivity

/-- **The norm increases along the dogleg path** [NW, Lemma 4.2 (i)][NW]: for symmetric positive
semidefinite `B` and `B p^B = -g`, `τ ↦ ‖p̃ (τ)‖` is monotone on `[0, 2]` (NW: `B` positive
definite, `p^B = -B⁻¹ g`). -/
theorem monotoneOn_norm_doglegPath (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hpB : B pB = -g) :
    MonotoneOn (fun τ ↦ ‖doglegPath (doglegPU g B) pB τ‖) (Icc 0 2) := by
  rw [← Icc_union_Icc_eq_Icc zero_le_one one_le_two]
  refine MonotoneOn.union_right ?_ ?_ (isGreatest_Icc zero_le_one) (isLeast_Icc one_le_two)
  · intro τ hτ τ' hτ' h
    simp only [doglegPath_of_le_one hτ.2, doglegPath_of_le_one hτ'.2, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hτ.1, abs_of_nonneg hτ'.1]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · intro τ hτ τ' hτ' h
    simp only [doglegPath_of_one_le hτ.1, doglegPath_of_one_le hτ'.1]
    have hk := inner_doglegPU_sub_nonneg hB hB0 hpB
    set u := doglegPU g B
    set d := pB - u
    have e : ∀ t : ℝ, ‖u + t • d‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * ⟪u, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := fun t ↦ by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
    rw [e, e]
    have h1 : 0 ≤ τ' - τ := by linarith
    nlinarith [mul_nonneg h1 hk, mul_nonneg h1 (mul_nonneg (by linarith [hτ.1] : 0 ≤ τ + τ' - 2)
      (sq_nonneg ‖d‖))]

/-- **The model decreases along the dogleg path** [NW, Lemma 4.2 (ii)][NW]: for symmetric positive
semidefinite `B` and `B p^B = -g`, `τ ↦ m (p̃ (τ))` is antitone on `[0, 2]` (NW: `B` positive
definite). -/
theorem antitoneOn_quadraticModel_doglegPath (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hpB : B pB = -g) :
    AntitoneOn (fun τ ↦ quadraticModel c g B (doglegPath (doglegPU g B) pB τ)) (Icc 0 2) := by
  rw [← Icc_union_Icc_eq_Icc zero_le_one one_le_two]
  refine AntitoneOn.union_right ?_ ?_ (isGreatest_Icc zero_le_one) (isLeast_Icc one_le_two)
  · intro τ hτ τ' hτ' h
    simp only [doglegPath_of_le_one hτ.2, doglegPath_of_le_one hτ'.2]
    rcases eq_or_ne g 0 with rfl | hg
    · simp [doglegPU, quadraticModel]
    have ha := inner_apply_self_pos_of_apply_eq_neg hB hB0 hpB hg
    have e : ∀ t : ℝ, quadraticModel c g B (t • doglegPU g B) =
        c + ‖g‖ ^ 4 / ⟪B g, g⟫_ℝ * (t ^ 2 / 2 - t) := fun t ↦ by
      simp only [quadraticModel, doglegPU, map_neg, map_smul, inner_neg_left, inner_neg_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        smul_neg]
      field_simp
      ring
    rw [e, e]
    have hk : 0 ≤ ‖g‖ ^ 4 / ⟪B g, g⟫_ℝ := by positivity
    have h1 : 0 ≤ τ' - τ := by linarith
    have h2 : τ ^ 2 / 2 - τ - (τ' ^ 2 / 2 - τ') = (τ' - τ) * (1 - (τ + τ') / 2) := by ring
    have h3 : 0 ≤ (τ' - τ) * (1 - (τ + τ') / 2) := mul_nonneg h1 (by linarith [hτ'.2])
    nlinarith [mul_nonneg hk h3]
  · intro τ hτ τ' hτ' h
    simp only [doglegPath_of_one_le hτ.1, doglegPath_of_one_le hτ'.1]
    set u := doglegPU g B
    set d := pB - u
    have hd : ⟪g + B u, d⟫_ℝ + ⟪B d, d⟫_ℝ = 0 := by
      rw [← inner_add_left, add_assoc, ← map_add, show u + d = pB by simp [d], hpB,
        add_neg_cancel, inner_zero_left]
    rw [quadraticModel_add hB, quadraticModel_add hB]
    simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have h1 : 0 ≤ τ' - τ := by linarith
    have h3 : 0 ≤ (τ' - τ) * ((2 - (τ - 1 + (τ' - 1))) * ⟪B d, d⟫_ℝ) :=
      mul_nonneg h1 (mul_nonneg (by linarith [hτ'.2]) (hB0 d))
    nlinarith

/-- The Cauchy point lies on the first segment of the dogleg path (for symmetric positive
semidefinite `B` with `B p^B = -g`). -/
theorem exists_doglegPath_eq_cauchyPoint (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hpB : B pB = -g) (hΔ : 0 ≤ Δ) :
    ∃ τ ∈ Icc (0 : ℝ) 1, doglegPath (doglegPU g B) pB τ = cauchyPoint g B Δ := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [cauchyPoint]⟩
  rcases hΔ.eq_or_lt with rfl | hΔ'
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [cauchyPoint]⟩
  have ha := inner_apply_self_pos_of_apply_eq_neg hB hB0 hpB hg
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg
  refine ⟨min 1 (Δ * ⟪B g, g⟫_ℝ / ‖g‖ ^ 3), ⟨le_min zero_le_one (by positivity),
    min_le_left _ _⟩, ?_⟩
  rw [doglegPath_of_le_one (min_le_left _ _), cauchyPoint_eq_of_pos hΔ' ha, doglegPU,
    smul_neg, smul_smul, min_mul_of_nonneg _ _ (by positivity), one_mul]
  congr 3
  field_simp

/-- A **dogleg step** [NW, Section 4.1][NW]: a minimizer of the model along the dogleg path
`p̃ (τ)`, `τ ∈ [0, 2]`, among the points of the path in the trust region of radius `Δ`. Here `p^U`
is `doglegPU g B` and `p^B` is given (`B p^B = -g` in the results). For singular `B` neither
`p^B` nor the dogleg step need be unique. -/
def IsDoglegStep (g : E) (B : E →L[ℝ] E) (pB : E) (Δ : ℝ) (p : E) : Prop :=
  ∃ τ ∈ {σ | σ ∈ Icc (0 : ℝ) 2 ∧ ‖doglegPath (doglegPU g B) pB σ‖ ≤ Δ},
    doglegPath (doglegPU g B) pB τ = p ∧
    IsMinOn (fun σ ↦ quadraticModel 0 g B (doglegPath (doglegPU g B) pB σ))
      {σ | σ ∈ Icc (0 : ℝ) 2 ∧ ‖doglegPath (doglegPU g B) pB σ‖ ≤ Δ} τ

/-- Dogleg steps exist for every `Δ ≥ 0`, for any `B` and `p^B` (the feasible part of the path
is compact). -/
theorem exists_isDoglegStep (hΔ : 0 ≤ Δ) : ∃ p, IsDoglegStep g B pB Δ p := by
  have hc : IsCompact {σ | σ ∈ Icc (0 : ℝ) 2 ∧ ‖doglegPath (doglegPU g B) pB σ‖ ≤ Δ} :=
    isCompact_Icc.inter_right (isClosed_le (continuous_doglegPath.norm) continuous_const)
  obtain ⟨τ, hτ, hmin⟩ := hc.exists_isMinOn ⟨0, ⟨le_rfl, zero_le_two⟩, by simpa using hΔ⟩
    ((continuous_quadraticModel (c := 0) (g := g) (B := B)).comp continuous_doglegPath).continuousOn
  exact ⟨_, τ, hτ, rfl, hmin⟩

/-- A dogleg step lies in the trust region. -/
theorem IsDoglegStep.norm_le {p : E} (h : IsDoglegStep g B pB Δ p) : ‖p‖ ≤ Δ := by
  obtain ⟨τ, hτ, rfl, -⟩ := h
  exact hτ.2

/-- **A dogleg step does at least as well as the Cauchy point** (NW's remark after Theorem 4.4),
for symmetric positive semidefinite `B` with `B p^B = -g`. -/
theorem IsDoglegStep.quadraticModel_le_cauchyPoint {p : E} (h : IsDoglegStep g B pB Δ p)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hpB : B pB = -g) :
    quadraticModel c g B p ≤ quadraticModel c g B (cauchyPoint g B Δ) := by
  have hΔ : 0 ≤ Δ := (norm_nonneg _).trans h.norm_le
  obtain ⟨τ, -, rfl, hmin⟩ := h
  obtain ⟨σ, hσ, hσC⟩ := exists_doglegPath_eq_cauchyPoint hB hB0 hpB hΔ
  have := isMinOn_iff.1 hmin σ ⟨⟨hσ.1, hσ.2.trans one_le_two⟩,
    hσC ▸ norm_cauchyPoint_le hΔ⟩
  rw [hσC] at this
  linarith [quadraticModel_sub_quadraticModel (c := c) (g := g) (B := B) 0
    (doglegPath (doglegPU g B) pB τ)
    (cauchyPoint g B Δ)]

/-- **The dogleg step satisfies NW's condition (4.20) with `c₁ = 1/2`** [NW, Theorem 4.4][NW]
(for symmetric positive semidefinite `B` with `B p^B = -g` and `⟪B g, g⟫ ≤ β ‖g‖²`). -/
theorem IsDoglegStep.decrease {p : E} {β : ℝ} (h : IsDoglegStep g B pB Δ p)
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hpB : B pB = -g)
    (hβ : ⟪B g, g⟫_ℝ ≤ β * ‖g‖ ^ 2) :
    1 / 2 * ‖g‖ * min Δ (‖g‖ / β) ≤ quadraticModel c g B 0 - quadraticModel c g B p := by
  have hΔ : 0 ≤ Δ := (norm_nonneg _).trans h.norm_le
  have h1 := h.quadraticModel_le_cauchyPoint (c := c) hB hB0 hpB
  have h2 := cauchyPoint_decrease (c := c) (B := B) hΔ hβ
  linarith

/-- **The full step is the dogleg step when it lies in the trust region**: if `‖p^B‖ ≤ Δ`, then
`p^B` is a dogleg step (by [NW, Lemma 4.2 (ii)][NW]). -/
theorem isDoglegStep_of_norm_le (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hpB : B pB = -g) (h : ‖pB‖ ≤ Δ) :
    IsDoglegStep g B pB Δ pB := by
  refine ⟨2, ⟨⟨zero_le_two, le_rfl⟩, by simpa using h⟩, doglegPath_two, ?_⟩
  intro σ hσ
  exact antitoneOn_quadraticModel_doglegPath (c := 0) hB hB0 hpB hσ.1 ⟨zero_le_two, le_rfl⟩
    hσ.1.2

/-- **Otherwise some dogleg step lies on the boundary** [NW, Section 4.1][NW]: if
`Δ < ‖p^B‖`, there is a dogleg step with `‖p‖ = Δ`, the path at the supremum of the feasible
parameters (NW's step, by [NW, Lemma 4.2][NW]; other dogleg steps may exist for singular `B`). -/
theorem exists_isDoglegStep_norm_eq (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hB0 : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ) (hpB : B pB = -g) (hΔ : 0 ≤ Δ) (h : Δ < ‖pB‖) :
    ∃ p, IsDoglegStep g B pB Δ p ∧ ‖p‖ = Δ := by
  set S := {σ | σ ∈ Icc (0 : ℝ) 2 ∧ ‖doglegPath (doglegPU g B) pB σ‖ ≤ Δ}
  have hcl : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (continuous_doglegPath.norm) continuous_const)
  have hne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_two⟩, by simpa using hΔ⟩
  have hbdd : BddAbove S := ⟨2, fun σ hσ ↦ hσ.1.2⟩
  set τ := sSup S
  have hτ : τ ∈ S := hcl.csSup_mem hne hbdd
  have hτ2 : τ < 2 := by
    refine lt_of_le_of_ne hτ.1.2 fun h2 ↦ ?_
    have := hτ.2
    rw [h2, doglegPath_two] at this
    linarith
  -- beyond `τ` the path leaves the trust region
  have hout : ∀ σ ∈ Ioc τ 2, Δ < ‖doglegPath (doglegPU g B) pB σ‖ := fun σ hσ ↦ by
    by_contra hle
    have : σ ≤ τ := le_csSup hbdd ⟨⟨hτ.1.1.trans hσ.1.le, hσ.2⟩, not_lt.1 hle⟩
    linarith [hσ.1]
  have hge : Δ ≤ ‖doglegPath (doglegPU g B) pB τ‖ := by
    have ht : Tendsto (fun σ ↦ ‖doglegPath (doglegPU g B) pB σ‖) (𝓝[>] τ)
        (𝓝 ‖doglegPath (doglegPU g B) pB τ‖) :=
      (continuous_doglegPath.norm.tendsto τ).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hτ2] with σ hσ
    exact (hout σ ⟨hσ.1, hσ.2.le⟩).le
  refine ⟨_, ⟨τ, hτ, rfl, fun σ hσ ↦ ?_⟩, le_antisymm hτ.2 hge⟩
  exact antitoneOn_quadraticModel_doglegPath (c := 0) hB hB0 hpB hσ.1 hτ.1 (le_csSup hbdd hσ)

end Dogleg

/-! ### The exact solution of the subproblem: the Moré–Sorensen conditions -/

section MoreSorensen

variable {c Δ lam : ℝ} {g p : E} {B : E →L[ℝ] E}

/-- The identity behind [NW, Theorem 4.1][NW]: if `B p + λ p = -g`, then
`m (q) - m (p) = (⟪B (q - p), q - p⟫ + λ ‖q - p‖²) / 2 + λ (‖p‖² - ‖q‖²) / 2`. -/
theorem quadraticModel_sub_quadraticModel_of_add_smul_eq (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (h : B p + lam • p = -g) (q : E) :
    quadraticModel c g B q - quadraticModel c g B p =
      (⟪B (q - p), q - p⟫_ℝ + lam * ‖q - p‖ ^ 2) / 2 + lam * (‖p‖ ^ 2 - ‖q‖ ^ 2) / 2 := by
  have hv : g + B p = -(lam • p) := by
    rw [← neg_neg g, ← h]
    abel
  have hq := quadraticModel_add (c := c) (g := g) hB p (q - p)
  rw [add_sub_cancel] at hq
  rw [hq, hv, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  have e : ‖q - p‖ ^ 2 = ‖q‖ ^ 2 - 2 * ⟪p, q⟫_ℝ + ‖p‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [e, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

/-- The first-order condition at a minimizer along feasible directions: if `p` minimizes the
model on `S` and `p + t w ∈ S` for small `t > 0`, then `⟪g + B p, w⟫ ≥ 0`. -/
private theorem inner_nonneg_of_isMinOn {S : Set E} (hB : (B : E →ₗ[ℝ] E).IsSymmetric)
    (hp : IsMinOn (quadraticModel c g B) S p) {w : E} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hS : ∀ t ∈ Ioo 0 t₀, p + t • w ∈ S) : 0 ≤ ⟪g + B p, w⟫_ℝ := by
  have key : ∀ t ∈ Ioo 0 t₀, 0 ≤ ⟪g + B p, w⟫_ℝ + t * (⟪B w, w⟫_ℝ / 2) := fun t ht ↦ by
    have h := isMinOn_iff.1 hp _ (hS t ht)
    rw [quadraticModel_add hB] at h
    simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h
    have h' : 0 ≤ t * (⟪g + B p, w⟫_ℝ + t * (⟪B w, w⟫_ℝ / 2)) := by nlinarith
    exact nonneg_of_mul_nonneg_right h' ht.1
  simpa using nonneg_of_forall_Ioo (q := fun t ↦ ⟪g + B p, w⟫_ℝ + t * (⟪B w, w⟫_ℝ / 2))
    (Continuous.continuousWithinAt (by fun_prop)) ht₀ key

/-- The conditions at a minimizer in the interior of the feasible set: `B p = -g` and `B` is
positive semidefinite. -/
private theorem apply_eq_neg_and_nonneg_of_isMinOn {S : Set E}
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hp : IsMinOn (quadraticModel c g B) S p)
    (hS : ∀ w, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, p + t • w ∈ S) :
    B p = -g ∧ ∀ z, 0 ≤ ⟪B z, z⟫_ℝ := by
  have hv : ∀ w, 0 ≤ ⟪g + B p, w⟫_ℝ := fun w ↦ by
    obtain ⟨t₀, ht₀, h⟩ := hS w
    exact inner_nonneg_of_isMinOn hB hp ht₀ h
  have hv0 : g + B p = 0 := by
    have := hv (-(g + B p))
    rw [inner_neg_right, real_inner_self_eq_norm_sq] at this
    exact norm_eq_zero.1 (by nlinarith [sq_nonneg ‖g + B p‖])
  refine ⟨by rw [← add_eq_zero_iff_neg_eq'.1 hv0]; abel, fun z ↦ ?_⟩
  obtain ⟨t₀, ht₀, h⟩ := hS z
  have hmem := h (t₀ / 2) ⟨by positivity, by linarith⟩
  have h1 := isMinOn_iff.1 hp _ hmem
  rw [quadraticModel_add hB, hv0, inner_zero_left] at h1
  simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
  have : 0 ≤ t₀ / 2 * (t₀ / 2) * ⟪B z, z⟫_ℝ := by linarith
  exact nonneg_of_mul_nonneg_right this (by positivity)

/-- **Unconstrained minimizers of a quadratic** (the form behind [NW, Lemma 4.7 (i)][NW]): for
symmetric `B`, `p` minimizes `m` if and only if `B p = -g` and `B` is positive semidefinite. NW's
statement (`m` attains a minimum iff `B ⪰ 0` and `g ∈ range B`) is its `∃ p` form. -/
theorem isMinOn_univ_quadraticModel_iff (hB : (B : E →ₗ[ℝ] E).IsSymmetric) :
    IsMinOn (quadraticModel c g B) univ p ↔ B p = -g ∧ ∀ z, 0 ≤ ⟪B z, z⟫_ℝ := by
  refine ⟨fun hp ↦ apply_eq_neg_and_nonneg_of_isMinOn hB hp fun _ ↦
    ⟨1, one_pos, fun _ _ ↦ mem_univ _⟩, fun ⟨h, h0⟩ q _ ↦ ?_⟩
  have := quadraticModel_sub_quadraticModel_of_add_smul_eq (c := c) (lam := 0) hB
    (by simpa using h) q
  simp only [zero_mul, add_zero, zero_div] at this
  have := h0 (q - p)
  show quadraticModel c g B p ≤ quadraticModel c g B q
  linarith

/-- **Sufficiency in the Moré–Sorensen theorem** [NW, Theorem 4.1][NW]: if there is `λ ≥ 0` with
`(B + λ I) p = -g` (4.8a), `λ (Δ - ‖p‖) = 0` (4.8b) and `B + λ I` positive semidefinite (4.8c),
then `m (p) ≤ m (q)` for all `‖q‖ ≤ Δ`. No feasibility hypothesis is needed (`IsMinOn` does not
assert `‖p‖ ≤ Δ`): for `λ > 0`, (4.8b) gives `‖p‖ = Δ`, and for `λ = 0`, `p` is a global
minimizer. Any real inner product space (NW: `ℝⁿ`). -/
theorem isMinOn_quadraticModel_of_moreSorensen (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hlam : 0 ≤ lam)
    (h : B p + lam • p = -g) (hc : lam * (Δ - ‖p‖) = 0)
    (hpos : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ + lam * ‖z‖ ^ 2) :
    IsMinOn (quadraticModel c g B) (closedBall 0 Δ) p := by
  intro q hq
  rw [mem_closedBall_zero_iff] at hq
  have e := quadraticModel_sub_quadraticModel_of_add_smul_eq (c := c) hB h q
  have h1 : lam * ‖p‖ ^ 2 = lam * Δ ^ 2 := by
    have : lam * ‖p‖ = lam * Δ := by linarith
    linear_combination (‖p‖ + Δ) * this
  have h2 : lam * ‖q‖ ^ 2 ≤ lam * Δ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2) hlam
  have := hpos (q - p)
  show quadraticModel c g B p ≤ quadraticModel c g B q
  nlinarith

/-- **Necessity in the Moré–Sorensen theorem** [NW, Theorem 4.1][NW]: every minimizer `p` of the
model on the ball of radius `Δ > 0` satisfies (4.8) with some `λ ≥ 0`, for symmetric `B` in any
real inner product space (NW: `ℝⁿ`, through the Lagrange multiplier rule; here directly). -/
theorem exists_moreSorensen_of_isMinOn (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hΔ : 0 < Δ)
    (hpΔ : ‖p‖ ≤ Δ) (hp : IsMinOn (quadraticModel c g B) (closedBall 0 Δ) p) :
    ∃ lam, 0 ≤ lam ∧ B p + lam • p = -g ∧ lam * (Δ - ‖p‖) = 0 ∧
      ∀ z, 0 ≤ ⟪B z, z⟫_ℝ + lam * ‖z‖ ^ 2 := by
  rcases hpΔ.lt_or_eq with hlt | heq
  · -- the interior case: `λ = 0`
    obtain ⟨h, h0⟩ := apply_eq_neg_and_nonneg_of_isMinOn hB hp fun w ↦ by
      refine ⟨(Δ - ‖p‖) / (‖w‖ + 1), by apply div_pos <;> linarith [norm_nonneg w],
        fun t ht ↦ ?_⟩
      rw [mem_closedBall_zero_iff]
      have h1 : t * (‖w‖ + 1) < Δ - ‖p‖ := (lt_div_iff₀ (by positivity)).1 ht.2
      calc ‖p + t • w‖ ≤ ‖p‖ + ‖t • w‖ := norm_add_le _ _
        _ = ‖p‖ + t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        _ ≤ Δ := by nlinarith [ht.1]
    exact ⟨0, le_rfl, by simpa using h, by simp, fun z ↦ by simpa using h0 z⟩
  -- the boundary case `‖p‖ = Δ`
  set v := g + B p
  have hp2 : ‖p‖ ^ 2 = Δ ^ 2 := by rw [heq]
  have hnorm : ∀ w : E, ∀ t : ℝ, ‖p + t • w‖ ^ 2 = Δ ^ 2 + t * (2 * ⟪p, w⟫_ℝ + t * ‖w‖ ^ 2) :=
    fun w t ↦ by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp2]
      ring
  -- Step 1: `⟪v, w⟫ ≥ 0` for every direction `w` pointing into the ball
  have step1 : ∀ w, ⟪w, p⟫_ℝ < 0 → 0 ≤ ⟪v, w⟫_ℝ := fun w hw ↦ by
    refine inner_nonneg_of_isMinOn hB hp (t₀ := -2 * ⟪w, p⟫_ℝ / (‖w‖ ^ 2 + 1))
      (by apply div_pos <;> nlinarith [sq_nonneg ‖w‖]) fun t ht ↦ ?_
    rw [mem_closedBall_zero_iff]
    have h1 : t * (‖w‖ ^ 2 + 1) < -2 * ⟪w, p⟫_ℝ := (lt_div_iff₀ (by positivity)).1 ht.2
    have h2 : ‖p + t • w‖ ^ 2 ≤ Δ ^ 2 := by
      rw [hnorm, real_inner_comm]
      nlinarith [ht.1, sq_nonneg ‖w‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hΔ.le two_ne_zero).1 h2
  -- Step 2: `⟪v, w⟫ = 0` for `w ⊥ p`
  have hpos2 : 0 < ‖p‖ ^ 2 := by rw [hp2]; positivity
  have hpn : ‖p‖ ≠ 0 := fun h0 ↦ by simp [h0] at hpos2
  have step2 : ∀ w, ⟪w, p⟫_ℝ = 0 → ⟪v, w⟫_ℝ = 0 := by
    have half : ∀ w, ⟪w, p⟫_ℝ = 0 → 0 ≤ ⟪v, w⟫_ℝ := fun w hw ↦ by
      have key : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ ⟪v, w⟫_ℝ - t * ⟪v, p⟫_ℝ := fun t ht ↦ by
        have := step1 (w - t • p) (by
          rw [inner_sub_left, hw, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq]
          nlinarith [ht.1])
        rw [inner_sub_right, inner_smul_right] at this
        linarith
      simpa using nonneg_of_forall_Ioo (q := fun t ↦ ⟪v, w⟫_ℝ - t * ⟪v, p⟫_ℝ)
        (Continuous.continuousWithinAt (by fun_prop)) one_pos key
    intro w hw
    have h1 := half w hw
    have h2 := half (-w) (by rw [inner_neg_left, hw, neg_zero])
    rw [inner_neg_right] at h2
    linarith
  -- Step 3: the multiplier
  set lam := -⟪v, p⟫_ℝ / ‖p‖ ^ 2
  have hlam : 0 ≤ lam := by
    have := step1 (-p) (by rw [inner_neg_left, real_inner_self_eq_norm_sq]; linarith)
    rw [inner_neg_right] at this
    exact div_nonneg (by linarith) hpos2.le
  have hu : v + lam • p = 0 := by
    set u := v + lam • p
    have hup : ⟪u, p⟫_ℝ = 0 := by
      simp only [u, lam, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      field_simp
      ring
    have hvu : ⟪v, u⟫_ℝ = 0 := step2 u hup
    have : ⟪u, u⟫_ℝ = 0 := by
      conv_lhs => rw [show u = v + lam • p from rfl]
      rw [inner_add_left, inner_smul_left, hvu, real_inner_comm, hup]
      simp
    exact inner_self_eq_zero.1 this
  have h48a : B p + lam • p = -g := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← hu]
    simp only [v]
    abel
  refine ⟨lam, hlam, h48a, by rw [heq, sub_self, mul_zero], ?_⟩
  -- Step 4: positive semidefiniteness of `B + λ I`, first for `⟪p, w⟫ ≠ 0` by comparing with
  -- the second point `p + t w` of the line on the sphere, then for all `w` by continuity
  have hQ : ∀ w, ⟪p, w⟫_ℝ ≠ 0 → 0 ≤ ⟪B w, w⟫_ℝ + lam * ‖w‖ ^ 2 := fun w hw ↦ by
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    set t := -2 * ⟪p, w⟫_ℝ / ‖w‖ ^ 2
    have ht : t ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hw) (by positivity)
    have hq : ‖p + t • w‖ = Δ := (norm_add_smul_inner_div_eq p w).trans heq
    have hmin := isMinOn_iff.1 hp _ (mem_closedBall_zero_iff.2 hq.le)
    have e := quadraticModel_sub_quadraticModel_of_add_smul_eq (c := c) hB h48a (p + t • w)
    rw [add_sub_cancel_left, hq, heq, sub_self, mul_zero, zero_div, add_zero] at e
    simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at e
    have h3 : 0 ≤ t ^ 2 * (⟪B w, w⟫_ℝ + lam * ‖w‖ ^ 2) := by nlinarith
    exact nonneg_of_mul_nonneg_right h3 (by positivity)
  exact nonneg_of_forall_inner_ne_zero (Q := fun w ↦ ⟪B w, w⟫_ℝ + lam * ‖w‖ ^ 2)
    (by fun_prop) (norm_ne_zero_iff.1 hpn) hQ

/-- **The Moré–Sorensen theorem** [NW, Theorem 4.1][NW], [MoreSorensen1983]: for symmetric `B`
and `Δ > 0`, a feasible `p` (`‖p‖ ≤ Δ`) is a global solution of the trust-region subproblem if
and only if there is `λ ≥ 0` with `B p + λ p = -g`, `λ (Δ - ‖p‖) = 0` and `B + λ I` positive
semidefinite. Any real inner product space (NW: `ℝⁿ`). -/
theorem isMinOn_quadraticModel_iff (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hΔ : 0 < Δ) (hpΔ : ‖p‖ ≤ Δ) :
    IsMinOn (quadraticModel c g B) (closedBall 0 Δ) p ↔ ∃ lam, 0 ≤ lam ∧ B p + lam • p = -g ∧
      lam * (Δ - ‖p‖) = 0 ∧ ∀ z, 0 ≤ ⟪B z, z⟫_ℝ + lam * ‖z‖ ^ 2 :=
  ⟨exists_moreSorensen_of_isMinOn hB hΔ hpΔ, fun ⟨_, hlam, h, hc, hpos⟩ ↦
    isMinOn_quadraticModel_of_moreSorensen hB hlam h hc hpos⟩

/-- NW's condition (4.8c) with Mathlib's `ContinuousLinearMap.IsPositive`: for symmetric `B`,
`B + λ I ⪰ 0` iff `⟪B z, z⟫ + λ ‖z‖² ≥ 0` for all `z`. -/
theorem isPositive_add_smul_one_iff (hB : (B : E →ₗ[ℝ] E).IsSymmetric) :
    (B + lam • (1 : E →L[ℝ] E)).IsPositive ↔ ∀ z, 0 ≤ ⟪B z, z⟫_ℝ + lam * ‖z‖ ^ 2 := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · rintro ⟨-, h⟩ z
    simpa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] using h z
  · refine fun h ↦ ⟨fun u v ↦ ?_, fun z ↦ ?_⟩
    · have := hB u v
      simp only [ContinuousLinearMap.coe_coe] at this ⊢
      simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, this]
    · simpa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] using h z

/-- **The Moré–Sorensen theorem** with (4.8c) as `(B + λ I).IsPositive`. -/
theorem isMinOn_quadraticModel_iff_isPositive (hB : (B : E →ₗ[ℝ] E).IsSymmetric) (hΔ : 0 < Δ)
    (hpΔ : ‖p‖ ≤ Δ) :
    IsMinOn (quadraticModel c g B) (closedBall 0 Δ) p ↔ ∃ lam, 0 ≤ lam ∧
      B p + lam • p = -g ∧ lam * (Δ - ‖p‖) = 0 ∧ (B + lam • (1 : E →L[ℝ] E)).IsPositive := by
  simp only [isMinOn_quadraticModel_iff hB hΔ hpΔ, isPositive_add_smul_one_iff hB]

end MoreSorensen

/-! ### Algorithm 4.1 and global convergence -/

section Run

/-- The ratio `ρ = (f (x) - f (x + p)) / (m (0) - m (p))` of actual to predicted reduction
[NW, (4.4)][NW], for the model with `c = f x`, gradient `g` and model Hessian `B`. Where the
predicted reduction is `0`, Lean's convention gives `ρ = 0` (NW leave `ρ` undefined). -/
noncomputable def reductionRatio (f : E → ℝ) (g : E) (B : E →L[ℝ] E) (x p : E) : ℝ :=
  (f x - f (x + p)) / (quadraticModel (f x) g B 0 - quadraticModel (f x) g B p)

/-- A run of the **trust-region method** [NW, Algorithm 4.1][NW] with radius bound `Δmax`
(NW's `Δ̂`) and acceptance parameter `η`: iterates `x`, steps `p`, radii `Δ`, model Hessians `B`,
`Δ 0 ∈ (0, Δmax)`; with `ρ k` the ratio (4.4), the radius is divided by `4` if `ρ k < 1/4`,
replaced by `min (2 Δ k) Δmax` if `ρ k > 3/4` and `‖p k‖ = Δ k`, and kept otherwise; the step is
taken if `ρ k > η`. The steps `p k` are arbitrary here; the convergence theorems put the
conditions (4.20) and (4.25) of [NW] on them. -/
structure IsTrustRegionRun (f : E → ℝ) (f' : E → E) (B : ℕ → E →L[ℝ] E) (Δmax η : ℝ)
    (x p : ℕ → E) (Δ : ℕ → ℝ) : Prop where
  /-- The initial radius is positive. -/
  radius_zero_pos : 0 < Δ 0
  /-- The initial radius is below the bound `Δmax`. -/
  radius_zero_lt : Δ 0 < Δmax
  /-- The radius update of Algorithm 4.1. -/
  radius_succ : ∀ k, Δ (k + 1) =
    if reductionRatio f (f' (x k)) (B k) (x k) (p k) < 1 / 4 then Δ k / 4
    else if 3 / 4 < reductionRatio f (f' (x k)) (B k) (x k) (p k) ∧ ‖p k‖ = Δ k then
      min (2 * Δ k) Δmax
    else Δ k
  /-- The step is taken iff `ρ k > η`. -/
  step_succ : ∀ k, x (k + 1) =
    if η < reductionRatio f (f' (x k)) (B k) (x k) (p k) then x k + p k else x k

/-- The bound `|f (x + p) - m (p)| ≤ (L + β) ‖p‖² / 2` for a gradient that is `L`-Lipschitz
relative to `x` on a convex set containing `x` and `x + p` and `‖B‖ ≤ β` ([NW, (4.27)][NW], with
`L / 2` in place of NW's `β₁`). -/
theorem abs_sub_quadraticModel_le [CompleteSpace E] {f : E → ℝ} {f' : E → E} {s : Set E}
    (hs : Convex ℝ s)
    (hf : ∀ y ∈ s, HasGradientAt f (f' y) y) {x p : E} (hx : x ∈ s) (hxp : x + p ∈ s) {L β : ℝ}
    (hL : ∀ y ∈ s, ‖f' y - f' x‖ ≤ L * ‖y - x‖) {B : E →L[ℝ] E} (hB : ‖B‖ ≤ β) :
    |f (x + p) - quadraticModel (f x) (f' x) B p| ≤ (L + β) / 2 * ‖p‖ ^ 2 := by
  have h1 := abs_sub_sub_inner_le_of_lipschitz hs
    (fun y hy ↦ HasGradientAt.hasGradientWithinAt (hf y hy)) hL hx hxp
  rw [add_sub_cancel_left] at h1
  have h2 := abs_inner_apply_self_le_of_norm_le hB p
  have e : f (x + p) - quadraticModel (f x) (f' x) B p =
      (f (x + p) - f x - ⟪f' x, p⟫_ℝ) - ⟪B p, p⟫_ℝ / 2 := by
    simp only [quadraticModel]
    ring
  rw [e]
  calc _ ≤ |f (x + p) - f x - ⟪f' x, p⟫_ℝ| + |⟪B p, p⟫_ℝ / 2| := abs_sub _ _
    _ ≤ L / 2 * ‖p‖ ^ 2 + β * ‖p‖ ^ 2 / 2 := by
        rw [abs_div, abs_two]
        gcongr
    _ = (L + β) / 2 * ‖p‖ ^ 2 := by ring

/-- **Ratio at least `1/2` for small radii** (the core of the proof of [NW, Theorem 4.5][NW]):
if the predicted reduction is at least `c₁ ε Δ > 0`, `‖p‖ ≤ γ Δ`, the model error is at most
`(L + β) ‖p‖² / 2` (`abs_sub_quadraticModel_le`) and `(L + β) γ² Δ ≤ c₁ ε`, then `ρ ≥ 1/2`. -/
theorem one_half_le_reductionRatio {f : E → ℝ} {g x p : E} {B : E →L[ℝ] E} {L β γ c₁ ε Δ : ℝ}
    (hc : 0 < c₁ * ε) (hΔ : 0 < Δ)
    (hdec : c₁ * ε * Δ ≤ quadraticModel (f x) g B 0 - quadraticModel (f x) g B p) (hp : ‖p‖ ≤ γ * Δ)
    (herr : |f (x + p) - quadraticModel (f x) g B p| ≤ (L + β) / 2 * ‖p‖ ^ 2) (hLβ : 0 ≤ L + β)
    (hsmall : (L + β) * γ ^ 2 * Δ ≤ c₁ * ε) : 1 / 2 ≤ reductionRatio f g B x p := by
  have hpred : 0 < quadraticModel (f x) g B 0 - quadraticModel (f x) g B p :=
    (mul_pos hc hΔ).trans_le hdec
  have hp2 : ‖p‖ ^ 2 ≤ γ ^ 2 * Δ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hp 2
  have herr' : (L + β) / 2 * ‖p‖ ^ 2 ≤ c₁ * ε * Δ / 2 := by
    calc (L + β) / 2 * ‖p‖ ^ 2 ≤ (L + β) / 2 * (γ ^ 2 * Δ ^ 2) := by gcongr
      _ = (L + β) * γ ^ 2 * Δ * Δ / 2 := by ring
      _ ≤ c₁ * ε * Δ / 2 := by gcongr
  rw [reductionRatio, le_div_iff₀ hpred]
  have := (abs_le.1 (herr.trans herr')).2
  rw [quadraticModel_zero] at hdec ⊢
  linarith

namespace IsTrustRegionRun

variable {f : E → ℝ} {f' : E → E} {B : ℕ → E →L[ℝ] E} {Δmax η : ℝ} {x p : ℕ → E}
  {Δ : ℕ → ℝ}

/-- The radii stay in `(0, Δmax]`. -/
theorem radius_pos_and_le (h : IsTrustRegionRun f f' B Δmax η x p Δ) (k : ℕ) :
    0 < Δ k ∧ Δ k ≤ Δmax := by
  induction k with
  | zero => exact ⟨h.radius_zero_pos, h.radius_zero_lt.le⟩
  | succ k ih =>
    have hmax : 0 < Δmax := ih.1.trans_le ih.2
    rw [h.radius_succ k]
    split_ifs
    · exact ⟨by linarith [ih.1], by linarith [ih.1, ih.2]⟩
    · exact ⟨lt_min (by linarith [ih.1]) hmax, min_le_right _ _⟩
    · exact ih

/-- The radii are positive. -/
theorem radius_pos (h : IsTrustRegionRun f f' B Δmax η x p Δ) (k : ℕ) : 0 < Δ k :=
  (h.radius_pos_and_le k).1

/-- The radius is not reduced unless `ρ k < 1/4`. -/
theorem le_radius_succ (h : IsTrustRegionRun f f' B Δmax η x p Δ) {k : ℕ}
    (hk : ¬ reductionRatio f (f' (x k)) (B k) (x k) (p k) < 1 / 4) : Δ k ≤ Δ (k + 1) := by
  have := h.radius_pos_and_le k
  rw [h.radius_succ k]
  simp only [hk, ite_false]
  split_ifs
  · exact le_min (by linarith) this.2
  · exact le_rfl

/-- The radius is reduced at most by the factor `4`. -/
theorem radius_div_four_le (h : IsTrustRegionRun f f' B Δmax η x p Δ) (k : ℕ) :
    Δ k / 4 ≤ Δ (k + 1) := by
  by_cases hk : reductionRatio f (f' (x k)) (B k) (x k) (p k) < 1 / 4
  · rw [h.radius_succ k]; simp only [hk, ite_true, le_refl]
  · linarith [h.le_radius_succ hk, h.radius_pos k]

/-- An accepted step with nonnegative predicted reduction has positive predicted reduction and
actual reduction above `η` times it. -/
theorem accepted (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 ≤ η) {k : ℕ}
    (hpred : 0 ≤ quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hk : η < reductionRatio f (f' (x k)) (B k) (x k) (p k)) :
    0 < quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k) ∧
      x (k + 1) = x k + p k ∧ η * (quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k)) ≤ f (x k) - f (x (k + 1)) := by
  have hx : x (k + 1) = x k + p k := by rw [h.step_succ k]; simp [hk]
  set a := f (x k) - f (x k + p k)
  set b := quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
      quadraticModel (f (x k)) (f' (x k)) (B k) (p k)
  have hρ : reductionRatio f (f' (x k)) (B k) (x k) (p k) = a / b := rfl
  have hb : 0 < b := by
    refine hpred.lt_of_ne fun h0 ↦ ?_
    rw [hρ, ← h0, div_zero] at hk
    linarith
  refine ⟨hb, hx, ?_⟩
  rw [hx]
  have : η < a / b := hρ ▸ hk
  rw [lt_div_iff₀ hb] at this
  linarith

/-- The values decrease along a run if every predicted reduction is nonnegative and `η ≥ 0`. -/
theorem apply_succ_le (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 ≤ η)
    (hpred : ∀ k, 0 ≤ quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
      quadraticModel (f (x k)) (f' (x k)) (B k) (p k)) (k : ℕ) : f (x (k + 1)) ≤ f (x k) := by
  by_cases hk : η < reductionRatio f (f' (x k)) (B k) (x k) (p k)
  · have := h.accepted hη (hpred k) hk
    nlinarith [this.1]
  · rw [h.step_succ k]; simp [hk]

/-- The step bound used in the proof of [NW, Theorem 4.6][NW]: at an iterate with `‖∇f‖ ≥ ε`,
`f (x k) - f (x (k + 1)) ≥ η c₁ ε min (‖x (k + 1) - x k‖ / γ, ε / β)`. -/
theorem le_apply_sub_apply_succ (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 ≤ η)
    {β c₁ γ ε : ℝ}
    (hβ : 0 < β) (hc₁ : 0 < c₁) (hγ : 0 < γ) (hε : 0 < ε) {k : ℕ}
    (hdec : c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 - quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ‖p k‖ ≤ γ * Δ k) (hgk : ε ≤ ‖f' (x k)‖) :
    η * c₁ * ε * min (‖x (k + 1) - x k‖ / γ) (ε / β) ≤ f (x k) - f (x (k + 1)) := by
  have hΔ := h.radius_pos k
  have hmin : c₁ * ε * min (Δ k) (ε / β) ≤ c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) := by
    gcongr
  have hpred0 : 0 ≤ c₁ * ε * min (Δ k) (ε / β) := by positivity
  by_cases hk : η < reductionRatio f (f' (x k)) (B k) (x k) (p k)
  · obtain ⟨-, hx, hacc⟩ := h.accepted hη (hpred0.trans (hmin.trans hdec)) hk
    rw [hx] at hacc ⊢
    rw [add_sub_cancel_left]
    have h1 : min (‖p k‖ / γ) (ε / β) ≤ min (Δ k) (ε / β) := by
      gcongr
      rwa [div_le_iff₀ hγ, mul_comm]
    calc η * c₁ * ε * min (‖p k‖ / γ) (ε / β) ≤ η * (c₁ * ε * min (Δ k) (ε / β)) := by
          rw [← mul_assoc, ← mul_assoc]; gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hmin.trans hdec) hη).trans hacc
  · rw [h.step_succ k]
    simp only [hk, ite_false, sub_self, norm_zero, zero_div]
    rw [min_eq_left (by positivity), mul_zero]

/-- The values decrease along a run: `k ↦ f (x k)` is antitone. -/
theorem antitone_apply (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 ≤ η)
    (hpred : ∀ k, 0 ≤ quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
      quadraticModel (f (x k)) (f' (x k)) (B k) (p k)) : Antitone fun k ↦ f (x k) :=
  antitone_nat_of_succ_le (h.apply_succ_le hη hpred)

/-- `min (a + b) c ≤ min a c + min b c` for `a, b, c ≥ 0`. -/
private theorem min_add_le_min_add_min {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min (a + b) c ≤ min a c + min b c := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    linarith [min_le_left (a + b) c, min_le_right (a + b) c]

section Convergence

variable [CompleteSpace E] {β c₁ γ L R₀ : ℝ}

/-- The common facts of the convergence proofs: nonnegative predicted reductions, decreasing
values, iterates in the level set, values bounded below and convergent, and the model error bound
of `abs_sub_quadraticModel_le` for steps shorter than `R₀`. -/
private theorem basic (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 ≤ η) (hβ : 0 < β)
    (hB : ∀ k, ‖B k‖ ≤ β) (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) (hR₀ : 0 < R₀)
    (hf : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, HasGradientAt f (f' y) y)
    (hL : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, ∀ z ∈ thickening R₀ {y | f y ≤ f (x 0)},
      ‖f' y - f' z‖ ≤ L * ‖y - z‖) (hc₁ : 0 < c₁)
    (hdec : ∀ k, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
          quadraticModel (f (x k)) (f' (x k)) (B k) (p k)) :
    (∀ k, 0 ≤ quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k)) ∧
    (∀ k, x k ∈ {y | f y ≤ f (x 0)}) ∧ BddBelow (range fun k ↦ f (x k)) ∧
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (⨅ k, f (x k))) ∧
    (∀ k, ‖p k‖ < R₀ → |f (x k + p k) - quadraticModel (f (x k)) (f' (x k)) (B k) (p k)| ≤
      (max L 1 + β) / 2 * ‖p k‖ ^ 2) := by
  have hpred : ∀ k, 0 ≤ quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
      quadraticModel (f (x k)) (f' (x k)) (B k) (p k) := fun k ↦
    (mul_nonneg (mul_nonneg hc₁.le (norm_nonneg _))
      (le_min (h.radius_pos k).le (div_nonneg (norm_nonneg _) hβ.le))).trans (hdec k)
  have hanti := h.antitone_apply hη hpred
  have hS : ∀ k, x k ∈ {y | f y ≤ f (x 0)} := fun k ↦ hanti (Nat.zero_le k)
  have hbdd' : BddBelow (range fun k ↦ f (x k)) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨m, by rintro _ ⟨k, rfl⟩; exact hm ⟨x k, hS k, rfl⟩⟩
  refine ⟨hpred, hS, hbdd', tendsto_atTop_ciInf hanti hbdd', fun k hk ↦ ?_⟩
  have hball : ball (x k) R₀ ⊆ thickening R₀ {y | f y ≤ f (x 0)} := fun y hy ↦
    mem_thickening_iff.2 ⟨x k, hS k, hy⟩
  have hxk := hball (mem_ball_self hR₀)
  exact abs_sub_quadraticModel_le (convex_ball _ _) (fun y hy ↦ hf y (hball hy)) (mem_ball_self hR₀)
    (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left])
    (fun y hy ↦ (hL y (hball hy) (x k) hxk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (hB k)

/-- The core of [NW, Theorem 4.5][NW]: the gradients do not stay above any `ε > 0`, for
`0 ≤ η < 1/4`. -/
theorem not_eventually_le_norm (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 ≤ η)
    (hη' : η < 1 / 4) (hβ : 0 < β) (hB : ∀ k, ‖B k‖ ≤ β)
    (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) (hR₀ : 0 < R₀)
    (hf : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, HasGradientAt f (f' y) y)
    (hL : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, ∀ z ∈ thickening R₀ {y | f y ≤ f (x 0)},
      ‖f' y - f' z‖ ≤ L * ‖y - z‖) (hc₁ : 0 < c₁)
    (hdec : ∀ k, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 - quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ k, ‖p k‖ ≤ γ * Δ k) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ᶠ k in atTop, ε ≤ ‖f' (x k)‖ := by
  intro hev
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  obtain ⟨hpred, -, -, hlim, herr⟩ := h.basic hη hβ hB hbdd hR₀ hf hL hc₁ hdec
  have hdiff : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
  set γ' := max γ 1
  set L' := max L 1
  have hγ' : 0 < γ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hL'β : 0 < L' + β := add_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hβ
  have hp' : ∀ k, ‖p k‖ ≤ γ' * Δ k := fun k ↦
    (hp k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.radius_pos k).le)
  -- the threshold `Δ̄` of (4.31)
  set D := min (ε / β) (min (c₁ * ε / ((L' + β) * γ' ^ 2)) (R₀ / (2 * γ')))
  have hD : 0 < D := lt_min (div_pos hε hβ) (lt_min (by positivity) (by positivity))
  have hvs : ∀ k ≥ K, Δ k ≤ D → 1 / 2 ≤ reductionRatio f (f' (x k)) (B k) (x k) (p k) := by
    intro k hk hΔD
    have hΔ := h.radius_pos k
    have hmin : min (Δ k) (‖f' (x k)‖ / β) = Δ k :=
      min_eq_left (hΔD.trans ((min_le_left _ _).trans
        (div_le_div_of_nonneg_right (hK k hk) hβ.le)))
    have hdec' : c₁ * ε * Δ k ≤
        quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
            quadraticModel (f (x k)) (f' (x k)) (B k) (p k) := by
      refine le_trans ?_ (hdec k)
      rw [hmin]
      gcongr
      exact hK k hk
    have hΔR : Δ k ≤ R₀ / (2 * γ') := hΔD.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpR : ‖p k‖ < R₀ := by
      refine (hp' k).trans_lt ?_
      rw [le_div_iff₀ (by positivity)] at hΔR
      nlinarith
    have hsmall : (L' + β) * γ' ^ 2 * Δ k ≤ c₁ * ε := by
      have : Δ k ≤ c₁ * ε / ((L' + β) * γ' ^ 2) :=
        hΔD.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    exact one_half_le_reductionRatio (mul_pos hc₁ hε) hΔ hdec' (hp' k) (herr k hpR) hL'β.le hsmall
  -- the radii stay bounded below (4.32)
  set δ := min (Δ K) (D / 4)
  have hlow : ∀ k ≥ K, δ ≤ Δ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact min_le_left _ _
    | succ k hk ih =>
      by_cases hΔD : Δ k ≤ D
      · exact ih.trans (h.le_radius_succ (by linarith [hvs k hk hΔD]))
      · exact (min_le_right _ _).trans (by linarith [h.radius_div_four_le k, not_le.1 hΔD])
  have hδ : 0 < δ := lt_min (h.radius_pos K) (by positivity)
  -- eventually every step is unsuccessful
  set θ := c₁ * ε * min δ (ε / β) / 4 with hθ_def
  have hθ : 0 < θ := by have := lt_min hδ (div_pos hε hβ); positivity
  have hunsucc : ∀ᶠ k in atTop, reductionRatio f (f' (x k)) (B k) (x k) (p k) < 1 / 4 := by
    filter_upwards [hdiff.eventually_lt_const hθ, eventually_ge_atTop K] with k hk hkK
    by_contra hρ
    push Not at hρ
    obtain ⟨hpos, hx, -⟩ := h.accepted hη (hpred k) (by linarith)
    set pred := quadraticModel (f (x k)) (f' (x k)) (B k) 0 -
        quadraticModel (f (x k)) (f' (x k)) (B k) (p k)
    have hared :
        f (x k) - f (x (k + 1)) = reductionRatio f (f' (x k)) (B k) (x k) (p k) * pred := by
      rw [hx, reductionRatio, div_mul_cancel₀ _ hpos.ne']
    have h1 : c₁ * ε * min δ (ε / β) ≤ pred := by
      refine le_trans ?_ (hdec k)
      gcongr
      · exact hK k hkK
      · exact hlow k hkK
      · exact hK k hkK
    have h2 : pred / 4 ≤ f (x k) - f (x (k + 1)) := by rw [hared]; nlinarith
    linarith [hθ_def]
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hunsucc
  have hgeo : ∀ n, Δ (K₁ + n) = Δ K₁ * (1 / 4) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, h.radius_succ]
      simp only [hK₁ (K₁ + n) (Nat.le_add_right _ _), ite_true, ih, pow_succ]
      ring
  have ht : Tendsto (fun n ↦ Δ K₁ * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul (Δ K₁)
  obtain ⟨n, hn⟩ := ((ht.eventually_lt_const hδ).and (eventually_ge_atTop K)).exists
  have := hlow (K₁ + n) (by omega)
  rw [hgeo] at this
  linarith [hn.1]

/-- **Global convergence of the trust-region method, `η = 0`** [NW, Theorem 4.5][NW]:
`liminf ‖∇f (x k)‖ = 0`, in the form `∃ᶠ k, ‖∇f (x k)‖ < ε` for every `ε > 0`. Hypotheses as in
NW: `‖B k‖ ≤ β`, `f` bounded below on the level set `S = {f ≤ f (x 0)}`, a gradient that is
`L`-Lipschitz on the neighbourhood `S (R₀)`, and steps with the decrease (4.20) and
`‖p k‖ ≤ γ Δ k` (4.25). Any real Hilbert space (NW: `ℝⁿ`); (4.20) is used with the bound `β` in
place of `‖B k‖` (implied by it), and the theorem holds for every `0 ≤ η < 1/4`. -/
theorem frequently_norm_lt (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 ≤ η)
    (hη' : η < 1 / 4) (hβ : 0 < β) (hB : ∀ k, ‖B k‖ ≤ β)
    (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) (hR₀ : 0 < R₀)
    (hf : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, HasGradientAt f (f' y) y)
    (hL : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, ∀ z ∈ thickening R₀ {y | f y ≤ f (x 0)},
      ‖f' y - f' z‖ ≤ L * ‖y - z‖) (hc₁ : 0 < c₁)
    (hdec : ∀ k, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 - quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ k, ‖p k‖ ≤ γ * Δ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖f' (x k)‖ < ε := by
  simp only [Filter.Frequently, not_lt]
  exact h.not_eventually_le_norm hη hη' hβ hB hbdd hR₀ hf hL hc₁ hdec hp hε

/-- **Global convergence of the trust-region method, `η > 0`** [NW, Theorem 4.6][NW]:
`∇f (x k) → 0`, under the hypotheses of `ConvexAnalysis.IsTrustRegionRun.frequently_norm_lt` and
`0 < η < 1/4`. Any real Hilbert space (NW: `ℝⁿ`). The proof follows NW's, after
[Shultz, Schnabel and Byrd][ShultzSchnabelByrd1985], with `R / γ` in place of NW's `R` in (4.34):
the steps satisfy only `‖p k‖ ≤ γ Δ k`. -/
theorem tendsto_gradient (h : IsTrustRegionRun f f' B Δmax η x p Δ) (hη : 0 < η)
    (hη' : η < 1 / 4) (hβ : 0 < β) (hB : ∀ k, ‖B k‖ ≤ β)
    (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) (hR₀ : 0 < R₀)
    (hf : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, HasGradientAt f (f' y) y)
    (hL : ∀ y ∈ thickening R₀ {y | f y ≤ f (x 0)}, ∀ z ∈ thickening R₀ {y | f y ≤ f (x 0)},
      ‖f' y - f' z‖ ≤ L * ‖y - z‖) (hc₁ : 0 < c₁)
    (hdec : ∀ k, c₁ * ‖f' (x k)‖ * min (Δ k) (‖f' (x k)‖ / β) ≤
      quadraticModel (f (x k)) (f' (x k)) (B k) 0 - quadraticModel (f (x k)) (f' (x k)) (B k) (p k))
    (hp : ∀ k, ‖p k‖ ≤ γ * Δ k) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 0) := by
  obtain ⟨-, hS, hbdd', hlim, -⟩ := h.basic hη.le hβ hB hbdd hR₀ hf hL hc₁ hdec
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  set e := ε / 2 with he_def
  have he : 0 < e := by positivity
  set γ' := max γ 1
  set L' := max L 1
  have hγ' : 0 < γ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hL' : 0 < L' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hp' : ∀ k, ‖p k‖ ≤ γ' * Δ k := fun k ↦
    (hp k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.radius_pos k).le)
  set R := min (e / L') (R₀ / 2)
  have hR : 0 < R := lt_min (div_pos he hL') (by positivity)
  set C := η * c₁ * e * min (R / γ') (e / β)
  have hC : 0 < C := by have := lt_min (div_pos hR hγ') (div_pos he hβ); positivity
  set fs := ⨅ k, f (x k)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const (lt_add_of_pos_right fs hC))
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_norm]
  by_contra hgm
  push Not at hgm
  -- near `x m` the gradient stays above `e`
  have hball : ∀ y ∈ closedBall (x m) R, e ≤ ‖f' y‖ := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have hyS : y ∈ thickening R₀ {y | f y ≤ f (x 0)} :=
      mem_thickening_iff.2 ⟨x m, hS m, by
        rw [dist_eq_norm]; linarith [min_le_right (e / L') (R₀ / 2)]⟩
    have hxS : x m ∈ thickening R₀ {y | f y ≤ f (x 0)} :=
      mem_thickening_iff.2 ⟨x m, hS m, by rw [dist_self]; exact hR₀⟩
    have h1 : ‖f' (x m) - f' y‖ ≤ e := by
      calc ‖f' (x m) - f' y‖ ≤ L * ‖x m - y‖ := hL _ hxS _ hyS
        _ ≤ L' * ‖x m - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ L' * (e / L') := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (hy.trans (min_le_left _ _)) hL'.le
        _ = e := by field_simp
    have := norm_sub_norm_le (f' (x m)) (f' y)
    linarith [he_def]
  -- the iterates leave the ball
  have hexit : ∃ n, m ≤ n ∧ x n ∉ closedBall (x m) R := by
    by_contra hall
    push Not at hall
    exact h.not_eventually_le_norm hη.le hη' hβ hB hbdd hR₀ hf hL hc₁ hdec hp he
      (eventually_atTop.2 ⟨m, fun n hn ↦ hball _ (hall n hn)⟩)
  classical
  set n₀ := Nat.find hexit
  obtain ⟨hmn₀, hn₀⟩ := Nat.find_spec hexit
  have hin : ∀ j, m ≤ j → j < n₀ → x j ∈ closedBall (x m) R := fun j hj hjn ↦ by
    by_contra hx
    exact Nat.find_min hexit hjn ⟨hj, hx⟩
  -- the decrease along the way out
  have hsum : ∀ j, m ≤ j → j ≤ n₀ →
      η * c₁ * e * min (‖x j - x m‖ / γ') (e / β) ≤ f (x m) - f (x j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp [min_eq_left (div_pos he hβ).le]
    | succ j hj ih =>
      intro hjn
      have hstep := h.le_apply_sub_apply_succ hη.le hβ hc₁ hγ' he (hdec j) (hp' j)
        (hball _ (hin j hj (by omega)))
      have h1 : min (‖x (j + 1) - x m‖ / γ') (e / β) ≤
          min (‖x j - x m‖ / γ') (e / β) + min (‖x (j + 1) - x j‖ / γ') (e / β) := by
        refine le_trans ?_ (min_add_le_min_add_min (by positivity) (by positivity)
          (div_pos he hβ).le)
        gcongr
        rw [← add_div]
        gcongr
        exact (norm_sub_le_norm_sub_add_norm_sub _ (x j) _).trans (le_of_eq (add_comm _ _))
      have h2 : 0 ≤ η * c₁ * e := by positivity
      have := ih (by omega)
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hfin := hsum n₀ hmn₀ le_rfl
  have hR' : R < ‖x n₀ - x m‖ := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hn₀
    exact hn₀
  have h3 : C ≤ f (x m) - f (x n₀) := by
    refine le_trans ?_ hfin
    simp only [C]
    gcongr
  have h4 : fs ≤ f (x n₀) := ciInf_le hbdd' n₀
  linarith [hN m hm]

end Convergence

end IsTrustRegionRun

/-- **Existence of trust-region runs** from every starting point and every `Δ₀ ∈ (0, Δmax)`: for
model Hessians `H y` that depend on the iterate and any step rule `P y Δ p` that has a step `p` for
all `y` and `Δ > 0`. -/
theorem exists_isTrustRegionRun (f : E → ℝ) (f' : E → E) (H : E → E →L[ℝ] E) (η : ℝ)
    {P : E → ℝ → E → Prop} (hP : ∀ y, ∀ Δ > 0, ∃ p, P y Δ p) (x₀ : E) {Δ₀ Δmax : ℝ}
    (hΔ₀ : 0 < Δ₀) (hΔmax : Δ₀ < Δmax) :
    ∃ (x p : ℕ → E) (Δ : ℕ → ℝ), x 0 = x₀ ∧ Δ 0 = Δ₀ ∧
      IsTrustRegionRun f f' (fun k ↦ H (x k)) Δmax η x p Δ ∧ ∀ k, P (x k) (Δ k) (p k) := by
  classical
  have hP' : ∀ y Δ, ∃ p, 0 < Δ → P y Δ p := fun y Δ ↦ by
    by_cases hΔ : 0 < Δ
    · obtain ⟨p, hp⟩ := hP y Δ hΔ
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨0, fun h ↦ absurd h hΔ⟩
  choose S hS using hP'
  let ρ : E × ℝ → ℝ := fun s ↦ reductionRatio f (f' s.1) (H s.1) s.1 (S s.1 s.2)
  let st : ℕ → E × ℝ := fun k ↦ Nat.rec (x₀, Δ₀) (fun _ s ↦
    (if η < ρ s then s.1 + S s.1 s.2 else s.1,
      if ρ s < 1 / 4 then s.2 / 4
      else if 3 / 4 < ρ s ∧ ‖S s.1 s.2‖ = s.2 then min (2 * s.2) Δmax else s.2)) k
  have hrun : IsTrustRegionRun f f' (fun k ↦ H (st k).1) Δmax η (fun k ↦ (st k).1)
      (fun k ↦ S (st k).1 (st k).2) fun k ↦ (st k).2 :=
    ⟨hΔ₀, hΔmax, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨_, _, _, rfl, rfl, hrun, fun k ↦ hS _ _ (hrun.radius_pos k)⟩

end Run

end ConvexAnalysis
