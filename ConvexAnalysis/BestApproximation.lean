/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Fejer
public import ConvexAnalysis.Prox
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.PSeries

/-!
# Best approximation algorithms

The projection `P_{C ∩ D} x₀` is the best approximation to `x₀` from the intersection of two closed
convex sets. This file proves the convergence of the classical projection algorithms that use only
the projections onto the single sets: the alternating projections converge weakly to some point of
`C ∩ D`, in norm for closed subspaces, where the limit is `P_{C ∩ D} x₀` (von Neumann); Dykstra's
algorithm and Haugazeau's algorithm converge in norm to `P_{C ∩ D} x₀` for all closed convex sets,
and Haugazeau's algorithm more generally to the projection onto the common fixed points of firmly
quasinonexpansive maps.

## Main definitions

* `ConvexAnalysis.haugazeauHalfSpace x y`: the half-space `H(x, y) = {z | ⟪z - y, x - y⟫ ≤ 0}`.
* `ConvexAnalysis.haugazeauQ x y z`: Haugazeau's point `Q(x, y, z)`, the explicit formula for the
  projection of `x` onto `H(x, y) ∩ H(y, z)` [BC, Definition 29.24][BC].
* `ConvexAnalysis.IsFirmlyQuasiNonexpansive T`: `‖T x - y‖² + ‖T x - x‖² ≤ ‖x - y‖²` for all `x`
  and all fixed points `y` [BC, Definition 4.1][BC].

## Main statements

* `ConvexAnalysis.Convex.prox_convexIndicator_eq_iff`: the **projection theorem**,
  `P_C x = p ↔ p ∈ C ∧ ∀ y ∈ C, ⟪y - p, x - p⟫ ≤ 0` [BC, Theorem 3.16][BC], with
  `ConvexAnalysis.prox_convexIndicator_eq_of_inner_le` (no convexity or completeness needed for
  `←`).
* `ConvexAnalysis.IsFirmlyQuasiNonexpansive.fixedPoints_eq_iInter`: the fixed points of a firmly
  quasinonexpansive map are `⋂ x, H(x, T x)`, so they form a closed convex set.
* `ConvexAnalysis.prox_convexIndicator_inter_haugazeauHalfSpace`: **Haugazeau's formula**
  `P_{H(x, y) ∩ H(y, z)} x = Q(x, y, z)` whenever the intersection is nonempty, and
  `ConvexAnalysis.inter_haugazeauHalfSpace_nonempty_iff` [BC, Corollary 29.25][BC].
* `ConvexAnalysis.tendsto_prox_convexIndicator_of_norm_sub_le`: if `‖x k - z‖ ≤ ‖P_C z - z‖` and the
  weak cluster points of `x` lie in `C`, then `x → P_C z` [BC, Proposition 4.21][BC]; the
  underlying criterion is `ConvexAnalysis.tendsto_of_norm_sub_sq_le_inner_add`.
* `ConvexAnalysis.haugazeau_tendsto`: **Haugazeau's algorithm**
  `x (n + 1) = Q(x₀, x n, T_{s n} (x n))` for firmly quasinonexpansive `T i` with demiclosed
  `id - T i` and a quasi-periodic control converges in norm to the projection of `x₀` onto the
  common fixed points [BC, Theorem 30.8][BC]; for firmly nonexpansive maps
  `ConvexAnalysis.haugazeau_tendsto_of_isFirmlyNonexpansive` [BC, Corollary 30.10][BC] and
  `ConvexAnalysis.IsFirmlyNonexpansive.haugazeau_tendsto`, for projections onto
  `C 0, …, C (m - 1)` used cyclically `ConvexAnalysis.haugazeau_prox_convexIndicator_tendsto`
  [BC, Corollary 30.15][BC].
* `ConvexAnalysis.alternatingProjections_exists_tendsto_toWeakSpace`: the **alternating
  projections** `x (k + 1) = P_C (P_D (x k))` converge weakly to a point of `C ∩ D`
  [BC, Corollary 5.26][BC], in norm in finite dimension
  (`ConvexAnalysis.alternatingProjections_exists_tendsto`).
* `ConvexAnalysis.picard_exists_tendsto_of_odd`: the Picard iteration of an odd nonexpansive map
  with `x (k + 1) - x k → 0` converges in norm to a fixed point [BC, Theorem 5.14][BC].
* `ConvexAnalysis.vonNeumann_tendsto`: **von Neumann's theorem**, for closed subspaces `U`, `V` the
  iterates of `P_U P_V` converge in norm to `P_{U ∩ V} x₀` [BC, Corollary 5.30][BC]; also for the
  powers of `P_U ∘L P_V` (`ConvexAnalysis.vonNeumann_tendsto_pow`) and with projections written as
  `prox` (`ConvexAnalysis.vonNeumann_tendsto_prox`).
* `ConvexAnalysis.dykstra_tendsto`: **Dykstra's algorithm** for two closed convex sets converges in
  norm to `P_{C ∩ D} x₀` [BC, Theorem 30.7][BC]; the sequence lemma it needs is
  `ConvexAnalysis.frequently_mul_sum_lt_of_summable_sq` [BC, Lemma 30.6][BC].

## Implementation notes

Projections onto closed convex sets are `prox (convexIndicator C)`, as everywhere in the library;
for closed subspaces von Neumann's theorem is stated with Mathlib's `Submodule.starProjection`, and
`ConvexAnalysis.prox_convexIndicator_submodule` translates. Mathlib has no metric projection onto
convex sets and none of these algorithms, and no open Mathlib pull request adds them (searched on
2026-12-01); neither do optlib and ReasBook.

`ConvexAnalysis.haugazeauQ` is defined by the explicit formula of [BC]. That it is the projection is
proved by checking the Karush–Kuhn–Tucker conditions for the two half-spaces in each of the three
cases, instead of going through the projection onto a polyhedron [BC, Proposition 29.23][BC]; the
formula also covers `x = y` and `y = z`, where one of the half-spaces is the whole space.

In Haugazeau's theorem the demiclosedness of `id - T i` at `0` is a hypothesis in sequential form,
and the control `s` takes every index in every window `[n, n + m)`, which is (30.50) of [BC]; the
index type need not be finite. Dykstra's algorithm is proved for two sets, as an iteration of four
sequences `x`, `y`, `p`, `q`; [BC] treats `m` sets with one sequence. The proof of [BC] is
shortened: along a subsequence on which the error term tends to `0`, strong convergence to the
projection follows from `ConvexAnalysis.tendsto_of_norm_sub_sq_le_inner_add` without first
identifying the weak limit, and convergence of the whole sequence from the monotonicity of the
energy.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 4, 5, 29 and 30.
* [J. von Neumann, *On rings of operators. Reduction theory*][vonNeumann1949], Ann. of Math. 50
  (1949), 401–485.
* [R. L. Dykstra, *An algorithm for restricted least squares regression*][Dykstra1983], J. Amer.
  Statist. Assoc. 78 (1983), 837–842.
* [J. P. Boyle, R. L. Dykstra, *A method for finding projections onto the intersection of convex
  sets in Hilbert spaces*][BoyleDykstra1986], Lecture Notes in Statistics 37, Springer, 1986,
  28–47.
* [Y. Haugazeau, *Sur les inéquations variationnelles et la minimisation de fonctionnelles
  convexes*][Haugazeau1968], thèse, Université de Paris, 1968.

## Tags

best approximation, projection, alternating projections, von Neumann's theorem, Dykstra's algorithm,
Haugazeau's algorithm, firmly quasinonexpansive map, strong convergence
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Projections onto closed convex sets -/

section Projection

variable {C : Set H} {x p : H}

/-- A point `p ∈ C` with `⟪y - p, x - p⟫ ≤ 0` for all `y ∈ C` is the projection of `x` onto `C`,
for every set `C` and without completeness (the easy half of [BC, Theorem 3.16][BC]). -/
theorem prox_convexIndicator_eq_of_inner_le (hp : p ∈ C) (h : ∀ y ∈ C, ⟪y - p, x - p⟫_ℝ ≤ 0) :
    prox (convexIndicator C) x = p := by
  refine HasSubgradientAt.prox_eq ?_
  rw [← mem_subdifferential, subdifferential_convexIndicator, mem_normalCone]
  exact ⟨hp, h⟩

variable [CompleteSpace H]

/-- The **projection theorem** [BC, Theorem 3.16][BC]: for a nonempty closed convex `C`,
`P_C x = p` iff `p ∈ C` and `⟪y - p, x - p⟫ ≤ 0` for all `y ∈ C`. -/
theorem Convex.prox_convexIndicator_eq_iff (hC : Convex ℝ C) (hcl : IsClosed C)
    (hne : C.Nonempty) :
    prox (convexIndicator C) x = p ↔ p ∈ C ∧ ∀ y ∈ C, ⟪y - p, x - p⟫_ℝ ≤ 0 := by
  rw [(convexFun_convexIndicator_iff.2 hC).prox_eq_iff
    (lowerSemicontinuous_convexIndicator_iff.2 hcl) (isProper_convexIndicator_iff.2 hne),
    ← mem_subdifferential, subdifferential_convexIndicator, mem_normalCone]

/-- The projection onto a nonempty closed convex set lies in the set. -/
theorem Convex.prox_convexIndicator_mem (hC : Convex ℝ C) (hcl : IsClosed C) (hne : C.Nonempty)
    (x : H) : prox (convexIndicator C) x ∈ C :=
  ((Convex.prox_convexIndicator_eq_iff hC hcl hne).1 rfl).1

/-- The variational inequality of the projection [BC, (29.1)][BC]:
`⟪y - P_C x, x - P_C x⟫ ≤ 0` for all `y ∈ C`. -/
theorem Convex.inner_sub_prox_convexIndicator_le (hC : Convex ℝ C) (hcl : IsClosed C)
    (hne : C.Nonempty) (x : H) {y : H} (hy : y ∈ C) :
    ⟪y - prox (convexIndicator C) x, x - prox (convexIndicator C) x⟫_ℝ ≤ 0 :=
  ((Convex.prox_convexIndicator_eq_iff hC hcl hne).1 rfl).2 y hy

/-- The projection is firmly quasinonexpansive: `‖P_C x - y‖² + ‖P_C x - x‖² ≤ ‖x - y‖²` for
`y ∈ C`, by the variational inequality of [BC, Theorem 3.16][BC]. -/
theorem Convex.norm_prox_convexIndicator_sub_sq_add_le (hC : Convex ℝ C) (hcl : IsClosed C)
    (hne : C.Nonempty) (x : H) {y : H} (hy : y ∈ C) :
    ‖prox (convexIndicator C) x - y‖ ^ 2 + ‖prox (convexIndicator C) x - x‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  set q := prox (convexIndicator C) x
  have h := Convex.inner_sub_prox_convexIndicator_le hC hcl hne x hy
  have e := norm_sub_sq_real (x - q) (y - q)
  rw [show x - q - (y - q) = x - y by abel, real_inner_comm] at e
  rw [norm_sub_rev q x, norm_sub_rev q y]
  linarith

/-- The projection onto a nonempty closed convex set is firmly nonexpansive
[BC, Proposition 4.16][BC]. -/
theorem Convex.isFirmlyNonexpansive_prox_convexIndicator (hC : Convex ℝ C) (hcl : IsClosed C)
    (hne : C.Nonempty) : IsFirmlyNonexpansive (prox (convexIndicator C)) :=
  (convexFun_convexIndicator_iff.2 hC).isFirmlyNonexpansive_prox
    (lowerSemicontinuous_convexIndicator_iff.2 hcl) (isProper_convexIndicator_iff.2 hne)

/-- The projection onto a nonempty closed convex set is nonexpansive. -/
theorem Convex.lipschitzWith_prox_convexIndicator (hC : Convex ℝ C) (hcl : IsClosed C)
    (hne : C.Nonempty) : LipschitzWith 1 (prox (convexIndicator C)) :=
  (convexFun_convexIndicator_iff.2 hC).lipschitzWith_prox
    (lowerSemicontinuous_convexIndicator_iff.2 hcl) (isProper_convexIndicator_iff.2 hne)

/-- The fixed points of the projection onto `C` are the points of `C` [BC, (4.19)][BC]. -/
theorem Convex.fixedPoints_prox_convexIndicator (hC : Convex ℝ C) (hcl : IsClosed C)
    (hne : C.Nonempty) : Function.fixedPoints (prox (convexIndicator C)) = C := by
  ext y
  refine ⟨fun h ↦ h.eq ▸ Convex.prox_convexIndicator_mem hC hcl hne y, fun hy ↦ ?_⟩
  exact (Convex.prox_convexIndicator_eq_iff hC hcl hne).2 ⟨hy, fun z _ ↦ by simp⟩

end Projection

/-! ### The half-spaces `H(x, y)` and firmly quasinonexpansive maps -/

section HalfSpace

/-- The half-space `H(x, y) = {z | ⟪z - y, x - y⟫ ≤ 0}` of Haugazeau's algorithm
[BC, (29.38)][BC]. Its point nearest to `x` is `y`
(`ConvexAnalysis.norm_sub_sq_add_norm_sub_sq_le_of_mem_haugazeauHalfSpace`), and it is all of `H`
if `x = y`. -/
def haugazeauHalfSpace (x y : H) : Set H := {z | ⟪z - y, x - y⟫_ℝ ≤ 0}

variable {x y z : H}

/-- Membership in `H(x, y)`. -/
@[simp]
theorem mem_haugazeauHalfSpace : z ∈ haugazeauHalfSpace x y ↔ ⟪z - y, x - y⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- `H(x, x)` is the whole space. -/
@[simp]
theorem haugazeauHalfSpace_self (x : H) : haugazeauHalfSpace x x = univ := by
  ext z
  simp

/-- `y ∈ H(x, y)`. -/
theorem mem_haugazeauHalfSpace_self (x y : H) : y ∈ haugazeauHalfSpace x y := by
  simp

/-- `H(x, y)` is closed. -/
theorem isClosed_haugazeauHalfSpace (x y : H) : IsClosed (haugazeauHalfSpace x y) :=
  isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

/-- `H(x, y)` is convex. -/
theorem convex_haugazeauHalfSpace (x y : H) : Convex ℝ (haugazeauHalfSpace x y) := by
  have e : haugazeauHalfSpace x y = {z | ⟪z, x - y⟫_ℝ ≤ ⟪y, x - y⟫_ℝ} := by
    ext z
    simp [inner_sub_left]
  rw [e]
  exact convex_halfSpace_le ⟨fun a b ↦ inner_add_left a b _, fun c a ↦ real_inner_smul_left a _ c⟩
    _

/-- `y` is the nearest point of `H(x, y)` to `x`, in the form: for `z ∈ H(x, y)`,
`‖x - y‖² + ‖z - y‖² ≤ ‖x - z‖²`. -/
theorem norm_sub_sq_add_norm_sub_sq_le_of_mem_haugazeauHalfSpace (hz : z ∈ haugazeauHalfSpace x y) :
    ‖x - y‖ ^ 2 + ‖z - y‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  rw [mem_haugazeauHalfSpace] at hz
  have e := norm_sub_sq_real (x - y) (z - y)
  rw [show x - y - (z - y) = x - z by abel, real_inner_comm] at e
  linarith

end HalfSpace

section FirmlyQuasiNonexpansive

variable {T : H → H}

/-- `T` is **firmly quasinonexpansive** [BC, Definition 4.1 (iv)][BC]:
`‖T x - y‖² + ‖T x - x‖² ≤ ‖x - y‖²` for every `x` and every fixed point `y` of `T`. -/
def IsFirmlyQuasiNonexpansive (T : H → H) : Prop :=
  ∀ x, ∀ y ∈ Function.fixedPoints T, ‖T x - y‖ ^ 2 + ‖T x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2

/-- `T` is firmly quasinonexpansive iff every fixed point lies in every half-space `H(x, T x)`,
`⟪y - T x, x - T x⟫ ≤ 0` (compare [BC, Corollary 4.25][BC]). -/
theorem isFirmlyQuasiNonexpansive_iff_subset_haugazeauHalfSpace :
    IsFirmlyQuasiNonexpansive T ↔ ∀ x, Function.fixedPoints T ⊆ haugazeauHalfSpace x (T x) := by
  have key : ∀ x y : H, ‖T x - y‖ ^ 2 + ‖T x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2 ↔
      ⟪y - T x, x - T x⟫_ℝ ≤ 0 := by
    intro x y
    have e := norm_sub_sq_real (x - T x) (y - T x)
    rw [show x - T x - (y - T x) = x - y by abel, real_inner_comm] at e
    rw [norm_sub_rev (T x) y, norm_sub_rev (T x) x]
    constructor <;> intro h <;> linarith
  exact forall_congr' fun x ↦ forall₂_congr fun y _ ↦ key x y

/-- A firmly nonexpansive map is firmly quasinonexpansive. -/
theorem IsFirmlyNonexpansive.isFirmlyQuasiNonexpansive (hT : IsFirmlyNonexpansive T) :
    IsFirmlyQuasiNonexpansive T := by
  refine isFirmlyQuasiNonexpansive_iff_subset_haugazeauHalfSpace.2 fun x y hy ↦ ?_
  have h := hT x y
  rw [hy.eq] at h
  rw [mem_haugazeauHalfSpace]
  have e : ⟪y - T x, x - T x⟫_ℝ = ‖T x - y‖ ^ 2 - ⟪T x - y, x - y⟫_ℝ := by
    rw [show y - T x = -(T x - y) by abel, show x - T x = (x - y) - (T x - y) by abel,
      inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  linarith

/-- The fixed points of a firmly quasinonexpansive map are the intersection of the half-spaces
`H(x, T x)` [BC, Corollary 4.25][BC]. -/
theorem IsFirmlyQuasiNonexpansive.fixedPoints_eq_iInter (hT : IsFirmlyQuasiNonexpansive T) :
    Function.fixedPoints T = ⋂ x, haugazeauHalfSpace x (T x) := by
  refine subset_antisymm (subset_iInter
    (isFirmlyQuasiNonexpansive_iff_subset_haugazeauHalfSpace.1 hT)) fun y hy ↦ ?_
  have h := mem_iInter.1 hy y
  rw [mem_haugazeauHalfSpace, real_inner_self_eq_norm_sq, sq_nonpos_iff, norm_eq_zero,
    sub_eq_zero] at h
  exact h.symm

/-- The fixed points of a firmly quasinonexpansive map form a closed set
[BC, Proposition 4.23 (ii)][BC]. -/
theorem IsFirmlyQuasiNonexpansive.isClosed_fixedPoints (hT : IsFirmlyQuasiNonexpansive T) :
    IsClosed (Function.fixedPoints T) :=
  hT.fixedPoints_eq_iInter ▸ isClosed_iInter fun x ↦ isClosed_haugazeauHalfSpace x (T x)

/-- The fixed points of a firmly quasinonexpansive map form a convex set
[BC, Proposition 4.23 (ii)][BC]. -/
theorem IsFirmlyQuasiNonexpansive.convex_fixedPoints (hT : IsFirmlyQuasiNonexpansive T) :
    Convex ℝ (Function.fixedPoints T) :=
  hT.fixedPoints_eq_iInter ▸ convex_iInter fun x ↦ convex_haugazeauHalfSpace x (T x)

end FirmlyQuasiNonexpansive

/-! ### Haugazeau's projection onto the intersection of two half-spaces -/

section HaugazeauQ

variable {x y z : H}

/-- **Haugazeau's point** `Q(x, y, z)` [BC, Definition 29.24][BC]: with `χ = ⟪x - y, y - z⟫`,
`μ = ‖x - y‖²`, `ν = ‖y - z‖²` and `ρ = μ ν - χ²`, it is `z` if `ρ = 0` and `χ ≥ 0`,
`x + (1 + χ / ν) (z - y)` if `ρ > 0` and `χ ν ≥ ρ`, and `y + (ν / ρ) (χ (x - y) + μ (z - y))`
otherwise. It is the projection of `x` onto `H(x, y) ∩ H(y, z)` whenever this set is nonempty
(`ConvexAnalysis.prox_convexIndicator_inter_haugazeauHalfSpace`); [BC] leaves it undefined in the
remaining case `ρ = 0`, `χ < 0`, where the set is empty. -/
noncomputable def haugazeauQ (x y z : H) : H :=
  if ‖x - y‖ ^ 2 * ‖y - z‖ ^ 2 - ⟪x - y, y - z⟫_ℝ ^ 2 = 0 ∧ 0 ≤ ⟪x - y, y - z⟫_ℝ then z
  else if 0 < ‖x - y‖ ^ 2 * ‖y - z‖ ^ 2 - ⟪x - y, y - z⟫_ℝ ^ 2 ∧
      ‖x - y‖ ^ 2 * ‖y - z‖ ^ 2 - ⟪x - y, y - z⟫_ℝ ^ 2 ≤ ⟪x - y, y - z⟫_ℝ * ‖y - z‖ ^ 2 then
    x + (1 + ⟪x - y, y - z⟫_ℝ / ‖y - z‖ ^ 2) • (z - y)
  else
    y + (‖y - z‖ ^ 2 / (‖x - y‖ ^ 2 * ‖y - z‖ ^ 2 - ⟪x - y, y - z⟫_ℝ ^ 2)) •
      (⟪x - y, y - z⟫_ℝ • (x - y) + ‖x - y‖ ^ 2 • (z - y))

/-- The Karush–Kuhn–Tucker conditions for the projection onto `H(x, y) ∩ H(y, z)`: if
`x - p = a (x - y) + b (y - z)` with `a, b ≥ 0` and complementary slackness, then `p` satisfies the
variational inequality of the projection. -/
private theorem haugazeau_kkt {p : H} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hxp : x - p = a • (x - y) + b • (y - z))
    (h1 : a * ⟪p - y, x - y⟫_ℝ = 0) (h2 : b * ⟪p - z, y - z⟫_ℝ = 0) :
    ∀ c ∈ haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z, ⟪c - p, x - p⟫_ℝ ≤ 0 := by
  rintro c ⟨hc1, hc2⟩
  rw [mem_haugazeauHalfSpace] at hc1 hc2
  have e1 : ⟪c - p, x - y⟫_ℝ = ⟪c - y, x - y⟫_ℝ - ⟪p - y, x - y⟫_ℝ := by
    rw [← inner_sub_left]
    congr 1
    abel
  have e2 : ⟪c - p, y - z⟫_ℝ = ⟪c - z, y - z⟫_ℝ - ⟪p - z, y - z⟫_ℝ := by
    rw [← inner_sub_left]
    congr 1
    abel
  rw [hxp, inner_add_right, real_inner_smul_right, real_inner_smul_right, e1, e2, mul_sub,
    mul_sub, h1, h2]
  linarith [mul_nonpos_of_nonneg_of_nonpos ha hc1, mul_nonpos_of_nonneg_of_nonpos hb hc2]

/-- Equality in the Cauchy–Schwarz inequality: `‖u‖² ‖v‖² = ⟪u, v⟫²` implies
`‖v‖² u = ⟪u, v⟫ v`. -/
private theorem smul_eq_smul_of_norm_sq_mul_eq {u v : H}
    (h : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 = 0) : ‖v‖ ^ 2 • u = ⟪u, v⟫_ℝ • v := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs]
  linear_combination ‖v‖ ^ 2 * h

/-- The Cauchy–Schwarz inequality in the form `⟪u, v⟫² ≤ ‖u‖² ‖v‖²`. -/
private theorem inner_sq_le_norm_sq_mul (u v : H) : ⟪u, v⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2

/-- If `ρ = 0` and `χ < 0`, then `H(x, y) ∩ H(y, z)` is empty ([BC, Corollary 29.25 (i)][BC]). -/
private theorem inter_haugazeauHalfSpace_eq_empty
    (hρ : ‖x - y‖ ^ 2 * ‖y - z‖ ^ 2 - ⟪x - y, y - z⟫_ℝ ^ 2 = 0) (hχ : ⟪x - y, y - z⟫_ℝ < 0) :
    haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z = ∅ := by
  have hcol := smul_eq_smul_of_norm_sq_mul_eq hρ
  have hν : 0 < ‖y - z‖ ^ 2 := by
    rcases (sq_nonneg ‖y - z‖).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hρ
      exact absurd hρ hχ.ne
  ext c
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and, mem_haugazeauHalfSpace]
  intro h1 h2
  have e1 : ‖y - z‖ ^ 2 * ⟪c - y, x - y⟫_ℝ = ⟪x - y, y - z⟫_ℝ * ⟪c - y, y - z⟫_ℝ := by
    rw [← real_inner_smul_right, hcol, real_inner_smul_right]
  have e2 : ⟪c - z, y - z⟫_ℝ = ⟪c - y, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
    rw [show c - z = (c - y) + (y - z) by abel, inner_add_left, real_inner_self_eq_norm_sq]
  have h3 : ⟪c - y, y - z⟫_ℝ < 0 := by linarith
  linarith [mul_pos_of_neg_of_neg hχ h3, mul_nonpos_of_nonneg_of_nonpos hν.le h1]

/-- Away from the case `ρ = 0`, `χ < 0`, `Q(x, y, z)` lies in `H(x, y) ∩ H(y, z)` and satisfies
the variational inequality of the projection of `x` onto it. -/
private theorem haugazeauQ_spec
    (h : ¬(‖x - y‖ ^ 2 * ‖y - z‖ ^ 2 - ⟪x - y, y - z⟫_ℝ ^ 2 = 0 ∧ ⟪x - y, y - z⟫_ℝ < 0)) :
    haugazeauQ x y z ∈ haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z ∧
      ∀ c ∈ haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z,
        ⟪c - haugazeauQ x y z, x - haugazeauQ x y z⟫_ℝ ≤ 0 := by
  have hCS := inner_sq_le_norm_sq_mul (x - y) (y - z)
  unfold haugazeauQ
  set u := x - y with hu
  set v := y - z with hv
  set χ := ⟪u, v⟫_ℝ with hχ
  set μ := ‖u‖ ^ 2 with hμ
  set ν := ‖v‖ ^ 2 with hν
  have hvu : ⟪v, u⟫_ℝ = χ := real_inner_comm _ _
  have huu : ⟪u, u⟫_ℝ = μ := real_inner_self_eq_norm_sq u
  have hvv : ⟪v, v⟫_ℝ = ν := real_inner_self_eq_norm_sq v
  have hν0 : 0 ≤ ν := sq_nonneg _
  split_ifs with hA hB
  · -- `ρ = 0` and `χ ≥ 0`: `Q = z`
    have hz1 : z ∈ haugazeauHalfSpace x y := by
      rw [mem_haugazeauHalfSpace, ← hu, show z - y = -v by rw [hv]; abel, inner_neg_left, hvu]
      linarith [hA.2]
    have hz2 : z ∈ haugazeauHalfSpace y z := mem_haugazeauHalfSpace_self y z
    refine ⟨⟨hz1, hz2⟩, ?_⟩
    rcases hν0.lt_or_eq with hpos | hzero
    · have hcol := smul_eq_smul_of_norm_sq_mul_eq hA.1
      have hu' : u = (χ / ν) • v := by
        rw [div_eq_inv_mul, mul_smul, ← hcol, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      refine haugazeau_kkt (a := 0) (b := 1 + χ / ν) le_rfl
        (by have := div_nonneg hA.2 hpos.le; linarith) ?_ (zero_mul _) (by simp)
      rw [zero_smul, zero_add, add_smul, one_smul, ← hu', hu]
      abel
    · have hyz : y = z := by
        rw [eq_comm, hν, sq_eq_zero_iff, norm_eq_zero, hv, sub_eq_zero] at hzero
        exact hzero
      refine haugazeau_kkt (a := 1) (b := 0) zero_le_one le_rfl ?_ (by simp [hyz]) (zero_mul _)
      rw [one_smul, zero_smul, add_zero, hyz]
  · -- `ρ > 0` and `χ ν ≥ ρ`: `Q = x + (1 + χ / ν) (z - y)`
    obtain ⟨hρ, hρχ⟩ := hB
    have hνpos : 0 < ν := by
      rcases hν0.lt_or_eq with hpos | hzero
      · exact hpos
      · rw [← hzero] at hρ
        nlinarith [sq_nonneg χ]
    have hχpos : 0 < χ := by
      by_contra hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hν0]
    set b := 1 + χ / ν with hb
    have hbν : b * ν = ν + χ := by
      rw [hb, add_mul, one_mul, div_mul_cancel₀ _ hνpos.ne']
    have hpy : x + b • (z - y) - y = u - b • v := by rw [hu, hv]; module
    have hpz : x + b • (z - y) - z = u + v - b • v := by rw [hu, hv]; module
    have i1 : ⟪x + b • (z - y) - y, u⟫_ℝ = (μ * ν - χ ^ 2 - χ * ν) / ν := by
      rw [hpy, inner_sub_left, real_inner_smul_left, huu, hvu, hb]
      field_simp
      ring
    have i2 : ⟪x + b • (z - y) - z, v⟫_ℝ = 0 := by
      rw [hpz, inner_sub_left, inner_add_left, real_inner_smul_left, hvv, ← hχ, hbν]
      ring
    have hm1 : x + b • (z - y) ∈ haugazeauHalfSpace x y := by
      rw [mem_haugazeauHalfSpace, ← hu, i1]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hν0
    have hm2 : x + b • (z - y) ∈ haugazeauHalfSpace y z := by
      rw [mem_haugazeauHalfSpace, ← hv, i2]
    refine ⟨⟨hm1, hm2⟩, haugazeau_kkt (a := 0) (b := b) le_rfl
      (by have := div_nonneg hχpos.le hνpos.le; linarith) ?_ (zero_mul _) (by rw [← hv, i2,
        mul_zero])⟩
    rw [zero_smul, zero_add]
    module
  · -- `ρ > 0` and `χ ν < ρ`: `Q = y + (ν / ρ) (χ (x - y) + μ (z - y))`
    have hρ : 0 < μ * ν - χ ^ 2 := by
      rcases (sub_nonneg.2 hCS).lt_or_eq with hpos | hzero
      · exact hpos
      · exact absurd ⟨hzero.symm, not_le.1 fun hle ↦ hA ⟨hzero.symm, hle⟩⟩ h
    have hρχ : χ * ν < μ * ν - χ ^ 2 := not_le.1 fun hle ↦ hB ⟨hρ, hle⟩
    set t := ν / (μ * ν - χ ^ 2) with ht
    have htρ : t * (μ * ν - χ ^ 2) = ν := div_mul_cancel₀ _ hρ.ne'
    have hpy : y + t • (χ • u + μ • (z - y)) - y = t • (χ • u - μ • v) := by rw [hv]; module
    have hpz : y + t • (χ • u + μ • (z - y)) - z = t • (χ • u - μ • v) + v := by
      rw [hv]; module
    have hxp : x - (y + t • (χ • u + μ • (z - y))) = (1 - t * χ) • u + (t * μ) • v := by
      rw [hu, hv]; module
    have i1 : ⟪y + t • (χ • u + μ • (z - y)) - y, u⟫_ℝ = 0 := by
      rw [hpy, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        huu, hvu]
      ring
    have i2 : ⟪y + t • (χ • u + μ • (z - y)) - z, v⟫_ℝ = 0 := by
      rw [hpz, inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, hvv, ← hχ]
      linear_combination -htρ
    have hm1 : y + t • (χ • u + μ • (z - y)) ∈ haugazeauHalfSpace x y := by
      rw [mem_haugazeauHalfSpace, ← hu, i1]
    have hm2 : y + t • (χ • u + μ • (z - y)) ∈ haugazeauHalfSpace y z := by
      rw [mem_haugazeauHalfSpace, ← hv, i2]
    have ha : 0 ≤ 1 - t * χ := by
      rw [ht, div_mul_eq_mul_div, sub_nonneg, div_le_one hρ]
      linarith
    refine ⟨⟨hm1, hm2⟩, haugazeau_kkt ha (mul_nonneg (div_nonneg hν0 hρ.le) (sq_nonneg _)) hxp
      (by rw [← hu, i1, mul_zero]) (by rw [← hv, i2, mul_zero])⟩

/-- `H(x, y) ∩ H(y, z)` is nonempty unless `ρ = 0` and `χ < 0`, in the notation of
`ConvexAnalysis.haugazeauQ` [BC, Corollary 29.25][BC]. -/
theorem inter_haugazeauHalfSpace_nonempty_iff :
    (haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z).Nonempty ↔
      ¬(‖x - y‖ ^ 2 * ‖y - z‖ ^ 2 - ⟪x - y, y - z⟫_ℝ ^ 2 = 0 ∧ ⟪x - y, y - z⟫_ℝ < 0) :=
  ⟨fun hne h ↦ by simp [inter_haugazeauHalfSpace_eq_empty h.1 h.2] at hne,
    fun h ↦ ⟨_, (haugazeauQ_spec h).1⟩⟩

/-- If `H(x, y) ∩ H(y, z)` is nonempty, it contains `Q(x, y, z)`. -/
theorem haugazeauQ_mem (h : (haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z).Nonempty) :
    haugazeauQ x y z ∈ haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z :=
  (haugazeauQ_spec (inter_haugazeauHalfSpace_nonempty_iff.1 h)).1

/-- **Haugazeau's formula** [BC, Corollary 29.25][BC]: if `H(x, y) ∩ H(y, z)` is nonempty,
the projection of `x` onto it is `Q(x, y, z)`. No completeness of `H` is needed. -/
theorem prox_convexIndicator_inter_haugazeauHalfSpace
    (h : (haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z).Nonempty) :
    prox (convexIndicator (haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z)) x =
      haugazeauQ x y z :=
  have hs := haugazeauQ_spec (inter_haugazeauHalfSpace_nonempty_iff.1 h)
  prox_convexIndicator_eq_of_inner_le hs.1 hs.2

/-- `H(x, y) ∩ H(y, z) ⊆ H(x, Q(x, y, z))`: the variational inequality of the projection
`Q(x, y, z)` of `x` onto `H(x, y) ∩ H(y, z)`. -/
theorem inter_haugazeauHalfSpace_subset (x y z : H) :
    haugazeauHalfSpace x y ∩ haugazeauHalfSpace y z ⊆ haugazeauHalfSpace x (haugazeauQ x y z) :=
  fun c hc ↦ (haugazeauQ_spec (inter_haugazeauHalfSpace_nonempty_iff.1 ⟨c, hc⟩)).2 c hc

end HaugazeauQ

/-! ### Strong convergence to a projection -/

section StrongConvergence

/-- If `x ⇀ z` and `y k - x k → 0` in norm, then `y ⇀ z`. -/
theorem tendsto_toWeakSpace_of_tendsto_sub {ι : Type*} {l : Filter ι} {x y : ι → H} {z : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) l (𝓝 (toWeakSpace ℝ H z)))
    (hxy : Tendsto (fun k ↦ y k - x k) l (𝓝 0)) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) l (𝓝 (toWeakSpace ℝ H z)) := by
  have h := hx.add (tendsto_toWeakSpace_of_tendsto hxy)
  simp only [← map_add, add_sub_cancel, map_zero, add_zero] at h
  exact h

variable [CompleteSpace H]

/-- A criterion for strong convergence: if `x` is bounded, its weak sequential cluster points lie
in `C`, `⟪z - p, w⟫ ≤ 0` for `z ∈ C`, and `‖x k - p‖² ≤ ⟪x k - p, w⟫ + e k` with `e k → 0`, then
`x → p` in norm. For `w = x₀ - p` the second condition says that `p` is the projection of `x₀`
onto a closed convex `C`. -/
theorem tendsto_of_norm_sub_sq_le_inner_add {C : Set H} {x : ℕ → H} {p w : H} {e : ℕ → ℝ}
    (hx : Bornology.IsBounded (range x))
    (hclus : ∀ z (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C)
    (hw : ∀ z ∈ C, ⟪z - p, w⟫_ℝ ≤ 0) (he : Tendsto e atTop (𝓝 0))
    (hle : ∀ k, ‖x k - p‖ ^ 2 ≤ ⟪x k - p, w⟫_ℝ + e k) : Tendsto x atTop (𝓝 p) := by
  by_contra hne
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨φ, hφ, hφU⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨z, ψ, hψ, hz⟩ := tendsto_toWeakSpace_subseq_of_isBounded (x := fun k ↦ x (φ k))
    (hx.subset (range_comp_subset_range φ x))
  have hzC : z ∈ C := hclus z (φ ∘ ψ) (hφ.comp hψ) hz
  have h1 : Tendsto (fun k ↦ ⟪x (φ (ψ k)) - p, w⟫_ℝ) atTop (𝓝 ⟪z - p, w⟫_ℝ) := by
    simpa [inner_sub_left] using (tendsto_inner_of_tendsto_toWeakSpace hz w).sub_const ⟪p, w⟫_ℝ
  have hlim := h1.add (he.comp (hφ.comp hψ).tendsto_atTop)
  have hge : ∀ k, ε ^ 2 ≤ ⟪x (φ (ψ k)) - p, w⟫_ℝ + (e ∘ (φ ∘ ψ)) k := fun k ↦ by
    have hnot : x (φ (ψ k)) ∉ ball p ε := fun h ↦ hφU (ψ k) (hball h)
    rw [mem_ball, dist_eq_norm, not_lt] at hnot
    exact (pow_le_pow_left₀ hε.le hnot 2).trans (hle _)
  have := ge_of_tendsto' hlim hge
  linarith [hw z hzC, pow_pos hε 2]

/-- Strong convergence to a projection, in the form of [BC, Proposition 4.21][BC] with the
bound `‖x k - z‖ ≤ ‖P_C z - z‖` for every `k` (in [BC] for the `limsup`): if moreover every weak
sequential cluster point of `x` lies in the nonempty closed convex set `C`, then `x → P_C z`. -/
theorem tendsto_prox_convexIndicator_of_norm_sub_le {C : Set H} (hC : Convex ℝ C)
    (hcl : IsClosed C) (hne : C.Nonempty) {x : ℕ → H} {z : H}
    (hle : ∀ k, ‖x k - z‖ ≤ ‖prox (convexIndicator C) z - z‖)
    (hclus : ∀ c (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H c)) → c ∈ C) :
    Tendsto x atTop (𝓝 (prox (convexIndicator C) z)) := by
  set p := prox (convexIndicator C) z
  have hbdd : Bornology.IsBounded (range x) := by
    refine (isBounded_iff_subset_closedBall z).2 ⟨‖p - z‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa [dist_eq_norm] using hle k
  refine tendsto_of_norm_sub_sq_le_inner_add (e := 0) (w := (2 : ℝ) • (z - p)) hbdd hclus
    (fun c hc ↦ ?_) tendsto_const_nhds fun k ↦ ?_
  · rw [real_inner_smul_right]
    linarith [Convex.inner_sub_prox_convexIndicator_le hC hcl hne z hc]
  · have e1 := norm_add_sq_real (x k - z) (z - p)
    have e2 : ⟪x k - p, z - p⟫_ℝ = ⟪x k - z, z - p⟫_ℝ + ‖z - p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_left]
      congr 1
      abel
    rw [show x k - z + (z - p) = x k - p by abel] at e1
    have h3 : ‖x k - z‖ ^ 2 ≤ ‖z - p‖ ^ 2 := by
      rw [norm_sub_rev z p]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle k) 2
    rw [real_inner_smul_right, Pi.zero_apply, add_zero, e2]
    linarith

end StrongConvergence

/-! ### Haugazeau's algorithm -/

section Haugazeau

variable [CompleteSpace H]

/-- **Haugazeau's algorithm** [BC, Theorem 30.8][BC] ([Haugazeau][Haugazeau1968]): let `T i` be
firmly quasinonexpansive maps with a common fixed point such that each `id - T i` is demiclosed at
`0`, and let the control `s : ℕ → ι` take every value in every window of `m` consecutive
indices. Then `x (n + 1) = Q(x 0, x n, T (s n) (x n))` converges in norm to the projection of
`x 0` onto the common fixed points. No finiteness of `ι` is assumed (it follows from the control
condition). -/
theorem haugazeau_tendsto {ι : Type*} {T : ι → H → H}
    (hT : ∀ i, IsFirmlyQuasiNonexpansive (T i))
    (hdemi : ∀ i (u : ℕ → H) (c : H),
      Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H c)) →
      Tendsto (fun k ↦ u k - T i (u k)) atTop (𝓝 0) → Function.IsFixedPt (T i) c)
    (hne : (⋂ i, Function.fixedPoints (T i)).Nonempty) {s : ℕ → ι} {m : ℕ}
    (hs : ∀ i n, ∃ k, n ≤ k ∧ k < n + m ∧ s k = i) {x : ℕ → H}
    (hx : ∀ n, x (n + 1) = haugazeauQ (x 0) (x n) (T (s n) (x n))) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (⋂ i, Function.fixedPoints (T i))) (x 0))) := by
  set C := ⋂ i, Function.fixedPoints (T i) with hCdef
  have hCc : IsClosed C := isClosed_iInter fun i ↦ (hT i).isClosed_fixedPoints
  have hCv : Convex ℝ C := convex_iInter fun i ↦ (hT i).convex_fixedPoints
  set P := prox (convexIndicator C) (x 0)
  have hPC : P ∈ C := Convex.prox_convexIndicator_mem hCv hCc hne (x 0)
  have hsub : ∀ n y, C ⊆ haugazeauHalfSpace y (T (s n) y) := fun n y c hc ↦
    isFirmlyQuasiNonexpansive_iff_subset_haugazeauHalfSpace.1 (hT (s n)) y
      (mem_iInter.1 hc (s n))
  -- `C ⊆ H(x 0, x n)` for every `n`
  have hCH : ∀ n, C ⊆ haugazeauHalfSpace (x 0) (x n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hx n]
      exact (subset_inter ih (hsub n (x n))).trans (inter_haugazeauHalfSpace_subset _ _ _)
  have hmem : ∀ n, x (n + 1) ∈
      haugazeauHalfSpace (x 0) (x n) ∩ haugazeauHalfSpace (x n) (T (s n) (x n)) := fun n ↦ by
    rw [hx n]
    exact haugazeauQ_mem ⟨P, hCH n hPC, hsub n _ hPC⟩
  have hbound : ∀ n, ‖x 0 - x n‖ ^ 2 ≤ ‖x 0 - P‖ ^ 2 := fun n ↦ by
    linarith [norm_sub_sq_add_norm_sub_sq_le_of_mem_haugazeauHalfSpace (hCH n hPC),
      sq_nonneg ‖P - x n‖]
  have hstep : ∀ n, ‖x 0 - x n‖ ^ 2 + ‖x (n + 1) - x n‖ ^ 2 ≤ ‖x 0 - x (n + 1)‖ ^ 2 :=
    fun n ↦ norm_sub_sq_add_norm_sub_sq_le_of_mem_haugazeauHalfSpace (hmem n).1
  have hstep2 : ∀ n, ‖x n - T (s n) (x n)‖ ^ 2 ≤ ‖x (n + 1) - x n‖ ^ 2 := fun n ↦ by
    have := norm_sub_sq_add_norm_sub_sq_le_of_mem_haugazeauHalfSpace (hmem n).2
    rw [norm_sub_rev (x n) (x (n + 1))] at this
    linarith [sq_nonneg ‖x (n + 1) - T (s n) (x n)‖]
  have hsum : Summable fun n ↦ ‖x (n + 1) - x n‖ ^ 2 :=
    summable_of_mul_le_sub (a := fun n ↦ ‖x 0 - P‖ ^ 2 - ‖x 0 - x n‖ ^ 2) one_pos
      (fun n ↦ sq_nonneg _) (fun n ↦ sub_nonneg.2 (hbound n)) fun n ↦ by
        linarith [hstep n]
  have hreg : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) :=
    tendsto_zero_of_summable_norm_sq hsum
  have hres : Tendsto (fun n ↦ x n - T (s n) (x n)) atTop (𝓝 0) :=
    tendsto_zero_of_summable_norm_sq
      (hsum.of_nonneg_of_le (fun n ↦ sq_nonneg _) hstep2)
  refine tendsto_prox_convexIndicator_of_norm_sub_le hCv hCc hne (fun k ↦ ?_) ?_
  · rw [norm_sub_rev, norm_sub_rev P]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hbound k)
  intro c φ hφ hc
  refine mem_iInter.2 fun i ↦ ?_
  choose k hk1 hk2 hk3 using fun n ↦ hs i (φ n)
  -- `x (k n) - x (φ n) → 0`, since `k n` lies in the window `[φ n, φ n + m)`
  have hbd : ∀ n, ‖x (k n) - x (φ n)‖ ≤
      ∑ j ∈ Finset.range m, ‖x (φ n + j + 1) - x (φ n + j)‖ := fun n ↦ by
    rw [← dist_eq_norm, dist_comm]
    refine (dist_le_Ico_sum_dist x (hk1 n)).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (hk2 n).le)
      fun _ _ _ ↦ dist_nonneg).trans (le_of_eq ?_)
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [dist_comm, dist_eq_norm, add_assoc]
  have hdiff : Tendsto (fun n ↦ x (k n) - x (φ n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm hbd ?_
    have := tendsto_finsetSum (Finset.range m) fun j _ ↦
      (hreg.comp ((tendsto_add_atTop_nat j).comp hφ.tendsto_atTop)).norm
    simpa using this
  have hktop : Tendsto k atTop atTop := tendsto_atTop_mono hk1 hφ.tendsto_atTop
  have hres' : Tendsto (fun n ↦ x (k n) - T i (x (k n))) atTop (𝓝 0) :=
    (hres.comp hktop).congr fun n ↦ by simp [hk3 n]
  exact hdemi i _ c (tendsto_toWeakSpace_of_tendsto_sub hc hdiff) hres'

/-- **Haugazeau's algorithm for firmly nonexpansive maps** [BC, Corollary 30.10][BC]: for firmly
nonexpansive `T i` with a common fixed point and a control `s` that takes every value in every
window of `m` consecutive indices, `x (n + 1) = Q(x 0, x n, T (s n) (x n))` converges in norm to
the projection of `x 0` onto the common fixed points. -/
theorem haugazeau_tendsto_of_isFirmlyNonexpansive {ι : Type*} {T : ι → H → H}
    (hT : ∀ i, IsFirmlyNonexpansive (T i)) (hne : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    {s : ℕ → ι} {m : ℕ} (hs : ∀ i n, ∃ k, n ≤ k ∧ k < n + m ∧ s k = i) {x : ℕ → H}
    (hx : ∀ n, x (n + 1) = haugazeauQ (x 0) (x n) (T (s n) (x n))) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (⋂ i, Function.fixedPoints (T i))) (x 0))) :=
  haugazeau_tendsto (fun i ↦ (hT i).isFirmlyQuasiNonexpansive)
    (fun i _ _ hu hres ↦ LipschitzWith.isFixedPt_of_tendsto_toWeakSpace (hT i).lipschitzWith hu
      hres) hne hs hx

/-- **Haugazeau's algorithm for one firmly nonexpansive map**: if `T` is firmly nonexpansive and
has a fixed point, `x (n + 1) = Q(x 0, x n, T (x n))` converges in norm to the projection of `x 0`
onto the fixed points of `T`. For the resolvent `T = J_A` of a maximal monotone `A` with a zero
this is [BC, Corollary 30.11][BC], and for `T = prox_{γ g}` it gives a strongly convergent proximal
point method whose limit is the minimizer of `g` nearest to `x 0`
(`ConvexAnalysis.fixedPoints_prox_const_mul`). -/
theorem IsFirmlyNonexpansive.haugazeau_tendsto {T : H → H} (hT : IsFirmlyNonexpansive T)
    (hne : (Function.fixedPoints T).Nonempty) {x : ℕ → H}
    (hx : ∀ n, x (n + 1) = haugazeauQ (x 0) (x n) (T (x n))) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (Function.fixedPoints T)) (x 0))) := by
  have h := haugazeau_tendsto_of_isFirmlyNonexpansive (ι := Unit) (T := fun _ ↦ T)
    (fun _ ↦ hT) (by rwa [iInter_const]) (s := fun _ ↦ ()) (m := 1)
    (fun _ n ↦ ⟨n, le_rfl, Nat.lt_succ_self n, rfl⟩) hx
  rwa [iInter_const] at h

/-- Every residue modulo `m` occurs in every window of `m` consecutive natural numbers. -/
theorem exists_fin_ofNat_eq {m : ℕ} [NeZero m] (i : Fin m) (n : ℕ) :
    ∃ k, n ≤ k ∧ k < n + m ∧ Fin.ofNat m k = i := by
  open Fin.NatCast in
  refine ⟨n + (i - Fin.ofNat m n).val, Nat.le_add_right _ _,
    Nat.add_lt_add_left (Fin.is_lt _) _, ?_⟩
  simp only [Fin.ofNat_eq_cast, Nat.cast_add, Fin.cast_val_eq_self]
  abel

/-- **Haugazeau's algorithm for projections** [BC, Corollary 30.15][BC]: for closed convex sets
`C 0, …, C (m - 1)` with a common point, the iteration
`x (n + 1) = Q(x 0, x n, P_{C (n mod m)} (x n))` converges in norm to the projection of `x 0` onto
`⋂ i, C i`. -/
theorem haugazeau_prox_convexIndicator_tendsto {m : ℕ} [NeZero m] {C : Fin m → Set H}
    (hC : ∀ i, Convex ℝ (C i)) (hcl : ∀ i, IsClosed (C i)) (hne : (⋂ i, C i).Nonempty)
    {x : ℕ → H}
    (hx : ∀ n, x (n + 1) =
      haugazeauQ (x 0) (x n) (prox (convexIndicator (C (Fin.ofNat m n))) (x n))) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (⋂ i, C i)) (x 0))) := by
  have hne' : ∀ i, (C i).Nonempty := fun i ↦ hne.mono (iInter_subset C i)
  have hfix : (⋂ i, Function.fixedPoints (prox (convexIndicator (C i)))) = ⋂ i, C i :=
    iInter_congr fun i ↦ Convex.fixedPoints_prox_convexIndicator (hC i) (hcl i) (hne' i)
  have h := haugazeau_tendsto_of_isFirmlyNonexpansive
    (T := fun i ↦ prox (convexIndicator (C i)))
    (fun i ↦ Convex.isFirmlyNonexpansive_prox_convexIndicator (hC i) (hcl i) (hne' i))
    (hfix ▸ hne) (s := Fin.ofNat m) exists_fin_ofNat_eq hx
  rwa [hfix] at h

end Haugazeau

/-! ### Alternating projections and von Neumann's theorem -/

section AlternatingProjections

variable {C D : Set H}

/-- **Alternating projections** [BC, Corollary 5.26][BC] (Bregman's theorem, here for two sets):
for closed convex `C`, `D` with a common point, `x (k + 1) = P_C (P_D (x k))` converges weakly to a
point of `C ∩ D`. The convergence need not be strong ([BC, Remark 5.27][BC]); for closed subspaces
it is (`ConvexAnalysis.vonNeumann_tendsto`), and so it is in finite dimension
(`ConvexAnalysis.alternatingProjections_exists_tendsto`). -/
theorem alternatingProjections_exists_tendsto_toWeakSpace [CompleteSpace H] (hC : Convex ℝ C)
    (hCc : IsClosed C) (hD : Convex ℝ D) (hDc : IsClosed D) (hCD : (C ∩ D).Nonempty)
    {x : ℕ → H} (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (prox (convexIndicator D) (x k))) :
    ∃ z ∈ C ∩ D, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hCne : C.Nonempty := hCD.mono inter_subset_left
  have hDne : D.Nonempty := hCD.mono inter_subset_right
  set y := fun k ↦ prox (convexIndicator D) (x k) with hy
  have key : ∀ k, ∀ z ∈ C ∩ D, ‖x (k + 1) - z‖ ^ 2 + ‖x k - y k‖ ^ 2 ≤ ‖x k - z‖ ^ 2 := by
    intro k z hz
    have h1 := Convex.norm_prox_convexIndicator_sub_sq_add_le hD hDc hDne (x k) hz.2
    have h2 := Convex.norm_prox_convexIndicator_sub_sq_add_le hC hCc hCne (y k) hz.1
    rw [← hx k] at h2
    rw [norm_sub_rev (prox (convexIndicator D) (x k)) (x k)] at h1
    linarith [sq_nonneg ‖x (k + 1) - y k‖]
  have hfejer : FejerMonotone x (C ∩ D) := fun z hz k ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by linarith [key k z hz, sq_nonneg ‖x k - y k‖])
  obtain ⟨z₀, hz₀⟩ := hCD
  have hsum : Summable fun k ↦ ‖x k - y k‖ ^ 2 :=
    summable_of_mul_le_sub (a := fun k ↦ ‖x k - z₀‖ ^ 2) one_pos (fun _ ↦ sq_nonneg _)
      (fun _ ↦ sq_nonneg _) fun k ↦ by linarith [key k z₀ hz₀]
  have hxy : Tendsto (fun k ↦ y k - x k) atTop (𝓝 0) := by
    simpa using (tendsto_zero_of_summable_norm_sq hsum).neg
  refine hfejer.exists_tendsto_toWeakSpace ⟨z₀, hz₀⟩ fun c φ hφ hc ↦ ⟨?_, ?_⟩
  · refine Convex.mem_of_tendsto_toWeakSpace hC hCc hc ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (hk.trans (hφ.id_le k))
    rw [hj, hx j]
    exact Convex.prox_convexIndicator_mem hC hCc hCne _
  · exact Convex.mem_of_tendsto_toWeakSpace hD hDc
      (tendsto_toWeakSpace_of_tendsto_sub hc (hxy.comp hφ.tendsto_atTop))
      (Eventually.of_forall fun k ↦ Convex.prox_convexIndicator_mem hD hDc hDne _)

/-- **Alternating projections in finite dimension**: `x (k + 1) = P_C (P_D (x k))` converges in
norm to a point of `C ∩ D`. -/
theorem alternatingProjections_exists_tendsto [FiniteDimensional ℝ H] (hC : Convex ℝ C)
    (hCc : IsClosed C) (hD : Convex ℝ D) (hDc : IsClosed D) (hCD : (C ∩ D).Nonempty)
    {x : ℕ → H} (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (prox (convexIndicator D) (x k))) :
    ∃ z ∈ C ∩ D, Tendsto x atTop (𝓝 z) := by
  have := FiniteDimensional.completeSpace ℝ H
  obtain ⟨z, hz, h⟩ := alternatingProjections_exists_tendsto_toWeakSpace hC hCc hD hDc hCD hx
  exact ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

/-- **Picard iteration of an odd nonexpansive map** [BC, Theorem 5.14 (ii)][BC] (there for `T` on
a closed convex `D = -D`): if `T` is nonexpansive and odd, `T (-v) = -T v`, and
`x (k + 1) = T (x k)` is asymptotically regular, `x (k + 1) - x k → 0`, then `x` converges in norm
to a fixed point of `T`. The proof uses the parallelogram law: `‖x n‖` and
`‖x (n + m) + x n‖` decrease, to `ℓ` and `2 ℓ`, so `‖x (n + m) - x n‖² ≤ 4 ‖x n‖² - 4 ℓ²`. -/
theorem picard_exists_tendsto_of_odd [CompleteSpace H] {T : H → H} (hT : LipschitzWith 1 T)
    (hodd : ∀ v, T (-v) = -T v) {x : ℕ → H} (hx : ∀ k, x (k + 1) = T (x k))
    (hreg : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0)) :
    ∃ z, Function.IsFixedPt T z ∧ Tendsto x atTop (𝓝 z) := by
  have hT0 : T 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    have h1 : (2 : ℝ) • T 0 = 0 := by
      rw [two_smul]
      nth_rw 1 [h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have hnorm : ∀ u v, ‖T u - T v‖ ≤ ‖u - v‖ := fun u v ↦ by
    simpa using hT.norm_sub_le u v
  have hanti : Antitone fun k ↦ ‖x k‖ := antitone_nat_of_succ_le fun k ↦ by
    simpa [hx k, hT0] using hnorm (x k) 0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ℓ) :=
    ⟨_, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩⟩
  have hℓ0 : 0 ≤ ℓ := ge_of_tendsto' hℓ fun k ↦ norm_nonneg _
  have hgap : ∀ m, Tendsto (fun n ↦ x (n + m) - x n) atTop (𝓝 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := (hreg.comp (tendsto_add_atTop_nat m)).add ih
      rw [add_zero] at h
      refine h.congr fun n ↦ ?_
      simp only [Function.comp_apply, ← add_assoc]
      abel
  have hsum_ge : ∀ m n, 2 * ℓ ≤ ‖x (n + m) + x n‖ := by
    intro m
    have hanti' : Antitone fun n ↦ ‖x (n + m) + x n‖ := antitone_nat_of_succ_le fun n ↦ by
      rw [show n + 1 + m = n + m + 1 by ring, hx, hx, ← sub_neg_eq_add, ← hodd,
        ← sub_neg_eq_add (x (n + m))]
      exact hnorm _ _
    have hup : Tendsto (fun n ↦ 2 * ‖x n‖ + ‖x (n + m) - x n‖) atTop (𝓝 (2 * ℓ)) := by
      simpa using (hℓ.const_mul 2).add (hgap m).norm
    have hlo : Tendsto (fun n ↦ 2 * ‖x n‖ - ‖x (n + m) - x n‖) atTop (𝓝 (2 * ℓ)) := by
      simpa using (hℓ.const_mul 2).sub (hgap m).norm
    refine hanti'.le_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
      (fun n ↦ ?_) fun n ↦ ?_)
    · have h := norm_sub_le (x (n + m) + x n) (x (n + m) - x n)
      rw [show x (n + m) + x n - (x (n + m) - x n) = (2 : ℝ) • x n by rw [two_smul]; abel,
        norm_smul, Real.norm_two] at h
      simp only
      linarith
    · have h := norm_add_le ((2 : ℝ) • x n) (x (n + m) - x n)
      rw [show (2 : ℝ) • x n + (x (n + m) - x n) = x (n + m) + x n by rw [two_smul]; abel,
        norm_smul, Real.norm_two] at h
      simp only
      linarith
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have h4 := ((hℓ.pow 2).const_mul 4).sub_const (4 * ℓ ^ 2)
    rw [sub_self] at h4
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h4.eventually (gt_mem_nhds (pow_pos hε 2)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [dist_eq_norm]
    have hpar : ‖x (N + m) + x N‖ ^ 2 + ‖x (N + m) - x N‖ ^ 2 =
        2 * (‖x (N + m)‖ ^ 2 + ‖x N‖ ^ 2) :=
      parallelogram_law_with_norm ℝ _ _
    have h1 : (2 * ℓ) ^ 2 ≤ ‖x (N + m) + x N‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hsum_ge m N) 2
    have h2 : ‖x (N + m)‖ ^ 2 ≤ ‖x N‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hanti (Nat.le_add_right N m)) 2
    have hsq : ‖x (N + m) - x N‖ ^ 2 < ε ^ 2 := by
      have := hN N le_rfl
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, ?_, hz⟩
  have h1 : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 (T z)) :=
    ((hT.continuous.tendsto z).comp hz).congr fun k ↦ (hx k).symm
  exact tendsto_nhds_unique h1 (hz.comp (tendsto_add_atTop_nat 1))

variable [CompleteSpace H] (U V : Submodule ℝ H) [U.HasOrthogonalProjection]
  [V.HasOrthogonalProjection] [(U ⊓ V).HasOrthogonalProjection]

/-- **Von Neumann's alternating projection theorem** [BC, Corollary 5.30][BC] (the
von Neumann–Halperin theorem, here for two closed subspaces; [von Neumann][vonNeumann1949]): for
closed subspaces `U`, `V`, the iteration `x (k + 1) = P_U (P_V (x k))` converges in norm to
`P_{U ∩ V} (x 0)`. The proof follows [BC]: `P_U P_V` is odd and nonexpansive, asymptotically
regular by Pythagoras, so `ConvexAnalysis.picard_exists_tendsto_of_odd` applies, and
`P_{U ∩ V} (x k) = P_{U ∩ V} (x 0)` identifies the limit. -/
theorem vonNeumann_tendsto {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = U.starProjection (V.starProjection (x k))) :
    Tendsto x atTop (𝓝 ((U ⊓ V).starProjection (x 0))) := by
  have pyth : ∀ (K : Submodule ℝ H) [K.HasOrthogonalProjection] (v : H),
      ‖v‖ ^ 2 = ‖K.starProjection v‖ ^ 2 + ‖v - K.starProjection v‖ ^ 2 := fun K _ v ↦ by
    rw [← K.starProjection_orthogonal_val]
    exact K.norm_sq_eq_add_norm_sq_starProjection v
  have hT : LipschitzWith 1 fun v ↦ U.starProjection (V.starProjection v) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
      exact (U.norm_starProjection_apply_le _).trans (V.norm_starProjection_apply_le _)
  have hsum : Summable fun k ↦ ‖x (k + 1) - x k‖ ^ 2 := by
    refine summable_of_mul_le_sub (a := fun k ↦ ‖x k‖ ^ 2) (c := 1 / 2) one_half_pos
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have h1 := pyth V (x k)
    have h2 := pyth U (V.starProjection (x k))
    rw [← hx k] at h2
    have h3 : ‖x (k + 1) - x k‖ ≤
        ‖V.starProjection (x k) - x (k + 1)‖ + ‖x k - V.starProjection (x k)‖ := by
      rw [norm_sub_rev (V.starProjection (x k)) (x (k + 1)), norm_sub_rev (x k)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    nlinarith [sq_nonneg (‖V.starProjection (x k) - x (k + 1)‖ - ‖x k - V.starProjection (x k)‖),
      norm_nonneg (x (k + 1) - x k)]
  obtain ⟨z, hzfix, hz⟩ := picard_exists_tendsto_of_odd hT (fun v ↦ by simp) hx
    (tendsto_zero_of_summable_norm_sq hsum)
  have hzfix' : U.starProjection (V.starProjection z) = z := hzfix
  have hzV : V.starProjection z = z := by
    have h1 := pyth V z
    have h2 : ‖z‖ ≤ ‖V.starProjection z‖ := by
      conv_lhs => rw [← hzfix']
      exact U.norm_starProjection_apply_le _
    have h3 : ‖z - V.starProjection z‖ ^ 2 ≤ 0 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]
    rw [sq_nonpos_iff, norm_eq_zero, sub_eq_zero] at h3
    exact h3.symm
  have hzU : U.starProjection z = z := by rwa [hzV] at hzfix'
  have hzW : z ∈ U ⊓ V := Submodule.mem_inf.2
    ⟨U.starProjection_eq_self_iff.1 hzU, V.starProjection_eq_self_iff.1 hzV⟩
  have hPW : ∀ v, (U ⊓ V).starProjection (U.starProjection (V.starProjection v)) =
      (U ⊓ V).starProjection v := fun v ↦ by
    have h1 := congrArg (· (V.starProjection v))
      (Submodule.starProjection_comp_starProjection_of_le (inf_le_left : U ⊓ V ≤ U))
    have h2 := congrArg (· v)
      (Submodule.starProjection_comp_starProjection_of_le (inf_le_right : U ⊓ V ≤ V))
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, h2]
  have hW : ∀ k, (U ⊓ V).starProjection (x k) = (U ⊓ V).starProjection (x 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hx k, hPW, ih]
  have hlim := (((U ⊓ V).starProjection.continuous.tendsto z).comp hz)
  simp only [Function.comp_def, hW, tendsto_const_nhds_iff] at hlim
  rwa [hlim, (U ⊓ V).starProjection_eq_self_iff.2 hzW]

/-- **Von Neumann's theorem** for the powers of `P_U P_V`: `(P_U P_V)^k v → P_{U ∩ V} v`
[BC, Corollary 5.30][BC]. -/
theorem vonNeumann_tendsto_pow (v : H) :
    Tendsto (fun k ↦ ((U.starProjection ∘L V.starProjection) ^ k) v) atTop
      (𝓝 ((U ⊓ V).starProjection v)) := by
  simpa using vonNeumann_tendsto U V (x := fun k ↦ ((U.starProjection ∘L V.starProjection) ^ k) v)
    fun k ↦ by rw [pow_succ']; rfl

/-- **Von Neumann's theorem** with projections written as `prox` of indicators, the form of
`ConvexAnalysis.alternatingProjections_exists_tendsto_toWeakSpace`: for closed subspaces the
alternating projections converge in norm, to `P_{U ∩ V} (x 0)`. -/
theorem vonNeumann_tendsto_prox {x : ℕ → H} (hx : ∀ k, x (k + 1) =
      prox (convexIndicator (U : Set H)) (prox (convexIndicator (V : Set H)) (x k))) :
    Tendsto x atTop (𝓝 (prox (convexIndicator ((U : Set H) ∩ V)) (x 0))) := by
  simp_rw [prox_convexIndicator_submodule] at hx
  rw [← Submodule.coe_inf, prox_convexIndicator_submodule]
  exact vonNeumann_tendsto U V hx

end AlternatingProjections

/-! ### Dykstra's algorithm -/

section Dykstra

/-- [BC, Lemma 30.6][BC] for `m = 0`: if `ρ ≥ 0` is square summable and `σ k = ∑_{j ≤ k} ρ j`,
then `ρ k σ k < ε` for infinitely many `k`, that is, `liminf ρ k σ k = 0`. Otherwise
`ρ k² ≥ ε² / ((k + 1) ∑ ρ²)` eventually, by Cauchy–Schwarz `σ k² ≤ (k + 1) ∑ ρ²`, and the
harmonic series would converge. -/
theorem frequently_mul_sum_lt_of_summable_sq {ρ : ℕ → ℝ} (hs : Summable fun k ↦ ρ k ^ 2) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ k in atTop, ρ k * ∑ j ∈ Finset.range (k + 1), ρ j < ε := by
  by_contra hne
  rw [not_frequently] at hne
  obtain ⟨N, hN⟩ := eventually_atTop.1 hne
  set S := ∑' k, ρ k ^ 2
  have hσ : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), ρ j) ^ 2 ≤ ((k : ℝ) + 1) * S := fun k ↦ by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1)) (f := ρ)).trans ?_
    rw [Finset.card_range]
    push_cast
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun j _ ↦ sq_nonneg _) (by positivity)
  have hbound : ∀ k ≥ N, ε ^ 2 ≤ ρ k ^ 2 * (((k : ℝ) + 1) * S) := fun k hk ↦
    calc ε ^ 2 ≤ (ρ k * ∑ j ∈ Finset.range (k + 1), ρ j) ^ 2 :=
          pow_le_pow_left₀ hε.le (not_lt.1 (hN k hk)) 2
      _ = ρ k ^ 2 * (∑ j ∈ Finset.range (k + 1), ρ j) ^ 2 := mul_pow _ _ _
      _ ≤ ρ k ^ 2 * (((k : ℝ) + 1) * S) := mul_le_mul_of_nonneg_left (hσ k) (sq_nonneg _)
  have hS : 0 < S := by
    rcases (tsum_nonneg fun k ↦ sq_nonneg (ρ k)).lt_or_eq with h | h
    · exact h
    · have h1 := hbound N le_rfl
      rw [show S = 0 from h.symm, mul_zero, mul_zero] at h1
      exact absurd h1 (not_le.2 (pow_pos hε 2))
  have hharm : Summable fun k : ℕ ↦ 1 / (((k + N : ℕ) : ℝ) + 1) := by
    have h2 : Summable fun k : ℕ ↦ ε ^ 2 / S * (1 / (((k + N : ℕ) : ℝ) + 1)) :=
      ((summable_nat_add_iff N).2 hs).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ by
        have h := hbound (k + N) (Nat.le_add_left N k)
        rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
        linarith
    refine (h2.mul_left (S / ε ^ 2)).congr fun k ↦ ?_
    field_simp
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (N + 1)).1 (hharm.congr fun k ↦ by push_cast; ring_nf))

/-- The identity behind the energy estimate of Dykstra's algorithm. -/
private theorem dykstra_identity (a b c b' z P Q : H) :
    ‖c - z‖ ^ 2 + 2 * ⟪c - z, b + Q - c⟫_ℝ + 2 * ⟪b - z, a + P - b⟫_ℝ + ‖a - b‖ ^ 2 +
      ‖b - c‖ ^ 2 + 2 * ⟪b' - b, P⟫_ℝ + 2 * ⟪a - c, Q⟫_ℝ =
      ‖a - z‖ ^ 2 + 2 * ⟪a - z, Q⟫_ℝ + 2 * ⟪b' - z, P⟫_ℝ := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_right]
  rw [real_inner_comm z c, real_inner_comm c b, real_inner_comm z a, real_inner_comm a b]
  ring

variable [CompleteSpace H] {C D : Set H}

/-- **Dykstra's algorithm** [BC, Theorem 30.7][BC] for two sets ([Dykstra][Dykstra1983],
[Boyle–Dykstra][BoyleDykstra1986]): for closed convex `C`, `D` with a common point and
`p 0 = q 0 = 0`, the iteration
`y k = P_D (x k + p k)`, `p (k + 1) = x k + p k - y k`,
`x (k + 1) = P_C (y k + q k)`, `q (k + 1) = y k + q k - x (k + 1)`
converges in norm to the projection of `x 0` onto `C ∩ D`: both `x` and `y` do. In the notation
of [BC] with `m = 2`, `C₁ = D` and `C₂ = C`, the iterates are `x₂ₖ₊₁ = y k`, `x₂ₖ = x k`.

Unlike the alternating projections `P_C (P_D (x k))`, which converge only weakly and to some point
of `C ∩ D`, the corrections `p`, `q` make the limit the nearest point to `x 0`. The proof
follows [BC]: the energy `‖x k - z‖² + 2 ⟪x k - z, q k⟫ + 2 ⟪y (k - 1) - z, p k⟫` decreases for
every `z ∈ C ∩ D`, so the steps are square summable; along a subsequence chosen with
`ConvexAnalysis.frequently_mul_sum_lt_of_summable_sq`, `x` converges in norm to the projection,
and then the energy for `z = P_{C ∩ D} (x 0)` tends to `0`. -/
theorem dykstra_tendsto (hC : Convex ℝ C) (hCc : IsClosed C) (hD : Convex ℝ D)
    (hDc : IsClosed D) (hCD : (C ∩ D).Nonempty) {x y p q : ℕ → H} (hp0 : p 0 = 0)
    (hq0 : q 0 = 0) (hy : ∀ k, y k = prox (convexIndicator D) (x k + p k))
    (hp : ∀ k, p (k + 1) = x k + p k - y k)
    (hx : ∀ k, x (k + 1) = prox (convexIndicator C) (y k + q k))
    (hq : ∀ k, q (k + 1) = y k + q k - x (k + 1)) :
    Tendsto x atTop (𝓝 (prox (convexIndicator (C ∩ D)) (x 0))) ∧
      Tendsto y atTop (𝓝 (prox (convexIndicator (C ∩ D)) (x 0))) := by
  have hCne : C.Nonempty := hCD.mono inter_subset_left
  have hDne : D.Nonempty := hCD.mono inter_subset_right
  have flip : ∀ a b v : H, ⟪a - b, v⟫_ℝ = -⟪b - a, v⟫_ℝ := fun a b v ↦ by
    rw [← inner_neg_left, neg_sub]
  -- the projection steps
  have hyD : ∀ k, y k ∈ D := fun k ↦ hy k ▸ Convex.prox_convexIndicator_mem hD hDc hDne _
  have hyvar : ∀ k, ∀ d ∈ D, ⟪d - y k, p (k + 1)⟫_ℝ ≤ 0 := fun k d hd ↦ by
    have h := Convex.inner_sub_prox_convexIndicator_le hD hDc hDne (x k + p k) hd
    rwa [← hy k, ← hp k] at h
  have hxC : ∀ k, x (k + 1) ∈ C := fun k ↦ hx k ▸ Convex.prox_convexIndicator_mem hC hCc hCne _
  have hxvar : ∀ k, ∀ c ∈ C, ⟪c - x (k + 1), q (k + 1)⟫_ℝ ≤ 0 := fun k c hc ↦ by
    have h := Convex.inner_sub_prox_convexIndicator_le hC hCc hCne (y k + q k) hc
    rwa [← hx k, ← hq k] at h
  -- the cross terms of the energy identity are nonnegative
  have hG1 : ∀ k, 0 ≤ ⟪y (k - 1) - y k, p k⟫_ℝ := by
    rintro (_ | k)
    · simp [hp0]
    · rw [Nat.add_sub_cancel, flip]
      linarith [hyvar k _ (hyD (k + 1))]
  have hG2 : ∀ k, 0 ≤ ⟪x k - x (k + 1), q k⟫_ℝ := by
    rintro (_ | k)
    · simp [hq0]
    · rw [flip]
      linarith [hxvar k _ (hxC (k + 1))]
  have hN1 : ∀ z ∈ C ∩ D, ∀ k, 0 ≤ ⟪x k - z, q k⟫_ℝ := by
    rintro z hz (_ | k)
    · simp [hq0]
    · rw [flip]
      linarith [hxvar k z hz.1]
  have hN2 : ∀ z ∈ C ∩ D, ∀ k, 0 ≤ ⟪y (k - 1) - z, p k⟫_ℝ := by
    rintro z hz (_ | k)
    · simp [hp0]
    · rw [Nat.add_sub_cancel, flip]
      linarith [hyvar k z hz.2]
  -- telescoping: `x 0 - x k = p k + q k`, and `‖p k‖ ≤ ∑_{j < k} ‖x j - y j‖`
  have hpq : ∀ k, x 0 - x k = p k + q k := by
    intro k
    induction k with
    | zero => simp [hp0, hq0]
    | succ k ih =>
      rw [hp k, hq k, show x 0 - x (k + 1) = (x 0 - x k) + (x k - x (k + 1)) by abel, ih]
      abel
  have hpnorm : ∀ k, ‖p k‖ ≤ ∑ j ∈ Finset.range k, ‖x j - y j‖ := by
    intro k
    induction k with
    | zero => simp [hp0]
    | succ k ih =>
      rw [hp k, Finset.sum_range_succ, show x k + p k - y k = p k + (x k - y k) by abel]
      exact (norm_add_le _ _).trans (by linarith)
  -- the energy and its decrease
  set Φ : H → ℕ → ℝ := fun z k ↦
    ‖x k - z‖ ^ 2 + 2 * ⟪x k - z, q k⟫_ℝ + 2 * ⟪y (k - 1) - z, p k⟫_ℝ with hΦ
  have hΦstep : ∀ z k, Φ z (k + 1) + (‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2) ≤ Φ z k := by
    intro z k
    have h := dykstra_identity (x k) (y k) (x (k + 1)) (y (k - 1)) z (p k) (q k)
    simp only [hΦ, Nat.add_sub_cancel, hp k, hq k]
    linarith [hG1 k, hG2 k]
  have hΦge : ∀ z ∈ C ∩ D, ∀ k, ‖x k - z‖ ^ 2 ≤ Φ z k := fun z hz k ↦ by
    simp only [hΦ]
    linarith [hN1 z hz k, hN2 z hz k]
  have hΦ0 : ∀ z, Φ z 0 = ‖x 0 - z‖ ^ 2 := fun z ↦ by simp [hΦ, hp0, hq0]
  have hΦanti : ∀ z, Antitone (Φ z) := fun z ↦ antitone_nat_of_succ_le fun k ↦ by
    linarith [hΦstep z k, sq_nonneg ‖x k - y k‖, sq_nonneg ‖y k - x (k + 1)‖]
  obtain ⟨z₀, hz₀⟩ := hCD
  -- square summability of the steps and boundedness
  have hsum : Summable fun k ↦ ‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2 :=
    summable_of_mul_le_sub (a := Φ z₀) one_pos (fun _ ↦ by positivity)
      (fun k ↦ (sq_nonneg _).trans (hΦge z₀ hz₀ k)) fun k ↦ by linarith [hΦstep z₀ k]
  have hxy : Tendsto (fun k ↦ y k - x k) atTop (𝓝 0) := by
    have h := tendsto_zero_of_summable_norm_sq
      (hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ (by
        linarith [sq_nonneg ‖y k - x (k + 1)‖] : ‖x k - y k‖ ^ 2 ≤ _))
    simpa using h.neg
  have hR : ∀ k, ‖x 0 - x k‖ ≤ 2 * ‖x 0 - z₀‖ := fun k ↦ by
    have h1 : ‖x k - z₀‖ ≤ ‖x 0 - z₀‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        ((hΦge z₀ hz₀ k).trans ((hΦanti z₀ (Nat.zero_le k)).trans (hΦ0 z₀).le))
    calc ‖x 0 - x k‖ ≤ ‖x 0 - z₀‖ + ‖x k - z₀‖ := by
          rw [← norm_neg (x k - z₀), neg_sub]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ‖x 0 - z₀‖ := by linarith
  have hbdd : Bornology.IsBounded (range x) := by
    refine (isBounded_iff_subset_closedBall (x 0)).2 ⟨2 * ‖x 0 - z₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hR k
  -- weak cluster points lie in `C ∩ D`
  have hclus : ∀ c (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H c)) → c ∈ C ∩ D := by
    intro c φ hφ hc
    refine ⟨Convex.mem_of_tendsto_toWeakSpace hC hCc hc ?_, Convex.mem_of_tendsto_toWeakSpace hD
      hDc (tendsto_toWeakSpace_of_tendsto_sub hc (hxy.comp hφ.tendsto_atTop))
      (Eventually.of_forall fun k ↦ hyD _)⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (hk.trans (hφ.id_le k))
    rw [hj]
    exact hxC j
  -- a subsequence along which the error term `‖y k - x (k + 1)‖ ‖p (k + 1)‖` tends to `0`
  set ρ : ℕ → ℝ := fun k ↦ ‖x k - y k‖ + ‖y k - x (k + 1)‖ with hρ
  have hρs : Summable fun k ↦ ρ k ^ 2 :=
    (hsum.mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
      simp only [hρ]
      nlinarith [sq_nonneg (‖x k - y k‖ - ‖y k - x (k + 1)‖)]
  obtain ⟨φ, hφ, hφε⟩ := extraction_forall_of_frequently fun n : ℕ ↦
    frequently_mul_sum_lt_of_summable_sq hρs (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  set e : ℕ → ℝ := fun n ↦ ρ (φ n) * ∑ j ∈ Finset.range (φ n + 1), ρ j with he
  have he0 : ∀ n, 0 ≤ e n := fun n ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by positivity)
  have hetend : Tendsto e atTop (𝓝 0) :=
    squeeze_zero he0 (fun n ↦ (hφε n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have herr : ∀ k, |⟪y k - x (k + 1), p (k + 1)⟫_ℝ| ≤
      ρ k * ∑ j ∈ Finset.range (k + 1), ρ j := fun k ↦ by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · simp only [hρ]
      linarith [norm_nonneg (x k - y k)]
    · refine (hpnorm (k + 1)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      simp only [hρ]
      linarith [norm_nonneg (y j - x (j + 1))]
  -- the key identity `⟪z - x (k + 1), x 0 - x (k + 1)⟫ = ⟪z - x (k + 1), q (k + 1)⟫
  --   + ⟪z - y k, p (k + 1)⟫ + ⟪y k - x (k + 1), p (k + 1)⟫`
  have hkey : ∀ z k, ⟪z - x (k + 1), x 0 - x (k + 1)⟫_ℝ = ⟪z - x (k + 1), q (k + 1)⟫_ℝ +
      ⟪z - y k, p (k + 1)⟫_ℝ + ⟪y k - x (k + 1), p (k + 1)⟫_ℝ := fun z k ↦ by
    rw [hpq (k + 1), inner_add_right, add_assoc, add_comm ⟪z - x (k + 1), p (k + 1)⟫_ℝ,
      ← inner_add_left, show z - y k + (y k - x (k + 1)) = z - x (k + 1) by abel]
  set P := prox (convexIndicator (C ∩ D)) (x 0) with hPdef
  have hCDc : IsClosed (C ∩ D) := hCc.inter hDc
  have hCDv : Convex ℝ (C ∩ D) := hC.inter hD
  have hPmem : P ∈ C ∩ D := Convex.prox_convexIndicator_mem hCDv hCDc ⟨z₀, hz₀⟩ (x 0)
  -- along the subsequence, `x (φ n + 1) → P` in norm
  have hsubP : Tendsto (fun n ↦ x (φ n + 1)) atTop (𝓝 P) := by
    refine tendsto_of_norm_sub_sq_le_inner_add (C := C ∩ D) (w := x 0 - P) (e := e)
      (hbdd.subset (range_comp_subset_range (fun n ↦ φ n + 1) x)) (fun c ψ hψ hc ↦
        hclus c (fun n ↦ φ (ψ n) + 1) (fun a b hab ↦ Nat.add_lt_add_right (hφ (hψ hab)) 1) hc)
      (fun c hc ↦ Convex.inner_sub_prox_convexIndicator_le hCDv hCDc ⟨z₀, hz₀⟩ (x 0) hc) hetend
      fun n ↦ ?_
    have h1 := hkey P (φ n)
    have h2 := hxvar (φ n) P hPmem.1
    have h3 := hyvar (φ n) P hPmem.2
    have h4 := (le_abs_self _).trans (herr (φ n))
    have h5 : ‖x (φ n + 1) - P‖ ^ 2 =
        ⟪P - x (φ n + 1), x 0 - x (φ n + 1)⟫_ℝ + ⟪x (φ n + 1) - P, x 0 - P⟫_ℝ := by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    simp only [he]
    linarith
  -- so the energy for `z = P` tends to `0` along the subsequence, hence everywhere
  have hΦsub : Tendsto (fun n ↦ Φ P (φ n + 1)) atTop (𝓝 0) := by
    have hd : Tendsto (fun n ↦ ‖x (φ n + 1) - P‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hsubP)
    have hup : Tendsto (fun n ↦ ‖x (φ n + 1) - P‖ ^ 2 +
        2 * (‖x (φ n + 1) - P‖ * (2 * ‖x 0 - z₀‖)) + 2 * e n) atTop (𝓝 0) := by
      simpa using ((hd.pow 2).add ((hd.mul_const (2 * ‖x 0 - z₀‖)).const_mul 2)).add
        (hetend.const_mul 2)
    refine squeeze_zero (fun n ↦ (sq_nonneg _).trans (hΦge P hPmem _)) (fun n ↦ ?_) hup
    have h1 := hkey P (φ n)
    have h4 := (le_abs_self _).trans (herr (φ n))
    have h6 : ⟪P - x (φ n + 1), x 0 - x (φ n + 1)⟫_ℝ ≥
        -(‖x (φ n + 1) - P‖ * (2 * ‖x 0 - z₀‖)) := by
      have := abs_real_inner_le_norm (P - x (φ n + 1)) (x 0 - x (φ n + 1))
      rw [norm_sub_rev P] at this
      nlinarith [abs_le.1 this, hR (φ n + 1), norm_nonneg (x (φ n + 1) - P)]
    simp only [hΦ, Nat.add_sub_cancel, he]
    rw [flip (x (φ n + 1)) P, flip (y (φ n)) P]
    linarith
  have hΦtend : Tendsto (Φ P) atTop (𝓝 0) := by
    have h := tendsto_atTop_ciInf (hΦanti P)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact (sq_nonneg _).trans (hΦge P hPmem k)⟩
    have h' := h.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    rwa [tendsto_nhds_unique h' hΦsub] at h
  have hxP : Tendsto x atTop (𝓝 P) := by
    have h := tendsto_zero_of_tendsto_norm_sq
      (squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ hΦge P hPmem k) hΦtend)
    simpa using h.add_const P
  refine ⟨hxP, ?_⟩
  simpa using hxP.add hxy

end Dykstra

end ConvexAnalysis
