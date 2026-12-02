/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Averaged and firmly nonexpansive maps

An `α`-averaged map is a convex combination `(1 - α) id + α R` of the identity and a nonexpansive
map `R`, and a firmly nonexpansive map is a `1 / 2`-averaged one. Proximal maps and resolvents
of maximal monotone operators are firmly nonexpansive, and gradient and forward–backward steps
with small step sizes are averaged. This file defines both notions by inequalities and proves the
characterizations of [BC, Section 4.1][BC] and [BC, Section 4.5][BC] that later files use. The
iterations of these maps are in `Fejer.lean`.

## Main definitions

* `ConvexAnalysis.IsAveraged α T`: `T` is `α`-averaged, `α ∈ (0, 1)` and
  `‖T u - T v‖² ≤ ‖u - v‖² - (1 - α) / α ‖(u - T u) - (v - T v)‖²`, the form
  [BC, Proposition 4.35 (iii)][BC] of [BC, Definition 4.33][BC].
* `ConvexAnalysis.IsFirmlyNonexpansive T`: `‖T u - T v‖² ≤ ⟪T u - T v, u - v⟫`, the form
  [BC, Proposition 4.4 (iv)][BC] of [BC, Definition 4.1][BC].
* `ConvexAnalysis.IsNormAveraged α R`: averagedness in norm form,
  `‖(R x - R y) - (1 - α) (x - y)‖ ≤ α ‖x - y‖` with `α ∈ [0, 1]`, in normed spaces; it is
  `ConvexAnalysis.IsAveraged` for `α ∈ (0, 1)` in inner product spaces
  (`ConvexAnalysis.IsAveraged.isNormAveraged`, `ConvexAnalysis.IsNormAveraged.isAveraged`).

## Main statements

* `ConvexAnalysis.IsAveraged.lipschitzWith`: an averaged map is nonexpansive.
* `ConvexAnalysis.IsAveraged.of_norm_sub_sq_le_sub`: the inequality with any constant `κ > 0` in
  place of `(1 - α) / α` makes `T` `1 / (1 + κ)`-averaged; `ConvexAnalysis.isAveraged_iff`
  unfolds the definition, and `ConvexAnalysis.IsAveraged.mono` raises the constant `α`.
* `ConvexAnalysis.isAveraged_iff_lipschitzWith_add_smul_sub`: in an inner product space, `T` is
  `α`-averaged iff `α ∈ (0, 1)` and `id + α⁻¹ (T - id)` is nonexpansive
  [BC, Proposition 4.35][BC], so the `α`-averaged maps are exactly the maps `(1 - α) id + α R`
  with a nonexpansive `R` (`ConvexAnalysis.IsAveraged.lipschitzWith_add_smul_sub`,
  `ConvexAnalysis.isAveraged_one_sub_smul_add_smul`).
* `ConvexAnalysis.IsAveraged.comp`: the composition of an `α₁`-averaged and an `α₂`-averaged map
  is `(α₁ + α₂ - 2 α₁ α₂) / (1 - α₁ α₂)`-averaged [BC, Proposition 4.44][BC];
  `ConvexAnalysis.IsAveraged.norm_sub_sub_smul_le` is the inequality
  `‖(T u - T v) - (1 - α) (u - v)‖ ≤ α ‖u - v‖` of `T = (1 - α) id + α R`.
* `ConvexAnalysis.isFirmlyNonexpansive_iff_isAveraged_half`: the firmly nonexpansive maps are the
  `1 / 2`-averaged maps [BC, Remark 4.34 (iii)][BC], and `α`-averaged maps with `α ≤ 1 / 2` are
  firmly nonexpansive (`ConvexAnalysis.IsAveraged.isFirmlyNonexpansive`).
* `ConvexAnalysis.isFirmlyNonexpansive_id_sub_iff`: with `T` also `id - T` is firmly
  nonexpansive, and the reflection `2 T - id` is nonexpansive
  (`ConvexAnalysis.IsFirmlyNonexpansive.lipschitzWith_two_smul_sub`) [BC, Proposition 4.4][BC].
* `ConvexAnalysis.norm_le_mul_norm_of_norm_sq_le_mul_inner`: `‖u‖² ≤ L ⟪u, v⟫` with `L ≥ 0`
  implies `‖u‖ ≤ L ‖v‖` (Cauchy–Schwarz); for `L = 1`
  (`ConvexAnalysis.norm_le_norm_of_norm_sq_le_inner`), firmly nonexpansive maps are
  nonexpansive.
* `ConvexAnalysis.norm_one_sub_smul_add_smul_sq`: the identity
  `‖(1 - t) u + t v‖² = (1 - t) ‖u‖² + t ‖v‖² - t (1 - t) ‖u - v‖²` [BC, Corollary 2.15][BC].

## Implementation notes

Mathlib has no averaged or firmly nonexpansive maps, and no open pull request defines them
(searched on 2026-12-01). Both are predicates whose definitions are inequalities, so results
stated with the bare inequality apply to them by `ConvexAnalysis.isAveraged_iff` and
`ConvexAnalysis.isFirmlyNonexpansive_iff`. `ConvexAnalysis.IsAveraged` is parameterized by `α`
as in [BC], and since its inequality makes sense in every normed group, it is stated there; the
equivalence with the form `(1 - α) id + α R` of [BC, Definition 4.33][BC] needs an inner product.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapter 4.
* [P. L. Combettes, J.-C. Pesquet, *Lipschitz certificates for layered network structures driven
  by averaged activation operators*][CombettesPesquet2020b], SIAM J. Math. Data Sci. 2 (2020).

## Tags

averaged map, firmly nonexpansive map, nonexpansive map, reflection
-/

@[expose] public section

open scoped InnerProductSpace

namespace ConvexAnalysis

section Normed

variable {E : Type*} [NormedAddCommGroup E] {T : E → E} {κ α β : ℝ}

/-- A map with `‖T u - T v‖² ≤ ‖u - v‖² - κ ‖(u - T u) - (v - T v)‖²` for some `κ ≥ 0` is
nonexpansive. -/
theorem lipschitzWith_of_norm_sub_sq_le_sub (hκ : 0 ≤ κ)
    (hT : ∀ u v, ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - κ * ‖u - T u - (v - T v)‖ ^ 2) :
    LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  nlinarith [hT u v, mul_nonneg hκ (sq_nonneg ‖u - T u - (v - T v)‖)]

/-- A map `T` is **`α`-averaged** if `α ∈ (0, 1)` and
`‖T u - T v‖² ≤ ‖u - v‖² - (1 - α) / α ‖(u - T u) - (v - T v)‖²` for all `u` and `v`. This is
[BC, Proposition 4.35 (iii)][BC], which is equivalent to [BC, Definition 4.33][BC]: in an inner
product space, the `α`-averaged maps are exactly the maps `(1 - α) id + α R` with a nonexpansive
`R` (`ConvexAnalysis.isAveraged_iff_lipschitzWith_add_smul_sub`). Here the inequality is the
definition, which makes sense in every normed group. -/
def IsAveraged (α : ℝ) (T : E → E) : Prop :=
  α ∈ Set.Ioo 0 1 ∧
    ∀ u v, ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - (1 - α) / α * ‖u - T u - (v - T v)‖ ^ 2

/-- The unfolding of `ConvexAnalysis.IsAveraged`. -/
theorem isAveraged_iff : IsAveraged α T ↔ α ∈ Set.Ioo 0 1 ∧
    ∀ u v, ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - (1 - α) / α * ‖u - T u - (v - T v)‖ ^ 2 :=
  Iff.rfl

/-- The inequality of an `α`-averaged map. -/
theorem IsAveraged.norm_sub_sq_le (hT : IsAveraged α T) (u v : E) :
    ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - (1 - α) / α * ‖u - T u - (v - T v)‖ ^ 2 :=
  hT.2 u v

/-- The constant `(1 - α) / α` of an `α`-averaged map is positive. -/
theorem IsAveraged.one_sub_div_pos (hT : IsAveraged α T) : 0 < (1 - α) / α :=
  div_pos (sub_pos.2 hT.1.2) hT.1.1

/-- A map with `‖T u - T v‖² ≤ ‖u - v‖² - κ ‖(u - T u) - (v - T v)‖²`, `κ > 0`, is
`1 / (1 + κ)`-averaged. -/
theorem IsAveraged.of_norm_sub_sq_le_sub (hκ : 0 < κ)
    (hT : ∀ u v, ‖T u - T v‖ ^ 2 ≤ ‖u - v‖ ^ 2 - κ * ‖u - T u - (v - T v)‖ ^ 2) :
    IsAveraged (1 + κ)⁻¹ T := by
  have h1 : (0 : ℝ) < 1 + κ := by linarith
  refine ⟨⟨inv_pos.2 h1, inv_lt_one_of_one_lt₀ (by linarith)⟩, fun u v ↦ ?_⟩
  have e : (1 - (1 + κ)⁻¹) / (1 + κ)⁻¹ = κ := by
    field_simp
    ring
  rw [e]
  exact hT u v

/-- An `α`-averaged map is `β`-averaged for `α ≤ β < 1`. -/
theorem IsAveraged.mono (hT : IsAveraged α T) (hαβ : α ≤ β) (hβ : β < 1) : IsAveraged β T := by
  have hα := hT.1.1
  have hβ0 : 0 < β := hα.trans_le hαβ
  have hc : (1 - β) / β ≤ (1 - α) / α := by
    rw [div_le_div_iff₀ hβ0 hα]
    nlinarith
  refine ⟨⟨hβ0, hβ⟩, fun u v ↦ (hT.2 u v).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u - T u - (v - T v)‖)]

/-- An averaged map is nonexpansive [BC, Remark 4.34 (i)][BC]. -/
theorem IsAveraged.lipschitzWith (hT : IsAveraged α T) : LipschitzWith 1 T :=
  lipschitzWith_of_norm_sub_sq_le_sub hT.one_sub_div_pos.le hT.2

end Normed

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R Q : E → E} {α β : ℝ}

/-- `R` is **`α`-averaged in norm form**, `α ∈ [0, 1]`:
`‖(R x - R y) - (1 - α) (x - y)‖ ≤ α ‖x - y‖`. For `α > 0` this says that
`R = (1 - α) id + α Q` with a nonexpansive `Q` (`ConvexAnalysis.IsNormAveraged.exists_eq`,
`ConvexAnalysis.isNormAveraged_one_sub_smul_add_smul`), the definition of
[BC, Definition 4.33][BC] without the inner product; for `α = 0` it says that `R` is a translation
(`ConvexAnalysis.isNormAveraged_zero_iff`), and for `α = 1` that `R` is nonexpansive. This is the
form in which [CombettesPesquet2020b] uses averaged activation operators. In an inner product
space and for `α ∈ (0, 1)` it is `ConvexAnalysis.IsAveraged`
(`ConvexAnalysis.IsAveraged.isNormAveraged`, `ConvexAnalysis.IsNormAveraged.isAveraged`). -/
def IsNormAveraged (α : ℝ) (R : E → E) : Prop :=
  α ∈ Set.Icc 0 1 ∧ ∀ x y, ‖R x - R y - (1 - α) • (x - y)‖ ≤ α * ‖x - y‖

/-- The unfolding of `ConvexAnalysis.IsNormAveraged`. -/
theorem isNormAveraged_iff : IsNormAveraged α R ↔ α ∈ Set.Icc 0 1 ∧
    ∀ x y, ‖R x - R y - (1 - α) • (x - y)‖ ≤ α * ‖x - y‖ :=
  Iff.rfl

/-- The inequality of a map that is `α`-averaged in norm form. -/
theorem IsNormAveraged.norm_sub_sub_smul_le (h : IsNormAveraged α R) (x y : E) :
    ‖R x - R y - (1 - α) • (x - y)‖ ≤ α * ‖x - y‖ :=
  h.2 x y

/-- A map that is averaged in norm form is nonexpansive. -/
theorem IsNormAveraged.lipschitzWith (h : IsNormAveraged α R) : LipschitzWith 1 R :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    calc ‖R x - R y‖ = ‖(R x - R y - (1 - α) • (x - y)) + (1 - α) • (x - y)‖ := by
          rw [sub_add_cancel]
      _ ≤ α * ‖x - y‖ + (1 - α) * ‖x - y‖ := by
          refine (norm_add_le _ _).trans (add_le_add (h.2 x y) ?_)
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h.1.2)]
      _ = ‖x - y‖ := by ring

/-- `1`-averaged in norm form means nonexpansive. -/
theorem isNormAveraged_one_iff : IsNormAveraged 1 R ↔ LipschitzWith 1 R := by
  refine ⟨IsNormAveraged.lipschitzWith, fun hR ↦ ⟨⟨zero_le_one, le_rfl⟩, fun x y ↦ ?_⟩⟩
  simpa [dist_eq_norm] using hR.dist_le_mul x y

/-- `0`-averaged in norm form means a translation `x ↦ x + c`. -/
theorem isNormAveraged_zero_iff : IsNormAveraged 0 R ↔ ∃ c, ∀ x, R x = x + c := by
  constructor
  · intro h
    refine ⟨R 0, fun x ↦ ?_⟩
    have := h.2 x 0
    simp only [sub_zero, one_smul, zero_mul, norm_le_zero_iff] at this
    rw [sub_sub, sub_eq_zero] at this
    rw [this, add_comm]
  · rintro ⟨c, hc⟩
    refine ⟨⟨le_rfl, zero_le_one⟩, fun x y ↦ ?_⟩
    simp [hc]

/-- An `α`-averaged map in norm form is `β`-averaged for `α ≤ β ≤ 1`. -/
theorem IsNormAveraged.mono (h : IsNormAveraged α R) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    IsNormAveraged β R := by
  refine ⟨⟨h.1.1.trans hαβ, hβ⟩, fun x y ↦ ?_⟩
  calc ‖R x - R y - (1 - β) • (x - y)‖ =
        ‖(R x - R y - (1 - α) • (x - y)) + (β - α) • (x - y)‖ := by congr 1; module
    _ ≤ α * ‖x - y‖ + (β - α) * ‖x - y‖ := by
        refine (norm_add_le _ _).trans (add_le_add (h.2 x y) ?_)
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hαβ)]
    _ = β * ‖x - y‖ := by ring

/-- Averagedness in norm form is invariant under translation of the argument, `x ↦ R (x + b)`. -/
theorem IsNormAveraged.comp_add_right (h : IsNormAveraged α R) (b : E) :
    IsNormAveraged α fun x ↦ R (x + b) := by
  refine ⟨h.1, fun x y ↦ ?_⟩
  simpa only [add_sub_add_right_eq_sub] using h.2 (x + b) (y + b)

/-- For `α > 0`, an `α`-averaged map in norm form is `(1 - α) id + α Q` with a nonexpansive `Q`,
namely `Q = id + α⁻¹ (R - id)`. -/
theorem IsNormAveraged.exists_eq (h : IsNormAveraged α R) (hα : 0 < α) :
    ∃ Q : E → E, LipschitzWith 1 Q ∧ ∀ x, R x = (1 - α) • x + α • Q x := by
  refine ⟨fun x ↦ x + α⁻¹ • (R x - x), LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have e : x + α⁻¹ • (R x - x) - (y + α⁻¹ • (R y - y)) =
        α⁻¹ • (R x - R y - (1 - α) • (x - y)) := by
      rw [smul_sub α⁻¹ (R x - R y) ((1 - α) • (x - y)), smul_smul, mul_sub,
        inv_mul_cancel₀ hα.ne', mul_one]
      module
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα.le)]
    calc α⁻¹ * ‖R x - R y - (1 - α) • (x - y)‖ ≤ α⁻¹ * (α * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (h.2 x y) (inv_nonneg.2 hα.le)
      _ = ‖x - y‖ := by field_simp
  · rw [smul_add, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    module

/-- `(1 - α) id + α Q` with a nonexpansive `Q` and `α ∈ [0, 1]` is `α`-averaged in norm form. -/
theorem isNormAveraged_one_sub_smul_add_smul (hα : α ∈ Set.Icc 0 1) (hQ : LipschitzWith 1 Q) :
    IsNormAveraged α fun x ↦ (1 - α) • x + α • Q x := by
  refine ⟨hα, fun x y ↦ ?_⟩
  have e : (1 - α) • x + α • Q x - ((1 - α) • y + α • Q y) - (1 - α) • (x - y) =
      α • (Q x - Q y) := by module
  rw [e, norm_smul, Real.norm_of_nonneg hα.1]
  refine mul_le_mul_of_nonneg_left ?_ hα.1
  simpa [dist_eq_norm] using hQ.dist_le_mul x y

end NormedSpace

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T R : H → H} {α L : ℝ}

/-- `‖(1 - t) u + t v‖² = (1 - t) ‖u‖² + t ‖v‖² - t (1 - t) ‖u - v‖²`
[BC, Corollary 2.15][BC]. -/
theorem norm_one_sub_smul_add_smul_sq (t : ℝ) (u v : H) :
    ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- If `‖u‖² ≤ L ⟪u, v⟫` with `L ≥ 0`, then `‖u‖ ≤ L ‖v‖` (Cauchy–Schwarz). Applied to
`u = B x - B y` and `v = x - y`: a `1 / L`-cocoercive operator `B` is `L`-Lipschitz. For `L = 1`
this is `ConvexAnalysis.norm_le_norm_of_norm_sq_le_inner`. -/
theorem norm_le_mul_norm_of_norm_sq_le_mul_inner {u v : H} (hL0 : 0 ≤ L)
    (h : ‖u‖ ^ 2 ≤ L * ⟪u, v⟫_ℝ) : ‖u‖ ≤ L * ‖v‖ := by
  have h2 := real_inner_le_norm u v
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have h3 : ‖u‖ ^ 2 ≤ ‖u‖ * (L * ‖v‖) := by nlinarith
  rw [sq] at h3
  exact le_of_mul_le_mul_left h3 h0

/-- If `‖a‖² ≤ ⟪a, b⟫`, then `‖a‖ ≤ ‖b‖`: the inequality of a firmly nonexpansive map implies
nonexpansiveness. The case `L = 1` of
`ConvexAnalysis.norm_le_mul_norm_of_norm_sq_le_mul_inner`. -/
theorem norm_le_norm_of_norm_sq_le_inner {a b : H} (h : ‖a‖ ^ 2 ≤ ⟪a, b⟫_ℝ) : ‖a‖ ≤ ‖b‖ := by
  simpa using norm_le_mul_norm_of_norm_sq_le_mul_inner zero_le_one (by simpa using h)

/-- `‖a‖² ≤ ⟪a, b⟫` iff `‖b - a‖² ≤ ⟪b - a, b⟫`: with `a = T u - T v` and `b = u - v`, the
inequality of a firmly nonexpansive map holds for `T` iff it holds for `id - T`. -/
theorem norm_sq_le_inner_iff_norm_sub_sq_le_inner {a b : H} :
    ‖a‖ ^ 2 ≤ ⟪a, b⟫_ℝ ↔ ‖b - a‖ ^ 2 ≤ ⟪b - a, b⟫_ℝ := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm b a]
  constructor <;> intro h <;> linarith

/-- An `α`-averaged map is a relaxation of a nonexpansive map: `R = id + α⁻¹ (T - id)` is
nonexpansive, so `T = (1 - α) id + α R` [BC, Proposition 4.35][BC]. -/
theorem IsAveraged.lipschitzWith_add_smul_sub (hT : IsAveraged α T) :
    LipschitzWith 1 fun u ↦ u + α⁻¹ • (T u - u) := by
  set κ := (1 - α) / α
  have hκ : 0 ≤ κ := hT.one_sub_div_pos.le
  have e : α⁻¹ = 1 + κ := by
    simp only [κ]
    field_simp [hT.1.1.ne']
    ring
  rw [e]
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h := hT.2 u v
  have e1 : T u - T v = (u - v) + (T u - u - (T v - v)) := by abel
  have e2 : u - T u - (v - T v) = -(T u - u - (T v - v)) := by abel
  have e3 : u + (1 + κ) • (T u - u) - (v + (1 + κ) • (T v - v)) =
      (u - v) + (1 + κ) • (T u - u - (T v - v)) := by module
  rw [e1, e2, norm_neg, norm_add_sq_real] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [e3, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_of_nonneg (by linarith)]
  -- `2 ⟪u - v, d⟫ ≤ -(1 + κ) ‖d‖²` for `d = (T u - u) - (T v - v)`
  have h2 : 2 * ⟪u - v, T u - u - (T v - v)⟫_ℝ ≤ -(1 + κ) * ‖T u - u - (T v - v)‖ ^ 2 := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + κ by linarith)]

/-- An `α`-averaged map `T = (1 - α) id + α R` with nonexpansive `R` satisfies
`‖(T u - T v) - (1 - α) (u - v)‖ ≤ α ‖u - v‖`, the form used by the Lipschitz bounds for
layered networks [CombettesPesquet2020b]. -/
theorem IsAveraged.norm_sub_sub_smul_le (hT : IsAveraged α T) (u v : H) :
    ‖T u - T v - (1 - α) • (u - v)‖ ≤ α * ‖u - v‖ := by
  have h := hT.lipschitzWith_add_smul_sub.dist_le_mul u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
  have e : T u - T v - (1 - α) • (u - v) =
      α • (u + α⁻¹ • (T u - u) - (v + α⁻¹ • (T v - v))) := by
    rw [show u + α⁻¹ • (T u - u) - (v + α⁻¹ • (T v - v)) =
        (u - v) + α⁻¹ • (T u - u - (T v - v)) by module, smul_add, smul_smul,
      mul_inv_cancel₀ hT.1.1.ne', one_smul]
    module
  rw [e, norm_smul, Real.norm_of_nonneg hT.1.1.le]
  exact mul_le_mul_of_nonneg_left h hT.1.1.le

/-- The composition `T₁ ∘ T₂` of an `α₁`-averaged map and an `α₂`-averaged map is
`(α₁ + α₂ - 2 α₁ α₂) / (1 - α₁ α₂)`-averaged [BC, Proposition 4.44][BC]. -/
theorem IsAveraged.comp {T₁ T₂ : H → H} {α₁ α₂ : ℝ} (h₁ : IsAveraged α₁ T₁)
    (h₂ : IsAveraged α₂ T₂) :
    IsAveraged ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) (T₁ ∘ T₂) := by
  set κ₁ := (1 - α₁) / α₁
  set κ₂ := (1 - α₂) / α₂
  have hκ₁ : 0 < κ₁ := h₁.one_sub_div_pos
  have hκ₂ : 0 < κ₂ := h₂.one_sub_div_pos
  have hκ : 0 < κ₁ * κ₂ / (κ₁ + κ₂) := by positivity
  have h := IsAveraged.of_norm_sub_sq_le_sub hκ (T := T₁ ∘ T₂) fun u v ↦ by
    set a := T₂ u - T₁ (T₂ u) - (T₂ v - T₁ (T₂ v))
    set b := u - T₂ u - (v - T₂ v)
    have e : u - (T₁ ∘ T₂) u - (v - (T₁ ∘ T₂) v) = a + b := by
      simp only [Function.comp_apply, a, b]
      abel
    have h1 := h₁.2 (T₂ u) (T₂ v)
    have h2 := h₂.2 u v
    -- `(κ₁ + κ₂) (κ₁ ‖a‖² + κ₂ ‖b‖²) - κ₁ κ₂ ‖a + b‖² = ‖κ₁ a - κ₂ b‖² ≥ 0`
    have key : κ₁ * κ₂ / (κ₁ + κ₂) * ‖a + b‖ ^ 2 ≤ κ₁ * ‖a‖ ^ 2 + κ₂ * ‖b‖ ^ 2 := by
      have hsq := sq_nonneg ‖κ₁ • a - κ₂ • b‖
      rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_of_nonneg hκ₁.le, Real.norm_of_nonneg hκ₂.le] at hsq
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), norm_add_sq_real]
      nlinarith
    rw [e, Function.comp_apply, Function.comp_apply]
    linarith
  have hα : (1 + κ₁ * κ₂ / (κ₁ + κ₂))⁻¹ = (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂) := by
    have ha₁ := h₁.1
    have ha₂ := h₂.1
    have h0 : 0 < 1 - α₁ * α₂ := by nlinarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
    have h0' : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by nlinarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
    have hk : κ₁ * κ₂ / (κ₁ + κ₂) = (1 - α₁) * (1 - α₂) / (α₁ + α₂ - 2 * α₁ * α₂) := by
      simp only [κ₁, κ₂]
      rw [div_add_div _ _ ha₁.1.ne' ha₂.1.ne', div_mul_div_comm, div_div_div_cancel_right₀
        (mul_ne_zero ha₁.1.ne' ha₂.1.ne')]
      congr 1
      ring
    rw [hk, one_add_div h0'.ne', inv_div]
    congr 1
    ring
  rwa [hα] at h

/-- A convex combination `(1 - α) id + α R` of the identity and a nonexpansive map `R`, with
`α ∈ (0, 1)`, is `α`-averaged [BC, Definition 4.33][BC]. -/
theorem isAveraged_one_sub_smul_add_smul (hR : LipschitzWith 1 R)
    (hα : α ∈ Set.Ioo 0 1) : IsAveraged α fun u ↦ (1 - α) • u + α • R u := by
  refine ⟨hα, fun u v ↦ ?_⟩
  have e1 : (1 - α) • u + α • R u - ((1 - α) • v + α • R v) =
      (1 - α) • (u - v) + α • (R u - R v) := by module
  have e2 : u - ((1 - α) • u + α • R u) - (v - ((1 - α) • v + α • R v)) =
      α • (u - v - (R u - R v)) := by module
  rw [e1, e2, norm_one_sub_smul_add_smul_sq, norm_smul, mul_pow, Real.norm_of_nonneg hα.1.le]
  have hb : ‖R u - R v‖ ≤ ‖u - v‖ := by
    simpa [dist_eq_norm] using hR.dist_le_mul u v
  have hb2 : α * ‖R u - R v‖ ^ 2 ≤ α * ‖u - v‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hα.1.le
  have e3 : (1 - α) / α * (α ^ 2 * ‖u - v - (R u - R v)‖ ^ 2) =
      α * (1 - α) * ‖u - v - (R u - R v)‖ ^ 2 := by
    field_simp [hα.1.ne']
  rw [e3]
  linarith

/-- **Averaged maps** [BC, Proposition 4.35][BC]: in an inner product space, `T` is `α`-averaged
iff `α ∈ (0, 1)` and `id + α⁻¹ (T - id)` is nonexpansive, that is iff `T = (1 - α) id + α R` with
a nonexpansive `R` (`ConvexAnalysis.isAveraged_one_sub_smul_add_smul`). -/
theorem isAveraged_iff_lipschitzWith_add_smul_sub :
    IsAveraged α T ↔ α ∈ Set.Ioo 0 1 ∧ LipschitzWith 1 fun u ↦ u + α⁻¹ • (T u - u) := by
  refine ⟨fun hT ↦ ⟨hT.1, hT.lipschitzWith_add_smul_sub⟩, fun ⟨hα, hR⟩ ↦ ?_⟩
  have e : (fun u ↦ (1 - α) • u + α • (u + α⁻¹ • (T u - u))) = T := by
    funext u
    rw [smul_add, smul_smul, mul_inv_cancel₀ hα.1.ne', one_smul]
    module
  simpa only [e] using isAveraged_one_sub_smul_add_smul hR hα

/-- An `α`-averaged map is `α`-averaged in norm form. -/
theorem IsAveraged.isNormAveraged (hT : IsAveraged α T) : IsNormAveraged α T :=
  ⟨Set.Ioo_subset_Icc_self hT.1, hT.norm_sub_sub_smul_le⟩

/-- For `α ∈ (0, 1)`, averagedness in norm form is `ConvexAnalysis.IsAveraged`. -/
theorem IsNormAveraged.isAveraged (hT : IsNormAveraged α T) (hα : α ∈ Set.Ioo 0 1) :
    IsAveraged α T := by
  obtain ⟨Q, hQ, hTQ⟩ := hT.exists_eq hα.1
  have e : T = fun u ↦ (1 - α) • u + α • Q u := funext hTQ
  rw [e]
  exact isAveraged_one_sub_smul_add_smul hQ hα

/-- A map `T` is **firmly nonexpansive** [BC, Definition 4.1][BC] if
`‖T u - T v‖² ≤ ⟪T u - T v, u - v⟫` for all `u` and `v`. The definition here is this equivalent
form [BC, Proposition 4.4 (iv)][BC] of the inequality
`‖T u - T v‖² + ‖(u - T u) - (v - T v)‖² ≤ ‖u - v‖²` of [BC]. Examples are `prox f`
(`ConvexAnalysis.ConvexFun.isFirmlyNonexpansive_prox`) and the resolvent of a maximal monotone
operator (`ConvexAnalysis.IsMaximalMonotone.isFirmlyNonexpansive_resolventMap`); conversely,
every firmly nonexpansive `T : H → H` is the resolvent of the maximal monotone operator
`T⁻¹ - id` (`ConvexAnalysis.IsFirmlyNonexpansive.isMaximalMonotone_inv_sub`, in
`EquilibriumNetwork.lean`). -/
def IsFirmlyNonexpansive (T : H → H) : Prop :=
  ∀ u v, ‖T u - T v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫_ℝ

/-- The unfolding of `ConvexAnalysis.IsFirmlyNonexpansive`. -/
theorem isFirmlyNonexpansive_iff :
    IsFirmlyNonexpansive T ↔ ∀ u v, ‖T u - T v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫_ℝ :=
  Iff.rfl

/-- A firmly nonexpansive map is `1 / 2`-averaged:
`‖T u - T v‖² ≤ ‖u - v‖² - ‖(u - T u) - (v - T v)‖²` [BC, Remark 4.34 (iii)][BC]. -/
theorem IsFirmlyNonexpansive.isAveraged (hT : IsFirmlyNonexpansive T) : IsAveraged (1 / 2) T := by
  refine ⟨by norm_num, fun u v ↦ ?_⟩
  rw [show (1 - 1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, one_mul]
  have e : u - T u - (v - T v) = (u - v) - (T u - T v) := by abel
  rw [e, norm_sub_sq_real (u - v), real_inner_comm (T u - T v)]
  linarith [hT u v]

/-- The firmly nonexpansive maps are the `1 / 2`-averaged maps [BC, Remark 4.34 (iii)][BC]. -/
theorem isFirmlyNonexpansive_iff_isAveraged_half :
    IsFirmlyNonexpansive T ↔ IsAveraged (1 / 2) T := by
  refine ⟨IsFirmlyNonexpansive.isAveraged, fun hT u v ↦ ?_⟩
  have h := hT.2 u v
  rw [show (1 - 1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, one_mul,
    show u - T u - (v - T v) = (u - v) - (T u - T v) by abel, norm_sub_sq_real (u - v),
    real_inner_comm (T u - T v)] at h
  linarith

/-- An `α`-averaged map with `α ≤ 1 / 2` is firmly nonexpansive [BC, Remark 4.37][BC]. -/
theorem IsAveraged.isFirmlyNonexpansive (hT : IsAveraged α T) (hα : α ≤ 1 / 2) :
    IsFirmlyNonexpansive T :=
  isFirmlyNonexpansive_iff_isAveraged_half.2 (hT.mono hα (by norm_num))

/-- A firmly nonexpansive map is nonexpansive. -/
theorem IsFirmlyNonexpansive.lipschitzWith (hT : IsFirmlyNonexpansive T) : LipschitzWith 1 T :=
  hT.isAveraged.lipschitzWith

/-- `T` is firmly nonexpansive iff `id - T` is [BC, Proposition 4.4][BC]. -/
theorem isFirmlyNonexpansive_id_sub_iff :
    IsFirmlyNonexpansive (fun u ↦ u - T u) ↔ IsFirmlyNonexpansive T := by
  refine forall₂_congr fun u v ↦ ?_
  rw [show u - T u - (v - T v) = (u - v) - (T u - T v) by abel,
    ← norm_sq_le_inner_iff_norm_sub_sq_le_inner]

/-- If `T` is firmly nonexpansive, so is `id - T` [BC, Proposition 4.4][BC]. -/
theorem IsFirmlyNonexpansive.id_sub (hT : IsFirmlyNonexpansive T) :
    IsFirmlyNonexpansive fun u ↦ u - T u :=
  isFirmlyNonexpansive_id_sub_iff.2 hT

/-- For a firmly nonexpansive `T`, the reflection `2 T - id` is nonexpansive
[BC, Proposition 4.4][BC]: the case `α = 1 / 2` of
`ConvexAnalysis.IsAveraged.lipschitzWith_add_smul_sub`. -/
theorem IsFirmlyNonexpansive.lipschitzWith_two_smul_sub (hT : IsFirmlyNonexpansive T) :
    LipschitzWith 1 fun y ↦ (2 : ℝ) • T y - y := by
  have e : (fun y ↦ (2 : ℝ) • T y - y) = fun u ↦ u + (1 / 2 : ℝ)⁻¹ • (T u - u) := by
    funext u
    rw [one_div, inv_inv]
    module
  rw [e]
  exact hT.isAveraged.lipschitzWith_add_smul_sub

end Hilbert

end ConvexAnalysis
