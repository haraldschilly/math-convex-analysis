/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ClarkeOuterChain
public import ConvexAnalysis.Ekeland
public import ConvexAnalysis.ExactPenalization
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The residual of a constraint system and approximate multipliers

For constraints `g i y ≤ 0` (`i : ι`) and `h j y = 0` (`j : κ`), finitely many, the residual at `y`
is the Euclidean norm of the positive parts of the `g i y` and of the `h j y`. If a point of `C`
violates the constraints and nearly minimizes the residual over `C`, then the gradient of the
residual gives multipliers of norm `1`. This is the common core of the multiplier rule
(`ClarkeMultiplierRule.lean`), where the objective is one more inequality, and of regularity
theorems for constraint systems, where there is no objective.

## Main definitions

* `ConvexAnalysis.constraintResidual`: the residual, a function on `EuclideanSpace ℝ (ι ⊕ κ)`.
* `ConvexAnalysis.constraintMap g h`: the map `y ↦ (g y, h y)` into that space.

## Main statements

* `ConvexAnalysis.lipschitzWith_constraintResidual`,
  `ConvexAnalysis.constraintResidual_constraintMap_eq_zero_iff`: the residual is Lipschitz with
  constant `1` and vanishes exactly where the constraints hold.
* `ConvexAnalysis.max_zero_le_constraintResidual`, `ConvexAnalysis.abs_le_constraintResidual`,
  `ConvexAnalysis.constraintResidual_le_sqrt_card_mul`, `ConvexAnalysis.constraintResidual_le_sum`,
  `ConvexAnalysis.sum_le_sqrt_card_mul_constraintResidual`: comparison with the maximum and the sum
  of the violations; `ConvexAnalysis.exists_norm_eq_constraintResidual`,
  `ConvexAnalysis.constraintResidual_le_norm_sub`: it is the norm of the smallest correction.
* `ConvexAnalysis.exists_approx_multiplier_of_isLocalMinOn`: **the approximate multiplier rule** at
  a point that violates the constraints.
* `ConvexAnalysis.exists_residual_eq_zero_or_approx_multiplier`: near a point with a small residual
  there is a point that satisfies the (perturbed) constraints or has an approximate multiplier.
* `ConvexAnalysis.exists_multiplier_of_tendsto`: approximate unit multipliers at points `u a → x`
  give a unit multiplier at `x`.

## Implementation notes

The Euclidean norm on the constraints is used because it is differentiable away from `0`: where the
residual is positive, it is strictly differentiable with a unit gradient, although the maximum of
its components is not. By `ClarkeOuterChain.lean` the residual can then be replaced by its
linearization, which is a weighted sum of the constraints; so one generalized gradient of the whole
sum appears, not a sum of generalized gradients. The set `C` enters through exact penalization
(`ExactPenalization.lean`).

"Critical up to `σ`" is the inequality `0 ≤ L°(u; v) + σ ‖v‖` for all `v`. Completeness is assumed
only for the part of `C` in a ball, and `E` is any normed space.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Section 6.1.

## Tags

constraint system, residual, multipliers, Ekeland's variational principle, exact penalization,
Clarke generalized gradient
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal InnerProductSpace

namespace ConvexAnalysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The residual -/

section Residual

/-- **The residual** of a value `w` of the constraints: the Euclidean norm of the positive parts of
the inequality components `w (.inl i)` and of the equality components `w (.inr j)`. -/
noncomputable def constraintResidual (w : EuclideanSpace ℝ (ι ⊕ κ)) : ℝ :=
  √(∑ i, max (w (.inl i)) 0 ^ 2 + ∑ j, w (.inr j) ^ 2)

/-- The vector whose norm is the residual: positive parts at the inequalities. -/
private noncomputable def residualVec (w : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ max (w (.inl i)) 0) fun j ↦ w (.inr j))

private theorem norm_residualVec (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    ‖residualVec w‖ = constraintResidual w := by
  simp [EuclideanSpace.norm_eq, constraintResidual, residualVec, Fintype.sum_sum_type]

private theorem lipschitzWith_residualVec :
    LipschitzWith 1 (residualVec : EuclideanSpace ℝ (ι ⊕ κ) → _) := by
  refine LipschitzWith.of_dist_le_mul fun w z ↦ ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun c _ ↦ ?_)
  gcongr
  rcases c with i | j
  · simpa [residualVec, Real.dist_eq] using abs_max_sub_max_le_abs (w (.inl i)) (z (.inl i)) 0
  · simp [residualVec]

/-- The residual is nonnegative. -/
theorem constraintResidual_nonneg (w : EuclideanSpace ℝ (ι ⊕ κ)) : 0 ≤ constraintResidual w :=
  Real.sqrt_nonneg _

/-- The residual vanishes if and only if the inequality components are nonpositive and the equality
components are zero. -/
theorem constraintResidual_eq_zero_iff {w : EuclideanSpace ℝ (ι ⊕ κ)} :
    constraintResidual w = 0 ↔ (∀ i, w (.inl i) ≤ 0) ∧ ∀ j, w (.inr j) = 0 := by
  rw [← norm_residualVec, norm_eq_zero]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun h ↦ ?_⟩
  · simpa [residualVec] using congrArg (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ z (.inl i)) h
  · simpa [residualVec] using congrArg (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ z (.inr j)) h
  · ext (i | j)
    · simpa [residualVec] using h.1 i
    · simpa [residualVec] using h.2 j

/-- The residual is the norm of the smallest correction: some `d` with `‖d‖ = constraintResidual w`
moves `w` to values `w + d` that satisfy the constraints. No shorter `d` does
(`ConvexAnalysis.constraintResidual_le_norm_sub`). -/
theorem exists_norm_eq_constraintResidual (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    ∃ d : EuclideanSpace ℝ (ι ⊕ κ),
      ‖d‖ = constraintResidual w ∧ constraintResidual (w + d) = 0 := by
  refine ⟨-residualVec w, by rw [norm_neg, norm_residualVec],
    constraintResidual_eq_zero_iff.2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simp [residualVec]
  · simp [residualVec]

/-! ### Comparison with the maximum and the sum of the violations -/

/-- The violation of an inequality is at most the residual. -/
theorem max_zero_le_constraintResidual (w : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    max (w (.inl i)) 0 ≤ constraintResidual w := by
  rw [← norm_residualVec]
  exact (le_abs_self _).trans (PiLp.norm_apply_le (residualVec w) (.inl i))

/-- The violation of an equality is at most the residual. -/
theorem abs_le_constraintResidual (w : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    |w (.inr j)| ≤ constraintResidual w := by
  rw [← norm_residualVec]
  exact PiLp.norm_apply_le (residualVec w) (.inr j)

/-- If all violations are at most `M`, then the residual is at most `√n * M` for `n` constraints. -/
theorem constraintResidual_le_sqrt_card_mul {w : EuclideanSpace ℝ (ι ⊕ κ)} {M : ℝ} (hM : 0 ≤ M)
    (hι : ∀ i, w (.inl i) ≤ M) (hκ : ∀ j, |w (.inr j)| ≤ M) :
    constraintResidual w ≤ √(Fintype.card ι + Fintype.card κ) * M := by
  rw [constraintResidual, Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), add_mul]
  refine add_le_add ((Finset.sum_le_card_nsmul _ _ (M ^ 2) fun i _ ↦ ?_).trans_eq (by simp))
    ((Finset.sum_le_card_nsmul _ _ (M ^ 2) fun j _ ↦ ?_).trans_eq (by simp))
  · exact pow_le_pow_left₀ (le_max_right _ _) (max_le (hι i) hM) 2
  · exact sq_le_sq.2 ((hκ j).trans (le_abs_self M))

/-- The residual is at most the sum of the violations. -/
theorem constraintResidual_le_sum (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    constraintResidual w ≤ ∑ i, max (w (.inl i)) 0 + ∑ j, |w (.inr j)| := by
  have h1 : 0 ≤ ∑ i, max (w (.inl i)) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have h2 : 0 ≤ ∑ j, |w (.inr j)| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have h3 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i ↦ max (w (.inl i)) 0) fun i _ ↦ le_max_right _ _
  have h4 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun j ↦ |w (.inr j)|) fun j _ ↦ abs_nonneg _
  simp only [sq_abs] at h4
  rw [constraintResidual, Real.sqrt_le_left (add_nonneg h1 h2)]
  nlinarith [mul_nonneg h1 h2]

/-- The sum of the violations of `n` constraints is at most `√n` times the residual. -/
theorem sum_le_sqrt_card_mul_constraintResidual (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    ∑ i, max (w (.inl i)) 0 + ∑ j, |w (.inr j)| ≤
      √(Fintype.card ι + Fintype.card κ) * constraintResidual w := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := Sum.elim (fun i ↦ max (w (.inl i)) 0) fun j ↦ |w (.inr j)|)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sq_abs, Finset.card_univ,
    Fintype.card_sum, Nat.cast_add] at h
  rw [constraintResidual, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le h

/-! ### Lipschitz continuity and the gradient of the residual -/

/-- The residual is Lipschitz with constant `1` for the Euclidean norm. -/
theorem lipschitzWith_constraintResidual :
    LipschitzWith 1 (constraintResidual : EuclideanSpace ℝ (ι ⊕ κ) → ℝ) := by
  have h := lipschitzWith_one_norm.comp (lipschitzWith_residualVec (ι := ι) (κ := κ))
  rwa [one_mul, show norm ∘ residualVec = constraintResidual from funext norm_residualVec] at h

/-- The residual of `w` is at most the distance from `w` to any value `z` that satisfies the
constraints. -/
theorem constraintResidual_le_norm_sub {w z : EuclideanSpace ℝ (ι ⊕ κ)}
    (hz : constraintResidual z = 0) : constraintResidual w ≤ ‖w - z‖ := by
  have h := lipschitzWith_constraintResidual.dist_le_mul w z
  rw [hz, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, dist_eq_norm] at h
  exact (le_abs_self _).trans h

/-- The residual is at most the norm. -/
theorem constraintResidual_le_norm (w : EuclideanSpace ℝ (ι ⊕ κ)) : constraintResidual w ≤ ‖w‖ := by
  simpa using constraintResidual_le_norm_sub (w := w) (z := 0)
    (constraintResidual_eq_zero_iff.2 (by simp))

/-- The square of the residual is strictly differentiable. -/
private theorem hasStrictFDerivAt_norm_residualVec_sq (w : EuclideanSpace ℝ (ι ⊕ κ)) :
    HasStrictFDerivAt (fun z ↦ ‖residualVec z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (residualVec w)) w := by
  have h : ∀ w : EuclideanSpace ℝ (ι ⊕ κ),
      HasFDerivAt (fun z ↦ ‖residualVec z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (residualVec w)) w := by
    intro w
    refine .of_isLittleO (Asymptotics.IsBigO.trans_isLittleO (g := fun z ↦ ‖z - w‖ ^ 2)
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)) ?_)
    · have e : ‖residualVec z‖ ^ 2 - ‖residualVec w‖ ^ 2 -
          ((2 : ℝ) • innerSL ℝ (residualVec w)) (z - w) =
          ∑ c, (residualVec z c ^ 2 - residualVec w c ^ 2 -
            2 * (residualVec w c * (z c - w c))) := by
        simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.sum_sub_distrib,
          Finset.mul_sum, mul_add, mul_comm]
      have hc : ∀ c, |residualVec z c ^ 2 - residualVec w c ^ 2 -
          2 * (residualVec w c * (z c - w c))| ≤ (z c - w c) ^ 2 := by
        rintro (i | j)
        · simp only [residualVec, Sum.elim_inl]
          rw [abs_le]
          rcases le_total (z (.inl i)) 0 with hz | hz <;>
            rcases le_total (w (.inl i)) 0 with hw | hw <;>
            simp only [max_eq_left, max_eq_right, hz, hw] <;>
            constructor <;> nlinarith
        · simp only [residualVec, Sum.elim_inr]
          rw [abs_le]
          constructor <;> nlinarith
      rw [e, one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        EuclideanSpace.norm_sq_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      simpa using hc c
    · have h1 := (Asymptotics.isLittleO_norm_pow_id (E' := EuclideanSpace ℝ (ι ⊕ κ))
        one_lt_two).comp_tendsto (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 w)))
      exact h1
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall h)
    (((innerSL ℝ).continuous.comp lipschitzWith_residualVec.continuous).const_smul
      (2 : ℝ)).continuousAt

/-- Where it is positive, the residual is strictly differentiable; its gradient is a unit vector. -/
private theorem hasStrictFDerivAt_constraintResidual {w : EuclideanSpace ℝ (ι ⊕ κ)}
    (hw : 0 < constraintResidual w) :
    HasStrictFDerivAt constraintResidual
      (innerSL ℝ ((constraintResidual w)⁻¹ • residualVec w)) w := by
  have h := (hasStrictFDerivAt_norm_residualVec_sq w).sqrt
    (by rw [norm_residualVec]; positivity)
  simp only [norm_residualVec, Real.sqrt_sq (constraintResidual_nonneg _)] at h
  refine h.congr_fderiv ?_
  rw [map_smul, smul_smul]
  congr 1
  field_simp

end Residual

/-! ### The constraint map -/

section ConstraintMap

variable {E : Type*} {g : ι → E → ℝ} {h : κ → E → ℝ} {U : Set E} {x : E}

omit [Fintype ι] [Fintype κ] in
/-- **The constraint map** `y ↦ (g y, h y)` of the constraints `g i y ≤ 0` and `h j y = 0`, with
values in the Euclidean space over `ι ⊕ κ`. -/
def constraintMap (g : ι → E → ℝ) (h : κ → E → ℝ) (y : E) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim (g · y) (h · y))

omit [Fintype ι] [Fintype κ] in
/-- The inequality components of the constraint map. -/
@[simp]
theorem constraintMap_inl (g : ι → E → ℝ) (h : κ → E → ℝ) (y : E) (i : ι) :
    constraintMap g h y (.inl i) = g i y :=
  rfl

omit [Fintype ι] [Fintype κ] in
/-- The equality components of the constraint map. -/
@[simp]
theorem constraintMap_inr (g : ι → E → ℝ) (h : κ → E → ℝ) (y : E) (j : κ) :
    constraintMap g h y (.inr j) = h j y :=
  rfl

/-- The residual of the constraints at `y`, written out. -/
theorem constraintResidual_constraintMap (g : ι → E → ℝ) (h : κ → E → ℝ) (y : E) :
    constraintResidual (constraintMap g h y) =
      √(∑ i, max (g i y) 0 ^ 2 + ∑ j, h j y ^ 2) :=
  rfl

/-- The residual at `y` vanishes if and only if `y` satisfies the constraints. -/
theorem constraintResidual_constraintMap_eq_zero_iff {y : E} :
    constraintResidual (constraintMap g h y) = 0 ↔ (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0 := by
  simp [constraintResidual_eq_zero_iff]

variable [PseudoMetricSpace E] {K : ℝ≥0}

/-- Lipschitz continuity of the constraint map in terms of the components. -/
theorem lipschitzOnWith_constraintMap_iff :
    LipschitzOnWith K (constraintMap g h) U ↔ ∀ y ∈ U, ∀ z ∈ U,
      ∑ i, (g i y - g i z) ^ 2 + ∑ j, (h j y - h j z) ^ 2 ≤ (K * dist y z) ^ 2 := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  refine forall₂_congr fun y _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  simp [Fintype.sum_sum_type, Real.dist_eq]

/-- If the constraints are Lipschitz on `U`, then so is the constraint map; the constant is the
Euclidean norm of the constants. -/
theorem lipschitzOnWith_constraintMap {Kg : ι → ℝ≥0} {Kh : κ → ℝ≥0}
    (hg : ∀ i, LipschitzOnWith (Kg i) (g i) U) (hh : ∀ j, LipschitzOnWith (Kh j) (h j) U) :
    LipschitzOnWith (NNReal.sqrt (∑ i, Kg i ^ 2 + ∑ j, Kh j ^ 2)) (constraintMap g h) U := by
  refine lipschitzOnWith_constraintMap_iff.2 fun y hy z hz ↦ ?_
  have key : ∀ {k : ℝ≥0} {φ : E → ℝ}, LipschitzOnWith k φ U →
      (φ y - φ z) ^ 2 ≤ (k : ℝ) ^ 2 * dist y z ^ 2 := fun {k φ} hφ ↦ by
    rw [← mul_pow, ← sq_abs, ← Real.dist_eq]
    gcongr
    exact hφ.dist_le_mul y hy z hz
  rw [mul_pow, ← NNReal.coe_pow, NNReal.sq_sqrt]
  push_cast
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ key (hg i)) (Finset.sum_le_sum fun j _ ↦ key (hh j))

/-- If every constraint is Lipschitz near `x`, then so is the constraint map. -/
theorem exists_lipschitzOnWith_constraintMap
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (constraintMap g h) U := by
  choose Kg Ug hUg hg using hg
  choose Kh Uh hUh hh using hh
  exact ⟨_, (⋂ i, Ug i) ∩ ⋂ j, Uh j, inter_mem (iInter_mem.2 hUg) (iInter_mem.2 hUh),
    lipschitzOnWith_constraintMap
      (fun i ↦ (hg i).mono (inter_subset_left.trans (iInter_subset _ i)))
      fun j ↦ (hh j).mono (inter_subset_right.trans (iInter_subset _ j))⟩

/-- The inequality constraints inherit a Lipschitz constant of the constraint map. -/
theorem LipschitzOnWith.of_constraintMap_inl (hL : LipschitzOnWith K (constraintMap g h) U)
    (i : ι) : LipschitzOnWith K (g i) U := by
  refine .of_dist_le_mul fun y hy z hz ↦ (?_ : _ ≤ _).trans (hL.dist_le_mul y hy z hz)
  rw [dist_eq_norm, dist_eq_norm]
  exact PiLp.norm_apply_le (constraintMap g h y - constraintMap g h z) (.inl i)

/-- The equality constraints inherit a Lipschitz constant of the constraint map. -/
theorem LipschitzOnWith.of_constraintMap_inr (hL : LipschitzOnWith K (constraintMap g h) U)
    (j : κ) : LipschitzOnWith K (h j) U := by
  refine .of_dist_le_mul fun y hy z hz ↦ (?_ : _ ≤ _).trans (hL.dist_le_mul y hy z hz)
  rw [dist_eq_norm, dist_eq_norm]
  exact PiLp.norm_apply_le (constraintMap g h y - constraintMap g h z) (.inr j)

/-- A Lipschitz constant of `(f, g, h)`, with `f` as one more inequality constraint, is one of
`(g, h)`. -/
theorem LipschitzOnWith.of_constraintMap_sumElim {o : Type*} [Fintype o] {F : o → E → ℝ}
    (hL : LipschitzOnWith K (constraintMap (Sum.elim F g) h) U) :
    LipschitzOnWith K (constraintMap g h) U := by
  refine lipschitzOnWith_constraintMap_iff.2 fun y hy z hz ↦ le_trans ?_
    (lipschitzOnWith_constraintMap_iff.1 hL y hy z hz)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  gcongr
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

omit [PseudoMetricSpace E] in
/-- A weighted sum of the constraints is an inner product with the constraint map. -/
private theorem innerSL_comp_constraintMap (t : EuclideanSpace ℝ (ι ⊕ κ)) :
    innerSL ℝ t ∘ constraintMap g h =
      ∑ i, t (.inl i) • g i + ∑ j, t (.inr j) • h j := by
  ext y
  simp [PiLp.inner_apply, constraintMap, mul_comm]

/-- A weighted sum `∑ r i • g i + ∑ s j • h j` of the constraints is Lipschitz, with the Euclidean
norm of `(r, s)` times a constant of the constraint map. -/
theorem lipschitzOnWith_sum_smul_add_sum_smul (hL : LipschitzOnWith K (constraintMap g h) U)
    (r : ι → ℝ) (s : κ → ℝ) :
    LipschitzOnWith (NNReal.sqrt (∑ i, ‖r i‖₊ ^ 2 + ∑ j, ‖s j‖₊ ^ 2) * K)
      (∑ i, r i • g i + ∑ j, s j • h j) U := by
  set t : EuclideanSpace ℝ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim r s)
  have h1 := (innerSL ℝ t).lipschitzWith.comp_lipschitzOnWith hL
  rw [innerSL_comp_constraintMap] at h1
  refine h1.weaken (mul_le_mul_left (NNReal.coe_le_coe.1 ?_) K)
  rw [coe_nnNorm, innerSL_apply_norm, EuclideanSpace.norm_eq]
  simp [t, Fintype.sum_sum_type]

end ConstraintMap

/-! ### Multipliers -/

section Multipliers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ι → E → ℝ} {h : κ → E → ℝ}
  {C U : Set E} {u x : E} {K : ℝ≥0} {k σ : ℝ}

/-- **An approximate multiplier rule**, key step in the proof of [Clarke, Theorem 6.1.1][Clarke]:
let `u ∈ C` violate the constraints and minimize, locally over `C`, their residual plus `σ ‖· - u‖`.
Then some unit multiplier `(r, s)`, with `r ≥ 0` and `r i = 0` wherever `g i u ≤ 0`, makes `u`
critical up to `σ` for `∑ r i • g i + ∑ s j • h j + k • infDist · C`. Here `K` is a Lipschitz
constant of the constraint map near `u`, and `K + σ ≤ k`. The multiplier is the gradient of the
residual. -/
theorem exists_approx_multiplier_of_isLocalMinOn (hU : U ∈ 𝓝 u)
    (hL : LipschitzOnWith K (constraintMap g h) U) (hσ : 0 ≤ σ) (hk : K + σ ≤ k) (hu : u ∈ C)
    (hpos : 0 < constraintResidual (constraintMap g h u))
    (hmin : IsLocalMinOn (fun y ↦ constraintResidual (constraintMap g h y) + σ * ‖y - u‖) C u) :
    ∃ (r : ι → ℝ) (s : κ → ℝ), (∀ i, 0 ≤ r i) ∧ (∀ i, g i u ≤ 0 → r i = 0) ∧
      ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 ∧ ∀ v, 0 ≤
        clarkeDeriv (∑ i, r i • g i + ∑ j, s j • h j + k • (infDist · C)) u v +
          ((σ * ‖v‖ : ℝ) : EReal) := by
  lift σ to ℝ≥0 using hσ
  set N := constraintResidual (constraintMap g h u) with hN
  set t : EuclideanSpace ℝ (ι ⊕ κ) := N⁻¹ • residualVec (constraintMap g h u) with ht
  have hti : ∀ i, t (.inl i) = N⁻¹ * max (g i u) 0 := fun i ↦ rfl
  have htn : ‖t‖ = 1 := by
    rw [ht, norm_smul, norm_residualVec, ← hN, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']
  refine ⟨fun i ↦ t (.inl i), fun j ↦ t (.inr j), fun i ↦ ?_, fun i hi ↦ ?_, ?_, fun v ↦ ?_⟩
  · exact (mul_nonneg (inv_nonneg.2 hpos.le) (le_max_right _ _)).trans_eq (hti i).symm
  · exact (hti i).trans (by rw [max_eq_right hi, mul_zero])
  · have := EuclideanSpace.norm_sq_eq t
    rw [htn, Fintype.sum_sum_type] at this
    simpa using this.symm
  · -- exact penalization, then the chain rule for the strictly differentiable residual
    have hσL : LipschitzWith σ fun y ↦ (σ : ℝ) * ‖y - u‖ := LipschitzWith.of_dist_le_mul
      fun y z ↦ by
        rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.abs_eq]
        gcongr
        simpa [dist_eq_norm] using abs_norm_sub_norm_le (y - u) (z - u)
    have h1 := lipschitzWith_constraintResidual.comp_lipschitzOnWith hL
    rw [one_mul] at h1
    have h2 := (isLocalMin_add_mul_infDist_iff hU (h1.add hσL.lipschitzOnWith) hu
      (by simpa using hk)).2 hmin
    have h3 := clarkeDeriv_nonneg_of_isLocalMin h2 v
    have e : (fun y ↦ (constraintResidual ∘ constraintMap g h) y + (σ : ℝ) * ‖y - u‖ +
        k * infDist y C) = constraintResidual ∘ constraintMap g h +
          (k • (infDist · C) + fun y ↦ (σ : ℝ) * ‖y - u‖) := by
      ext y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, clarkeDeriv_comp_add_of_hasStrictFDerivAt_outer hU hL
      (hasStrictFDerivAt_constraintResidual hpos), innerSL_comp_constraintMap, ← add_assoc] at h3
    refine h3.trans ((clarkeDeriv_add_le univ_mem hσL.lipschitzOnWith v).trans ?_)
    gcongr
    exact clarkeDeriv_le univ_mem hσL.lipschitzOnWith v

/-- **Approximate critical points converge to critical points**: if `(r a, s a)` makes `u a`
critical up to `σ a` for the weighted constraints plus `k a • infDist · C`, and all these converge
with `σ a → 0`, then the limit point is critical for the limit multiplier. Any filter is allowed. -/
theorem zero_mem_clarkeSubdifferentialDual_of_tendsto_multiplier {α : Type*} {l : Filter α}
    [l.NeBot] (hU : U ∈ 𝓝 x) (hL : LipschitzOnWith K (constraintMap g h) U) {u : α → E}
    {σ k : α → ℝ} {r : α → ι → ℝ} {s : α → κ → ℝ} {k₀ : ℝ} {r₀ : ι → ℝ} {s₀ : κ → ℝ}
    (hu : Tendsto u l (𝓝 x)) (hσ : Tendsto σ l (𝓝 0)) (hk : Tendsto k l (𝓝 k₀))
    (hr : Tendsto r l (𝓝 r₀)) (hs : Tendsto s l (𝓝 s₀))
    (happ : ∀ v, ∀ᶠ a in l, 0 ≤
      clarkeDeriv (∑ i, r a i • g i + ∑ j, s a j • h j + k a • (infDist · C)) (u a) v +
        ((σ a * ‖v‖ : ℝ) : EReal)) :
    (0 : StrongDual ℝ E) ∈
      clarkeSubdifferentialDual (∑ i, r₀ i • g i + ∑ j, s₀ j • h j + k₀ • (infDist · C)) x := by
  refine mem_clarkeSubdifferentialDual.2 fun v ↦ ?_
  rw [zero_apply, EReal.coe_zero]
  set L₀ : E → ℝ := ∑ i, r₀ i • g i + ∑ j, s₀ j • h j + k₀ • (infDist · C)
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  induction b with
  | bot => exact absurd hb not_lt_bot
  | top => exact le_top
  | coe b =>
    -- the multipliers enter with an error that is Lipschitz with a small constant
    let e : (ι → ℝ) × (κ → ℝ) × ℝ × ℝ → ℝ := fun p ↦
      (NNReal.sqrt (∑ i, ‖p.1 i - r₀ i‖₊ ^ 2 + ∑ j, ‖p.2.1 j - s₀ j‖₊ ^ 2) * K : ℝ≥0) * ‖v‖ +
        (‖p.2.2.1 - k₀‖₊ : ℝ) * ‖v‖ + p.2.2.2 * ‖v‖
    have he : Continuous e := by fun_prop
    have he0 : e (r₀, s₀, k₀, 0) = 0 := by simp [e]
    have hlim : Tendsto (fun a ↦ b + e (r a, s a, k a, σ a)) l (𝓝 b) := by
      have := (he.tendsto (r₀, s₀, k₀, 0)).comp
        (hr.prodMk_nhds (hs.prodMk_nhds (hk.prodMk_nhds hσ)))
      rw [he0] at this
      simpa using this.const_add b
    refine EReal.coe_nonneg.2 (ge_of_tendsto hlim ?_)
    filter_upwards [happ v, hu.eventually (eventually_mem_nhds_iff.2 hU),
      hu.eventually (upperSemicontinuous_clarkeDeriv L₀ v x b hb)] with a h1 h2 h3
    have hd1 := lipschitzOnWith_sum_smul_add_sum_smul hL (fun i ↦ r a i - r₀ i) fun j ↦ s a j - s₀ j
    have hd2 : LipschitzOnWith ‖k a - k₀‖₊ ((k a - k₀) • (infDist · C)) univ := by
      have := ((lipschitzWith_smul (k a - k₀)).comp (lipschitz_infDist_pt C))
        |>.lipschitzOnWith (s := univ)
      rwa [mul_one] at this
    have e1 : ∑ i, r a i • g i + ∑ j, s a j • h j + k a • (infDist · C) =
        L₀ + (∑ i, (r a i - r₀ i) • g i + ∑ j, (s a j - s₀ j) • h j) +
          (k a - k₀) • (infDist · C) := by
      simp only [L₀, sub_smul, Finset.sum_sub_distrib]
      abel
    rw [e1] at h1
    have h4 := (clarkeDeriv_add_le (f := L₀ + _) univ_mem hd2 v).trans (add_le_add
      (clarkeDeriv_add_le (f := L₀) h2 hd1 v) le_rfl)
    have h5 := h1.trans (add_le_add_left (h4.trans (add_le_add (add_le_add h3.le
      (clarkeDeriv_le h2 hd1 v)) (clarkeDeriv_le univ_mem hd2 v))) _)
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_nonneg] at h5
    simpa only [e, add_assoc] using h5

/-- **Multipliers from approximate multipliers**: if unit multipliers `(r a, s a)` with `r a ≥ 0`
make `u a` critical up to `σ a` for the penalty factor `k a`, with `u a → x`, `σ a → 0` and `k a →
k₀`, then some unit multiplier makes `x` critical for `k₀`. The components `r i` with `i ∈ I`, for
example the constraints inactive at `x`, vanish in the limit if they vanish eventually. -/
theorem exists_multiplier_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap g h) U) {u : α → E} {σ k : α → ℝ} {k₀ : ℝ}
    {r : α → ι → ℝ} {s : α → κ → ℝ} {I : Set ι} (hu : Tendsto u l (𝓝 x))
    (hσ : Tendsto σ l (𝓝 0)) (hk : Tendsto k l (𝓝 k₀))
    (hr : ∀ i, ∀ᶠ a in l, 0 ≤ r a i) (hrI : ∀ i ∈ I, ∀ᶠ a in l, r a i = 0)
    (hrs : ∀ᶠ a in l, ∑ i, r a i ^ 2 + ∑ j, s a j ^ 2 = 1)
    (happ : ∀ v, ∀ᶠ a in l, 0 ≤
      clarkeDeriv (∑ i, r a i • g i + ∑ j, s a j • h j + k a • (infDist · C)) (u a) v +
        ((σ a * ‖v‖ : ℝ) : EReal)) :
    ∃ (r₀ : ι → ℝ) (s₀ : κ → ℝ), (∀ i, 0 ≤ r₀ i) ∧ (∀ i ∈ I, r₀ i = 0) ∧
      ∑ i, r₀ i ^ 2 + ∑ j, s₀ j ^ 2 = 1 ∧ (0 : StrongDual ℝ E) ∈
        clarkeSubdifferentialDual (∑ i, r₀ i • g i + ∑ j, s₀ j • h j + k₀ • (infDist · C)) x := by
  -- the unit multipliers cluster on the compact unit sphere
  have hn : ∀ t : EuclideanSpace ℝ (ι ⊕ κ), t ∈ sphere 0 1 ↔
      ∑ i, t (.inl i) ^ 2 + ∑ j, t (.inr j) ^ 2 = 1 := fun t ↦ by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg t) one_pos.le, one_pow,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  let l' := Ultrafilter.of l
  have hl' : (l' : Filter α) ≤ l := Ultrafilter.of_le l
  let t : α → EuclideanSpace ℝ (ι ⊕ κ) := fun a ↦ WithLp.toLp 2 (Sum.elim (r a) (s a))
  obtain ⟨t₀, ht₀, hlim⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (ι ⊕ κ)) 1).ultrafilter_le_nhds'
    (l'.map t) (hl' (hrs.mono fun a ha ↦ (hn (t a)).2 (by simpa [t] using ha)))
  have hlim : Tendsto t l' (𝓝 t₀) := hlim
  have hc : ∀ c, Tendsto (fun a ↦ t a c) l' (𝓝 (t₀ c)) := fun c ↦
    ((EuclideanSpace.proj c : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] ℝ).continuous.tendsto t₀).comp hlim
  refine ⟨fun i ↦ t₀ (.inl i), fun j ↦ t₀ (.inr j),
    fun i ↦ ge_of_tendsto (hc (.inl i)) (hl' (hr i)),
    fun i hi ↦ tendsto_nhds_unique_of_eventuallyEq (hc (.inl i)) tendsto_const_nhds
      (hl' (hrI i hi)), (hn t₀).1 ht₀, ?_⟩
  exact zero_mem_clarkeSubdifferentialDual_of_tendsto_multiplier hU hL (hu.mono_left hl')
    (hσ.mono_left hl') (hk.mono_left hl') (tendsto_pi_nhds.2 fun i ↦ hc (.inl i))
    (tendsto_pi_nhds.2 fun j ↦ hc (.inr j)) fun v ↦ hl' (happ v)

/-- Adding constants `p i`, `q j` to the constraints does not change the generalized directional
derivatives of a weighted sum. -/
theorem clarkeDeriv_sum_smul_add_const (r p : ι → ℝ) (s q : κ → ℝ) (ψ : E → ℝ) (u v : E) :
    clarkeDeriv (∑ i, r i • (fun y ↦ g i y + p i) + ∑ j, s j • (fun y ↦ h j y + q j) + ψ) u v =
      clarkeDeriv (∑ i, r i • g i + ∑ j, s j • h j + ψ) u v := by
  have h1 := clarkeDeriv_add_of_hasStrictFDerivAt (f := ∑ i, r i • g i + ∑ j, s j • h j + ψ)
    (hasStrictFDerivAt_const (∑ i, r i * p i + ∑ j, s j * q j) u) v
  rw [zero_apply, EReal.coe_zero, add_zero] at h1
  rw [← h1]
  congr 1
  ext y
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  ring

omit [NormedSpace ℝ E] in
/-- Completeness of `C` near a point gives completeness of the parts of `C` in all small closed
balls, also around other centers. This is the hypothesis `hC` of
`ConvexAnalysis.exists_residual_eq_zero_or_approx_multiplier`. -/
theorem isComplete_inter_closedBall {V : Set E} {y : E} {ρ : ℝ} (hCV : IsComplete (C ∩ V))
    (hV : closedBall y ρ ⊆ V) : IsComplete (C ∩ closedBall y ρ) := by
  have h : C ∩ closedBall y ρ = (C ∩ V) ∩ closedBall y ρ := by
    rw [inter_assoc, inter_eq_right.2 hV]
  rw [h]
  exact hCV.of_isClosed_subset (hCV.isClosed.inter isClosed_closedBall) inter_subset_left

/-- **Solve the constraints or find an approximate multiplier**: for the perturbed constraints `g i
+ p i ≤ 0`, `h j + q j = 0` let the residual at `y ∈ C` be less than `σ ρ`. Then some `w ∈ C` with
`residual w + σ dist w y ≤ residual y` either satisfies the perturbed constraints or has a unit
multiplier that makes it critical up to `σ`. In the first case `w` is a solution at distance at most
`residual y / σ` from `y`. The point `w` comes from Ekeland's variational principle on the complete
set `C ∩ closedBall y ρ`. -/
theorem exists_residual_eq_zero_or_approx_multiplier {p : ι → ℝ} {q : κ → ℝ} {y : E} {ρ : ℝ}
    (hy : y ∈ C) (hC : IsComplete (C ∩ closedBall y ρ))
    (hL : LipschitzOnWith K (constraintMap g h) (closedBall y ρ)) (hσ : 0 < σ) (hk : K + σ ≤ k)
    (hρ : √(∑ i, max (g i y + p i) 0 ^ 2 + ∑ j, (h j y + q j) ^ 2) < σ * ρ) :
    ∃ w ∈ C, √(∑ i, max (g i w + p i) 0 ^ 2 + ∑ j, (h j w + q j) ^ 2) + σ * dist w y ≤
        √(∑ i, max (g i y + p i) 0 ^ 2 + ∑ j, (h j y + q j) ^ 2) ∧
      (((∀ i, g i w + p i ≤ 0) ∧ ∀ j, h j w + q j = 0) ∨
        ∃ (r : ι → ℝ) (s : κ → ℝ), (∀ i, 0 ≤ r i) ∧ (∀ i, g i w + p i ≤ 0 → r i = 0) ∧
          ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 ∧ ∀ v, 0 ≤
            clarkeDeriv (∑ i, r i • g i + ∑ j, s j • h j + k • (infDist · C)) w v +
              ((σ * ‖v‖ : ℝ) : EReal)) := by
  set g' : ι → E → ℝ := fun i y ↦ g i y + p i
  set h' : κ → E → ℝ := fun j y ↦ h j y + q j
  have hL' : LipschitzOnWith K (constraintMap g' h') (closedBall y ρ) := by
    rw [lipschitzOnWith_constraintMap_iff] at hL ⊢
    simpa [g', h'] using hL
  change constraintResidual (constraintMap g' h' y) < σ * ρ at hρ
  change ∃ w ∈ C, constraintResidual (constraintMap g' h' w) + σ * dist w y ≤
    constraintResidual (constraintMap g' h' y) ∧ _
  have hR0 := constraintResidual_nonneg (constraintMap g' h' y)
  have hρ0 : 0 < ρ := pos_of_mul_pos_right (hR0.trans_lt hρ) hσ.le
  have := hC.completeSpace_coe
  have hcont : Continuous fun z : ↥(C ∩ closedBall y ρ) ↦
      constraintResidual (constraintMap g' h' z) :=
    lipschitzWith_constraintResidual.continuous.comp
      ((hL'.continuousOn.mono inter_subset_right).domRestrict)
  obtain ⟨⟨w, hwC, hwy⟩, hw, hmin⟩ := exists_forall_lt_add_mul_dist_real hcont.lowerSemicontinuous
    ⟨0, by rintro _ ⟨z, rfl⟩; exact constraintResidual_nonneg _⟩ hσ
    ⟨y, hy, mem_closedBall_self hρ0.le⟩
  rw [Subtype.dist_eq] at hw
  refine ⟨w, hwC, hw, or_iff_not_imp_left.2 fun hne ↦ ?_⟩
  have hw0 := constraintResidual_nonneg (constraintMap g' h' w)
  have hwρ : dist w y < ρ := lt_of_mul_lt_mul_left (by linarith) hσ.le
  have hnhds : closedBall y ρ ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hwρ)
    ball_subset_closedBall
  obtain ⟨r, s, hr, hr0, hrs, happ⟩ := exists_approx_multiplier_of_isLocalMinOn hnhds hL' hσ.le hk
    hwC (hw0.lt_of_ne fun h0 ↦ hne (constraintResidual_constraintMap_eq_zero_iff.1 h0.symm)) (by
      filter_upwards [inter_mem_nhdsWithin C hnhds] with z hz
      rcases eq_or_ne z w with rfl | hzw
      · exact le_rfl
      · simpa [Subtype.dist_eq, dist_eq_norm] using (hmin ⟨z, hz⟩
          fun he ↦ hzw (congrArg Subtype.val he)).le)
  refine ⟨r, s, hr, hr0, hrs, fun v ↦ ?_⟩
  rw [← clarkeDeriv_sum_smul_add_const r p s q]
  exact happ v

end Multipliers

end ConvexAnalysis
