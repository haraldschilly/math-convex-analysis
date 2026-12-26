/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.AlternatingMinimization

/-!
# Alternating minimization: counterexamples

Functions that mark the limits of the convergence theorems for alternating minimization in
`ConvexAnalysis.AlternatingMinimization`, and alternating projections as an example of the rate.

## Main definitions

* `ConvexAnalysis.coneAltMin`: `t + u + (v - s)²` for the blocks `(s, t)`, `(u, v)` with `t, u ≥ 0`,
  `v² ≤ t u`, and `⊤` elsewhere; a closed convex function.
* `ConvexAnalysis.coneAltMinReal`: a real-valued function that agrees with it where it is at most
  `3`.
* `ConvexAnalysis.wedgeAltMin`: `a + b` on the union of a wedge and a segment in `ℝ × ℝ`.
* `ConvexAnalysis.powellFun`, `ConvexAnalysis.powellSeq`: Powell's function and a run for it.
* `ConvexAnalysis.absAltMin`: the convex function `|3 a + 4 b| + |a - 2 b|`.

## Main statements

* `ConvexAnalysis.exists_altMin_tendsto_not_isCoordMin`: **[Beck, Theorem 14.3][Beck] is false as
  stated, also for convex functions**: all its hypotheses hold for `ConvexAnalysis.coneAltMin`, and
  a run converges to a point that is not a coordinate-wise minimum;
  `ConvexAnalysis.exists_altMin_real_tendsto_not_isCoordMin`: the same with two scalar blocks and a
  nonconvex domain. `ConvexAnalysis.isCoordMin_coneAltMin_iff`: the only coordinate-wise minimum of
  the convex example is its minimizer `0`.
* `ConvexAnalysis.exists_altMin_coe_tendsto_not_isCoordMin`: **for a real-valued function** on the
  whole space, continuity of its restriction to the sublevel set of the start does not suffice.
* `ConvexAnalysis.isAltMinRun_powellSeq`, `ConvexAnalysis.tendsto_powellSeq`,
  `ConvexAnalysis.hasDerivAt_powellFun`: **Powell's example** in closed form, a run for a
  continuously differentiable function of three variables (`ConvexAnalysis.contDiff_powellFun`) with
  two limit points, neither of them stationary or a coordinate-wise minimum
  (`ConvexAnalysis.not_isCoordMin_powellFun`).
* `ConvexAnalysis.isCoordMin_absAltMin`, `ConvexAnalysis.IsAltMinRun.eq_of_absAltMin`: for a
  nonsmooth convex function a whole line consists of coordinate-wise minima, and every run stops on
  it after one step.
* `ConvexAnalysis.alternatingProjections_half_norm_sq_le`: the rate of alternating projections.

## Implementation notes

**Why the convex example works.** At the limit `((0, 1), (0, 0))` the first block can be changed to
`(0, 0)`, which decreases the value from `1` to `0`. At the iterates the second block is `(u, v)`
with `u = v² > 0`, and the constraint `v² ≤ t u` forces `t ≥ 1`. So the slice of the domain jumps in
the limit. The points within the cycles have the same limit as the iterates
(`ConvexAnalysis.tendsto_altMinIter`), so no other choice of the subsequence helps.

**No convex example with two scalar blocks.** Let `D ⊆ ℝ × ℝ` be convex, `(a, b) ∈ D`, and let `a'`
be near `a` and in the projection of `D`. If `a' > a`, join `(a, b)` to a fixed point of `D` with a
larger first coordinate; the segment passes over `a'` at a height near `b`. The same holds for
`a' < a` and with the blocks exchanged, so the slices of `D` depend lower semicontinuously on the
other block, and by `ConvexAnalysis.hasBlockDecreaseAt_of_continuousWithinAt` and
`ConvexAnalysis.IsAltMinRun.isCoordMin_of_mapClusterPt` the theorem holds. This remark is not
formalized. The argument needs a scalar parameter: the slices `{t | (t, (u, v)) ∈ D}` of the convex
set `t, u ≥ 0`, `v² ≤ t u` jump at `(u, v) = (0, 0)`.

**The real-valued example.** The convex function is changed only where its value exceeds `3`, the
value at the start of the run. So the run and the sublevel set of the start are the same, and the
competitors with value `⊤` now have finite values greater than `3`.

**Powell's example.** At the limit points the minimizers in the first and in the last block are not
unique, since there the sum of the other two variables is `0`; in the second block they are unique.
The sublevel sets of the function are unbounded, but the run is bounded. So the uniqueness condition
of `ConvexAnalysis.IsAltMinRun.isCoordMin_of_mapClusterPt` cannot be dropped for three blocks, and
the two exempt blocks cannot be the first and the last one.

ReasBook has the function of Powell's example with its block minimizers, but we found no run or
limit point there, and it has the coordinate-wise minima of the nonsmooth example. No code was
adapted.

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 14.
* [M. J. D. Powell, *On search directions for minimization algorithms*][Powell1973].

## Tags

alternating minimization, counterexample, coordinate-wise minimum, Powell's example
-/

@[expose] public section

open Set Filter Topology

namespace ConvexAnalysis

/-! ### A convex counterexample with two blocks in `ℝ²` -/

/-- The set of the points `((s, t), (u, v))` with `t, u ≥ 0` and `v² ≤ t u`, a product of `ℝ` and a
rotated second-order cone, as a set of pairs of blocks. -/
def altMinCone : Set (Fin 2 → ℝ × ℝ) :=
  {x | 0 ≤ (x 0).2 ∧ 0 ≤ (x 1).1 ∧ (x 1).2 ^ 2 ≤ (x 0).2 * (x 1).1}

/-- The convex quadratic function `t + u + (v - s)²` of the blocks `(s, t)` and `(u, v)`. -/
def coneAltMinQuad (x : Fin 2 → ℝ × ℝ) : ℝ := (x 0).2 + (x 1).1 + ((x 1).2 - (x 0).1) ^ 2

/-- The counterexample to [Beck, Theorem 14.3][Beck]: `t + u + (v - s)²` for the blocks `(s, t)`,
`(u, v)` with `t, u ≥ 0` and `v² ≤ t u`, and `⊤` elsewhere. -/
noncomputable def coneAltMin (x : Fin 2 → ℝ × ℝ) : EReal :=
  (coneAltMinQuad x : EReal) + convexIndicator altMinCone x

/-- The iterates `(2 · 2⁻ᵏ, 1), (4⁻ᵏ, 2⁻ᵏ)` of alternating minimization for
`ConvexAnalysis.coneAltMin`. -/
noncomputable def coneAltMinSeq (k : ℕ) : Fin 2 → ℝ × ℝ :=
  ![(2 * (1 / 2) ^ k, 1), (((1 / 2) ^ k) ^ 2, (1 / 2) ^ k)]

/-- The value on the cone. -/
theorem coneAltMin_of_mem {x : Fin 2 → ℝ × ℝ} (hx : x ∈ altMinCone) :
    coneAltMin x = (coneAltMinQuad x : EReal) := by
  rw [coneAltMin, convexIndicator_of_mem hx, add_zero]

/-- The value outside the cone. -/
theorem coneAltMin_of_notMem {x : Fin 2 → ℝ × ℝ} (hx : x ∉ altMinCone) : coneAltMin x = ⊤ := by
  rw [coneAltMin, convexIndicator_of_notMem hx, EReal.coe_add_top]

/-- The domain of the counterexample is the cone; it is not a product of two sets. -/
theorem effectiveDomain_coneAltMin : effectiveDomain coneAltMin = altMinCone := by
  ext x
  by_cases hx : x ∈ altMinCone
  · simp [mem_effectiveDomain, coneAltMin_of_mem hx, hx, EReal.coe_lt_top]
  · simp [mem_effectiveDomain, coneAltMin_of_notMem hx, hx]

/-- The cone is closed. -/
theorem isClosed_altMinCone : IsClosed altMinCone := by
  have h1 : IsClosed {x : Fin 2 → ℝ × ℝ | 0 ≤ (x 0).2} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {x : Fin 2 → ℝ × ℝ | 0 ≤ (x 1).1} := isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {x : Fin 2 → ℝ × ℝ | (x 1).2 ^ 2 ≤ (x 0).2 * (x 1).1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- The cone is convex. -/
theorem convex_altMinCone : Convex ℝ altMinCone := by
  rintro x ⟨h1, h2, h3⟩ y ⟨h4, h5, h6⟩ a b ha hb -
  refine ⟨by simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd]; positivity,
    by simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst]; positivity, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul]
  have h7 : 2 * ((x 1).2 * (y 1).2) ≤ (x 0).2 * (y 1).1 + (y 0).2 * (x 1).1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg ((x 0).2 * (y 1).1 - (y 0).2 * (x 1).1),
      mul_le_mul h3 h6 (sq_nonneg _) (mul_nonneg h1 h2)]
  nlinarith [mul_le_mul_of_nonneg_left h7 (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg ha ha),
    mul_le_mul_of_nonneg_left h6 (mul_nonneg hb hb)]

/-- The quadratic part is continuous. -/
theorem continuous_coneAltMinQuad : Continuous coneAltMinQuad := by
  unfold coneAltMinQuad
  fun_prop

/-- The counterexample is convex. -/
theorem convexFun_coneAltMin : ConvexFun coneAltMin := by
  refine convexFun_coe_add_convexIndicator_iff.2 ⟨convex_altMinCone, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [coneAltMinQuad, Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
    Prod.smul_fst, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb)
    (sq_nonneg (((x 1).2 - (x 0).1) - ((y 1).2 - (y 0).1)))]

/-- The counterexample is lower semicontinuous. -/
theorem lowerSemicontinuous_coneAltMin : LowerSemicontinuous coneAltMin :=
  LowerSemicontinuous.add_ereal (Continuous.lowerSemicontinuous_coe continuous_coneAltMinQuad)
    (lowerSemicontinuous_convexIndicator_iff.2 isClosed_altMinCone)

/-- The counterexample is continuous on its domain. -/
theorem continuousOn_coneAltMin : ContinuousOn coneAltMin (effectiveDomain coneAltMin) := by
  rw [effectiveDomain_coneAltMin]
  exact (continuous_coe_real_ereal.comp continuous_coneAltMinQuad).continuousOn.congr
    fun x hx ↦ coneAltMin_of_mem hx

/-- The sublevel sets of the counterexample are bounded. -/
theorem isBounded_sublevel_coneAltMin (α : ℝ) :
    Bornology.IsBounded {x | coneAltMin x ≤ α} := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ × ℝ)) (r := 2 * |α| + 1)).subset
    fun x hx ↦ ?_
  have hxc : x ∈ altMinCone := by
    by_contra h
    rw [mem_ofPred_eq, coneAltMin_of_notMem h, top_le_iff] at hx
    exact EReal.coe_ne_top _ hx
  rw [mem_ofPred_eq, coneAltMin_of_mem hxc, EReal.coe_le_coe_iff, coneAltMinQuad] at hx
  obtain ⟨h1, h2, h3⟩ := hxc
  have hα := le_abs_self α
  have h4 : |(x 1).2| ≤ |α| := by
    refine abs_le_of_sq_le_sq ?_ (abs_nonneg α)
    nlinarith [sq_nonneg ((x 1).2 - (x 0).1), abs_nonneg α]
  have h5 : |(x 1).2 - (x 0).1| ≤ |α| + 1 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [abs_nonneg α]
  rw [abs_le] at h4 h5
  have h6 : |(x 0).1| ≤ 2 * |α| + 1 := abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
  have h7 : |(x 0).2| ≤ 2 * |α| + 1 := by
    rw [abs_of_nonneg h1]
    nlinarith [sq_nonneg ((x 1).2 - (x 0).1), abs_nonneg α]
  have h8 : |(x 1).1| ≤ 2 * |α| + 1 := by
    rw [abs_of_nonneg h2]
    nlinarith [sq_nonneg ((x 1).2 - (x 0).1), abs_nonneg α]
  have h9 : |(x 1).2| ≤ 2 * |α| + 1 := abs_le.2 ⟨by linarith [h4.1, abs_nonneg α],
    by linarith [h4.2, abs_nonneg α]⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity), Fin.forall_fin_two]
  simp only [Prod.norm_def, Real.norm_eq_abs, sup_le_iff]
  exact ⟨⟨h6, h7⟩, h8, h9⟩

/-- The solution of the block problem for `(s, t)`, if `(u, v)` is given: `(v, v² / u)`; the
quotient is `0` for `u = 0`. -/
private theorem coneAltMin_block_zero {x : Fin 2 → ℝ × ℝ} (hx : x ∈ altMinCone) (q : ℝ × ℝ) :
    coneAltMin (Function.update x 0 ((x 1).2, (x 1).2 ^ 2 / (x 1).1))
      ≤ coneAltMin (Function.update x 0 q) ∧
    (coneAltMin (Function.update x 0 q)
      ≤ coneAltMin (Function.update x 0 ((x 1).2, (x 1).2 ^ 2 / (x 1).1)) →
        q = ((x 1).2, (x 1).2 ^ 2 / (x 1).1)) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hsol : Function.update x 0 ((x 1).2, (x 1).2 ^ 2 / (x 1).1) ∈ altMinCone := by
    refine ⟨by simp only [Function.update_self]; positivity, by simpa using h2, ?_⟩
    rcases h2.eq_or_lt with h | h
    · rw [← h, mul_zero] at h3
      simp [← h, le_antisymm h3 (sq_nonneg _)]
    · simp [div_mul_cancel₀ _ h.ne']
  rw [coneAltMin_of_mem hsol]
  by_cases hq : Function.update x 0 q ∈ altMinCone
  swap
  · rw [coneAltMin_of_notMem hq]
    exact ⟨le_top, fun h ↦ absurd (top_le_iff.1 h) (EReal.coe_ne_top _)⟩
  rw [coneAltMin_of_mem hq, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  obtain ⟨h4, -, h6⟩ := hq
  simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    at h4 h6
  have h7 : (x 1).2 ^ 2 / (x 1).1 ≤ q.2 := div_le_of_le_mul₀ h2 h4 h6
  simp only [coneAltMinQuad, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
    Function.update_of_ne, sub_self]
  refine ⟨by nlinarith [sq_nonneg ((x 1).2 - q.1)], fun h ↦ ?_⟩
  have h8 : ((x 1).2 - q.1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact Prod.ext (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h8])
    (by simp only; nlinarith)

/-- The solution of the block problem for `(u, v)`, if `(s, t)` is given:
`v = s t / (1 + t)` and `u = s² t / (1 + t)²`. -/
private theorem coneAltMin_block_one {x : Fin 2 → ℝ × ℝ} (hx : x ∈ altMinCone) (q : ℝ × ℝ) :
    coneAltMin (Function.update x 1 ((x 0).1 ^ 2 * (x 0).2 / (1 + (x 0).2) ^ 2,
        (x 0).1 * (x 0).2 / (1 + (x 0).2))) ≤ coneAltMin (Function.update x 1 q) ∧
    (coneAltMin (Function.update x 1 q)
      ≤ coneAltMin (Function.update x 1 ((x 0).1 ^ 2 * (x 0).2 / (1 + (x 0).2) ^ 2,
        (x 0).1 * (x 0).2 / (1 + (x 0).2))) →
      q = ((x 0).1 ^ 2 * (x 0).2 / (1 + (x 0).2) ^ 2, (x 0).1 * (x 0).2 / (1 + (x 0).2))) := by
  obtain ⟨h1, -, -⟩ := hx
  set s := (x 0).1
  set t := (x 0).2
  have ht : 0 < 1 + t := by linarith
  have hsol : Function.update x 1 (s ^ 2 * t / (1 + t) ^ 2, s * t / (1 + t)) ∈ altMinCone := by
    refine ⟨by simpa using h1, by simp only [Function.update_self]; positivity, le_of_eq ?_⟩
    simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
    change _ = t * _
    field_simp
  rw [coneAltMin_of_mem hsol]
  by_cases hq : Function.update x 1 q ∈ altMinCone
  swap
  · rw [coneAltMin_of_notMem hq]
    exact ⟨le_top, fun h ↦ absurd (top_le_iff.1 h) (EReal.coe_ne_top _)⟩
  rw [coneAltMin_of_mem hq, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  obtain ⟨-, h5, h6⟩ := hq
  simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
    at h5 h6
  change q.2 ^ 2 ≤ t * q.1 at h6
  simp only [coneAltMinQuad, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
    Function.update_of_ne]
  change t + _ + (_ - s) ^ 2 ≤ t + _ + (_ - s) ^ 2 ∧ (t + _ + (_ - s) ^ 2 ≤ t + _ + (_ - s) ^ 2 → _)
  have hval : s ^ 2 * t / (1 + t) ^ 2 + (s * t / (1 + t) - s) ^ 2 = s ^ 2 / (1 + t) := by
    field_simp
    ring
  -- the excess of the value at `q`
  have key : (1 + t) * (q.2 - s * t / (1 + t)) ^ 2 ≤
      t * (q.1 + (q.2 - s) ^ 2 - s ^ 2 / (1 + t)) := by
    have : t * (q.1 + (q.2 - s) ^ 2 - s ^ 2 / (1 + t)) - (1 + t) * (q.2 - s * t / (1 + t)) ^ 2
        = t * q.1 - q.2 ^ 2 := by
      field_simp
      ring
    linarith
  rcases h1.eq_or_lt with h0 | h0
  · have h7 : t = 0 := h0.symm
    rw [h7, zero_mul] at h6
    have h8 : q.2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _))
    rw [h7, h8]
    refine ⟨by simpa using h5, fun h ↦ Prod.ext ?_ (by simpa using h8)⟩
    simp only [mul_zero, zero_div] at h ⊢
    linarith
  · have h7 : 0 ≤ q.1 + (q.2 - s) ^ 2 - s ^ 2 / (1 + t) :=
      nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (1 + t) * _).trans key) h0
    refine ⟨by linarith, fun h ↦ ?_⟩
    have h8 : q.1 + (q.2 - s) ^ 2 - s ^ 2 / (1 + t) = 0 := le_antisymm (by linarith) h7
    rw [h8, mul_zero] at key
    have h9 : (q.2 - s * t / (1 + t)) ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      exact nonpos_of_mul_nonpos_right key ht
    have h10 : q.2 = s * t / (1 + t) := by linarith [pow_eq_zero_iff two_ne_zero |>.1 h9]
    refine Prod.ext ?_ h10
    rw [h10] at h
    simp only
    linarith [mul_nonneg h0.le h5, h8, h10 ▸ h8]

/-- Every block problem of the counterexample has exactly one solution. -/
theorem existsUnique_isMinOn_coneAltMin {x : Fin 2 → ℝ × ℝ} (hx : x ∈ effectiveDomain coneAltMin)
    (i : Fin 2) : ∃! q, IsMinOn (fun q ↦ coneAltMin (Function.update x i q)) univ q := by
  rw [effectiveDomain_coneAltMin] at hx
  simp only [isMinOn_univ_iff]
  fin_cases i
  · exact ⟨_, fun q ↦ (coneAltMin_block_zero hx q).1, fun q hq ↦
      (coneAltMin_block_zero hx q).2 (hq _)⟩
  · exact ⟨_, fun q ↦ (coneAltMin_block_one hx q).1, fun q hq ↦
      (coneAltMin_block_one hx q).2 (hq _)⟩

/-- The iterates lie in the cone. -/
theorem coneAltMinSeq_mem (k : ℕ) : coneAltMinSeq k ∈ altMinCone := by
  refine ⟨by simp [coneAltMinSeq], ?_, by simp [coneAltMinSeq]⟩
  simp only [coneAltMinSeq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  positivity

/-- The sequence is a run of alternating minimization. -/
theorem isAltMinRun_coneAltMinSeq : IsAltMinRun coneAltMin coneAltMinSeq := by
  intro k i
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  rw [isMinOn_univ_iff]
  intro q
  fin_cases i
  · have h := (coneAltMin_block_zero (coneAltMinSeq_mem k) q).1
    have h1 : ((coneAltMinSeq k 1).2, (coneAltMinSeq k 1).2 ^ 2 / (coneAltMinSeq k 1).1)
        = coneAltMinSeq (k + 1) 0 := by
      simp only [coneAltMinSeq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Prod.mk.injEq]
      exact ⟨by ring, div_self (by positivity)⟩
    rw [h1] at h
    simpa using h
  · have h1 : altMinIter (coneAltMinSeq k) (coneAltMinSeq (k + 1)) 1 =
        ![(2 * (1 / 2) ^ (k + 1), 1), (((1 / 2) ^ k) ^ 2, (1 / 2) ^ k)] := by
      funext j
      fin_cases j <;> simp [altMinIter, coneAltMinSeq]
    have hmem : (![(2 * (1 / 2) ^ (k + 1), 1), (((1 / 2) ^ k) ^ 2, (1 / 2) ^ k)] :
        Fin 2 → ℝ × ℝ) ∈ altMinCone := by
      refine ⟨by simp, ?_, by simp⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      positivity
    have h := (coneAltMin_block_one hmem q).1
    have h2 : coneAltMinSeq (k + 1) 1 = ((2 * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 * 1 / (1 + 1) ^ 2,
        2 * (1 / 2 : ℝ) ^ (k + 1) * 1 / (1 + 1)) := by
      simp only [coneAltMinSeq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq]
      constructor <;> ring
    simp only [Fin.mk_one, Fin.isValue, h1, h2]
    exact h

/-- The iterates converge to `((0, 1), (0, 0))`. -/
theorem tendsto_coneAltMinSeq :
    Tendsto coneAltMinSeq atTop (𝓝 ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))]) := by
  have h : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [tendsto_pi_nhds, Fin.forall_fin_two]
  constructor
  · simp only [coneAltMinSeq, Matrix.cons_val_zero]
    exact Tendsto.prodMk_nhds (by simpa using h.const_mul 2) tendsto_const_nhds
  · simp only [coneAltMinSeq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Tendsto.prodMk_nhds (by simpa using h.pow 2) h

/-- The limit is not a coordinate-wise minimum: with `(u, v) = (0, 0)` fixed, `t = 0` is better
than `t = 1`. -/
theorem not_isCoordMin_coneAltMin :
    ¬ IsCoordMin coneAltMin ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))] := by
  intro h
  have h1 := h.2 0 (0, 0)
  have h2 : (![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))] : Fin 2 → ℝ × ℝ) ∈ altMinCone := by
    simp [altMinCone]
  have h3 : Function.update ![((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))] 0 (0, 0) ∈ altMinCone := by
    simp [altMinCone]
  rw [coneAltMin_of_mem h2, coneAltMin_of_mem h3, EReal.coe_le_coe_iff] at h1
  norm_num [coneAltMinQuad] at h1

/-- **[Beck, Theorem 14.3][Beck] is false as stated**, even for convex functions and two blocks
in `ℝ²`: there are a proper lower semicontinuous convex `F`, continuous on its domain, with
bounded sublevel sets and exactly one solution of each block problem, and a run of alternating
minimization from a point of the domain that converges to a point which is not a coordinate-wise
minimum. The theorem holds if the domain is a product
(`ConvexAnalysis.IsAltMinRun.isCoordMin_of_mapClusterPt_of_eq_pi`). -/
theorem exists_altMin_tendsto_not_isCoordMin :
    ∃ (F : (Fin 2 → ℝ × ℝ) → EReal) (x : ℕ → Fin 2 → ℝ × ℝ) (z : Fin 2 → ℝ × ℝ),
      IsProper F ∧ LowerSemicontinuous F ∧ ConvexFun F ∧ ContinuousOn F (effectiveDomain F) ∧
      (∀ y ∈ effectiveDomain F, ∀ i, ∃! q, IsMinOn (fun q ↦ F (Function.update y i q)) univ q) ∧
      (∀ α : ℝ, Bornology.IsBounded {y | F y ≤ α}) ∧ x 0 ∈ effectiveDomain F ∧
      IsAltMinRun F x ∧ Tendsto x atTop (𝓝 z) ∧ ¬ IsCoordMin F z := by
  have h0 : coneAltMinSeq 0 ∈ effectiveDomain coneAltMin := by
    rw [effectiveDomain_coneAltMin]
    exact coneAltMinSeq_mem 0
  refine ⟨coneAltMin, coneAltMinSeq, _, ⟨fun x ↦ ?_, _, h0⟩, lowerSemicontinuous_coneAltMin,
    convexFun_coneAltMin, continuousOn_coneAltMin, fun y hy ↦ existsUnique_isMinOn_coneAltMin hy,
    isBounded_sublevel_coneAltMin, h0, isAltMinRun_coneAltMinSeq, tendsto_coneAltMinSeq,
    not_isCoordMin_coneAltMin⟩
  by_cases hx : x ∈ altMinCone
  · rw [coneAltMin_of_mem hx]
    exact EReal.bot_lt_coe _
  · rw [coneAltMin_of_notMem hx]
    exact bot_lt_top

/-- **`0` is the only coordinate-wise minimum** of the convex counterexample. It is the minimizer,
so for this function every coordinate-wise minimum is a minimum, although the limit of the run
is not. -/
theorem isCoordMin_coneAltMin_iff {x : Fin 2 → ℝ × ℝ} : IsCoordMin coneAltMin x ↔ x = 0 := by
  constructor
  · rintro ⟨hx, hmin⟩
    rw [effectiveDomain_coneAltMin] at hx
    have h0 := (coneAltMin_block_zero hx (x 0)).2 (by
      rw [Function.update_eq_self]
      exact hmin 0 _)
    have h1 := (coneAltMin_block_one hx (x 1)).2 (by
      rw [Function.update_eq_self]
      exact hmin 1 _)
    have ht : 0 < 1 + (x 0).2 := by linarith [hx.1]
    have e1 : (x 0).1 = (x 1).2 := congrArg Prod.fst h0
    have e2 : (x 0).2 = (x 1).2 ^ 2 / (x 1).1 := congrArg Prod.snd h0
    have e3 : (x 1).1 = (x 0).1 ^ 2 * (x 0).2 / (1 + (x 0).2) ^ 2 := congrArg Prod.fst h1
    have e4 : (x 1).2 = (x 0).1 * (x 0).2 / (1 + (x 0).2) := congrArg Prod.snd h1
    have hv : (x 1).2 = 0 := by
      rw [e1, eq_div_iff ht.ne'] at e4
      linarith
    rw [hv] at e1 e2
    rw [e1] at e3
    have e2' : (x 0).2 = 0 := by simpa using e2
    have e3' : (x 1).1 = 0 := by simpa using e3
    funext j
    fin_cases j
    exacts [Prod.ext e1 e2', Prod.ext e3' hv]
  · rintro rfl
    have h0 : (0 : Fin 2 → ℝ × ℝ) ∈ altMinCone := by simp [altMinCone]
    refine ⟨by rwa [effectiveDomain_coneAltMin], fun i q ↦ ?_⟩
    rw [coneAltMin_of_mem h0]
    by_cases hq : Function.update (0 : Fin 2 → ℝ × ℝ) i q ∈ altMinCone
    · rw [coneAltMin_of_mem hq, EReal.coe_le_coe_iff]
      have h1 : coneAltMinQuad 0 = 0 := by simp [coneAltMinQuad]
      rw [h1]
      exact add_nonneg (add_nonneg hq.1 hq.2.1) (sq_nonneg _)
    · rw [coneAltMin_of_notMem hq]
      exact le_top

/-! ### A real-valued counterexample -/

open Classical in
/-- The convex counterexample `ConvexAnalysis.coneAltMin` where its value is at most `3`, and
`4 + s² + t² + u² + v²` elsewhere: a real-valued function on the whole product. -/
noncomputable def coneAltMinReal (x : Fin 2 → ℝ × ℝ) : ℝ :=
  if coneAltMin x ≤ (3 : ℝ) then coneAltMinQuad x else
    4 + ((x 0).1 ^ 2 + (x 0).2 ^ 2 + ((x 1).1 ^ 2 + (x 1).2 ^ 2))

private theorem mem_of_coneAltMin_le {x : Fin 2 → ℝ × ℝ} {α : ℝ} (hx : coneAltMin x ≤ α) :
    x ∈ altMinCone := by
  by_contra h
  rw [coneAltMin_of_notMem h, top_le_iff] at hx
  exact EReal.coe_ne_top _ hx

private theorem coe_coneAltMinReal {x : Fin 2 → ℝ × ℝ} (hx : coneAltMin x ≤ (3 : ℝ)) :
    (coneAltMinReal x : EReal) = coneAltMin x := by
  rw [coneAltMinReal, ite_eq_left hx, coneAltMin_of_mem (mem_of_coneAltMin_le hx)]

private theorem coneAltMinReal_of_not_le {x : Fin 2 → ℝ × ℝ} (hx : ¬ coneAltMin x ≤ (3 : ℝ)) :
    coneAltMinReal x = 4 + ((x 0).1 ^ 2 + (x 0).2 ^ 2 + ((x 1).1 ^ 2 + (x 1).2 ^ 2)) := by
  rw [coneAltMinReal, ite_eq_right hx]

private theorem coneAltMinReal_le_three_iff {x : Fin 2 → ℝ × ℝ} :
    coneAltMinReal x ≤ 3 ↔ coneAltMin x ≤ (3 : ℝ) := by
  constructor
  · intro h
    by_contra h1
    rw [coneAltMinReal_of_not_le h1] at h
    nlinarith [sq_nonneg (x 0).1, sq_nonneg (x 0).2, sq_nonneg (x 1).1, sq_nonneg (x 1).2]
  · intro h
    rw [← EReal.coe_le_coe_iff, coe_coneAltMinReal h]
    exact h

/-- Comparisons with a point where the value is at most `3` are the same for both functions. -/
private theorem coneAltMinReal_le_iff {w v : Fin 2 → ℝ × ℝ} (hw : coneAltMin w ≤ (3 : ℝ)) :
    (coneAltMinReal w ≤ coneAltMinReal v ↔ coneAltMin w ≤ coneAltMin v) ∧
      (coneAltMinReal v ≤ coneAltMinReal w ↔ coneAltMin v ≤ coneAltMin w) := by
  have hw' := coneAltMinReal_le_three_iff.2 hw
  by_cases hv : coneAltMin v ≤ (3 : ℝ)
  · rw [← coe_coneAltMinReal hw, ← coe_coneAltMinReal hv, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hv' : ¬ coneAltMinReal v ≤ 3 := fun h ↦ hv (coneAltMinReal_le_three_iff.1 h)
    exact ⟨iff_of_true (hw'.trans (not_le.1 hv').le) (hw.trans (not_le.1 hv).le),
      iff_of_false (fun h ↦ hv' (h.trans hw')) fun h ↦ hv (h.trans hw)⟩

private theorem isClosed_coneAltMin_le (α : ℝ) : IsClosed {x | coneAltMin x ≤ α} :=
  lowerSemicontinuous_coneAltMin.isClosed_preimage _

/-- The real-valued counterexample is lower semicontinuous. -/
theorem lowerSemicontinuous_coneAltMinReal : LowerSemicontinuous coneAltMinReal := by
  have hc : Continuous fun x : Fin 2 → ℝ × ℝ ↦
      4 + ((x 0).1 ^ 2 + (x 0).2 ^ 2 + ((x 1).1 ^ 2 + (x 1).2 ^ 2)) := by fun_prop
  intro x a ha
  by_cases hx : coneAltMin x ≤ (3 : ℝ)
  · have h3 := coneAltMinReal_le_three_iff.2 hx
    rw [coneAltMinReal, ite_eq_left hx] at ha
    filter_upwards [continuous_coneAltMinQuad.continuousAt.eventually_const_lt ha] with y hy
    by_cases hy' : coneAltMin y ≤ (3 : ℝ)
    · rwa [coneAltMinReal, ite_eq_left hy']
    · have h4 := not_le.1 fun h ↦ hy' (coneAltMinReal_le_three_iff.1 h)
      rw [coneAltMinReal, ite_eq_left hx] at h3
      linarith
  · rw [coneAltMinReal_of_not_le hx] at ha
    filter_upwards [(isClosed_coneAltMin_le 3).isOpen_compl.mem_nhds hx,
      hc.continuousAt.eventually_const_lt ha] with y hy hy'
    rwa [coneAltMinReal_of_not_le hy]

/-- The sublevel sets of the real-valued counterexample are compact. -/
theorem isCompact_sublevel_coneAltMinReal (α : ℝ) : IsCompact {x | coneAltMinReal x ≤ α} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (lowerSemicontinuous_coneAltMinReal.isClosed_preimage _) ?_
  refine ((isBounded_sublevel_coneAltMin 3).union (Metric.isBounded_closedBall
    (x := (0 : Fin 2 → ℝ × ℝ)) (r := |α|))).subset fun x hx ↦ ?_
  by_cases h : coneAltMin x ≤ (3 : ℝ)
  · exact .inl h
  · right
    rw [mem_ofPred_eq, coneAltMinReal_of_not_le h] at hx
    have hα := le_abs_self α
    have h1 := sq_nonneg (x 0).1
    have h2 := sq_nonneg (x 0).2
    have h3 := sq_nonneg (x 1).1
    have h4 := sq_nonneg (x 1).2
    have h5 : ∀ r : ℝ, r ^ 2 ≤ |α| - 4 → |r| ≤ |α| := fun r hr ↦ by
      refine abs_le_of_sq_le_sq ?_ (abs_nonneg α)
      nlinarith [sq_nonneg r]
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg α), Fin.forall_fin_two]
    simp only [Prod.norm_def, Real.norm_eq_abs, sup_le_iff]
    exact ⟨⟨h5 _ (by linarith), h5 _ (by linarith)⟩, h5 _ (by linarith), h5 _ (by linarith)⟩

/-- Every block problem of the real-valued counterexample has exactly one solution. -/
theorem existsUnique_isMinOn_coneAltMinReal (x : Fin 2 → ℝ × ℝ) (i : Fin 2) :
    ∃! q, IsMinOn (fun q ↦ coneAltMinReal (Function.update x i q)) univ q := by
  simp only [isMinOn_univ_iff]
  by_cases h : ∃ q₀, coneAltMin (Function.update x i q₀) ≤ (3 : ℝ)
  · obtain ⟨q₀, hq₀⟩ := h
    obtain ⟨y, hy, huniq⟩ := existsUnique_isMinOn_coneAltMin (hq₀.trans_lt (EReal.coe_lt_top _)) i
    simp only [Function.update_idem, isMinOn_univ_iff] at hy huniq
    have hy3 := (hy q₀).trans hq₀
    exact ⟨y, fun q ↦ (coneAltMinReal_le_iff hy3).1.2 (hy q), fun q hq ↦
      huniq q fun r ↦ ((coneAltMinReal_le_iff hy3).2.1 (hq y)).trans (hy r)⟩
  · push Not at h
    have hval : ∀ q, coneAltMinReal (Function.update x i q) = _ := fun q ↦
      coneAltMinReal_of_not_le (not_le.2 (h q))
    simp only [hval]
    refine ⟨0, fun q ↦ ?_, fun q hq ↦ ?_⟩
    · fin_cases i <;> simp <;> positivity
    · have h1 := hq 0
      have h2 := sq_nonneg q.1
      have h3 := sq_nonneg q.2
      fin_cases i <;> simp at h1 <;>
        exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
          (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-- **Continuity on the sublevel set of the start does not suffice, even for real-valued
functions**: there are a lower semicontinuous `F : (Fin 2 → ℝ × ℝ) → ℝ` with compact sublevel sets
whose restriction to the sublevel set of `x 0` is continuous, with exactly one solution of each
block problem, and a run of alternating minimization that converges to a point which is not a
coordinate-wise minimum. The domain is the whole space, hence a product. In
`ConvexAnalysis.IsAltMinRun.isCoordMin_of_mapClusterPt_of_eq_pi` it is therefore essential that `F`
is continuous within its domain, not only within the sublevel set, at the points of this set. -/
theorem exists_altMin_coe_tendsto_not_isCoordMin :
    ∃ (F : (Fin 2 → ℝ × ℝ) → ℝ) (x : ℕ → Fin 2 → ℝ × ℝ) (z : Fin 2 → ℝ × ℝ),
      LowerSemicontinuous F ∧ (∀ α, IsCompact {y | F y ≤ α}) ∧
      ContinuousOn F {y | F y ≤ F (x 0)} ∧
      (∀ y i, ∃! q, IsMinOn (fun q ↦ F (Function.update y i q)) univ q) ∧
      IsAltMinRun (fun y ↦ (F y : EReal)) x ∧ Tendsto x atTop (𝓝 z) ∧
      ¬ IsCoordMin (fun y ↦ (F y : EReal)) z := by
  have h0 : coneAltMin (coneAltMinSeq 0) = (3 : ℝ) := by
    rw [coneAltMin_of_mem (coneAltMinSeq_mem 0)]
    norm_num [coneAltMinQuad, coneAltMinSeq]
  have h0' : coneAltMinReal (coneAltMinSeq 0) = 3 := by
    rw [← EReal.coe_eq_coe_iff, coe_coneAltMinReal h0.le, h0]
  refine ⟨coneAltMinReal, coneAltMinSeq, _, lowerSemicontinuous_coneAltMinReal,
    isCompact_sublevel_coneAltMinReal, ?_, existsUnique_isMinOn_coneAltMinReal, fun k i ↦ ?_,
    tendsto_coneAltMinSeq, fun h ↦ ?_⟩
  · refine continuous_coneAltMinQuad.continuousOn.congr fun y hy ↦ ?_
    rw [mem_ofPred_eq, h0', coneAltMinReal_le_three_iff] at hy
    rw [coneAltMinReal, ite_eq_left hy]
  · rw [isMinOn_univ_iff]
    intro q
    have h1 := isMinOn_univ_iff.1 (isAltMinRun_coneAltMinSeq k i) q
    have h2 : coneAltMin (Function.update (altMinIter (coneAltMinSeq k) (coneAltMinSeq (k + 1)) i) i
        (coneAltMinSeq (k + 1) i)) ≤ (3 : ℝ) := by
      rw [← altMinIter_succ, ← h0]
      exact (isAltMinRun_coneAltMinSeq.apply_altMinIter_le k _).trans
        (isAltMinRun_coneAltMinSeq.antitone (Nat.zero_le k))
    exact EReal.coe_le_coe_iff.2 ((coneAltMinReal_le_iff h2).1.2 h1)
  · refine not_isCoordMin_coneAltMin ⟨?_, fun i q ↦ ?_⟩
    · rw [effectiveDomain_coneAltMin]
      simp [altMinCone]
    · refine (coneAltMinReal_le_iff ?_).1.1 (EReal.coe_le_coe_iff.1 (h.2 i q))
      rw [coneAltMin_of_mem (by simp [altMinCone]), EReal.coe_le_coe_iff]
      norm_num [coneAltMinQuad]

/-! ### A counterexample with two scalar blocks -/

/-- The wedge `{0 ≤ a ≤ 1, a / 2 ≤ b ≤ a}` in `ℝ × ℝ` together with the segment from `(-1, 0)` to
`(0, 0)`. -/
def altMinWedge : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 0 ≤ 2 * x 1 ∧ x 1 ≤ x 0} ∪ {x | -1 ≤ x 0 ∧ x 0 ≤ 0 ∧ x 1 = 0}

/-- The function `a + b` on the wedge with the segment, and `⊤` elsewhere. -/
noncomputable def wedgeAltMin (x : Fin 2 → ℝ) : EReal :=
  ((x 0 + x 1 : ℝ) : EReal) + convexIndicator altMinWedge x

/-- The value on the wedge with the segment. -/
theorem wedgeAltMin_of_mem {x : Fin 2 → ℝ} (hx : x ∈ altMinWedge) :
    wedgeAltMin x = ((x 0 + x 1 : ℝ) : EReal) := by
  rw [wedgeAltMin, convexIndicator_of_mem hx, add_zero]

/-- The value outside the wedge with the segment. -/
theorem wedgeAltMin_of_notMem {x : Fin 2 → ℝ} (hx : x ∉ altMinWedge) : wedgeAltMin x = ⊤ := by
  rw [wedgeAltMin, convexIndicator_of_notMem hx, EReal.coe_add_top]

/-- The domain is the wedge with the segment; it is not a product. -/
theorem effectiveDomain_wedgeAltMin : effectiveDomain wedgeAltMin = altMinWedge := by
  ext x
  by_cases hx : x ∈ altMinWedge
  · simp [mem_effectiveDomain, wedgeAltMin_of_mem hx, hx, EReal.add_lt_top]
  · simp [mem_effectiveDomain, wedgeAltMin_of_notMem hx, hx]

/-- The wedge with the segment is closed. -/
theorem isClosed_altMinWedge : IsClosed altMinWedge := by
  have hle : ∀ f g : (Fin 2 → ℝ) → ℝ, Continuous f → Continuous g → IsClosed {x | f x ≤ g x} :=
    fun _ _ ↦ isClosed_le
  have h1 := (hle (fun _ ↦ 0) (fun x ↦ x 0) (by fun_prop) (by fun_prop)).inter
    ((hle (fun x ↦ x 0) (fun _ ↦ 1) (by fun_prop) (by fun_prop)).inter
      ((hle (fun x ↦ x 0) (fun x ↦ 2 * x 1) (by fun_prop) (by fun_prop)).inter
        (hle (fun x ↦ x 1) (fun x ↦ x 0) (by fun_prop) (by fun_prop))))
  have h2 : IsClosed {x : Fin 2 → ℝ | x 1 = 0} := isClosed_eq (by fun_prop) (by fun_prop)
  exact h1.union ((hle (fun _ ↦ -1) (fun x ↦ x 0) (by fun_prop) (by fun_prop)).inter
    ((hle (fun x ↦ x 0) (fun _ ↦ 0) (by fun_prop) (by fun_prop)).inter h2))

/-- If `y` gives the least value of the block `i` within the wedge, and only `y`, then the block
problem has the unique solution `y`. -/
private theorem wedgeAltMin_block {x : Fin 2 → ℝ} {i : Fin 2} {y : ℝ}
    (hy : Function.update x i y ∈ altMinWedge)
    (h : ∀ q, Function.update x i q ∈ altMinWedge → y ≤ q) (q : ℝ) :
    wedgeAltMin (Function.update x i y) ≤ wedgeAltMin (Function.update x i q) ∧
      (wedgeAltMin (Function.update x i q) ≤ wedgeAltMin (Function.update x i y) → q = y) := by
  rw [wedgeAltMin_of_mem hy]
  by_cases hq : Function.update x i q ∈ altMinWedge
  swap
  · rw [wedgeAltMin_of_notMem hq]
    exact ⟨le_top, fun h ↦ absurd (top_le_iff.1 h) (EReal.coe_ne_top _)⟩
  have h1 := h q hq
  rw [wedgeAltMin_of_mem hq, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  fin_cases i
  · simp only [Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
      Function.update_of_ne]
    exact ⟨by linarith, fun h ↦ by linarith⟩
  · simp only [Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
      Function.update_of_ne]
    exact ⟨by linarith, fun h ↦ by linarith⟩

/-- **[Beck, Theorem 14.3][Beck] is false as stated for two scalar blocks**: for `F = a + b` on the
union of the wedge `{0 ≤ a ≤ 1, a / 2 ≤ b ≤ a}` and the segment `[-1, 0] × {0}`, with `F = ⊤`
elsewhere, all hypotheses hold, and the iterates `(2⁻ᵏ, 2⁻ᵏ⁻¹)` are a run whose limit `(0, 0)` is
not a coordinate-wise minimum, since `F (-1, 0) = -1`. This `F` is not convex; a convex
counterexample with larger blocks is `ConvexAnalysis.exists_altMin_tendsto_not_isCoordMin`. -/
theorem exists_altMin_real_tendsto_not_isCoordMin :
    ∃ (F : (Fin 2 → ℝ) → EReal) (x : ℕ → Fin 2 → ℝ) (z : Fin 2 → ℝ),
      IsProper F ∧ LowerSemicontinuous F ∧ ContinuousOn F (effectiveDomain F) ∧
      (∀ y ∈ effectiveDomain F, ∀ i, ∃! q, IsMinOn (fun q ↦ F (Function.update y i q)) univ q) ∧
      (∀ α : ℝ, Bornology.IsBounded {y | F y ≤ α}) ∧ x 0 ∈ effectiveDomain F ∧
      IsAltMinRun F x ∧ Tendsto x atTop (𝓝 z) ∧ ¬ IsCoordMin F z := by
  have hcont : Continuous fun x : Fin 2 → ℝ ↦ x 0 + x 1 := by fun_prop
  -- the solutions of the block problems
  have hb0 : ∀ y ∈ altMinWedge, ∃ q, Function.update y 0 q ∈ altMinWedge ∧
      ∀ r, Function.update y 0 r ∈ altMinWedge → q ≤ r := by
    intro y hy
    rcases eq_or_ne (y 1) 0 with h | h
    · refine ⟨-1, by simp [altMinWedge, h], fun r hr ↦ ?_⟩
      simp only [altMinWedge, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne, mem_union, mem_ofPred_eq] at hr
      rcases hr with hr | hr <;> linarith
    · refine ⟨y 1, ?_, fun r hr ↦ ?_⟩
      · simp only [altMinWedge, mem_union, mem_ofPred_eq, h, and_false, or_false] at hy
        simp only [altMinWedge, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne, mem_union, mem_ofPred_eq]
        exact .inl ⟨by linarith, by linarith, by linarith, le_rfl⟩
      · simp only [altMinWedge, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne, mem_union, mem_ofPred_eq, h, and_false, or_false] at hr
        exact hr.2.2.2
  have hb1 : ∀ y ∈ altMinWedge, ∃ q, Function.update y 1 q ∈ altMinWedge ∧
      ∀ r, Function.update y 1 r ∈ altMinWedge → q ≤ r := by
    intro y hy
    refine ⟨max (y 0 / 2) 0, ?_, fun r hr ↦ ?_⟩
    · simp only [altMinWedge, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne, mem_union, mem_ofPred_eq] at hy ⊢
      rcases hy with hy | hy
      · rw [max_eq_left (by linarith)]
        exact .inl ⟨hy.1, hy.2.1, by linarith, by linarith⟩
      · rw [max_eq_right (by linarith)]
        exact .inr ⟨hy.1, hy.2.1, rfl⟩
    · simp only [altMinWedge, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne, mem_union, mem_ofPred_eq] at hr
      rcases hr with hr | hr <;> exact max_le (by linarith) (by linarith)
  have hmem : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ b, a ≤ 2 * b → b ≤ a → ![a, b] ∈ altMinWedge :=
    fun a h1 h2 b h3 h4 ↦ .inl (by simpa using ⟨h1, h2, h3, h4⟩)
  have hp1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have hp0 : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k ↦ by positivity
  have h0 : (![(1 / 2 : ℝ) ^ 0, (1 / 2) ^ (0 + 1)] : Fin 2 → ℝ) ∈ effectiveDomain wedgeAltMin := by
    rw [effectiveDomain_wedgeAltMin]
    exact hmem _ (hp0 0).le (hp1 0) _ (by norm_num) (by norm_num)
  refine ⟨wedgeAltMin, fun k ↦ ![(1 / 2) ^ k, (1 / 2) ^ (k + 1)], ![0, 0], ⟨fun x ↦ ?_, _, h0⟩,
    ?_, ?_, ?_, fun α ↦ ?_, h0, ?_, ?_, ?_⟩
  · by_cases hx : x ∈ altMinWedge
    · rw [wedgeAltMin_of_mem hx]
      exact EReal.bot_lt_coe _
    · rw [wedgeAltMin_of_notMem hx]
      exact bot_lt_top
  · exact LowerSemicontinuous.add_ereal (Continuous.lowerSemicontinuous_coe hcont)
      (lowerSemicontinuous_convexIndicator_iff.2 isClosed_altMinWedge)
  · rw [effectiveDomain_wedgeAltMin]
    exact (continuous_coe_real_ereal.comp hcont).continuousOn.congr fun x hx ↦ wedgeAltMin_of_mem hx
  · intro y hy i
    rw [effectiveDomain_wedgeAltMin] at hy
    simp only [isMinOn_univ_iff]
    obtain ⟨q, hq, hmin⟩ : ∃ q, Function.update y i q ∈ altMinWedge ∧
        ∀ r, Function.update y i r ∈ altMinWedge → q ≤ r := by
      fin_cases i
      exacts [hb0 y hy, hb1 y hy]
    exact ⟨q, fun r ↦ (wedgeAltMin_block hq hmin r).1, fun r hr ↦
      (wedgeAltMin_block hq hmin r).2 (hr q)⟩
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun x hx ↦ ?_
    have hxc : x ∈ altMinWedge := by
      by_contra h
      rw [mem_ofPred_eq, wedgeAltMin_of_notMem h, top_le_iff] at hx
      exact EReal.coe_ne_top _ hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]
    simp only [Real.norm_eq_abs, abs_le]
    rcases hxc with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨⟨by linarith, h2⟩, by linarith, by linarith⟩
    · obtain ⟨h1, h2, h3⟩ := h
      exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
  · intro k i
    rw [isMinOn_univ_iff]
    intro r
    fin_cases i
    · have h1 : Function.update ![(1 / 2 : ℝ) ^ k, (1 / 2) ^ (k + 1)] 0 ((1 / 2) ^ (k + 1))
          ∈ altMinWedge := by
        have := hmem ((1 / 2) ^ (k + 1)) (hp0 _).le (hp1 _) ((1 / 2) ^ (k + 1))
          (by linarith [hp0 (k + 1)]) le_rfl
        have h4 : Function.update ![(1 / 2 : ℝ) ^ k, (1 / 2) ^ (k + 1)] 0 ((1 / 2) ^ (k + 1))
            = ![(1 / 2) ^ (k + 1), (1 / 2) ^ (k + 1)] := by
          funext j
          fin_cases j <;> simp
        rwa [h4]
      have h2 := (wedgeAltMin_block (i := 0) h1 (fun q hq ↦ ?_) r).1
      · simpa using h2
      · simp only [altMinWedge, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
          Function.update_of_ne, mem_union, mem_ofPred_eq, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, (hp0 (k + 1)).ne', and_false, or_false] at hq
        exact hq.2.2.2
    · have h3 : altMinIter ![(1 / 2 : ℝ) ^ k, (1 / 2) ^ (k + 1)]
          ![(1 / 2) ^ (k + 1), (1 / 2) ^ (k + 1 + 1)] 1
            = ![(1 / 2) ^ (k + 1), (1 / 2) ^ (k + 1)] := by
        funext j
        fin_cases j <;> simp [altMinIter]
      have h1 : Function.update ![(1 / 2 : ℝ) ^ (k + 1), (1 / 2) ^ (k + 1)] 1
          ((1 / 2) ^ (k + 1 + 1))
          ∈ altMinWedge := by
        have := hmem ((1 / 2) ^ (k + 1)) (hp0 _).le (hp1 _) ((1 / 2) ^ (k + 1 + 1))
          (by rw [pow_succ _ (k + 1)]; linarith)
          (by rw [pow_succ _ (k + 1)]; linarith [hp0 (k + 1)])
        have h4 : Function.update ![(1 / 2 : ℝ) ^ (k + 1), (1 / 2) ^ (k + 1)] 1
            ((1 / 2) ^ (k + 1 + 1)) = ![(1 / 2) ^ (k + 1), (1 / 2) ^ (k + 1 + 1)] := by
          funext j
          fin_cases j <;> simp
        rwa [h4]
      have h2 := (wedgeAltMin_block (i := 1) h1 (fun q hq ↦ ?_) r).1
      · simp only [Fin.mk_one, Fin.isValue, h3]
        simpa using h2
      · simp only [altMinWedge, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
          Function.update_of_ne, mem_union, mem_ofPred_eq, Matrix.cons_val_zero] at hq
        rw [pow_succ _ (k + 1)]
        rcases hq with hq | hq
        · linarith
        · linarith [hp0 (k + 1)]
  · have h : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [tendsto_pi_nhds, Fin.forall_fin_two]
    exact ⟨h, h.comp (tendsto_add_atTop_nat 1)⟩
  · intro h
    have h1 := h.2 0 (-1)
    have h2 : (![0, 0] : Fin 2 → ℝ) ∈ altMinWedge := by simp [altMinWedge]
    have h3 : Function.update (![0, 0] : Fin 2 → ℝ) 0 (-1) ∈ altMinWedge := by simp [altMinWedge]
    rw [wedgeAltMin_of_mem h2, wedgeAltMin_of_mem h3, EReal.coe_le_coe_iff] at h1
    norm_num at h1

/-! ### Powell's example -/

/-- **Powell's function** [Beck, Example 14.4][Beck], [Powell1973]:
`-x y - y z - z x + ∑ (|w| - 1)₊²`, where the sum is over `w = x, y, z`. -/
def powellFun (x : Fin 3 → ℝ) : ℝ :=
  -(x 0 * x 1) - x 1 * x 2 - x 2 * x 0 + ∑ i, max (|x i| - 1) 0 ^ 2

/-- The iterates of alternating minimization for Powell's function,
`(-1)ᵏ (-1 - ε, 1 + ε / 2, -1 - ε / 4)` with `ε = ε₀ / 8ᵏ`. -/
noncomputable def powellSeq (ε₀ : ℝ) (k : ℕ) : Fin 3 → ℝ :=
  (-1 : ℝ) ^ k • ![-1 - ε₀ / 8 ^ k, 1 + ε₀ / 8 ^ k / 2, -1 - ε₀ / 8 ^ k / 4]

/-- For `c ≠ 0`, `σ (1 + |c| / 2)` with the sign `σ` of `c` minimizes `w ↦ (|w| - 1)₊² - c w`. -/
private theorem powell_scalar {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc : 0 ≤ σ * c) (w : ℝ) :
    max (|σ * (1 + σ * c / 2)| - 1) 0 ^ 2 - c * (σ * (1 + σ * c / 2))
      ≤ max (|w| - 1) 0 ^ 2 - c * w := by
  have h1 : |σ * (1 + σ * c / 2)| = 1 + σ * c / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + σ * c / 2)]
    rcases hσ with rfl | rfl <;> simp
  have h2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h3 : c * w ≤ σ * c * |w| := by
    have : c * w = σ * c * (σ * w) := by linear_combination (-c * w) * h2
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rcases hσ with rfl | rfl
    · simpa using le_abs_self w
    · simpa using neg_le_abs w
  have h4 : c * (σ * (1 + σ * c / 2)) = σ * c * (1 + σ * c / 2) := by ring
  rw [h1, h4, add_sub_cancel_left, max_eq_left (by linarith)]
  set d := σ * c
  rcases le_total (|w| - 1) 0 with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (|w| - 1 - d / 2)]

private theorem powell_update {x : Fin 3 → ℝ} (i : Fin 3) (y : ℝ) :
    powellFun (Function.update x i y) = (max (|y| - 1) 0 ^ 2 - (x (i + 1) + x (i + 2)) * y)
      + (-(x (i + 1) * x (i + 2)) + max (|x (i + 1)| - 1) 0 ^ 2 + max (|x (i + 2)| - 1) 0 ^ 2) := by
  fin_cases i <;> simp [powellFun, Fin.sum_univ_three, Function.update_apply] <;> ring

/-- **Powell's example** [Beck, Example 14.4][Beck]: the iterates are a run of alternating
minimization for every `ε₀ ≥ 0`. [Beck] writes the points after each of the first six updates; this
is the closed form of all iterates. -/
theorem isAltMinRun_powellSeq {ε₀ : ℝ} (hε : 0 ≤ ε₀) :
    IsAltMinRun (fun x ↦ (powellFun x : EReal)) (powellSeq ε₀) := by
  intro k i
  rw [isMinOn_univ_iff]
  intro y
  rw [EReal.coe_le_coe_iff, powell_update, powell_update]
  gcongr ?_ + _
  set ε := ε₀ / 8 ^ (k + 1) with hεdef
  have hε8 : ε₀ / 8 ^ k = 8 * ε := by
    rw [hεdef, pow_succ]
    field_simp
  have hε0 : 0 ≤ ε := by positivity
  have hs : ((-1 : ℝ) ^ k = 1) ∨ ((-1 : ℝ) ^ k = -1) := neg_one_pow_eq_or ℝ k
  have hs' : -(-1 : ℝ) ^ k = 1 ∨ -(-1 : ℝ) ^ k = -1 := by
    rcases hs with h | h <;> simp [h]
  have hsq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rcases hs with h | h <;> simp [h]
  set σ := (-1 : ℝ) ^ k
  have hx : powellSeq ε₀ k = ![σ * (-1 - 8 * ε), σ * (1 + 4 * ε), σ * (-1 - 2 * ε)] := by
    funext j
    fin_cases j <;> simp [powellSeq, hε8, σ] <;> ring
  have hx' : powellSeq ε₀ (k + 1) = ![σ * (1 + ε), σ * (-1 - ε / 2), σ * (1 + ε / 4)] := by
    funext j
    fin_cases j <;> simp [powellSeq, pow_succ, σ, hεdef] <;> ring
  rw [hx, hx']
  fin_cases i
  · have h := powell_scalar (σ := σ) (c := σ * (2 * ε)) hs
      (by rw [← mul_assoc, hsq]; linarith) y
    rw [show σ * (1 + σ * (σ * (2 * ε)) / 2) = σ * (1 + ε) by
      linear_combination (σ * ε) * hsq] at h
    convert h using 3 <;> simp [altMinIter] <;> ring
  · have h := powell_scalar (σ := -σ) (c := -σ * ε) hs'
      (by rw [show -σ * (-σ * ε) = σ * σ * ε by ring, hsq]; linarith) y
    rw [show -σ * (1 + -σ * (-σ * ε) / 2) = σ * (-1 - ε / 2) by
      linear_combination (-σ * ε / 2) * hsq] at h
    convert h using 3 <;> simp [altMinIter] <;> ring
  · have h := powell_scalar (σ := σ) (c := σ * (ε / 2)) hs
      (by rw [← mul_assoc, hsq]; linarith) y
    rw [show σ * (1 + σ * (σ * (ε / 2)) / 2) = σ * (1 + ε / 4) by
      linear_combination (σ * ε / 4) * hsq] at h
    convert h using 3 <;> simp [altMinIter] <;> ring

/-- **Powell's example: the limit points of a run need not be stationary** [Beck, Example
14.4][Beck]: the iterates with even numbers converge to `(-1, 1, -1)` and those with odd numbers to
`(1, -1, 1)`. -/
theorem tendsto_powellSeq (ε₀ : ℝ) :
    Tendsto (fun k ↦ powellSeq ε₀ (2 * k)) atTop (𝓝 ![-1, 1, -1]) ∧
      Tendsto (fun k ↦ powellSeq ε₀ (2 * k + 1)) atTop (𝓝 ![1, -1, 1]) := by
  have h : Tendsto (fun k : ℕ ↦ ε₀ / 8 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h1 : Tendsto (fun k : ℕ ↦ ![-1 - ε₀ / 8 ^ k, 1 + ε₀ / 8 ^ k / 2, -1 - ε₀ / 8 ^ k / 4]) atTop
      (𝓝 ![-1, 1, -1]) := by
    rw [tendsto_pi_nhds]
    intro j
    fin_cases j
    · simpa using h.const_sub (-1)
    · simpa using (h.div_const 2).const_add 1
    · simpa using (h.div_const 4).const_sub (-1)
  constructor
  · refine (h1.comp (tendsto_id.const_mul_atTop' (two_pos))).congr fun k ↦ ?_
    simp [powellSeq, pow_mul]
  · have h2 := (h1.comp ((tendsto_add_atTop_nat 1).comp
      (tendsto_id.const_mul_atTop' (two_pos)))).const_smul (-1 : ℝ)
    have h3 : (-1 : ℝ) • (![-1, 1, -1] : Fin 3 → ℝ) = ![1, -1, 1] := by simp
    rw [h3] at h2
    refine h2.congr fun k ↦ ?_
    simp [powellSeq, pow_succ]

/-- At the two limit points of the iterates the partial derivative of Powell's function in the
second variable is `2` and `-2`, so they are not stationary. -/
theorem hasDerivAt_powellFun :
    HasDerivAt (fun y ↦ powellFun (Function.update ![-1, 1, -1] 1 y)) 2 1 ∧
      HasDerivAt (fun y ↦ powellFun (Function.update ![1, -1, 1] 1 y)) (-2) (-1) := by
  have h : ∀ w : ℝ, |w| = 1 → HasDerivAt (fun y : ℝ ↦ max (|y| - 1) 0 ^ 2) 0 w := by
    intro w hw
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun y ↦ (y - w) ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun y ↦ ?_)
      have h1 : |y| - 1 ≤ |y - w| := by
        rw [← hw]
        exact abs_sub_abs_le_abs_sub y w
      have h2 : max (|y| - 1) 0 ≤ |y - w| := max_le h1 (abs_nonneg _)
      have h3 : max (|w| - 1) 0 = 0 := by simp [hw]
      rw [h3]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, smul_zero,
        norm_pow, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (le_max_right _ _)]
      gcongr
    · have := Asymptotics.isLittleO_pow_sub_sub w (one_lt_two)
      simpa using this
  constructor
  · simp only [powell_update]
    refine ((((h 1 (by simp)).sub ((hasDerivAt_id (1 : ℝ)).const_mul _)).add_const _)
      ).congr_deriv ?_
    simp
    norm_num
  · simp only [powell_update]
    refine ((((h (-1) (by simp)).sub ((hasDerivAt_id (-1 : ℝ)).const_mul _)).add_const _)
      ).congr_deriv ?_
    simp
    norm_num

/-- The limit points of the iterates are not coordinate-wise minima of Powell's function: at both of
them the value is `2`, and changing the second variable to `0` gives `0`. -/
theorem not_isCoordMin_powellFun :
    ¬ IsCoordMin (fun x ↦ (powellFun x : EReal)) ![-1, 1, -1] ∧
      ¬ IsCoordMin (fun x ↦ (powellFun x : EReal)) ![1, -1, 1] := by
  constructor <;> intro h <;> have h1 := EReal.coe_le_coe_iff.1 (h.2 1 0) <;>
    norm_num [powellFun, Fin.sum_univ_three, Function.update_apply] at h1

/-- Powell's function is continuously differentiable. -/
theorem contDiff_powellFun : ContDiff ℝ 1 powellFun := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ max t 0 ^ 2) (2 * max t 0) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [max_eq_right ht.le, mul_zero]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds ht] with y hy
      simp [max_eq_right hy.le]
    · rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun y : ℝ ↦ (y - 0) ^ 2) ?_
        (by simpa using Asymptotics.isLittleO_pow_sub_sub (0 : ℝ) one_lt_two)
      refine Asymptotics.IsBigO.of_bound 1 (.of_forall fun y ↦ ?_)
      have h1 : |max y 0| ≤ |y| := by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self y) (abs_nonneg y)
      simpa using sq_le_sq' (by linarith [abs_nonneg y, neg_abs_le (max y 0)])
        ((le_abs_self _).trans h1)
    · rw [max_eq_left ht.le]
      have h1 := hasDerivAt_pow 2 t
      refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with y hy
      simp [max_eq_left hy.le]
  have h1 : ContDiff ℝ 1 fun t : ℝ ↦ max t 0 ^ 2 := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (h t).differentiableAt, ?_⟩
    rw [funext fun t ↦ (h t).deriv]
    fun_prop
  have h2 : ∀ y : ℝ, max (|y| - 1) 0 ^ 2 = max (y - 1) 0 ^ 2 + max (-y - 1) 0 ^ 2 := by
    intro y
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, max_eq_right (by linarith : -y - 1 ≤ 0)]
      ring
    · rw [abs_of_nonpos hy, max_eq_right (by linarith : y - 1 ≤ 0)]
      ring
  have h3 : ∀ i : Fin 3, ContDiff ℝ 1 fun x : Fin 3 → ℝ ↦ max (|x i| - 1) 0 ^ 2 := fun i ↦ by
    simp only [h2]
    exact (h1.comp (by fun_prop : ContDiff ℝ 1 fun x : Fin 3 → ℝ ↦ x i - 1)).add
      (h1.comp (by fun_prop : ContDiff ℝ 1 fun x : Fin 3 → ℝ ↦ -x i - 1))
  have h4 : ContDiff ℝ 1 fun x : Fin 3 → ℝ ↦ -(x 0 * x 1) - x 1 * x 2 - x 2 * x 0 := by fun_prop
  exact h4.add (ContDiff.sum fun i _ ↦ h3 i)

/-! ### A nonsmooth convex function -/

/-- The convex function `|3 a + 4 b| + |a - 2 b|` [Beck, Example 14.5][Beck]. -/
def absAltMin (x : Fin 2 → ℝ) : ℝ := |3 * x 0 + 4 * x 1| + |x 0 - 2 * x 1|

/-- The function is convex. -/
theorem convexOn_absAltMin : ConvexOn ℝ univ absAltMin := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [absAltMin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∀ s t : ℝ, |a * s + b * t| ≤ a * |s| + b * |t| := fun s t ↦
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 := h (3 * x 0 + 4 * x 1) (3 * y 0 + 4 * y 1)
  have h2 := h (x 0 - 2 * x 1) (y 0 - 2 * y 1)
  rw [show 3 * (a * x 0 + b * y 0) + 4 * (a * x 1 + b * y 1)
    = a * (3 * x 0 + 4 * x 1) + b * (3 * y 0 + 4 * y 1) by ring,
    show a * x 0 + b * y 0 - 2 * (a * x 1 + b * y 1)
    = a * (x 0 - 2 * x 1) + b * (y 0 - 2 * y 1) by ring]
  linarith

private theorem absAltMin_block_zero (b a : ℝ) :
    |3 * (-(4 / 3) * b) + 4 * b| + |-(4 / 3) * b - 2 * b| + 2 * |a - -(4 / 3) * b|
      ≤ |3 * a + 4 * b| + |a - 2 * b| := by
  have h1 : |3 * (-(4 / 3) * b) + 4 * b| = 0 := by rw [abs_eq_zero]; ring
  have h2 : |3 * a + 4 * b| = 3 * |a - -(4 / 3) * b| := by
    rw [← abs_of_pos (three_pos (α := ℝ)), ← abs_mul, abs_of_pos (three_pos (α := ℝ))]
    congr 1
    ring
  have h3 : |-(4 / 3) * b - 2 * b| ≤ |a - 2 * b| + |a - -(4 / 3) * b| := by
    rw [abs_sub_comm a (-(4 / 3) * b), add_comm]
    exact abs_sub_le _ _ _
  linarith

private theorem absAltMin_block_one (a b : ℝ) :
    |3 * a + 4 * (-(3 / 4) * a)| + |a - 2 * (-(3 / 4) * a)| + 2 * |b - -(3 / 4) * a|
      ≤ |3 * a + 4 * b| + |a - 2 * b| := by
  have h1 : |3 * a + 4 * (-(3 / 4) * a)| = 0 := by rw [abs_eq_zero]; ring
  have h2 : |3 * a + 4 * b| = 4 * |b - -(3 / 4) * a| := by
    rw [← abs_of_pos (four_pos (α := ℝ)), ← abs_mul, abs_of_pos (four_pos (α := ℝ))]
    congr 1
    ring
  have h3 : |a - 2 * (-(3 / 4) * a)| ≤ |a - 2 * b| + 2 * |b - -(3 / 4) * a| := by
    refine (abs_sub_le _ (2 * b) _).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_two]
  linarith

/-- **Coordinate-wise minima of a convex function need not be minima** [Beck, Example 14.5][Beck]:
each point `(-4 α, 3 α)` is a coordinate-wise minimum of `|3 a + 4 b| + |a - 2 b|`, whose only
minimizer is `0`. -/
theorem isCoordMin_absAltMin (α : ℝ) :
    IsCoordMin (fun x ↦ (absAltMin x : EReal)) ![-4 * α, 3 * α] := by
  refine ⟨EReal.coe_lt_top _, fun i y ↦ ?_⟩
  rw [EReal.coe_le_coe_iff]
  fin_cases i
  · have h := absAltMin_block_zero (3 * α) y
    rw [show -(4 / 3) * (3 * α) = -4 * α by ring] at h
    simp only [absAltMin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
      Function.update_of_ne]
    linarith [abs_nonneg (y - -4 * α)]
  · have h := absAltMin_block_one (-4 * α) y
    rw [show -(3 / 4) * (-4 * α) = 3 * α by ring] at h
    simp only [absAltMin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
      Function.update_of_ne]
    linarith [abs_nonneg (y - 3 * α)]

/-- `0` is the only zero of `|3 a + 4 b| + |a - 2 b|`, so it is the only minimizer. -/
theorem absAltMin_eq_zero_iff {x : Fin 2 → ℝ} : absAltMin x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := abs_nonneg (3 * x 0 + 4 * x 1)
    have h2 := abs_nonneg (x 0 - 2 * x 1)
    rw [absAltMin] at h
    have h3 := abs_eq_zero.1 (show |3 * x 0 + 4 * x 1| = 0 by linarith)
    have h4 := abs_eq_zero.1 (show |x 0 - 2 * x 1| = 0 by linarith)
    funext j
    fin_cases j <;> simp <;> linarith
  · rintro rfl
    simp [absAltMin]

/-- **Every run for `|3 a + 4 b| + |a - 2 b|` is constant after the first step** [Beck, Example
14.5][Beck]: `x (k + 1) = (-(4 / 3) b, b)`, where `b` is the second coordinate of the start. So the
method stops at a point that is not a minimizer unless `b = 0`, whatever the first coordinate
is. -/
theorem IsAltMinRun.eq_of_absAltMin {x : ℕ → Fin 2 → ℝ}
    (h : IsAltMinRun (fun x ↦ (absAltMin x : EReal)) x) (k : ℕ) :
    x (k + 1) = ![-(4 / 3) * x 0 1, x 0 1] := by
  have step : ∀ k, x (k + 1) = ![-(4 / 3) * x k 1, x k 1] := by
    intro k
    have h1 := isMinOn_univ_iff.1 (h k 0) (-(4 / 3) * x k 1)
    have h2 := isMinOn_univ_iff.1 (h k 1) (-(3 / 4) * x (k + 1) 0)
    rw [EReal.coe_le_coe_iff] at h1 h2
    simp only [absAltMin, altMinIter, Function.update_self, ne_eq, one_ne_zero, zero_ne_one,
      not_false_eq_true, Function.update_of_ne, Fin.val_zero, Fin.val_one,
      zero_lt_one, ite_true, ite_false, not_lt_zero] at h1 h2
    have h3 := absAltMin_block_zero (x k 1) (x (k + 1) 0)
    have h4 := absAltMin_block_one (x (k + 1) 0) (x (k + 1) 1)
    have h5 := abs_eq_zero.1
      (le_antisymm (by linarith) (abs_nonneg (x (k + 1) 0 - -(4 / 3) * x k 1)))
    have h6 := abs_eq_zero.1
      (le_antisymm (by linarith) (abs_nonneg (x (k + 1) 1 - -(3 / 4) * x (k + 1) 0)))
    funext j
    fin_cases j <;> simp <;> linarith
  induction k with
  | zero => exact step 0
  | succ k ih =>
    rw [step (k + 1), ih]
    simp

/-! ### Alternating projections -/

/-- **The rate of alternating projections** as a case of the rate for two blocks
(`ConvexAnalysis.altMin_half_norm_sq_le`): let `C`, `D` be convex sets in an inner product space,
`v k` a point of `D` nearest to `u k`, and `u (k + 1)` a point of `C` nearest to `v k`. If for
every `k` there are `a ∈ C`, `b ∈ D` with `½ ‖a - b‖² ≤ m`, `‖u k - a‖ ≤ R₁` and `‖v k - b‖ ≤ R₂`,
then `½ ‖u (k + 1) - v (k + 1)‖² ≤ m + 2 min (R₁²) (R₂²) / (k + 4)`. If the distance of the sets is
attained, `m` can be half of its square. -/
theorem alternatingProjections_half_norm_sq_le {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {C D : Set G} (hC : Convex ℝ C) (hD : Convex ℝ D) {u v : ℕ → G}
    (hu : ∀ k, u k ∈ C) (hv : ∀ k, v k ∈ D)
    (h₁ : ∀ k, ∀ a ∈ C, ‖u (k + 1) - v k‖ ≤ ‖a - v k‖)
    (h₂ : ∀ k, ∀ b ∈ D, ‖u k - v k‖ ≤ ‖u k - b‖) {m R₁ R₂ : ℝ}
    (hR : ∀ k, ∃ a ∈ C, ∃ b ∈ D, ‖a - b‖ ^ 2 / 2 ≤ m ∧ ‖u k - a‖ ≤ R₁ ∧ ‖v k - b‖ ≤ R₂) (k : ℕ) :
    ‖u (k + 1) - v (k + 1)‖ ^ 2 / 2 ≤ m + 2 * min (R₁ ^ 2) (R₂ ^ 2) / (k + 4) := by
  have h := altMin_half_norm_sq_le (ContinuousLinearMap.id ℝ G) (-ContinuousLinearMap.id ℝ G) 0
    hC hD hu hv (by simpa [← sub_eq_add_neg] using h₁) (by simpa [← sub_eq_add_neg] using h₂)
    (by simpa [← sub_eq_add_neg] using hR) k
  have h1 : ‖ContinuousLinearMap.id ℝ G‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have h2 : min (‖ContinuousLinearMap.id ℝ G‖ ^ 2 * R₁ ^ 2)
      (‖-ContinuousLinearMap.id ℝ G‖ ^ 2 * R₂ ^ 2) ≤ min (R₁ ^ 2) (R₂ ^ 2) := by
    rw [norm_neg]
    exact min_le_min (mul_le_of_le_one_left (sq_nonneg _) h1)
      (mul_le_of_le_one_left (sq_nonneg _) h1)
  have h3 : u (k + 1) - v (k + 1) = ContinuousLinearMap.id ℝ G (u (k + 1)) +
      (-ContinuousLinearMap.id ℝ G) (v (k + 1)) - 0 := by simp [sub_eq_add_neg]
  rw [h3]
  refine h.trans ?_
  gcongr

end ConvexAnalysis
