/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Ekeland's variational principle

Let `f` be a lower semicontinuous function on a complete metric space `X`, bounded below, and
`x₀` a point with `f x₀ ≤ inf f + ε`. Ekeland's variational principle gives, for every `l > 0`, a
point `w` with
* `f w + (ε / l) d(w, x₀) ≤ f x₀`,
* `d(w, x₀) ≤ l`,
* `f w < f x + (ε / l) d(x, w)` for every `x ≠ w`:

`w` is the strict minimizer of the perturbed function `f + (ε / l) d(·, w)`
([Ekeland][Ekeland1974], [BC, Theorem 1.46][BC]). The proof builds a
sequence of nested closed sets `S (x n)`, where `S x = {y | f y + k d(y, x) ≤ f x}`, each
`x (n + 1)` almost minimizing `f` on `S (x n)`; it is a Cauchy sequence, and its limit is `w`.

## Main statements

* `ConvexAnalysis.exists_forall_lt_add_mul_dist_real`: the principle for a lower semicontinuous
  `f : X → ℝ` bounded below, with any start point and slope `k > 0`; the core of the file.
* `ConvexAnalysis.exists_dist_le_forall_lt_add_mul_dist_real`: the strong form for `f : X → ℝ`.
* `ConvexAnalysis.exists_forall_le_add_mul_dist_real`: the weak form for `f : X → ℝ`, with one `ε`.
* `ConvexAnalysis.exists_forall_lt_add_mul_dist`,
  `ConvexAnalysis.exists_dist_le_forall_lt_add_mul_dist`,
  `ConvexAnalysis.exists_forall_le_add_mul_dist`: the same for extended real valued `f : X → EReal`.
* `ConvexAnalysis.exists_isFixedPt_of_dist_le_sub`: **Caristi's fixed point theorem**
  [Caristi][Caristi1976]; no continuity of the map is needed.
* `ConvexAnalysis.norm_le_of_hasFDerivAt_of_eventually_le_add_mul_norm`: a point where `f` is
  minimal up to `c ‖y - x‖` has `‖f' x‖ ≤ c`.
* `ConvexAnalysis.exists_dist_le_norm_fderiv_le`,
  `ConvexAnalysis.exists_forall_le_add_norm_fderiv_le`,
  `ConvexAnalysis.exists_forall_le_add_norm_gradient_le`: a differentiable function bounded below
  on a Banach space has approximate critical points: `f x ≤ inf f + ε` and `‖f' x‖ ≤ ε`.
* `ConvexAnalysis.exists_forall_le_of_forall_exists_ne_add_dist_le`: [Takahashi][Takahashi1991]'s
  minimization theorem; `ConvexAnalysis.exists_mem_of_forall_exists_dist_le_sub` and
  `ConvexAnalysis.exists_subset_singleton_of_forall_dist_le_sub`: the Caristi–Kirk theorem for
  set-valued maps.
* `ConvexAnalysis.completeSpace_of_forall_exists_forall_le_add_mul_dist`: the converse, a metric
  space where the weak form holds for continuous functions is complete ([Weston][Weston1977],
  [Sullivan][Sullivan1981]).

Mathlib has neither Ekeland's principle nor Caristi's theorem; Mathlib PR #42507 (Caristi) was
closed unmerged.

## References

* [I. Ekeland, *On the variational principle*][Ekeland1974], J. Math. Anal. Appl. 47 (1974),
  324–353.
* [J. Caristi, *Fixed point theorems for mappings satisfying inwardness conditions*][Caristi1976],
  Trans. Amer. Math. Soc. 215 (1976), 241–251.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Theorem 1.46.
* [J. D. Weston, *A characterization of metric completeness*][Weston1977], Proc. Amer. Math. Soc. 64
  (1977), 186–188.
* [F. Sullivan, *A characterization of complete metric spaces*][Sullivan1981], Proc. Amer. Math.
  Soc. 83 (1981), 345–346.
* [W. Takahashi, *Existence theorems generalizing fixed point theorems for multivalued
  mappings*][Takahashi1991], in *Fixed Point Theory and Applications*, Pitman Res. Notes Math. 252,
  Longman, 1991, 397–406.

## Tags

Ekeland's variational principle, Caristi fixed point theorem, Takahashi's theorem, complete metric
space, approximate minimizer
-/

public section

open Set Filter Topology Function

namespace ConvexAnalysis

section MetricSpace

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Ekeland's variational principle**, the core form: for a lower semicontinuous `f : X → ℝ`
that is bounded below on a complete metric space, every start point `x₀` and every slope `k > 0`,
some point `w` has `f w + k d(w, x₀) ≤ f x₀` and is the strict minimizer of `f + k d(·, w)`. -/
theorem exists_forall_lt_add_mul_dist_real {f : X → ℝ} (hf : LowerSemicontinuous f)
    (hbdd : BddBelow (range f)) {k : ℝ} (hk : 0 < k) (x₀ : X) :
    ∃ w, f w + k * dist w x₀ ≤ f x₀ ∧ ∀ x, x ≠ w → f w < f x + k * dist x w := by
  -- the sets `S x` of points that `f` improves by `k` times their distance to `x`
  set S : X → Set X := fun x ↦ {y | f y + k * dist y x ≤ f x} with hS
  have hSc : ∀ x, IsClosed (S x) := fun x ↦
    (hf.add (continuous_const.mul (continuous_id.dist continuous_const)).lowerSemicontinuous
      ).isClosed_preimage (f x)
  have hself : ∀ x, x ∈ S x := fun x ↦ by simp [S]
  have htrans : ∀ x y, y ∈ S x → S y ⊆ S x := by
    intro x y hy z hz
    simp only [S, mem_ofPred_eq] at hy hz ⊢
    nlinarith [dist_triangle z y x]
  -- points that almost minimize `f` on `S x`
  have hnear : ∀ x (δ : ℝ), 0 < δ → ∃ y ∈ S x, ∀ z ∈ S x, f y ≤ f z + δ := by
    intro x δ hδ
    have hne : (f '' S x).Nonempty := ⟨f x, x, hself x, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (f '' S x)) hδ)
    refine ⟨y, hy, fun z hz ↦ ?_⟩
    have := csInf_le (hbdd.mono (image_subset_range _ _)) (mem_image_of_mem f hz)
    linarith
  -- after an almost minimizer, the sets are small
  have hdist : ∀ x y (δ : ℝ), y ∈ S x → (∀ z ∈ S x, f y ≤ f z + δ) →
      ∀ z ∈ S y, k * dist z y ≤ δ := by
    intro x y δ hyS hy z hz
    have := hy z (htrans x y hyS hz)
    simp only [S, mem_ofPred_eq] at hz
    linarith
  choose! g hgS hgle using fun x (n : ℕ) ↦ hnear x (k * (1 / 2) ^ n) (by positivity)
  obtain ⟨u, hu0, hus⟩ : ∃ u : ℕ → X, u 0 = x₀ ∧ ∀ n, u (n + 1) = g (u n) n :=
    ⟨fun n ↦ Nat.rec x₀ (fun n y ↦ g y n) n, rfl, fun _ ↦ rfl⟩
  have hstep : ∀ n, u (n + 1) ∈ S (u n) := fun n ↦ hus n ▸ hgS _ _
  have hmono : ∀ n m, n ≤ m → S (u m) ⊆ S (u n) := fun n m hnm ↦ by
    induction m, hnm using Nat.le_induction with
    | base => exact subset_refl _
    | succ m _ ih => exact (htrans _ _ (hstep m)).trans ih
  have hsmall : ∀ n, ∀ z ∈ S (u (n + 1)), dist z (u (n + 1)) ≤ (1 / 2) ^ n := by
    intro n z hz
    have := hdist (u n) (u (n + 1)) _ (hstep n) (hus n ▸ hgle (u n) n) z hz
    exact le_of_mul_le_mul_left this hk
  have hmem : ∀ n m, n ≤ m → u (m + 1) ∈ S (u (n + 1)) := fun n m hnm ↦
    hmono (n + 1) (m + 1) (by omega) (hself _)
  have hgeom : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcauchy : CauchySeq fun n ↦ u (n + 1) :=
    cauchySeq_of_le_tendsto_0' _ (fun n m hnm ↦ by
      rw [dist_comm]
      exact hsmall n _ (hmem n m hnm)) hgeom
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hwS : ∀ n, w ∈ S (u (n + 1)) := fun n ↦
    (hSc _).mem_of_tendsto hw (eventually_atTop.2 ⟨n, fun m hm ↦ hmem n m hm⟩)
  refine ⟨w, ?_, fun x hx ↦ ?_⟩
  · have h := hmono 0 1 zero_le_one (hwS 0)
    rw [hu0] at h
    exact h
  · by_contra hle
    have hxS : x ∈ S w := not_lt.1 hle
    -- `x` lies in every `S (u (n + 1))`, so the sequence also tends to `x`
    have hxt : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 x) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hgeom)
      rw [dist_comm]
      exact hsmall n x (htrans _ _ (hwS n) hxS)
    exact hx (tendsto_nhds_unique hw hxt).symm

/-- **Ekeland's variational principle**, strong form for a real valued function
([Ekeland][Ekeland1974], [BC, Theorem 1.46][BC]): let `f : X → ℝ`
be lower semicontinuous on a complete metric space and `f x₀ ≤ inf f + ε`. For every `l > 0`, some
`w` within distance `l` of `x₀` has `f w + (ε / l) d(w, x₀) ≤ f x₀` and is the strict minimizer of
`f + (ε / l) d(·, w)`. -/
theorem exists_dist_le_forall_lt_add_mul_dist_real {f : X → ℝ} (hf : LowerSemicontinuous f)
    {x₀ : X} {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) (hx₀ : ∀ x, f x₀ ≤ f x + ε) :
    ∃ w, f w + ε / l * dist w x₀ ≤ f x₀ ∧ dist w x₀ ≤ l ∧
      ∀ x, x ≠ w → f w < f x + ε / l * dist x w := by
  have hbdd : BddBelow (range f) := ⟨f x₀ - ε, by
    rintro _ ⟨x, rfl⟩
    linarith [hx₀ x]⟩
  obtain ⟨w, h1, h2⟩ := exists_forall_lt_add_mul_dist_real hf hbdd (div_pos hε hl) x₀
  refine ⟨w, h1, ?_, h2⟩
  have h3 : ε / l * dist w x₀ ≤ ε / l * l := by
    rw [div_mul_cancel₀ ε hl.ne']
    linarith [hx₀ w]
  exact le_of_mul_le_mul_left h3 (div_pos hε hl)

/-- **Ekeland's variational principle**, weak form for a real valued function: for a lower
semicontinuous `f : X → ℝ` bounded below on a complete metric space and `ε > 0`, below every value
`f x₀` there is a point `w` that minimizes `f + ε d(·, w)`. -/
theorem exists_forall_le_add_mul_dist_real {f : X → ℝ} (hf : LowerSemicontinuous f)
    (hbdd : BddBelow (range f)) {ε : ℝ} (hε : 0 < ε) (x₀ : X) :
    ∃ w, f w ≤ f x₀ ∧ ∀ x, f w ≤ f x + ε * dist x w := by
  obtain ⟨w, h1, h2⟩ := exists_forall_lt_add_mul_dist_real hf hbdd hε x₀
  refine ⟨w, ?_, fun x ↦ ?_⟩
  · nlinarith [dist_nonneg (x := w) (y := x₀)]
  · rcases eq_or_ne x w with rfl | hx
    · simp
    · exact (h2 x hx).le

/-- **Ekeland's variational principle**, core form for an extended real valued function: for a
lower semicontinuous `f : X → EReal` bounded below by a real number on a complete metric space,
every start point `x₀` with `f x₀ < ⊤` and every slope `k > 0`, some `w` has
`f w + k d(w, x₀) ≤ f x₀` and is the strict minimizer of `f + k d(·, w)`. The proof applies
`exists_forall_lt_add_mul_dist_real` on the closed set `{y | f y ≤ f x₀}`, where `f` is finite. -/
theorem exists_forall_lt_add_mul_dist {f : X → EReal} (hf : LowerSemicontinuous f) {m : ℝ}
    (hm : ∀ x, (m : EReal) ≤ f x) {k : ℝ} (hk : 0 < k) {x₀ : X} (hx₀ : f x₀ ≠ ⊤) :
    ∃ w, f w + ((k * dist w x₀ : ℝ) : EReal) ≤ f x₀ ∧
      ∀ x, x ≠ w → f w < f x + ((k * dist x w : ℝ) : EReal) := by
  set S : Set X := {y | f y ≤ f x₀}
  have hS : IsClosed S := hf.isClosed_preimage (f x₀)
  have hx₀S : x₀ ∈ S := show f x₀ ≤ f x₀ from le_rfl
  have : CompleteSpace S := hS.completeSpace_coe
  have hfin : ∀ y : S, f y = ((f y).toReal : EReal) := fun y ↦
    (EReal.coe_toReal (y.2.trans_lt (lt_top_iff_ne_top.2 hx₀)).ne
      ((EReal.bot_lt_coe m).trans_le (hm y)).ne').symm
  set g : S → ℝ := fun y ↦ (f y).toReal
  have hg : LowerSemicontinuous g := by
    intro y t ht
    have ht' : (t : EReal) < f y := by
      rw [hfin y]
      exact EReal.coe_lt_coe_iff.2 ht
    filter_upwards [(continuous_subtypeVal.tendsto y).eventually (hf y.1 t ht')] with z hz
    rw [hfin z] at hz
    exact EReal.coe_lt_coe_iff.1 hz
  have hgb : BddBelow (range g) := ⟨m, by
    rintro _ ⟨y, rfl⟩
    have := hm y
    rw [hfin y] at this
    exact EReal.coe_le_coe_iff.1 this⟩
  obtain ⟨w, h1, h2⟩ := exists_forall_lt_add_mul_dist_real hg hgb hk ⟨x₀, hx₀S⟩
  have e0 : f x₀ = (g ⟨x₀, hx₀S⟩ : EReal) := hfin ⟨x₀, hx₀S⟩
  have e1 : f w = (g w : EReal) := hfin w
  refine ⟨w, ?_, fun x hx ↦ ?_⟩
  · rw [e0, e1, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 h1
  · by_cases hxS : x ∈ S
    · have h := h2 ⟨x, hxS⟩ fun h ↦ hx (congrArg Subtype.val h)
      have ex : f x = (g ⟨x, hxS⟩ : EReal) := hfin ⟨x, hxS⟩
      rw [e1, ex, ← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.2 h
    · have hx' : f x₀ < f x := not_le.1 hxS
      calc f w ≤ f x₀ := w.2
        _ < f x := hx'
        _ ≤ f x + ((k * dist x w : ℝ) : EReal) :=
          le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))

/-- **Ekeland's variational principle**, strong form: let `f : X → EReal` be lower semicontinuous
on a complete metric space, `f x₀ = a` finite, and `f x₀ ≤ inf f + ε`. For every `l > 0`, some `w`
within distance `l` of `x₀` has `f w + (ε / l) d(w, x₀) ≤ f x₀` and is the strict minimizer of
`f + (ε / l) d(·, w)` ([Ekeland][Ekeland1974], [BC, Theorem 1.46][BC], there for values in
`]-∞, +∞]`). The value `f w` is finite: by the first inequality and
`hx₀`, it lies between `a - ε` and `a`. -/
theorem exists_dist_le_forall_lt_add_mul_dist {f : X → EReal} (hf : LowerSemicontinuous f)
    {x₀ : X} {a : ℝ} (ha : f x₀ = a) {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hx₀ : ∀ x, f x₀ ≤ f x + ε) :
    ∃ w, f w + ((ε / l * dist w x₀ : ℝ) : EReal) ≤ f x₀ ∧ dist w x₀ ≤ l ∧
      ∀ x, x ≠ w → f w < f x + ((ε / l * dist x w : ℝ) : EReal) := by
  have hm : ∀ x, ((a - ε : ℝ) : EReal) ≤ f x := fun x ↦
    (EReal.coe_sub a ε).trans_le (EReal.sub_le_of_le_add (ha ▸ hx₀ x))
  obtain ⟨w, h1, h2⟩ := exists_forall_lt_add_mul_dist hf hm (div_pos hε hl)
    (ha ▸ EReal.coe_ne_top a)
  refine ⟨w, h1, ?_, h2⟩
  -- `f w` is a real number `b` with `b + (ε / l) d ≤ a ≤ b + ε`
  have hb : f w ≠ ⊤ := fun h ↦ by
    rw [h, EReal.top_add_coe, ha] at h1
    exact EReal.coe_ne_top a (top_le_iff.1 h1)
  have hbot : f w ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le (hm w)).ne'
  have e : f w = ((f w).toReal : EReal) := (EReal.coe_toReal hb hbot).symm
  have h3 := hx₀ w
  rw [e, ha, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h3
  have h4 : ε / l * dist w x₀ ≤ ε / l * l := by
    rw [div_mul_cancel₀ ε hl.ne']
    linarith
  exact le_of_mul_le_mul_left h4 (div_pos hε hl)

/-- **Ekeland's variational principle**, weak form for an extended real valued function: for a
lower semicontinuous `f : X → EReal` bounded below by a real number, `f x₀ < ⊤` and `ε > 0`, some
`w` with `f w ≤ f x₀` minimizes `f + ε d(·, w)`. -/
theorem exists_forall_le_add_mul_dist {f : X → EReal} (hf : LowerSemicontinuous f) {m : ℝ}
    (hm : ∀ x, (m : EReal) ≤ f x) {ε : ℝ} (hε : 0 < ε) {x₀ : X} (hx₀ : f x₀ ≠ ⊤) :
    ∃ w, f w ≤ f x₀ ∧ ∀ x, f w ≤ f x + ((ε * dist x w : ℝ) : EReal) := by
  obtain ⟨w, h1, h2⟩ := exists_forall_lt_add_mul_dist hf hm hε hx₀
  refine ⟨w, (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))).trans h1,
    fun x ↦ ?_⟩
  rcases eq_or_ne x w with rfl | hx
  · simp
  · exact (h2 x hx).le

/-- **Caristi's fixed point theorem**: let `φ : X → ℝ` be lower semicontinuous and bounded below
on a nonempty complete metric space. A map `T : X → X` with `d(x, T x) ≤ φ x - φ (T x)` for all
`x` has a fixed point. No continuity of `T` is needed [Caristi][Caristi1976]. The proof applies
the core form `ConvexAnalysis.exists_forall_lt_add_mul_dist_real` with slope `k = 1`: its point
`w` is the strict minimizer of `φ + d(·, w)`, which `T w ≠ w` would contradict. The weak form
with `ε = 1` does not suffice, since its inequality is not strict. -/
theorem exists_isFixedPt_of_dist_le_sub [Nonempty X] {T : X → X} {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ))
    (hT : ∀ x, dist x (T x) ≤ φ x - φ (T x)) : ∃ x, IsFixedPt T x := by
  obtain ⟨w, -, h⟩ :=
    exists_forall_lt_add_mul_dist_real hφ hbdd one_pos (Classical.arbitrary X)
  refine ⟨w, by_contra fun hne ↦ ?_⟩
  have h1 := h (T w) hne
  have h2 := hT w
  rw [dist_comm] at h2
  linarith

end MetricSpace

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `x` minimizes `f` up to `c ‖y - x‖` near `x`, then the derivative of `f` at `x` has norm
at most `c`. For `c = 0` this is Fermat's rule `f' = 0` at a local minimum. -/
theorem norm_le_of_hasFDerivAt_of_eventually_le_add_mul_norm {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    {c : ℝ} (hf : HasFDerivAt f f' x) (hc : 0 ≤ c)
    (h : ∀ᶠ y in 𝓝 x, f x ≤ f y + c * ‖y - x‖) : ‖f'‖ ≤ c := by
  have key : ∀ v, -(c * ‖v‖) ≤ f' v := by
    intro v
    have hline : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 x (by simp))
    refine ge_of_tendsto (hf.hasLineDerivAt v).tendsto_slope_zero_right ?_
    filter_upwards [hline.eventually h, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le] at ht
    rw [smul_eq_mul, le_inv_mul_iff₀ ht0]
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
  have h1 := key v
  have h2 := key (-v)
  rw [norm_neg, map_neg] at h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

variable [CompleteSpace E]

/-- **Approximate critical points** by Ekeland's principle: let `f : E → ℝ` be differentiable on a
Banach space and `f x₀ ≤ inf f + ε`. For every `l > 0`, some `x` within distance `l` of `x₀` has
`f x ≤ f x₀` and `‖f' x‖ ≤ ε / l`. With `l = √ε` both the distance and the norm of the derivative
are at most `√ε`. -/
theorem exists_dist_le_norm_fderiv_le {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E}
    {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) (hx₀ : ∀ x, f x₀ ≤ f x + ε) :
    ∃ x, f x ≤ f x₀ ∧ dist x x₀ ≤ l ∧ ‖fderiv ℝ f x‖ ≤ ε / l := by
  obtain ⟨w, h1, h2, h3⟩ := exists_dist_le_forall_lt_add_mul_dist_real
    hf.continuous.lowerSemicontinuous hε hl hx₀
  refine ⟨w, ?_, h2, ?_⟩
  · nlinarith [dist_nonneg (x := w) (y := x₀), div_pos hε hl]
  · refine norm_le_of_hasFDerivAt_of_eventually_le_add_mul_norm (hf w).hasFDerivAt
      (div_pos hε hl).le
      (Eventually.of_forall fun y ↦ ?_)
    rw [← dist_eq_norm]
    rcases eq_or_ne y w with rfl | hy
    · simp
    · exact (h3 y hy).le

/-- **Approximate critical points**: a differentiable function `f : E → ℝ` bounded below on a
Banach space has, for every `ε > 0`, a point `x` with `f x ≤ inf f + ε` and `‖f' x‖ ≤ ε`. -/
theorem exists_forall_le_add_norm_fderiv_le {f : E → ℝ} (hf : Differentiable ℝ f)
    (hbdd : BddBelow (range f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, (∀ y, f x ≤ f y + ε) ∧ ‖fderiv ℝ f x‖ ≤ ε := by
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ :=
    exists_lt_of_csInf_lt (range_nonempty f) (lt_add_of_pos_right (sInf (range f)) hε)
  have hx₀' : ∀ y, f x₀ ≤ f y + ε := fun y ↦ by
    linarith [csInf_le hbdd (mem_range_self y)]
  obtain ⟨x, h1, -, h3⟩ := exists_dist_le_norm_fderiv_le hf hε one_pos hx₀'
  exact ⟨x, fun y ↦ h1.trans (hx₀' y), by simpa using h3⟩

end Derivative

section Gradient

open scoped Gradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Approximate critical points** in a Hilbert space: a differentiable function `f : H → ℝ`
bounded below has, for every `ε > 0`, a point `x` with `f x ≤ inf f + ε` and `‖∇f x‖ ≤ ε`. -/
theorem exists_forall_le_add_norm_gradient_le {f : H → ℝ} (hf : Differentiable ℝ f)
    (hbdd : BddBelow (range f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, (∀ y, f x ≤ f y + ε) ∧ ‖∇ f x‖ ≤ ε := by
  obtain ⟨x, h1, h2⟩ := exists_forall_le_add_norm_fderiv_le hf hbdd hε
  refine ⟨x, h1, ?_⟩
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact h2

end Gradient

/-! ### Takahashi, Caristi–Kirk, and the converse -/

section Takahashi

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Takahashi's minimization theorem** [Takahashi][Takahashi1991]: if every point that is not a
minimizer can be improved by at least its distance, `f` attains its minimum. -/
theorem exists_forall_le_of_forall_exists_ne_add_dist_le [Nonempty X] {f : X → ℝ}
    (hf : LowerSemicontinuous f) (hbdd : BddBelow (range f))
    (h : ∀ x, (∃ y, f y < f x) → ∃ y, y ≠ x ∧ f y + dist y x ≤ f x) :
    ∃ w, ∀ x, f w ≤ f x := by
  obtain ⟨w, -, hw⟩ := exists_forall_lt_add_mul_dist_real hf hbdd one_pos (Classical.arbitrary X)
  refine ⟨w, fun x ↦ le_of_not_gt fun hlt ↦ ?_⟩
  obtain ⟨y, hyw, hy⟩ := h w ⟨x, hlt⟩
  have := hw y hyw
  linarith

/-- **Caristi–Kirk** for set-valued maps: some `x ∈ T x`. -/
theorem exists_mem_of_forall_exists_dist_le_sub [Nonempty X] {T : X → Set X} {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ))
    (hT : ∀ x, ∃ y ∈ T x, dist x y ≤ φ x - φ y) : ∃ x, x ∈ T x := by
  obtain ⟨w, -, h⟩ := exists_forall_lt_add_mul_dist_real hφ hbdd one_pos (Classical.arbitrary X)
  obtain ⟨y, hy, hd⟩ := hT w
  by_cases hyw : y = w
  · exact ⟨w, hyw ▸ hy⟩
  · have := h y hyw
    rw [dist_comm] at hd
    linarith

/-- Strong set-valued form (Ekeland's endpoint): some `x` has `T x ⊆ {x}`. -/
theorem exists_subset_singleton_of_forall_dist_le_sub [Nonempty X] {T : X → Set X}
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ))
    (hT : ∀ x, ∀ y ∈ T x, dist x y ≤ φ x - φ y) : ∃ x, T x ⊆ {x} := by
  obtain ⟨w, -, h⟩ := exists_forall_lt_add_mul_dist_real hφ hbdd one_pos (Classical.arbitrary X)
  refine ⟨w, fun y hy ↦ by_contra fun hyw ↦ ?_⟩
  have h1 := h y hyw
  have h2 := hT w y hy
  rw [dist_comm] at h2
  linarith

end Takahashi

/-- **Converse of Ekeland's principle** ([Weston][Weston1977], [Sullivan][Sullivan1981]): a metric
space in which the weak form holds for continuous functions bounded below is complete. -/
theorem completeSpace_of_forall_exists_forall_le_add_mul_dist {X : Type*} [MetricSpace X]
    (h : ∀ f : X → ℝ, Continuous f → BddBelow (range f) → ∀ ε : ℝ, 0 < ε →
      ∃ w, ∀ x, f w ≤ f x + ε * dist x w) :
    CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    ((UniformSpace.Completion.uniformContinuous_coe X).comp_cauchySeq hu)
  obtain ⟨w, hw⟩ := h (fun x ↦ dist (x : UniformSpace.Completion X) a)
    ((UniformSpace.Completion.continuous_coe X).dist continuous_const)
    ⟨0, by rintro _ ⟨x, rfl⟩; exact dist_nonneg⟩ (1 / 2) (by norm_num)
  have hd : ∀ n, dist (u n) w = dist (u n : UniformSpace.Completion X) w := fun n ↦
    (UniformSpace.Completion.dist_eq _ _).symm
  have h0 := tendsto_iff_dist_tendsto_zero.1 ha
  have h1 : Tendsto (fun n ↦ dist (u n : UniformSpace.Completion X) a + 1 / 2 * dist (u n) w)
      atTop (𝓝 (0 + 1 / 2 * dist a (w : UniformSpace.Completion X))) := by
    simp_rw [hd]
    exact h0.add ((ha.dist tendsto_const_nhds).const_mul _)
  have h2 : dist (w : UniformSpace.Completion X) a ≤
      0 + 1 / 2 * dist a (w : UniformSpace.Completion X) :=
    ge_of_tendsto' h1 fun n ↦ hw (u n)
  rw [dist_comm a] at h2
  have h3 : (w : UniformSpace.Completion X) = a :=
    dist_le_zero.1 (by linarith [dist_nonneg (x := (w : UniformSpace.Completion X)) (y := a)])
  refine ⟨w, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  simp_rw [hd, h3]
  exact h0

end ConvexAnalysis
