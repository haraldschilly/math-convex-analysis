/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Clarke
public import ConvexAnalysis.MaxRule

/-!
# Regular functions in the sense of Clarke

A function `f : E → ℝ` is *regular* at `x` in the sense of Clarke if in every direction `v` the
one-sided directional derivative `f'(x; v) = lim_{t → 0⁺} (f (x + t • v) - f x) / t` exists and
equals Clarke's generalized directional derivative `f°(x; v)`. Convex functions and strictly
differentiable functions are regular, and so are nonnegative multiples, finite sums, finite
maxima of regular functions and compositions with strictly differentiable maps. For regular
functions the sum rule, the max rule and the chain rule for Clarke's generalized gradient hold
with equality.

## Main definitions

* `ConvexAnalysis.ClarkeRegularAt f x`: `f` is regular at `x`.

## Main statements

* `ConvexAnalysis.clarkeRegularAt_iff_le_liminf`: `f` is regular at `x` iff `f°(x; v)` is at most
  the lower Dini derivative in every direction;
  `ConvexAnalysis.clarkeRegularAt_iff_hasDerivWithinAt`: for `f` Lipschitz near `x`, iff
  `t ↦ f (x + t • v)` has the right derivative `f°(x; v)` at `0`.
* `ConvexAnalysis.clarkeRegularAt_of_convexOn`,
  `ConvexAnalysis.clarkeRegularAt_of_hasStrictFDerivAt`: convex functions continuous at `x` and
  strictly differentiable functions are regular.
* `ConvexAnalysis.ClarkeRegularAt.const_smul`, `ConvexAnalysis.ClarkeRegularAt.add`,
  `ConvexAnalysis.clarkeRegularAt_sum`: nonnegative multiples, and sums of finitely many regular
  functions Lipschitz near `x`, are regular, with `(f + g)°(x; v) = f°(x; v) + g°(x; v)`
  (`ConvexAnalysis.ClarkeRegularAt.clarkeDeriv_add`).
* `ConvexAnalysis.ClarkeRegularAt.mem_clarkeSubdifferential_iff`: for regular `f`,
  `u ∈ ∂_C f x` iff `⟪v, u⟫ ≤ f'(x; v)` for every `v`, with Mathlib's right derivative
  `derivWithin (fun t ↦ f (x + t • v)) (Ici 0) 0` as `f'(x; v)`.
* `ConvexAnalysis.clarkeSubdifferential_add_eq_of_clarkeRegularAt`,
  `ConvexAnalysis.clarkeSubdifferential_sum_eq_of_clarkeRegularAt`: equality in the sum rule,
  `∂_C (f + g) x = ∂_C f x + ∂_C g x` for regular `f` and `g`;
  `ConvexAnalysis.clarkeSubdifferential_sum_subset`: the inclusion for finite sums of functions
  Lipschitz near `x`.
* `ConvexAnalysis.clarkeDeriv_iSup_le`, `ConvexAnalysis.clarkeRegularAt_iSup`,
  `ConvexAnalysis.clarkeDeriv_iSup`: for finitely many `F i` continuous at `x`,
  `(⨆ i, F i)°(x; v)` is at most the largest `F i°(x; v)` over the active `i`, those with
  `F i x = ⨆ j, F j x`; if the active `F i` are regular, so is `⨆ i, F i`, with equality.
* `ConvexAnalysis.clarkeSubdifferential_iSup_subset`, `ConvexAnalysis.clarkeSubdifferential_iSup`:
  the **max rule** `∂_C (⨆ i, F i) x ⊆ convexHull (⋃ active i, ∂_C (F i) x)` for `F i` Lipschitz
  near `x` (complete `H`), with equality if the active `F i` are regular.
* `ConvexAnalysis.ClarkeRegularAt.clarkeDeriv_comp`, `ConvexAnalysis.ClarkeRegularAt.comp`,
  `ConvexAnalysis.clarkeSubdifferential_comp_eq_of_clarkeRegularAt`: the **chain rule with
  equality** `∂_C (f ∘ G) x = G'† (∂_C f (G x))` for `G` strictly differentiable at `x` and `f`
  Lipschitz near `G x` and regular at `G x`, and `f ∘ G` is regular at `x`; the same if `-f` is
  regular (`ConvexAnalysis.clarkeSubdifferential_comp_eq_of_clarkeRegularAt_neg`), and for a
  convex `f` continuous at `G x` (`ConvexAnalysis.clarkeSubdifferential_comp_eq_of_convexOn`).
  Equality for a surjective `G'` needs no regularity
  (`ConvexAnalysis.clarkeSubdifferential_comp_eq_of_surjective`, in `Clarke.lean`).

## Implementation notes

Regularity is stated with the difference quotients in `EReal`, like `f°(x; v)`, so that the
definition needs no hypothesis on `f`. Clarke defines it for `f` Lipschitz near `x`; then both
sides are finite (`clarkeRegularAt_iff_tendsto`, `clarkeRegularAt_iff_hasDerivWithinAt`).

The max rule reduces to the max rule of convex analysis (`subdifferential_iSup_eq_convexHull`) for
the convex functions `F i°(x; ·)` at `0`, all of which are active there: `∂_C (⨆ i, F i) x` is the
subdifferential of `(⨆ i, F i)°(x; ·)` at `0`, and `(⨆ i, F i)°(x; ·) ≤ ⨆ active i, F i°(x; ·)`,
with equality for regular `F i`. The convex hull needs no closure, also in infinite dimension: the
`∂_C (F i) x` are bounded, closed and convex, hence weakly compact, so the convex hull of their
union is weakly compact and therefore closed (`isClosed_convexHull_iUnion`).

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Chapter 2.
* [R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*][RW], Springer, 1998, Chapters 7 and 10
  (subdifferential regularity and calculus rules, in `ℝⁿ`).

## Tags

Clarke regularity, regular function, generalized gradient, sum rule, max rule, chain rule, nonsmooth
analysis
-/

@[expose] public section

open Set Filter Topology Function
open scoped InnerProductSpace Pointwise NNReal

namespace ConvexAnalysis

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x v : E}
  {K L : ℝ≥0} {U V : Set E}

/-- `f` is **regular** at `x` in the sense of Clarke [Clarke, Chapter 2][Clarke]: in every direction
`v` the one-sided directional derivative `f'(x; v) = lim_{t → 0⁺} (f (x + t • v) - f x) / t` exists
and equals Clarke's directional derivative `f°(x; v)`. The limit is taken in `EReal`, like
`f°(x; v)`. Clarke defines regularity for `f` Lipschitz near `x`; then both sides are finite and the
limit is the right derivative of `t ↦ f (x + t • v)` at `0`
(`clarkeRegularAt_iff_hasDerivWithinAt`). -/
def ClarkeRegularAt (f : E → ℝ) (x : E) : Prop :=
  ∀ v, Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0)
    (𝓝 (clarkeDeriv f x v))

/-- For a regular `f`, the difference quotients in the direction `v` tend to `f°(x; v)`. -/
theorem ClarkeRegularAt.tendsto (h : ClarkeRegularAt f x) (v : E) :
    Tendsto (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (clarkeDeriv f x v)) :=
  h v

/-- `f` is regular at `x` iff in every direction `f°(x; v)` is at most the lower Dini derivative
`liminf_{t → 0⁺} (f (x + t • v) - f x) / t`; the upper Dini derivative is always at most
`f°(x; v)` (`limsup_le_clarkeDeriv`). -/
theorem clarkeRegularAt_iff_le_liminf :
    ClarkeRegularAt f x ↔ ∀ v, clarkeDeriv f x v ≤
      liminf (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] 0) :=
  forall_congr' fun v ↦ ⟨fun h ↦ h.liminf_eq.ge,
    fun h ↦ tendsto_of_le_liminf_of_limsup_le h (limsup_le_clarkeDeriv f x v)⟩

/-- For `f` Lipschitz near `x`, regularity in terms of real difference quotients. -/
theorem clarkeRegularAt_iff_tendsto (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    ClarkeRegularAt f x ↔ ∀ v, Tendsto (fun t : ℝ ↦ (f (x + t • v) - f x) / t) (𝓝[>] 0)
      (𝓝 (clarkeDeriv f x v).toReal) := by
  refine forall_congr' fun v ↦ ?_
  have h := coe_toReal_clarkeDeriv hU hf v
  set r := (clarkeDeriv f x v).toReal
  rw [← h, EReal.tendsto_coe]

/-- For `f` Lipschitz near `x`, `f` is regular at `x` iff for every `v` the function
`t ↦ f (x + t • v)` has the right derivative `f°(x; v)` at `0`. -/
theorem clarkeRegularAt_iff_hasDerivWithinAt (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    ClarkeRegularAt f x ↔ ∀ v, HasDerivWithinAt (fun t : ℝ ↦ f (x + t • v))
      (clarkeDeriv f x v).toReal (Ici 0) 0 := by
  rw [clarkeRegularAt_iff_tendsto hU hf]
  refine forall_congr' fun v ↦ ?_
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  refine tendsto_congr fun t ↦ ?_
  simp [slope_def_field]

/-- For a regular `f` Lipschitz near `x`, the right derivative of `t ↦ f (x + t • v)` at `0` is
`f°(x; v)`. -/
theorem ClarkeRegularAt.derivWithin_eq (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (h : ClarkeRegularAt f x) (v : E) :
    derivWithin (fun t : ℝ ↦ f (x + t • v)) (Ici 0) 0 = (clarkeDeriv f x v).toReal :=
  ((clarkeRegularAt_iff_hasDerivWithinAt hU hf).1 h v).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Constant functions are regular. -/
theorem clarkeRegularAt_const (c : ℝ) (x : E) : ClarkeRegularAt (fun _ ↦ c) x := fun v ↦ by
  simp

/-- A convex function continuous at `x` is regular at `x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeRegularAt_of_convexOn (hf : ConvexOn ℝ univ f) (hfc : ContinuousAt f x) :
    ClarkeRegularAt f x :=
  tendsto_clarkeDeriv_of_convexOn hf hfc

/-- In finite dimension, a convex `f : E → ℝ` is regular everywhere. -/
theorem clarkeRegularAt_of_convexOn_of_finiteDimensional [FiniteDimensional ℝ E]
    (hf : ConvexOn ℝ univ f) (x : E) : ClarkeRegularAt f x :=
  clarkeRegularAt_of_convexOn hf ((hf.continuousOn isOpen_univ).continuousAt univ_mem)

/-- A strictly differentiable function is regular [Clarke, Chapter 2][Clarke]. -/
theorem clarkeRegularAt_of_hasStrictFDerivAt {f' : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' x) :
    ClarkeRegularAt f x := fun v ↦ by
  rw [clarkeDeriv_eq_of_hasStrictFDerivAt hf v]
  exact (continuous_coe_real_ereal.tendsto _).comp
    ((hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.congr fun t ↦ by
      rw [smul_eq_mul, div_eq_inv_mul])

/-- A function continuously differentiable near `x` is regular at `x`. -/
theorem clarkeRegularAt_of_contDiffAt (hf : ContDiffAt ℝ 1 f x) : ClarkeRegularAt f x :=
  clarkeRegularAt_of_hasStrictFDerivAt
    (hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)

/-- A nonnegative multiple of a regular function is regular. -/
theorem ClarkeRegularAt.const_smul (h : ClarkeRegularAt f x) {c : ℝ} (hc : 0 ≤ c) :
    ClarkeRegularAt (c • f) x := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul, Pi.zero_def]
    exact clarkeRegularAt_const 0 x
  intro v
  rw [clarkeDeriv_const_smul f x v hc]
  refine (((mulOrderIso hc).continuous.tendsto _).comp (h v)).congr fun t ↦ ?_
  simp only [comp_apply, mulOrderIso_apply, Pi.smul_apply, smul_eq_mul, ← EReal.coe_mul]
  congr 1
  ring

/-- The difference quotients of `f + g` tend to `f°(x; v) + g°(x; v)` for regular `f`, `g`
Lipschitz near `x`. -/
private theorem ClarkeRegularAt.tendsto_add (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V) (hfr : ClarkeRegularAt f x)
    (hgr : ClarkeRegularAt g x) (v : E) :
    Tendsto (fun t : ℝ ↦ ((((f + g) (x + t • v) - (f + g) x) / t : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (clarkeDeriv f x v + clarkeDeriv g x v)) := by
  rw [← coe_toReal_clarkeDeriv hU hf v, ← coe_toReal_clarkeDeriv hV hg v, ← EReal.coe_add,
    EReal.tendsto_coe]
  refine (((clarkeRegularAt_iff_tendsto hU hf).1 hfr v).add
    ((clarkeRegularAt_iff_tendsto hV hg).1 hgr v)).congr fun t ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- For regular `f` and `g` Lipschitz near `x`, `(f + g)°(x; v) = f°(x; v) + g°(x; v)`
[Clarke, Chapter 2][Clarke]. -/
theorem ClarkeRegularAt.clarkeDeriv_add (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V) (hfr : ClarkeRegularAt f x)
    (hgr : ClarkeRegularAt g x) (v : E) :
    clarkeDeriv (f + g) x v = clarkeDeriv f x v + clarkeDeriv g x v :=
  le_antisymm (clarkeDeriv_add_le hV hg v)
    ((hfr.tendsto_add hU hf hV hg hgr v).limsup_eq.symm.trans_le (limsup_le_clarkeDeriv _ x v))

/-- The sum of two regular functions Lipschitz near `x` is regular [Clarke, Chapter 2][Clarke]. -/
theorem ClarkeRegularAt.add (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (hV : V ∈ 𝓝 x)
    (hg : LipschitzOnWith L g V) (hfr : ClarkeRegularAt f x) (hgr : ClarkeRegularAt g x) :
    ClarkeRegularAt (f + g) x := fun v ↦ by
  rw [hfr.clarkeDeriv_add hU hf hV hg hgr v]
  exact hfr.tendsto_add hU hf hV hg hgr v

section Sum

variable {ι : Type*} {s : Finset ι} {F : ι → E → ℝ}

omit [NormedSpace ℝ E] in
/-- A finite sum of functions Lipschitz near `x` is Lipschitz near `x`. -/
theorem exists_lipschitzOnWith_sum (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (∑ i ∈ s, F i) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Pi.zero_def]
    exact ⟨0, univ, univ_mem, (LipschitzWith.const' (0 : ℝ)).lipschitzOnWith⟩
  | insert a s ha ih =>
    obtain ⟨K, U, hU, hK⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨L, V, hV, hL⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    exact ⟨K + L, U ∩ V, inter_mem hU hV,
      (hK.mono inter_subset_left).add (hL.mono inter_subset_right)⟩

/-- A finite sum of regular functions Lipschitz near `x` is regular [Clarke, Chapter 2][Clarke]. -/
theorem clarkeRegularAt_sum (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U)
    (hr : ∀ i ∈ s, ClarkeRegularAt (F i) x) : ClarkeRegularAt (∑ i ∈ s, F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Pi.zero_def]
    exact clarkeRegularAt_const 0 x
  | insert a s ha ih =>
    have hF' : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨K, U, hU, hK⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨L, V, hV, hL⟩ := exists_lipschitzOnWith_sum hF'
    rw [Finset.sum_insert ha]
    exact (hr a (Finset.mem_insert_self a s)).add hU hK hV hL
      (ih hF' fun i hi ↦ hr i (Finset.mem_insert_of_mem hi))

/-- For regular functions Lipschitz near `x`, `(∑ i, F i)°(x; v) = ∑ i, F i°(x; v)`. -/
theorem clarkeDeriv_sum_of_clarkeRegularAt
    (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U)
    (hr : ∀ i ∈ s, ClarkeRegularAt (F i) x) (v : E) :
    clarkeDeriv (∑ i ∈ s, F i) x v = ∑ i ∈ s, clarkeDeriv (F i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Pi.zero_def]
    exact clarkeDeriv_const 0 x v
  | insert a s ha ih =>
    have hF' : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hr' : ∀ i ∈ s, ClarkeRegularAt (F i) x := fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)
    obtain ⟨K, U, hU, hK⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨L, V, hV, hL⟩ := exists_lipschitzOnWith_sum hF'
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (hr a (Finset.mem_insert_self a s)).clarkeDeriv_add hU hK hV hL (clarkeRegularAt_sum hF' hr'),
      ih hF' hr']

end Sum

section Max

variable {ι : Type*} [Finite ι] [Nonempty ι] {F : ι → E → ℝ}

omit [NormedSpace ℝ E] in
/-- Near `x`, the maximum of finitely many functions continuous at `x` is attained at an active
index, one with `F i x = ⨆ j, F j x`. -/
private theorem eventually_exists_active (hc : ∀ i, ContinuousAt (F i) x) :
    ∀ᶠ y in 𝓝 x, ∃ i, F i x = ⨆ j, F j x ∧ F i y = ⨆ j, F j y := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ F j x)
  have h : ∀ j, ∀ᶠ y in 𝓝 x, F j x ≠ ⨆ k, F k x → F j y < F i₀ y := by
    intro j
    by_cases hj : F j x = ⨆ k, F k x
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · have hlt : F j x < F i₀ x :=
        hi₀ ▸ lt_of_le_of_ne (le_ciSup (Finite.bddAbove_range fun k ↦ F k x) j) hj
      filter_upwards [(hc j).eventually_lt (hc i₀) hlt] with y hy _ using hy
  filter_upwards [eventually_all.2 h] with y hy
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ F k y)
  refine ⟨j, ?_, hj⟩
  by_contra hne
  have h1 := hy j hne
  have h2 := le_ciSup (Finite.bddAbove_range fun k ↦ F k y) i₀
  linarith

/-- **Directional derivative of a maximum** [Clarke, Chapter 2][Clarke]: for finitely many `F i`
continuous at `x`, `(⨆ i, F i)°(x; v)` is at most the largest `F i°(x; v)` over the active
indices, those with `F i x = ⨆ j, F j x`. No Lipschitz hypothesis is needed. -/
theorem clarkeDeriv_iSup_le (hc : ∀ i, ContinuousAt (F i) x) (v : E) :
    clarkeDeriv (fun y ↦ ⨆ i, F i y) x v ≤
      ⨆ (i) (_ : F i x = ⨆ j, F j x), clarkeDeriv (F i) x v := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc' ↦ ?_
  have hq : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] 0, ∀ i, F i x = ⨆ j, F j x →
      (((F i (p.1 + p.2 • v) - F i p.1) / p.2 : ℝ) : EReal) < c := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : F i x = ⨆ j, F j x
    · have h : clarkeDeriv (F i) x v < c :=
        (le_iSup₂ (f := fun i (_ : F i x = ⨆ j, F j x) ↦ clarkeDeriv (F i) x v) i hi).trans_lt hc'
      exact (eventually_lt_of_limsup_lt h).mono fun p hp _ ↦ hp
    · exact Eventually.of_forall fun _ h ↦ absurd h hi
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hq, (tendsto_add_smul x v).eventually (eventually_exists_active hc),
    tendsto_snd.eventually self_mem_nhdsWithin] with p hp ⟨j, hj, hjF⟩ (hpos : 0 < p.2)
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hp j hj).le
  have h := le_ciSup (Finite.bddAbove_range fun k ↦ F k p.1) j
  rw [← hjF]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

omit [Nonempty ι] in
/-- For an active regular `F i`, `F i°(x; v)` is at most the lower Dini derivative of
`⨆ j, F j`. -/
private theorem clarkeDeriv_le_liminf_iSup {i : ι} (hi : F i x = ⨆ j, F j x)
    (hr : ClarkeRegularAt (F i) x) (v : E) :
    clarkeDeriv (F i) x v ≤ liminf (fun t : ℝ ↦
      ((((⨆ j, F j (x + t • v)) - ⨆ j, F j x) / t : ℝ) : EReal)) (𝓝[>] 0) := by
  rw [← (hr v).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  refine EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right ?_ ht.le)
  have := le_ciSup (Finite.bddAbove_range fun j ↦ F j (x + t • v)) i
  linarith

/-- **Regularity of a maximum** [Clarke, Chapter 2][Clarke]: for finitely many `F i` continuous at
`x`, `⨆ i, F i` is regular at `x` if the active `F i` are. -/
theorem clarkeRegularAt_iSup (hc : ∀ i, ContinuousAt (F i) x)
    (hr : ∀ i, F i x = ⨆ j, F j x → ClarkeRegularAt (F i) x) :
    ClarkeRegularAt (fun y ↦ ⨆ i, F i y) x :=
  clarkeRegularAt_iff_le_liminf.2 fun v ↦ (clarkeDeriv_iSup_le hc v).trans
    (iSup₂_le fun i hi ↦ clarkeDeriv_le_liminf_iSup hi (hr i hi) v)

/-- **Directional derivative of a maximum of regular functions** [Clarke, Chapter 2][Clarke]: for
finitely many `F i` continuous at `x` whose active members are regular,
`(⨆ i, F i)°(x; v)` is the largest `F i°(x; v)` over the active indices. -/
theorem clarkeDeriv_iSup (hc : ∀ i, ContinuousAt (F i) x)
    (hr : ∀ i, F i x = ⨆ j, F j x → ClarkeRegularAt (F i) x) (v : E) :
    clarkeDeriv (fun y ↦ ⨆ i, F i y) x v =
      ⨆ (i) (_ : F i x = ⨆ j, F j x), clarkeDeriv (F i) x v := by
  refine le_antisymm (clarkeDeriv_iSup_le hc v) (iSup₂_le fun i hi ↦ ?_)
  rw [((clarkeRegularAt_iSup hc hr) v).liminf_eq.symm]
  exact clarkeDeriv_le_liminf_iSup hi (hr i hi) v

omit [NormedSpace ℝ E] in
/-- The maximum of finitely many functions Lipschitz near `x` is Lipschitz near `x`. -/
theorem exists_lipschitzOnWith_iSup
    (hF : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (fun y ↦ ⨆ i, F i y) U := by
  choose K U hU hK using hF
  have := Fintype.ofFinite ι
  refine ⟨∑ i, K i, ⋂ i, U i, iInter_mem.2 hU, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hle : ∀ i, |F i y - F i z| ≤ (∑ i, K i : ℝ≥0) * dist y z := fun i ↦ by
    have h := (hK i).dist_le_mul y (mem_iInter.1 hy i) z (mem_iInter.1 hz i)
    rw [Real.dist_eq] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact NNReal.coe_le_coe.2 (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
  have hbdd : ∀ w, BddAbove (range fun i ↦ F i w) := fun w ↦ Finite.bddAbove_range _
  rw [Real.dist_eq, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine ciSup_le fun i ↦ ?_
    have := (abs_le.1 (hle i)).1
    have := le_ciSup (hbdd y) i
    linarith
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun i ↦ ?_
    have := (abs_le.1 (hle i)).2
    have := le_ciSup (hbdd z) i
    linarith

end Max

section Comp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {G' : E →L[ℝ] F}

/-- For `G` strictly differentiable at `x` and `φ` Lipschitz near `G x` and regular at `G x`, the
difference quotients of `φ ∘ G` at `x` in the direction `v` tend to `φ°(G x; G' v)`. -/
private theorem ClarkeRegularAt.tendsto_comp {φ : F → ℝ} (hr : ClarkeRegularAt φ (G x))
    (hG : HasStrictFDerivAt G G' x) {U : Set F} (hU : U ∈ 𝓝 (G x))
    (hf : LipschitzOnWith K φ U) (v : E) :
    Tendsto (fun t : ℝ ↦ ((((φ ∘ G) (x + t • v) - (φ ∘ G) x) / t : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (clarkeDeriv φ (G x) (G' v))) := by
  rw [← coe_toReal_clarkeDeriv hU hf (G' v), EReal.tendsto_coe]
  have hb := (tendsto_comp_sub_div_of_hasStrictFDerivAt hG hU hf v).comp
    (tendsto_const_nhds.prodMk tendsto_id : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] 0)
      (𝓝 x ×ˢ 𝓝[>] 0))
  have h := ((clarkeRegularAt_iff_tendsto hU hf).1 hr (G' v)).add hb
  rw [add_zero] at h
  refine h.congr fun t ↦ ?_
  simp only [comp_apply]
  ring

/-- **Chain rule with equality under regularity** [Clarke, Chapter 2][Clarke]: for `G` strictly
differentiable at `x` and `φ` Lipschitz near `G x` and regular at `G x`,
`(φ ∘ G)°(x; v) = φ°(G x; G' v)`. -/
theorem ClarkeRegularAt.clarkeDeriv_comp {φ : F → ℝ} (hr : ClarkeRegularAt φ (G x))
    (hG : HasStrictFDerivAt G G' x) {U : Set F} (hU : U ∈ 𝓝 (G x))
    (hf : LipschitzOnWith K φ U) (v : E) :
    clarkeDeriv (φ ∘ G) x v = clarkeDeriv φ (G x) (G' v) :=
  le_antisymm (clarkeDeriv_comp_le_of_hasStrictFDerivAt hG hU hf v)
    ((hr.tendsto_comp hG hU hf v).limsup_eq.symm.trans_le (limsup_le_clarkeDeriv _ x v))

/-- The composition of a function `φ` Lipschitz near `G x` and regular at `G x` with a map `G`
strictly differentiable at `x` is regular at `x` [Clarke, Chapter 2][Clarke]. -/
theorem ClarkeRegularAt.comp {φ : F → ℝ} (hr : ClarkeRegularAt φ (G x))
    (hG : HasStrictFDerivAt G G' x) {U : Set F} (hU : U ∈ 𝓝 (G x))
    (hf : LipschitzOnWith K φ U) : ClarkeRegularAt (φ ∘ G) x := fun v ↦ by
  rw [hr.clarkeDeriv_comp hG hU hf v]
  exact hr.tendsto_comp hG hU hf v

/-- `(φ ∘ G)°(x; v) = φ°(G x; G' v)` also if `-φ` is regular at `G x` [Clarke, Chapter 2][Clarke];
then `-(φ ∘ G)` is regular at `x` (`ClarkeRegularAt.comp`). -/
theorem clarkeDeriv_comp_eq_of_clarkeRegularAt_neg {φ : F → ℝ}
    (hr : ClarkeRegularAt (-φ) (G x)) (hG : HasStrictFDerivAt G G' x) {U : Set F}
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith K φ U) (v : E) :
    clarkeDeriv (φ ∘ G) x v = clarkeDeriv φ (G x) (G' v) := by
  have h := hr.clarkeDeriv_comp hG hU hf.neg (-v)
  rwa [map_neg, clarkeDeriv_neg, neg_neg, show (-φ) ∘ G = -(φ ∘ G) from rfl, clarkeDeriv_neg,
    neg_neg] at h

end Comp

end Deriv

section Subdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → ℝ} {x u : H}
  {K L : ℝ≥0} {U V : Set H}

/-- For a regular `f` Lipschitz near `x`, `u ∈ ∂_C f x` iff `⟪v, u⟫ ≤ f'(x; v)` for every `v`,
where `f'(x; v)` is the right derivative of `t ↦ f (x + t • v)` at `0`
[Clarke, Chapter 2][Clarke]. -/
theorem ClarkeRegularAt.mem_clarkeSubdifferential_iff (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hr : ClarkeRegularAt f x) :
    u ∈ clarkeSubdifferential f x ↔
      ∀ v, ⟪v, u⟫_ℝ ≤ derivWithin (fun t : ℝ ↦ f (x + t • v)) (Ici 0) 0 := by
  refine forall_congr' fun v ↦ ?_
  rw [hr.derivWithin_eq hU hf v, ← EReal.coe_le_coe_iff, coe_toReal_clarkeDeriv hU hf v]

/-- For regular `f` and `g` Lipschitz near `x`, `∂_C f x + ∂_C g x ⊆ ∂_C (f + g) x`. -/
theorem add_subset_clarkeSubdifferential_add_of_clarkeRegularAt (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V)
    (hfr : ClarkeRegularAt f x) (hgr : ClarkeRegularAt g x) :
    clarkeSubdifferential f x + clarkeSubdifferential g x ⊆ clarkeSubdifferential (f + g) x := by
  rintro _ ⟨u, hu, w, hw, rfl⟩ v
  rw [hfr.clarkeDeriv_add hU hf hV hg hgr, inner_add_right, EReal.coe_add]
  exact add_le_add (hu v) (hw v)

/-- **Sum rule with equality** for regular functions [Clarke, Chapter 2][Clarke]:
`∂_C (f + g) x = ∂_C f x + ∂_C g x` for `f` and `g` regular and Lipschitz near `x`; `f + g` is
regular as well (`ClarkeRegularAt.add`). -/
theorem clarkeSubdifferential_add_eq_of_clarkeRegularAt [CompleteSpace H] (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V)
    (hfr : ClarkeRegularAt f x) (hgr : ClarkeRegularAt g x) :
    clarkeSubdifferential (f + g) x = clarkeSubdifferential f x + clarkeSubdifferential g x :=
  Subset.antisymm (clarkeSubdifferential_add_subset hU hf hV hg)
    (add_subset_clarkeSubdifferential_add_of_clarkeRegularAt hU hf hV hg hfr hgr)

section Sum

variable {ι : Type*} {s : Finset ι} {F : ι → H → ℝ}

/-- **Sum rule** for finitely many functions Lipschitz near `x`:
`∂_C (∑ i, F i) x ⊆ ∑ i, ∂_C (F i) x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_sum_subset [CompleteSpace H]
    (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U) :
    clarkeSubdifferential (∑ i ∈ s, F i) x ⊆ ∑ i ∈ s, clarkeSubdifferential (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Pi.zero_def, clarkeSubdifferential_const,
      Set.singleton_zero]
  | insert a s ha ih =>
    have hF' : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨K, U, hU, hK⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨L, V, hV, hL⟩ := exists_lipschitzOnWith_sum hF'
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (clarkeSubdifferential_add_subset hU hK hV hL).trans (add_subset_add_left (ih hF'))

/-- **Sum rule with equality** for finitely many regular functions Lipschitz near `x`:
`∂_C (∑ i, F i) x = ∑ i, ∂_C (F i) x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferential_sum_eq_of_clarkeRegularAt [CompleteSpace H]
    (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U)
    (hr : ∀ i ∈ s, ClarkeRegularAt (F i) x) :
    clarkeSubdifferential (∑ i ∈ s, F i) x = ∑ i ∈ s, clarkeSubdifferential (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Pi.zero_def, clarkeSubdifferential_const,
      Set.singleton_zero]
  | insert a s ha ih =>
    have hF' : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hr' : ∀ i ∈ s, ClarkeRegularAt (F i) x := fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)
    obtain ⟨K, U, hU, hK⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨L, V, hV, hL⟩ := exists_lipschitzOnWith_sum hF'
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      clarkeSubdifferential_add_eq_of_clarkeRegularAt hU hK hV hL
        (hr a (Finset.mem_insert_self a s)) (clarkeRegularAt_sum hF' hr'), ih hF' hr']

end Sum

section Max

variable {ι : Type*} [Finite ι] [Nonempty ι] {F : ι → H → ℝ}

/-- The Clarke gradient of an active function `F i` with `F i°(x; ·) ≤ (⨆ j, F j)°(x; ·)` lies in
the Clarke gradient of the maximum; this holds for every active `F i` if the active functions are
regular. -/
private theorem clarkeSubdifferential_subset_iSup (hc : ∀ i, ContinuousAt (F i) x)
    (hr : ∀ i, F i x = ⨆ j, F j x → ClarkeRegularAt (F i) x) {i : ι} (hi : F i x = ⨆ j, F j x) :
    clarkeSubdifferential (F i) x ⊆ clarkeSubdifferential (fun y ↦ ⨆ j, F j y) x := by
  intro u hu v
  rw [clarkeDeriv_iSup hc hr v]
  exact (hu v).trans (le_iSup₂ (f := fun i (_ : F i x = ⨆ j, F j x) ↦ clarkeDeriv (F i) x v) i hi)

/-- **Max rule** for Clarke's generalized gradient [Clarke, Chapter 2][Clarke]: for finitely many
`F i : H → ℝ` Lipschitz near `x`, `∂_C (⨆ i, F i) x` lies in the convex hull of the `∂_C (F i) x`
over the active indices, those with `F i x = ⨆ j, F j x` (complete `H`). -/
theorem clarkeSubdifferential_iSup_subset [CompleteSpace H]
    (hF : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U) :
    clarkeSubdifferential (fun y ↦ ⨆ i, F i y) x ⊆
      convexHull ℝ (⋃ (i) (_ : F i x = ⨆ j, F j x), clarkeSubdifferential (F i) x) := by
  intro u hu
  have hc : ∀ i, ContinuousAt (F i) x := fun i ↦
    let ⟨_, _, hU, hK⟩ := hF i
    hK.continuousOn.continuousAt hU
  set I := {i // F i x = ⨆ j, F j x}
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ F j x)
  have : Nonempty I := ⟨⟨i₀, hi₀⟩⟩
  set G : I → H → EReal := fun i ↦ clarkeDeriv (F i) x
  have hG : ∀ i, ConvexFun (G i) := fun i ↦
    let ⟨_, _, hU, hK⟩ := hF i
    convexFun_clarkeDeriv hU hK
  have hGc : ∀ i, UpperSemicontinuousAt (G i) 0 := fun i ↦
    let ⟨_, _, hU, hK⟩ := hF i
    (continuous_clarkeDeriv hU hK).continuousAt.upperSemicontinuousAt
  have hu' : u ∈ subdifferential (fun v ↦ ⨆ i, G i v) 0 := by
    rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe (r := 0) (by simp [G])]
    intro v
    simpa [G, iSup_subtype', real_inner_comm] using (hu v).trans (clarkeDeriv_iSup_le hc v)
  rw [subdifferential_iSup_eq_convexHull hG hGc] at hu'
  refine convexHull_mono ?_ hu'
  simp only [iUnion_subset_iff]
  intro i _ w hw
  rw [← clarkeSubdifferential_eq_subdifferential] at hw
  exact mem_iUnion₂.2 ⟨i.1, i.2, hw⟩

/-- **Max rule with equality** for regular functions [Clarke, Chapter 2][Clarke]: for finitely many
`F i : H → ℝ` Lipschitz near `x` whose active members are regular at `x`,
`∂_C (⨆ i, F i) x` is the convex hull of the `∂_C (F i) x` over the active indices, and
`⨆ i, F i` is regular at `x` (`clarkeRegularAt_iSup`). -/
theorem clarkeSubdifferential_iSup [CompleteSpace H]
    (hF : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U)
    (hr : ∀ i, F i x = ⨆ j, F j x → ClarkeRegularAt (F i) x) :
    clarkeSubdifferential (fun y ↦ ⨆ i, F i y) x =
      convexHull ℝ (⋃ (i) (_ : F i x = ⨆ j, F j x), clarkeSubdifferential (F i) x) := by
  have hc : ∀ i, ContinuousAt (F i) x := fun i ↦
    let ⟨_, _, hU, hK⟩ := hF i
    hK.continuousOn.continuousAt hU
  refine Subset.antisymm (clarkeSubdifferential_iSup_subset hF)
    (convexHull_min ?_ (convex_clarkeSubdifferential _ x))
  simp only [iUnion_subset_iff]
  exact fun i hi ↦ clarkeSubdifferential_subset_iSup hc hr hi

end Max

end Subdifferential

/-! ### Chain rule with equality -/

section ChainRule

variable {H K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K'] {f : K' → ℝ} {G : H → K'}
  {G' : H →L[ℝ] K'} {x : H} {U : Set K'} {L : ℝ≥0}

/-- **Chain rule with equality under regularity** [Clarke, Chapter 2][Clarke]:
`∂_C (f ∘ G) x = G'† (∂_C f (G x))` for `G` strictly differentiable at `x` and `f` Lipschitz near
`G x` and regular at `G x`; `f ∘ G` is regular at `x` as well (`ClarkeRegularAt.comp`). -/
theorem clarkeSubdifferential_comp_eq_of_clarkeRegularAt (hG : HasStrictFDerivAt G G' x)
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) (hr : ClarkeRegularAt f (G x)) :
    clarkeSubdifferential (f ∘ G) x =
      (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) :=
  (clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt hG hU hf).antisymm
    (image_adjoint_subset_clarkeSubdifferential_comp fun v ↦
      (hr.clarkeDeriv_comp hG hU hf v).ge)

/-- **Chain rule with equality** if `-f` is regular at `G x` [Clarke, Chapter 2][Clarke]:
`∂_C (f ∘ G) x = G'† (∂_C f (G x))` for `G` strictly differentiable at `x` and `f` Lipschitz near
`G x`. -/
theorem clarkeSubdifferential_comp_eq_of_clarkeRegularAt_neg (hG : HasStrictFDerivAt G G' x)
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) (hr : ClarkeRegularAt (-f) (G x)) :
    clarkeSubdifferential (f ∘ G) x =
      (ContinuousLinearMap.adjoint G') '' clarkeSubdifferential f (G x) :=
  (clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt hG hU hf).antisymm
    (image_adjoint_subset_clarkeSubdifferential_comp fun v ↦
      (clarkeDeriv_comp_eq_of_clarkeRegularAt_neg hr hG hU hf v).ge)

/-- **Chain rule for a convex outer function** [Clarke, Chapter 2][Clarke]: for `G` strictly
differentiable at `x` and `f` convex and continuous at `G x`,
`∂_C (f ∘ G) x = G'† (∂ f (G x))`, with the subdifferential of convex analysis on the right. -/
theorem clarkeSubdifferential_comp_eq_of_convexOn (hG : HasStrictFDerivAt G G' x)
    (hf : ConvexOn ℝ univ f) (hfc : ContinuousAt f (G x)) :
    clarkeSubdifferential (f ∘ G) x =
      (ContinuousLinearMap.adjoint G') '' subdifferential (fun y ↦ (f y : EReal)) (G x) := by
  have htfae := (hf.continuousOn_tfae isOpen_univ univ_nonempty).out 3 1
  have hloc : LocallyLipschitzOn univ f := htfae.1 ⟨G x, mem_univ _, hfc⟩
  obtain ⟨K, U, hU, hK⟩ := hloc (mem_univ (G x))
  rw [nhdsWithin_univ] at hU
  rw [clarkeSubdifferential_comp_eq_of_clarkeRegularAt hG hU hK
    (clarkeRegularAt_of_convexOn hf hfc), clarkeSubdifferential_eq_subdifferential_coe hf hfc]

end ChainRule

end ConvexAnalysis
