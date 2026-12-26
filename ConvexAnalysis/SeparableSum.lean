/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.FiniteSum
public import ConvexAnalysis.Prox
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Separable sums

For a finite family of real inner product spaces `E i` and functions `f i : E i → EReal`, the
separable sum `x ↦ ∑ i, f i (x i)` on Mathlib's Hilbert sum `PiLp 2 E`: its domain, subgradients,
conjugate and proximity operator are computed block by block.

## Main statements

* `ConvexAnalysis.hasSubgradientAt_sum_piLp_iff`: the subdifferential is the product of the
  subdifferentials.
* `ConvexAnalysis.fenchelConjugate_sum_piLp`: the conjugate is the separable sum of the conjugates.
* `ConvexAnalysis.prox_sum_piLp`: the proximity operator acts on each block.

## Implementation notes

The case `E i = ℝ`, functions on `EuclideanSpace ℝ ι`, has its own names with the suffix
`_apply_euclideanSpace` in `ProxActivation.lean` and `LegendreExamples.lean`. The proximity operator
needs completeness of the blocks only for the existence of proximal points.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 13, 16 and 24.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapters 4 and 6.

## Tags

separable function, separable sum, direct sum, product space, proximity operator, conjugate function
-/

public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {f : ∀ i, E i → EReal}

/-- Subgradients `u i ∈ ∂(f i) (p i)` of the blocks give a subgradient of the separable sum
`y ↦ ∑ i, f i (y i)`. The converse is part of `ConvexAnalysis.hasSubgradientAt_sum_piLp_iff`. -/
theorem hasSubgradientAt_sum_piLp {u p : PiLp 2 E} (h : ∀ i, HasSubgradientAt (f i) (u i) (p i)) :
    HasSubgradientAt (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) u p := by
  choose r hr using fun i ↦ (h i).exists_coe
  have hF : (∑ i, f i (p i)) = ((∑ i, r i : ℝ) : EReal) := by
    simp only [hr, EReal.coe_finsetSum]
  rw [hasSubgradientAt_iff_of_eq_coe (f := fun y : PiLp 2 E ↦ ∑ i, f i (y i)) hF]
  intro y
  rw [PiLp.inner_apply, ← Finset.sum_add_distrib, EReal.coe_finsetSum]
  exact Finset.sum_le_sum fun i _ ↦ (hasSubgradientAt_iff_of_eq_coe (hr i)).1 (h i) (y i)

/-- A separable sum `x ↦ ∑ i, f i (x i)` of convex functions that never take the value `⊥` is
convex. -/
theorem convexFun_sum_piLp (hf : ∀ i, ConvexFun (f i)) (hbot : ∀ i x, ⊥ < f i x) :
    ConvexFun fun y : PiLp 2 E ↦ ∑ i, f i (y i) := by
  have hc : ∀ i ∈ Finset.univ, ConvexFun fun x : PiLp 2 E ↦ f i (x i) := fun i _ ↦
    (hf i).comp_linearMap (PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).toLinearMap
  have := ConvexFun.sum hc fun i _ x ↦ hbot i (x i)
  convert this using 1
  funext x
  simp [Finset.sum_apply]

/-- A separable sum `x ↦ ∑ i, f i (x i)` of lower semicontinuous functions is lower
semicontinuous. -/
theorem lowerSemicontinuous_sum_piLp (hlsc : ∀ i, LowerSemicontinuous (f i)) :
    LowerSemicontinuous fun y : PiLp 2 E ↦ ∑ i, f i (y i) :=
  lowerSemicontinuous_sum_ereal
    fun i _ ↦ (hlsc i).comp (PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous

omit [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] in
/-- The domain of a separable sum of functions that never take the value `⊥` is the product of the
domains. -/
theorem mem_effectiveDomain_sum_piLp_iff (hbot : ∀ i x, ⊥ < f i x) {x : PiLp 2 E} :
    x ∈ effectiveDomain (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) ↔
      ∀ i, x i ∈ effectiveDomain (f i) := by
  simp only [mem_effectiveDomain]
  constructor
  · intro h i
    by_contra hi
    rw [not_lt, top_le_iff] at hi
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, EReal.top_add_of_ne_bot] at h
    · exact h.false
    · have := bot_lt_sum_apply (f := fun j (_ : Unit) ↦ f j (x j)) (s := Finset.univ.erase i)
        (x := ()) fun j _ ↦ hbot j (x j)
      rw [Finset.sum_apply] at this
      exact this.ne'
  · intro h
    have h1 : ∀ i, f i (x i) = (((f i (x i)).toReal : ℝ) : EReal) := fun i ↦
      (EReal.coe_toReal (h i).ne (hbot i _).ne').symm
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← EReal.coe_finsetSum]
    exact EReal.coe_lt_top _

omit [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] in
/-- A separable sum of proper functions is proper. -/
theorem isProper_sum_piLp (hp : ∀ i, IsProper (f i)) :
    IsProper fun y : PiLp 2 E ↦ ∑ i, f i (y i) := by
  choose z hz using fun i ↦ (hp i).nonempty_effectiveDomain
  refine ⟨fun x ↦ ?_, WithLp.toLp 2 z, (mem_effectiveDomain_sum_piLp_iff fun i ↦ (hp i).1).2 hz⟩
  have := bot_lt_sum_apply (f := fun j (_ : Unit) ↦ f j (x j)) (s := Finset.univ)
    (x := ()) fun j _ ↦ (hp j).1 (x j)
  rwa [Finset.sum_apply] at this

/-- **The subdifferential of a separable sum is the product of the subdifferentials**
[BC, Proposition 16.9][BC]: `u` is a subgradient of `y ↦ ∑ i, f i (y i)` at `x` iff
`u i ∈ ∂(f i) (x i)` for all `i`. Both sides imply that the functions are proper, so nothing is
assumed about them. -/
theorem hasSubgradientAt_sum_piLp_iff {u x : PiLp 2 E} :
    HasSubgradientAt (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) u x ↔
      ∀ i, HasSubgradientAt (f i) (u i) (x i) := by
  classical
  refine ⟨fun h i ↦ ?_, hasSubgradientAt_sum_piLp⟩
  have hbot : ∀ i z, ⊥ < f i z := fun i z ↦ by
    have h1 : ⊥ < ∑ j, f j ((x + PiLp.single 2 i (z - x i) : PiLp 2 E) j) := h.isProper.bot_lt _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    simpa using (EReal.bot_lt_add_iff.1 h1).1
  have hx := (mem_effectiveDomain_sum_piLp_iff hbot).1 h.mem_effectiveDomain
  refine ⟨hx i, hbot i _, fun z ↦ ?_⟩
  by_cases hz : z ∈ effectiveDomain (f i)
  swap
  · rw [mem_effectiveDomain, not_lt, top_le_iff] at hz
    rw [hz]
    exact le_top
  -- change the coordinate `i` of `x` to `z`
  set y : PiLp 2 E := x + PiLp.single 2 i (z - x i) with hy
  have hyi : y i = z := by simp [hy]
  have hyj : ∀ j ≠ i, y j = x j := fun j hj ↦ by simp [hy, hj]
  have h1 := h.le y
  have hr : ∀ i, f i (x i) = (((f i (x i)).toReal : ℝ) : EReal) := fun i ↦
    (EReal.coe_toReal (hx i).ne (hbot i _).ne').symm
  have hrz : f i z = (((f i z).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effectiveDomain.1 hz).ne (hbot i _).ne').symm
  have hsx : ∑ j, f j (x j) = (((f i (x i)).toReal + ∑ j ∈ Finset.univ.erase i,
      (f j (x j)).toReal : ℝ) : EReal) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), EReal.coe_add, EReal.coe_finsetSum, ← hr i,
      Finset.sum_congr rfl fun j _ ↦ hr j]
  have hsy : ∑ j, f j (y j) = (((f i z).toReal + ∑ j ∈ Finset.univ.erase i,
      (f j (x j)).toReal : ℝ) : EReal) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), EReal.coe_add, EReal.coe_finsetSum, ← hrz,
      hyi, Finset.sum_congr rfl fun j hj ↦ by rw [hyj j (Finset.ne_of_mem_erase hj), hr j]]
  simp only [hsx, hsy] at h1
  have hin : ⟪y - x, u⟫_ℝ = ⟪z - x i, u i⟫_ℝ := by
    rw [hy, add_sub_cancel_left, PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, hin] at h1
  rw [hr i, hrz, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **The conjugate of a separable sum** is the separable sum of the conjugates
[BC, Proposition 13.30][BC], for proper functions. -/
theorem fenchelConjugate_sum_piLp (hp : ∀ i, IsProper (f i)) :
    fenchelConjugate (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) =
      fun u ↦ ∑ i, fenchelConjugate (f i) (u i) := by
  classical
  funext u
  have hbot : ∀ i x, ⊥ < f i x := fun i ↦ (hp i).1
  have hcbot : ∀ i, ⊥ < fenchelConjugate (f i) (u i) := fun i ↦
    bot_lt_fenchelConjugate (hp i).nonempty_effectiveDomain.some_mem _
  -- values of `F*` from below by points of the domains
  have hlow : ∀ x : ∀ i, E i, (∀ i, x i ∈ effectiveDomain (f i)) →
      ((∑ i, (⟪x i, u i⟫_ℝ - (f i (x i)).toReal) : ℝ) : EReal) ≤
        fenchelConjugate (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) u := fun x hx ↦ by
    refine (le_of_eq ?_).trans (inner_sub_le_fenchelConjugate _ (WithLp.toLp 2 x) u)
    have h1 : ∀ i, f i (x i) = (((f i (x i)).toReal : ℝ) : EReal) := fun i ↦
      (EReal.coe_toReal (hx i).ne (hbot i _).ne').symm
    have h2 : ∑ i, f i ((WithLp.toLp 2 x : PiLp 2 E) i) =
        ((∑ i, (f i (x i)).toReal : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ h1 i
    rw [h2, ← EReal.coe_sub, Finset.sum_sub_distrib, PiLp.inner_apply]
  -- each conjugate as a supremum of real numbers
  have hsup : ∀ i, ∀ c : ℝ, (c : EReal) < fenchelConjugate (f i) (u i) →
      ∃ z ∈ effectiveDomain (f i), c < ⟪z, u i⟫_ℝ - (f i z).toReal := fun i c hc ↦ by
    obtain ⟨z, hz⟩ := lt_iSup_iff.1 hc
    have hzd : z ∈ effectiveDomain (f i) := by
      by_contra h
      rw [mem_effectiveDomain, not_lt, top_le_iff] at h
      rw [h, EReal.sub_top] at hz
      exact not_lt_bot hz
    refine ⟨z, hzd, ?_⟩
    rw [← EReal.coe_toReal hzd.ne (hbot i z).ne', ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz
    exact hz
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    change ((⟪x, u⟫_ℝ : ℝ) : EReal) - ∑ i, f i (x i) ≤ _
    by_cases hx : x ∈ effectiveDomain (fun y : PiLp 2 E ↦ ∑ i, f i (y i))
    swap
    · rw [mem_effectiveDomain, not_lt, top_le_iff] at hx
      rw [hx, EReal.sub_top]
      exact bot_le
    have hx' := (mem_effectiveDomain_sum_piLp_iff hbot).1 hx
    have h1 : ∀ i, f i (x i) = (((f i (x i)).toReal : ℝ) : EReal) := fun i ↦
      (EReal.coe_toReal (hx' i).ne (hbot i _).ne').symm
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← EReal.coe_finsetSum, ← EReal.coe_sub,
      PiLp.inner_apply, ← Finset.sum_sub_distrib, EReal.coe_finsetSum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [EReal.coe_sub, ← h1 i]
    exact inner_sub_le_fenchelConjugate _ _ _
  · by_cases htop : ∃ i, fenchelConjugate (f i) (u i) = ⊤
    · obtain ⟨i, hi⟩ := htop
      choose z hz using fun i ↦ (hp i).nonempty_effectiveDomain
      refine le_top.trans (EReal.eq_top_iff_forall_lt _ |>.2 fun c ↦ ?_).ge
      set K := ∑ j ∈ Finset.univ.erase i, (⟪z j, u j⟫_ℝ - (f j (z j)).toReal) with hK
      obtain ⟨w, hw, hw2⟩ := hsup i (c - K) (hi ▸ EReal.coe_lt_top _)
      refine lt_of_lt_of_le ?_ (hlow (Function.update z i w) fun j ↦ ?_)
      · rw [EReal.coe_lt_coe_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          Function.update_self, Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], ← hK]
        linarith
      · by_cases hj : j = i
        · subst hj
          rwa [Function.update_self]
        · rw [Function.update_of_ne hj]
          exact hz j
    · push Not at htop
      have hr : ∀ i, fenchelConjugate (f i) (u i) =
          (((fenchelConjugate (f i) (u i)).toReal : ℝ) : EReal) := fun i ↦
        (EReal.coe_toReal (htop i) (hcbot i).ne').symm
      rw [Finset.sum_congr rfl fun i _ ↦ hr i, ← EReal.coe_finsetSum]
      refine coe_le_of_forall_sub_mul_le (c := Fintype.card ι) fun ε hε ↦ ?_
      choose z hz hz2 using fun i ↦ hsup i ((fenchelConjugate (f i) (u i)).toReal - ε) (by
        nth_rw 2 [hr i]
        exact EReal.coe_lt_coe_iff.2 (by linarith))
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hlow z hz)
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hz2 i).le
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
      linarith

/-- **The proximity operator of a separable sum** acts on each block [Beck, Theorem 6.6][Beck],
[BC, Proposition 24.11][BC]: for proper lower semicontinuous convex `f i`,
`prox_{∑ f i} x = (prox (f i) (x i))_i`. -/
theorem prox_sum_piLp [∀ i, CompleteSpace (E i)] (hf : ∀ i, ConvexFun (f i))
    (hlsc : ∀ i, LowerSemicontinuous (f i)) (hp : ∀ i, IsProper (f i)) (x : PiLp 2 E) :
    prox (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) x = WithLp.toLp 2 fun i ↦ prox (f i) (x i) :=
  HasSubgradientAt.prox_eq (hasSubgradientAt_sum_piLp fun i ↦
    (hf i).hasSubgradientAt_prox (hlsc i) (hp i) (x i))

end ConvexAnalysis
