/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# A theorem of the alternative for convex inequalities

For finitely many convex functions `φ i` on a nonempty convex set `C` in a real vector space,
exactly one of the following holds: there is `y ∈ C` with `φ i y < 0` for all `i`, or there are
weights `μ i ≥ 0` with sum `1` and `0 ≤ ∑ i, μ i * φ i y` for all `y ∈ C`.

## Main statements

* `ConvexAnalysis.ConvexOn.exists_weights_of_forall_exists_nonneg`: the weights, if the strict
  system has no solution.
* `ConvexAnalysis.ConvexOn.exists_forall_neg_or_exists_weights`: the exclusive alternative.

## Implementation notes

The weights come from separating `0` from the open convex set `{q | ∃ y ∈ C, ∀ i, φ i y < q i}` in
`ℝ^ι`. No topology on `E` is used. The Lagrange multipliers in `KKT.lean` and the max rule in
`ClarkeBanach.lean` are derived from it.

Mathlib has Farkas' lemma for proper cones (`ProperCone.hyperplane_separation`) and separation
theorems, but we found no theorem of the alternative for convex functions in it, and no open pull
request on one (searched on 2026-12-28 for "theorem of the alternative", "Gordan" and "Farkas").

ReasBook (`optpku/ReasBook`, branch `v4.26.0` at 1ca46da, `section21_part1.lean`,
`theorem21_convex_inequality_alternative`) has Rockafellar's version: proper convex functions on
`ℝⁿ` with values in `EReal`, finite on the relative interior of `C`, and `C` may be empty. Here the
functions are finite on `C` and the space is any real vector space. Neither statement contains the
other. We read the statement; nothing was adapted.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 21.

## Tags

theorem of the alternative, convex function, separation, multipliers
-/

@[expose] public section

open Set

namespace ConvexAnalysis

/-- **A theorem of the alternative for convex inequalities**, variant of [R, Theorem 21.1][R]: if at
every point of the nonempty convex set `C` one of the finitely many convex functions `φ i` is
nonnegative, then a convex combination `∑ i, μ i * φ i` is nonnegative on `C`. Rockafellar has
proper convex functions on `ℝⁿ` with values in `]-∞, +∞]` and a condition on their domains; here the
functions are finite on `C`, and `E` is any real vector space. -/
theorem ConvexOn.exists_weights_of_forall_exists_nonneg {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {φ : ι → E → ℝ} {C : Set E} (hφ : ∀ i, ConvexOn ℝ C (φ i))
    (hC : C.Nonempty) (h : ∀ y ∈ C, ∃ i, 0 ≤ φ i y) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∀ y ∈ C, 0 ≤ ∑ i, μ i * φ i y := by
  classical
  obtain ⟨z, hz⟩ := hC
  obtain ⟨i₀, -⟩ := h z hz
  -- separate `0` from the open convex set of the strict upper bounds
  set S : Set (ι → ℝ) := {q | ∃ y ∈ C, ∀ i, φ i y < q i} with hS
  have hSo : IsOpen S := by
    have : S = ⋃ y ∈ C, Set.pi univ fun i ↦ Ioi (φ i y) := by
      ext q
      simp [S]
    rw [this]
    exact isOpen_biUnion fun y _ ↦ isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioi
  have hSc : Convex ℝ S := by
    rw [convex_iff_forall_pos]
    rintro q ⟨y, hy, hyq⟩ q' ⟨y', hy', hyq'⟩ a b ha hb hab
    refine ⟨a • y + b • y', (hφ i₀).1 hy hy' ha.le hb.le hab, fun i ↦ ?_⟩
    have h1 := (hφ i).2 hy hy' ha.le hb.le hab
    have h2 := mul_lt_mul_of_pos_left (hyq i) ha
    have h3 := mul_lt_mul_of_pos_left (hyq' i) hb
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h1 ⊢
    linarith
  have h0 : (0 : ι → ℝ) ∉ S := fun ⟨y, hy, hyi⟩ ↦
    let ⟨i, hi⟩ := h y hy
    (hyi i).not_ge hi
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point hSc hSo h0
  rw [map_zero] at hℓ
  set μ : ι → ℝ := fun i ↦ -ℓ (Pi.single i 1) with hμ
  have hℓμ : ∀ q, ℓ q = -∑ i, μ i * q i := fun q ↦ by
    have := LinearMap.pi_apply_eq_sum_univ (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) q
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hμ, mul_comm, neg_mul, neg_neg]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  have hpos : ∀ q ∈ S, 0 < ∑ i, μ i * q i := fun q hq ↦ by
    have := hℓ q hq
    rw [hℓμ] at this
    linarith
  -- letting a strict upper bound tend to the values, or to infinity in one component
  have hlim : ∀ y ∈ C, ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) →
      0 ≤ ∑ i, μ i * (φ i y + p i) := fun y hy p hp ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hδ : 0 < ε / (|∑ i, μ i| + 1) := by positivity
    have h1 := hpos (fun i ↦ φ i y + p i + ε / (|∑ i, μ i| + 1))
      ⟨y, hy, fun i ↦ by linarith [hp i]⟩
    simp only [mul_add _ (_ + _), Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have h2 : (∑ i, μ i) * (ε / (|∑ i, μ i| + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self (∑ i, μ i)]
    linarith
  have hμ0 : ∀ i, 0 ≤ μ i := fun i ↦ by
    by_contra! hi
    have h1 := hlim z hz (Pi.single i (((∑ i, μ i * φ i z) + 1) / -μ i ⊔ 0))
      fun j ↦ by by_cases hj : j = i <;> simp [hj]
    simp only [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    have h2 := (div_le_iff₀ (neg_pos.2 hi)).1
      (le_max_left (((∑ i, μ i * φ i z) + 1) / -μ i) 0)
    linarith
  have hsum : 0 < ∑ i, μ i := by
    refine (Finset.sum_nonneg fun i _ ↦ hμ0 i).lt_of_ne fun h1 ↦ ?_
    have h2 : ∀ i, μ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hμ0 i).1 h1.symm i (Finset.mem_univ i)
    simpa [h2] using hpos (fun i ↦ φ i z + 1) ⟨z, hz, fun i ↦ by linarith⟩
  refine ⟨fun i ↦ μ i / ∑ i, μ i, fun i ↦ div_nonneg (hμ0 i) hsum.le, ?_, fun y hy ↦ ?_⟩
  · rw [← Finset.sum_div, div_self hsum.ne']
  · have h1 := hlim y hy 0 fun _ ↦ le_rfl
    simp only [Pi.zero_apply, add_zero] at h1
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_nonneg h1 hsum.le

/-- **A theorem of the alternative for convex inequalities**, variant of [R, Theorem 21.1][R], as an
exclusive alternative: either the system `φ i y < 0` for all `i` has a solution `y ∈ C`, or a convex
combination `∑ i, μ i * φ i` is nonnegative on `C`, but not both. -/
theorem ConvexOn.exists_forall_neg_or_exists_weights {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {φ : ι → E → ℝ} {C : Set E} (hφ : ∀ i, ConvexOn ℝ C (φ i))
    (hC : C.Nonempty) : Xor (∃ y ∈ C, ∀ i, φ i y < 0)
      (∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∀ y ∈ C, 0 ≤ ∑ i, μ i * φ i y) := by
  rw [xor_iff_iff_not]
  constructor
  · rintro ⟨y, hy, hneg⟩ ⟨μ, hμ, h1, h⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact (h y hy).not_gt (Finset.sum_neg' (fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hμ j) (hneg j).le)
      ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg ((hμ i).lt_of_ne' hi) (hneg i)⟩)
  · intro h
    by_contra! h1
    exact h (ConvexOn.exists_weights_of_forall_exists_nonneg hφ hC h1)

end ConvexAnalysis
