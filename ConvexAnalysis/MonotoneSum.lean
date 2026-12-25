/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.GeneralizedInteriors
public import ConvexAnalysis.IterateConvergence
public import ConvexAnalysis.Yosida
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Sums of maximal monotone operators

The sum `A + B` of two maximal monotone operators on a real Hilbert space is monotone, but in
general not maximal monotone ([BC, Example 25.1][BC]). This file proves Rockafellar's sum theorem,
which gives maximality under a qualification condition on the domains, with its consequences for
subdifferentials, and the Brézis–Haraux theorem on the range of a sum.

## Main definitions

* `ConvexAnalysis.IsThreeStarMonotone T`: `T` is **3* monotone** (rectangular),
  `dom T × ran T ⊆ dom F_T` for the Fitzpatrick function `F_T` ([BC, Definition 25.10][BC]).
  Subdifferentials and normal cones are 3* monotone
  (`ConvexAnalysis.isThreeStarMonotone_subdifferential`,
  `ConvexAnalysis.isThreeStarMonotone_normalCone`, [BC, Examples 25.13 and 25.14][BC]).

## Main statements

* `ConvexAnalysis.IsMaximalMonotone.add_of_submodule`: **Rockafellar's sum theorem**
  ([BC, Corollary 25.4][BC]): if `A` and `B` are maximal monotone and `cone (dom A - dom B)` is a
  closed linear subspace, then `A + B` is maximal monotone; in the notation of
  `ConvexAnalysis.GeneralizedInteriors`, `0 ∈ sri (dom A - dom B)`
  (`ConvexAnalysis.IsMaximalMonotone.add_of_zero_mem_strongRelativeInterior`,
  [BC, Corollary 25.5 (v)][BC]). `ConvexAnalysis.IsMaximalMonotone.add` is the case
  `cone (dom A - dom B) = H`, that is `0 ∈ core (dom A - dom B)`
  (`ConvexAnalysis.IsMaximalMonotone.add_of_zero_mem_core`), with the special cases
  `0 ∈ int (dom A - dom B)` (`ConvexAnalysis.IsMaximalMonotone.add_of_zero_mem_interior`),
  `dom A ∩ int dom B ≠ ∅`
  (`ConvexAnalysis.IsMaximalMonotone.add_of_mem_interior`) and `dom B = H`
  (`ConvexAnalysis.IsMaximalMonotone.add_of_forall_nonempty`) of
  [BC, Corollary 25.5 (i)–(iii)][BC]; `A + N_C` for a closed convex `C` with
  `dom A ∩ int C ≠ ∅` (`ConvexAnalysis.IsMaximalMonotone.add_normalCone`), and `A + C` for a
  continuous monotone `C : H → H` (`ConvexAnalysis.IsMaximalMonotone.add_continuous`; the
  Lipschitz case `ConvexAnalysis.IsMaximalMonotone.add_lipschitzWith` is a step of the proof).
  The zeros of `A + B` then form a closed convex set
  (`ConvexAnalysis.IsMaximalMonotone.isClosed_setOf_zero_mem_add`,
  `ConvexAnalysis.IsMaximalMonotone.convex_setOf_zero_mem_add`).
* `ConvexAnalysis.subdifferential_add_eq_of_isMaximalMonotone`: if `∂f + ∂g` is maximal
  monotone, it is `∂(f + g)`. Hence the **sum rule** `∂(f + g) = ∂f + ∂g` for proper lower
  semicontinuous convex `f`, `g` with `cone (dom ∂f - dom ∂g) = H`, without a continuity
  condition (`ConvexAnalysis.ConvexFun.subdifferential_add_of_forall_exists_smul_mem`), and
  Fermat's rule `x ∈ argmin (f + g) ↔ 0 ∈ ∂f x + ∂g x`
  (`ConvexAnalysis.ConvexFun.isMinOn_add_iff_zero_mem_add`), the hypothesis of the
  Douglas–Rachford method for `f + g`.
* `ConvexAnalysis.IsMaximalMonotone.closure_range_add_of_fitzpatrick`,
  `ConvexAnalysis.IsMaximalMonotone.interior_range_add_of_fitzpatrick`: **Simons' theorem**
  ([BC, Theorem 25.23][BC]): if `A + B` is maximal monotone and for `u ∈ ran A`, `v ∈ ran B` there
  is `z` with `(z, u) ∈ dom F_A` and `(z, v) ∈ dom F_B`, then
  `cl ran (A + B) = cl (ran A + ran B)` and `int ran (A + B) = int (ran A + ran B)`.
* `ConvexAnalysis.IsMaximalMonotone.closure_range_add_of_isThreeStarMonotone`,
  `ConvexAnalysis.IsMaximalMonotone.interior_range_add_of_isThreeStarMonotone`: the
  **Brézis–Haraux theorem** ([BC, Theorem 25.24 (i)][BC]) for 3* monotone `A`, `B`; the variant
  with `dom A ⊆ dom B` and `B` 3* monotone ([BC, Theorem 25.24 (ii)][BC]) is
  `ConvexAnalysis.IsMaximalMonotone.closure_range_add_of_subset` and
  `ConvexAnalysis.IsMaximalMonotone.interior_range_add_of_subset`; for subdifferentials
  `ConvexAnalysis.IsMaximalMonotone.closure_range_subdifferential_add` and
  `ConvexAnalysis.IsMaximalMonotone.interior_range_subdifferential_add`. If moreover `A` or `B`
  is surjective, so is `A + B`
  (`ConvexAnalysis.IsMaximalMonotone.iUnion_add_eq_univ_of_isThreeStarMonotone`,
  `ConvexAnalysis.IsMaximalMonotone.iUnion_add_eq_univ_of_subset`,
  [BC, Corollary 25.27 (i), (ii)][BC]).
* `ConvexAnalysis.exists_norm_le_of_forall_inner_le`: the **uniform boundedness principle** in
  the form used here: vectors whose inner products with each point of a set `s` with
  `cone s = H` are bounded above are bounded.

## Implementation notes

The sum `A + B` is `fun x ↦ A x + B x`, the pointwise sum of sets, as in
`ConvexAnalysis.Splitting`; a single-valued `C : H → H` enters as `fun x ↦ A x + {C x}`. The
domain of `A` is `{x | (A x).Nonempty}`, its range `⋃ x, A x`. The conical hull of a set `D` is
`⋃ t > 0, t • D` ([BC, Proposition 6.2 (i)][BC]), so `cone D = H` is written
`∀ z, ∃ t > 0, t • z ∈ D`.

The proofs avoid the route of [BC] through Fitzpatrick functions, the Attouch–Brézis theorem and
the domains of Fitzpatrick functions ([BC, Theorem 25.2 and Corollary 21.14][BC]), which would
need the Attouch–Brézis theorem under the condition `0 ∈ sri (dom f - dom g)` of
[BC, Theorem 15.3][BC], not in the library. Instead, both theorems regularize and pass to the
limit; Mathlib's Banach–Steinhaus theorem (`banach_steinhaus`) gives the bounds that [BC] obtains
from local boundedness.
* Rockafellar's sum theorem: `y - x ∈ A x + B_γ x`, with the Yosida approximation `B_γ`, has a
  solution `x_γ` by Banach's fixed point theorem and Minty's theorem. The points `x_γ` are
  bounded by monotonicity, and `B_γ x_γ` by the uniform boundedness principle, since `⟪B_γ x_γ, d⟫`
  is bounded above for each `d ∈ dom B - dom A`. Then `‖x_γ - x_μ‖² ≤ (γ + μ) C²`, and the limit
  solves `y - x ∈ A x + B x` by the strong × weak closedness of the graphs.
* Brézis–Haraux: `w ∈ ε x_ε + (A + B) x_ε` has a solution by Minty's theorem. For
  `w ∈ ran A + ran B`, `ε x_ε → 0`; for `w ∈ int (ran A + ran B)`, `x_ε` is bounded by the
  uniform boundedness principle, and a weak cluster point `x` has `w ∈ (A + B) x`.

Not covered: [BC, Theorem 25.2][BC] (the condition `0 ∈ sri (Q₁ dom F_A - Q₁ dom F_B)` on the
Fitzpatrick functions), the composite sums `A + L* B L` ([BC, Theorem 25.3 and
Corollary 25.6][BC]), local maximal monotonicity ([BC, Section 25.2][BC]) and parallel sums
([BC, Section 25.5][BC]).

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapter 25.
* [R. T. Rockafellar, *On the maximality of sums of nonlinear monotone
  operators*][Rockafellar1970b], Trans. Amer. Math. Soc. 149 (1970), 75–88.
* [H. Brézis, A. Haraux, *Image d'une somme d'opérateurs monotones et
  applications*][BrezisHaraux1976], Israel J. Math. 23 (1976), 165–186.

## Tags

maximal monotone operator, sum of monotone operators, Rockafellar's sum theorem, Brézis–Haraux
theorem, 3* monotone operator, rectangular operator, Yosida approximation, uniform boundedness
principle, sum rule
-/

@[expose] public section

open Set Filter Topology WithLp
open scoped InnerProductSpace Pointwise NNReal

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A B T : H → Set H}

section Preliminaries

/-- A monotone operator whose graph contains the graph of a maximal monotone `T` is `T`. -/
theorem IsMaximalMonotone.eq_of_le {S : H → Set H} (hT : IsMaximalMonotone T)
    (hS : IsMonotoneOp S) (hTS : T ≤ S) : S = T :=
  (isMaximalMonotone_iff_maximal.1 hT).eq_of_ge hS hTS

/-- From an interior point `x` of `s`, every direction stays in `s` for a while: for every `z`
there is `t > 0` with `x + t • z ∈ s`. -/
theorem exists_pos_add_smul_mem_of_mem_interior {s : Set H} {x : H} (hx : x ∈ interior s)
    (z : H) : ∃ t : ℝ, 0 < t ∧ x + t • z ∈ s := by
  have hc : Tendsto (fun t : ℝ ↦ x + t • z) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ ↦ x + t • z := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, hts, ht⟩ :=
    ((hc.eventually (mem_interior_iff_mem_nhds.1 hx)).and eventually_mem_nhdsWithin).exists
  exact ⟨t, ht, hts⟩

/-- **Uniform boundedness principle** for vectors (from [BC, Lemma 2.22][BC]): on a Hilbert space,
a family `b i` whose inner products `⟪b i, d⟫` are bounded above for each `d` of a set `s` that
meets every ray from `0` (that is, `cone s = H`) is bounded. -/
theorem exists_norm_le_of_forall_inner_le [CompleteSpace H] {ι : Type*} {b : ι → H} {s : Set H}
    (hs : ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈ s) (hb : ∀ d ∈ s, ∃ C : ℝ, ∀ i, ⟪b i, d⟫_ℝ ≤ C) :
    ∃ C : ℝ, ∀ i, ‖b i‖ ≤ C := by
  have hup : ∀ z, ∃ C : ℝ, ∀ i, ⟪b i, z⟫_ℝ ≤ C := fun z ↦ by
    obtain ⟨t, ht, hts⟩ := hs z
    obtain ⟨C, hC⟩ := hb _ hts
    refine ⟨C / t, fun i ↦ ?_⟩
    rw [le_div_iff₀ ht, mul_comm, ← real_inner_smul_right]
    exact hC i
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i ↦ innerSL ℝ (b i)) fun z ↦ by
    obtain ⟨C₁, h₁⟩ := hup z
    obtain ⟨C₂, h₂⟩ := hup (-z)
    refine ⟨max C₁ C₂, fun i ↦ ?_⟩
    have h₁ := h₁ i
    have h₂ := h₂ i
    rw [inner_neg_right] at h₂
    rw [innerSL_apply_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]
  exact ⟨C, fun i ↦ by simpa [innerSL_apply_norm] using hC i⟩

/-- The sequence `1 / (n + 1)` is positive, at most `1` and tends to `0`. -/
private theorem one_div_add_one_facts :
    (∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1)) ∧ (∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1) ∧
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  ⟨fun n ↦ by positivity, fun n ↦ by
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)], tendsto_one_div_add_atTop_nhds_zero_nat⟩

end Preliminaries

section Lipschitz

variable [CompleteSpace H]

/-- The sum of a maximal monotone `A` and a monotone Lipschitz continuous single-valued
`C : H → H` is maximal monotone, a special case of [BC, Corollary 25.5 (i)][BC]
(`ConvexAnalysis.IsMaximalMonotone.add_continuous` needs only continuity). The proof solves
`z - x ∈ γ (A x + C x)` for a small `γ > 0` by Banach's fixed point theorem for the contraction
`x ↦ J_{γA} (z - γ C x)`, and concludes with Minty's theorem. -/
theorem IsMaximalMonotone.add_lipschitzWith (hA : IsMaximalMonotone A) {C : H → H}
    (hC : IsMonotoneOp fun x ↦ {C x}) {K : ℝ≥0} (hK : LipschitzWith K C) :
    IsMaximalMonotone fun x ↦ A x + {C x} := by
  set γ : ℝ := ((K : ℝ) + 1)⁻¹ with hγdef
  have hγ : 0 < γ := by positivity
  have hγK : γ * K < 1 := by
    rw [hγdef, inv_mul_lt_iff₀ (by positivity)]
    linarith
  refine ((hA.1.add hC).isMaximalMonotone_iff_forall_resolvent_const_smul_nonempty hγ).2
    fun z ↦ ?_
  set Φ : H → H := fun x ↦ resolventMap (fun y ↦ γ • A y) (z - γ • C x)
  let L : ℝ≥0 := ⟨γ * K, by positivity⟩
  have hL : (L : ℝ) = γ * K := rfl
  have hΦ : ContractingWith L Φ := by
    refine ⟨by rw [← NNReal.coe_lt_coe, hL, NNReal.coe_one]; exact hγK,
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm]
    refine ((hA.const_smul hγ).norm_resolventMap_sub_resolventMap_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg hγ.le,
      ← dist_eq_norm, dist_comm, hL, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) hγ.le
  set x := ContractingWith.fixedPoint Φ hΦ
  have hx : Φ x = x := hΦ.fixedPoint_isFixedPt
  obtain ⟨a, ha, hax⟩ := (hA.const_smul hγ).resolventMap_eq_iff.1 hx
  refine ⟨x, a + C x, add_mem_add ha (mem_singleton_self _), ?_⟩
  simp only at hax ⊢
  rw [smul_add, hax]
  abel

end Lipschitz

section Rockafellar

variable [CompleteSpace H]

/-- **Rockafellar's sum theorem** in the form of [BC, Corollary 25.4][BC]: if `A` and `B` are
maximal monotone and `cone (dom A - dom B)` is a closed linear subspace `V` (that is,
`dom A - dom B ⊆ V` and every ray from `0` in `V` meets `dom A - dom B`), then `A + B` is maximal
monotone. [BC] writes the condition as `cone (dom A - dom B) = cl span (dom A - dom B)`, that is
`0 ∈ sri (dom A - dom B)` ([BC, Corollary 25.5 (v)][BC],
`ConvexAnalysis.IsMaximalMonotone.add_of_zero_mem_strongRelativeInterior`). The case `V = H` is
`ConvexAnalysis.IsMaximalMonotone.add`.

The proof is not the one of [BC] (Fitzpatrick functions and the Attouch–Brézis theorem). It
solves `y - x ∈ A x + B_γ x` with the Yosida approximation `B_γ`
(`ConvexAnalysis.IsMaximalMonotone.add_lipschitzWith`), bounds the solutions `x_γ` and
`B_γ x_γ ∈ V` as `γ → 0` (the second bound by the uniform boundedness principle on `V`,
`ConvexAnalysis.exists_norm_le_of_forall_inner_le`), shows that `x_γ` is a Cauchy sequence, and
passes to the limit with the strong × weak closedness of the graphs. -/
theorem IsMaximalMonotone.add_of_submodule (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (V : Submodule ℝ H) (hV : IsClosed (V : Set H))
    (hDV : {x | (A x).Nonempty} - {x | (B x).Nonempty} ⊆ V)
    (hD : ∀ z ∈ V, ∃ t : ℝ, 0 < t ∧ t • z ∈ {x | (A x).Nonempty} - {x | (B x).Nonempty}) :
    IsMaximalMonotone fun x ↦ A x + B x := by
  refine (hA.1.add hB.1).isMaximalMonotone_of_surjective fun y ↦ ?_
  -- a point `x₀` of `dom A ∩ dom B`
  obtain ⟨t₀, -, ht₀⟩ := hD 0 V.zero_mem
  rw [smul_zero] at ht₀
  obtain ⟨x₀, ⟨u₀, hu₀⟩, x₀', ⟨w₀, hw₀⟩, hx₀⟩ := ht₀
  rw [sub_eq_zero] at hx₀
  subst hx₀
  -- the regularized problems `y - x ∈ A x + B_γ x` for `γ = 1 / (n + 1)`
  obtain ⟨hγ, hγ1, hγlim⟩ := one_div_add_one_facts
  set γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hγdef
  have hex : ∀ n, ∃ x, y - x ∈ A x + {yosidaApprox (γ n) B x} := fun n ↦
    (hA.add_lipschitzWith (hB.isMaximalMonotone_yosidaApprox (hγ n)).1
      (hB.lipschitzWith_yosidaApprox (hγ n))).resolvent_nonempty y
  choose x hx using hex
  set b : ℕ → H := fun n ↦ yosidaApprox (γ n) B (x n) with hbdef
  set u : ℕ → H := fun n ↦ y - x n - b n with hudef
  have hu : ∀ n, u n ∈ A (x n) := fun n ↦ by
    obtain ⟨a, ha, c, hc, hac⟩ := hx n
    rw [mem_singleton_iff] at hc
    simp only at hac
    have : a = u n := by
      simp only [hudef, hbdef]
      rw [← hac, ← hc]
      abel
    exact this ▸ ha
  have hb : ∀ n, b n ∈ B (x n - γ n • b n) := fun n ↦ hB.yosidaApprox_mem_sub (hγ n) (x n)
  -- `x_γ` is bounded
  set K := ‖y - x₀ - u₀‖ + ‖w₀‖
  have hxK : ∀ n, ‖x n - x₀‖ ≤ K := fun n ↦ by
    have h1 := hA.1 (hu n) hu₀
    have h2 := (hB.isMaximalMonotone_yosidaApprox (hγ n)).1 (mem_singleton_self (b n))
      (mem_singleton_self (yosidaApprox (γ n) B x₀))
    have h3 := hB.norm_yosidaApprox_le (hγ n) hw₀
    refine (norm_le_norm_of_norm_sq_le_inner
      (b := y - x₀ - u₀ - yosidaApprox (γ n) B x₀) ?_).trans ?_
    · have h4 := add_nonneg h1 h2
      rw [← inner_add_right, show u n - u₀ + (b n - yosidaApprox (γ n) B x₀) =
        (y - x₀ - u₀ - yosidaApprox (γ n) B x₀) - (x n - x₀) by simp only [hudef]; abel,
        inner_sub_right, real_inner_self_eq_norm_sq] at h4
      linarith
    · exact (norm_sub_le _ _).trans (by linarith)
  set R := ‖x₀‖ + K
  have hxR : ∀ n, ‖x n‖ ≤ R := fun n ↦ by
    have := norm_le_norm_sub_add (x n) x₀
    linarith [hxK n]
  -- `B_γ x_γ ∈ V`, since `x_γ ∈ dom A` and `J_{γB} x_γ ∈ dom B`
  have hbV : ∀ n, b n ∈ V := fun n ↦ by
    have h1 : x n - x₀ ∈ V := hDV ⟨x n, ⟨u n, hu n⟩, x₀, ⟨w₀, hw₀⟩, rfl⟩
    have h2 : x₀ - (x n - γ n • b n) ∈ V := hDV ⟨x₀, ⟨u₀, hu₀⟩, _, ⟨b n, hb n⟩, rfl⟩
    have h3 := V.add_mem h1 h2
    rw [show x n - x₀ + (x₀ - (x n - γ n • b n)) = γ n • b n by abel] at h3
    exact (V.smul_mem_iff (hγ n).ne').1 h3
  -- `B_γ x_γ` is bounded, by the uniform boundedness principle on `V`
  have hbd : ∀ d ∈ {x | (B x).Nonempty} - {x | (A x).Nonempty},
      ∃ C : ℝ, ∀ n, ⟪b n, d⟫_ℝ ≤ C := by
    rintro _ ⟨c, ⟨β, hβ⟩, a, ⟨α, hα⟩, rfl⟩
    refine ⟨‖β‖ * (‖c‖ + R) + ‖β‖ ^ 2 / 4 + (‖y‖ + R + ‖α‖) * (R + ‖a‖), fun n ↦ ?_⟩
    have h1 := hB.1 (hb n) hβ
    have h2 := hA.1 (hu n) hα
    simp only [hudef] at h2
    -- `⟪b, β⟫ - ‖b‖² ≤ ‖β‖² / 4`
    have hq : ⟪b n, β⟫_ℝ - ‖b n‖ ^ 2 ≤ ‖β‖ ^ 2 / 4 := by
      nlinarith [real_inner_le_norm (b n) β, sq_nonneg (‖b n‖ - ‖β‖ / 2)]
    have hq' : γ n * (⟪b n, β⟫_ℝ - ‖b n‖ ^ 2) ≤ ‖β‖ ^ 2 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hq (hγ n).le, hγ1 n, sq_nonneg ‖β‖]
    have hb1 : ⟪β, c - x n⟫_ℝ ≤ ‖β‖ * (‖c‖ + R) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by linarith [hxR n])) (norm_nonneg _))
    have hb2 : ⟪y - x n - α, x n - a⟫_ℝ ≤ (‖y‖ + R + ‖α‖) * (R + ‖a‖) := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · exact (norm_sub_le _ _).trans (by linarith [norm_sub_le y (x n), hxR n])
      · exact (norm_sub_le _ _).trans (by linarith [hxR n])
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, real_inner_self_eq_norm_sq,
      RCLike.conj_to_real] at h1 h2 hb1 hb2 hq' ⊢
    simp only [real_inner_comm] at h1 h2 hb1 hb2 hq' ⊢
    nlinarith
  have : CompleteSpace V := hV.completeSpace_coe
  obtain ⟨Cb, hCb⟩ := exists_norm_le_of_forall_inner_le (H := V) (b := fun n ↦ ⟨b n, hbV n⟩)
    (s := {d : V | (d : H) ∈ {x | (B x).Nonempty} - {x | (A x).Nonempty}})
    (fun z ↦ by
      obtain ⟨t, ht, a, ha, c, hc, hac⟩ := hD (-z) (V.neg_mem z.2)
      refine ⟨t, ht, c, hc, a, ha, ?_⟩
      simp only at hac ⊢
      rw [Submodule.coe_smul, ← neg_sub, hac, smul_neg, neg_neg])
    fun d hd ↦ by simpa using hbd d hd
  replace hCb : ∀ n, ‖b n‖ ≤ Cb := hCb
  -- `x_γ` is a Cauchy sequence: `‖x_γ - x_μ‖² ≤ (γ + μ) Cb²`
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hcs : ∀ n m, ‖x n - x m‖ ^ 2 ≤ (γ n + γ m) * Cb ^ 2 := fun n m ↦ by
    have h1 := hA.1 (hu n) (hu m)
    have h2 := hB.1 (hb n) (hb m)
    have h3 : ⟪b n, b m⟫_ℝ ≤ Cb ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      nlinarith [hCb n, hCb m, norm_nonneg (b n), norm_nonneg (b m)]
    simp only [hudef] at h1
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, real_inner_self_eq_norm_sq,
      RCLike.conj_to_real, norm_sub_sq_real] at h1 h2 ⊢
    simp only [real_inner_comm] at h1 h2 h3 ⊢
    nlinarith [hγ n, hγ m, sq_nonneg ‖b n‖, sq_nonneg ‖b m‖]
  have hγanti : ∀ N n, N ≤ n → γ n ≤ γ N := fun N n hNn ↦ by
    simp only [hγdef]
    gcongr
  have hcauchy : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0 (fun N ↦ Real.sqrt (2 * γ N) * Cb) (fun n m N hn hm ↦ ?_)
      ?_
    · rw [dist_eq_norm]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (by linarith [hγ N])]
      nlinarith [hcs n m, hγanti N n hn, hγanti N m hm, sq_nonneg Cb]
    · have h2 : Tendsto (fun N ↦ 2 * γ N) atTop (𝓝 0) := by simpa using hγlim.const_mul 2
      simpa using ((Real.continuous_sqrt.tendsto 0).comp h2).mul_const Cb
  obtain ⟨xl, hxl⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- the points `J_{γB} x_γ = x_γ - γ B_γ x_γ` converge to the same limit
  have hp : Tendsto (fun n ↦ x n - γ n • b n) atTop (𝓝 xl) := by
    have h0 : Tendsto (fun n ↦ γ n • b n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hγlim.mul_const Cb)
      rw [norm_smul, Real.norm_of_nonneg (hγ n).le]
      exact mul_le_mul_of_nonneg_left (hCb n) (hγ n).le
    simpa using hxl.sub h0
  -- a weakly convergent subsequence of `B_γ x_γ`, and the limit
  obtain ⟨bl, φ, hφ, hbφ⟩ := tendsto_toWeakSpace_subseq_of_isBounded (x := b)
    (isBounded_iff_forall_norm_le.2 ⟨Cb, by rintro _ ⟨n, rfl⟩; exact hCb n⟩)
  have hbl : bl ∈ B xl := hB.mem_of_tendsto_of_tendsto_toWeakSpace
    (hp.comp hφ.tendsto_atTop) hbφ fun k ↦ hb (φ k)
  have hul : y - xl - bl ∈ A xl := by
    refine hA.mem_of_tendsto_of_tendsto_toWeakSpace (hxl.comp hφ.tendsto_atTop) ?_
      fun k ↦ hu (φ k)
    simp only [hudef, map_sub]
    exact (tendsto_const_nhds.sub (tendsto_toWeakSpace_of_tendsto
      (hxl.comp hφ.tendsto_atTop))).sub hbφ
  exact ⟨xl, y - xl - bl, hul, bl, hbl, sub_add_cancel _ _⟩

/-- **Rockafellar's sum theorem** [BC, Corollary 25.4][BC] in the case `cone (dom A - dom B) = H`:
if `A` and `B` are maximal monotone and every ray from `0` meets `dom A - dom B`, then `A + B` is
maximal monotone. This case contains [BC, Corollary 25.5 (i)–(iv)][BC]: `dom B = H`
(`ConvexAnalysis.IsMaximalMonotone.add_of_forall_nonempty`), `dom A ∩ int dom B ≠ ∅`
(`ConvexAnalysis.IsMaximalMonotone.add_of_mem_interior`) and `0 ∈ int (dom A - dom B)`
(`ConvexAnalysis.IsMaximalMonotone.add_of_zero_mem_interior`); the condition (iv) of [BC],
`[0, ε z] ⊆ dom A - dom B` for some `ε > 0`, is weakened to `ε z ∈ dom A - dom B`. A closed
subspace in place of `H` is `ConvexAnalysis.IsMaximalMonotone.add_of_submodule`. -/
theorem IsMaximalMonotone.add (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hD : ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈ {x | (A x).Nonempty} - {x | (B x).Nonempty}) :
    IsMaximalMonotone fun x ↦ A x + B x :=
  hA.add_of_submodule hB ⊤ (by simp) (by simp) fun z _ ↦ hD z

/-- **Rockafellar's sum theorem** under `0 ∈ sri (dom A - dom B)` [BC, Corollary 25.5 (v)][BC]:
the sum of two maximal monotone operators `A` and `B` is maximal monotone if the conical hull of
`dom A - dom B` is the closure of its span. This is the condition (25.14) of
[BC, Corollary 25.4][BC], which assumes no convexity; (v) asks the domains to be convex only
because [BC, Definition 6.9][BC] defines `sri` for convex sets. The sufficient conditions of
[BC, Proposition 6.19][BC] are in `ConvexAnalysis.GeneralizedInteriors`. -/
theorem IsMaximalMonotone.add_of_zero_mem_strongRelativeInterior (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B)
    (h0 : (0 : H) ∈ strongRelativeInterior ({x | (A x).Nonempty} - {x | (B x).Nonempty})) :
    IsMaximalMonotone fun x ↦ A x + B x := by
  obtain ⟨V, hV, hDV, hD⟩ := zero_mem_strongRelativeInterior_iff_exists_submodule.1 h0
  exact hA.add_of_submodule hB V hV hDV hD

/-- **Rockafellar's sum theorem** under `0 ∈ core (dom A - dom B)`, that is
`cone (dom A - dom B) = H` (`ConvexAnalysis.IsMaximalMonotone.add` with
`ConvexAnalysis.zero_mem_core_iff`); [BC, Corollary 25.5 (iv)][BC] is this condition with
`[0, ε z]` in place of `ε z`. -/
theorem IsMaximalMonotone.add_of_zero_mem_core (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B)
    (h0 : (0 : H) ∈ core ({x | (A x).Nonempty} - {x | (B x).Nonempty})) :
    IsMaximalMonotone fun x ↦ A x + B x :=
  hA.add hB (zero_mem_core_iff.1 h0)

/-- **Rockafellar's sum theorem** under `0 ∈ int (dom A - dom B)`
[BC, Corollary 25.5 (iii)][BC]: the sum of two maximal monotone operators `A` and `B` is maximal
monotone. -/
theorem IsMaximalMonotone.add_of_zero_mem_interior (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B)
    (h0 : (0 : H) ∈ interior ({x | (A x).Nonempty} - {x | (B x).Nonempty})) :
    IsMaximalMonotone fun x ↦ A x + B x :=
  hA.add hB fun z ↦ by simpa using exists_pos_add_smul_mem_of_mem_interior h0 z

/-- **Rockafellar's sum theorem** under `dom A ∩ int dom B ≠ ∅` [BC, Corollary 25.5 (ii)][BC]: the
sum of two maximal monotone operators `A` and `B` is maximal monotone if some point of `dom A` is
an interior point of `dom B`. -/
theorem IsMaximalMonotone.add_of_mem_interior (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) {x₀ : H} (hx₀A : (A x₀).Nonempty)
    (hx₀B : x₀ ∈ interior {x | (B x).Nonempty}) : IsMaximalMonotone fun x ↦ A x + B x :=
  hA.add_of_zero_mem_interior hB <| interior_maximal
    (sub_subset_sub (singleton_subset_iff.2 hx₀A) interior_subset) isOpen_interior.sub_left
    ⟨x₀, mem_singleton_self x₀, x₀, hx₀B, sub_self x₀⟩

/-- **Rockafellar's sum theorem** with `dom B = H` [BC, Corollary 25.5 (i)][BC]: the sum of a
maximal monotone `A` and a maximal monotone `B` defined everywhere is maximal monotone. -/
theorem IsMaximalMonotone.add_of_forall_nonempty (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hdom : ∀ x, (B x).Nonempty) :
    IsMaximalMonotone fun x ↦ A x + B x := by
  obtain ⟨a, u, hu⟩ := hA.exists_mem
  exact hA.add hB fun z ↦ ⟨1, one_pos, a, ⟨u, hu⟩, a - z, hdom _, by simp⟩

/-- The sum of a maximal monotone `A` and a continuous monotone single-valued `C : H → H` is
maximal monotone, by [BC, Corollary 20.28][BC] and [BC, Corollary 25.5 (i)][BC]. -/
theorem IsMaximalMonotone.add_continuous (hA : IsMaximalMonotone A) {C : H → H}
    (hC : IsMonotoneOp fun x ↦ {C x}) (hc : Continuous C) :
    IsMaximalMonotone fun x ↦ A x + {C x} :=
  hA.add_of_forall_nonempty (hC.isMaximalMonotone_of_continuous hc) fun _ ↦ singleton_nonempty _

/-- `A + N_C` is maximal monotone for a maximal monotone `A` and a closed convex set `C` that
contains a point of `dom A` in its interior ([BC, Corollary 25.5 (ii)][BC] with `B = N_C`, as in
the proof of [BC, Proposition 25.9][BC]). -/
theorem IsMaximalMonotone.add_normalCone (hA : IsMaximalMonotone A) {C : Set H}
    (hC : Convex ℝ C) (hcl : IsClosed C) {x₀ : H} (hx₀A : (A x₀).Nonempty)
    (hx₀C : x₀ ∈ interior C) : IsMaximalMonotone fun x ↦ A x + normalCone C x :=
  hA.add_of_mem_interior (isMaximalMonotone_normalCone hC hcl ⟨x₀, interior_subset hx₀C⟩) hx₀A
    (by rwa [setOf_normalCone_nonempty])

/-- Under the condition of Rockafellar's sum theorem (`ConvexAnalysis.IsMaximalMonotone.add`), the
zeros of `A + B` form a closed set ([BC, Proposition 23.39][BC]). -/
theorem IsMaximalMonotone.isClosed_setOf_zero_mem_add (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B)
    (hD : ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈ {x | (A x).Nonempty} - {x | (B x).Nonempty}) :
    IsClosed {x | 0 ∈ A x + B x} :=
  (hA.add hB hD).isClosed_setOf_zero_mem

/-- Under the condition of Rockafellar's sum theorem (`ConvexAnalysis.IsMaximalMonotone.add`), the
zeros of `A + B` form a convex set ([BC, Proposition 23.39][BC]). -/
theorem IsMaximalMonotone.convex_setOf_zero_mem_add (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B)
    (hD : ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈ {x | (A x).Nonempty} - {x | (B x).Nonempty}) :
    Convex ℝ {x | 0 ∈ A x + B x} :=
  (hA.add hB hD).convex_setOf_zero_mem

end Rockafellar

section SumRule

variable {f g : H → EReal}

/-- If `∂f + ∂g` is maximal monotone, then it is `∂(f + g)`: the inclusion
`∂f x + ∂g x ⊆ ∂(f + g) x` always holds, and `∂(f + g)` is monotone. -/
theorem subdifferential_add_eq_of_isMaximalMonotone
    (h : IsMaximalMonotone fun x ↦ subdifferential f x + subdifferential g x) :
    subdifferential (f + g) = fun x ↦ subdifferential f x + subdifferential g x :=
  h.eq_of_le (isMonotoneOp_subdifferential _) fun x ↦ subset_subdifferential_add f g x

variable [CompleteSpace H]

/-- **Sum rule** for proper lower semicontinuous convex functions under
`cone (dom ∂f - dom ∂g) = H`, from Rockafellar's sum theorem
(`ConvexAnalysis.IsMaximalMonotone.add`): `∂(f + g) = ∂f + ∂g`. Since `dom ∂f ⊆ dom f`, it is a
special case of [BC, Corollary 16.48 (i)][BC], whose condition is `0 ∈ sri (dom f - dom g)`; no
continuity of `f` or `g` is assumed, unlike `ConvexAnalysis.subdifferential_add`. -/
theorem ConvexFun.subdifferential_add_of_forall_exists_smul_mem (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hD : ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈
      {x | (subdifferential f x).Nonempty} - {x | (subdifferential g x).Nonempty}) :
    subdifferential (f + g) = fun x ↦ subdifferential f x + subdifferential g x :=
  subdifferential_add_eq_of_isMaximalMonotone <|
    (hf.isMaximalMonotone_subdifferential hflsc hfp).add
      (hg.isMaximalMonotone_subdifferential hglsc hgp) hD

/-- **Fermat's rule for a sum** under the condition of
`ConvexAnalysis.ConvexFun.subdifferential_add_of_forall_exists_smul_mem`: for proper lower
semicontinuous convex `f`, `g` with `cone (dom ∂f - dom ∂g) = H`, `x` minimizes `f + g` iff
`0 ∈ ∂f x + ∂g x`. This is the condition under which the Douglas–Rachford method for `f + g`
(`ConvexAnalysis.douglasRachford_exists_tendsto_toWeakSpace`) applies to every minimizer. -/
theorem ConvexFun.isMinOn_add_iff_zero_mem_add (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hD : ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈
      {x | (subdifferential f x).Nonempty} - {x | (subdifferential g x).Nonempty}) (x : H) :
    IsMinOn (fun w ↦ f w + g w) univ x ↔ 0 ∈ subdifferential f x + subdifferential g x := by
  rw [← congrFun (hf.subdifferential_add_of_forall_exists_smul_mem hflsc hfp hg hglsc hgp hD) x,
    mem_subdifferential, hasSubgradientAt_zero_iff]
  -- a point `x₀` of `dom f ∩ dom g`
  obtain ⟨t₀, -, ht₀⟩ := hD 0
  rw [smul_zero] at ht₀
  obtain ⟨x₀, ⟨u, hu⟩, x₀', ⟨v, hv⟩, hx₀⟩ := ht₀
  rw [sub_eq_zero] at hx₀
  subst hx₀
  have hbot : ⊥ < f x + g x := EReal.bot_lt_add_iff.2 ⟨hfp.bot_lt x, hgp.bot_lt x⟩
  refine ⟨fun h ↦ ⟨?_, hbot, h⟩, fun h ↦ h.2.2⟩
  rw [mem_effectiveDomain]
  exact (h (mem_univ x₀)).trans_lt (EReal.add_lt_top hu.mem_effectiveDomain.ne
    hv.mem_effectiveDomain.ne)

end SumRule

section BrezisHaraux

/-- `F_T (x, u) < ⊤` iff `⟪x - y, v - u⟫` is bounded above over the graph of `T`: the Fitzpatrick
function is `F_T (x, u) = ⟪x, u⟫ + sup_{v ∈ T y} ⟪x - y, v - u⟫`. -/
theorem fitzpatrick_lt_top_iff {x u : H} :
    fitzpatrick T (toLp 2 (x, u)) < ⊤ ↔ ∃ C : ℝ, ∀ y v, v ∈ T y → ⟪x - y, v - u⟫_ℝ ≤ C := by
  unfold fitzpatrick
  have key : ∀ y v, (⟪(toLp 2 (x, u)).fst, v⟫_ℝ + ⟪y, (toLp 2 (x, u)).snd⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) =
      ⟪x, u⟫_ℝ + ⟪x - y, v - u⟫_ℝ := fun y v ↦ by
    simp only [toLp_fst, toLp_snd, inner_sub_left, inner_sub_right]
    ring
  constructor
  · intro h
    obtain ⟨M, hM, -⟩ := EReal.lt_iff_exists_real_btwn.1 h
    refine ⟨M - ⟪x, u⟫_ℝ, fun y v hv ↦ ?_⟩
    have h1 := (le_iSup₂_of_le (f := fun y v ↦ ⨆ (_ : v ∈ T y),
      ((⟪(toLp 2 (x, u)).fst, v⟫_ℝ + ⟪y, (toLp 2 (x, u)).snd⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) : EReal))
      y v (le_iSup_of_le hv le_rfl)).trans_lt hM
    rw [key, EReal.coe_lt_coe_iff] at h1
    linarith
  · rintro ⟨C, hC⟩
    refine lt_of_le_of_lt (iSup₂_le fun y v ↦ iSup_le fun hv ↦ ?_)
      (EReal.coe_lt_top (⟪x, u⟫_ℝ + C))
    rw [key, EReal.coe_le_coe_iff]
    linarith [hC y v hv]

/-- A monotone operator `T` is **3* monotone**, or rectangular, if `dom T × ran T ⊆ dom F_T` for
its Fitzpatrick function `F_T` [BC, Definition 25.10][BC]: `F_T (x, u) < ⊤` whenever `T x` is
nonempty and `u ∈ ran T = ⋃ y, T y`. By `ConvexAnalysis.fitzpatrick_lt_top_iff`, the condition
says that `⟪x - y, v - u⟫` is bounded above over the graph of `T`
(`ConvexAnalysis.IsThreeStarMonotone.exists_inner_le`). -/
def IsThreeStarMonotone (T : H → Set H) : Prop :=
  IsMonotoneOp T ∧ ∀ x u, (T x).Nonempty → u ∈ ⋃ y, T y → fitzpatrick T (toLp 2 (x, u)) < ⊤

/-- For a 3* monotone `T`, `x ∈ dom T` and `u ∈ ran T`, the values `⟪x - y, v - u⟫` with
`v ∈ T y` are bounded above. -/
theorem IsThreeStarMonotone.exists_inner_le (hT : IsThreeStarMonotone T) {x u : H}
    (hx : (T x).Nonempty) (hu : u ∈ ⋃ y, T y) :
    ∃ C : ℝ, ∀ y v, v ∈ T y → ⟪x - y, v - u⟫_ℝ ≤ C :=
  fitzpatrick_lt_top_iff.1 (hT.2 x u hx hu)

/-- The subdifferential of any function is 3* monotone [BC, Example 25.13][BC] ([BC] assumes `f`
proper; a point with a subgradient has a finite value, which is all the proof needs): for
`w ∈ ∂f x` and `u ∈ ∂f x₁`, `⟪x - y, v - u⟫ ≤ f x - f x₁ + ⟪x₁ - x, u⟫` for all `v ∈ ∂f y`. -/
theorem isThreeStarMonotone_subdifferential (f : H → EReal) :
    IsThreeStarMonotone (subdifferential f) := by
  refine ⟨isMonotoneOp_subdifferential f, fun x u ⟨w, hw⟩ hu ↦ fitzpatrick_lt_top_iff.2 ?_⟩
  obtain ⟨x₁, hu⟩ := mem_iUnion.1 hu
  obtain ⟨r, hr⟩ := HasSubgradientAt.exists_coe hw
  obtain ⟨r₁, hr₁⟩ := HasSubgradientAt.exists_coe hu
  refine ⟨r - r₁ + ⟪x₁ - x, u⟫_ℝ, fun y v hv ↦ ?_⟩
  obtain ⟨s, hs⟩ := HasSubgradientAt.exists_coe hv
  have h1 := (hasSubgradientAt_iff_of_eq_coe hs).1 hv x
  have h2 := (hasSubgradientAt_iff_of_eq_coe hr₁).1 hu y
  rw [hr, EReal.coe_le_coe_iff] at h1
  rw [hs, EReal.coe_le_coe_iff] at h2
  have : ⟪x - y, v - u⟫_ℝ = ⟪x - y, v⟫_ℝ + ⟪y - x₁, u⟫_ℝ + ⟪x₁ - x, u⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  linarith

/-- The normal cone operator of any set is 3* monotone [BC, Example 25.14][BC] (there for a
nonempty closed convex set). -/
theorem isThreeStarMonotone_normalCone (C : Set H) : IsThreeStarMonotone (normalCone C) := by
  have h := isThreeStarMonotone_subdifferential (convexIndicator C)
  rwa [show subdifferential (convexIndicator C) = normalCone C from
    funext (subdifferential_convexIndicator C)] at h

omit [InnerProductSpace ℝ H] in
/-- The range of `A + B` is contained in `ran A + ran B`. -/
theorem iUnion_add_subset_add_iUnion (A B : H → Set H) :
    (⋃ x, (A x + B x)) ⊆ (⋃ x, A x) + ⋃ x, B x :=
  iUnion_subset fun x ↦ add_subset_add (subset_iUnion A x) (subset_iUnion B x)

/-- The estimate behind the Brézis–Haraux theorem: if `⟪z - y, a - u⟫ ≤ C₁` for `a ∈ A y` and
`⟪z - y, b - v⟫ ≤ C₂` for `b ∈ B y`, then `⟪z - x, w - (u + v)⟫ ≤ C₁ + C₂` for `w ∈ A x + B x`. -/
private theorem inner_sub_le_of_mem_add {z u v x w : H} {C₁ C₂ : ℝ}
    (hA : ∀ y a, a ∈ A y → ⟪z - y, a - u⟫_ℝ ≤ C₁) (hB : ∀ y b, b ∈ B y → ⟪z - y, b - v⟫_ℝ ≤ C₂)
    (hw : w ∈ A x + B x) : ⟪z - x, w - (u + v)⟫_ℝ ≤ C₁ + C₂ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hw
  rw [show a + b - (u + v) = (a - u) + (b - v) by abel, inner_add_right]
  exact add_le_add (hA x a ha) (hB x b hb)

/-- If `A + B` has a nonempty graph and `A`, `B` are 3* monotone, the condition of Simons'
theorem holds: a point `z` of `dom A ∩ dom B` serves for all `u ∈ ran A`, `v ∈ ran B`. -/
private theorem IsMaximalMonotone.fitzpatrick_cond_of_isThreeStarMonotone
    (hAB : IsMaximalMonotone fun x ↦ A x + B x) (hA : IsThreeStarMonotone A)
    (hB : IsThreeStarMonotone B) :
    ∀ u ∈ ⋃ x, A x, ∀ v ∈ ⋃ x, B x,
      ∃ z, fitzpatrick A (toLp 2 (z, u)) < ⊤ ∧ fitzpatrick B (toLp 2 (z, v)) < ⊤ := by
  obtain ⟨z, -, a, ha, b, hb, -⟩ := hAB.exists_mem
  exact fun u hu v hv ↦ ⟨z, hA.2 z u ⟨a, ha⟩ hu, hB.2 z v ⟨b, hb⟩ hv⟩

/-- If `A` is monotone, `dom A ⊆ dom B` and `B` is 3* monotone, the condition of Simons' theorem
holds: for `u ∈ A z`, the point `z` serves. -/
private theorem fitzpatrick_cond_of_subset (hA : IsMonotoneOp A)
    (hdom : {x | (A x).Nonempty} ⊆ {x | (B x).Nonempty}) (hB : IsThreeStarMonotone B) :
    ∀ u ∈ ⋃ x, A x, ∀ v ∈ ⋃ x, B x,
      ∃ z, fitzpatrick A (toLp 2 (z, u)) < ⊤ ∧ fitzpatrick B (toLp 2 (z, v)) < ⊤ := by
  intro u hu v hv
  obtain ⟨z, hz⟩ := mem_iUnion.1 hu
  refine ⟨z, ?_, hB.2 z v (hdom ⟨u, hz⟩) hv⟩
  rw [hA.fitzpatrick_eq_inner (z := toLp 2 (z, u)) hz]
  exact EReal.coe_lt_top _

variable [CompleteSpace H]

/-- For a maximal monotone `T` and `ε > 0`, the equation `w ∈ ε x + T x` has a solution `x` for
every `w` (Minty's theorem for `ε⁻¹ T`). -/
theorem IsMaximalMonotone.exists_sub_smul_mem (hT : IsMaximalMonotone T) {ε : ℝ} (hε : 0 < ε)
    (w : H) : ∃ x, w - ε • x ∈ T x := by
  obtain ⟨p, v, hv, hpv⟩ := (hT.const_smul (inv_pos.2 hε)).resolvent_nonempty (ε⁻¹ • w)
  refine ⟨p, ?_⟩
  have hv' : v = w - ε • p := by
    have := congrArg (ε • ·) hpv
    simpa only [smul_sub, smul_inv_smul₀ hε.ne'] using this
  rwa [← hv']

/-- **Simons' theorem** [BC, Theorem 25.23][BC], the closure part: if `A + B` is maximal monotone
and for all `u ∈ ran A`, `v ∈ ran B` there is a point `z` with `(z, u) ∈ dom F_A` and
`(z, v) ∈ dom F_B`, then `cl ran (A + B) = cl (ran A + ran B)`.

The proof differs from the one of [BC], which uses the domains of Fitzpatrick functions
([BC, Corollary 21.14][BC]): for `w = u + v` and the solutions `x_ε` of
`w ∈ ε x_ε + (A + B) x_ε` (`ConvexAnalysis.IsMaximalMonotone.exists_sub_smul_mem`), the
monotonicity estimates give `‖ε x_ε‖² ≤ ε (2 C + ‖z‖²)`, so `w - ε x_ε ∈ ran (A + B)` tends
to `w`. -/
theorem IsMaximalMonotone.closure_range_add_of_fitzpatrick
    (hAB : IsMaximalMonotone fun x ↦ A x + B x)
    (h : ∀ u ∈ ⋃ x, A x, ∀ v ∈ ⋃ x, B x,
      ∃ z, fitzpatrick A (toLp 2 (z, u)) < ⊤ ∧ fitzpatrick B (toLp 2 (z, v)) < ⊤) :
    closure (⋃ x, (A x + B x)) = closure ((⋃ x, A x) + ⋃ x, B x) := by
  refine (closure_mono (iUnion_add_subset_add_iUnion A B)).antisymm
    (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨z, hzA, hzB⟩ := h u hu v hv
  obtain ⟨C₁, hC₁⟩ := fitzpatrick_lt_top_iff.1 hzA
  obtain ⟨C₂, hC₂⟩ := fitzpatrick_lt_top_iff.1 hzB
  obtain ⟨hε, hε1, hεlim⟩ := one_div_add_one_facts
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  choose x hx using fun n ↦ hAB.exists_sub_smul_mem (hε n) (u + v)
  set C := max (C₁ + C₂) 0
  have hbound : ∀ n, ‖ε n • x n‖ ^ 2 ≤ ε n * (2 * C + ‖z‖ ^ 2) := fun n ↦ by
    have h1 := inner_sub_le_of_mem_add hC₁ hC₂ (hx n)
    rw [show u + v - ε n • x n - (u + v) = -(ε n • x n) by abel, inner_neg_right,
      inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq] at h1
    have h2 := real_inner_le_norm z (x n)
    have hX : ε n * ‖x n‖ ^ 2 ≤ 2 * C + ‖z‖ ^ 2 := by
      nlinarith [mul_nonneg (hε n).le (sq_nonneg (‖x n‖ - ‖z‖)),
        mul_le_mul_of_nonneg_left h2 (hε n).le, hε1 n, le_max_left (C₁ + C₂) 0,
        le_max_right (C₁ + C₂) 0, sq_nonneg ‖z‖, mul_le_mul_of_nonneg_right (hε1 n)
        (sq_nonneg ‖z‖)]
    rw [norm_smul, Real.norm_of_nonneg (hε n).le, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hX (hε n).le]
  have hlim : Tendsto (fun n ↦ u + v - ε n • x n) atTop (𝓝 (u + v)) := by
    have h0 : Tendsto (fun n ↦ ε n • x n) atTop (𝓝 0) :=
      tendsto_zero_of_tendsto_norm_sq (squeeze_zero (fun n ↦ sq_nonneg _) hbound
        (by simpa using hεlim.mul_const (2 * C + ‖z‖ ^ 2)))
    simpa using tendsto_const_nhds.sub h0
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ mem_iUnion.2 ⟨x n, hx n⟩)

/-- **Simons' theorem** [BC, Theorem 25.23][BC], the interior part: if `A + B` is maximal monotone
and for all `u ∈ ran A`, `v ∈ ran B` there is a point `z` with `(z, u) ∈ dom F_A` and
`(z, v) ∈ dom F_B`, then `int ran (A + B) = int (ran A + ran B)`.

The proof differs from the one of [BC] ([BC, Corollary 21.14][BC]): for `w ∈ int (ran A + ran B)`,
the solutions `x_ε` of `w ∈ ε x_ε + (A + B) x_ε` are bounded by the uniform boundedness principle
(`ConvexAnalysis.exists_norm_le_of_forall_inner_le`), since `⟪x_ε, d⟫` is bounded above for every
`d` with `w + d ∈ ran A + ran B`; a weak cluster point `x` of `x_ε` then has `w ∈ (A + B) x` by
the weak × strong closedness of the graph. -/
theorem IsMaximalMonotone.interior_range_add_of_fitzpatrick
    (hAB : IsMaximalMonotone fun x ↦ A x + B x)
    (h : ∀ u ∈ ⋃ x, A x, ∀ v ∈ ⋃ x, B x,
      ∃ z, fitzpatrick A (toLp 2 (z, u)) < ⊤ ∧ fitzpatrick B (toLp 2 (z, v)) < ⊤) :
    interior (⋃ x, (A x + B x)) = interior ((⋃ x, A x) + ⋃ x, B x) := by
  refine (interior_mono (iUnion_add_subset_add_iUnion A B)).antisymm
    (interior_maximal (fun w hw ↦ ?_) isOpen_interior)
  obtain ⟨hε, hε1, hεlim⟩ := one_div_add_one_facts
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  choose x hx using fun n ↦ hAB.exists_sub_smul_mem (hε n) w
  -- `x_ε` is bounded
  have hbd : ∀ d ∈ {d | w + d ∈ (⋃ x, A x) + ⋃ x, B x}, ∃ C : ℝ, ∀ n, ⟪x n, d⟫_ℝ ≤ C := by
    rintro d ⟨u, hu, v, hv, huv⟩
    obtain ⟨z, hzA, hzB⟩ := h u hu v hv
    obtain ⟨C₁, hC₁⟩ := fitzpatrick_lt_top_iff.1 hzA
    obtain ⟨C₂, hC₂⟩ := fitzpatrick_lt_top_iff.1 hzB
    refine ⟨C₁ + C₂ + ⟪z, d⟫_ℝ + ‖z‖ ^ 2 / 4, fun n ↦ ?_⟩
    have h1 := inner_sub_le_of_mem_add hC₁ hC₂ (hx n)
    simp only at huv
    rw [huv, show w - ε n • x n - (w + d) = -(ε n • x n + d) by abel, inner_neg_right,
      inner_add_right, inner_smul_right, inner_sub_left, inner_sub_left,
      real_inner_self_eq_norm_sq] at h1
    have h2 := real_inner_le_norm z (x n)
    have h3 : ⟪z, x n⟫_ℝ - ‖x n‖ ^ 2 ≤ ‖z‖ ^ 2 / 4 := by
      nlinarith [sq_nonneg (‖x n‖ - ‖z‖ / 2)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (hε n).le,
      mul_le_mul_of_nonneg_right (hε1 n) (sq_nonneg ‖z‖)]
  obtain ⟨K, hK⟩ := exists_norm_le_of_forall_inner_le
    (fun z ↦ exists_pos_add_smul_mem_of_mem_interior hw z) hbd
  -- `w - ε x_ε → w`, and a weak cluster point of `x_ε`
  have hlim : Tendsto (fun n ↦ w - ε n • x n) atTop (𝓝 w) := by
    have h0 : Tendsto (fun n ↦ ε n • x n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hεlim.mul_const K)
      rw [norm_smul, Real.norm_of_nonneg (hε n).le]
      exact mul_le_mul_of_nonneg_left (hK n) (hε n).le
    simpa using tendsto_const_nhds.sub h0
  obtain ⟨xl, φ, hφ, hxφ⟩ := tendsto_toWeakSpace_subseq_of_isBounded (x := x)
    (isBounded_iff_forall_norm_le.2 ⟨K, by rintro _ ⟨n, rfl⟩; exact hK n⟩)
  exact mem_iUnion.2 ⟨xl, hAB.mem_of_tendsto_toWeakSpace hxφ (hlim.comp hφ.tendsto_atTop)
    fun k ↦ hx (φ k)⟩

/-- The **Brézis–Haraux theorem** [BC, Theorem 25.24 (i)][BC], closure part: if `A` and `B` are
3* monotone and `A + B` is maximal monotone, then `cl ran (A + B) = cl (ran A + ran B)`. -/
theorem IsMaximalMonotone.closure_range_add_of_isThreeStarMonotone
    (hAB : IsMaximalMonotone fun x ↦ A x + B x) (hA : IsThreeStarMonotone A)
    (hB : IsThreeStarMonotone B) :
    closure (⋃ x, (A x + B x)) = closure ((⋃ x, A x) + ⋃ x, B x) :=
  hAB.closure_range_add_of_fitzpatrick (hAB.fitzpatrick_cond_of_isThreeStarMonotone hA hB)

/-- The **Brézis–Haraux theorem** [BC, Theorem 25.24 (i)][BC], interior part: if `A` and `B` are
3* monotone and `A + B` is maximal monotone, then `int ran (A + B) = int (ran A + ran B)`. -/
theorem IsMaximalMonotone.interior_range_add_of_isThreeStarMonotone
    (hAB : IsMaximalMonotone fun x ↦ A x + B x) (hA : IsThreeStarMonotone A)
    (hB : IsThreeStarMonotone B) :
    interior (⋃ x, (A x + B x)) = interior ((⋃ x, A x) + ⋃ x, B x) :=
  hAB.interior_range_add_of_fitzpatrick (hAB.fitzpatrick_cond_of_isThreeStarMonotone hA hB)

/-- The **Brézis–Haraux theorem** [BC, Theorem 25.24 (ii)][BC], closure part: if `A` is monotone,
`dom A ⊆ dom B`, `B` is 3* monotone and `A + B` is maximal monotone, then
`cl ran (A + B) = cl (ran A + ran B)`. -/
theorem IsMaximalMonotone.closure_range_add_of_subset
    (hAB : IsMaximalMonotone fun x ↦ A x + B x) (hA : IsMonotoneOp A)
    (hdom : {x | (A x).Nonempty} ⊆ {x | (B x).Nonempty}) (hB : IsThreeStarMonotone B) :
    closure (⋃ x, (A x + B x)) = closure ((⋃ x, A x) + ⋃ x, B x) :=
  hAB.closure_range_add_of_fitzpatrick (fitzpatrick_cond_of_subset hA hdom hB)

/-- The **Brézis–Haraux theorem** [BC, Theorem 25.24 (ii)][BC], interior part: if `A` is monotone,
`dom A ⊆ dom B`, `B` is 3* monotone and `A + B` is maximal monotone, then
`int ran (A + B) = int (ran A + ran B)`. -/
theorem IsMaximalMonotone.interior_range_add_of_subset
    (hAB : IsMaximalMonotone fun x ↦ A x + B x) (hA : IsMonotoneOp A)
    (hdom : {x | (A x).Nonempty} ⊆ {x | (B x).Nonempty}) (hB : IsThreeStarMonotone B) :
    interior (⋃ x, (A x + B x)) = interior ((⋃ x, A x) + ⋃ x, B x) :=
  hAB.interior_range_add_of_fitzpatrick (fitzpatrick_cond_of_subset hA hdom hB)

omit [CompleteSpace H] in
/-- If `int ran (A + B) = int (ran A + ran B)` and `A` or `B` is surjective, then `A + B` is
surjective; the step from [BC, Theorem 25.24][BC] to [BC, Corollary 25.27][BC]. -/
private theorem IsMaximalMonotone.iUnion_add_eq_univ_of_interior
    (hAB : IsMaximalMonotone fun x ↦ A x + B x)
    (h : interior (⋃ x, (A x + B x)) = interior ((⋃ x, A x) + ⋃ x, B x))
    (hsurj : (⋃ x, A x) = univ ∨ (⋃ x, B x) = univ) : (⋃ x, (A x + B x)) = univ := by
  obtain ⟨z, -, a, ha, b, hb, -⟩ := hAB.exists_mem
  have hS : (⋃ x, A x) + (⋃ x, B x) = univ := by
    rcases hsurj with h | h
    · rw [h]
      exact univ_add ⟨b, mem_iUnion.2 ⟨z, hb⟩⟩
    · rw [h]
      exact add_univ ⟨a, mem_iUnion.2 ⟨z, ha⟩⟩
  rw [hS, interior_univ] at h
  exact eq_univ_of_univ_subset (h ▸ interior_subset)

/-- **Surjectivity of a sum** [BC, Corollary 25.27 (i)][BC]: if `A` and `B` are 3* monotone,
`A + B` is maximal monotone and `A` or `B` is surjective, then `A + B` is surjective. -/
theorem IsMaximalMonotone.iUnion_add_eq_univ_of_isThreeStarMonotone
    (hAB : IsMaximalMonotone fun x ↦ A x + B x) (hA : IsThreeStarMonotone A)
    (hB : IsThreeStarMonotone B) (hsurj : (⋃ x, A x) = univ ∨ (⋃ x, B x) = univ) :
    (⋃ x, (A x + B x)) = univ :=
  hAB.iUnion_add_eq_univ_of_interior (hAB.interior_range_add_of_isThreeStarMonotone hA hB) hsurj

/-- **Surjectivity of a sum** [BC, Corollary 25.27 (ii)][BC]: if `A` is monotone,
`dom A ⊆ dom B`, `B` is 3* monotone, `A + B` is maximal monotone and `A` or `B` is surjective,
then `A + B` is surjective. [BC] assumes `A` maximal monotone. -/
theorem IsMaximalMonotone.iUnion_add_eq_univ_of_subset
    (hAB : IsMaximalMonotone fun x ↦ A x + B x) (hA : IsMonotoneOp A)
    (hdom : {x | (A x).Nonempty} ⊆ {x | (B x).Nonempty}) (hB : IsThreeStarMonotone B)
    (hsurj : (⋃ x, A x) = univ ∨ (⋃ x, B x) = univ) : (⋃ x, (A x + B x)) = univ :=
  hAB.iUnion_add_eq_univ_of_interior (hAB.interior_range_add_of_subset hA hdom hB) hsurj

variable {f g : H → EReal}

/-- The **Brézis–Haraux theorem for subdifferentials** ([BC, Theorem 25.24 (i)][BC] with
[BC, Example 25.13][BC]), closure part: if `∂f + ∂g` is maximal monotone, then
`cl ran ∂(f + g) = cl (ran ∂f + ran ∂g)`; the proof uses `∂(f + g) = ∂f + ∂g`
(`ConvexAnalysis.subdifferential_add_eq_of_isMaximalMonotone`). The maximality holds for
proper lower semicontinuous convex `f`, `g` under the condition of Rockafellar's sum theorem
(`ConvexAnalysis.IsMaximalMonotone.add`, with
`ConvexAnalysis.ConvexFun.isMaximalMonotone_subdifferential`). -/
theorem IsMaximalMonotone.closure_range_subdifferential_add
    (hfg : IsMaximalMonotone fun x ↦ subdifferential f x + subdifferential g x) :
    closure (⋃ x, subdifferential (f + g) x) =
      closure ((⋃ x, subdifferential f x) + ⋃ x, subdifferential g x) := by
  rw [subdifferential_add_eq_of_isMaximalMonotone hfg]
  exact hfg.closure_range_add_of_isThreeStarMonotone (isThreeStarMonotone_subdifferential f)
    (isThreeStarMonotone_subdifferential g)

/-- The **Brézis–Haraux theorem for subdifferentials** ([BC, Theorem 25.24 (i)][BC] with
[BC, Example 25.13][BC]), interior part: if `∂f + ∂g` is maximal monotone, then
`int ran ∂(f + g) = int (ran ∂f + ran ∂g)`. -/
theorem IsMaximalMonotone.interior_range_subdifferential_add
    (hfg : IsMaximalMonotone fun x ↦ subdifferential f x + subdifferential g x) :
    interior (⋃ x, subdifferential (f + g) x) =
      interior ((⋃ x, subdifferential f x) + ⋃ x, subdifferential g x) := by
  rw [subdifferential_add_eq_of_isMaximalMonotone hfg]
  exact hfg.interior_range_add_of_isThreeStarMonotone (isThreeStarMonotone_subdifferential f)
    (isThreeStarMonotone_subdifferential g)

end BrezisHaraux

end ConvexAnalysis
