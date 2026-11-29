/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.FenchelRockafellar
public import ConvexAnalysis.FiniteSum
public import ConvexAnalysis.Gradient
public import Mathlib.Order.SaddlePoint

/-!
# Lagrange multipliers, the KKT conditions and Lagrangian duality

We consider the convex program

  minimize `f₀ x` subject to `g i x ≤ 0` for `i : ι` (finitely many) and `A x = b`,

with convex `f₀, g i : H → ℝ` on a Hilbert space `H`, a bounded linear map `A : H → K` into a
finite-dimensional space `K`, and `b : K`; its Lagrangian is
`lagrangian f₀ g A b μ ν y = f₀ y + ∑ μ i g i y + ⟪A y - b, ν⟫`.

## Main results

* `ConvexAnalysis.exists_lagrangeMultipliers_of_le`: under Slater's condition (a point `z` of a
  convex set `C` with `g i z < 0` for all `i`), every lower bound `p` of `f₀` on
  `{y ∈ C | g y ≤ 0}` is a lower bound of `f₀ + ∑ μ i g i` on `C` for some `μ ≥ 0`; no minimizer,
  no topology and no continuity are needed. `exists_lagrangeMultipliers` adds complementary
  slackness at a minimizer, and `exists_dual_eq_primal` is the resulting zero duality gap with
  dual attainment.
* `ConvexAnalysis.exists_kkt_of_isMinOn`: **KKT conditions are necessary** under Slater's
  condition: there are `μ ≥ 0`, `ν : K` and subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` with
  `u₀ + ∑ μ i • u i + A† ν = 0` and `μ i g i x = 0`. Variants: an abstract convex constraint set
  (`exists_kkt_of_isMinOn_of_convex`, with `w ∈ N_C x` in place of `A† ν`), finite dimension
  without continuity hypotheses, gradients for differentiable functions
  (`exists_kkt_of_isMinOn_of_hasGradientAt`), and the form of [BV] on `ℝⁿ` with a matrix
  (`exists_kkt_euclidean`).
* `ConvexAnalysis.isMinOn_of_kkt`: **KKT conditions are sufficient**, for any functions; with
  necessity, `isMinOn_iff_exists_kkt`.
* `ConvexAnalysis.lagrangian_le`: weak duality; `exists_isMinOn_lagrangian_of_isMinOn` and
  `isSaddlePointOn_lagrangian`: at a minimizer, under Slater's condition, the multipliers make
  `(x, (μ, ν))` a saddle point of the Lagrangian; `exists_le_lagrangian_of_le` and
  `exists_iInf_lagrangian_eq`: strong duality with dual attainment without a primal minimizer.

## Implementation notes

The multipliers come from separating `0` from the open convex set
`{(t, s) ∈ ℝ × ℝ^ι | ∃ y ∈ C, f₀ y - p < t, g y < s}` in finite dimension; Slater's condition
makes the multiplier of `f₀` positive. The KKT conditions follow from the optimality condition
for the Lagrangian on the constraint set, the sum rule for its continuous summands, and the normal
cone `range A†` of `{A y = b}`.

Completeness of `H` is needed for the KKT conditions: on the finitely supported sequences with the
`ℓ²` norm and `a = (1 / n) ∉ H`, minimizing `-⟪a, y⟫` subject to `⟪a, y⟫ ≤ 1` has the minimizer
`e₁` and the Slater point `0`, but `∂f₀ = ∅`. Continuity of every `g i` is needed for the stated
form, which asks for subgradients also of inactive constraints. For equality constraints, some
condition on `A` such as a finite-dimensional `K` is needed (`A = diag (1 / n)` on `ℓ²`).

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapters 19 and 27.
* [BV] S. Boyd, L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  Chapter 5.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 28.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

section Multipliers

variable {ι : Type*} [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `a + T c < 0` for all `T ≥ 0`, then `c ≤ 0`. -/
private theorem nonpos_of_forall_add_mul_neg {a c : ℝ} (h : ∀ T : ℝ, 0 ≤ T → a + T * c < 0) :
    c ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  have h1 := h (|a| / c + 1) (by positivity)
  have e : (|a| / c + 1) * c = |a| + c := by
    rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul]
  rw [e] at h1
  linarith [neg_abs_le a]

/-- **Lagrange multipliers under Slater's condition** [R, Section 28], [BV, Chapter 5]: if `p` is a
lower bound of the convex `f₀` on `{y ∈ C | ∀ i, g i y ≤ 0}` for convex `g i` and a convex set
`C` that contains a point `z` with `g i z < 0` for all `i`, then there are `μ ≥ 0` with
`p ≤ f₀ y + ∑ μ i g i y` for all `y ∈ C`. No minimizer is needed. -/
theorem exists_lagrangeMultipliers_of_le {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E}
    (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0)
    {p : ℝ} (hp : ∀ y ∈ C, (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ ∀ y ∈ C, p ≤ f₀ y + ∑ i, μ i * g i y := by
  classical
  obtain ⟨z, hzC, hzg⟩ := hslater
  set S : Set (ℝ × (ι → ℝ)) := {q | ∃ y ∈ C, f₀ y - p < q.1 ∧ ∀ i, g i y < q.2 i} with hSdef
  have hSopen : IsOpen S := by
    have : S = ⋃ y ∈ C, Ioi (f₀ y - p) ×ˢ Set.pi univ (fun i ↦ Ioi (g i y)) := by
      ext q
      simp only [S, Set.mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi, Set.mem_univ_pi, exists_prop]
    rw [this]
    exact isOpen_biUnion fun y _ ↦
      isOpen_Ioi.prod (isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioi)
  have hSconv : Convex ℝ S := by
    rintro q ⟨y, hy, hy0, hyi⟩ q' ⟨y', hy', hy'0, hy'i⟩ a b ha hb hab
    have hmix : ∀ r s t u : ℝ, r < t → s < u → a * r + b * s < a * t + b * u := by
      intro r s t u hrt hsu
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab
        subst hab
        simpa using hsu
      · have := mul_lt_mul_of_pos_left hrt ha'
        have := mul_le_mul_of_nonneg_left hsu.le hb
        linarith
    refine ⟨a • y + b • y', hf₀.1 hy hy' ha hb hab, ?_, fun i ↦ ?_⟩
    · have hc := hf₀.2 hy hy' ha hb hab
      simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hc ⊢
      have := hmix _ _ _ _ hy0 hy'0
      have e : a * (f₀ y - p) + b * (f₀ y' - p) = a * f₀ y + b * f₀ y' - p := by
        linear_combination (-p) * hab
      linarith
    · have hc := (hg i).2 hy hy' ha hb hab
      simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply] at hc ⊢
      linarith [hmix _ _ _ _ (hyi i) (hy'i i)]
  have h0 : (0 : ℝ × (ι → ℝ)) ∉ S := by
    rintro ⟨y, hy, hy0, hyi⟩
    have := hp y hy fun i ↦ (hyi i).le
    simp only [Prod.fst_zero] at hy0
    linarith
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hSconv hSopen h0
  rw [map_zero] at hφ
  have hφeq : ∀ t s, φ (t, s) = t * φ ((1 : ℝ), (0 : ι → ℝ)) +
      ∑ i, s i * φ ((0 : ℝ), fun j ↦ if i = j then (1 : ℝ) else 0) := by
    intro t s
    have h1 : ((t, s) : ℝ × (ι → ℝ)) = t • ((1 : ℝ), (0 : ι → ℝ)) + ((0 : ℝ), s) :=
      Prod.ext (by simp) (by funext i; simp)
    rw [h1, map_add, map_smul, smul_eq_mul]
    congr 1
    have := LinearMap.pi_apply_eq_sum_univ
      ((φ.comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ))) : (ι → ℝ) →ₗ[ℝ] ℝ) s
    simpa using this
  have hS1 : ∀ y ∈ C, ∀ ε > 0, ((f₀ y - p + ε, fun i ↦ g i y + ε) : ℝ × (ι → ℝ)) ∈ S :=
    fun y hy ε hε ↦ ⟨y, hy, by simp only; linarith, fun i ↦ by simp only; linarith⟩
  set μ₀ := φ ((1 : ℝ), (0 : ι → ℝ)) with hμ₀def
  set μ : ι → ℝ := fun i ↦ φ ((0 : ℝ), fun j ↦ if i = j then (1 : ℝ) else 0) with hμdef
  set q₀ : ℝ × (ι → ℝ) := (f₀ z - p + 1, fun i ↦ g i z + 1)
  have hmem : ∀ q : ℝ × (ι → ℝ), 0 ≤ q.1 → (∀ i, 0 ≤ q.2 i) → q₀ + q ∈ S := by
    intro q hq1 hq2
    refine ⟨z, hzC, ?_, fun i ↦ ?_⟩
    · simp only [Prod.fst_add, q₀]
      linarith
    · simp only [Prod.snd_add, Pi.add_apply, q₀]
      linarith [hq2 i]
  have hμ₀le : μ₀ ≤ 0 := by
    refine nonpos_of_forall_add_mul_neg (a := φ q₀) fun T hT ↦ ?_
    have := hφ _ (hmem (T • ((1 : ℝ), (0 : ι → ℝ))) (by simpa using hT) (by simp))
    rw [map_add, map_smul, smul_eq_mul] at this
    exact this
  have hμle : ∀ k, μ k ≤ 0 := by
    intro k
    refine nonpos_of_forall_add_mul_neg (a := φ q₀) fun T hT ↦ ?_
    have := hφ _ (hmem (T • ((0 : ℝ), fun j ↦ if k = j then (1 : ℝ) else 0)) (by simp)
      (fun i ↦ by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [hT]))
    rw [map_add, map_smul, smul_eq_mul] at this
    exact this
  have hlim : ∀ y ∈ C, (f₀ y - p) * μ₀ + ∑ i, g i y * μ i ≤ 0 := by
    intro y hy
    set A := (f₀ y - p) * μ₀ + ∑ i, g i y * μ i
    set B := μ₀ + ∑ i, μ i
    have hε : ∀ ε > 0, A + ε * B < 0 := fun ε hε ↦ by
      have := hφ _ (hS1 y hy ε hε)
      rw [hφeq] at this
      have e : (f₀ y - p + ε) * μ₀ + ∑ i, (g i y + ε) * μ i = A + ε * B := by
        simp only [A, B, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        ring
      linarith
    have ht : Tendsto (fun ε : ℝ ↦ A + ε * B) (𝓝[>] 0) (𝓝 A) := by
      have : Continuous (fun ε : ℝ ↦ A + ε * B) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε' ↦ (hε ε hε').le)
  have hμ₀ : μ₀ < 0 := by
    rcases hμ₀le.lt_or_eq with h | h
    · exact h
    have hz' := hlim z hzC
    rw [h, mul_zero, zero_add] at hz'
    have hterm : ∀ i, 0 ≤ g i z * μ i := fun i ↦ mul_nonneg_of_nonpos_of_nonpos (hzg i).le (hμle i)
    have hs : ∑ i, g i z * μ i = 0 := le_antisymm hz' (Finset.sum_nonneg fun i _ ↦ hterm i)
    have hzero : ∀ i, μ i = 0 := fun i ↦
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i).1 hs i
        (Finset.mem_univ i))).resolve_left (hzg i).ne
    have := hφ _ (hS1 z hzC 1 one_pos)
    have e : ∑ i, (g i z + 1) * μ i = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [show μ i = 0 from hzero i, mul_zero]
    rw [hφeq, h, e, mul_zero, add_zero] at this
    exact absurd this (lt_irrefl _)
  refine ⟨fun i ↦ μ i / μ₀, fun i ↦ div_nonneg_of_nonpos (hμle i) hμ₀.le, fun y hy ↦ ?_⟩
  have h := hlim y hy
  have e : ∑ i, μ i / μ₀ * g i y = (∑ i, g i y * μ i) / μ₀ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  have : -(f₀ y - p) ≤ (∑ i, g i y * μ i) / μ₀ := by
    rw [le_div_iff_of_neg hμ₀]
    linarith
  linarith


/-- **Lagrange multipliers at a minimizer**: under Slater's condition, a minimizer `x` of `f₀` on
`{y ∈ C | ∀ i, g i y ≤ 0}` has multipliers `μ ≥ 0` with `f₀ x ≤ f₀ y + ∑ μ i g i y` for all
`y ∈ C` and complementary slackness `μ i g i x = 0`. -/
theorem exists_lagrangeMultipliers {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E}
    (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0)
    {x : E} (hxC : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y ∈ C | ∀ i, g i y ≤ 0} x) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      ∀ y ∈ C, f₀ x ≤ f₀ y + ∑ i, μ i * g i y := by
  obtain ⟨μ, hμ, key⟩ := exists_lagrangeMultipliers_of_le hf₀ hg hslater
    (fun y hy hgy ↦ hx ⟨hy, hgy⟩)
  refine ⟨μ, hμ, ?_, key⟩
  have hterm : ∀ i, μ i * g i x ≤ 0 := fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgx i)
  have hs : ∑ i, μ i * g i x = 0 :=
    le_antisymm (Finset.sum_nonpos fun i _ ↦ hterm i) (by linarith [key x hxC])
  exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hterm i).1 hs i (Finset.mem_univ i)

/-- **Zero duality gap with dual attainment** for inequality constraints under Slater's condition
[BV, Chapter 5]: if `f₀` is bounded below on the feasible set `{y ∈ C | ∀ i, g i y ≤ 0}`, there
are `μ ≥ 0` with `⨅ y ∈ C, f₀ y + ∑ μ i g i y = ⨅ feasible f₀` (in `EReal`). No primal minimizer
is needed; by weak duality, `μ` solves the dual problem. -/
theorem exists_dual_eq_primal {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E}
    (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0)
    (hbdd : BddBelow (f₀ '' {y ∈ C | ∀ i, g i y ≤ 0})) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧
      ⨅ y ∈ C, ((f₀ y + ∑ i, μ i * g i y : ℝ) : EReal) =
        ⨅ y ∈ {y ∈ C | ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) := by
  obtain ⟨z, hzC, hzg⟩ := hslater
  set p := sInf (f₀ '' {y ∈ C | ∀ i, g i y ≤ 0})
  have hne : (f₀ '' {y ∈ C | ∀ i, g i y ≤ 0}).Nonempty := ⟨_, z, ⟨hzC, fun i ↦ (hzg i).le⟩, rfl⟩
  have hp : ∀ y ∈ C, (∀ i, g i y ≤ 0) → p ≤ f₀ y := fun y hy hgy ↦
    csInf_le hbdd ⟨y, ⟨hy, hgy⟩, rfl⟩
  obtain ⟨μ, hμ, key⟩ := exists_lagrangeMultipliers_of_le hf₀ hg ⟨z, hzC, hzg⟩ hp
  refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
  · -- weak duality
    refine le_iInf₂ fun y hy ↦ (iInf₂_le y hy.1).trans ?_
    have : ∑ i, μ i * g i y ≤ 0 := Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hμ i) (hy.2 i)
    exact_mod_cast (by linarith : f₀ y + ∑ i, μ i * g i y ≤ f₀ y)
  · -- strong duality: both sides are `≥ p`, and the primal infimum is `p`
    have hP : ⨅ y ∈ {y ∈ C | ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) = (p : EReal) := by
      refine le_antisymm ?_ (le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.2 (hp y hy.1 hy.2))
      refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
      obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := exists_lt_of_csInf_lt hne (EReal.coe_lt_coe_iff.1 hr)
      exact (iInf₂_le y hy).trans (EReal.coe_le_coe_iff.2 hy'.le)
    rw [hP]
    exact le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.2 (key y hy)


end Multipliers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι] {f₀ : H → ℝ} {g : ι → H → ℝ}

/-- The **Lagrangian** `L(y, μ, ν) = f₀ y + ∑ μ i g i y + ⟪A y - b, ν⟫` of the convex program. -/
noncomputable def lagrangian (f₀ : H → ℝ) (g : ι → H → ℝ) (A : H →L[ℝ] K) (b : K) (μ : ι → ℝ)
    (ν : K) (y : H) : ℝ :=
  f₀ y + ∑ i, μ i * g i y + ⟪A y - b, ν⟫_ℝ

omit [CompleteSpace H] [CompleteSpace K] in
/-- **Weak Lagrangian duality**: for `μ ≥ 0`, the Lagrangian is at most `f₀` on the feasible
set. -/
theorem lagrangian_le (f₀ : H → ℝ) (g : ι → H → ℝ) (A : H →L[ℝ] K) (b : K) (μ : ι → ℝ) (ν : K)
    (hμ : ∀ i, 0 ≤ μ i) {y : H} (hAy : A y = b) (hgy : ∀ i, g i y ≤ 0) :
    lagrangian f₀ g A b μ ν y ≤ f₀ y := by
  rw [lagrangian, hAy, sub_self, inner_zero_left, add_zero]
  have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgy i)
  linarith

omit [CompleteSpace H] [CompleteSpace K] in
/-- With complementary slackness at a feasible point, the Lagrangian equals `f₀` there. -/
theorem lagrangian_eq_of_complementary (A : H →L[ℝ] K) (b : K) (μ : ι → ℝ) (ν : K) {x : H}
    (hAx : A x = b) (hcs : ∀ i, μ i * g i x = 0) : lagrangian f₀ g A b μ ν x = f₀ x := by
  simp [lagrangian, hcs, hAx]

/-- Stationarity `u₀ + ∑ μ i • u i + A† ν = 0` with `μ ≥ 0` and subgradients `u₀ ∈ ∂f₀ x`,
`u i ∈ ∂(g i) x` makes `x` a minimizer of the Lagrangian over all of `H`, for any functions. -/
theorem isMinOn_lagrangian_of_stationary (A : H →L[ℝ] K) (b : K) {x : H} (μ : ι → ℝ) (ν : K)
    (u₀ : H) (u : ι → H) (hμ : ∀ i, 0 ≤ μ i)
    (hu₀ : u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x)
    (hu : ∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x)
    (hstat : u₀ + ∑ i, μ i • u i + (A†) ν = 0) :
    IsMinOn (lagrangian f₀ g A b μ ν) univ x := by
  intro y _
  rw [mem_subdifferential, hasSubgradientAt_coe_iff] at hu₀
  have h0 := congrArg (fun v ↦ ⟪y - x, v⟫_ℝ) hstat
  simp only [inner_add_right, inner_sum, real_inner_smul_right, inner_zero_right,
    ContinuousLinearMap.adjoint_inner_right, map_sub] at h0
  have h1 : ∑ i, μ i * (g i x + ⟪y - x, u i⟫_ℝ) ≤ ∑ i, μ i * g i y :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (hasSubgradientAt_coe_iff.1 (hu i) y) (hμ i)
  simp only [mul_add, Finset.sum_add_distrib] at h1
  have h2 : ⟪A y - b, ν⟫_ℝ - ⟪A x - b, ν⟫_ℝ = ⟪A y - A x, ν⟫_ℝ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  show lagrangian f₀ g A b μ ν x ≤ lagrangian f₀ g A b μ ν y
  simp only [lagrangian]
  linarith [hu₀ y]

/-- **KKT conditions are sufficient** [BV, Chapter 5], for any functions: if `A x = b` and there
are `μ ≥ 0`, `ν` and subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` with `u₀ + ∑ μ i • u i + A† ν = 0`
and `μ i g i x = 0`, then `f₀ x ≤ f₀ y` for every feasible `y`. (`IsMinOn` does not say that `x`
is feasible; with `g i x ≤ 0` it is a minimizer.) -/
theorem isMinOn_of_kkt (A : H →L[ℝ] K) (b : K) {x : H} (hAx : A x = b) (μ : ι → ℝ) (ν : K)
    (u₀ : H) (u : ι → H) (hμ : ∀ i, 0 ≤ μ i) (hcs : ∀ i, μ i * g i x = 0)
    (hu₀ : u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x)
    (hu : ∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x)
    (hstat : u₀ + ∑ i, μ i • u i + (A†) ν = 0) :
    IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x := by
  rintro y ⟨hAy, hgy⟩
  have h : lagrangian f₀ g A b μ ν x ≤ lagrangian f₀ g A b μ ν y :=
    isMinOn_lagrangian_of_stationary A b μ ν u₀ u hμ hu₀ hu hstat (mem_univ y)
  rw [lagrangian_eq_of_complementary A b μ ν hAx hcs] at h
  exact h.trans (lagrangian_le f₀ g A b μ ν hμ hAy hgy)

/-- **KKT conditions with an abstract convex constraint set** `C`, necessary under Slater's
condition (a point of `C` with `g i < 0`; no interior point of `C` is needed): there are `μ ≥ 0`,
subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` and a normal vector `w ∈ N_C x` with
`u₀ + ∑ μ i • u i + w = 0` and `μ i g i x = 0` [BC, Chapter 27]. -/
theorem exists_kkt_of_isMinOn_of_convex {C : Set H} (hC : Convex ℝ C)
    (hf₀ : ConvexOn ℝ univ f₀) (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hgc : ∀ i, Continuous (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0) {x : H} (hxC : x ∈ C)
    (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y ∈ C | ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (u₀ : H) (u : ι → H) (w : H), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧ w ∈ normalCone C x ∧
      u₀ + ∑ i, μ i • u i + w = 0 := by
  classical
  obtain ⟨μ, hμ, hcs, hL⟩ := exists_lagrangeMultipliers (C := C) (hf₀.subset (subset_univ _) hC)
    (fun i ↦ (hg i).subset (subset_univ _) hC) hslater hxC hgx hx
  set L : H → ℝ := fun y ↦ f₀ y + ∑ i, μ i * g i y
  have hgμ : ∀ i, ConvexOn ℝ univ (fun y ↦ μ i * g i y) := fun i ↦ by
    simpa [smul_eq_mul] using (hg i).smul (hμ i)
  have hLconv : ConvexOn ℝ univ L := by
    have : L = f₀ + ∑ i, fun y ↦ μ i * g i y := by
      funext y
      simp [L, Finset.sum_apply]
    rw [this]
    exact hf₀.add (Finset.sum_induction _ (ConvexOn ℝ univ) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      (convexOn_const 0 convex_univ) fun i _ ↦ hgμ i)
  have hLc : Continuous L := hf₀c.add (continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (hgc i))
  have hLmin : IsMinOn L C x := fun y hy ↦ by
    change L x ≤ L y
    rw [show L x = f₀ x by simp [L, hcs]]
    exact hL y hy
  obtain ⟨w, hw, hwN⟩ :=
    (isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone hLconv hLc hC hxC).1 hLmin
  have hfun : (fun y ↦ (L y : EReal)) =
      (fun y ↦ (f₀ y : EReal)) + ∑ i, fun y ↦ ((μ i * g i y : ℝ) : EReal) := by
    funext y
    simp [L, EReal.coe_finsetSum, Finset.sum_apply]
  rw [hfun, subdifferential_add_sum (g := fun y ↦ (f₀ y : EReal))
    (f := fun i y ↦ ((μ i * g i y : ℝ) : EReal)) (s := Finset.univ) (convexFun_coe_iff.2 hf₀)
    (fun i _ ↦ convexFun_coe_iff.2 (hgμ i))
    (x₀ := x) (by simp) (fun i _ ↦ by rw [mem_effectiveDomain]; exact EReal.coe_lt_top _)
    (fun i _ ↦ (continuous_coe_real_ereal.comp (continuous_const.mul (hgc i))).continuousAt) x]
    at hw
  obtain ⟨u₀, hu₀, v, hv, rfl⟩ := hw
  obtain ⟨v', hv', rfl⟩ := (Set.mem_finsetSum _ _ _).1 hv
  have hsplit : ∀ i, ∃ ui ∈ subdifferential (fun y ↦ (g i y : EReal)) x, v' i = μ i • ui := by
    intro i
    have hvi := hv' (Finset.mem_univ i)
    rcases (hμ i).eq_or_lt with h | h
    · have h0 : (fun y ↦ ((μ i * g i y : ℝ) : EReal)) = 0 := by
        funext y
        simp [← h]
      rw [h0, subdifferential_zero, mem_singleton_iff] at hvi
      obtain ⟨ui, hui⟩ := nonempty_subdifferential_of_continuous (hg i) (hgc i) x
      exact ⟨ui, hui, by rw [hvi, ← h, zero_smul]⟩
    · have e : (fun y ↦ ((μ i * g i y : ℝ) : EReal)) = fun y ↦ (μ i : EReal) * (g i y : EReal) := by
        funext y
        rw [EReal.coe_mul]
      rw [e, mem_subdifferential_const_mul_iff h] at hvi
      exact ⟨_, hvi, (smul_inv_smul₀ h.ne' _).symm⟩
  choose u hu hvu using hsplit
  refine ⟨μ, u₀, u, _, hμ, hcs, hu₀, hu, hwN, ?_⟩
  rw [Finset.sum_congr rfl fun i _ ↦ (hvu i).symm]
  exact add_neg_cancel _

/-- **KKT conditions are necessary** under Slater's condition [BV, Chapter 5]: if `x` minimizes the
convex continuous `f₀` subject to `g i ≤ 0` (convex continuous) and `A y = b`, and some `z` has
`A z = b` and `g i z < 0` for all `i`, then there are `μ ≥ 0`, `ν` and subgradients
`u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` with `u₀ + ∑ μ i • u i + A† ν = 0` and `μ i g i x = 0`. -/
theorem exists_kkt_of_isMinOn [FiniteDimensional ℝ K] (hf₀ : ConvexOn ℝ univ f₀)
    (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b)
    (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K) (u₀ : H) (u : ι → H), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧
      u₀ + ∑ i, μ i • u i + (A†) ν = 0 := by
  obtain ⟨μ, u₀, u, w, hμ, hcs, hu₀, hu, hw, h⟩ := exists_kkt_of_isMinOn_of_convex
    (C := A ⁻¹' {b}) ((convex_singleton b).linear_preimage (A : H →ₗ[ℝ] K)) hf₀ hf₀c hg hgc
    hslater hAx hgx hx
  rw [normalCone_preimage_singleton_eq_range A hAx] at hw
  obtain ⟨ν, rfl⟩ := hw
  exact ⟨μ, ν, u₀, u, hμ, hcs, hu₀, hu, h⟩

/-- KKT conditions in finite dimension, where convex functions are continuous. -/
theorem exists_kkt_of_isMinOn_of_finiteDimensional [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ K] (hf₀ : ConvexOn ℝ univ f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b)
    (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K) (u₀ : H) (u : ι → H), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧
      u₀ + ∑ i, μ i • u i + (A†) ν = 0 :=
  exists_kkt_of_isMinOn hf₀ (continuousOn_univ.mp (hf₀.continuousOn isOpen_univ)) hg
    (fun i ↦ continuousOn_univ.mp ((hg i).continuousOn isOpen_univ)) A b hslater hAx hgx hx

/-- Under Slater's condition, a feasible `x` is a minimizer iff the KKT conditions hold. -/
theorem isMinOn_iff_exists_kkt [FiniteDimensional ℝ K] (hf₀ : ConvexOn ℝ univ f₀)
    (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b)
    (hgx : ∀ i, g i x ≤ 0) :
    IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x ↔
    ∃ (μ : ι → ℝ) (ν : K) (u₀ : H) (u : ι → H), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x ∧
      (∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x) ∧
      u₀ + ∑ i, μ i • u i + (A†) ν = 0 :=
  ⟨exists_kkt_of_isMinOn hf₀ hf₀c hg hgc A b hslater hAx hgx,
    fun ⟨μ, ν, u₀, u, hμ, hcs, hu₀, hu, h⟩ ↦ isMinOn_of_kkt A b hAx μ ν u₀ u hμ hcs hu₀ hu h⟩

/-- **KKT conditions with gradients**: for differentiable `f₀` and `g i`,
`∇f₀ x + ∑ μ i • ∇(g i) x + A† ν = 0`. -/
theorem exists_kkt_of_isMinOn_of_hasGradientAt [FiniteDimensional ℝ K]
    (hf₀ : ConvexOn ℝ univ f₀) (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hgc : ∀ i, Continuous (g i)) (A : H →L[ℝ] K) (b : K)
    (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) {d₀ : H} {d : ι → H}
    (hd₀ : HasGradientAt f₀ d₀ x) (hd : ∀ i, HasGradientAt (g i) (d i) x) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      d₀ + ∑ i, μ i • d i + (A†) ν = 0 := by
  obtain ⟨μ, ν, u₀, u, hμ, hcs, hu₀, hu, h⟩ :=
    exists_kkt_of_isMinOn hf₀ hf₀c hg hgc A b hslater hAx hgx hx
  obtain rfl := HasSubgradientAt.eq_of_hasGradientAt hu₀ hd₀
  obtain rfl : u = d := funext fun i ↦ HasSubgradientAt.eq_of_hasGradientAt (hu i) (hd i)
  exact ⟨μ, ν, hμ, hcs, h⟩

/-- **Strong Lagrangian duality at a minimizer** under Slater's condition: there are `μ ≥ 0` and
`ν` with complementary slackness such that `x` minimizes the Lagrangian over all of `H`; so the
dual function `inf_y L(y, μ, ν)` equals `f₀ x` (zero gap, dual attainment). -/
theorem exists_isMinOn_lagrangian_of_isMinOn [FiniteDimensional ℝ K] (hf₀ : ConvexOn ℝ univ f₀)
    (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b)
    (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      IsMinOn (lagrangian f₀ g A b μ ν) univ x := by
  obtain ⟨μ, ν, u₀, u, hμ, hcs, hu₀, hu, hstat⟩ :=
    exists_kkt_of_isMinOn hf₀ hf₀c hg hgc A b hslater hAx hgx hx
  exact ⟨μ, ν, hμ, hcs, isMinOn_lagrangian_of_stationary A b μ ν u₀ u hμ hu₀ hu hstat⟩

/-- **Strong Lagrangian duality with dual attainment** under Slater's condition [BV, Chapter 5],
without a primal minimizer: if `p` is a lower bound of `f₀` on the feasible set, there are `μ ≥ 0`
and `ν` with `p ≤ L(y, μ, ν)` for every `y`, so the dual function at `(μ, ν)` is at least `p`; with
`p` the primal value and weak duality (`lagrangian_le`), `(μ, ν)` solves the dual problem and the
duality gap is zero. The multiplier `ν` comes from the sandwich theorem for `ι_{A y = b}` and the
Lagrangian of the inequality constraints. -/
theorem exists_le_lagrangian_of_le [FiniteDimensional ℝ K] (hf₀ : ConvexOn ℝ univ f₀)
    (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {p : ℝ}
    (hp : ∀ y, A y = b → (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧ ∀ y, p ≤ lagrangian f₀ g A b μ ν y := by
  classical
  obtain ⟨z, hAz, hgz⟩ := hslater
  set C : Set H := A ⁻¹' {b}
  have hC : Convex ℝ C := (convex_singleton b).linear_preimage (A : H →ₗ[ℝ] K)
  have hzC : z ∈ C := hAz
  obtain ⟨μ, hμ, hL⟩ := exists_lagrangeMultipliers_of_le (C := C) (hf₀.subset (subset_univ _) hC)
    (fun i ↦ (hg i).subset (subset_univ _) hC) ⟨z, hzC, hgz⟩ fun y hy hgy ↦ hp y hy hgy
  -- the Lagrangian of the inequality constraints
  set L₀ : H → ℝ := fun y ↦ f₀ y + ∑ i, μ i * g i y
  have hL₀conv : ConvexOn ℝ univ L₀ := by
    have : L₀ = f₀ + ∑ i, fun y ↦ μ i * g i y := by
      funext y
      simp [L₀, Finset.sum_apply]
    rw [this]
    exact hf₀.add (Finset.sum_induction _ (ConvexOn ℝ univ) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      (convexOn_const 0 convex_univ) fun i _ ↦ by simpa [smul_eq_mul] using (hg i).smul (hμ i))
  have hL₀c : Continuous L₀ := hf₀c.add (continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (hgc i))
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt
    (continuous_coe_real_ereal.comp hL₀c).continuousAt.upperSemicontinuousAt
    (show z ∈ effectiveDomain fun y ↦ (L₀ y : EReal) from EReal.coe_lt_top _)
  -- sandwich `ι_C ≥ p - L₀`
  have hc : ∀ y, (p : EReal) ≤ convexIndicator C y +
      (fun y ↦ (L₀ y : EReal)) (ContinuousLinearMap.id ℝ H y) := by
    intro y
    by_cases hy : y ∈ C
    · rw [convexIndicator_of_mem hy, zero_add]
      exact EReal.coe_le_coe_iff.2 (hL y hy)
    · rw [convexIndicator_of_notMem hy, EReal.top_add_coe]
      exact le_top
  obtain ⟨w, β, hw1, hw2⟩ := exists_affine_sandwich (convexFun_convexIndicator_iff.2 hC)
    (convexFun_coe_iff.2 hL₀conv) (ContinuousLinearMap.id ℝ H) (x₀ := z)
    (by rw [effectiveDomain_convexIndicator]; exact hzC) (M := M) (by simpa using hM) hc
  simp only [ContinuousLinearMap.id_apply] at hw2
  have hwC : ∀ y ∈ C, p - β - ⟪y, w⟫_ℝ ≤ 0 := fun y hy ↦ by
    have := hw2 y
    rw [convexIndicator_of_mem hy] at this
    exact_mod_cast this
  -- `w` is orthogonal to `ker A`, so `w = A† ν'`
  have hker : ∀ k, A k = 0 → ⟪k, w⟫_ℝ = 0 := by
    intro k hk
    have h : ∀ t : ℝ, p - β - (⟪z, w⟫_ℝ + t * ⟪k, w⟫_ℝ) ≤ 0 := fun t ↦ by
      have := hwC (z + t • k) (by simp [C, hAz, hk])
      rwa [inner_add_left, real_inner_smul_left] at this
    by_contra hne
    have := h ((p - β - ⟪z, w⟫_ℝ - 1) / ⟪k, w⟫_ℝ)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  have hwN : w ∈ normalCone C z := by
    rw [normalCone_preimage_singleton A hAz]
    exact (Submodule.mem_orthogonal _ _).2 fun k hk ↦ hker k hk
  rw [normalCone_preimage_singleton_eq_range A hAz] at hwN
  obtain ⟨ν', hν'⟩ := hwN
  refine ⟨μ, -ν', hμ, fun y ↦ ?_⟩
  have h1 := EReal.coe_le_coe_iff.1 (hw1 y)
  have h2 := hwC z hzC
  rw [← hν', ContinuousLinearMap.adjoint_inner_right] at h1 h2
  rw [hAz] at h2
  simp only [lagrangian, inner_neg_right, inner_sub_left]
  simp only [L₀] at h1
  linarith

/-- Strong Lagrangian duality in finite dimension, without continuity hypotheses. -/
theorem exists_le_lagrangian_of_le_of_finiteDimensional [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ K] (hf₀ : ConvexOn ℝ univ f₀) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {p : ℝ}
    (hp : ∀ y, A y = b → (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧ ∀ y, p ≤ lagrangian f₀ g A b μ ν y :=
  exists_le_lagrangian_of_le hf₀ (continuousOn_univ.mp (hf₀.continuousOn isOpen_univ)) hg
    (fun i ↦ continuousOn_univ.mp ((hg i).continuousOn isOpen_univ)) A b hslater hp

/-- **Zero duality gap with dual attainment** for the full program under Slater's condition
[BV, Chapter 5], in `EReal`: some `μ ≥ 0`, `ν` have
`inf_y L(y, μ, ν) = inf {f₀ y | A y = b, g y ≤ 0}`. No primal minimizer and no lower bound are
needed; if the primal value is `⊥`, weak duality gives `⊥`. -/
theorem exists_iInf_lagrangian_eq [FiniteDimensional ℝ K] (hf₀ : ConvexOn ℝ univ f₀)
    (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧
      ⨅ y, ((lagrangian f₀ g A b μ ν y : ℝ) : EReal) =
        ⨅ y ∈ {y | A y = b ∧ ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) := by
  set P := ⨅ y ∈ {y | A y = b ∧ ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal)
  have weak : ∀ μ ν, (∀ i, 0 ≤ μ i) → ⨅ y, ((lagrangian f₀ g A b μ ν y : ℝ) : EReal) ≤ P :=
    fun μ ν hμ ↦ le_iInf₂ fun y hy ↦ (iInf_le _ y).trans
      (EReal.coe_le_coe_iff.2 (lagrangian_le f₀ g A b μ ν hμ hy.1 hy.2))
  rcases eq_bot_or_bot_lt P with hP | hP
  · exact ⟨0, 0, fun _ ↦ le_rfl, hP ▸ le_bot_iff.1 (hP ▸ weak 0 0 fun _ ↦ le_rfl)⟩
  obtain ⟨z, hAz, hgz⟩ := hslater
  have htop : P < ⊤ := (iInf₂_le z ⟨hAz, fun i ↦ (hgz i).le⟩).trans_lt (EReal.coe_lt_top _)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, P = p := ⟨_, (EReal.coe_toReal htop.ne hP.ne').symm⟩
  obtain ⟨μ, ν, hμ, hL⟩ := exists_le_lagrangian_of_le hf₀ hf₀c hg hgc A b ⟨z, hAz, hgz⟩
    (p := p) fun y hAy hgy ↦ EReal.coe_le_coe_iff.1 (hp ▸ iInf₂_le y ⟨hAy, hgy⟩)
  exact ⟨μ, ν, hμ, le_antisymm (weak μ ν hμ)
    (hp ▸ le_iInf fun y ↦ EReal.coe_le_coe_iff.2 (hL y))⟩

/-- **Saddle point of the Lagrangian** under Slater's condition: at a minimizer `x` there are
multipliers `(μ, ν)` with `μ ≥ 0` such that `(x, (μ, ν))` is a saddle point of the Lagrangian on
`H × {μ ≥ 0}` (Mathlib's `IsSaddlePointOn`). -/
theorem isSaddlePointOn_lagrangian [FiniteDimensional ℝ K] (hf₀ : ConvexOn ℝ univ f₀)
    (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b)
    (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧
      IsSaddlePointOn univ {q : (ι → ℝ) × K | ∀ i, 0 ≤ q.1 i}
        (fun y q ↦ lagrangian f₀ g A b q.1 q.2 y) x (μ, ν) := by
  obtain ⟨μ, ν, hμ, hcs, hmin⟩ :=
    exists_isMinOn_lagrangian_of_isMinOn hf₀ hf₀c hg hgc A b hslater hAx hgx hx
  refine ⟨μ, ν, hμ, fun y _ q hq ↦ ?_⟩
  exact (lagrangian_le f₀ g A b q.1 q.2 hq hAx hgx).trans
    ((lagrangian_eq_of_complementary A b μ ν hAx hcs).symm.le.trans (hmin (mem_univ y)))

/-- **KKT conditions on `ℝⁿ`** in the form of [BV, Chapter 5]: for convex differentiable `f₀`,
`f i` and a matrix `A` with a Slater point, a minimizer `x` of `f₀` subject to `f i ≤ 0` and
`A x = b` has `l ≥ 0` and `ν` with `∇f₀ x + ∑ l i ∇f i x + Aᵀ ν = 0` and `l i f i x = 0`. -/
theorem exists_kkt_euclidean {n m p : ℕ} {f₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hf₀ : ConvexOn ℝ univ f₀) (hf : ∀ i, ConvexOn ℝ univ (f i))
    (hslater : ∃ z, A.toEuclideanLin z = b ∧ ∀ i, f i z < 0) {x : EuclideanSpace ℝ (Fin n)}
    (hAx : A.toEuclideanLin x = b) (hfx : ∀ i, f i x ≤ 0)
    (hx : IsMinOn f₀ {y | A.toEuclideanLin y = b ∧ ∀ i, f i y ≤ 0} x)
    (hd₀ : DifferentiableAt ℝ f₀ x) (hd : ∀ i, DifferentiableAt ℝ (f i) x) :
    ∃ (l : Fin m → ℝ) (ν : EuclideanSpace ℝ (Fin p)), (∀ i, 0 ≤ l i) ∧ (∀ i, l i * f i x = 0) ∧
      gradient f₀ x + ∑ i, l i • gradient (f i) x + A.transpose.toEuclideanLin ν = 0 := by
  have hc : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ}, ConvexOn ℝ univ φ → Continuous φ :=
    fun h ↦ continuousOn_univ.mp (h.continuousOn isOpen_univ)
  obtain ⟨l, ν, hl, hcs, h⟩ := exists_kkt_of_isMinOn_of_hasGradientAt hf₀ (hc hf₀) hf
    (fun i ↦ hc (hf i)) (LinearMap.toContinuousLinearMap A.toEuclideanLin) b hslater hAx hfx hx
    hd₀.hasGradientAt (fun i ↦ (hd i).hasGradientAt)
  refine ⟨l, ν, hl, hcs, ?_⟩
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_eq_toCLM_adjoint]
  exact h

end ConvexAnalysis
