/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.FiniteSum

/-!
# Lagrange multipliers and the KKT conditions

We consider the convex program

  minimize `f₀ x` subject to `g i x ≤ 0` for `i : ι` (finitely many) and `A x = b`,

with convex continuous `f₀, g i : H → ℝ` on a Hilbert space `H`, a bounded linear map
`A : H → K` into a finite-dimensional space `K`, and `b : K`.

## Main results

* `ConvexAnalysis.exists_lagrangeMultipliers`: under Slater's condition (a point `z` of a convex
  set `C` with `g i z < 0` for all `i`), a minimizer `x` of `f₀` on `{y ∈ C | g y ≤ 0}` has
  multipliers `μ ≥ 0` with `f₀ x ≤ f₀ y + ∑ μ i g i y` for every `y ∈ C` and `μ i g i x = 0`.
  No topology and no continuity are needed.
* `ConvexAnalysis.exists_kkt_of_isMinOn`: **KKT conditions are necessary** under Slater's
  condition: there are `μ ≥ 0`, `ν : K` and subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` with
  `u₀ + ∑ μ i • u i + A† ν = 0` and `μ i g i x = 0`.
* `ConvexAnalysis.isMinOn_of_kkt`: **KKT conditions are sufficient**, for any functions; no
  convexity is needed beyond the subgradient inequalities.
* `ConvexAnalysis.exists_isMinOn_lagrangian_of_isMinOn`: **strong Lagrangian duality** with dual
  attainment under Slater's condition: `x` minimizes the Lagrangian
  `y ↦ f₀ y + ∑ μ i g i y + ⟪ν, A y - b⟫` over all of `H`, with value `f₀ x`; and
  `ConvexAnalysis.lagrangian_le`: weak duality.

## Implementation notes

The multipliers come from separating `0` from the open convex set
`{(t, s) ∈ ℝ × ℝ^ι | ∃ y ∈ C, f₀ y - f₀ x < t, g y < s}` in finite dimension; Slater's condition
makes the multiplier of `f₀` positive. The KKT conditions then follow from the optimality
condition for the Lagrangian on the affine set `{A y = b}`, whose normal cone is the range of
`A†`, and from the sum rule for the continuous summands of the Lagrangian.

## References

* [BV] S. Boyd, L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  Chapter 5.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Section 28.
-/

public section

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

/-- **Lagrange multipliers under Slater's condition** [R, Section 28], [BV, Chapter 5]: if `x`
minimizes the convex `f₀` on `{y ∈ C | ∀ i, g i y ≤ 0}` for convex `g i` and a convex set `C`
that contains a point `z` with `g i z < 0` for all `i`, then there are `μ ≥ 0` with
`f₀ x ≤ f₀ y + ∑ μ i g i y` for all `y ∈ C`, and `μ i g i x = 0`. -/
theorem exists_lagrangeMultipliers {f₀ : E → ℝ} {g : ι → E → ℝ} {C : Set E}
    (hf₀ : ConvexOn ℝ C f₀) (hg : ∀ i, ConvexOn ℝ C (g i)) (hslater : ∃ z ∈ C, ∀ i, g i z < 0)
    {x : E} (hxC : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hx : ∀ y ∈ C, (∀ i, g i y ≤ 0) → f₀ x ≤ f₀ y) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i x = 0) ∧
      ∀ y ∈ C, f₀ x ≤ f₀ y + ∑ i, μ i * g i y := by
  classical
  set S : Set (ℝ × (ι → ℝ)) := {p | ∃ y ∈ C, f₀ y - f₀ x < p.1 ∧ ∀ i, g i y < p.2 i} with hSdef
  have hSopen : IsOpen S := by
    have : S = ⋃ y ∈ C, Ioi (f₀ y - f₀ x) ×ˢ Set.pi univ (fun i ↦ Ioi (g i y)) := by
      ext p
      simp only [S, Set.mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi, Set.mem_univ_pi, exists_prop]
    rw [this]
    exact isOpen_biUnion fun y _ ↦
      isOpen_Ioi.prod (isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioi)
  have hSconv : Convex ℝ S := by
    rintro p ⟨y, hy, hy0, hyi⟩ q ⟨z, hz, hz0, hzi⟩ a b ha hb hab
    have hmix : ∀ r s t u : ℝ, r < t → s < u → a * r + b * s < a * t + b * u := by
      intro r s t u hrt hsu
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab
        subst hab
        simpa using hsu
      · have := mul_lt_mul_of_pos_left hrt ha'
        have := mul_le_mul_of_nonneg_left hsu.le hb
        linarith
    refine ⟨a • y + b • z, hf₀.1 hy hz ha hb hab, ?_, fun i ↦ ?_⟩
    · have hc := hf₀.2 hy hz ha hb hab
      simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hc ⊢
      have := hmix _ _ _ _ hy0 hz0
      have e : a * (f₀ y - f₀ x) + b * (f₀ z - f₀ x) = a * f₀ y + b * f₀ z - f₀ x := by
        rw [← sub_eq_iff_eq_add.2 hab.symm] at *
        ring
      linarith
    · have hc := (hg i).2 hy hz ha hb hab
      simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply] at hc ⊢
      linarith [hmix _ _ _ _ (hyi i) (hzi i)]
  have h0 : (0 : ℝ × (ι → ℝ)) ∉ S := by
    rintro ⟨y, hy, hy0, hyi⟩
    have := hx y hy fun i ↦ (hyi i).le
    simp only [Prod.fst_zero] at hy0
    linarith
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hSconv hSopen h0
  rw [map_zero] at hφ
  -- `φ` in coordinates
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
  -- points of `S`
  have hS1 : ∀ y ∈ C, ∀ ε > 0, ((f₀ y - f₀ x + ε, fun i ↦ g i y + ε) : ℝ × (ι → ℝ)) ∈ S :=
    fun y hy ε hε ↦ ⟨y, hy, by simp only; linarith, fun i ↦ by simp only; linarith⟩
  set μ₀ := φ ((1 : ℝ), (0 : ι → ℝ)) with hμ₀def
  set μ : ι → ℝ := fun i ↦ φ ((0 : ℝ), fun j ↦ if i = j then (1 : ℝ) else 0) with hμdef
  -- the multipliers are nonpositive, since `S` is unbounded above
  set s₀ : ι → ℝ := fun i ↦ g i x + 1
  have hmem : ∀ q : ℝ × (ι → ℝ), 0 ≤ q.1 → (∀ i, 0 ≤ q.2 i) → ((1 : ℝ), s₀) + q ∈ S := by
    intro q hq1 hq2
    refine ⟨x, hxC, ?_, fun i ↦ ?_⟩
    · simp only [Prod.fst_add, sub_self]
      linarith
    · simp only [Prod.snd_add, Pi.add_apply, s₀]
      linarith [hq2 i]
  have hμ₀le : μ₀ ≤ 0 := by
    refine nonpos_of_forall_add_mul_neg (a := φ ((1 : ℝ), s₀)) fun T hT ↦ ?_
    have := hφ _ (hmem (T • ((1 : ℝ), (0 : ι → ℝ))) (by simpa using hT) (by simp))
    rw [map_add, map_smul, smul_eq_mul] at this
    exact this
  have hμle : ∀ k, μ k ≤ 0 := by
    intro k
    refine nonpos_of_forall_add_mul_neg (a := φ ((1 : ℝ), s₀)) fun T hT ↦ ?_
    have := hφ _ (hmem (T • ((0 : ℝ), fun j ↦ if k = j then (1 : ℝ) else 0)) (by simp)
      (fun i ↦ by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [hT]))
    rw [map_add, map_smul, smul_eq_mul] at this
    exact this
  -- letting `ε → 0`
  have hlim : ∀ y ∈ C, (f₀ y - f₀ x) * μ₀ + ∑ i, g i y * μ i ≤ 0 := by
    intro y hy
    set A := (f₀ y - f₀ x) * μ₀ + ∑ i, g i y * μ i
    set B := μ₀ + ∑ i, μ i
    have hε : ∀ ε > 0, A + ε * B < 0 := fun ε hε ↦ by
      have := hφ _ (hS1 y hy ε hε)
      rw [hφeq] at this
      have e : (f₀ y - f₀ x + ε) * μ₀ + ∑ i, (g i y + ε) * μ i = A + ε * B := by
        simp only [A, B, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        ring
      linarith
    have ht : Tendsto (fun ε : ℝ ↦ A + ε * B) (𝓝[>] 0) (𝓝 A) := by
      have : Continuous (fun ε : ℝ ↦ A + ε * B) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε' ↦ (hε ε hε').le)
  -- Slater's condition makes `μ₀ < 0`
  have hμ₀ : μ₀ < 0 := by
    rcases hμ₀le.lt_or_eq with h | h
    · exact h
    obtain ⟨z, hz, hzg⟩ := hslater
    have hz' := hlim z hz
    rw [h, mul_zero, zero_add] at hz'
    have hterm : ∀ i, 0 ≤ g i z * μ i := fun i ↦ mul_nonneg_of_nonpos_of_nonpos (hzg i).le (hμle i)
    have hs : ∑ i, g i z * μ i = 0 := le_antisymm hz' (Finset.sum_nonneg fun i _ ↦ hterm i)
    have hzero : ∀ i, μ i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i).1 hs i (Finset.mem_univ i)
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (hzg i).ne
      · exact h'
    have := hφ _ (hS1 x hxC 1 one_pos)
    rw [hφeq] at this
    have e : ∑ i, (g i x + 1) * μ i = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [show μ i = 0 from hzero i, mul_zero]
    rw [h, e] at this
    simp at this
  -- normalize by `-μ₀`
  have key : ∀ y ∈ C, f₀ x ≤ f₀ y + ∑ i, μ i / μ₀ * g i y := by
    intro y hy
    have h := hlim y hy
    have e : ∑ i, μ i / μ₀ * g i y = (∑ i, g i y * μ i) / μ₀ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]
    have : -(f₀ y - f₀ x) ≤ (∑ i, g i y * μ i) / μ₀ := by
      rw [le_div_iff_of_neg hμ₀]
      linarith
    linarith
  have hμnn : ∀ i, 0 ≤ μ i / μ₀ := fun i ↦ div_nonneg_of_nonpos (hμle i) hμ₀.le
  refine ⟨fun i ↦ μ i / μ₀, hμnn, ?_, key⟩
  -- complementary slackness from `y = x`
  have hx' := key x hxC
  have hterm : ∀ i, μ i / μ₀ * g i x ≤ 0 := fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hμnn i) (hgx i)
  have hs : ∑ i, μ i / μ₀ * g i x = 0 :=
    le_antisymm (Finset.sum_nonpos fun i _ ↦ hterm i) (by linarith)
  exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hterm i).1 hs i (Finset.mem_univ i)

end Multipliers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι] {f₀ : H → ℝ} {g : ι → H → ℝ}

/-- **KKT conditions are sufficient** [BV, Chapter 5], for any functions: if `A x = b` and
there are `μ ≥ 0`, `ν` and subgradients `u₀ ∈ ∂f₀ x`, `u i ∈ ∂(g i) x` with
`u₀ + ∑ μ i • u i + A† ν = 0` and `μ i g i x = 0`, then `x` minimizes `f₀` on the feasible set. -/
theorem isMinOn_of_kkt (A : H →L[ℝ] K) (b : K) {x : H} (hAx : A x = b) (μ : ι → ℝ) (ν : K)
    (u₀ : H) (u : ι → H) (hμ : ∀ i, 0 ≤ μ i) (hcs : ∀ i, μ i * g i x = 0)
    (hu₀ : u₀ ∈ subdifferential (fun y ↦ (f₀ y : EReal)) x)
    (hu : ∀ i, u i ∈ subdifferential (fun y ↦ (g i y : EReal)) x)
    (hstat : u₀ + ∑ i, μ i • u i + (A†) ν = 0) :
    IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x := by
  rintro y ⟨hAy, hgy⟩
  rw [mem_subdifferential, hasSubgradientAt_coe_iff] at hu₀
  have hu' := fun i ↦ (hasSubgradientAt_coe_iff.1 (hu i)) y
  have h0 : ⟪y - x, u₀⟫_ℝ + ∑ i, μ i * ⟪y - x, u i⟫_ℝ = 0 := by
    have := congrArg (fun v ↦ ⟪y - x, v⟫_ℝ) hstat
    simp only [inner_add_right, inner_sum, real_inner_smul_right, inner_zero_right] at this
    rwa [ContinuousLinearMap.adjoint_inner_right, map_sub, hAy, hAx, sub_self, inner_zero_left,
      add_zero] at this
  -- `∑ μ i ⟪y - x, u i⟫ ≤ ∑ μ i g i y ≤ 0`
  have h1 : ∑ i, μ i * ⟪y - x, u i⟫_ℝ ≤ 0 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgy i))
    have := mul_le_mul_of_nonneg_left (hu' i) (hμ i)
    rw [mul_add, hcs i, zero_add] at this
    exact this
  have := hu₀ y
  show f₀ x ≤ f₀ y
  linarith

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
  classical
  set C : Set H := A ⁻¹' {b}
  have hC : Convex ℝ C := (convex_singleton b).linear_preimage (A : H →ₗ[ℝ] K)
  obtain ⟨z, hAz, hgz⟩ := hslater
  obtain ⟨μ, hμ, hcs, hL⟩ := exists_lagrangeMultipliers (C := C) (hf₀.subset (subset_univ _) hC)
    (fun i ↦ (hg i).subset (subset_univ _) hC) ⟨z, hAz, hgz⟩ hAx hgx
    (fun y hy hgy ↦ hx ⟨hy, hgy⟩)
  -- the Lagrangian on the affine set
  set L : H → ℝ := fun y ↦ f₀ y + ∑ i, μ i * g i y
  have hsumconv : ConvexOn ℝ univ (∑ i, fun y ↦ μ i * g i y) :=
    Finset.sum_induction _ (ConvexOn ℝ univ) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      (convexOn_const 0 convex_univ) fun i _ ↦ by simpa [smul_eq_mul] using (hg i).smul (hμ i)
  have hLconv : ConvexOn ℝ univ L := by
    have : L = f₀ + ∑ i, fun y ↦ μ i * g i y := by
      funext y
      simp [L, Finset.sum_apply]
    rw [this]
    exact hf₀.add hsumconv
  have hLc : Continuous L := hf₀c.add (continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (hgc i))
  have hLmin : IsMinOn L C x := by
    intro y hy
    have hLx : L x = f₀ x := by simp [L, hcs]
    show L x ≤ L y
    rw [hLx]
    exact hL y hy
  obtain ⟨w, hw, hwN⟩ :=
    (isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone hLconv hLc hC hAx).1 hLmin
  rw [normalCone_preimage_singleton_eq_range A hAx] at hwN
  obtain ⟨ν, hν⟩ := hwN
  -- split the subgradient of the Lagrangian by the sum rule
  have hfun : (fun y ↦ (L y : EReal)) =
      (fun y ↦ (f₀ y : EReal)) + ∑ i, fun y ↦ ((μ i * g i y : ℝ) : EReal) := by
    funext y
    simp [L, EReal.coe_finsetSum, Finset.sum_apply]
  rw [hfun, subdifferential_add_sum (g := fun y ↦ (f₀ y : EReal))
    (f := fun i y ↦ ((μ i * g i y : ℝ) : EReal)) (s := Finset.univ) (convexFun_coe_iff.2 hf₀)
    (fun i _ ↦ convexFun_coe_iff.2 (by simpa [smul_eq_mul] using (hg i).smul (hμ i)))
    (x₀ := x) (by simp) (fun i _ ↦ by rw [mem_effectiveDomain]; exact EReal.coe_lt_top _)
    (fun i _ ↦ (continuous_coe_real_ereal.comp (continuous_const.mul (hgc i))).continuousAt) x]
    at hw
  obtain ⟨u₀, hu₀, v, hv, rfl⟩ := hw
  obtain ⟨v', hv', rfl⟩ := (Set.mem_finsetSum _ _ _).1 hv
  -- each `v' i` is `μ i • u i` with `u i ∈ ∂(g i) x`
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
  refine ⟨μ, ν, u₀, u, hμ, hcs, hu₀, hu, ?_⟩
  have hsum : ∑ i, μ i • u i = ∑ i, v' i := Finset.sum_congr rfl fun i _ ↦ (hvu i).symm
  rw [hsum, hν]
  exact add_neg_cancel _

omit [CompleteSpace H] [CompleteSpace K] in
/-- The Lagrangian `y ↦ f₀ y + ∑ μ i g i y + ⟪ν, A y - b⟫` is at most `f₀` on the feasible set,
for `μ ≥ 0`: **weak Lagrangian duality**. -/
theorem lagrangian_le (A : H →L[ℝ] K) (b : K) (μ : ι → ℝ) (ν : K) (hμ : ∀ i, 0 ≤ μ i) {y : H}
    (hAy : A y = b) (hgy : ∀ i, g i y ≤ 0) :
    f₀ y + ∑ i, μ i * g i y + ⟪ν, A y - b⟫_ℝ ≤ f₀ y := by
  rw [hAy, sub_self, inner_zero_right, add_zero]
  have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgy i)
  linarith

/-- **Strong Lagrangian duality with dual attainment** under Slater's condition: a minimizer `x`
of the convex program also minimizes the Lagrangian `y ↦ f₀ y + ∑ μ i g i y + ⟪ν, A y - b⟫` over
all of `H` for suitable `μ ≥ 0` and `ν`, with the same value `f₀ x`. -/
theorem exists_isMinOn_lagrangian_of_isMinOn [FiniteDimensional ℝ K] (hf₀ : ConvexOn ℝ univ f₀)
    (hf₀c : Continuous f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (hgc : ∀ i, Continuous (g i))
    (A : H →L[ℝ] K) (b : K) (hslater : ∃ z, A z = b ∧ ∀ i, g i z < 0) {x : H} (hAx : A x = b)
    (hgx : ∀ i, g i x ≤ 0) (hx : IsMinOn f₀ {y | A y = b ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (ν : K), (∀ i, 0 ≤ μ i) ∧
      f₀ x + ∑ i, μ i * g i x + ⟪ν, A x - b⟫_ℝ = f₀ x ∧
      IsMinOn (fun y ↦ f₀ y + ∑ i, μ i * g i y + ⟪ν, A y - b⟫_ℝ) univ x := by
  obtain ⟨μ, ν, u₀, u, hμ, hcs, hu₀, hu, hstat⟩ :=
    exists_kkt_of_isMinOn hf₀ hf₀c hg hgc A b hslater hAx hgx hx
  refine ⟨μ, ν, hμ, by simp [hcs, hAx], fun y _ ↦ ?_⟩
  rw [mem_subdifferential, hasSubgradientAt_coe_iff] at hu₀
  have hu' := fun i ↦ (hasSubgradientAt_coe_iff.1 (hu i)) y
  have h0 := congrArg (fun v ↦ ⟪y - x, v⟫_ℝ) hstat
  simp only [inner_add_right, inner_sum, real_inner_smul_right, inner_zero_right,
    ContinuousLinearMap.adjoint_inner_right, map_sub] at h0
  have h1 : ∑ i, μ i * ⟪y - x, u i⟫_ℝ ≤ ∑ i, μ i * g i y := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (hu' i) (hμ i)
    rw [mul_add, hcs i, zero_add] at this
    exact this
  have h2 : ⟪A y - A x, ν⟫_ℝ = ⟪ν, A y - b⟫_ℝ := by rw [hAx, real_inner_comm]
  show f₀ x + ∑ i, μ i * g i x + ⟪ν, A x - b⟫_ℝ ≤ f₀ y + ∑ i, μ i * g i y + ⟪ν, A y - b⟫_ℝ
  rw [show ∑ i, μ i * g i x = 0 from Finset.sum_eq_zero fun i _ ↦ hcs i, hAx, sub_self,
    inner_zero_right, add_zero, add_zero]
  have := hu₀ y
  linarith

end ConvexAnalysis
