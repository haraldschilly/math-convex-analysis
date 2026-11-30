/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Polyhedral

/-!
# Lagrangian duality under the refined Slater condition

We consider the convex program

  minimize `f₀ y` subject to `g i y ≤ 0` for `i : ι` and `⟪a k, y⟫ ≤ β k` for `k : κ`,

with finitely many constraints, convex `f₀, g i : H → ℝ` on a real inner product space `H`, and
possibly equality constraints `A y = b`. The **refined Slater condition** asks for a feasible point
at which the nonaffine constraints `g i` hold strictly; the affine constraints need only hold
[R, Section 28]. At a minimizer, the KKT conditions under this condition are
`exists_kkt_of_isMinOn_of_affine` (`Polyhedral.lean`); this file gives the duality theorem, which
needs no minimizer.

## Main results

* `ConvexAnalysis.exists_nonneg_sum_smul_eq_of_forall_inner_le`: **Farkas' lemma, nonhomogeneous
  form**: if `⟪c, ·⟫ ≤ δ` on a nonempty polyhedron `{y | ∀ k, ⟪a k, y⟫ ≤ β k}` in a Hilbert
  space, then `c = ∑ λ k • a k` for some `λ ≥ 0` with `∑ λ k β k ≤ δ`.
* `ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_affine`: a convex `φ : H → ℝ` that is
  bounded below by `p` on a nonempty polyhedron has multipliers `λ ≥ 0` with
  `p ≤ φ y + ∑ λ k (⟪a k, y⟫ - β k)` for all `y`, with no constraint qualification.
* `ConvexAnalysis.exists_le_lagrangian_of_le_of_affine`: **strong Lagrangian duality with dual
  attainment under the refined Slater condition**, without a primal minimizer: every lower bound
  `p` of `f₀` on the feasible set has `μ ≥ 0`, `λ ≥ 0` with
  `p ≤ f₀ y + ∑ μ i g i y + ∑ λ k (⟪a k, y⟫ - β k)` for all `y`. Variants: equality constraints
  (`exists_le_lagrangian_add_of_le_of_affine`, for complete `H`), and the `EReal` form
  `exists_iInf_lagrangian_eq_of_affine` (zero duality gap, no lower bound needed).
* `ConvexAnalysis.exists_isMinOn_lagrangian_of_isMinOn_of_affine` and
  `ConvexAnalysis.isSaddlePointOn_lagrangian_of_affine`: at a minimizer, complementary slackness
  and a saddle point of the Lagrangian.

## Implementation notes

[R, Section 28] proves the refined Slater theorem with a separation theorem in which one of the
sets is polyhedral [R, Section 20], stated with relative interiors. For real valued `f₀` and `g i`
two ordinary steps suffice. First, Slater's condition for the `g i` on the polyhedron `P`
(`exists_lagrangeMultipliers_of_le`, which needs no topology) gives `μ ≥ 0` with
`p ≤ φ := f₀ + ∑ μ i g i` on `P`. Second, for continuous `φ` on a Hilbert space, the open strict
epigraph of `φ` is separated from `P × (-∞, p]`. The separating hyperplane is not vertical,
because `φ` is finite on all of `H` and a vertical hyperplane cannot separate `H` from `P`. So it
is the graph of an affine minorant of `φ` that is at least `p` on `P`, and the nonhomogeneous
Farkas lemma writes this affine function with multipliers. Polyhedrality enters only through
Farkas' lemma, that is, through the closedness of finitely generated cones
(`isClosed_finiteCone`).

Continuity and completeness are removed by a reduction to the finite-dimensional span `V` of the
`a k`: the partial minimum `ψ v = inf {φ (v + w) | w ⊥ V}` is bounded below (by convexity, with a
point of `P`), so it is a real valued convex function on `V`, hence continuous, and the
constraints only see the component in `V`.

On `ℝ`, two examples show what the hypotheses exclude: `-√y` for `y ≥ 0` and `+∞` for `y < 0` is
not finite everywhere, and it is bounded below by `0` on `{y ≤ 0}` with no multiplier; the
nonaffine constraint `y ^ 2 ≤ 0` has no Slater point, and `f₀ y = y` is bounded below by `0` on
`{y ^ 2 ≤ 0}` with no multiplier.

## References

* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Sections 20, 22
  and 28.
-/

public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {κ : Type*} [Fintype κ]

/-- **Farkas' lemma, nonhomogeneous form** [R, Section 22]: if the polyhedron
`P = {y | ∀ k, ⟪a k, y⟫ ≤ β k}` is nonempty and `⟪c, y⟫ ≤ δ` for all `y ∈ P`, then
`c = ∑ λ k • a k` with `λ ≥ 0` and `∑ λ k β k ≤ δ`. -/
theorem exists_nonneg_sum_smul_eq_of_forall_inner_le [CompleteSpace H] (a : κ → H) (β : κ → ℝ)
    (hP : ∃ z, ∀ k, ⟪a k, z⟫_ℝ ≤ β k) {c : H} {δ : ℝ}
    (h : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → ⟪c, y⟫_ℝ ≤ δ) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k • a k = c ∧ ∑ k, lam k * β k ≤ δ := by
  classical
  obtain ⟨z, hz⟩ := hP
  set v : Option κ → H × ℝ := fun j ↦ j.elim ((0 : H), (1 : ℝ)) fun k ↦ (a k, β k)
  by_cases hcone : ∃ l : Option κ → ℝ, (∀ j, 0 ≤ l j) ∧ ∑ j, l j • v j = (c, δ)
  · obtain ⟨l, hl, hlv⟩ := hcone
    rw [Fintype.sum_option] at hlv
    have h1 := congrArg Prod.fst hlv
    have h2 := congrArg Prod.snd hlv
    simp only [v, Option.elim, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sum, Prod.snd_sum, smul_zero, zero_add, smul_eq_mul, mul_one] at h1 h2
    exact ⟨fun k ↦ l (some k), fun k ↦ hl _, h1, by linarith [hl none]⟩
  · obtain ⟨F, hFv, hFb⟩ := exists_strongDual_of_notMem_finiteCone v hcone
    set s := F ((0 : H), (1 : ℝ))
    set d := (InnerProductSpace.toDual ℝ H).symm (F.comp (ContinuousLinearMap.inl ℝ H ℝ))
    have hF : ∀ y r, F (y, r) = ⟪d, y⟫_ℝ + r * s := by
      intro y r
      have e : ((y, r) : H × ℝ) = (y, 0) + r • ((0 : H), (1 : ℝ)) := by simp
      rw [e, map_add, map_smul, smul_eq_mul, InnerProductSpace.toDual_symm_apply, mul_comm]
      rfl
    have hs : s ≤ 0 := hFv none
    have ha : ∀ k, ⟪d, a k⟫_ℝ + β k * s ≤ 0 := fun k ↦ (hF _ _) ▸ hFv (some k)
    have hc : 0 < ⟪d, c⟫_ℝ + δ * s := (hF c δ) ▸ hFb
    exfalso
    rcases hs.lt_or_eq with hs | hs
    · -- `d / (-s)` lies in `P`
      have hy : ∀ k, ⟪a k, (-s)⁻¹ • d⟫_ℝ ≤ β k := fun k ↦ by
        rw [real_inner_smul_right, real_inner_comm, inv_mul_le_iff₀ (neg_pos.2 hs)]
        linarith [ha k]
      have := h _ hy
      rw [real_inner_smul_right, real_inner_comm, inv_mul_le_iff₀ (neg_pos.2 hs)] at this
      linarith
    · -- `d` is a direction of recession of `P` along which `⟪c, ·⟫` is unbounded above
      rw [hs, mul_zero, add_zero] at hc
      simp only [hs, mul_zero, add_zero] at ha
      set t := (|δ - ⟪c, z⟫_ℝ| + 1) / ⟪d, c⟫_ℝ
      have ht : 0 ≤ t := by positivity
      have hy : ∀ k, ⟪a k, z + t • d⟫_ℝ ≤ β k := fun k ↦ by
        rw [inner_add_right, real_inner_smul_right, real_inner_comm d (a k)]
        nlinarith [ha k, hz k]
      have := h _ hy
      rw [inner_add_right, real_inner_smul_right, real_inner_comm d c,
        div_mul_cancel₀ _ hc.ne'] at this
      linarith [le_abs_self (δ - ⟪c, z⟫_ℝ)]

/-- `exists_lagrangeMultipliers_of_le_of_affine` for continuous `φ` on a Hilbert space, by
separating the open strict epigraph of `φ` from `P × (-∞, p]`. -/
private theorem exists_lagrangeMultipliers_of_le_of_affine_of_continuous [CompleteSpace H]
    {φ : H → ℝ} (hφ : ConvexOn ℝ univ φ) (hφc : Continuous φ) (a : κ → H) (β : κ → ℝ)
    (hP : ∃ z, ∀ k, ⟪a k, z⟫_ℝ ≤ β k) {p : ℝ}
    (hp : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → p ≤ φ y) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∀ y, p ≤ φ y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) := by
  obtain ⟨z, hz⟩ := hP
  -- separate the strict epigraph of `φ` from `P × (-∞, p]`
  set S : Set (H × ℝ) := {q | q.1 ∈ univ ∧ φ q.1 < q.2}
  set T : Set (H × ℝ) := {q | (∀ k, ⟪a k, q.1⟫_ℝ ≤ β k) ∧ q.2 ≤ p}
  have hSo : IsOpen S := by
    simp only [S, mem_univ, true_and]
    exact isOpen_lt (hφc.comp continuous_fst) continuous_snd
  have hT : Convex ℝ T := by
    have : T = (⋂ k, {q : H × ℝ | ⟪a k, q.1⟫_ℝ ≤ β k}) ∩ {q | q.2 ≤ p} := by
      ext q
      simp [T]
    rw [this]
    refine (convex_iInter fun k ↦ ?_).inter ?_
    · exact convex_halfSpace_le ((innerₗ H (a k)).comp (LinearMap.fst ℝ H ℝ)).isLinear _
    · exact convex_halfSpace_le (LinearMap.snd ℝ H ℝ).isLinear _
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro q ⟨-, hq⟩ ⟨hq1, hq2⟩
    linarith [hp q.1 hq1]
  obtain ⟨F, u, hFS, hFT⟩ := geometric_hahn_banach_open hφ.convex_strict_epigraph hSo hT hST
  set s := F ((0 : H), (1 : ℝ))
  set d := (InnerProductSpace.toDual ℝ H).symm (F.comp (ContinuousLinearMap.inl ℝ H ℝ))
  have hF : ∀ y r, F (y, r) = ⟪d, y⟫_ℝ + r * s := by
    intro y r
    have e : ((y, r) : H × ℝ) = (y, 0) + r • ((0 : H), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul, smul_eq_mul, InnerProductSpace.toDual_symm_apply, mul_comm]
    rfl
  have hS' : ∀ y, ∀ ε > 0, ⟪d, y⟫_ℝ + (φ y + ε) * s < u := fun y ε hε ↦ by
    rw [← hF]
    exact hFS _ ⟨mem_univ _, by simp only; linarith⟩
  have hT' : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → u ≤ ⟪d, y⟫_ℝ + p * s := fun y hy ↦ by
    rw [← hF]
    exact hFT _ ⟨hy, le_rfl⟩
  -- the separating hyperplane is not vertical, since `z ∈ P` lies in the domain of `φ`
  have hs : s < 0 := by
    by_contra hs
    rw [not_lt] at hs
    have h1 := hS' z 1 one_pos
    have h2 := hT' z hz
    nlinarith [hp z hz]
  set σ := -s
  have hσ : 0 < σ := neg_pos.2 hs
  -- the affine minorant `(⟪d, y⟫ - u) / σ` of `φ`
  have hmin : ∀ y, ⟪d, y⟫_ℝ - u ≤ φ y * σ := fun y ↦ by
    have : ⟪d, y⟫_ℝ + φ y * s ≤ u := le_of_forall_pos_lt_add fun ε hε ↦ by
      have := hS' y (ε / σ) (div_pos hε hσ)
      have e : (φ y + ε / σ) * s = φ y * s - ε := by
        have := hs.ne
        simp only [σ]
        field_simp
        ring
      linarith
    simp only [σ]
    linarith
  -- is at least `p` on `P`; Farkas gives the multipliers
  obtain ⟨lam, hlam, hsum, hβ⟩ := exists_nonneg_sum_smul_eq_of_forall_inner_le a β ⟨z, hz⟩
    (c := -d) (δ := -u - p * σ) fun y hy ↦ by
      rw [inner_neg_left]
      have := hT' y hy
      simp only [σ]
      linarith
  refine ⟨fun k ↦ lam k / σ, fun k ↦ div_nonneg (hlam k) hσ.le, fun y ↦ ?_⟩
  have hlin : ∑ k, lam k * ⟪a k, y⟫_ℝ = -⟪d, y⟫_ℝ := by
    rw [← inner_neg_left, ← hsum, sum_inner]
    simp only [real_inner_smul_left]
  have e : ∑ k, lam k / σ * (⟪a k, y⟫_ℝ - β k) =
      (-⟪d, y⟫_ℝ - ∑ k, lam k * β k) / σ := by
    rw [← hlin, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [e, ← sub_nonneg]
  have e' : φ y + (-⟪d, y⟫_ℝ - ∑ k, lam k * β k) / σ - p =
      (φ y * σ - ⟪d, y⟫_ℝ - ∑ k, lam k * β k - p * σ) / σ := by
    field_simp
    ring
  rw [e']
  exact div_nonneg (by linarith [hmin y]) hσ.le

/-- **Multipliers for affine inequality constraints**: if a convex `φ : H → ℝ` is bounded below by
`p` on a nonempty polyhedron `P = {y | ∀ k, ⟪a k, y⟫ ≤ β k}`, then there are `λ ≥ 0` with
`p ≤ φ y + ∑ λ k (⟪a k, y⟫ - β k)` for all `y`. No point of `P` needs to satisfy the constraints
strictly, and neither continuity of `φ` nor completeness of `H` is needed: the problem reduces to
the finite-dimensional span `V` of the `a k` and the partial minimum `v ↦ inf_{w ⊥ V} φ (v + w)`,
which is real valued and convex, hence continuous on `V`. -/
theorem exists_lagrangeMultipliers_of_le_of_affine {φ : H → ℝ} (hφ : ConvexOn ℝ univ φ)
    (a : κ → H) (β : κ → ℝ) (hP : ∃ z, ∀ k, ⟪a k, z⟫_ℝ ≤ β k) {p : ℝ}
    (hp : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → p ≤ φ y) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧ ∀ y, p ≤ φ y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) := by
  obtain ⟨z, hz⟩ := hP
  set V : Submodule ℝ H := Submodule.span ℝ (range a)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range a)
  have haV : ∀ k, a k ∈ V := fun k ↦ Submodule.subset_span (mem_range_self k)
  have hperp : ∀ k, ∀ w ∈ Vᗮ, ⟪a k, w⟫_ℝ = 0 := fun k w hw ↦
    Submodule.inner_right_of_mem_orthogonal (haV k) hw
  -- `φ` is bounded below on every translate of `Vᗮ`, by convexity and `z ∈ P`
  have hbdd : ∀ u : H, ∀ w ∈ Vᗮ, 2 * p - φ ((2 : ℝ) • z - u) ≤ φ (u + w) := by
    intro u w hw
    have hmid : z + (1 / 2 : ℝ) • w =
        (1 / 2 : ℝ) • (u + w) + (1 / 2 : ℝ) • ((2 : ℝ) • z - u) := by
      module
    have h1 := hp (z + (1 / 2 : ℝ) • w) fun k ↦ by
      rw [inner_add_right, real_inner_smul_right, hperp k w hw, mul_zero, add_zero]
      exact hz k
    have h2 := hφ.2 (mem_univ (u + w)) (mem_univ ((2 : ℝ) • z - u))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid, smul_eq_mul, smul_eq_mul] at h2
    linarith
  -- the partial minimum of `φ` over `Vᗮ`, a real valued convex function on `V`
  set ψ : V → ℝ := fun v ↦ ⨅ w : Vᗮ, φ (v + w)
  have hbdd' : ∀ v : V, BddBelow (range fun w : Vᗮ ↦ φ (v + w)) := fun v ↦
    ⟨2 * p - φ ((2 : ℝ) • z - v), by rintro _ ⟨w, rfl⟩; exact hbdd v w w.2⟩
  have hψle : ∀ (v : V) (w : H), w ∈ Vᗮ → ψ v ≤ φ (v + w) := fun v w hw ↦
    ciInf_le (hbdd' v) (⟨w, hw⟩ : Vᗮ)
  have hψlt : ∀ (v : V) (ε : ℝ), 0 < ε → ∃ w ∈ Vᗮ, φ (v + w) < ψ v + ε := fun v ε hε ↦ by
    obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt (show ψ v < ψ v + ε by linarith)
    exact ⟨w, w.2, hw⟩
  have hψconv : ConvexOn ℝ univ ψ := by
    refine ⟨convex_univ, fun v _ v' _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨w, hw, hwlt⟩ := hψlt v (ε / 2) (by positivity)
    obtain ⟨w', hw', hwlt'⟩ := hψlt v' (ε / 2) (by positivity)
    have h := hψle (s • v + t • v') (s • w + t • w')
      (Submodule.add_mem _ (Submodule.smul_mem _ s hw) (Submodule.smul_mem _ t hw'))
    have hc := hφ.2 (mem_univ ((v : H) + w)) (mem_univ ((v' : H) + w')) hs ht hst
    have e : s • ((v : H) + w) + t • ((v' : H) + w') =
        ((s • v + t • v' : V) : H) + (s • w + t • w') := by
      simp only [Submodule.coe_add, Submodule.coe_smul]
      module
    rw [e, smul_eq_mul, smul_eq_mul] at hc
    nlinarith [mul_le_mul_of_nonneg_left hwlt.le hs, mul_le_mul_of_nonneg_left hwlt'.le ht]
  -- the problem on `V`
  set a' : κ → V := fun k ↦ ⟨a k, haV k⟩
  have ha' : ∀ k (v : V), ⟪a' k, v⟫_ℝ = ⟪a k, (v : H)⟫_ℝ := fun k v ↦ Submodule.coe_inner V _ _
  obtain ⟨v₀, hv₀, w₀, hw₀, hz₀⟩ := V.exists_add_mem_mem_orthogonal z
  have hpV : ∀ v : V, (∀ k, ⟪a' k, v⟫_ℝ ≤ β k) → p ≤ ψ v := fun v hv ↦ by
    refine le_ciInf fun w ↦ hp _ fun k ↦ ?_
    rw [inner_add_right, hperp k w w.2, add_zero, ← ha']
    exact hv k
  obtain ⟨lam, hlam, h⟩ := exists_lagrangeMultipliers_of_le_of_affine_of_continuous hψconv
    hψconv.locallyLipschitz.continuous a' β ⟨⟨v₀, hv₀⟩, fun k ↦ by
      rw [ha']
      have := hz k
      rwa [hz₀, inner_add_right, hperp k w₀ hw₀, add_zero] at this⟩ hpV
  refine ⟨lam, hlam, fun y ↦ ?_⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := V.exists_add_mem_mem_orthogonal y
  have h1 := h ⟨v, hv⟩
  have h2 := hψle ⟨v, hv⟩ w hw
  have e : ∑ k, lam k * (⟪a' k, ⟨v, hv⟩⟫_ℝ - β k) = ∑ k, lam k * (⟪a k, v + w⟫_ℝ - β k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [ha', inner_add_right, hperp k w hw, add_zero]
  rw [e] at h1
  linarith

variable {ι : Type*} [Fintype ι] {f₀ : H → ℝ} {g : ι → H → ℝ}

/-- For `μ ≥ 0`, the Lagrangian `f₀ + ∑ μ i g i` of the inequality constraints is convex. -/
private theorem convexOn_add_sum_mul_of_nonneg (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    ConvexOn ℝ univ fun y ↦ f₀ y + ∑ i, μ i * g i y := by
  have : (fun y ↦ f₀ y + ∑ i, μ i * g i y) = f₀ + ∑ i, fun y ↦ μ i * g i y := by
    funext y
    simp [Finset.sum_apply]
  rw [this]
  exact hf₀.add (Finset.sum_induction _ (ConvexOn ℝ univ) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    (convexOn_const 0 convex_univ) fun i _ ↦ by simpa [smul_eq_mul] using (hg i).smul (hμ i))

/-- **Weak duality** for affine inequality constraints: for `μ ≥ 0` and `λ ≥ 0`, the Lagrangian is
at most `f₀` at every feasible point. -/
theorem lagrangian_le_of_affine (f₀ : H → ℝ) (g : ι → H → ℝ) (a : κ → H) (β : κ → ℝ)
    {μ : ι → ℝ} {lam : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hlam : ∀ k, 0 ≤ lam k) {y : H}
    (hay : ∀ k, ⟪a k, y⟫_ℝ ≤ β k) (hgy : ∀ i, g i y ≤ 0) :
    f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) ≤ f₀ y := by
  have h1 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgy i)
  have h2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hlam k) (sub_nonpos.2 (hay k))
  linarith

/-- **Strong Lagrangian duality with dual attainment under the refined Slater condition**
[R, Section 28], without a primal minimizer: consider `min f₀ y` subject to `g i y ≤ 0` and
`⟪a k, y⟫ ≤ β k` with convex `f₀` and `g i`. If some `z` satisfies the affine constraints and
`g i z < 0` for all `i` (the affine constraints need not hold strictly), and `p` is a lower bound
of `f₀` on the feasible set, then there are `μ ≥ 0` and `λ ≥ 0` with
`p ≤ f₀ y + ∑ μ i g i y + ∑ λ k (⟪a k, y⟫ - β k)` for every `y`. With `p` the primal value and
weak duality (`lagrangian_le_of_affine`), `(μ, λ)` solves the dual problem and the duality gap
is zero. No continuity and no completeness of `H` are needed. -/
theorem exists_le_lagrangian_of_le_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {p : ℝ}
    (hp : ∀ y, (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      ∀ y, p ≤ f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) := by
  have hP : Convex ℝ {y : H | ∀ k, ⟪a k, y⟫_ℝ ≤ β k} := by
    simp only [ofPred_forall]
    exact convex_iInter fun k ↦ convex_halfSpace_le (innerₗ H (a k)).isLinear _
  obtain ⟨z, hzP, hzg⟩ := hslater
  -- Slater's condition for the nonaffine constraints on the polyhedron
  obtain ⟨μ, hμ, hL⟩ := exists_lagrangeMultipliers_of_le (hf₀.subset (subset_univ _) hP)
    (fun i ↦ (hg i).subset (subset_univ _) hP) ⟨z, hzP, hzg⟩ fun y hy hgy ↦ hp y hy hgy
  -- multipliers for the affine constraints
  obtain ⟨lam, hlam, h⟩ := exists_lagrangeMultipliers_of_le_of_affine
    (convexOn_add_sum_mul_of_nonneg hf₀ hg hμ) a β ⟨z, hzP⟩ hL
  exact ⟨μ, lam, hμ, hlam, h⟩

/-- **Zero duality gap with dual attainment under the refined Slater condition**, in `EReal`:
some `μ ≥ 0`, `λ ≥ 0` have `inf_y (f₀ y + ∑ μ i g i y + ∑ λ k (⟪a k, y⟫ - β k))` equal to the
primal value `inf {f₀ y | ⟪a k, y⟫ ≤ β k, g y ≤ 0}`. No primal minimizer and no lower bound are
needed; if the primal value is `⊥`, weak duality gives `⊥`. -/
theorem exists_iInf_lagrangian_eq_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      ⨅ y, ((f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) : ℝ) : EReal) =
        ⨅ y ∈ {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal) := by
  set P := ⨅ y ∈ {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0}, ((f₀ y : ℝ) : EReal)
  have weak : ∀ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) → (∀ k, 0 ≤ lam k) →
      ⨅ y, ((f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) : ℝ) : EReal) ≤ P :=
    fun μ lam hμ hlam ↦ le_iInf₂ fun y hy ↦ (iInf_le _ y).trans
      (EReal.coe_le_coe_iff.2 (lagrangian_le_of_affine f₀ g a β hμ hlam hy.1 hy.2))
  rcases eq_bot_or_bot_lt P with hP | hP
  · exact ⟨0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      hP ▸ le_bot_iff.1 (hP ▸ weak 0 0 (fun _ ↦ le_rfl) fun _ ↦ le_rfl)⟩
  obtain ⟨z, hzP, hzg⟩ := hslater
  have htop : P < ⊤ := (iInf₂_le z ⟨hzP, fun i ↦ (hzg i).le⟩).trans_lt (EReal.coe_lt_top _)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, P = p := ⟨_, (EReal.coe_toReal htop.ne hP.ne').symm⟩
  obtain ⟨μ, lam, hμ, hlam, hL⟩ := exists_le_lagrangian_of_le_of_affine hf₀ hg a β
    ⟨z, hzP, hzg⟩ (p := p) fun y hay hgy ↦ EReal.coe_le_coe_iff.1 (hp ▸ iInf₂_le y ⟨hay, hgy⟩)
  exact ⟨μ, lam, hμ, hlam, le_antisymm (weak μ lam hμ hlam)
    (hp ▸ le_iInf fun y ↦ EReal.coe_le_coe_iff.2 (hL y))⟩

/-- **Strong Lagrangian duality at a minimizer** under the refined Slater condition: there are
`μ ≥ 0` and `λ ≥ 0` with complementary slackness such that `x` minimizes the Lagrangian over all
of `H`. The KKT conditions with subgradients are `exists_kkt_of_isMinOn_of_affine`. -/
theorem exists_isMinOn_lagrangian_of_isMinOn_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {x : H}
    (hax : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧ (∀ i, μ i * g i x = 0) ∧
      (∀ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0) ∧
      IsMinOn (fun y ↦ f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k)) univ x := by
  obtain ⟨μ, lam, hμ, hlam, hL⟩ := exists_le_lagrangian_of_le_of_affine hf₀ hg a β
    hslater (p := f₀ x) fun y hay hgy ↦ hx ⟨hay, hgy⟩
  have h1 : ∀ i, μ i * g i x ≤ 0 := fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgx i)
  have h2 : ∀ k, lam k * (⟪a k, x⟫_ℝ - β k) ≤ 0 := fun k ↦
    mul_nonpos_of_nonneg_of_nonpos (hlam k) (sub_nonpos.2 (hax k))
  have s1 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ h1 i
  have s2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ h2 k
  have hx' := hL x
  have e1 : ∑ i, μ i * g i x = 0 := by linarith
  have e2 : ∑ k, lam k * (⟪a k, x⟫_ℝ - β k) = 0 := by linarith
  refine ⟨μ, lam, hμ, hlam, fun i ↦ ?_, fun k ↦ ?_, fun y _ ↦ ?_⟩
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ h1 i).1 e1 i (Finset.mem_univ i)
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ h2 k).1 e2 k (Finset.mem_univ k)
  · change f₀ x + ∑ i, μ i * g i x + ∑ k, lam k * (⟪a k, x⟫_ℝ - β k) ≤
      f₀ y + ∑ i, μ i * g i y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k)
    rw [e1, e2, add_zero, add_zero]
    exact hL y

/-- **Saddle point of the Lagrangian** under the refined Slater condition: at a minimizer `x`
there are multipliers `(μ, λ) ≥ 0` such that `(x, (μ, λ))` is a saddle point of
`L(y, μ, λ) = f₀ y + ∑ μ i g i y + ∑ λ k (⟪a k, y⟫ - β k)` on `H × {μ ≥ 0, λ ≥ 0}`. -/
theorem isSaddlePointOn_lagrangian_of_affine (hf₀ : ConvexOn ℝ univ f₀)
    (hg : ∀ i, ConvexOn ℝ univ (g i)) (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {x : H}
    (hax : ∀ k, ⟪a k, x⟫_ℝ ≤ β k) (hgx : ∀ i, g i x ≤ 0)
    (hx : IsMinOn f₀ {y | (∀ k, ⟪a k, y⟫_ℝ ≤ β k) ∧ ∀ i, g i y ≤ 0} x) :
    ∃ (μ : ι → ℝ) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      IsSaddlePointOn univ {q : (ι → ℝ) × (κ → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∀ k, 0 ≤ q.2 k}
        (fun y q ↦ f₀ y + ∑ i, q.1 i * g i y + ∑ k, q.2 k * (⟪a k, y⟫_ℝ - β k)) x (μ, lam) := by
  obtain ⟨μ, lam, hμ, hlam, hcs, hcs', hmin⟩ :=
    exists_isMinOn_lagrangian_of_isMinOn_of_affine hf₀ hg a β hslater hax hgx hx
  refine ⟨μ, lam, hμ, hlam, fun y _ q hq ↦ ?_⟩
  refine (lagrangian_le_of_affine f₀ g a β hq.1 hq.2 hax hgx).trans ?_
  have := hmin (mem_univ y)
  simp only [hcs, hcs', Finset.sum_const_zero, add_zero] at this
  exact this

section Equality

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

/-- **Strong Lagrangian duality under the refined Slater condition with equality constraints**,
without a primal minimizer: for `min f₀ y` subject to `g i y ≤ 0`, `A y = b` and
`⟪a k, y⟫ ≤ β k` with convex `f₀` and `g i`, if some `z` with `A z = b` and `⟪a k, z⟫ ≤ β k` has
`g i z < 0` for all `i`, and `p` is a lower bound of `f₀` on the feasible set, then there are
`μ ≥ 0`, `ν` and `λ ≥ 0` with `p ≤ L(y, μ, ν) + ∑ λ k (⟪a k, y⟫ - β k)` for every `y`, where `L`
is `lagrangian`. The equality constraints are the affine inequalities `⟪d j, y⟫ ≤ ⟪e j, b⟫` and
`-⟪d j, y⟫ ≤ -⟪e j, b⟫` for an orthonormal basis `e` of `K` and the vectors `d j` with
`⟪d j, y⟫ = ⟪e j, A y⟫`, which exist since `H` is complete. -/
theorem exists_le_lagrangian_add_of_le_of_affine [CompleteSpace H]
    (hf₀ : ConvexOn ℝ univ f₀) (hg : ∀ i, ConvexOn ℝ univ (g i)) (A : H →L[ℝ] K) (b : K)
    (a : κ → H) (β : κ → ℝ)
    (hslater : ∃ z, A z = b ∧ (∀ k, ⟪a k, z⟫_ℝ ≤ β k) ∧ ∀ i, g i z < 0) {p : ℝ}
    (hp : ∀ y, A y = b → (∀ k, ⟪a k, y⟫_ℝ ≤ β k) → (∀ i, g i y ≤ 0) → p ≤ f₀ y) :
    ∃ (μ : ι → ℝ) (ν : K) (lam : κ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ k, 0 ≤ lam k) ∧
      ∀ y, p ≤ lagrangian f₀ g A b μ ν y + ∑ k, lam k * (⟪a k, y⟫_ℝ - β k) := by
  classical
  set e := stdOrthonormalBasis ℝ K
  -- `⟪d j, y⟫ = ⟪e j, A y⟫`
  set d : Fin (Module.finrank ℝ K) → H :=
    fun j ↦ (InnerProductSpace.toDual ℝ H).symm ((innerSL ℝ (e j)).comp A)
  have hd : ∀ j y, ⟪d j, y⟫_ℝ = ⟪e j, A y⟫_ℝ := fun j y ↦ by
    simp [d, InnerProductSpace.toDual_symm_apply]
  -- the equality constraints as pairs of affine inequalities
  set a' : κ ⊕ (Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ K)) → H :=
    Sum.elim a (Sum.elim d fun j ↦ -d j)
  set β' : κ ⊕ (Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ K)) → ℝ :=
    Sum.elim β (Sum.elim (fun j ↦ ⟪e j, b⟫_ℝ) fun j ↦ -⟪e j, b⟫_ℝ)
  have hfeas : ∀ y, (∀ k, ⟪a' k, y⟫_ℝ ≤ β' k) ↔ A y = b ∧ ∀ k, ⟪a k, y⟫_ℝ ≤ β k := by
    intro y
    simp only [a', β', Sum.forall, Sum.elim_inl, Sum.elim_inr, inner_neg_left, neg_le_neg_iff,
      hd]
    constructor
    · rintro ⟨hk, h1, h2⟩
      refine ⟨?_, hk⟩
      rw [← sub_eq_zero, ← e.sum_repr' (A y - b)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_sub_right, sub_eq_zero.2 (le_antisymm (h1 j) (h2 j)), zero_smul]
    · rintro ⟨hAy, hk⟩
      exact ⟨hk, fun j ↦ by rw [hAy], fun j ↦ by rw [hAy]⟩
  obtain ⟨z, hAz, hza, hzg⟩ := hslater
  obtain ⟨μ, lam', hμ, hlam', h⟩ := exists_le_lagrangian_of_le_of_affine hf₀ hg a' β'
    ⟨z, (hfeas z).2 ⟨hAz, hza⟩, hzg⟩ (p := p) fun y hy hgy ↦
      hp y ((hfeas y).1 hy).1 ((hfeas y).1 hy).2 hgy
  set ν := ∑ j, (lam' (Sum.inr (Sum.inl j)) - lam' (Sum.inr (Sum.inr j))) • e j
  refine ⟨μ, ν, fun k ↦ lam' (Sum.inl k), hμ, fun k ↦ hlam' _, fun y ↦ ?_⟩
  have hν : ⟪A y - b, ν⟫_ℝ = ∑ j, (lam' (Sum.inr (Sum.inl j)) - lam' (Sum.inr (Sum.inr j))) *
      (⟪e j, A y⟫_ℝ - ⟪e j, b⟫_ℝ) := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (e j), inner_sub_right]
  have hsum : ∑ k', lam' k' * (⟪a' k', y⟫_ℝ - β' k') =
      ∑ k, lam' (Sum.inl k) * (⟪a k, y⟫_ℝ - β k) + ⟪A y - b, ν⟫_ℝ := by
    rw [hν, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simp only [a', β', Sum.elim_inl, Sum.elim_inr, inner_neg_left, hd]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have := h y
  rw [hsum] at this
  simp only [lagrangian]
  linarith

end Equality

end ConvexAnalysis
