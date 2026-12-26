/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Positive spanning sets and the cosine measure

The direction sets of pattern search methods [NW, Section 9.3][NW]: sets `D` of a real inner
product space whose nonnegative combinations give every vector. In finite dimension this holds if
and only if every `v ≠ 0` has a positive inner product with some `p ∈ D`, and if and only if the
cosine measure of `D` is positive.

## Main definitions

* `ConvexAnalysis.CosineMeasureGe D δ`: the cosine measure of `D` is at least `δ`
  ([NW, (9.21)][NW]).
* `ConvexAnalysis.coordinateDirections b`: the directions `±eᵢ` of an orthonormal basis
  ([NW, (9.23)][NW]).
* `ConvexAnalysis.simplexDirections b`: the `n + 1` directions of [NW, (9.24)][NW].

## Main statements

* `ConvexAnalysis.hull_eq_top_iff_forall_exists_inner_pos`,
  `ConvexAnalysis.hull_eq_top_iff_exists_cosineMeasureGe`: **characterizations of positive spanning
  sets** in finite dimension.
* `ConvexAnalysis.exists_cosineMeasureGe_of_finite`: a finite positive spanning set in finite
  dimension satisfies the conditions (9.21) and (9.22) of NW, up to the vector `0`.
* `ConvexAnalysis.cosineMeasureGe_coordinateDirections_iff`: **the cosine measure of the coordinate
  directions is `1 / √n`** ([NW, Exercise 9.8][NW]).
* `ConvexAnalysis.hull_simplexDirections`: the simplex directions span the space positively
  ([NW, Exercise 9.10][NW] without the value of `δ`).
* `ConvexAnalysis.cosineMeasureGe_pair_iff`: the cosine measure of `{p, -p}`, `p ≠ 0`, is `0` in
  dimension at least `2` ([NW, Exercise 9.9][NW]).

## Implementation notes

That `D` spans the space positively is the statement `PointedCone.hull ℝ D = ⊤` with Mathlib's
conic hull (`PointedCone.mem_hull_set` writes its elements as finite nonnegative combinations), so
there is no predicate for it. The cosine measure is a predicate and not a number, since the
convergence theorems only use a lower bound and `min`, `max` in (9.21) are attained only for
suitable `D`. The sets `D` need not be finite. The two characterizations are well known; they are
proved here by the separation theorem for closed convex cones together with the fact that a dense
convex set in finite dimension is the whole space, and by compactness of the unit sphere.

Mathlib has conic hulls, but no positive spanning sets and no cosine measure, and no open Mathlib PR
proposes them (searched on 2026-12-26 for positive spanning, positively span, cosine measure, conic
Carathéodory; PR #44900 has a conic Carathéodory theorem).

## References

* [J. Nocedal, S. J. Wright, *Numerical Optimization*][NW], 2nd ed., Springer, 2006, Section 9.3
  ((9.21)–(9.24), Exercises 9.8–9.10).
* [K. J. Dzahini, F. Rinaldi, C. W. Royer, D. Zeffiro, *Direct-search methods in the year 2025:
  theoretical guarantees and algorithmic paradigms*][DzahiniRinaldiRoyerZeffiro2025],
  Section 2.2 (Definitions 2.1, 2.2).

## Tags

positive spanning set, positive basis, cosine measure, conic hull, generating set search
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D D' : Set H} {δ δ' : ℝ}

/-! ### Positive spanning sets -/

/-- If `D` spans the space positively, that is, if the conic hull of `D` is everything, then every
`v ≠ 0` has a positive inner product with some `p ∈ D`. This holds in every dimension; for the
converse see `ConvexAnalysis.hull_eq_top_iff_forall_exists_inner_pos`. -/
theorem exists_inner_pos_of_hull_eq_top (h : PointedCone.hull ℝ D = ⊤) {v : H} (hv : v ≠ 0) :
    ∃ p ∈ D, 0 < ⟪v, p⟫_ℝ := by
  by_contra! hc
  have key : ∀ y ∈ PointedCone.hull ℝ D, ⟪v, y⟫_ℝ ≤ 0 := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem p hp => exact hc p hp
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_right]; linarith
    | smul a y _ hy =>
      rw [show a • y = (a : ℝ) • y from rfl, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos a.2 hy
  have := key v (h ▸ Submodule.mem_top)
  rw [real_inner_self_eq_norm_sq] at this
  have := norm_pos_iff.2 hv
  nlinarith

/-- **Positive spanning sets by inner products**: in finite dimension the conic hull of `D` is the
whole space, that is, every vector is a combination of elements of `D` with nonnegative
coefficients, if and only if every `v ≠ 0` has a positive inner product with some `p ∈ D`. The set
`D` need not be finite. -/
theorem hull_eq_top_iff_forall_exists_inner_pos [FiniteDimensional ℝ H] :
    PointedCone.hull ℝ D = ⊤ ↔ ∀ v : H, v ≠ 0 → ∃ p ∈ D, 0 < ⟪v, p⟫_ℝ := by
  refine ⟨fun h v hv ↦ exists_inner_pos_of_hull_eq_top h hv, fun h ↦ ?_⟩
  have := FiniteDimensional.completeSpace ℝ H
  set C := PointedCone.hull ℝ D
  have hcl : closure (C : Set H) = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    by_contra hy
    have hC : ((Submodule.closure C : ProperCone ℝ H) : Set H) = closure (C : Set H) :=
      Submodule.coe_closure _
    obtain ⟨w, hw, hyw⟩ := ProperCone.hyperplane_separation'
      (C := (Submodule.closure C : ProperCone ℝ H)) (x₀ := y) (by rwa [← SetLike.mem_coe, hC])
    have hw0 : -w ≠ 0 := by
      rintro h0
      rw [neg_eq_zero.1 h0, inner_zero_right] at hyw
      exact lt_irrefl _ hyw
    obtain ⟨p, hp, hpw⟩ := h _ hw0
    have := hw p (by
      rw [← SetLike.mem_coe, hC]
      exact subset_closure (PointedCone.subset_hull hp))
    rw [inner_neg_left, real_inner_comm] at hpw
    linarith
  have hspan : affineSpan ℝ (C : Set H) = ⊤ := by
    refine (AffineSubspace.coe_eq_univ_iff _).1 (eq_univ_of_univ_subset ?_)
    rw [← hcl]
    exact closure_minimal (subset_affineSpan ℝ _) (AffineSubspace.isClosed_of_finiteDimensional _)
  have hint := C.convex.interior_closure_eq_interior_of_nonempty_interior
    (C.convex.interior_nonempty_iff_affineSpan_eq_top.2 hspan)
  rw [hcl, interior_univ] at hint
  exact SetLike.coe_injective (eq_univ_of_univ_subset (hint.le.trans interior_subset))

/-! ### The cosine measure -/

/-- The **cosine measure** of `D` is at least `δ` ([NW, (9.21)][NW]): for every `v ≠ 0` some
nonzero `p ∈ D` has `δ ‖v‖ ‖p‖ ≤ ⟪v, p⟫`, so it makes an angle of cosine at least `δ` with `v`. For
a nonempty finite set `D` of nonzero vectors in a space `≠ 0` this is `δ ≤ κ(D)` with
`κ(D) = min_{v ≠ 0} max_{p ∈ D} ⟪v, p⟫ / (‖v‖ ‖p‖)`. -/
def CosineMeasureGe (D : Set H) (δ : ℝ) : Prop :=
  ∀ v : H, v ≠ 0 → ∃ p ∈ D, p ≠ 0 ∧ δ * (‖v‖ * ‖p‖) ≤ ⟪v, p⟫_ℝ

/-- More directions and a smaller constant keep the bound on the cosine measure. -/
theorem CosineMeasureGe.mono (h : CosineMeasureGe D δ) (hD : D ⊆ D') (hδ : δ' ≤ δ) :
    CosineMeasureGe D' δ' := fun v hv ↦ by
  obtain ⟨p, hp, hp0, hle⟩ := h v hv
  exact ⟨p, hD hp, hp0, (mul_le_mul_of_nonneg_right hδ (by positivity)).trans hle⟩

/-- **Positive spanning sets have a positive cosine measure**: in finite dimension the conic hull of
`D` is the whole space if and only if the cosine measure of `D` is at least some `δ > 0`. The set
`D` need not be finite; the proof is by compactness of the unit sphere. -/
theorem hull_eq_top_iff_exists_cosineMeasureGe [FiniteDimensional ℝ H] :
    PointedCone.hull ℝ D = ⊤ ↔ ∃ δ > 0, CosineMeasureGe D δ := by
  rw [hull_eq_top_iff_forall_exists_inner_pos]
  constructor
  · intro h
    have := FiniteDimensional.proper ℝ H
    choose! P hPD hP using h
    have hS : ∀ v ∈ Metric.sphere (0 : H) 1, v ≠ 0 := fun v hv h0 ↦ by simp [h0] at hv
    have hP0 : ∀ v ∈ Metric.sphere (0 : H) 1, 0 < ‖P v‖ := fun v hv ↦ by
      refine norm_pos_iff.2 fun h0 ↦ ?_
      have := hP v (hS v hv)
      rw [h0, inner_zero_right] at this
      exact lt_irrefl _ this
    obtain ⟨t, htS, ht⟩ := (isCompact_sphere (0 : H) 1).elim_nhds_subcover
      (fun v ↦ {w | ⟪v, P v⟫_ℝ / 2 < ⟪w, P v⟫_ℝ}) fun v hv ↦
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds
          (by simpa using half_lt_self (hP v (hS v hv)))
    have hev : ∃ δ > 0, ∀ v ∈ t, δ * ‖P v‖ ≤ ⟪v, P v⟫_ℝ / 2 := by
      have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ t, δ * ‖P v‖ ≤ ⟪v, P v⟫_ℝ / 2 := by
        refine (Finset.eventually_all t).2 fun v hv ↦ ?_
        have hc : Tendsto (fun δ : ℝ ↦ δ * ‖P v‖) (𝓝[>] 0) (𝓝 0) := by
          have : Continuous fun δ : ℝ ↦ δ * ‖P v‖ := by fun_prop
          exact (this.tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
        exact hc.eventually_le_const (half_pos (hP v (hS v (htS v hv))))
      obtain ⟨δ, hδ, hδ0⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨δ, hδ0, hδ⟩
    obtain ⟨δ, hδ, hδt⟩ := hev
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    have hw' := norm_pos_iff.2 hw
    have hmem : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : H) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hw'.ne']
    obtain ⟨v, hv, hlt⟩ := mem_iUnion₂.1 (ht hmem)
    refine ⟨P v, hPD v (hS v (htS v hv)), norm_pos_iff.1 (hP0 v (htS v hv)), ?_⟩
    have h1 := (hδt v hv).trans (le_of_lt hlt)
    rw [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ hw'] at h1
    linarith
  · rintro ⟨δ, hδ, h⟩ v hv
    obtain ⟨p, hp, hp0, hle⟩ := h v hv
    have := norm_pos_iff.2 hv
    have := norm_pos_iff.2 hp0
    exact ⟨p, hp, lt_of_lt_of_le (by positivity) hle⟩

/-- A **finite positive spanning set** in finite dimension satisfies the two conditions
[NW, (9.21), (9.22)][NW] on the directions of a pattern search: for some `δ > 0` and
`0 < βmin ≤ βmax` the elements `p` with `βmin ≤ ‖p‖ ≤ βmax` have cosine measure at least `δ`, and
these are all elements except `0`. -/
theorem exists_cosineMeasureGe_of_finite [FiniteDimensional ℝ H] (hfin : D.Finite)
    (h : PointedCone.hull ℝ D = ⊤) : ∃ δ βmin βmax : ℝ, 0 < δ ∧ 0 < βmin ∧ βmin ≤ βmax ∧
      CosineMeasureGe {p ∈ D | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ ∧
      ∀ p ∈ D, p ≠ 0 → βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax := by
  obtain ⟨δ, hδ, hD⟩ := hull_eq_top_iff_exists_cosineMeasureGe.1 h
  have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ p ∈ D, p ≠ 0 → β ≤ ‖p‖ := by
    refine (eventually_all_finite hfin).2 fun p _ ↦ ?_
    rcases eq_or_ne p 0 with hp | hp
    · simp [hp]
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (norm_pos_iff.2 hp))] with β hβ _
      exact le_of_lt hβ
  obtain ⟨βmin, hmin, hpos⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨M, hM⟩ := (hfin.image norm).bddAbove
  have hall : ∀ p ∈ D, p ≠ 0 → βmin ≤ ‖p‖ ∧ ‖p‖ ≤ max βmin M := fun p hp hp0 ↦
    ⟨hmin p hp hp0, (hM (mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩
  refine ⟨δ, βmin, max βmin M, hδ, hpos, le_max_left _ _, fun v hv ↦ ?_, hall⟩
  obtain ⟨p, hp, hp0, hle⟩ := hD v hv
  exact ⟨p, ⟨hp, hall p hp hp0⟩, hp0, hle⟩

/-- **One line is not enough**: if `dim H ≥ 2` (or `H` has infinite dimension) and `p ≠ 0`, the
cosine measure of `{p, -p}` is `0`, as [NW, Exercise 9.9][NW] states for `p = eᵢ` in `ℝⁿ` (for
`n = 1` the cosine measure is `1`). -/
theorem cosineMeasureGe_pair_iff (hH : 1 < Module.rank ℝ H) {p : H} (hp : p ≠ 0) :
    CosineMeasureGe {p, -p} δ ↔ δ ≤ 0 := by
  constructor
  · intro h
    have hne : (ℝ ∙ p)ᗮ ≠ ⊥ := by
      rw [Ne, Submodule.orthogonal_eq_bot_iff]
      intro htop
      have := rank_span_le (R := ℝ) ({p} : Set H)
      rw [htop, rank_top, Cardinal.mk_singleton] at this
      exact hH.not_ge this
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvp : ⟪v, p⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 hv
    obtain ⟨q, hq, hq0, hle⟩ := h v hv0
    have hz : ⟪v, q⟫_ℝ = 0 := by
      rcases hq with rfl | rfl
      · exact hvp
      · rw [inner_neg_right, hvp, neg_zero]
    rw [hz] at hle
    have := norm_pos_iff.2 hv0
    have := norm_pos_iff.2 hq0
    exact nonpos_of_mul_nonpos_left hle (by positivity)
  · intro hδ v _
    rcases le_total 0 ⟪v, p⟫_ℝ with h | h
    · exact ⟨p, by simp, hp, (mul_nonpos_of_nonpos_of_nonneg hδ (by positivity)).trans h⟩
    · refine ⟨-p, by simp, neg_ne_zero.2 hp,
        (mul_nonpos_of_nonpos_of_nonneg hδ (by positivity)).trans ?_⟩
      rw [inner_neg_right]
      linarith

/-! ### Two examples -/

section Examples

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ H)

/-- The **coordinate directions** `±eᵢ` of an orthonormal basis, the set [NW, (9.23)][NW]. -/
noncomputable def coordinateDirections : Set H := range b ∪ range fun i ↦ -b i

/-- The coordinate directions are unit vectors. -/
theorem norm_eq_one_of_mem_coordinateDirections {p : H} (hp : p ∈ coordinateDirections b) :
    ‖p‖ = 1 := by
  rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp

/-- **The cosine measure of the coordinate directions is `1 / √n`** in dimension `n ≥ 1`
([NW, Exercise 9.8][NW]). -/
theorem cosineMeasureGe_coordinateDirections_iff [Nonempty ι] :
    CosineMeasureGe (coordinateDirections b) δ ↔ δ ≤ 1 / √(Fintype.card ι) := by
  have hn : (0 : ℝ) < √(Fintype.card ι) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  constructor
  · intro h
    have hin : ∀ i, ⟪∑ j, b j, b i⟫_ℝ = 1 := fun i ↦ by
      classical
      simp [sum_inner, b.inner_eq_ite]
    have hv : ‖∑ j, b j‖ = √(Fintype.card ι) := by
      rw [norm_eq_sqrt_real_inner, inner_sum, Finset.sum_congr rfl fun i _ ↦ hin i]
      simp
    obtain ⟨p, hp, -, hle⟩ := h (∑ j, b j) (norm_pos_iff.1 (hv ▸ hn))
    rw [hv, norm_eq_one_of_mem_coordinateDirections b hp, mul_one] at hle
    rw [le_div_iff₀ hn]
    refine hle.trans ?_
    rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (hin i).le
    · rw [inner_neg_right, hin i]
      norm_num
  · intro hδ v _
    obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |⟪v, b i⟫_ℝ|
    have hv : ‖v‖ ≤ √(Fintype.card ι) * |⟪v, b i⟫_ℝ| := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs, ← b.sum_sq_inner_left v]
      calc ∑ j, ⟪v, b j⟫_ℝ ^ 2 ≤ ∑ _j : ι, ⟪v, b i⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ sq_le_sq.2 (hi j)
        _ = _ := by simp
    have h1 : δ * ‖v‖ ≤ |⟪v, b i⟫_ℝ| := by
      calc δ * ‖v‖ ≤ 1 / √(Fintype.card ι) * ‖v‖ := by gcongr
        _ ≤ 1 / √(Fintype.card ι) * (√(Fintype.card ι) * |⟪v, b i⟫_ℝ|) := by gcongr
        _ = _ := by field_simp
    rcases le_total 0 ⟪v, b i⟫_ℝ with h | h
    · refine ⟨b i, .inl ⟨i, rfl⟩, b.orthonormal.ne_zero i, ?_⟩
      rwa [b.norm_eq_one, mul_one, ← abs_of_nonneg h]
    · refine ⟨-b i, .inr ⟨i, rfl⟩, neg_ne_zero.2 (b.orthonormal.ne_zero i), ?_⟩
      rwa [norm_neg, b.norm_eq_one, mul_one, inner_neg_right, ← abs_of_nonpos h]

/-- The coordinate directions span the space positively. -/
theorem hull_coordinateDirections : PointedCone.hull ℝ (coordinateDirections b) = ⊤ := by
  have := b.toBasis.finiteDimensional_of_finite
  refine hull_eq_top_iff_forall_exists_inner_pos.2 fun v hv ↦ ?_
  by_contra! h
  refine hv (InnerProductSpace.ext_inner_right_basis (𝕜 := ℝ) b.toBasis fun i ↦ ?_)
  have h1 := h _ (.inl ⟨i, rfl⟩)
  have h2 := h _ (.inr ⟨i, rfl⟩)
  rw [inner_neg_right] at h2
  rw [OrthonormalBasis.coe_toBasis, inner_zero_left]
  linarith

/-- The `n + 1` **simplex directions** `e / (2n) - eᵢ` and `e / (2n)`, with `e = ∑ eᵢ` for an
orthonormal basis of a space of dimension `n`, the set [NW, (9.24)][NW]. -/
noncomputable def simplexDirections : Set H :=
  insert ((2 * Fintype.card ι : ℝ)⁻¹ • ∑ j, b j)
    (range fun i ↦ (2 * Fintype.card ι : ℝ)⁻¹ • ∑ j, b j - b i)

/-- **The `n + 1` simplex directions span the space positively**. So they have cosine measure at
least some `δ > 0` (`ConvexAnalysis.hull_eq_top_iff_exists_cosineMeasureGe`), the first part of
[NW, Exercise 9.10][NW]; the value of `δ` is not computed here. -/
theorem hull_simplexDirections : PointedCone.hull ℝ (simplexDirections b) = ⊤ := by
  have := b.toBasis.finiteDimensional_of_finite
  refine hull_eq_top_iff_forall_exists_inner_pos.2 fun v hv ↦ ?_
  by_contra! h
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    exact hv (InnerProductSpace.ext_inner_right_basis (𝕜 := ℝ) b.toBasis
      fun i ↦ hι.elim i)
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set S := ∑ j, ⟪v, b j⟫_ℝ
  have h0 : (2 * Fintype.card ι : ℝ)⁻¹ * S ≤ 0 := by
    simpa [inner_smul_right, inner_sum] using h _ (mem_insert_self _ _)
  have h1 : ∀ i, (2 * Fintype.card ι : ℝ)⁻¹ * S ≤ ⟪v, b i⟫_ℝ := fun i ↦ by
    simpa [inner_sub_right, inner_smul_right, inner_sum] using
      h _ (mem_insert_of_mem _ ⟨i, rfl⟩)
  have h2 : S / 2 ≤ S := by
    calc S / 2 = ∑ _i : ι, (2 * Fintype.card ι : ℝ)⁻¹ * S := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
      _ ≤ S := Finset.sum_le_sum fun i _ ↦ h1 i
  have hS : S = 0 := by
    have : S ≤ 0 := nonpos_of_mul_nonpos_right h0 (by positivity)
    linarith
  rw [hS, mul_zero] at h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h1 i).1 hS
  refine hv (InnerProductSpace.ext_inner_right_basis (𝕜 := ℝ) b.toBasis fun i ↦ ?_)
  simpa using h3 i (Finset.mem_univ i)

end Examples

end ConvexAnalysis
