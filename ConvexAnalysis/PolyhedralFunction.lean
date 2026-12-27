/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.HoffmanBound
public import ConvexAnalysis.SubgradientExistence
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

/-!
# Polyhedral convex functions

Functions `P : H → (-∞, ∞]` whose epigraph is the solution set of finitely many continuous linear
inequalities [R, Section 19][R]: maxima of finitely many affine functions on a polyhedron, and `⊤`
outside. The file has the constructions that problems from applications use, and an existence
theorem for minimizers of `h (A x) + P x` with strongly convex `h`, which need not be coercive. The
exponent `1 / 2` of these functions is in `KLPolyhedral.lean`.

## Main definitions

* `ConvexAnalysis.IsPolyhedralFun P`: `P` is a polyhedral convex function without the value `⊥`.

## Main statements

* Properties: `ConvexAnalysis.IsPolyhedralFun.convexFun`,
  `ConvexAnalysis.IsPolyhedralFun.lowerSemicontinuous`, and
  `ConvexAnalysis.IsPolyhedralFun.nonempty_subdifferential`, **subgradients on the whole domain**
  [R, Theorem 23.10][R].
* Operations: sums (`ConvexAnalysis.IsPolyhedralFun.add`, `ConvexAnalysis.IsPolyhedralFun.sum`),
  nonnegative multiples (`ConvexAnalysis.IsPolyhedralFun.const_mul`), maxima
  (`ConvexAnalysis.IsPolyhedralFun.sup`, `ConvexAnalysis.IsPolyhedralFun.iSup`), compositions with
  linear and affine maps (`ConvexAnalysis.IsPolyhedralFun.comp`,
  `ConvexAnalysis.IsPolyhedralFun.comp_add_const`).
* Examples: affine functions, constants and `⊤`, `μ |a x|`, `μ ‖x‖₁`
  (`ConvexAnalysis.isPolyhedralFun_mul_sum_abs`), `r max (a x - b) 0`
  (`ConvexAnalysis.isPolyhedralFun_mul_max_zero`), indicator functions of polyhedra given by
  inequalities and equations (`ConvexAnalysis.isPolyhedralFun_convexIndicator_of_eq`), of boxes and
  of the nonnegative orthant.
* Polyhedral sets: `ConvexAnalysis.isPolyhedralFun_convexIndicator_iff` (indicator functions),
  `ConvexAnalysis.isPolyhedralFun_iff_isPolyhedralSet_epigraph` (epigraphs),
  `ConvexAnalysis.IsPolyhedralFun.isPolyhedralSet_setOf_le` (sublevel sets) and
  `ConvexAnalysis.IsPolyhedralFun.isPolyhedralSet_effectiveDomain` (domains).
* `ConvexAnalysis.IsPolyhedralFun.exists_isMinOn_comp_add`: **existence of minimizers** of
  `h (A x) + P x` for strongly convex `h`, if the function is bounded below.
* `ConvexAnalysis.StrongConvexOn.mul_norm_sub_sq_le_of_midpoint`: strong convexity of `h` at a
  midpoint for the values of `h (A x) + P x`, behind the existence theorem and the growth in
  `KLPolyhedral.lean`.

## Implementation notes

The definition describes the epigraph and not the function, which avoids maxima over finite sets and
the case distinction for `⊤`. The functionals are continuous, so that polyhedral functions are lower
semicontinuous in infinite dimension as well. The epigraph is polyhedral in the sense of
`ConvexAnalysis.IsPolyhedralSet` (`ConvexAnalysis.PolyhedralSet`); the inequalities are kept in the
form `a i x - b i ≤ t` and `c j x ≤ d j` here, since the proofs need the coefficient of `t`.

PaperLib (`google-deepmind/formal-papers`, `VariationalAnalysis/PolyhedralFunction.lean`) has
`IsPolyhedralConvexFun`, a proper function whose epigraph is a convex polyhedron, with lower
semicontinuity, indicators, compositions with linear maps, maxima of affine functions, and in finite
dimension the representation as such a maximum, which is the definition here, and Lipschitz
continuity on the domain. The constant `⊤` is polyhedral here and not there; this keeps sums and
compositions free of conditions on the domains. It also has the existence of minimizers of linear
functions on polyhedra; the sums, multiples and the existence theorem above were not found there.
Nothing is adapted from it. Mathlib has no polyhedral functions.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 19 and 23.

## Tags

polyhedral function, polyhedron, piecewise linear, indicator function, hinge loss, existence of
minimizers
-/

@[expose] public section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Polyhedral functions -/

section Polyhedral

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {P Q : H → EReal}

/-- `P : H → [-∞, ∞]` is a **polyhedral convex function** [R, Section 19][R] that never takes the
value `-∞`: it is the maximum of finitely many, at least one, continuous affine functions
`a i x - b i` on the polyhedron `{x | c j x ≤ d j}`, and `⊤` outside. The definition describes the
epigraph, `P x ≤ t ↔ (∀ i, a i x - b i ≤ t) ∧ ∀ j, c j x ≤ d j`, which avoids maxima and cases. The
constant function `⊤` is included. Index types other than `Fin` are allowed by
`ConvexAnalysis.IsPolyhedralFun.of_finite`. -/
def IsPolyhedralFun (P : H → EReal) : Prop :=
  ∃ (m n : ℕ) (a : Fin (m + 1) → H →L[ℝ] ℝ) (b : Fin (m + 1) → ℝ) (c : Fin n → H →L[ℝ] ℝ)
    (d : Fin n → ℝ), ∀ (x : H) (t : ℝ), P x ≤ t ↔ (∀ i, a i x - b i ≤ t) ∧ ∀ j, c j x ≤ d j

/-- A function whose epigraph is given by finitely many inequalities `a i x - b i ≤ t`, at least
one, and `c j x ≤ d j` is polyhedral, for any finite index types. -/
theorem IsPolyhedralFun.of_finite {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]
    (a : ι → H →L[ℝ] ℝ) (b : ι → ℝ) (c : κ → H →L[ℝ] ℝ) (d : κ → ℝ)
    (h : ∀ (x : H) (t : ℝ), P x ≤ t ↔ (∀ i, a i x - b i ≤ t) ∧ ∀ j, c j x ≤ d j) :
    IsPolyhedralFun P := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    exact (f (Classical.arbitrary ι)).elim0)
  exact ⟨m, n, a ∘ f.symm, b ∘ f.symm, c ∘ e.symm, d ∘ e.symm, fun x t ↦ (h x t).trans
    (and_congr (f.symm.surjective.forall) (e.symm.surjective.forall))⟩

namespace IsPolyhedralFun

/-- A polyhedral function never takes the value `⊥`. -/
theorem bot_lt (hP : IsPolyhedralFun P) (x : H) : ⊥ < P x := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  refine bot_lt_iff_ne_bot.2 fun h0 ↦ ?_
  have := ((h x (a 0 x - b 0 - 1)).1 (by simp [h0])).1 0
  linarith

/-- Where a polyhedral function is finite, one of its affine pieces attains it. -/
private theorem exists_eq {m n : ℕ} {a : Fin (m + 1) → H →L[ℝ] ℝ} {b : Fin (m + 1) → ℝ}
    {c : Fin n → H →L[ℝ] ℝ} {d : Fin n → ℝ}
    (h : ∀ (x : H) (t : ℝ), P x ≤ t ↔ (∀ i, a i x - b i ≤ t) ∧ ∀ j, c j x ≤ d j) {x : H}
    (hx : P x < ⊤) : ∃ i, P x = ((a i x - b i : ℝ) : EReal) := by
  obtain ⟨s, hs, -⟩ := EReal.lt_iff_exists_real_btwn.1 hx
  have h1 := (h x s).1 hs.le
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ a i x - b i
  refine ⟨i, le_antisymm ((h x _).2 ⟨hi, h1.2⟩) (le_of_not_gt fun hlt ↦ ?_)⟩
  obtain ⟨t, ht, ht'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  rw [EReal.coe_lt_coe_iff] at ht'
  linarith [((h x t).1 ht.le).1 i]

/-- A polyhedral function is lower semicontinuous. -/
theorem lowerSemicontinuous (hP : IsPolyhedralFun P) : LowerSemicontinuous P := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  intro x y hy
  obtain ⟨t, hyt, htx⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have h1 : IsClosed {x | P x ≤ t} := by
    have : {x | P x ≤ t} = {x | ∀ i, a i x ≤ t + b i} ∩ {x | ∀ j, c j x ≤ d j} := by
      ext x
      simp [h]
    rw [this]
    exact (isClosed_setOf_forall_le a _).inter (isClosed_setOf_forall_le c d)
  filter_upwards [h1.isOpen_compl.mem_nhds (show x ∈ {x | P x ≤ t}ᶜ from not_le.2 htx)] with w hw
  exact hyt.trans (not_le.1 hw)

/-- A polyhedral function is convex. -/
theorem convexFun (hP : IsPolyhedralFun P) : ConvexFun P := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy α β hα hβ hαβ
  simp only [mem_epigraph] at hx hy
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_epigraph]
  rw [h] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e : b i = α * b i + β * b i := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx.1 i) hα, mul_le_mul_of_nonneg_left (hy.1 i) hβ]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e : d j = α * d j + β * d j := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx.2 j) hα, mul_le_mul_of_nonneg_left (hy.2 j) hβ]

/-- The sum of two polyhedral functions is polyhedral [R, Theorem 19.4][R]. -/
theorem add (hP : IsPolyhedralFun P) (hQ : IsPolyhedralFun Q) :
    IsPolyhedralFun fun x ↦ P x + Q x := by
  have hPb := hP.bot_lt
  have hQb := hQ.bot_lt
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  obtain ⟨m', n', a', b', c', d', h'⟩ := hQ
  refine .of_finite (fun i : Fin (m + 1) × Fin (m' + 1) ↦ a i.1 + a' i.2) (fun i ↦ b i.1 + b' i.2)
    (Sum.elim c c') (Sum.elim d d') fun x t ↦ ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨hP', hQ'⟩ := (EReal.add_ne_top_iff_ne_top₂ (hPb x).ne' (hQb x).ne').1
      (hx.trans_lt (EReal.coe_lt_top t)).ne
    obtain ⟨p, hp⟩ : ∃ p : ℝ, P x = p := ⟨_, (EReal.coe_toReal hP' (hPb x).ne').symm⟩
    obtain ⟨q, hq⟩ : ∃ q : ℝ, Q x = q := ⟨_, (EReal.coe_toReal hQ' (hQb x).ne').symm⟩
    rw [hp, hq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
    have h1 := (h x p).1 hp.le
    have h2 := (h' x q).1 hq.le
    refine ⟨fun i ↦ ?_, by rintro (j | j); exacts [h1.2 j, h2.2 j]⟩
    have h3 := h1.1 i.1
    have h4 := h2.1 i.2
    change a i.1 x + a' i.2 x - (b i.1 + b' i.2) ≤ t
    linarith
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ a i x - b i
    obtain ⟨i', hi'⟩ := Finite.exists_max fun i ↦ a' i x - b' i
    have h3 := (h x _).2 ⟨hi, fun j ↦ h2 (.inl j)⟩
    have h4 := (h' x _).2 ⟨hi', fun j ↦ h2 (.inr j)⟩
    refine (add_le_add h3 h4).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have : a i x + a' i' x - (b i + b' i') ≤ t := h1 (i, i')
    linarith

/-- `ConvexAnalysis.IsPolyhedralFun.add` for the sum `P + Q` of functions, the form in the sum
rules. -/
theorem add' (hP : IsPolyhedralFun P) (hQ : IsPolyhedralFun Q) : IsPolyhedralFun (P + Q) :=
  hP.add hQ

/-- The maximum of two polyhedral functions is polyhedral. -/
theorem sup (hP : IsPolyhedralFun P) (hQ : IsPolyhedralFun Q) :
    IsPolyhedralFun fun x ↦ P x ⊔ Q x := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  obtain ⟨m', n', a', b', c', d', h'⟩ := hQ
  refine .of_finite (Sum.elim a a') (Sum.elim b b') (Sum.elim c c') (Sum.elim d d') fun x t ↦ ?_
  rw [sup_le_iff, h, h']
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  tauto

/-- The composition of a polyhedral function with a continuous linear map is polyhedral, part of
[R, Corollary 19.3.1][R]. -/
theorem comp {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] (hP : IsPolyhedralFun P)
    (A : K →L[ℝ] H) : IsPolyhedralFun fun x ↦ P (A x) := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  exact ⟨m, n, fun i ↦ a i ∘L A, b, fun j ↦ c j ∘L A, d, fun x t ↦ h (A x) t⟩

end IsPolyhedralFun

/-- A continuous affine function `a x - b` is polyhedral. -/
theorem isPolyhedralFun_coe_clm_sub (a : H →L[ℝ] ℝ) (b : ℝ) :
    IsPolyhedralFun fun x ↦ ((a x - b : ℝ) : EReal) :=
  .of_finite (ι := Unit) (κ := Empty) (fun _ ↦ a) (fun _ ↦ b) Empty.elim Empty.elim fun x t ↦ by
    simp only [EReal.coe_le_coe_iff, forall_const, IsEmpty.forall_iff, and_true]

/-- A constant function is polyhedral. -/
theorem isPolyhedralFun_const (r : ℝ) : IsPolyhedralFun fun _ : H ↦ (r : EReal) := by
  simpa using isPolyhedralFun_coe_clm_sub (0 : H →L[ℝ] ℝ) (-r)

/-- A finite sum of polyhedral functions is polyhedral. -/
theorem IsPolyhedralFun.sum {ι : Type*} {s : Finset ι} {P : ι → H → EReal}
    (hP : ∀ i ∈ s, IsPolyhedralFun (P i)) : IsPolyhedralFun fun x ↦ ∑ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyhedralFun_const (H := H) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hP i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hP j (Finset.mem_insert_of_mem hj))

/-- `ConvexAnalysis.IsPolyhedralFun.sum` for the sum `∑ i ∈ s, P i` of functions, the form in the
sum rules. -/
theorem IsPolyhedralFun.sum' {ι : Type*} {s : Finset ι} {P : ι → H → EReal}
    (hP : ∀ i ∈ s, IsPolyhedralFun (P i)) : IsPolyhedralFun (∑ i ∈ s, P i) := by
  simpa only [Finset.sum_fn] using IsPolyhedralFun.sum hP

/-! ### Polyhedral functions and polyhedral sets -/

/-- **The indicator function of `C` is polyhedral iff `C` is a polyhedral set** (compare the
examples in [R, Section 19][R]). -/
theorem isPolyhedralFun_convexIndicator_iff {C : Set H} :
    IsPolyhedralFun (convexIndicator C) ↔ IsPolyhedralSet C := by
  constructor
  · rintro ⟨m, n, a, b, c, d, h⟩
    refine .of_finite (Sum.elim a c) (Sum.elim b d) fun x ↦ ?_
    have h0 := h x 0
    simp only [sub_nonpos] at h0
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← h0]
    by_cases hx : x ∈ C <;> simp [hx]
  · rintro ⟨n, c, d, rfl⟩
    refine .of_finite (ι := Unit) (fun _ ↦ 0) (fun _ ↦ 0) c d fun x t ↦ ?_
    by_cases hx : x ∈ {x | ∀ j, c j x ≤ d j}
    · simpa [convexIndicator_of_mem hx] using fun _ ↦ hx
    · simpa [convexIndicator_of_notMem hx] using fun _ ↦ hx

/-- The indicator function of a polyhedral set is polyhedral. -/
theorem IsPolyhedralSet.isPolyhedralFun_convexIndicator {C : Set H} (hC : IsPolyhedralSet C) :
    IsPolyhedralFun (convexIndicator C) :=
  isPolyhedralFun_convexIndicator_iff.2 hC

/-- The constant function `⊤` is polyhedral. -/
theorem isPolyhedralFun_top : IsPolyhedralFun fun _ : H ↦ (⊤ : EReal) :=
  .of_finite (ι := Unit) (κ := Unit) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ -1) fun x t ↦ by
    simp

/-- **A function without the value `⊥` is polyhedral iff its epigraph is a polyhedral set**, the
definition of [R, Section 19][R]. A function with a polyhedral epigraph may be `⊥`, as the constant
`⊥`; this is excluded in `ConvexAnalysis.IsPolyhedralFun`. -/
theorem isPolyhedralFun_iff_isPolyhedralSet_epigraph (hP : ∀ x, ⊥ < P x) :
    IsPolyhedralFun P ↔ IsPolyhedralSet (epigraph P) := by
  constructor
  · rintro ⟨m, n, a, b, c, d, h⟩
    refine .of_finite (Sum.elim (fun i ↦ a i ∘L .fst ℝ H ℝ - .snd ℝ H ℝ) fun j ↦ c j ∘L .fst ℝ H ℝ)
      (Sum.elim b d) fun p ↦ ?_
    simp only [mem_epigraph, h, Sum.forall, Sum.elim_inl, Sum.elim_inr, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      sub_le_comm]
  · rintro ⟨n, c, d, h⟩
    -- the constraints are `ℓ j x + s j t ≤ d j`
    set ℓ : Fin n → H →L[ℝ] ℝ := fun j ↦ c j ∘L .inl ℝ H ℝ
    set s : Fin n → ℝ := fun j ↦ c j (0, 1)
    have hc : ∀ j x t, c j (x, t) = ℓ j x + t * s j := fun j x t ↦ by
      have e : ((x, t) : H × ℝ) = (x, 0) + t • (0, 1) := by simp
      rw [e, map_add, map_smul]
      rfl
    have hepi : ∀ x (t : ℝ), P x ≤ t ↔ ∀ j, ℓ j x + t * s j ≤ d j := fun x t ↦ by
      simpa only [mem_epigraph, mem_ofPred_eq, hc] using Set.ext_iff.1 h (x, t)
    by_cases htop : ∀ x, P x = ⊤
    · rw [show P = fun _ ↦ ⊤ from funext htop]
      exact isPolyhedralFun_top
    push Not at htop
    obtain ⟨x₀, hx₀⟩ := htop
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, P x₀ = t₀ := ⟨_, (EReal.coe_toReal hx₀ (hP x₀).ne').symm⟩
    -- the epigraph contains an upward half-line and no downward one
    have hs : ∀ j, s j ≤ 0 := fun j ↦ by
      by_contra! hj
      have h1 := (hepi x₀ (max t₀ ((d j - ℓ j x₀ + 1) / s j))).1
        (ht₀.le.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))) j
      have h2 := mul_le_mul_of_nonneg_right (le_max_right t₀ ((d j - ℓ j x₀ + 1) / s j)) hj.le
      rw [div_mul_cancel₀ _ hj.ne'] at h2
      linarith
    have : Nonempty {j // s j < 0} := by
      by_contra! hne
      have hs0 : ∀ j, s j = 0 := fun j ↦ (hs j).antisymm (not_lt.1 fun hj ↦ hne.elim ⟨j, hj⟩)
      have h1 := (hepi x₀ (t₀ - 1)).2 fun j ↦ by
        simpa [hs0 j] using (hepi x₀ t₀).1 ht₀.le j
      rw [ht₀, EReal.coe_le_coe_iff] at h1
      linarith
    refine .of_finite (fun j : {j // s j < 0} ↦ (-s j)⁻¹ • ℓ j) (fun j ↦ (-s j)⁻¹ * d j)
      (fun j : {j // s j = 0} ↦ ℓ j) (fun j ↦ d j) fun x t ↦ (hepi x t).trans ?_
    have h1 : ∀ j, s j < 0 → (((-s j)⁻¹ • ℓ j) x - (-s j)⁻¹ * d j ≤ t ↔ ℓ j x + t * s j ≤ d j) :=
      fun j hj ↦ by
        rw [_root_.smul_apply, smul_eq_mul, ← mul_sub, inv_mul_le_iff₀ (neg_pos.2 hj)]
        constructor <;> intro h <;> linarith
    simp only [Subtype.forall]
    refine ⟨fun h2 ↦ ⟨fun j hj ↦ (h1 j hj).2 (h2 j), fun j hj ↦ by simpa [hj] using h2 j⟩,
      fun ⟨h2, h3⟩ j ↦ ?_⟩
    rcases (hs j).lt_or_eq with hj | hj
    · exact (h1 j hj).1 (h2 j hj)
    · simpa [hj] using h3 j hj

/-- The epigraph of a polyhedral function is polyhedral. The converse for functions without the
value `⊥` is in `ConvexAnalysis.isPolyhedralFun_iff_isPolyhedralSet_epigraph`. -/
theorem IsPolyhedralFun.isPolyhedralSet_epigraph (hP : IsPolyhedralFun P) :
    IsPolyhedralSet (epigraph P) :=
  (isPolyhedralFun_iff_isPolyhedralSet_epigraph hP.bot_lt).1 hP

/-- The sublevel sets of a polyhedral function are polyhedral [R, Section 19][R]. -/
theorem IsPolyhedralFun.isPolyhedralSet_setOf_le (hP : IsPolyhedralFun P) (t : ℝ) :
    IsPolyhedralSet {x | P x ≤ t} := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  refine .of_finite (Sum.elim a c) (Sum.elim (fun i ↦ t + b i) d) fun x ↦ ?_
  simp only [mem_ofPred_eq, h, Sum.forall, Sum.elim_inl, Sum.elim_inr, sub_le_iff_le_add]

/-- The effective domain of a polyhedral function is polyhedral. -/
theorem IsPolyhedralFun.isPolyhedralSet_effectiveDomain (hP : IsPolyhedralFun P) :
    IsPolyhedralSet (effectiveDomain P) := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  refine .of_finite c d fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨t, ht, -⟩ := EReal.lt_iff_exists_real_btwn.1 (mem_effectiveDomain.1 hx)
    exact ((h x t).1 ht.le).2
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ a i x - b i
    exact ((h x _).2 ⟨hi, hx⟩).trans_lt (EReal.coe_lt_top _)

/-- The indicator function of a polyhedron `{x | c j x ≤ d j}` is polyhedral. -/
theorem isPolyhedralFun_convexIndicator {κ : Type*} [Finite κ] (c : κ → H →L[ℝ] ℝ) (d : κ → ℝ) :
    IsPolyhedralFun (convexIndicator {x | ∀ j, c j x ≤ d j}) :=
  (isPolyhedralSet_setOf_forall_le c d).isPolyhedralFun_convexIndicator

/-- `μ |a x|` is polyhedral, for a continuous linear functional `a` and `μ ≥ 0`. -/
theorem isPolyhedralFun_mul_abs {μ : ℝ} (hμ : 0 ≤ μ) (a : H →L[ℝ] ℝ) :
    IsPolyhedralFun fun x ↦ ((μ * |a x| : ℝ) : EReal) := by
  have h := (isPolyhedralFun_coe_clm_sub (μ • a) 0).sup (isPolyhedralFun_coe_clm_sub (-(μ • a)) 0)
  convert h using 2 with x
  change _ = ((μ * a x - 0 : ℝ) : EReal) ⊔ ((-(μ * a x) - 0 : ℝ) : EReal)
  rw [← EReal.coe_strictMono.monotone.map_sup, sub_zero, sub_zero, ← abs_eq_max_neg, abs_mul,
    abs_of_nonneg hμ]

/-- The `ℓ¹` norm `μ ∑ i, |x i|` with a factor `μ ≥ 0` is polyhedral. -/
theorem isPolyhedralFun_mul_sum_abs {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 ≤ μ) :
    IsPolyhedralFun fun x : EuclideanSpace ℝ ι ↦ ((μ * ∑ i, |x i| : ℝ) : EReal) := by
  have h := IsPolyhedralFun.sum (s := Finset.univ) fun i _ ↦
    isPolyhedralFun_mul_abs hμ (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)
  convert h using 2 with x
  rw [Finset.mul_sum, EReal.coe_finsetSum]
  rfl

/-! ### Constructors -/

/-- A nonnegative multiple of a polyhedral function is polyhedral. For the factor `0` this uses
`0 * ⊤ = 0`. -/
theorem IsPolyhedralFun.const_mul (hP : IsPolyhedralFun P) {r : ℝ} (hr : 0 ≤ r) :
    IsPolyhedralFun fun x ↦ (r : EReal) * P x := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa using isPolyhedralFun_const (H := H) 0
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  refine ⟨m, n, fun i ↦ r • a i, fun i ↦ r * b i, c, d, fun x t ↦ ?_⟩
  have h1 : (r : EReal) * P x ≤ t ↔ P x ≤ ((t / r : ℝ) : EReal) := by
    rw [EReal.coe_div, EReal.le_div_iff_mul_le (EReal.coe_pos.2 hr) (EReal.coe_ne_top r), mul_comm]
  rw [h1, h]
  refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  rw [le_div_iff₀ hr]
  change _ ↔ r * a i x - r * b i ≤ t
  constructor <;> intro h <;> linarith

/-- The composition of a polyhedral function with a continuous affine map `x ↦ A x + v` is
polyhedral. -/
theorem IsPolyhedralFun.comp_add_const {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (hP : IsPolyhedralFun P) (A : K →L[ℝ] H) (v : H) : IsPolyhedralFun fun x ↦ P (A x + v) := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hP
  refine ⟨m, n, fun i ↦ a i ∘L A, fun i ↦ b i - a i v, fun j ↦ c j ∘L A, fun j ↦ d j - c j v,
    fun x t ↦ (h (A x + v) t).trans
      (and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_))⟩
  · change _ ↔ a i (A x) - (b i - a i v) ≤ t
    rw [map_add]
    constructor <;> intro h <;> linarith
  · change _ ↔ c j (A x) ≤ d j - c j v
    rw [map_add]
    constructor <;> intro h <;> linarith

/-- The maximum of finitely many, at least one, polyhedral functions is polyhedral. -/
theorem IsPolyhedralFun.iSup {ι : Type*} [Finite ι] [Nonempty ι] {P : ι → H → EReal}
    (hP : ∀ i, IsPolyhedralFun (P i)) : IsPolyhedralFun fun x ↦ ⨆ i, P i x := by
  choose m n a b c d h using hP
  have : Nonempty (Σ i, Fin (m i + 1)) := ⟨⟨Classical.arbitrary ι, 0⟩⟩
  refine .of_finite (fun p : Σ i, Fin (m i + 1) ↦ a p.1 p.2) (fun p ↦ b p.1 p.2)
    (fun p : Σ i, Fin (n i) ↦ c p.1 p.2) (fun p ↦ d p.1 p.2) fun x t ↦ ?_
  simp only [iSup_le_iff, h, Sigma.forall, forall_and]

/-- The maximum of two real functions that are polyhedral as functions to `EReal` is polyhedral. -/
theorem IsPolyhedralFun.coe_max {f g : H → ℝ} (hf : IsPolyhedralFun fun x ↦ (f x : EReal))
    (hg : IsPolyhedralFun fun x ↦ (g x : EReal)) :
    IsPolyhedralFun fun x ↦ ((max (f x) (g x) : ℝ) : EReal) := by
  convert hf.sup hg using 2 with x
  exact EReal.coe_strictMono.monotone.map_sup _ _

/-- **A finite maximum of affine functions is polyhedral**: `x ↦ max_i (a i x - b i)` over a
nonempty finite set of indices. -/
theorem isPolyhedralFun_coe_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (a : ι → H →L[ℝ] ℝ) (b : ι → ℝ) :
    IsPolyhedralFun fun x ↦ ((s.sup' hs fun i ↦ a i x - b i : ℝ) : EReal) := by
  have := hs.to_subtype
  exact .of_finite (fun i : s ↦ a i) (fun i ↦ b i) (fun j : Empty ↦ j.elim) (fun j ↦ j.elim)
    fun x t ↦ by simp [EReal.coe_le_coe_iff, Finset.sup'_le_iff]

/-- The function `r max (a x - b) 0` with `r ≥ 0` is polyhedral. The hinge loss of a support vector
machine is a sum of such terms. -/
theorem isPolyhedralFun_mul_max_zero {r : ℝ} (hr : 0 ≤ r) (a : H →L[ℝ] ℝ) (b : ℝ) :
    IsPolyhedralFun fun x ↦ ((r * max (a x - b) 0 : ℝ) : EReal) := by
  have h := ((isPolyhedralFun_coe_clm_sub a b).sup (isPolyhedralFun_const 0)).const_mul hr
  convert h using 2 with x
  rw [← EReal.coe_strictMono.monotone.map_sup, ← EReal.coe_mul]

/-- The indicator function of a polyhedron given by inequalities `c j x ≤ d j` and equations
`e k x = f k` is polyhedral. -/
theorem isPolyhedralFun_convexIndicator_of_eq {κ κ' : Type*} [Finite κ] [Finite κ']
    (c : κ → H →L[ℝ] ℝ) (d : κ → ℝ) (e : κ' → H →L[ℝ] ℝ) (f : κ' → ℝ) :
    IsPolyhedralFun (convexIndicator {x | (∀ j, c j x ≤ d j) ∧ ∀ k, e k x = f k}) :=
  (isPolyhedralSet_setOf_forall_le_and_forall_eq c d e f).isPolyhedralFun_convexIndicator

/-- The indicator function of a box `{x | ∀ i, l i ≤ x i ∧ x i ≤ u i}` is polyhedral. -/
theorem isPolyhedralFun_convexIndicator_box {ι : Type*} [Fintype ι] (l u : ι → ℝ) :
    IsPolyhedralFun (convexIndicator {x : EuclideanSpace ℝ ι | ∀ i, l i ≤ x i ∧ x i ≤ u i}) :=
  (isPolyhedralSet_euclidean_box l u).isPolyhedralFun_convexIndicator

/-- The indicator function of the nonnegative orthant is polyhedral. -/
theorem isPolyhedralFun_convexIndicator_nonneg {ι : Type*} [Fintype ι] :
    IsPolyhedralFun (convexIndicator {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i}) :=
  isPolyhedralSet_euclidean_nonneg.isPolyhedralFun_convexIndicator

end Polyhedral

/-! ### Subgradients and minimizers -/

section Minimizers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : H → EReal} {z : H}

/-- The tilted function `P + ⟪a, ·⟫` of a polyhedral `P` is polyhedral. -/
theorem IsPolyhedralFun.add_inner (hP : IsPolyhedralFun P) (a : H) :
    IsPolyhedralFun fun y ↦ P y + ((⟪a, y⟫_ℝ : ℝ) : EReal) := by
  simpa using hP.add (isPolyhedralFun_coe_clm_sub (innerSL ℝ a) 0)

/-- A polyhedral function on a Hilbert space has a subgradient at every point of its domain
[R, Theorem 23.10][R]: the vector of an affine piece that attains the value. -/
theorem IsPolyhedralFun.nonempty_subdifferential [CompleteSpace H] (hP : IsPolyhedralFun P)
    (hz : P z < ⊤) : (subdifferential P z).Nonempty := by
  obtain ⟨m, n, a, b, c, d, hab⟩ := hP
  obtain ⟨i, hi⟩ := exists_eq hab hz
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (a i), ?_⟩
  rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe hi]
  intro y
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, map_sub]
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨t, ht, ht'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  rw [EReal.coe_lt_coe_iff] at ht'
  linarith [((hab y t).1 ht.le).1 i]

/-- **Strong convexity at a midpoint** for `h (A x) + P x`: if `h` is `μ`-strongly convex on `U`,
`P` is convex, `P x ≤ p`, `P y ≤ q`, and `s` is a lower bound of the values at `(x + y) / 2`, then
`μ / 4 ‖A x - A y‖² ≤ (h (A x) + p - s) + (h (A y) + q - s)`. -/
theorem StrongConvexOn.mul_norm_sub_sq_le_of_midpoint {H K : Type*} [AddCommGroup H] [Module ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {U : Set K} {h : K → ℝ} {μ : ℝ}
    (hh : StrongConvexOn U μ h) {P : H → EReal} (hP : ConvexFun P) (A : H →ₗ[ℝ] K) {x y : H}
    (hx : A x ∈ U) (hy : A y ∈ U) {p q s : ℝ} (hp : P x ≤ p) (hq : P y ≤ q)
    (hs : ∀ r : ℝ, P ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ r →
      s ≤ h (A ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) + r) :
    μ / 4 * ‖A x - A y‖ ^ 2 ≤ (h (A x) + p - s) + (h (A y) + q - s) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 := hh.2 hx hy h0 h0 (by norm_num)
  have h2 := hs _ (hP.apply_smul_add_smul_le hp hq h0 h0 (by norm_num))
  rw [map_add, map_smul, map_smul] at h2
  simp only [smul_eq_mul] at h1
  linarith

/-- **Existence of minimizers for `h (A x) + P x`** with a strongly convex real `h` and a polyhedral
`P`: if the function is bounded below and somewhere finite, it has a minimizer, although it need not
be coercive. The values `A x` have to lie in a finite-dimensional space, `H` may be any normed
space. For a minimizing sequence `x k`, strong convexity makes `A (x k)` a Cauchy sequence, and the
pairs `(w, p)` with `A y = w`, `P y ≤ p` for some `y` form a closed set
(`ConvexAnalysis.isClosed_setOf_exists_forall_le`). -/
theorem IsPolyhedralFun.exists_isMinOn_comp_add {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : H → EReal} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] (hP : IsPolyhedralFun P) (A : H →L[ℝ] K) {h : K → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hh : StrongConvexOn univ μ h) (hne : ∃ x, P x < ⊤) {m : ℝ}
    (hm : ∀ x, (m : EReal) ≤ (h (A x) : EReal) + P x) :
    ∃ w, P w < ⊤ ∧ IsMinOn (fun x ↦ (h (A x) : EReal) + P x) univ w := by
  have hPb := hP.bot_lt
  have hPc := hP.convexFun
  obtain ⟨n₁, n₂, a, b, c, d, hab⟩ := hP
  have hhc : Continuous h := continuousOn_univ.1
    ((hh.convexOn (by intro r; positivity)).continuousOn isOpen_univ)
  -- the values `(h (A x) + p)` with `P x ≤ p`, and their infimum `s`
  set V : Set ℝ := {t | ∃ x p, P x ≤ ((p : ℝ) : EReal) ∧ t = h (A x) + p} with hV
  have hVb : BddBelow V := ⟨m, by
    rintro t ⟨x, p, hp, rfl⟩
    have := (hm x).trans (add_le_add_right hp _)
    exact_mod_cast this⟩
  have hVne : V.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, x, (P x).toReal, (EReal.coe_toReal hx.ne (hPb x).ne').ge, rfl⟩
  set s := sInf V with hs
  obtain ⟨t, -, hts, htV⟩ := exists_seq_tendsto_sInf hVne hVb
  choose x p hp ht using htV
  have ht' : Tendsto (fun k ↦ h (A (x k)) + p k) atTop (𝓝 s) := hts.congr ht
  -- strong convexity at midpoints
  have hmid : ∀ j k, μ / 4 * ‖A (x j) - A (x k)‖ ^ 2 ≤
      (h (A (x j)) + p j - s) + (h (A (x k)) + p k - s) := fun j k ↦
    StrongConvexOn.mul_norm_sub_sq_le_of_midpoint hh hPc (A : H →ₗ[ℝ] K) (mem_univ _) (mem_univ _)
      (hp j) (hp k) fun r hr ↦ csInf_le hVb ⟨_, r, hr, rfl⟩
  have hcau : CauchySeq fun k ↦ A (x k) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    have h4 : 0 < μ / 4 * ε ^ 2 / 2 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht'.eventually (gt_mem_nhds (lt_add_of_pos_right s h4)))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ μ / 4))
    linarith [hmid k N, hN k hk, hN N le_rfl]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  have hpw : Tendsto p atTop (𝓝 (s - h w)) := by
    simpa using ht'.sub ((hhc.tendsto w).comp hw)
  -- the limit is attained
  set e := stdOrthonormalBasis ℝ K
  have hcl := isClosed_setOf_exists_forall_le
    (Sum.elim (Sum.elim (fun i ↦ (a i : H →ₗ[ℝ] ℝ)) fun j ↦ (c j : H →ₗ[ℝ] ℝ))
      (Sum.elim (fun j ↦ (innerₗ K (e j)) ∘ₗ (A : H →ₗ[ℝ] K))
        fun j ↦ -((innerₗ K (e j)) ∘ₗ (A : H →ₗ[ℝ] K))))
  set B : K × ℝ → (Fin (n₁ + 1) ⊕ Fin n₂) ⊕ (Fin (Module.finrank ℝ K) ⊕
      Fin (Module.finrank ℝ K)) → ℝ := fun q ↦ Sum.elim (Sum.elim (fun i ↦ b i + q.2) d)
    (Sum.elim (fun j ↦ ⟪e j, q.1⟫_ℝ) fun j ↦ -⟪e j, q.1⟫_ℝ) with hB
  have hBc : Continuous B := by
    refine continuous_pi ?_
    rintro ((i | j) | (j | j)) <;> simp only [hB, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  obtain ⟨y, hy⟩ := hcl.mem_of_tendsto ((hBc.tendsto (w, s - h w)).comp (hw.prodMk_nhds hpw))
    (Eventually.of_forall fun k ↦ by
      have h1 := (hab (x k) (p k)).1 (hp k)
      refine ⟨x k, ?_⟩
      rintro ((i | j) | (j | j))
      · have := h1.1 i
        change a i (x k) ≤ b i + p k
        linarith
      · exact h1.2 j
      · exact le_rfl
      · exact le_rfl)
  have hAy : A y = w := e.repr.injective (by
    ext j
    rw [e.repr_apply_apply, e.repr_apply_apply]
    have h1 : ⟪e j, A y⟫_ℝ ≤ ⟪e j, w⟫_ℝ := hy (.inr (.inl j))
    have h2 : -⟪e j, A y⟫_ℝ ≤ -⟪e j, w⟫_ℝ := hy (.inr (.inr j))
    linarith)
  have hPy : P y ≤ ((s - h w : ℝ) : EReal) := (hab y _).2 ⟨fun i ↦ by
    have : a i y ≤ b i + (s - h w) := hy (.inl (.inl i))
    linarith, fun j ↦ hy (.inl (.inr j))⟩
  refine ⟨y, hPy.trans_lt (EReal.coe_lt_top _), isMinOn_iff.2 fun v _ ↦ ?_⟩
  by_cases hv : P v = ⊤
  · simp only [hv, EReal.coe_add_top, le_top]
  · have hv' := EReal.coe_toReal hv (hPb v).ne'
    have h1 : s ≤ h (A v) + (P v).toReal := csInf_le hVb ⟨v, _, hv'.ge, rfl⟩
    calc (h (A y) : EReal) + P y ≤ (h w : EReal) + ((s - h w : ℝ) : EReal) := by
          rw [hAy]; exact add_le_add_right hPy _
      _ = (s : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      _ ≤ ((h (A v) + (P v).toReal : ℝ) : EReal) := EReal.coe_le_coe_iff.2 h1
      _ = _ := by rw [EReal.coe_add, hv']

end Minimizers

end ConvexAnalysis
