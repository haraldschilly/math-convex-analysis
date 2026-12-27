/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.PolyhedralCalculus
public import ConvexAnalysis.PolyhedralConjugate

/-!
# Attained infimal convolutions and primal solutions from polyhedral conjugates

Conditions on the domains of the conjugates `f*` and `g*` that make the infimal convolution `f □ g`
closed and attained, and that give a solution of the primal problem `inf_x f x + g (A x)` without a
duality gap. If a function is polyhedral, a point of the domain of its conjugate replaces a
relative interior point.

## Main statements

* `ConvexAnalysis.infimalConvolution_eq_fenchelConjugate_add_of_isPolyhedralFun`,
  `ConvexAnalysis.exists_infimalConvolution_eq_add_of_isPolyhedralFun`: `f □ g = (f* + g*)*` with
  attainment for a polyhedral `f`, and
  `ConvexAnalysis.isLeast_fenchelConjugate_sum_of_isPolyhedralFun_or_mem_intrinsicInterior`:
  **finitely many functions** [R, Corollary 20.1.1][R].
* `ConvexAnalysis.IsPolyhedralFun.infimalConvolution_of_fenchelConjugate`,
  `ConvexAnalysis.infimalConvolution_eq_fenchelConjugate_add_of_isPolyhedralFun_of_isPolyhedralFun`:
  two polyhedral functions on a space of any dimension.
* **Primal solutions and zero duality gap** [R, Corollary 31.2.1][R]:
  `ConvexAnalysis.exists_add_comp_eq_iSup_of_isPolyhedralFun_left` (`f` polyhedral),
  `ConvexAnalysis.exists_add_comp_eq_iSup_of_isPolyhedralFun_right` (`g` polyhedral),
  `ConvexAnalysis.exists_add_comp_eq_iSup_of_intrinsicInterior` and
  `ConvexAnalysis.exists_add_comp_eq_iSup_of_isPolyhedralFun_of_isPolyhedralFun` (both polyhedral,
  in every dimension). `ConvexAnalysis.isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup` turns their
  conclusion into a minimizer and equal values.

## Implementation notes

The theorems with one polyhedral function apply the results of `ConvexAnalysis.PolyhedralCalculus`
and `ConvexAnalysis.PolyhedralQualification` to the conjugates, which are polyhedral by
`ConvexAnalysis.IsPolyhedralFun.fenchelConjugate` in finite dimension. In the dual problem `g*`
stands in front and `f*` is composed with `A†`, so a polyhedral `f` leads to the condition (a)
there, and a polyhedral `g` to the condition (d). For two polyhedral functions the conjugates need
not be polyhedral; there the proof uses that the value function `v ↦ inf_x f x + g (A x + v)` is
polyhedral (`ConvexAnalysis.IsPolyhedralFun.iInf_prodMk`), so that it is attained and equal to its
biconjugate.

*Which terms are closed.* A polyhedral function is lower semicontinuous, so the hypothesis is only
stated for the other one. There it is needed: on `ℝ`, let `f` be `⊤` for `x < 0`, `1` at `0` and `0`
for `x > 0`, and let `g` be the indicator function of `{0}`; then the primal value is `1` and the
dual value `0`. The remark on polyhedral functions after [R, Corollary 31.2.1][R] is stated
in the book without proof; for the primal part the book assumes that both functions are closed.
Lower semicontinuity and a point in the domain of the conjugate exclude the value `⊥`, so no
properness is assumed; for a constant `⊤` both sides of the claims are `⊤`.

*Not treated*: a condition of Attouch–Brézis type for the primal problem with a general `A`; for
infimal convolutions see
`ConvexAnalysis.infimalConvolution_eq_fenchelConjugate_add_of_zero_mem_strongRelativeInterior`.

ReasBook has [R, Theorems 20.1, 31.1][R] with polyhedral cases for proper functions on
`Fin n → ℝ`. Nothing is adapted.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Corollaries 19.3.4,
  20.1.1 and 31.2.1.

## Tags

polyhedral function, infimal convolution, Fenchel–Rockafellar duality, primal attainment, zero
duality gap, qualification condition, relative interior
-/

public section

open Set Filter Topology Module
open scoped Pointwise InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A function with an affine minorant, that is with a point in the domain of its conjugate, never
takes the value `⊥`. -/
private theorem ne_bot_of_mem_effectiveDomain_fenchelConjugate {f : H → EReal} {u : H}
    (hu : u ∈ effectiveDomain (fenchelConjugate f)) (x : H) : f x ≠ ⊥ := fun hx ↦
  hu.ne (fenchelConjugate_eq_top_of_eq_bot hx u)

/-! ### Infimal convolutions -/

section InfimalConvolution

variable {f g : H → EReal}

/-- From the conjugate of `f* + g*` to `f □ g`: attainment in the conjugate of the sum gives the
two claims. -/
private theorem infimalConvolution_of_exists [CompleteSpace H] (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hfbot : ∀ x, f x ≠ ⊥) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgbot : ∀ x, g x ≠ ⊥) {x : H}
    (h : ∃ w, fenchelConjugate (fenchelConjugate f + fenchelConjugate g) x =
      fenchelConjugate (fenchelConjugate f) w + fenchelConjugate (fenchelConjugate g) (x - w)) :
    infimalConvolution f g x = fenchelConjugate (fenchelConjugate f + fenchelConjugate g) x ∧
      ∃ y, infimalConvolution f g x = f y + g (x - y) := by
  rw [hf.fenchelConjugate_fenchelConjugate_eq hflsc hfbot,
    hg.fenchelConjugate_fenchelConjugate_eq hglsc hgbot] at h
  obtain ⟨w, hw⟩ := h
  have e : infimalConvolution f g x =
      fenchelConjugate (fenchelConjugate f + fenchelConjugate g) x := by
    refine le_antisymm (hw ▸ infimalConvolution_le f g x w) ?_
    rw [← fenchelConjugate_infimalConvolution_of_ne_bot hfbot hgbot]
    exact fenchelConjugate_fenchelConjugate_le _ x
  exact ⟨e, w, e.trans hw⟩

private theorem infimalConvolution_of_isPolyhedralFun [FiniteDimensional ℝ H]
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (h : (effectiveDomain (fenchelConjugate f) ∩
      intrinsicInterior ℝ (effectiveDomain (fenchelConjugate g))).Nonempty) (x : H) :
    infimalConvolution f g x = fenchelConjugate (fenchelConjugate f + fenchelConjugate g) x ∧
      ∃ y, infimalConvolution f g x = f y + g (x - y) := by
  have := FiniteDimensional.completeSpace ℝ H
  have hgbot : ∀ x, g x ≠ ⊥ := h.elim fun u hu ↦
    ne_bot_of_mem_effectiveDomain_fenchelConjugate (intrinsicInterior_subset hu.2)
  by_cases hne : (effectiveDomain f).Nonempty
  · refine infimalConvolution_of_exists hf.convexFun hf.lowerSemicontinuous
      (fun x ↦ (hf.bot_lt x).ne') hg hglsc hgbot ?_
    obtain ⟨w, hw⟩ := exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun
      (convexFun_fenchelConjugate g) (hf.fenchelConjugate hne) (by
        rwa [Convex.algebraicRelativeInterior_eq_intrinsicInterior
          (convexFun_fenchelConjugate g).convex_effectiveDomain, inter_comm]) x
    exact ⟨x - w, by rw [add_comm (fenchelConjugate f), hw, sub_sub_cancel, add_comm]⟩
  · -- `f = ⊤`, and `f □ g = ⊤`
    have hf : ∀ x, f x = ⊤ := fun x ↦ by_contra fun hx ↦ hne ⟨x, lt_top_iff_ne_top.2 hx⟩
    have h : infimalConvolution f g x = ⊤ :=
      iInf_eq_top.2 fun y ↦ by rw [hf, EReal.top_add_of_ne_bot (hgbot _)]
    refine ⟨?_, 0, by rw [h, hf, EReal.top_add_of_ne_bot (hgbot _)]⟩
    rw [h, fenchelConjugate_eq_top_of_eq_bot (x := 0)]
    rw [Pi.add_apply, fenchelConjugate_eq_bot_iff.2 hf, EReal.bot_add]

/-- **The infimal convolution with a polyhedral function as a conjugate**, special case of
[R, Corollary 20.1.1][R] for two functions: let `f` be polyhedral and `g` convex and lower
semicontinuous on a finite-dimensional space. If `dom f*` contains a relative interior point of
`dom g*`, then `f □ g = (f* + g*)*`; so `f □ g` is lower semicontinuous
(`ConvexAnalysis.lowerSemicontinuous_fenchelConjugate`), and it is attained
(`ConvexAnalysis.exists_infimalConvolution_eq_add_of_isPolyhedralFun`). The hypothesis excludes the
value `⊥` of `g`. For more functions see
`ConvexAnalysis.isLeast_fenchelConjugate_sum_of_isPolyhedralFun_or_mem_intrinsicInterior`, for a
condition without polyhedral terms
`ConvexAnalysis.infimalConvolution_eq_fenchelConjugate_add_of_zero_mem_strongRelativeInterior`. -/
theorem infimalConvolution_eq_fenchelConjugate_add_of_isPolyhedralFun [FiniteDimensional ℝ H]
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (h : (effectiveDomain (fenchelConjugate f) ∩
      intrinsicInterior ℝ (effectiveDomain (fenchelConjugate g))).Nonempty) :
    infimalConvolution f g = fenchelConjugate (fenchelConjugate f + fenchelConjugate g) :=
  funext fun x ↦ (infimalConvolution_of_isPolyhedralFun hf hg hglsc h x).1

/-- **The infimal convolution with a polyhedral function is attained**, special case of
[R, Corollary 20.1.1][R] for two functions: let `f` be polyhedral and `g` convex and lower
semicontinuous on a finite-dimensional space. If `dom f*` contains a relative interior point of
`dom g*`, then for every `x` some `y` has `(f □ g) x = f y + g (x - y)`. -/
theorem exists_infimalConvolution_eq_add_of_isPolyhedralFun [FiniteDimensional ℝ H]
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (h : (effectiveDomain (fenchelConjugate f) ∩
      intrinsicInterior ℝ (effectiveDomain (fenchelConjugate g))).Nonempty) (x : H) :
    ∃ y, infimalConvolution f g x = f y + g (x - y) :=
  (infimalConvolution_of_isPolyhedralFun hf hg hglsc h x).2

/-- **The infimal convolution of two polyhedral functions is polyhedral if `dom f*` and `dom g*`
meet**, a form of [R, Corollary 19.3.4][R] with a condition on the conjugates, in every inner
product space. So it does not take the value `⊥`, and it is attained for every `x` by
`ConvexAnalysis.IsPolyhedralFun.exists_infimalConvolution_eq_add`. -/
theorem IsPolyhedralFun.infimalConvolution_of_fenchelConjugate (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) (h : (effectiveDomain (ConvexAnalysis.fenchelConjugate f) ∩
      effectiveDomain (ConvexAnalysis.fenchelConjugate g)).Nonempty) :
    IsPolyhedralFun (ConvexAnalysis.infimalConvolution f g) := by
  obtain ⟨u, hu, hu'⟩ := h
  refine (hf.isPolyhedralFun_infimalConvolution_iff hg).2
    (ne_bot_of_mem_effectiveDomain_fenchelConjugate (u := u) ?_)
  rw [fenchelConjugate_infimalConvolution_of_ne_bot (fun x ↦ (hf.bot_lt x).ne')
    fun x ↦ (hg.bot_lt x).ne']
  exact EReal.add_lt_top hu.ne hu'.ne

/-- **The infimal convolution of two polyhedral functions as a conjugate**, more general than the
case of two polyhedral functions in [R, Corollary 20.1.1][R]: if `dom f*` and `dom g*` meet, then
`f □ g = (f* + g*)*`. The space is any real Hilbert space; the conjugates need not be polyhedral
there. The infimal convolution is polyhedral and attained
(`ConvexAnalysis.IsPolyhedralFun.infimalConvolution_of_fenchelConjugate`). -/
theorem infimalConvolution_eq_fenchelConjugate_add_of_isPolyhedralFun_of_isPolyhedralFun
    [CompleteSpace H] (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : (effectiveDomain (fenchelConjugate f) ∩
      effectiveDomain (fenchelConjugate g)).Nonempty) :
    infimalConvolution f g = fenchelConjugate (fenchelConjugate f + fenchelConjugate g) := by
  have hp := hf.infimalConvolution_of_fenchelConjugate hg h
  rw [← fenchelConjugate_infimalConvolution_of_ne_bot (fun x ↦ (hf.bot_lt x).ne')
    fun x ↦ (hg.bot_lt x).ne', hp.convexFun.fenchelConjugate_fenchelConjugate_eq
      hp.lowerSemicontinuous fun x ↦ (hp.bot_lt x).ne']

end InfimalConvolution

/-! ### Finitely many functions -/

section Finite

variable {ι : Type*} {s : Finset ι} {f : ι → H → EReal}

/-- The generalized Fenchel–Young inequality for a sum of functions without the value `⊥`. -/
private theorem fenchelConjugate_sum_fenchelConjugate_le
    (hf : ∀ i ∈ s, ∀ x, f i x ≠ ⊥) (v : ι → H) :
    fenchelConjugate (∑ i ∈ s, fenchelConjugate (f i)) (∑ i ∈ s, v i) ≤ ∑ i ∈ s, f i (v i) := by
  classical
  refine fenchelConjugate_le_iff.2 fun u ↦ ?_
  rw [ereal_sub_le_comm, Finset.sum_apply]
  by_cases htop : ∃ i ∈ s, f i (v i) = ⊤
  · obtain ⟨i, hi, h⟩ := htop
    have : ∑ i ∈ s, f i (v i) = ⊤ := by
      rw [← Finset.add_sum_erase s _ hi, h, EReal.top_add_of_ne_bot]
      exact (WithBot.bot_lt_sum_iff.2 fun j hj ↦
        bot_lt_iff_ne_bot.2 (hf j (Finset.mem_of_mem_erase hj) _)).ne'
    simp [this, EReal.sub_top]
  push Not at htop
  have hc : ∀ i ∈ s, f i (v i) = ((f i (v i)).toReal : EReal) := fun i hi ↦
    (EReal.coe_toReal (htop i hi) (hf i hi _)).symm
  rw [Finset.sum_congr rfl hc, ← EReal.coe_finsetSum, ← EReal.coe_sub, inner_sum,
    ← Finset.sum_sub_distrib, EReal.coe_finsetSum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [EReal.coe_sub, ← hc i hi]
  rw [real_inner_comm]
  exact inner_sub_le_fenchelConjugate (f i) (v i) u

/-- **Infimal convolutions of finitely many functions with polyhedral terms**, more general than
[R, Corollary 20.1.1][R]: let `f i`, `i ∈ s`, be convex and lower semicontinuous functions on a
finite-dimensional space, and let `u₀` lie in the relative interior of `dom (f i)*` for each `i`;
for polyhedral `f i` it is enough that `u₀` lies in `dom (f i)*`. Then for every `x` the smallest
value of `∑ i ∈ s, f i (v i)` over all families `v` with `∑ i ∈ s, v i = x` exists, and it is
`(∑ i ∈ s, (f i)*)* x`, a lower semicontinuous function of `x`. In [R] the functions are proper;
here one of them may be the constant `⊤`. -/
theorem isLeast_fenchelConjugate_sum_of_isPolyhedralFun_or_mem_intrinsicInterior
    [FiniteDimensional ℝ H] (hs : s.Nonempty) (hf : ∀ i ∈ s, ConvexFun (f i))
    (hlsc : ∀ i ∈ s, LowerSemicontinuous (f i)) {u₀ : H}
    (hu₀ : ∀ i ∈ s, IsPolyhedralFun (f i) ∧ u₀ ∈ effectiveDomain (fenchelConjugate (f i)) ∨
      u₀ ∈ intrinsicInterior ℝ (effectiveDomain (fenchelConjugate (f i)))) (x : H) :
    IsLeast {t | ∃ v : ι → H, ∑ i ∈ s, v i = x ∧ ∑ i ∈ s, f i (v i) = t}
      (fenchelConjugate (∑ i ∈ s, fenchelConjugate (f i)) x) := by
  classical
  have := FiniteDimensional.completeSpace ℝ H
  have hbot : ∀ i ∈ s, ∀ x, f i x ≠ ⊥ := fun i hi ↦
    ne_bot_of_mem_effectiveDomain_fenchelConjugate
      ((hu₀ i hi).elim And.right fun h ↦ intrinsicInterior_subset h)
  refine ⟨?_, ?_⟩
  · by_cases hne : ∀ i ∈ s, (effectiveDomain (f i)).Nonempty
    · obtain ⟨v, hv, h⟩ :=
        exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun_or_mem_intrinsicInterior hs
          (fun i _ ↦ convexFun_fenchelConjugate (f i)) (x₀ := u₀)
          (fun i hi ↦ (hu₀ i hi).imp_left fun h ↦ ⟨h.1.fenchelConjugate (hne i hi), h.2⟩) x
      refine ⟨v, hv, ?_⟩
      rw [h]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [(hf i hi).fenchelConjugate_fenchelConjugate_eq (hlsc i hi) (hbot i hi)]
    · -- a term `⊤` makes both sides `⊤`
      push Not at hne
      obtain ⟨i, hi, hne⟩ := hne
      have htop : ∀ x, f i x = ⊤ := fun x ↦ by_contra fun hx ↦
        (hne ▸ (lt_top_iff_ne_top.2 hx : x ∈ effectiveDomain (f i)) : x ∈ (∅ : Set H))
      refine ⟨Pi.single i x, by rw [Finset.sum_pi_single', ite_eq_left hi], ?_⟩
      rw [fenchelConjugate_eq_top_of_eq_bot (x := 0), ← Finset.add_sum_erase s _ hi, htop,
        EReal.top_add_of_ne_bot]
      · exact (WithBot.bot_lt_sum_iff.2 fun j hj ↦
          bot_lt_iff_ne_bot.2 (hbot j (Finset.mem_of_mem_erase hj) _)).ne'
      · rw [Finset.sum_apply, ← Finset.add_sum_erase s _ hi, fenchelConjugate_eq_bot_iff.2 htop,
          EReal.bot_add]
  · rintro _ ⟨v, rfl, rfl⟩
    exact fenchelConjugate_sum_fenchelConjugate_le hbot v

end Finite

/-! ### Primal solutions of Fenchel–Rockafellar problems -/

section Primal

variable [CompleteSpace H] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace K] {f : H → EReal} {g : K → EReal}

/-- If some `x` has the primal value `f x + g (A x)` equal to the dual supremum, then `x` is a
primal solution and there is no duality gap. -/
theorem isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup (A : H →L[ℝ] K) {x : H}
    (h : f x + g (A x) = ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)) :
    IsMinOn (fun x ↦ f x + g (A x)) univ x ∧
      ⨅ x, f x + g (A x) = ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) := by
  have h1 := iSup_neg_fenchelConjugate_sub_le_iInf_add_comp f g A
  rw [← h] at h1 ⊢
  exact ⟨fun y _ ↦ h1.trans (iInf_le _ y), (iInf_le _ x).antisymm h1⟩

private theorem exists_add_comp_eq_iSup_of_eq_top (A : H →L[ℝ] K) (hfbot : ∀ x, f x ≠ ⊥)
    (hgbot : ∀ y, g y ≠ ⊥) (h : (∀ x, f x = ⊤) ∨ ∀ y, g y = ⊤) {w₀ : K}
    (hw₀ : (A†) w₀ ∈ effectiveDomain (fenchelConjugate f))
    (hw₀' : -w₀ ∈ effectiveDomain (fenchelConjugate g)) :
    ∃ x, f x + g (A x) = ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) := by
  refine ⟨0, ?_⟩
  have h1 : f 0 + g (A 0) = ⊤ := by
    rcases h with h | h
    · rw [h, EReal.top_add_of_ne_bot (hgbot _)]
    · rw [h, EReal.add_top_of_ne_bot (hfbot _)]
  rw [h1, eq_comm, eq_top_iff]
  refine le_trans (le_of_eq ?_)
    (le_iSup (fun w ↦ -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)) w₀)
  rw [mem_effectiveDomain] at hw₀ hw₀'
  rcases h with h | h
  · rw [fenchelConjugate_eq_bot_iff.2 h, EReal.neg_bot, sub_eq_add_neg,
      EReal.top_add_of_ne_bot (by simpa using hw₀'.ne)]
  · rw [fenchelConjugate_eq_bot_iff.2 h, sub_eq_add_neg, EReal.neg_bot,
      EReal.add_top_of_ne_bot (by simpa using hw₀.ne)]

/-- The strong duality theorem for the dual problem, whose data are `g* ∘ neg` on `K`, `f*` on `H`
and `A†`, gives a primal solution. -/
private theorem exists_add_comp_eq_iSup_of_exists (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hfbot : ∀ x, f x ≠ ⊥) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgbot : ∀ x, g x ≠ ⊥) (A : H →L[ℝ] K) {w₀ : K}
    (hw₀ : (A†) w₀ ∈ effectiveDomain (fenchelConjugate f))
    (hw₀' : -w₀ ∈ effectiveDomain (fenchelConjugate g))
    (h : (effectiveDomain f).Nonempty → (effectiveDomain g).Nonempty → ∃ v : H,
      -fenchelConjugate (fun w ↦ fenchelConjugate g (-w)) (((A†)†) v) -
        fenchelConjugate (fenchelConjugate f) (-v) =
          ⨅ w, fenchelConjugate g (-w) + fenchelConjugate f ((A†) w)) :
    ∃ x, f x + g (A x) = ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) := by
  by_cases h1 : ∀ x, f x = ⊤
  · exact exists_add_comp_eq_iSup_of_eq_top A hfbot hgbot (.inl h1) hw₀ hw₀'
  by_cases h2 : ∀ y, g y = ⊤
  · exact exists_add_comp_eq_iSup_of_eq_top A hfbot hgbot (.inr h2) hw₀ hw₀'
  push Not at h1 h2
  obtain ⟨x₁, hx₁⟩ := h1
  obtain ⟨y₁, hy₁⟩ := h2
  have hx₁ : x₁ ∈ effectiveDomain f := lt_top_iff_ne_top.2 hx₁
  have hy₁ : y₁ ∈ effectiveDomain g := lt_top_iff_ne_top.2 hy₁
  obtain ⟨v, hv⟩ := h ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩
  rw [fenchelConjugate_comp_neg, hg.fenchelConjugate_fenchelConjugate_eq hglsc hgbot,
    hf.fenchelConjugate_fenchelConjugate_eq hflsc hfbot,
    ContinuousLinearMap.adjoint_adjoint, ← map_neg] at hv
  refine ⟨-v, ?_⟩
  have h3 : f (-v) + g (A (-v)) = -(-g (A (-v)) - f (-v)) := by
    rw [EReal.neg_sub (.inr (hfbot _)) (.inl (by simpa using hgbot _)), neg_neg, add_comm]
  rw [h3, hv, show ∀ φ : K → EReal, -⨅ w, φ w = ⨆ w, -φ w from
    fun φ ↦ EReal.negOrderIso.map_iInf φ]
  refine iSup_congr fun w ↦ ?_
  rw [EReal.neg_add (.inl (bot_lt_fenchelConjugate hy₁ _).ne')
    (.inr (bot_lt_fenchelConjugate hx₁ _).ne'), sub_eq_add_neg, sub_eq_add_neg, add_comm]

omit [CompleteSpace K] in
private theorem convexFun_fenchelConjugate_comp_neg (g : K → EReal) :
    ConvexFun fun w ↦ fenchelConjugate g (-w) :=
  (convexFun_fenchelConjugate g).comp_linearMap (-LinearMap.id)

/-- If `-w` is in the relative interior of `dom g*`, then `A† w` is in the relative interior of the
image of `dom (g* ∘ neg)`. -/
private theorem adjoint_mem_algebraicRelativeInterior (A : H →L[ℝ] K) {w : K}
    (hw : -w ∈ algebraicRelativeInterior (effectiveDomain (fenchelConjugate g))) :
    (A†) w ∈ algebraicRelativeInterior
      ((A†) '' effectiveDomain fun w ↦ fenchelConjugate g (-w)) := by
  have h := Convex.image_algebraicRelativeInterior_subset
    (convexFun_fenchelConjugate g).convex_effectiveDomain (-((A†) : K →ₗ[ℝ] H))
      ⟨-w, hw, rfl⟩
  have e : (-((A†) : K →ₗ[ℝ] H)) '' effectiveDomain (fenchelConjugate g) =
      (A†) '' effectiveDomain fun w ↦ fenchelConjugate g (-w) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨-z, by simpa using hz, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨-z, hz, by simp⟩
  rw [e] at h
  simpa using h

/-- **Primal solutions, polyhedral `f`**: let `f` be polyhedral on a finite-dimensional space `H`
and `g` convex and lower semicontinuous on a Hilbert space `K`. If some `w`
has `A† w ∈ dom f*` and `-w ∈ ri (dom g*)`, then `inf_x f x + g (A x)` is attained, and it is equal
to the dual value `sup_w -f* (A† w) - g* (-w)`; see
`ConvexAnalysis.isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup`. This is half of the addition for
polyhedral functions to part (b) of [R, Corollary 31.2.1][R], which is stated there with its proof
omitted. The relative interior is the algebraic one, which is `intrinsicInterior ℝ` in finite
dimension. The lower semicontinuity of `g` is needed. -/
theorem exists_add_comp_eq_iSup_of_isPolyhedralFun_left [FiniteDimensional ℝ H]
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : ∃ w, (A†) w ∈ effectiveDomain (fenchelConjugate f) ∧
      -w ∈ algebraicRelativeInterior (effectiveDomain (fenchelConjugate g))) :
    ∃ x, f x + g (A x) = ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) := by
  obtain ⟨w, hw, hw'⟩ := h
  exact exists_add_comp_eq_iSup_of_exists hf.convexFun hf.lowerSemicontinuous
    (fun x ↦ (hf.bot_lt x).ne') hg hglsc
    (ne_bot_of_mem_effectiveDomain_fenchelConjugate (algebraicRelativeInterior_subset hw')) A hw
    (algebraicRelativeInterior_subset hw')
    fun hne _ ↦ exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun
      (convexFun_fenchelConjugate_comp_neg g) (hf.fenchelConjugate hne) (A†)
      ⟨_, hw, adjoint_mem_algebraicRelativeInterior A hw'⟩

/-- **Primal solutions, polyhedral `g`**: let `f` be convex and lower semicontinuous and `g`
polyhedral, on finite-dimensional spaces. If some `w` has `A† w ∈ ri (dom f*)` and `-w ∈ dom g*`,
then `inf_x f x + g (A x)` is attained, and it is equal to the dual value
`sup_w -f* (A† w) - g* (-w)`; see `ConvexAnalysis.isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup`.
This is the other half of the addition for polyhedral functions to part (b) of [R, Corollary
31.2.1][R]. The lower semicontinuity of `f` is needed. -/
theorem exists_add_comp_eq_iSup_of_isPolyhedralFun_right [FiniteDimensional ℝ H]
    [FiniteDimensional ℝ K] (hf : ConvexFun f) (hflsc : LowerSemicontinuous f)
    (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : ∃ w, (A†) w ∈ intrinsicInterior ℝ (effectiveDomain (fenchelConjugate f)) ∧
      -w ∈ effectiveDomain (fenchelConjugate g)) :
    ∃ x, f x + g (A x) = ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) := by
  obtain ⟨w, hw, hw'⟩ := h
  exact exists_add_comp_eq_iSup_of_exists hf hflsc
    (ne_bot_of_mem_effectiveDomain_fenchelConjugate (intrinsicInterior_subset hw))
    hg.convexFun hg.lowerSemicontinuous
    (fun x ↦ (hg.bot_lt x).ne') A (intrinsicInterior_subset hw) hw'
    fun _ hne ↦ exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_left
      ((hg.fenchelConjugate hne).comp (-.id ℝ K)) (convexFun_fenchelConjugate f) (A†)
      ⟨_, hw, w, hw', rfl⟩

/-- **Primal solutions under a condition on relative interiors**, more general than [R, Corollary
31.2.1 (b)][R]: let `f` and `g` be convex and lower semicontinuous. If some `w` has
`A† w ∈ ri (dom f*)` and `-w ∈ ri (dom g*)`, then `inf_x f x + g (A x)` is attained, and it is equal
to the dual value `sup_w -f* (A† w) - g* (-w)`; see
`ConvexAnalysis.isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup`. Only `H` has finite dimension; in [R]
both spaces have. -/
theorem exists_add_comp_eq_iSup_of_intrinsicInterior [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : ∃ w, (A†) w ∈ intrinsicInterior ℝ (effectiveDomain (fenchelConjugate f)) ∧
      -w ∈ algebraicRelativeInterior (effectiveDomain (fenchelConjugate g))) :
    ∃ x, f x + g (A x) = ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) := by
  obtain ⟨w, hw, hw'⟩ := h
  refine exists_add_comp_eq_iSup_of_exists hf hflsc
    (ne_bot_of_mem_effectiveDomain_fenchelConjugate (intrinsicInterior_subset hw)) hg hglsc
    (ne_bot_of_mem_effectiveDomain_fenchelConjugate (algebraicRelativeInterior_subset hw')) A
    (intrinsicInterior_subset hw) (algebraicRelativeInterior_subset hw')
    fun _ _ ↦ exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior
      (convexFun_fenchelConjugate_comp_neg g) (convexFun_fenchelConjugate f) (A†)
      ⟨_, hw, ?_⟩
  have hc : Convex ℝ ((A†) '' effectiveDomain fun w ↦ fenchelConjugate g (-w)) :=
    (convexFun_fenchelConjugate_comp_neg g).convex_effectiveDomain.linear_image
      ((A†) : K →ₗ[ℝ] H)
  rw [← Convex.algebraicRelativeInterior_eq_intrinsicInterior hc]
  exact adjoint_mem_algebraicRelativeInterior A hw'

/-- **Primal solutions for two polyhedral functions**, more general than the case of two polyhedral
functions in [R, Corollary 31.2.1][R]: for polyhedral `f` and `g` on real Hilbert spaces, if some
`w` has `A† w ∈ dom f*` and `-w ∈ dom g*`, that is, if the dual problem is feasible, then
`inf_x f x + g (A x)` is attained, and it is equal to the dual value `sup_w -f* (A† w) - g* (-w)`;
see `ConvexAnalysis.isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup`. If the primal problem is
infeasible, then both values are `⊤`. -/
theorem exists_add_comp_eq_iSup_of_isPolyhedralFun_of_isPolyhedralFun
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : ∃ w, (A†) w ∈ effectiveDomain (fenchelConjugate f) ∧
      -w ∈ effectiveDomain (fenchelConjugate g)) :
    ∃ x, f x + g (A x) = ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) := by
  obtain ⟨w₀, hw₀, hw₀'⟩ := h
  have hfbot : ∀ x, f x ≠ ⊥ := fun x ↦ (hf.bot_lt x).ne'
  have hgbot : ∀ y, g y ≠ ⊥ := fun y ↦ (hg.bot_lt y).ne'
  by_cases hf' : ∀ x, f x = ⊤
  · exact exists_add_comp_eq_iSup_of_eq_top A hfbot hgbot (.inl hf') hw₀ hw₀'
  by_cases hg' : ∀ y, g y = ⊤
  · exact exists_add_comp_eq_iSup_of_eq_top A hfbot hgbot (.inr hg') hw₀ hw₀'
  -- the value function `p v = inf_x f x + g (A x + v)`
  set Φ : H × K → EReal := fun q ↦ f q.1 + g (A q.1 + q.2)
  set p : K → EReal := fun v ↦ ⨅ x, Φ (x, v)
  have hΦ : IsPolyhedralFun Φ :=
    (hf.comp (.fst ℝ H K)).add (hg.comp ((A ∘L .fst ℝ H K) + .snd ℝ H K))
  -- weak duality for the conjugate of `p`
  have hstar : ∀ u, fenchelConjugate p u ≤ fenchelConjugate f (-(A†) u) + fenchelConjugate g u := by
    intro u
    refine fenchelConjugate_le_iff.2 fun v ↦ ?_
    rw [ereal_sub_le_comm]
    refine le_iInf fun x ↦ ?_
    rw [ereal_sub_le_comm]
    have h1 := inner_sub_le_fenchelConjugate f x (-(A†) u)
    have h2 := inner_sub_le_fenchelConjugate g (A x + v) u
    refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
    have e : ⟪v, u⟫_ℝ = ⟪x, -(A†) u⟫_ℝ + ⟪A x + v, u⟫_ℝ := by
      rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, inner_add_left]
      ring
    simp only [Φ]
    rw [e, EReal.coe_add, sub_eq_add_neg, EReal.neg_add (.inl (hf.bot_lt _).ne')
      (.inr (hg.bot_lt _).ne'), sub_eq_add_neg, sub_eq_add_neg]
    exact add_add_add_comm _ _ _ _
  have hpbot : ∀ v, p v ≠ ⊥ :=
    ne_bot_of_mem_effectiveDomain_fenchelConjugate (u := -w₀) ((hstar _).trans_lt (by
      rw [map_neg, neg_neg]
      exact EReal.add_lt_top hw₀.ne hw₀'.ne))
  have hp : IsPolyhedralFun p := (isPolyhedralFun_iff_isPolyhedralSet_epigraph
    fun v ↦ bot_lt_iff_ne_bot.2 (hpbot v)).2
      (isPolyhedralSet_epigraph_iInf_prodMk hΦ.isPolyhedralSet_epigraph)
  obtain ⟨x, hx⟩ := exists_eq_iInf_prodMk hΦ.isPolyhedralSet_epigraph (hpbot 0)
  have hx : f x + g (A x) = p 0 := Eq.trans (by simp [Φ]) hx
  refine ⟨x, le_antisymm ?_ ((iSup_neg_fenchelConjugate_sub_le_iInf_add_comp f g A).trans
    (iInf_le _ x))⟩
  -- `p 0 = p** 0`, a supremum over the dual problem
  rw [hx, ← hp.convexFun.fenchelConjugate_fenchelConjugate_eq hp.lowerSemicontinuous hpbot]
  refine fenchelConjugate_le_iff.2 fun u ↦ ?_
  refine le_trans ?_ (le_iSup (fun w ↦ -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)) (-u))
  rw [inner_zero_right, EReal.coe_zero, zero_sub, map_neg, neg_neg]
  -- `f* (-A† u) + g* u ≤ p* u`
  have key : fenchelConjugate f (-(A†) u) + fenchelConjugate g u ≤ fenchelConjugate p u := by
    refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
    obtain ⟨y, hy⟩ := lt_iSup_iff.1 ha
    obtain ⟨z, hz⟩ := lt_iSup_iff.1 hb
    refine (add_le_add hy.le hz.le).trans (le_trans ?_
      (inner_sub_le_fenchelConjugate p (z - A y) u))
    have h1 : p (z - A y) ≤ f y + g z := (iInf_le _ y).trans_eq (by simp [Φ])
    refine le_trans (le_of_eq ?_) (EReal.sub_le_sub le_rfl h1)
    have e : ⟪z - A y, u⟫_ℝ = ⟪y, -(A†) u⟫_ℝ + ⟪z, u⟫_ℝ := by
      rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, inner_sub_left]
      ring
    rw [e, EReal.coe_add, sub_eq_add_neg _ (f y + g z), EReal.neg_add (.inl (hf.bot_lt _).ne')
      (.inr (hg.bot_lt _).ne'), sub_eq_add_neg, sub_eq_add_neg]
    exact add_add_add_comm _ _ _ _
  refine (EReal.neg_le_neg_iff.2 key).trans_eq ?_
  rw [EReal.neg_add (.inl fun h ↦ hf' (fenchelConjugate_eq_bot_iff.1 h))
    (.inr fun h ↦ hg' (fenchelConjugate_eq_bot_iff.1 h))]

end Primal

end ConvexAnalysis
