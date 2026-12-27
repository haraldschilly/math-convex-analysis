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
* **Fenchel duality with primal attainment** [R, Theorem 31.1 (b)][R], the case `A = id`:
  `ConvexAnalysis.exists_isMinOn_add_and_iInf_eq_iSup_of_isPolyhedralFun`,
  `ConvexAnalysis.exists_isMinOn_add_and_iInf_eq_iSup_of_isPolyhedralFun_of_isPolyhedralFun` and
  `ConvexAnalysis.exists_isMinOn_add_and_iInf_eq_iSup_of_intrinsicInterior`.

## Implementation notes

The theorems with one polyhedral function apply the results of `ConvexAnalysis.PolyhedralCalculus`
and `ConvexAnalysis.PolyhedralQualification` to the conjugates, which are polyhedral by
`ConvexAnalysis.IsPolyhedralFun.fenchelConjugate` in finite dimension. In the dual problem `g*`
stands in front and `f*` is composed with `A†`, so a polyhedral `f` leads to the condition (a)
there. The theorem for a polyhedral `g` follows from the one for a polyhedral `f`, applied to
`g ∘ A` and `f`. For two polyhedral functions the conjugates need not be polyhedral; there the proof
uses that the value function `v ↦ inf_x f x + g (A x + v)` is polyhedral
(`ConvexAnalysis.IsPolyhedralFun.isPolyhedralFun_iInf_prodMk_iff`), so that it is attained and equal
to its biconjugate.

*Dimension and relative interiors.* Unless both functions are polyhedral, `H` has finite dimension,
and `K` never needs to. So relative interiors in `H` are `intrinsicInterior ℝ`, and those in `K` are
`ConvexAnalysis.algebraicRelativeInterior`. Finite dimension of `H` is needed: let `T` be a
continuous linear operator on `ℓ²` whose range is not closed, and `v` in the closure of the range
but not in the range. For the polyhedral `f = 0`, `g y = ‖y - v‖² / 2` and `A = T` the point `w = 0`
satisfies all other conditions, and the infimum `0` is not attained (`verify/NonVacuity.lean`). For
a polyhedral `g` take `f x = ‖T x - v‖² / 2`, `g = 0` and `A = 0`; for `f □ g` at `0` let `f` be the
indicator function of `{x | ⟪a, x⟫ = 1}` with `a` in the range of `T†` but not in that of `T† T`,
and `g x = ‖T x‖² / 2`. These two are arguments by hand, not formalized.

*Which terms are closed.* A polyhedral function is lower semicontinuous, so the hypothesis is only
stated for the other one. There it is needed: on `ℝ`, let `f` be `⊤` for `x < 0`, `1` at `0` and `0`
for `x > 0`, and let `g` be the indicator function of `{0}`; then the primal value is `1` and the
dual value `0`. In the book the case `A = id` is [R, Theorem 31.1 (b)][R] with its addition on
polyhedral functions, proved by duality; the remark in it that the closure assumption is superfluous
is discussed in `ConvexAnalysis.PolyhedralQualification`. For a general `A` the corresponding remark
after [R, Corollary 31.2.1][R] is stated without proof; the corollary assumes both functions closed,
for condition (a) on the primal domains as for condition (b) on the domains of the conjugates.
Lower semicontinuity and a point in the domain of the conjugate exclude the value `⊥`, so no
properness is assumed; for a constant `⊤` both sides of the claims are `⊤`.

*Not treated*: a condition of Attouch–Brézis type for the primal problem with a general `A`; for
infimal convolutions see
`ConvexAnalysis.infimalConvolution_eq_fenchelConjugate_add_of_zero_mem_strongRelativeInterior`.

*Two polyhedral functions in infinite dimension.* The results are known in substance. For
`inf_x f x + g (A x)` apply [Luan–Yao, Theorem 5.7][LuanYao2019], on duality for generalized
polyhedral problems in locally convex Hausdorff spaces, on `H × K` to `(x, y) ↦ f x + g y` and the
graph of `A`. It assumes a feasible primal problem; that the dual value is `⊤` otherwise follows
for nonempty domains from the separation in the proof of [Luan–Yao, Theorem 5.3][LuanYao2019], and
is immediate if a domain is empty. The formula
`f □ g = (f* + g*)*` follows from [Luan–Yao–Yen, Proposition 3.12][LuanYaoYen2018] and the
Fenchel–Moreau theorem. The proofs here were found independently.

ReasBook has [R, Theorems 20.1, 31.1][R] and [R, Corollary 20.1.1][R] with polyhedral terms for
proper functions on `Fin n → ℝ`. Its version of [R, Corollary 31.2.1][R] has no polyhedral case, and
its condition (b) is that the dual program is strongly consistent. Nothing is adapted.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Corollaries 19.3.4,
  20.1.1 and 31.2.1, Theorem 31.1.
* [N. N. Luan, J.-C. Yao, *Generalized polyhedral convex optimization problems*][LuanYao2019],
  J. Global Optim. 75 (2019), 789–811.
* [N. N. Luan, J.-C. Yao, N. D. Yen, *On some generalized polyhedral convex
  constructions*][LuanYaoYen2018], Numer. Funct. Anal. Optim. 39 (2018), 537–570.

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

/-- **The infimal convolution of two polyhedral functions as a conjugate**, more general than
[R, Corollary 20.1.1][R] in the case of two polyhedral functions, since the space is any real
Hilbert space: if `dom f*` and `dom g*` meet, then `f □ g = (f* + g*)*`. The conjugates need not be
polyhedral there. The infimal convolution is polyhedral and attained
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
here one of them may be the constant `⊤`. For proper functions the result is proper
(`ConvexAnalysis.isProper_fenchelConjugate_sum_fenchelConjugate`). -/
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

/-- The function `(∑ i ∈ s, (f i)*)*` is proper if the `f i` are proper and the domains of the
conjugates have a common point, part of [R, Corollary 20.1.1][R]. By
`ConvexAnalysis.isLeast_fenchelConjugate_sum_of_isPolyhedralFun_or_mem_intrinsicInterior` it is the
infimal convolution of the `f i`. The space may have any dimension. -/
theorem isProper_fenchelConjugate_sum_fenchelConjugate (hf : ∀ i ∈ s, IsProper (f i)) {u₀ : H}
    (hu₀ : ∀ i ∈ s, u₀ ∈ effectiveDomain (fenchelConjugate (f i))) :
    IsProper (fenchelConjugate (∑ i ∈ s, fenchelConjugate (f i))) := by
  refine ⟨fun x ↦ bot_lt_iff_ne_bot.2 fun hx ↦ ?_, ?_⟩
  · have h := fenchelConjugate_eq_bot_iff.1 hx u₀
    rw [Finset.sum_apply] at h
    exact (sum_lt_top hu₀).ne h
  · choose! v hv using fun i hi ↦ (hf i hi).nonempty_effectiveDomain
    exact ⟨∑ i ∈ s, v i, (fenchelConjugate_sum_fenchelConjugate_le
      (fun i hi ↦ (hf i hi).ne_bot) v).trans_lt (sum_lt_top hv)⟩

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

/-- **Primal solutions, polyhedral `f`**, more general than [R, Corollary 31.2.1 (b)][R] in the case
that `f` is polyhedral: let `f` be polyhedral on a finite-dimensional space `H` and `g` convex and
lower semicontinuous on a Hilbert space `K`. If some `w` has `A† w ∈ dom f*` and `-w ∈ ri (dom g*)`,
then `inf_x f x + g (A x)` is attained, and it is equal to the dual value
`sup_w -f* (A† w) - g* (-w)`; see `ConvexAnalysis.isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup`.
This is half of the remark on polyhedral functions after the corollary, which is stated there with
its proof omitted and for `K` of finite dimension. The relative interior in `K` is the algebraic
one, which is `intrinsicInterior ℝ` in finite dimension
(`ConvexAnalysis.Convex.algebraicRelativeInterior_eq_intrinsicInterior`). The lower semicontinuity
of `g` is needed, and so is finite dimension of `H`; see the implementation notes of the module. -/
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

/-- **Primal solutions for two polyhedral functions**, more general than
[R, Corollary 31.2.1 (b)][R] in the case of two polyhedral functions, since the spaces may have any
dimension: for polyhedral `f` and `g` on real Hilbert spaces, if some `w` has `A† w ∈ dom f*` and
`-w ∈ dom g*`, that is, if the dual problem is feasible, then `inf_x f x + g (A x)` is attained, and
it is equal to the dual value `sup_w -f* (A† w) - g* (-w)`; see
`ConvexAnalysis.isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup`. If the primal problem is infeasible,
then both values are `⊤`. -/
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
  have hp : IsPolyhedralFun p := hΦ.isPolyhedralFun_iInf_prodMk_iff.2 hpbot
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

/-- **Primal solutions, polyhedral `g`**, more general than [R, Corollary 31.2.1 (b)][R] in the case
that `g` is polyhedral: let `f` be convex and lower semicontinuous on a finite-dimensional space `H`
and `g` polyhedral on a Hilbert space `K`. If some `w` has `A† w ∈ ri (dom f*)` and `-w ∈ dom g*`,
then `inf_x f x + g (A x)` is attained, and it is equal to the dual value
`sup_w -f* (A† w) - g* (-w)`; see `ConvexAnalysis.isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup`.
This is the other half of the remark on polyhedral functions after the corollary, where `K` has
finite dimension too. The lower semicontinuity of `f` is needed, and so is finite dimension of `H`;
see the implementation notes of the module. -/
theorem exists_add_comp_eq_iSup_of_isPolyhedralFun_right [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hflsc : LowerSemicontinuous f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : ∃ w, (A†) w ∈ intrinsicInterior ℝ (effectiveDomain (fenchelConjugate f)) ∧
      -w ∈ effectiveDomain (fenchelConjugate g)) :
    ∃ x, f x + g (A x) = ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) := by
  obtain ⟨w₀, hw₀, hw₀'⟩ := h
  have hw₁ := intrinsicInterior_subset hw₀
  have hfbot := ne_bot_of_mem_effectiveDomain_fenchelConjugate hw₁
  have hgbot : ∀ y, g y ≠ ⊥ := fun y ↦ (hg.bot_lt y).ne'
  by_cases hf' : ∀ x, f x = ⊤
  · exact exists_add_comp_eq_iSup_of_eq_top A hfbot hgbot (.inl hf') hw₁ hw₀'
  have hweak := iSup_neg_fenchelConjugate_sub_le_iInf_add_comp f g A
  by_cases hd : (effectiveDomain g ∩ range A).Nonempty
  · -- the theorem for the polyhedral function `g ∘ A`, then for `f`, and the identity
    have hgA := fenchelConjugate_comp_eq_iInf_of_isPolyhedralFun hg A hd
    obtain ⟨x, hx⟩ := exists_add_comp_eq_iSup_of_isPolyhedralFun_left (hg.comp A) hf hflsc
      (.id ℝ H) ⟨-(A†) w₀, by
        simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
        refine lt_of_le_of_lt ((hgA _).trans_le (iInf₂_le (-w₀) (map_neg _ _))) hw₀', by
        rwa [neg_neg, Convex.algebraicRelativeInterior_eq_intrinsicInterior
          (convexFun_fenchelConjugate f).convex_effectiveDomain]⟩
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hx
    refine ⟨x, le_antisymm ?_ (hweak.trans (iInf_le _ x))⟩
    rw [add_comm, hx]
    refine iSup_le fun u ↦ ?_
    by_cases hu : u ∈ range (A†)
    · obtain ⟨w, rfl, hw⟩ := exists_fenchelConjugate_comp_eq_of_isPolyhedralFun hg A hd hu
      refine le_trans (le_of_eq ?_)
        (le_iSup (fun w ↦ -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)) (-w))
      rw [neg_neg, hw, map_neg, sub_eq_add_neg, sub_eq_add_neg, add_comm]
      rfl
    · have : fenchelConjugate (fun x ↦ g (A x)) u = ⊤ :=
        (hgA u).trans (iInf₂_eq_top.2 fun w hw ↦ absurd ⟨w, hw⟩ hu)
      rw [this, EReal.neg_top, sub_eq_add_neg, EReal.bot_add]
      exact bot_le
  · -- the primal value is `⊤`; for the dual value replace `f` by the linear function `⟪A† w₀, ·⟫`
    have htop : ∀ x, g (A x) = ⊤ := fun x ↦ by_contra fun hx ↦
      hd ⟨A x, lt_top_iff_ne_top.2 hx, x, rfl⟩
    have hl : IsPolyhedralFun fun x : H ↦ ((⟪(A†) w₀, x⟫_ℝ : ℝ) : EReal) := by
      simpa using isPolyhedralFun_coe_clm_sub (innerSL ℝ ((A†) w₀)) 0
    obtain ⟨x, hx⟩ := exists_add_comp_eq_iSup_of_isPolyhedralFun_of_isPolyhedralFun hl hg A
      ⟨w₀, by simp [fenchelConjugate_inner], hw₀'⟩
    rw [htop, EReal.coe_add_top, fenchelConjugate_inner] at hx
    refine ⟨x, ?_⟩
    rw [htop, EReal.add_top_of_ne_bot (hfbot x), eq_comm, EReal.eq_top_iff_forall_lt]
    intro M
    have hr := EReal.coe_toReal hw₁.ne fun h ↦ hf' (fenchelConjugate_eq_bot_iff.1 h)
    set r := (fenchelConjugate f ((A†) w₀)).toReal
    obtain ⟨w, hw⟩ := lt_iSup_iff.1 ((EReal.coe_lt_top (M + r)).trans_eq hx)
    by_cases hwA : (A†) w = (A†) w₀
    · refine lt_of_lt_of_le ?_
        (le_iSup (fun w ↦ -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)) w)
      simp only [hwA, convexIndicator_of_mem (mem_singleton_self _), neg_zero, zero_sub] at hw ⊢
      rw [← hr]
      by_cases hgw : fenchelConjugate g (-w) = ⊥
      · rw [hgw, EReal.sub_bot (by simp)]
        exact EReal.coe_lt_top M
      by_cases hgw' : fenchelConjugate g (-w) = ⊤
      · simp [hgw'] at hw
      rw [← EReal.coe_toReal hgw' hgw] at hw ⊢
      norm_cast at hw ⊢
      linarith
    · rw [convexIndicator_of_notMem (by simpa using hwA), EReal.neg_top, sub_eq_add_neg,
        EReal.bot_add] at hw
      exact absurd hw not_lt_bot

/-- **Primal solutions under a condition on relative interiors**, more general than [R, Corollary
31.2.1 (b)][R]: let `f` and `g` be convex and lower semicontinuous. If some `w` has
`A† w ∈ ri (dom f*)` and `-w ∈ ri (dom g*)`, then `inf_x f x + g (A x)` is attained, and it is equal
to the dual value `sup_w -f* (A† w) - g* (-w)`; see
`ConvexAnalysis.isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup`. Only `H` has finite dimension, which
is needed; in [R] both spaces have. The relative interior of `dom g*` in `K` is
`algebraicRelativeInterior`, which is `intrinsicInterior ℝ` if `K` has finite dimension. -/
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

/-! #### The case `A = id` -/

section Id

variable {g : H → EReal}

/-- **Fenchel duality with primal attainment, one polyhedral function**, part of
[R, Theorem 31.1 (b)][R]: let `f` be polyhedral and `g` convex and lower semicontinuous on a
finite-dimensional space. If some `w ∈ dom f*` has `-w ∈ ri (dom g*)`, then `f + g` has a minimizer,
and `inf_x f x + g x = sup_w -f* w - g* (-w)`. In [R] the difference of a convex and a concave
function stands in place of the sum. For a polyhedral `g` exchange the two functions. -/
theorem exists_isMinOn_add_and_iInf_eq_iSup_of_isPolyhedralFun [FiniteDimensional ℝ H]
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (h : ∃ w ∈ effectiveDomain (fenchelConjugate f),
      -w ∈ intrinsicInterior ℝ (effectiveDomain (fenchelConjugate g))) :
    ∃ x, IsMinOn (fun x ↦ f x + g x) univ x ∧
      ⨅ x, f x + g x = ⨆ w, -fenchelConjugate f w - fenchelConjugate g (-w) := by
  obtain ⟨w, hw, hw'⟩ := h
  obtain ⟨x, hx⟩ := exists_add_comp_eq_iSup_of_isPolyhedralFun_left hf hg hglsc (.id ℝ H)
    ⟨w, by simpa using hw, by rwa [Convex.algebraicRelativeInterior_eq_intrinsicInterior
      (convexFun_fenchelConjugate g).convex_effectiveDomain]⟩
  exact ⟨x, by simpa using isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup (.id ℝ H) hx⟩

/-- **Fenchel duality with primal attainment, two polyhedral functions**, more general than
[R, Theorem 31.1 (b)][R] in the case of two polyhedral functions, since the space is any real
Hilbert space: if some `w ∈ dom f*` has `-w ∈ dom g*`, then `f + g` has a minimizer, and
`inf_x f x + g x = sup_w -f* w - g* (-w)`. -/
theorem exists_isMinOn_add_and_iInf_eq_iSup_of_isPolyhedralFun_of_isPolyhedralFun
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : ∃ w ∈ effectiveDomain (fenchelConjugate f), -w ∈ effectiveDomain (fenchelConjugate g)) :
    ∃ x, IsMinOn (fun x ↦ f x + g x) univ x ∧
      ⨅ x, f x + g x = ⨆ w, -fenchelConjugate f w - fenchelConjugate g (-w) := by
  obtain ⟨w, hw, hw'⟩ := h
  obtain ⟨x, hx⟩ := exists_add_comp_eq_iSup_of_isPolyhedralFun_of_isPolyhedralFun hf hg (.id ℝ H)
    ⟨w, by simpa using hw, hw'⟩
  exact ⟨x, by simpa using isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup (.id ℝ H) hx⟩

/-- **Fenchel duality with primal attainment and relative interiors**, part of
[R, Theorem 31.1 (b)][R]: let `f` and `g` be convex and lower semicontinuous on a finite-dimensional
space. If some `w ∈ ri (dom f*)` has `-w ∈ ri (dom g*)`, then `f + g` has a minimizer, and
`inf_x f x + g x = sup_w -f* w - g* (-w)`. -/
theorem exists_isMinOn_add_and_iInf_eq_iSup_of_intrinsicInterior [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g)
    (h : ∃ w ∈ intrinsicInterior ℝ (effectiveDomain (fenchelConjugate f)),
      -w ∈ intrinsicInterior ℝ (effectiveDomain (fenchelConjugate g))) :
    ∃ x, IsMinOn (fun x ↦ f x + g x) univ x ∧
      ⨅ x, f x + g x = ⨆ w, -fenchelConjugate f w - fenchelConjugate g (-w) := by
  obtain ⟨w, hw, hw'⟩ := h
  obtain ⟨x, hx⟩ := exists_add_comp_eq_iSup_of_intrinsicInterior hf hflsc hg hglsc (.id ℝ H)
    ⟨w, by simpa using hw, by rwa [Convex.algebraicRelativeInterior_eq_intrinsicInterior
      (convexFun_fenchelConjugate g).convex_effectiveDomain]⟩
  exact ⟨x, by simpa using isMinOn_and_iInf_eq_iSup_of_add_comp_eq_iSup (.id ℝ H) hx⟩

end Id

end Primal

end ConvexAnalysis
