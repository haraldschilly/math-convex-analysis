/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.PolyhedralFunction
public import ConvexAnalysis.InfimalConvolution

/-!
# Images, partial minimization and infimal convolution of polyhedral functions

The function `y ↦ inf {P x | A x = y}` for a polyhedral `P` and a linear `A`, with the special cases
of partial minimization and infimal convolution. The infima are attained, and the result is
polyhedral, if it has one finite value ([R, Section 19][R]).

## Main statements

* `ConvexAnalysis.bot_lt_of_isPolyhedralSet_epigraph`: a function with a polyhedral epigraph and one
  finite value never takes the value `⊥`, so it is polyhedral
  (`ConvexAnalysis.isPolyhedralFun_of_isPolyhedralSet_epigraph`);
  `ConvexAnalysis.isPolyhedralSet_epigraph_iff`: all functions with a polyhedral epigraph.
* **Images** [R, Corollary 19.3.1][R]: `ConvexAnalysis.IsPolyhedralFun.iInf_image`, with attainment
  in `ConvexAnalysis.exists_eq_iInf_image`; the target must have finite dimension
  (`ConvexAnalysis.isPolyhedralFun_iInf_image_zero_iff`).
* **Partial minimization** in every dimension: `ConvexAnalysis.IsPolyhedralFun.iInf_prodMk`,
  `ConvexAnalysis.exists_eq_iInf_prodMk`.
* **Infimal convolution** in every dimension [R, Corollary 19.3.4][R]:
  `ConvexAnalysis.IsPolyhedralFun.infimalConvolution`,
  `ConvexAnalysis.IsPolyhedralFun.exists_infimalConvolution_eq_add`, and
  `ConvexAnalysis.IsPolyhedralFun.epigraph_infimalConvolution`: `epi (f □ g) = epi f + epi g`.
* **Minimizers** [R, Corollary 27.3.2][R]: `ConvexAnalysis.IsPolyhedralFun.exists_isMinOn` and
  `ConvexAnalysis.IsPolyhedralFun.exists_isMinOn_of_isPolyhedralSet`.
* **Recession functions**: `ConvexAnalysis.IsPolyhedralFun.recessionFunction` is polyhedral;
  `ConvexAnalysis.IsPolyhedralFun.recessionFunction_iInf_image`,
  `ConvexAnalysis.IsPolyhedralFun.recessionFunction_iInf_prodMk`,
  `ConvexAnalysis.IsPolyhedralFun.recessionFunction_infimalConvolution`: of images, partial
  minima and infimal convolutions.
* `ConvexAnalysis.exists_eq_iInf_of_isClosed`: attainment of an infimum from a closed projection of
  the epigraph, for any function.

## Implementation notes

*The value `⊥`.* An image of a polyhedral function may be `⊥` on its whole domain, as
`inf_x x`, and then it is not an `ConvexAnalysis.IsPolyhedralFun`. So each result has two forms: the
epigraph is polyhedral without any condition (`…epigraph…`), and the function is polyhedral if one
value is finite, or iff no value is `⊥` (`…_iff`). The statements on the epigraph and on attainment
ask only for a polyhedral epigraph of the given function, which may take the value `⊥` too.

*Dimension.* For fixed `y`, the numbers `t` with `P x ≤ t` for some `x` in the fibre form the
projection of a polyhedral set onto `ℝ`, which is closed in every dimension
(`ConvexAnalysis.IsPolyhedralSet.image_snd`). This gives attainment without finite dimension, and
partial minimization is a projection as well. The image under a general linear map needs a target of
finite dimension.

*Relation to other work.* That the infimal convolution of two polyhedral functions is polyhedral in
locally convex Hausdorff spaces is [Luan–Yao–Yen, Proposition 3.12][LuanYaoYen2018], where one of
the two functions may be polyhedral in a more general sense; the proof there shows the equality of
the epigraphs, from which attainment follows. Mathlib has no polyhedral functions
(2026-12-27). ReasBook has results of [R, Section 19][R] on `Fin n → ℝ`. Nothing is adapted.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 7, 9, 19,
  27, 29.
* [N. N. Luan, J.-C. Yao, N. D. Yen, *On some generalized polyhedral convex
  constructions*][LuanYaoYen2018], Numer. Funct. Anal. Optim. 39 (2018), 537–570.

## Tags

polyhedral function, infimal convolution, partial minimization, marginal function, image of a
function, attainment
-/

public section

open Set Filter Topology Module
open scoped Pointwise

namespace ConvexAnalysis

/-! ### Functions with a polyhedral epigraph -/

section Epigraph

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {P : H → EReal}

/-- **A function with a polyhedral epigraph and one finite value never takes the value `⊥`**,
special case of [R, Corollary 7.2.1][R] on lower semicontinuous convex functions, here in every
dimension; the book uses it in the proof of [R, Theorem 23.10][R]. Without a finite value both `⊥`
and `⊤` may occur; see `ConvexAnalysis.isPolyhedralSet_epigraph_iff`. -/
theorem bot_lt_of_isPolyhedralSet_epigraph (hP : IsPolyhedralSet (epigraph P)) {x₀ : H}
    (hbot : P x₀ ≠ ⊥) (htop : P x₀ ≠ ⊤) (x : H) : ⊥ < P x := by
  have hlsc := ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph.2 hP.isClosed
  have hc : ConvexFun P := hP.convex
  exact bot_lt_iff_ne_bot.2
    (hc.ne_bot_of_lowerSemicontinuous (hlsc x₀) (EReal.coe_toReal htop hbot).symm x)

/-- A function with a polyhedral epigraph and one finite value is a polyhedral function. Compare
`ConvexAnalysis.isPolyhedralFun_iff_isPolyhedralSet_epigraph`, which asks that the value `⊥` does
not occur at all. -/
theorem isPolyhedralFun_of_isPolyhedralSet_epigraph (hP : IsPolyhedralSet (epigraph P)) {x₀ : H}
    (hbot : P x₀ ≠ ⊥) (htop : P x₀ ≠ ⊤) : IsPolyhedralFun P :=
  (isPolyhedralFun_iff_isPolyhedralSet_epigraph
    (bot_lt_of_isPolyhedralSet_epigraph hP hbot htop)).2 hP

/-- **The two kinds of functions with a polyhedral epigraph**: the polyhedral functions without the
value `⊥`, and the functions that are `⊥` on a polyhedral set and `⊤` outside. -/
theorem isPolyhedralSet_epigraph_iff : IsPolyhedralSet (epigraph P) ↔
    IsPolyhedralFun P ∨ IsPolyhedralSet (effectiveDomain P) ∧ ∀ x, P x = ⊥ ∨ P x = ⊤ := by
  constructor
  · intro hP
    by_cases h : ∃ x, P x ≠ ⊥ ∧ P x ≠ ⊤
    · obtain ⟨x, h1, h2⟩ := h
      exact .inl (isPolyhedralFun_of_isPolyhedralSet_epigraph hP h1 h2)
    push Not at h
    have h' : ∀ x, P x = ⊥ ∨ P x = ⊤ := fun x ↦ or_iff_not_imp_left.2 (h x)
    refine .inr ⟨?_, h'⟩
    convert hP.image_fst using 1
    ext x
    simp only [mem_effectiveDomain, mem_image, mem_epigraph, Prod.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun hx ↦ ⟨0, by simp [(h' x).resolve_right hx.ne]⟩,
      fun ⟨t, ht⟩ ↦ ht.trans_lt (EReal.coe_lt_top t)⟩
  · rintro (hP | ⟨hd, h⟩)
    · exact hP.isPolyhedralSet_epigraph
    convert hd.preimage (.fst ℝ H ℝ) using 1
    ext p
    simp only [mem_epigraph, mem_preimage, mem_effectiveDomain, ContinuousLinearMap.coe_fst']
    rcases h p.1 with h | h <;> simp [h]

end Epigraph

/-! ### Attained infima -/

section Attained

variable {ι : Type*} {φ : ι → EReal}

/-- If the real numbers `t` with `φ i ≤ t` for some `i` form a closed set, then `⨅ i, φ i ≤ t` for a
real number `t` iff `φ i ≤ t` for some `i`. The closed set is the projection of an epigraph in the
applications. -/
theorem iInf_le_coe_iff_of_isClosed (hc : IsClosed {t : ℝ | ∃ i, φ i ≤ t}) (t : ℝ) :
    ⨅ i, φ i ≤ t ↔ ∃ i, φ i ≤ t := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ (iInf_le φ i).trans hi⟩
  have hs : ∀ s > t, s ∈ {t : ℝ | ∃ i, φ i ≤ t} := fun s hs ↦ by
    obtain ⟨i, hi⟩ := iInf_lt_iff.1 (h.trans_lt (EReal.coe_lt_coe_iff.2 hs))
    exact ⟨i, hi.le⟩
  exact hc.mem_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] t) (𝓝 t))
    (eventually_mem_nhdsWithin.mono hs)

/-- **An infimum other than `⊥` is attained if the real numbers above some value form a closed
set**: the set of `t` with `φ i ≤ t` for some `i`. The value `⊤` is included. -/
theorem exists_eq_iInf_of_isClosed [Nonempty ι] (hc : IsClosed {t : ℝ | ∃ i, φ i ≤ t})
    (hbot : ⨅ i, φ i ≠ ⊥) : ∃ i, φ i = ⨅ i, φ i := by
  by_cases htop : ⨅ i, φ i = ⊤
  · exact ⟨Classical.arbitrary ι, by rw [htop]; exact iInf_eq_top.1 htop _⟩
  have hr := EReal.coe_toReal htop hbot
  obtain ⟨i, hi⟩ := (iInf_le_coe_iff_of_isClosed hc _).1 hr.ge
  exact ⟨i, (hi.trans hr.le).antisymm (iInf_le φ i)⟩

end Attained

/-! ### Partial minimization -/

section PartialMinimization

variable {E F : Type*}

section Topological

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {Φ : E × F → EReal}

private theorem isClosed_setOf_exists_prodMk_le (hΦ : IsPolyhedralSet (epigraph Φ)) (y : F) :
    IsClosed {t : ℝ | ∃ x, Φ (x, y) ≤ t} := by
  convert (hΦ.preimage_add_const (F := E × ℝ)
    (((ContinuousLinearMap.inl ℝ E F) ∘L .fst ℝ E ℝ).prod (.snd ℝ E ℝ))
    ((0, y), 0)).image_snd.isClosed using 1
  ext t
  simp

/-- Partial minimization of a function with a polyhedral epigraph: `⨅ x, Φ (x, y) ≤ t` for a real
number `t` iff `Φ (x, y) ≤ t` for some `x`. -/
theorem iInf_prodMk_le_coe_iff (hΦ : IsPolyhedralSet (epigraph Φ)) (y : F) (t : ℝ) :
    ⨅ x, Φ (x, y) ≤ t ↔ ∃ x, Φ (x, y) ≤ t :=
  iInf_le_coe_iff_of_isClosed (isClosed_setOf_exists_prodMk_le hΦ y) t

/-- **Partial minimization of a polyhedral function is attained**, part of [R, Theorem 29.2][R]: if
`⨅ x, Φ (x, y)` is not `⊥`, then it is a value of `Φ` (the value `⊤` if `Φ (x, y) = ⊤` for all
`x`). The spaces may have any dimension, and `Φ` may take the value `⊥` elsewhere. -/
theorem exists_eq_iInf_prodMk (hΦ : IsPolyhedralSet (epigraph Φ)) {y : F}
    (hbot : ⨅ x, Φ (x, y) ≠ ⊥) : ∃ x, Φ (x, y) = ⨅ x, Φ (x, y) :=
  exists_eq_iInf_of_isClosed (isClosed_setOf_exists_prodMk_le hΦ y) hbot

/-- Partial minimization of a function with a polyhedral epigraph gives a function with a
polyhedral epigraph, in every dimension, part of [R, Theorem 29.2][R]. The result may take the value
`⊥`, for example if `Φ (x, y) = x` on `ℝ × ℝ`; if it has one finite value, it is a polyhedral
function by `ConvexAnalysis.IsPolyhedralFun.iInf_prodMk`. -/
theorem isPolyhedralSet_epigraph_iInf_prodMk (hΦ : IsPolyhedralSet (epigraph Φ)) :
    IsPolyhedralSet (epigraph fun y ↦ ⨅ x, Φ (x, y)) := by
  convert (hΦ.preimage (F := E × F × ℝ) (((ContinuousLinearMap.fst ℝ E (F × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ F ℝ) ∘L .snd ℝ E (F × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ F ℝ) ∘L .snd ℝ E (F × ℝ)))).image_snd using 1
  ext ⟨y, t⟩
  simp [iInf_prodMk_le_coe_iff hΦ]

end Topological

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Φ : E × F → EReal}

/-- **Partial minimization of a polyhedral function gives a polyhedral function**, part of
[R, Theorem 29.2][R], in every dimension, if the result has one finite value. The infima are
attained (`ConvexAnalysis.exists_eq_iInf_prodMk`). -/
theorem IsPolyhedralFun.iInf_prodMk (hΦ : IsPolyhedralFun Φ) {y₀ : F}
    (hbot : ⨅ x, Φ (x, y₀) ≠ ⊥) (htop : ⨅ x, Φ (x, y₀) ≠ ⊤) :
    IsPolyhedralFun fun y ↦ ⨅ x, Φ (x, y) :=
  isPolyhedralFun_of_isPolyhedralSet_epigraph
    (isPolyhedralSet_epigraph_iInf_prodMk hΦ.isPolyhedralSet_epigraph) hbot htop

/-- Partial minimization of a polyhedral function gives a polyhedral function iff the result does
not take the value `⊥`, in every dimension. -/
theorem IsPolyhedralFun.isPolyhedralFun_iInf_prodMk_iff (hΦ : IsPolyhedralFun Φ) :
    (IsPolyhedralFun fun y ↦ ⨅ x, Φ (x, y)) ↔ ∀ y, ⨅ x, Φ (x, y) ≠ ⊥ :=
  ⟨fun h y ↦ (h.bot_lt y).ne', fun h ↦ (isPolyhedralFun_iff_isPolyhedralSet_epigraph
    fun y ↦ bot_lt_iff_ne_bot.2 (h y)).2
      (isPolyhedralSet_epigraph_iInf_prodMk hΦ.isPolyhedralSet_epigraph)⟩

end PartialMinimization

/-! ### Images under linear maps -/

section Image

section Topological

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommGroup F]
  [Module ℝ F] {P : E → EReal}

private theorem isClosed_setOf_exists_fiber_le (hP : IsPolyhedralSet (epigraph P))
    (A : E →ₗ[ℝ] F) (y : F) : IsClosed {t : ℝ | ∃ x : {x // A x = y}, P x ≤ t} := by
  by_cases hy : ∃ x₀, A x₀ = y
  · -- the fibre is `x₀ + ker A`
    obtain ⟨x₀, rfl⟩ := hy
    convert (hP.preimage_add_const (F := LinearMap.ker A × ℝ)
      (((LinearMap.ker A).subtypeL ∘L .fst ℝ _ ℝ).prod (.snd ℝ _ ℝ)) (x₀, 0)).image_snd.isClosed
      using 1
    ext t
    simp only [Subtype.exists, exists_prop, mem_ofPred_eq, mem_image, Prod.exists, exists_eq_right]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x - x₀, by simp [hx], by simpa using h⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨k + x₀, by simp [LinearMap.mem_ker.1 hk], by simpa using h⟩
  · convert isClosed_empty using 1
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨x, -⟩
    exact hy ⟨x, x.2⟩

/-- The image of a function with a polyhedral epigraph under a linear map `A`: for a real number
`t` the infimum of `P` on the fibre `A x = y` is at most `t` iff `P x ≤ t` for some `x` in the
fibre. The spaces may have any dimension, and `A` need not be continuous. -/
theorem iInf_image_le_coe_iff (hP : IsPolyhedralSet (epigraph P)) (A : E →ₗ[ℝ] F) (y : F)
    (t : ℝ) : ⨅ (x) (_ : A x = y), P x ≤ t ↔ ∃ x, A x = y ∧ P x ≤ t := by
  rw [iInf_subtype']
  simpa using iInf_le_coe_iff_of_isClosed (isClosed_setOf_exists_fiber_le hP A y) t

/-- **The infima that define the image of a polyhedral function are attained**, part of
[R, Corollary 19.3.1][R]: if the infimum of `P` on the fibre `A x = y` is not `⊥` and the fibre is
nonempty, then it is a value of `P`. The spaces may have any dimension, and `A` need not be
continuous. -/
theorem exists_eq_iInf_image (hP : IsPolyhedralSet (epigraph P)) (A : E →ₗ[ℝ] F) {y : F}
    (hy : y ∈ range A) (hbot : ⨅ (x) (_ : A x = y), P x ≠ ⊥) :
    ∃ x, A x = y ∧ P x = ⨅ (x) (_ : A x = y), P x := by
  rw [iInf_subtype'] at hbot ⊢
  obtain ⟨x₀, hx₀⟩ := hy
  have : Nonempty {x // A x = y} := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨x, hx⟩ := exists_eq_iInf_of_isClosed (isClosed_setOf_exists_fiber_le hP A y) hbot
  exact ⟨x, x.2, hx⟩

/-- The epigraph of the image of a function with a polyhedral epigraph under a linear map `A` is the
image of the epigraph under `A × id`, in every dimension. -/
theorem epigraph_iInf_image (hP : IsPolyhedralSet (epigraph P)) (A : E →ₗ[ℝ] F) :
    epigraph (fun y ↦ ⨅ (x) (_ : A x = y), P x) =
      A.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) '' epigraph P := by
  ext ⟨y, t⟩
  simp only [mem_epigraph, iInf_image_le_coe_iff hP, mem_image, LinearMap.prodMap_apply,
    LinearMap.id_apply, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, t, h, hx, rfl⟩, by rintro ⟨x, s, h, hx, rfl⟩; exact ⟨x, hx, h⟩⟩

/-- **The image of a function with a polyhedral epigraph under a linear map** `A`, the function
`y ↦ inf {P x | A x = y}`, has a polyhedral epigraph, part of [R, Corollary 19.3.1][R]. The target
has finite dimension, which is needed (`ConvexAnalysis.isPolyhedralFun_iInf_image_zero_iff`); the
source may have any dimension, and `A` need not be continuous. The image may take the value `⊥`. -/
theorem isPolyhedralSet_epigraph_iInf_image [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] [FiniteDimensional ℝ F] (hP : IsPolyhedralSet (epigraph P))
    (A : E →ₗ[ℝ] F) : IsPolyhedralSet (epigraph fun y ↦ ⨅ (x) (_ : A x = y), P x) := by
  rw [epigraph_iInf_image hP]
  exact hP.image _

end Topological

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K]
  [NormedSpace ℝ K] {P : H → EReal}

/-- **The image of a polyhedral function under a linear map is polyhedral**, part of
[R, Corollary 19.3.1][R]: `y ↦ inf {P x | A x = y}` is polyhedral if it has one finite value. The
infima are attained (`ConvexAnalysis.exists_eq_iInf_image`). The target has finite dimension, which
is needed (`ConvexAnalysis.isPolyhedralFun_iInf_image_zero_iff`). -/
theorem IsPolyhedralFun.iInf_image [FiniteDimensional ℝ K] (hP : IsPolyhedralFun P)
    (A : H →ₗ[ℝ] K) {y₀ : K} (hbot : ⨅ (x) (_ : A x = y₀), P x ≠ ⊥)
    (htop : ⨅ (x) (_ : A x = y₀), P x ≠ ⊤) :
    IsPolyhedralFun fun y ↦ ⨅ (x) (_ : A x = y), P x :=
  isPolyhedralFun_of_isPolyhedralSet_epigraph
    (isPolyhedralSet_epigraph_iInf_image hP.isPolyhedralSet_epigraph A) hbot htop

/-- The image of a polyhedral function under a linear map is polyhedral iff it does not take the
value `⊥`. The image of the constant `⊤` is included. -/
theorem IsPolyhedralFun.isPolyhedralFun_iInf_image_iff [FiniteDimensional ℝ K]
    (hP : IsPolyhedralFun P) (A : H →ₗ[ℝ] K) :
    (IsPolyhedralFun fun y ↦ ⨅ (x) (_ : A x = y), P x) ↔
      ∀ y, ⨅ (x) (_ : A x = y), P x ≠ ⊥ :=
  ⟨fun h y ↦ (h.bot_lt y).ne', fun h ↦ (isPolyhedralFun_iff_isPolyhedralSet_epigraph
    fun y ↦ bot_lt_iff_ne_bot.2 (h y)).2
      (isPolyhedralSet_epigraph_iInf_image hP.isPolyhedralSet_epigraph A)⟩

/-- The target must have finite dimension in `ConvexAnalysis.IsPolyhedralFun.iInf_image`: the image
of the polyhedral function `0` under the linear map `0` is the indicator function of `{0}`, which
is polyhedral only in finite dimension. -/
theorem isPolyhedralFun_iInf_image_zero_iff :
    (IsPolyhedralFun fun y : K ↦ ⨅ (x : H) (_ : (0 : H →ₗ[ℝ] K) x = y), (0 : EReal)) ↔
      FiniteDimensional ℝ K := by
  have : (fun y : K ↦ ⨅ (x : H) (_ : (0 : H →ₗ[ℝ] K) x = y), (0 : EReal)) =
      convexIndicator {0} := by
    funext y
    by_cases hy : y = 0
    · simp [hy, convexIndicator]
    · simp [convexIndicator, hy, Ne.symm hy]
  rw [this, isPolyhedralFun_convexIndicator_iff, isPolyhedralSet_singleton_iff]

/-- **A polyhedral function attains its infimum over a polyhedral set on which it is bounded
below**, more general than [R, Corollary 27.3.2][R]: the space may have any dimension. -/
theorem IsPolyhedralFun.exists_isMinOn_of_isPolyhedralSet (hP : IsPolyhedralFun P) {C : Set H}
    (hC : IsPolyhedralSet C) (hne : C.Nonempty) {m : ℝ} (hm : ∀ x ∈ C, (m : EReal) ≤ P x) :
    ∃ x ∈ C, IsMinOn P C x := by
  have hQ := hP.add hC.isPolyhedralFun_convexIndicator
  have hle : ∀ x, (m : EReal) ≤ P x + convexIndicator C x := fun x ↦ by
    by_cases hx : x ∈ C
    · simpa [convexIndicator_of_mem hx] using hm x hx
    · simp [convexIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hP.bot_lt x).ne']
  -- the image under the map `0`
  obtain ⟨x, -, hx⟩ := exists_eq_iInf_image hQ.isPolyhedralSet_epigraph (0 : H →ₗ[ℝ] ℝ)
    (y := 0) ⟨0, rfl⟩ ((EReal.bot_lt_coe m).trans_le (le_iInf₂ fun x _ ↦ hle x)).ne'
  have hmin : ∀ y ∈ C, P x + convexIndicator C x ≤ P y := fun y hy ↦ by
    rw [hx]
    exact (iInf₂_le (f := fun x (_ : (0 : H →ₗ[ℝ] ℝ) x = 0) ↦ P x + convexIndicator C x) y
      rfl).trans_eq (by simp [convexIndicator_of_mem hy])
  by_cases hxC : x ∈ C
  · exact ⟨x, hxC, fun y hy ↦ by simpa [convexIndicator_of_mem hxC] using hmin y hy⟩
  · -- then `P = ⊤` on `C`
    obtain ⟨z, hz⟩ := hne
    refine ⟨z, hz, fun y hy ↦ ?_⟩
    have := hmin y hy
    rw [convexIndicator_of_notMem hxC, EReal.add_top_of_ne_bot (hP.bot_lt x).ne',
      top_le_iff] at this
    exact le_top.trans_eq this.symm

/-- **A polyhedral function that is bounded below has a minimizer**, special case of
[R, Corollary 27.3.2][R] for the whole space, here in every dimension. -/
theorem IsPolyhedralFun.exists_isMinOn (hP : IsPolyhedralFun P) {m : ℝ}
    (hm : ∀ x, (m : EReal) ≤ P x) : ∃ x, IsMinOn P univ x := by
  obtain ⟨x, -, hx⟩ := hP.exists_isMinOn_of_isPolyhedralSet isPolyhedralSet_univ ⟨0, mem_univ _⟩
    fun x _ ↦ hm x
  exact ⟨x, hx⟩

end Image

/-! ### Infimal convolution -/

section InfimalConvolution

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {f g : H → EReal}

private theorem isClosed_setOf_exists_add_le (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (x : H) : IsClosed {t : ℝ | ∃ y, f y + g (x - y) ≤ t} := by
  have h : IsPolyhedralFun fun y ↦ f y + g (x - y) := by
    convert hf.add (hg.comp_add_const (-.id ℝ H) x) using 3 with y
    simp [sub_eq_neg_add]
  convert h.isPolyhedralSet_epigraph.image_snd.isClosed using 1
  ext t
  simp

/-- For polyhedral functions and a real number `t`: `(f □ g) x ≤ t` iff `f y + g (x - y) ≤ t` for
some `y`. -/
theorem IsPolyhedralFun.infimalConvolution_le_coe_iff (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) (x : H) (t : ℝ) :
    infimalConvolution f g x ≤ t ↔ ∃ y, f y + g (x - y) ≤ t :=
  iInf_le_coe_iff_of_isClosed (isClosed_setOf_exists_add_le hf hg x) t

/-- **The infimal convolution of two polyhedral functions is attained** wherever it is not `⊥`, part
of [R, Corollary 19.3.4][R], in every dimension. -/
theorem IsPolyhedralFun.exists_infimalConvolution_eq_add (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) {x : H} (hbot : infimalConvolution f g x ≠ ⊥) :
    ∃ y, infimalConvolution f g x = f y + g (x - y) :=
  (exists_eq_iInf_of_isClosed (isClosed_setOf_exists_add_le hf hg x) hbot).imp fun _ h ↦ h.symm

/-- The epigraph of the infimal convolution of two polyhedral functions is the sum of the
epigraphs, in every dimension; so it is polyhedral. This equality is shown in the proof of
[Luan–Yao–Yen, Proposition 3.12][LuanYaoYen2018]. For general convex functions only
`epi f + epi g ⊆ epi (f □ g)` holds. -/
theorem IsPolyhedralFun.epigraph_infimalConvolution (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) :
    epigraph (infimalConvolution f g) = epigraph f + epigraph g := by
  ext ⟨x, t⟩
  simp only [mem_epigraph, hf.infimalConvolution_le_coe_iff hg, Set.mem_add, Prod.exists,
    Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨y, h⟩
    have h1 : f y ≠ ⊤ := fun h1 ↦ by
      rw [h1, EReal.top_add_of_ne_bot (hg.bot_lt _).ne'] at h
      exact absurd h (EReal.coe_lt_top t).not_ge
    have hr := EReal.coe_toReal h1 (hf.bot_lt y).ne'
    refine ⟨y, (f y).toReal, hr.ge, x - y, t - (f y).toReal, ?_, by simp, by simp⟩
    rw [← hr, add_comm] at h
    rw [EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 h
  · rintro ⟨y, s, hs, z, r, hr, rfl, rfl⟩
    exact ⟨y, by simpa using add_le_add hs hr⟩

/-- The infimal convolution of two polyhedral functions has a polyhedral epigraph, in every
dimension. It may take the value `⊥`, for example for `f = 0` and a linear `g ≠ 0`. -/
theorem IsPolyhedralFun.isPolyhedralSet_epigraph_infimalConvolution (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) : IsPolyhedralSet (epigraph (infimalConvolution f g)) := by
  rw [hf.epigraph_infimalConvolution hg]
  exact hf.isPolyhedralSet_epigraph.add hg.isPolyhedralSet_epigraph

/-- **The infimal convolution of two polyhedral functions is polyhedral**, more general than
[R, Corollary 19.3.4][R]: the space may have any dimension, as in
[Luan–Yao–Yen, Proposition 3.12][LuanYaoYen2018]. One finite value is assumed; the infima are
attained (`ConvexAnalysis.IsPolyhedralFun.exists_infimalConvolution_eq_add`). -/
theorem IsPolyhedralFun.infimalConvolution (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    {x₀ : H} (hbot : infimalConvolution f g x₀ ≠ ⊥) (htop : infimalConvolution f g x₀ ≠ ⊤) :
    IsPolyhedralFun (infimalConvolution f g) :=
  isPolyhedralFun_of_isPolyhedralSet_epigraph
    (hf.isPolyhedralSet_epigraph_infimalConvolution hg) hbot htop

/-- The infimal convolution of two polyhedral functions is polyhedral iff it does not take the
value `⊥`. The case that one of them is the constant `⊤` is included. -/
theorem IsPolyhedralFun.isPolyhedralFun_infimalConvolution_iff (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) : IsPolyhedralFun (ConvexAnalysis.infimalConvolution f g) ↔
      ∀ x, ConvexAnalysis.infimalConvolution f g x ≠ ⊥ :=
  ⟨fun h x ↦ (h.bot_lt x).ne', fun h ↦ (isPolyhedralFun_iff_isPolyhedralSet_epigraph
    fun x ↦ bot_lt_iff_ne_bot.2 (h x)).2 (hf.isPolyhedralSet_epigraph_infimalConvolution hg)⟩

end InfimalConvolution

/-! ### Recession functions -/

section Recession

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K]
  [NormedSpace ℝ K] {P f g : H → EReal}

/-- A function with values in `[-∞, ∞]` is determined by its epigraph. -/
theorem epigraph_injective {α : Type*} : Function.Injective (epigraph : (α → EReal) → _) :=
  fun _ _ h ↦ funext fun x ↦ le_antisymm
    (EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ (Set.ext_iff.1 h (x, s)).2 hs.le)
    (EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ (Set.ext_iff.1 h (x, s)).1 hs.le)

private theorem nonempty_epigraph {α : Type*} {P : α → EReal} (hne : (effectiveDomain P).Nonempty) :
    (epigraph P).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t, ht⟩ := mem_effectiveDomain_iff_exists_le.1 hx
  exact ⟨(x, t), ht⟩

/-- **The recession function of a polyhedral function is polyhedral**, part of
[R, Corollary 19.5.1][R], for functions other than the constant `⊤`, in every dimension. -/
theorem IsPolyhedralFun.recessionFunction (hP : IsPolyhedralFun P)
    (hne : (effectiveDomain P).Nonempty) : IsPolyhedralFun (recessionFunction P) := by
  have hp : IsProper P := ⟨hP.bot_lt, hne⟩
  rw [isPolyhedralFun_iff_isPolyhedralSet_epigraph hp.bot_lt_recessionFunction,
    hp.epigraph_recessionFunction]
  exact hP.isPolyhedralSet_epigraph.recessionCone

/-- **The recession function of the image of a polyhedral function** under a linear map is the image
of the recession function. This is the conclusion of [R, Theorem 9.2][R], where the function is
closed and convex and a condition on its recession directions takes the place of polyhedrality. The
image is assumed to have one finite value. -/
theorem IsPolyhedralFun.recessionFunction_iInf_image [FiniteDimensional ℝ K]
    (hP : IsPolyhedralFun P) (A : H →ₗ[ℝ] K) {y₀ : K} (hbot : ⨅ (x) (_ : A x = y₀), P x ≠ ⊥)
    (htop : ⨅ (x) (_ : A x = y₀), P x ≠ ⊤) :
    ConvexAnalysis.recessionFunction (fun y ↦ ⨅ (x) (_ : A x = y), P x) =
      fun z ↦ ⨅ (d) (_ : A d = z), ConvexAnalysis.recessionFunction P d := by
  have hne : (effectiveDomain P).Nonempty := by
    obtain ⟨x, hx⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 htop)
    exact ⟨x, (iInf_lt_iff.1 hx).elim fun _ h ↦ h⟩
  have hp : IsProper P := ⟨hP.bot_lt, hne⟩
  have hp' : IsProper fun y ↦ ⨅ (x) (_ : A x = y), P x :=
    ⟨(hP.iInf_image A hbot htop).bot_lt, y₀, lt_top_iff_ne_top.2 htop⟩
  refine epigraph_injective ?_
  rw [hp'.epigraph_recessionFunction, epigraph_iInf_image hP.isPolyhedralSet_epigraph,
    epigraph_iInf_image (hP.recessionFunction hne).isPolyhedralSet_epigraph,
    hp.epigraph_recessionFunction,
    hP.isPolyhedralSet_epigraph.recessionCone_image (nonempty_epigraph hne)]

/-- **The recession function of a partial minimum** of a polyhedral function is the partial minimum
of the recession function, in every dimension. The partial minimum is assumed to have one finite
value. For closed convex functions see `ConvexAnalysis.ConvexFun.recessionFunction_iInf_prodMk`. -/
theorem IsPolyhedralFun.recessionFunction_iInf_prodMk {Φ : H × K → EReal} (hΦ : IsPolyhedralFun Φ)
    {y₀ : K} (hbot : ⨅ x, Φ (x, y₀) ≠ ⊥) (htop : ⨅ x, Φ (x, y₀) ≠ ⊤) :
    ConvexAnalysis.recessionFunction (fun y ↦ ⨅ x, Φ (x, y)) =
      fun e ↦ ⨅ d, ConvexAnalysis.recessionFunction Φ (d, e) := by
  have hne : (effectiveDomain Φ).Nonempty := by
    obtain ⟨x, hx⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 htop)
    exact ⟨_, hx⟩
  have hp : IsProper Φ := ⟨hΦ.bot_lt, hne⟩
  have hp' : IsProper fun y ↦ ⨅ x, Φ (x, y) :=
    ⟨(hΦ.iInf_prodMk hbot htop).bot_lt, y₀, lt_top_iff_ne_top.2 htop⟩
  -- the epigraph is a projection of the epigraph of `Φ`, after moving the brackets
  set e : H × K × ℝ →L[ℝ] (H × K) × ℝ := ((ContinuousLinearMap.fst ℝ H (K × ℝ)).prod
    (.fst ℝ K ℝ ∘L .snd ℝ H (K × ℝ))).prod (.snd ℝ K ℝ ∘L .snd ℝ H (K × ℝ))
  have he : Function.Surjective e := fun p ↦ ⟨(p.1.1, p.1.2, p.2), rfl⟩
  have key : ∀ {Ψ : H × K → EReal}, IsPolyhedralSet (epigraph Ψ) →
      epigraph (fun y ↦ ⨅ x, Ψ (x, y)) = Prod.snd '' (e ⁻¹' epigraph Ψ) := fun hΨ ↦ by
    ext ⟨y, t⟩
    simp [e, iInf_prodMk_le_coe_iff hΨ]
  refine epigraph_injective ?_
  rw [hp'.epigraph_recessionFunction, key hΦ.isPolyhedralSet_epigraph,
    (hΦ.isPolyhedralSet_epigraph.preimage e).recessionCone_image_snd
      ((nonempty_epigraph hne).preimage he),
    key (hΦ.recessionFunction hne).isPolyhedralSet_epigraph, hp.epigraph_recessionFunction]
  exact congrArg (Prod.snd '' ·)
    (recessionCone_preimage_of_surjective (q := (e : H × K × ℝ →ₗ[ℝ] (H × K) × ℝ)) he _)

/-- **The recession function of the infimal convolution of two polyhedral functions** is the infimal
convolution of the recession functions, in every dimension. This is the conclusion of
[R, Corollary 9.2.1][R], where the functions are closed and convex, with a condition on their
recession directions. The infimal convolution is assumed to have one finite value. -/
theorem IsPolyhedralFun.recessionFunction_infimalConvolution (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) {x₀ : H} (hbot : ConvexAnalysis.infimalConvolution f g x₀ ≠ ⊥)
    (htop : ConvexAnalysis.infimalConvolution f g x₀ ≠ ⊤) :
    ConvexAnalysis.recessionFunction (ConvexAnalysis.infimalConvolution f g) =
      ConvexAnalysis.infimalConvolution (ConvexAnalysis.recessionFunction f)
        (ConvexAnalysis.recessionFunction g) := by
  obtain ⟨y, hy : f y + g (x₀ - y) < ⊤⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 htop)
  have hf' : (effectiveDomain f).Nonempty := ⟨y, lt_top_iff_ne_top.2 fun h : f y = ⊤ ↦ by
    rw [h, EReal.top_add_of_ne_bot (hg.bot_lt _).ne'] at hy
    exact lt_irrefl _ hy⟩
  have hg' : (effectiveDomain g).Nonempty :=
    ⟨x₀ - y, lt_top_iff_ne_top.2 fun h : g (x₀ - y) = ⊤ ↦ by
      rw [h, EReal.add_top_of_ne_bot (hf.bot_lt _).ne'] at hy
      exact lt_irrefl _ hy⟩
  have hpf : IsProper f := ⟨hf.bot_lt, hf'⟩
  have hpg : IsProper g := ⟨hg.bot_lt, hg'⟩
  have hp : IsProper (ConvexAnalysis.infimalConvolution f g) :=
    ⟨(hf.infimalConvolution hg hbot htop).bot_lt, x₀, lt_top_iff_ne_top.2 htop⟩
  refine epigraph_injective ?_
  rw [hp.epigraph_recessionFunction, hf.epigraph_infimalConvolution hg,
    (hf.recessionFunction hf').epigraph_infimalConvolution (hg.recessionFunction hg'),
    hpf.epigraph_recessionFunction, hpg.epigraph_recessionFunction,
    hf.isPolyhedralSet_epigraph.recessionCone_add hg.isPolyhedralSet_epigraph
      (nonempty_epigraph hf') (nonempty_epigraph hg')]

end Recession

end ConvexAnalysis
