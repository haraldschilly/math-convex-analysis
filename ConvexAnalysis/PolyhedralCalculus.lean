/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ConjugateCalculus
public import ConvexAnalysis.FiniteSum
public import ConvexAnalysis.PolyhedralQualification

/-!
# Exact calculus with polyhedral terms

Conjugates, and the sum and chain rules for `f + g ∘ A`, `g ∘ A`, `f + g` and finite sums, without
interior points and without lower semicontinuity, under the four qualifications (a)–(d) of
`ConvexAnalysis.PolyhedralQualification`: (a) `g` is polyhedral and `dom g` contains a relative
interior point of `A (dom f)`, (b) `f` and `g` are polyhedral and `dom g` meets `A (dom f)`, (c) `K`
has finite dimension and the relative interiors of `dom g` and `A (dom f)` meet, (d) `f` is
polyhedral, `K` has finite dimension and `A (dom f)` contains a relative interior point of `dom g`.

## Main statements

* **Conjugates with attainment**: `f + g ∘ A`
  (`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun`, and as an infimum
  `ConvexAnalysis.fenchelConjugate_add_comp_eq_iInf_of_isPolyhedralFun`), `g ∘ A`
  (`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_isPolyhedralFun`), `(f + g)* = f* □ g*`
  (`ConvexAnalysis.fenchelConjugate_add_eq_infimalConvolution_of_isPolyhedralFun`), with their other
  forms.
* **Sum and chain rules**: `∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))`
  (`ConvexAnalysis.subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun`), `∂(g ∘ A)`
  (`ConvexAnalysis.subdifferential_comp_continuousLinearMap_of_isPolyhedralFun`),
  `∂(f + g) x = ∂f x + ∂g x` (`ConvexAnalysis.subdifferential_add_of_isPolyhedralFun`,
  `ConvexAnalysis.subdifferential_add_of_intrinsicInterior`), with their other forms, and the
  optimality condition `ConvexAnalysis.isMinOn_add_comp_iff_of_isPolyhedralFun`.
* **Finite sums** in finite dimension, polyhedral and other terms mixed:
  `ConvexAnalysis.exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun_or_mem_intrinsicInterior`
  [R, Theorem 20.1][R] and
  `ConvexAnalysis.subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior`
  [R, Theorem 23.8][R]. If only one term is not polyhedral, the rules for two functions and for
  polyhedral functions give the same in every Hilbert space.
* `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_mem_intrinsicInterior`: a convex function
  has subgradients on the relative interior of its domain, where it is finite.

## Implementation notes

Everything follows from the duality theorems of `ConvexAnalysis.PolyhedralQualification` by the
steps that all qualification conditions share
(`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_exists_dual`,
`ConvexAnalysis.subdifferential_add_comp_eq_of_forall_exists_add` and others in
`ConvexAnalysis.ConjugateCalculus`). [BC] derives its versions with polyhedral terms from
Fact 15.25; there `K` has finite dimension and `f` is proper and lower semicontinuous. For `f + g`
in finite dimension [R, Theorem 20.1][R] and [R, Theorem 23.8][R] have no semicontinuity assumption.
Rockafellar's proof of the first one treats the affine hull of the domain of the nonpolyhedral part;
the proof here differs. For two polyhedral functions the sum rule in infinite dimension is known in
locally convex Hausdorff spaces ([Luan–Yao–Yen, Theorem 4.17][LuanYaoYen2018]); the rule for
`f + g ∘ A` follows from it on `H × K`, with the indicator function of the graph of `A`.
For Mathlib and other projects see `ConvexAnalysis.PolyhedralQualification`.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 16.3, 16.4,
  20.1, 23.4, 23.8 and 23.9.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Theorems 15.27, 16.47 and 27.2, Corollaries 15.28, 16.48,
  16.50 and 16.53.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorems 3.18
  and 3.40.
* [N. N. Luan, J.-C. Yao, N. D. Yen, *On some generalized polyhedral convex
  constructions*][LuanYaoYen2018], Numer. Funct. Anal. Optim. 39 (2018), 537–570.

## Tags

polyhedral function, qualification condition, relative interior, sum rule, chain rule, conjugate of
a sum, infimal convolution, subdifferential
-/

public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

/-! ### The calculus of `f + g ∘ A` -/

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {f : H → EReal} {g : K → EReal}

omit [CompleteSpace H] in
/-- The range of `A` as `A (dom 0)`, for the rules for `g ∘ A`. -/
private theorem image_effectiveDomain_zero (A : H →L[ℝ] K) :
    A '' effectiveDomain (0 : H → EReal) = range A := by
  rw [show effectiveDomain (0 : H → EReal) = univ from
    eq_univ_of_forall fun _ ↦ EReal.zero_lt_top, image_univ]

/-! #### A polyhedral `g` -/

section Polyhedral

variable [CompleteSpace K]

/-- **Conjugate of `f + g ∘ A` with a polyhedral `g`, with attainment**, more general than
[BC, Theorem 15.27 (ii)][BC]: if `dom g` contains a relative interior point of `A (dom f)`, every
`u` has some `w` with `(f + g ∘ A)* u = f* (u - A† w) + g* w`. [BC] assumes that `K` has finite
dimension and that `f` is proper and lower semicontinuous. -/
theorem exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun (hf : ConvexFun f)
    (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty)
    (u : H) : ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨z, hz, hri⟩ := id h
  exact exists_fenchelConjugate_add_comp_eq_add_of_exists_dual A
    (image_nonempty.1 ⟨z, algebraicRelativeInterior_subset hri⟩) ⟨z, hz⟩
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun (hf.add_inner (-u)) hg A
      (by rwa [effectiveDomain_add_inner]))

/-- **Conjugate of `f + g ∘ A` with a polyhedral `g`**, more general than
[BC, Theorem 15.27 (ii)][BC]:
`(f + g ∘ A)* u = ⨅ w, f* (u - A† w) + g* w`, and the infimum is attained
(`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun`). -/
theorem fenchelConjugate_add_comp_eq_iInf_of_isPolyhedralFun
    (hf : ConvexFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty)
    (u : H) : fenchelConjugate (f + g ∘ A) u =
      ⨅ w, fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨_, hz, x₀, hx₀, rfl⟩ :=
    h.mono (inter_subset_inter_right _ algebraicRelativeInterior_subset)
  exact fenchelConjugate_add_comp_eq_iInf_of_exists_add A ⟨x₀, hx₀⟩ ⟨x₀, hz⟩
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun hf hg A h u)

/-- **Sum rule with a linear map and a polyhedral `g`**, more general than
[BC, Theorem 16.47 (ii)][BC]: if `dom g` contains a relative interior point of `A (dom f)`, then
`∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x`. [BC] assumes that `K` has finite dimension
and that `f` is proper and lower semicontinuous. -/
theorem subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun (hf : ConvexFun f)
    (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty)
    (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) :=
  subdifferential_add_comp_eq_of_forall_exists_add A
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun hf hg A h) x

/-- **Primal optimality condition with a polyhedral `g`**, more general than
[BC, Theorem 27.2 (b)][BC]: if `dom g` contains a relative interior point of `A (dom f)`, then `x`
minimizes `f + g ∘ A` (with a value greater than `⊥`) iff `-A† w ∈ ∂f x` for some `w ∈ ∂g (A x)`.
[BC] assumes that `K` has finite dimension and that `f` is proper and lower semicontinuous. -/
theorem isMinOn_add_comp_iff_of_isPolyhedralFun (hf : ConvexFun f) (hg : IsPolyhedralFun g)
    (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty) {x : H}
    (hx : ⊥ < f x + g (A x)) :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  obtain ⟨_, hz, hri⟩ := id h
  obtain ⟨x₀, hx₀, rfl⟩ := algebraicRelativeInterior_subset hri
  exact isMinOn_add_comp_iff_of_subdifferential_eq A hx₀ hz hx
    (subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun hf hg A h x)

omit [CompleteSpace H] [CompleteSpace K] in
/-- The qualification for `f = 0`: every point of the range of `A` is a relative interior point. -/
private theorem nonempty_inter_algebraicRelativeInterior_zero (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ range A).Nonempty) : (effectiveDomain g ∩
      algebraicRelativeInterior (A '' effectiveDomain (0 : H → EReal))).Nonempty := by
  have e : algebraicRelativeInterior (range A) = range A :=
    algebraicRelativeInterior_submodule (LinearMap.range (A : H →ₗ[ℝ] K))
  rwa [image_effectiveDomain_zero, e]

/-- **Conjugate of a composition with a polyhedral `g`, with attainment**, more general than
[BC, Corollary 15.28 (ii)][BC]: if `dom g` meets the range of `A` and `u` lies in the range of `A†`,
some `w` with `A† w = u` has `g* w = (g ∘ A)* u`. [BC] assumes that `K` has finite dimension. -/
theorem exists_fenchelConjugate_comp_eq_of_isPolyhedralFun (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ range A).Nonempty) {u : H} (hu : u ∈ range (A†)) :
    ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u :=
  exists_fenchelConjugate_comp_eq_of_exists_add A (h.mono inter_subset_left) hu
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun convexFun_zero hg A
      (nonempty_inter_algebraicRelativeInterior_zero A h) u)

/-- **Conjugate of a composition with a polyhedral `g`**, more general than
[BC, Corollary 15.28 (ii)][BC]: `(g ∘ A)* u = ⨅ {g* w | A† w = u}` if `dom g` meets the range of
`A`. The infimum is attained for `u ∈ range A†`
(`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_isPolyhedralFun`) and `⊤` otherwise. [BC]
assumes that `K` has finite dimension. -/
theorem fenchelConjugate_comp_eq_iInf_of_isPolyhedralFun (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ range A).Nonempty) (u : H) :
    fenchelConjugate (g ∘ A) u = ⨅ (w : K) (_ : (A†) w = u), fenchelConjugate g w :=
  fenchelConjugate_comp_eq_iInf_of_exists_add A (h.mono inter_subset_left)
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun convexFun_zero hg A
      (nonempty_inter_algebraicRelativeInterior_zero A h) u)

/-- **Chain rule with a polyhedral `g`**, more general than [BC, Corollary 16.53 (ii)][BC]:
`∂(g ∘ A) x = A† (∂g (A x))` for every `x` if `dom g` meets the range of `A`. [BC] assumes that `K`
has finite dimension; on `ℝⁿ` this is the polyhedral case of [R, Theorem 23.9][R]. -/
theorem subdifferential_comp_continuousLinearMap_of_isPolyhedralFun (hg : IsPolyhedralFun g)
    (A : H →L[ℝ] K) (h : (effectiveDomain g ∩ range A).Nonempty) (x : H) :
    subdifferential (g ∘ A) x = (A†) '' subdifferential g (A x) := by
  have h := subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun convexFun_zero hg A
    (nonempty_inter_algebraicRelativeInterior_zero A h) x
  rwa [zero_add, subdifferential_zero, Set.singleton_zero, zero_add] at h

/-! #### Polyhedral `f` and `g` -/

/-- **Conjugate of `f + g ∘ A` for two polyhedral functions, with attainment**, more general than
[BC, Theorem 15.27 (iii)][BC]: if `A (dom f)` meets `dom g`, every `u` has some `w` with
`(f + g ∘ A)* u = f* (u - A† w) + g* w`. [BC] assumes that `H` and `K` have finite dimension. -/
theorem exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_of_isPolyhedralFun
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w :=
  exists_fenchelConjugate_add_comp_eq_add_of_exists_dual A
    (image_nonempty.1 (h.mono inter_subset_right)) (h.mono inter_subset_left)
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun
      (hf.add_inner (-u)) hg A
      (by rwa [effectiveDomain_add_inner]))

/-- **Conjugate of `f + g ∘ A` for two polyhedral functions**, more general than
[BC, Theorem 15.27 (iii)][BC]:
`(f + g ∘ A)* u = ⨅ w, f* (u - A† w) + g* w`, and the infimum is attained
(`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_of_isPolyhedralFun`). -/
theorem fenchelConjugate_add_comp_eq_iInf_of_isPolyhedralFun_of_isPolyhedralFun
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) (u : H) :
    fenchelConjugate (f + g ∘ A) u =
      ⨅ w, fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨_, hz, x₀, hx₀, rfl⟩ := id h
  exact fenchelConjugate_add_comp_eq_iInf_of_exists_add A ⟨x₀, hx₀⟩ ⟨x₀, hz⟩
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_of_isPolyhedralFun hf hg A h u)

/-- **Sum rule with a linear map for two polyhedral functions**, more general than
[BC, Theorem 16.47 (iii)][BC]: if `A (dom f)` meets `dom g`, then
`∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x`. [BC] assumes that `H` and `K` have finite
dimension. -/
theorem subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun_of_isPolyhedralFun
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) :=
  subdifferential_add_comp_eq_of_forall_exists_add A
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_of_isPolyhedralFun hf hg A h) x

/-- **Primal optimality condition for two polyhedral functions**, more general than
[BC, Theorem 27.2 (c)][BC]: if `A (dom f)` meets `dom g`, then `x` minimizes `f + g ∘ A` iff
`-A† w ∈ ∂f x` for some `w ∈ ∂g (A x)`. [BC] assumes that `H` and `K` have finite dimension. -/
theorem isMinOn_add_comp_iff_of_isPolyhedralFun_of_isPolyhedralFun (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) {x : H} :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  obtain ⟨_, hz, x₀, hx₀, rfl⟩ := id h
  exact isMinOn_add_comp_iff_of_subdifferential_eq A hx₀ hz
    (EReal.bot_lt_add_iff.2 ⟨hf.bot_lt x, hg.bot_lt _⟩)
    (subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun_of_isPolyhedralFun hf hg A h x)

end Polyhedral

/-! #### Relative interiors, `K` of finite dimension -/

section IntrinsicInterior

variable [FiniteDimensional ℝ K]

/-- **Conjugate of `f + g ∘ A` with relative interiors, with attainment**, variant of
[BC, Theorem 15.27][BC]: if the relative interiors of `dom g` and `A (dom f)` meet and `K` has
finite dimension, every `u` has some `w` with `(f + g ∘ A)* u = f* (u - A† w) + g* w`, without lower
semicontinuity. -/
theorem exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior (hf : ConvexFun f)
    (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨z, hz, hri⟩ := id h
  exact exists_fenchelConjugate_add_comp_eq_add_of_exists_dual A
    (image_nonempty.1 ⟨z, intrinsicInterior_subset hri⟩) ⟨z, intrinsicInterior_subset hz⟩
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior (hf.add_inner (-u)) hg A
      (by rwa [effectiveDomain_add_inner]))

/-- **Conjugate of `f + g ∘ A` with relative interiors**, variant of
[BC, Theorem 15.27][BC]:
`(f + g ∘ A)* u = ⨅ w, f* (u - A† w) + g* w`, and the infimum is attained
(`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior`). -/
theorem fenchelConjugate_add_comp_eq_iInf_of_intrinsicInterior
    (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) (u : H) :
    fenchelConjugate (f + g ∘ A) u =
      ⨅ w, fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨_, hz, x₀, hx₀, rfl⟩ :=
    h.mono (inter_subset_inter intrinsicInterior_subset intrinsicInterior_subset)
  exact fenchelConjugate_add_comp_eq_iInf_of_exists_add A ⟨x₀, hx₀⟩ ⟨x₀, hz⟩
    (exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior hf hg A h u)

/-- **Sum rule with a linear map and relative interiors**, variant of [BC, Theorem 16.47][BC]: if
the relative interiors of `dom g` and `A (dom f)` meet and `K` has finite dimension, then
`∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x`, without lower semicontinuity. -/
theorem subdifferential_add_comp_continuousLinearMap_of_intrinsicInterior (hf : ConvexFun f)
    (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) :=
  subdifferential_add_comp_eq_of_forall_exists_add A
    (exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior hf hg A h) x

/-- **Primal optimality condition with relative interiors**, variant of [BC, Theorem 27.2][BC]: if
the relative interiors of `dom g` and `A (dom f)` meet and `K` has finite dimension, then `x`
minimizes `f + g ∘ A` (with a value greater than `⊥`) iff `-A† w ∈ ∂f x` for some `w ∈ ∂g (A x)`,
without lower semicontinuity. -/
theorem isMinOn_add_comp_iff_of_intrinsicInterior (hf : ConvexFun f) (hg : ConvexFun g)
    (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) {x : H}
    (hx : ⊥ < f x + g (A x)) :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  obtain ⟨_, hz, hri⟩ := id h
  obtain ⟨x₀, hx₀, rfl⟩ := intrinsicInterior_subset hri
  exact isMinOn_add_comp_iff_of_subdifferential_eq A hx₀ (intrinsicInterior_subset hz) hx
    (subdifferential_add_comp_continuousLinearMap_of_intrinsicInterior hf hg A h x)

omit [CompleteSpace H] in
/-- The qualification for `f = 0`: every point of the range of `A` is a relative interior point. -/
private theorem nonempty_inter_intrinsicInterior_zero (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ range A).Nonempty) :
    (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain (0 : H → EReal))).Nonempty := by
  have e : intrinsicInterior ℝ (range A) = range A := by
    have hV := (LinearMap.range (A : H →ₗ[ℝ] K)).convex
    exact (Convex.algebraicRelativeInterior_eq_intrinsicInterior hV).symm.trans
      (algebraicRelativeInterior_submodule _)
  rwa [image_effectiveDomain_zero, e]

/-- **Conjugate of a composition with relative interiors, with attainment**, more general than the
part of [R, Theorem 16.3][R] on `(g ∘ A)*`: for a convex `g` on a finite-dimensional space, if the
range of `A` meets the relative interior of `dom g` and `u` lies in the range of `A†`, some `w` with
`A† w = u` has `g* w = (g ∘ A)* u`. -/
theorem exists_fenchelConjugate_comp_eq_of_intrinsicInterior (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ range A).Nonempty) {u : H}
    (hu : u ∈ range (A†)) :
    ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u :=
  exists_fenchelConjugate_comp_eq_of_exists_add A
    ((h.mono inter_subset_left).mono intrinsicInterior_subset) hu
    (exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior convexFun_zero hg A
      (nonempty_inter_intrinsicInterior_zero A h) u)

/-- **Conjugate of a composition with relative interiors**, more general than the part of
[R, Theorem 16.3][R] on `(g ∘ A)*`: `(g ∘ A)* u = ⨅ {g* w | A† w = u}` for a convex `g` on a
finite-dimensional space, if the range of `A` meets the relative interior of `dom g`. The infimum is
attained for `u ∈ range A†` (`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_intrinsicInterior`)
and `⊤` otherwise. In [R] the space `H` has finite dimension as well. -/
theorem fenchelConjugate_comp_eq_iInf_of_intrinsicInterior (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ range A).Nonempty) (u : H) :
    fenchelConjugate (g ∘ A) u = ⨅ (w : K) (_ : (A†) w = u), fenchelConjugate g w :=
  fenchelConjugate_comp_eq_iInf_of_exists_add A
    ((h.mono inter_subset_left).mono intrinsicInterior_subset)
    (exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior convexFun_zero hg A
      (nonempty_inter_intrinsicInterior_zero A h) u)

/-- **Chain rule with relative interiors**, more general than [R, Theorem 23.9][R]: for a convex `g`
on a finite-dimensional space, `∂(g ∘ A) x = A† (∂g (A x))` for every `x` if the range of `A` meets
the relative interior of `dom g`. In [R] the space `H` has finite dimension as well and `g` is
proper; the polyhedral case is
`ConvexAnalysis.subdifferential_comp_continuousLinearMap_of_isPolyhedralFun`. -/
theorem subdifferential_comp_continuousLinearMap_of_intrinsicInterior (hg : ConvexFun g)
    (A : H →L[ℝ] K) (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ range A).Nonempty) (x : H) :
    subdifferential (g ∘ A) x = (A†) '' subdifferential g (A x) := by
  have h := subdifferential_add_comp_continuousLinearMap_of_intrinsicInterior convexFun_zero hg A
    (nonempty_inter_intrinsicInterior_zero A h) x
  rwa [zero_add, subdifferential_zero, Set.singleton_zero, zero_add] at h

/-! #### A polyhedral `f`, `K` of finite dimension -/

/-- **Conjugate of `f + g ∘ A` with a polyhedral `f`, with attainment**: for a convex `g` on a
finite-dimensional space, if `A (dom f)` contains a relative interior point of `dom g`, every `u`
has some `w` with `(f + g ∘ A)* u = f* (u - A† w) + g* w`. -/
theorem exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_left
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ A '' effectiveDomain f).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w :=
  exists_fenchelConjugate_add_comp_eq_add_of_exists_dual A
    (image_nonempty.1 (h.mono inter_subset_right))
    ((h.mono inter_subset_left).mono intrinsicInterior_subset)
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_left (hf.add_inner (-u))
      hg A (by rwa [effectiveDomain_add_inner]))

/-- **Conjugate of `f + g ∘ A` with a polyhedral `f`**, in the case of
`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_left`:
`(f + g ∘ A)* u = ⨅ w, f* (u - A† w) + g* w`, and the infimum is attained
(`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_left`). -/
theorem fenchelConjugate_add_comp_eq_iInf_of_isPolyhedralFun_left
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ A '' effectiveDomain f).Nonempty) (u : H) :
    fenchelConjugate (f + g ∘ A) u =
      ⨅ w, fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨_, hz, x₀, hx₀, rfl⟩ :=
    h.mono (inter_subset_inter_left _ intrinsicInterior_subset)
  exact fenchelConjugate_add_comp_eq_iInf_of_exists_add A ⟨x₀, hx₀⟩ ⟨x₀, hz⟩
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_left hf hg A h u)

/-- **Sum rule with a linear map and a polyhedral `f`**: for a convex `g` on a finite-dimensional
space, if `A (dom f)` contains a relative interior point of `dom g`, then
`∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x`. -/
theorem subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun_left
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ A '' effectiveDomain f).Nonempty) (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) :=
  subdifferential_add_comp_eq_of_forall_exists_add A
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_left hf hg A h) x

/-- **Primal optimality condition with a polyhedral `f`**: for a convex `g` on a finite-dimensional
space, if `A (dom f)` contains a relative interior point of `dom g`, then `x` minimizes `f + g ∘ A`
(with `g (A x) > ⊥`) iff `-A† w ∈ ∂f x` for some `w ∈ ∂g (A x)`. -/
theorem isMinOn_add_comp_iff_of_isPolyhedralFun_left (hf : IsPolyhedralFun f) (hg : ConvexFun g)
    (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ A '' effectiveDomain f).Nonempty) {x : H}
    (hx : ⊥ < g (A x)) :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  obtain ⟨_, hz, x₀, hx₀, rfl⟩ := id h
  exact isMinOn_add_comp_iff_of_subdifferential_eq A hx₀ (intrinsicInterior_subset hz)
    (EReal.bot_lt_add_iff.2 ⟨hf.bot_lt x, hx⟩)
    (subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun_left hf hg A h x)

end IntrinsicInterior

end Calculus

/-! ### Sums of two functions -/

section Sum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}

/-- The formula for the conjugate of `f + g ∘ id` as one for the conjugate of a sum. -/
private theorem exists_fenchelConjugate_add_eq_add_of_id [CompleteSpace H] {u : H}
    (h : ∃ w, fenchelConjugate (f + g ∘ ContinuousLinearMap.id ℝ H) u =
      fenchelConjugate f (u - ((ContinuousLinearMap.id ℝ H)†) w) + fenchelConjugate g w) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨u - w, ?_⟩
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_id', Function.comp_id, sub_sub_cancel] using hw

/-- **Conjugate of a sum with a polyhedral term, with attainment**, more general than the case
`m = 2` of [R, Theorem 20.1][R]: for a convex `f` and a polyhedral `g` on a real Hilbert space, if
`dom g` contains a relative interior point of `dom f`, every `u` has some `w` with
`(f + g)* u = f* w + g* (u - w)`. In [R] the space is `ℝⁿ` and `f` is proper. -/
theorem exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun [CompleteSpace H] (hf : ConvexFun f)
    (hg : IsPolyhedralFun g)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ effectiveDomain g).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) :=
  exists_fenchelConjugate_add_eq_add_of_id
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun hf hg _
      (by simpa [inter_comm] using h) u)

/-- **Conjugate of a sum with a polyhedral term**, more general than the case `m = 2` of
[R, Theorem 20.1][R]: `(f + g)* = f* □ g*` for a convex `f` and a polyhedral `g` if `dom g` contains
a relative interior point of `dom f`; the infimal convolution is attained
(`ConvexAnalysis.exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun`). -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_isPolyhedralFun [CompleteSpace H]
    (hf : ConvexFun f) (hg : IsPolyhedralFun g)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ effectiveDomain g).Nonempty) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) :=
  fenchelConjugate_add_eq_infimalConvolution_of_forall_exists_add
    ((h.mono inter_subset_left).mono algebraicRelativeInterior_subset) (h.mono inter_subset_right)
    (exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun hf hg h)

/-- **Sum rule with a polyhedral term**, more general than the case of two functions in
[R, Theorem 23.8][R]: for a convex `f` and a polyhedral `g` on a real Hilbert space, if `dom g`
contains a relative interior point of `dom f`, then `∂(f + g) x = ∂f x + ∂g x` for every `x`. No
point of `dom f` has to be interior to `dom g`. In [R] the space is `ℝⁿ` and `f` is proper. -/
theorem subdifferential_add_of_isPolyhedralFun [CompleteSpace H] (hf : ConvexFun f)
    (hg : IsPolyhedralFun g)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ effectiveDomain g).Nonempty) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  have h' := subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun hf hg
    (ContinuousLinearMap.id ℝ H) (by simpa [inter_comm] using h) x
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', Function.comp_id,
    Set.image_id, id_eq] using h'

/-- **Conjugate of a sum of two polyhedral functions, with attainment**, more general than the case
of two polyhedral functions in [R, Theorem 20.1][R]: if `dom f` meets `dom g`, every `u` has some
`w` with `(f + g)* u = f* w + g* (u - w)`, on every real Hilbert space. -/
theorem exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun_of_isPolyhedralFun [CompleteSpace H]
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : (effectiveDomain f ∩ effectiveDomain g).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) :=
  exists_fenchelConjugate_add_eq_add_of_id
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_of_isPolyhedralFun hf hg _
      (by simpa [inter_comm] using h) u)

/-- **Conjugate of a sum of two polyhedral functions**, more general than the case of two polyhedral
functions in [R, Theorem 20.1][R]: `(f + g)* = f* □ g*` if `dom f` meets `dom g`, on every real
Hilbert space; the infimal convolution is attained. -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_isPolyhedralFun_of_isPolyhedralFun
    [CompleteSpace H] (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : (effectiveDomain f ∩ effectiveDomain g).Nonempty) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) :=
  fenchelConjugate_add_eq_infimalConvolution_of_forall_exists_add (h.mono inter_subset_left)
    (h.mono inter_subset_right)
    (exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun_of_isPolyhedralFun hf hg h)

/-- **Sum rule for two polyhedral functions**, more general than the case of two polyhedral
functions in [R, Theorem 23.8][R]: `∂(f + g) x = ∂f x + ∂g x` for every `x` if `dom f` meets
`dom g`, on every real Hilbert space. -/
theorem subdifferential_add_of_isPolyhedralFun_of_isPolyhedralFun [CompleteSpace H]
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : (effectiveDomain f ∩ effectiveDomain g).Nonempty) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  have h' := subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun_of_isPolyhedralFun hf
    hg (ContinuousLinearMap.id ℝ H) (by simpa [inter_comm] using h) x
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', Function.comp_id,
    Set.image_id, id_eq] using h'

/-- **Conjugate of a sum with relative interiors, with attainment**, the case `m = 2` of
[R, Theorem 16.4][R]: for convex `f` and `g` on a finite-dimensional space whose domains have a
common relative interior point, every `u` has some `w` with `(f + g)* u = f* w + g* (u - w)`. No
lower semicontinuity is needed, and unlike in [R] the functions may take the value `⊥`. -/
theorem exists_fenchelConjugate_add_eq_add_of_intrinsicInterior [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hg : ConvexFun g) (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) :=
  exists_fenchelConjugate_add_eq_add_of_id
    (exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior hf hg _
      (by simpa [inter_comm] using h) u)

/-- **Conjugate of a sum with relative interiors**, the case `m = 2` of [R, Theorem 16.4][R]:
`(f + g)* = f* □ g*` for convex `f` and `g` on a finite-dimensional space whose domains have a
common relative interior point; the infimal convolution is attained. No lower semicontinuity is
needed. -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_intrinsicInterior [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hg : ConvexFun g) (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) :=
  fenchelConjugate_add_eq_infimalConvolution_of_forall_exists_add
    ((h.mono inter_subset_left).mono intrinsicInterior_subset)
    ((h.mono inter_subset_right).mono intrinsicInterior_subset)
    (exists_fenchelConjugate_add_eq_add_of_intrinsicInterior hf hg h)

/-- **Sum rule in finite dimension**, more general than [BC, Corollary 16.48 (iv)][BC]: for convex
`f` and `g` on a finite-dimensional space whose domains have a common relative interior point,
`∂(f + g) x = ∂f x + ∂g x` for every `x` (the case of two functions in [R, Theorem 23.8][R]). [BC]
assumes that `f` and `g` are proper and lower semicontinuous. -/
theorem subdifferential_add_of_intrinsicInterior [FiniteDimensional ℝ H] (hf : ConvexFun f)
    (hg : ConvexFun g) (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  have h' := subdifferential_add_comp_continuousLinearMap_of_intrinsicInterior hf hg
    (ContinuousLinearMap.id ℝ H) (by simpa [inter_comm] using h) x
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', Function.comp_id,
    Set.image_id, id_eq] using h'

/-- **Subgradients on the relative interior of the domain** [Beck, Theorem 3.18][Beck], part of
[R, Theorem 23.4][R]: in finite dimension a convex `f` with `f x > ⊥` has a subgradient at every
relative interior point `x` of `dom f`; no lower semicontinuity is needed. -/
theorem ConvexFun.nonempty_subdifferential_of_mem_intrinsicInterior [FiniteDimensional ℝ H]
    {x : H} (hf : ConvexFun f) (hx : x ∈ intrinsicInterior ℝ (effectiveDomain f))
    (hbot : ⊥ < f x) : (subdifferential f x).Nonempty := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
    ⟨_, (EReal.coe_toReal (intrinsicInterior_subset hx).ne hbot.ne').symm⟩
  -- a multiplier for the equation `y = x`
  obtain ⟨φ, h⟩ := exists_linearMap_of_le_of_mem_algebraicRelativeInterior_image hf LinearMap.id
    (b := x) (p := r) (by simpa using
      Convex.intrinsicInterior_subset_algebraicRelativeInterior hf.convex_effectiveDomain hx)
    fun y hy ↦ by rw [show y = x from hy, hr]
  set v := (InnerProductSpace.toDual ℝ H).symm (LinearMap.toContinuousLinearMap φ)
  have hv : ∀ y, φ y = ⟪v, y⟫_ℝ := fun y ↦ by simp [v]
  refine ⟨-v, (hasSubgradientAt_iff_of_eq_coe hr).2 fun y ↦ ?_⟩
  have h1 := h y
  rw [LinearMap.id_apply, hv, real_inner_comm] at h1
  induction hy : f y with
  | bot => simp [hy] at h1
  | top => exact le_top
  | coe s =>
    rw [hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [EReal.coe_le_coe_iff, inner_neg_right]
    linarith

end Sum

/-! ### Finite sums -/

section FiniteSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} {s : Finset ι}
  {f : ι → H → EReal}

/-- From the conjugate of `f i + ∑ j ∈ t, f j` for `i ∉ t` to the conjugate of a finite sum. -/
private theorem exists_fenchelConjugate_sum_eq_sum_of_add (hs : s.Nonempty)
    (hadd : ∀ t ⊆ s, t.Nonempty → ∀ i ∈ s, i ∉ t → ∀ u, ∃ w,
      fenchelConjugate (f i + ∑ j ∈ t, f j) u =
        fenchelConjugate (f i) w + fenchelConjugate (∑ j ∈ t, f j) (u - w)) (u : H) :
    ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i) := by
  classical
  suffices h : ∀ t : Finset ι, t.Nonempty → t ⊆ s → ∀ u, ∃ v : ι → H, ∑ i ∈ t, v i = u ∧
      fenchelConjugate (∑ i ∈ t, f i) u = ∑ i ∈ t, fenchelConjugate (f i) (v i) from
    h s hs Subset.rfl u
  intro t ht
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i => exact fun _ u ↦ ⟨fun _ ↦ u, by simp⟩
  | cons i t hi ht ih =>
    intro hts u
    rw [Finset.cons_eq_insert, Finset.insert_subset_iff] at hts
    obtain ⟨w, hw⟩ := hadd t hts.2 ht i hts.1 hi u
    obtain ⟨v, hv, hv'⟩ := ih hts.2 (u - w)
    have hne : ∀ j ∈ t, Function.update v i w j = v j := fun j hj ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    refine ⟨Function.update v i w, ?_, ?_⟩
    · rw [Finset.sum_cons, Function.update_self, Finset.sum_congr rfl hne, hv, add_sub_cancel]
    · rw [Finset.sum_cons, Finset.sum_cons, Function.update_self, hw, hv']
      exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [hne j hj])

/-- **From the conjugate of a finite sum to its subdifferential**: if every `u` is a sum
`∑ i ∈ s, v i` with `(∑ i ∈ s, f i)* u = ∑ i ∈ s, (f i)* (v i)`, then
`∂(∑ i ∈ s, f i) x = ∑ i ∈ s, ∂(f i) x`: at a subgradient the Fenchel–Young inequalities of the
`f i` hold with equality. No convexity is needed. -/
theorem subdifferential_sum_eq_of_forall_exists_sum
    (h : ∀ u, ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i)) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x := by
  refine Subset.antisymm (fun u hu ↦ ?_) (subset_subdifferential_sum s f x)
  obtain ⟨v, rfl, hv⟩ := h u
  have hsum := hasSubgradientAt_iff_add_fenchelConjugate_eq.1 hu
  rw [hv, Finset.sum_apply, ← Finset.sum_add_distrib] at hsum
  -- all terms are real
  have hbot : ∀ i ∈ s, ⊥ < f i x + fenchelConjugate (f i) (v i) :=
    WithBot.bot_lt_sum_iff.1 (hsum ▸ EReal.bot_lt_coe _)
  have htop : ∀ i ∈ s, f i x + fenchelConjugate (f i) (v i) ≠ ⊤ := fun i hi ht ↦ by
    classical
    rw [← Finset.add_sum_erase s _ hi, ht, EReal.top_add_of_ne_bot] at hsum
    · exact EReal.coe_ne_top _ hsum.symm
    · exact (WithBot.bot_lt_sum_iff.2 fun j hj ↦ hbot j (Finset.mem_of_mem_erase hj)).ne'
  have hreal : ∀ i ∈ s, f i x + fenchelConjugate (f i) (v i) =
      ((f i x + fenchelConjugate (f i) (v i)).toReal : EReal) := fun i hi ↦
    (EReal.coe_toReal (htop i hi) (hbot i hi).ne').symm
  have hle : ∀ i ∈ s, ⟪x, v i⟫_ℝ ≤ (f i x + fenchelConjugate (f i) (v i)).toReal := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := EReal.bot_lt_add_iff.1 (hbot i hi)
    have hx : f i x < ⊤ := lt_top_iff_ne_top.2 fun ht ↦
      htop i hi (by rw [ht, EReal.top_add_of_ne_bot h2.ne'])
    have h3 := inner_le_add_fenchelConjugate h1 ⟨x, hx⟩ (v i)
    rwa [hreal i hi, EReal.coe_le_coe_iff] at h3
  rw [Finset.sum_congr rfl hreal, ← EReal.coe_finsetSum, EReal.coe_eq_coe_iff, inner_sum] at hsum
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum.symm
  refine Set.finsetSum_mem_finsetSum _ _ _ fun i hi ↦ ?_
  exact hasSubgradientAt_iff_add_fenchelConjugate_eq.2 ((hreal i hi).trans (by rw [heq i hi]))

/-- **Conjugate of a finite sum of polyhedral functions, with attainment**, the case `k = m` of
[R, Theorem 20.1][R] on a real Hilbert space: if the domains of the polyhedral functions `f i` have
a common point, every `u` is a sum `∑ v i` with `(∑ f i)* u = ∑ (f i)* (v i)`. -/
theorem exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun [CompleteSpace H] (hs : s.Nonempty)
    (hf : ∀ i ∈ s, IsPolyhedralFun (f i)) {x₀ : H} (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i))
    (u : H) : ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i) :=
  exists_fenchelConjugate_sum_eq_sum_of_add hs (fun _ ht _ i hi _ ↦
    exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun_of_isPolyhedralFun (hf i hi)
      (IsPolyhedralFun.sum' fun j hj ↦ hf j (ht hj))
      ⟨x₀, hx₀ i hi, iInter_effectiveDomain_subset_effectiveDomain_sum
        (mem_iInter₂.2 fun j hj ↦ hx₀ j (ht hj))⟩) u

/-- **Sum rule for finitely many polyhedral functions**, the polyhedral case of
[R, Theorem 23.8][R] on a real Hilbert space: `∂(∑ f i) x = ∑ ∂(f i) x` for every `x` if the domains
of the polyhedral functions `f i` have a common point. -/
theorem subdifferential_sum_of_isPolyhedralFun [CompleteSpace H]
    (hf : ∀ i ∈ s, IsPolyhedralFun (f i)) {x₀ : H} (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i))
    (x : H) : subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty, Finset.sum_empty, subdifferential_zero, Set.singleton_zero]
  exact subdifferential_sum_eq_of_forall_exists_sum
    (exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun hs hf hx₀) x

variable [FiniteDimensional ℝ H]

/-- A common relative interior point of the domains is one of the domain of the sum. -/
private theorem mem_intrinsicInterior_effectiveDomain_sum (hf : ∀ i ∈ s, ConvexFun (f i))
    (hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x) {x₀ : H}
    (hx₀ : ∀ i ∈ s, x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i))) :
    x₀ ∈ intrinsicInterior ℝ (effectiveDomain (∑ i ∈ s, f i)) := by
  have e : effectiveDomain (∑ i ∈ s, f i) = ⋂ i : s, effectiveDomain (f i) := by
    rw [effectiveDomain_sum hbot, iInter_subtype]
  have hx : x₀ ∈ ⋂ i : s, intrinsicInterior ℝ (effectiveDomain (f i)) :=
    mem_iInter.2 fun i ↦ hx₀ i i.2
  rwa [e, intrinsicInterior_iInter (fun i : s ↦ (hf i i.2).convex_effectiveDomain) ⟨x₀, hx⟩]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
/-- A sum over `s` of terms chosen by cases, split into the two cases. -/
private theorem sum_ite_eq_filter_not_add_filter {M : Type*} [AddCommMonoid M] (s : Finset ι)
    (p : ι → Prop) [DecidablePred p] (φ : ι → H → M) {v v' : ι → H} :
    ∑ i ∈ s, φ i (if p i then v' i else v i) =
      ∑ i ∈ s with ¬ p i, φ i (v i) + ∑ i ∈ s with p i, φ i (v' i) := by
  rw [← Finset.sum_filter_add_sum_filter_not s p, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_filter.1 hi).2]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_filter.1 hi).2]

/-- The conjugate of a finite sum for functions that never take the value `⊥`; the polyhedral and
the other terms are summed separately. -/
private theorem exists_fenchelConjugate_sum_eq_sum_of_bot_lt (hs : s.Nonempty)
    (hf : ∀ i ∈ s, ConvexFun (f i)) (hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x) {x₀ : H}
    (hx₀ : ∀ i ∈ s, IsPolyhedralFun (f i) ∧ x₀ ∈ effectiveDomain (f i) ∨
      x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i))) (u : H) :
    ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i) := by
  classical
  set P := s.filter fun i ↦ IsPolyhedralFun (f i)
  set N := s.filter fun i ↦ ¬ IsPolyhedralFun (f i)
  have hP : ∀ i ∈ P, i ∈ s ∧ IsPolyhedralFun (f i) := fun i hi ↦ Finset.mem_filter.1 hi
  have hN : ∀ i ∈ N, i ∈ s ∧ ¬ IsPolyhedralFun (f i) := fun i hi ↦ Finset.mem_filter.1 hi
  have hx₀P : ∀ i ∈ P, x₀ ∈ effectiveDomain (f i) := fun i hi ↦
    (hx₀ i (hP i hi).1).elim And.right fun h ↦ intrinsicInterior_subset h
  have hx₀N : ∀ i ∈ N, x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i)) := fun i hi ↦
    (hx₀ i (hN i hi).1).elim (fun h ↦ absurd h.1 (hN i hi).2) id
  have hPsum := fun hne u ↦ exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun (s := P) hne
    (fun i hi ↦ (hP i hi).2) hx₀P u
  have hNsum := fun hne u ↦ exists_fenchelConjugate_sum_eq_sum_of_add (s := N) (f := f) hne
    (fun t ht _ i hi _ ↦ exists_fenchelConjugate_add_eq_add_of_intrinsicInterior
      (hf i (hN i hi).1)
      (ConvexFun.sum (fun j hj ↦ hf j (hN j (ht hj)).1) fun j hj ↦ hbot j (hN j (ht hj)).1)
      ⟨x₀, hx₀N i hi, mem_intrinsicInterior_effectiveDomain_sum
        (fun j hj ↦ hf j (hN j (ht hj)).1) (fun j hj ↦ hbot j (hN j (ht hj)).1)
        fun j hj ↦ hx₀N j (ht hj)⟩) u
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · have : N = s := Finset.filter_true_of_mem fun i hi h ↦
      Finset.notMem_empty i (hPe ▸ Finset.mem_filter.2 ⟨hi, h⟩)
    exact this ▸ hNsum (this ▸ hs) u
  rcases N.eq_empty_or_nonempty with hNe | hNne
  · have : P = s := Finset.filter_true_of_mem fun i hi ↦ by
      by_contra h
      exact Finset.notMem_empty i (hNe ▸ Finset.mem_filter.2 ⟨hi, h⟩)
    exact this ▸ hPsum (this ▸ hs) u
  -- one polyhedral function and one with a relative interior point
  have hsplit : ∑ i ∈ s, f i = ∑ i ∈ N, f i + ∑ i ∈ P, f i := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not s _ f).symm
  have hNc : ConvexFun (∑ i ∈ N, f i) :=
    ConvexFun.sum (fun i hi ↦ hf i (hN i hi).1) fun i hi ↦ hbot i (hN i hi).1
  obtain ⟨w, hw⟩ := exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun (g := ∑ i ∈ P, f i) hNc
    (IsPolyhedralFun.sum' fun i hi ↦ (hP i hi).2)
    ⟨x₀, Convex.intrinsicInterior_subset_algebraicRelativeInterior hNc.convex_effectiveDomain
      (mem_intrinsicInterior_effectiveDomain_sum (fun i hi ↦ hf i (hN i hi).1)
        (fun i hi ↦ hbot i (hN i hi).1) hx₀N),
      iInter_effectiveDomain_subset_effectiveDomain_sum (mem_iInter₂.2 hx₀P)⟩ u
  obtain ⟨v, hv, hv'⟩ := hNsum hNne w
  obtain ⟨v', hv1, hv1'⟩ := hPsum hPne (u - w)
  refine ⟨fun i ↦ if IsPolyhedralFun (f i) then v' i else v i, ?_, ?_⟩
  · rw [sum_ite_eq_filter_not_add_filter s _ (fun _ y ↦ y), hv, hv1, add_sub_cancel]
  · rw [sum_ite_eq_filter_not_add_filter s _ (fun i y ↦ fenchelConjugate (f i) y), hsplit, hw, hv',
      hv1']

/-- **Conjugate of a finite sum with polyhedral terms, with attainment** [R, Theorem 20.1][R]: let
`f i`, `i ∈ s`, be finitely many convex functions on a finite-dimensional space, and let a point
`x₀` lie in the domain of each polyhedral `f i` and in the relative interior of the domain of every
other `f i`. Then every `u` is a sum `∑ v i` with `(∑ f i)* u = ∑ (f i)* (v i)`, so the infimal
convolution of the conjugates is attained. Without polyhedral terms this is the part of
[R, Theorem 16.4][R] on relative interiors. In [R] the `f i` are proper, which is not needed. In a
Hilbert space of any dimension, polyhedral terms and one other term are summed with
`ConvexAnalysis.IsPolyhedralFun.sum'` and
`ConvexAnalysis.exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun`. -/
theorem exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun_or_mem_intrinsicInterior
    (hs : s.Nonempty) (hf : ∀ i ∈ s, ConvexFun (f i)) {x₀ : H}
    (hx₀ : ∀ i ∈ s, IsPolyhedralFun (f i) ∧ x₀ ∈ effectiveDomain (f i) ∨
      x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i))) (u : H) :
    ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i) := by
  classical
  by_cases hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x
  · exact exists_fenchelConjugate_sum_eq_sum_of_bot_lt hs hf hbot hx₀ u
  -- a term with the value `⊥` makes both sides `⊤`
  push Not at hbot
  obtain ⟨i, hi, y, hy⟩ := hbot
  rw [le_bot_iff] at hy
  refine ⟨Pi.single i u, by rw [Finset.sum_pi_single', ite_eq_left hi], ?_⟩
  have h1 : (∑ j ∈ s, f j) y = ⊥ := by
    rw [Finset.sum_apply, ← Finset.add_sum_erase s _ hi, hy, EReal.bot_add]
  rw [fenchelConjugate_eq_top_of_eq_bot h1, ← Finset.add_sum_erase s _ hi,
    fenchelConjugate_eq_top_of_eq_bot hy, EReal.top_add_of_ne_bot]
  refine (WithBot.bot_lt_sum_iff.2 fun j hj ↦ bot_lt_fenchelConjugate (x := x₀) ?_ _).ne'
  exact (hx₀ j (Finset.mem_of_mem_erase hj)).elim And.right fun h ↦ intrinsicInterior_subset h

/-- **Sum rule for finitely many functions with polyhedral terms** [R, Theorem 23.8][R]: let `f i`,
`i ∈ s`, be finitely many convex functions on a finite-dimensional space, and let a point `x₀` lie
in the domain of each polyhedral `f i` and in the relative interior of the domain of every other
`f i`. Then `∂(∑ f i) x = ∑ ∂(f i) x` for every `x`. In [R] the `f i` are proper; if one of them
takes the value `⊥`, both sides are empty. In a Hilbert space of any dimension, polyhedral terms and
one other term `f` are covered by `ConvexAnalysis.subdifferential_add_of_isPolyhedralFun` for `f`
and the sum of the polyhedral terms (`ConvexAnalysis.IsPolyhedralFun.sum'`), and
`ConvexAnalysis.subdifferential_sum_of_isPolyhedralFun` for that sum. -/
theorem subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior
    (hf : ∀ i ∈ s, ConvexFun (f i)) {x₀ : H}
    (hx₀ : ∀ i ∈ s, IsPolyhedralFun (f i) ∧ x₀ ∈ effectiveDomain (f i) ∨
      x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i))) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty, Finset.sum_empty, subdifferential_zero, Set.singleton_zero]
  exact subdifferential_sum_eq_of_forall_exists_sum
    (exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun_or_mem_intrinsicInterior hs hf hx₀) x

/-- **Sum rule for finitely many functions in finite dimension**, more general than
[BC, Corollary 16.50 (v)][BC]: for convex `f 0, …, f (m - 1)` on a finite-dimensional space whose
domains have a common relative interior point, `∂(∑ i < m, f i) x = ∑ i < m, ∂(f i) x` for every
`x`. [BC] assumes that the `f i` are proper and lower semicontinuous. -/
theorem subdifferential_sum_range_of_intrinsicInterior {f : ℕ → H → EReal} {m : ℕ}
    (hf : ∀ i < m, ConvexFun (f i))
    (h : (⋂ i < m, intrinsicInterior ℝ (effectiveDomain (f i))).Nonempty) (x : H) :
    subdifferential (∑ i ∈ Finset.range m, f i) x =
      ∑ i ∈ Finset.range m, subdifferential (f i) x := by
  obtain ⟨z, hz⟩ := h
  exact subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior
    (fun i hi ↦ hf i (Finset.mem_range.1 hi))
    (fun i hi ↦ .inr (mem_iInter₂.1 hz i (Finset.mem_range.1 hi))) x

/-- **Sum rule for a finite family in finite dimension** [Beck, Theorem 3.40][Beck], the part of
[R, Theorem 23.8][R] on relative interiors: for convex functions `f i`, `i` in a finite type, whose
domains have a common relative interior point, `∂(∑ i, f i) x = ∑ i, ∂(f i) x`.
`ConvexAnalysis.subdifferential_sum_range_of_intrinsicInterior` is the form for a sequence, and
`ConvexAnalysis.subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior` allows polyhedral
terms with a weaker condition. -/
theorem subdifferential_sum_univ_of_intrinsicInterior [Fintype ι] (hf : ∀ i, ConvexFun (f i))
    (h : (⋂ i, intrinsicInterior ℝ (effectiveDomain (f i))).Nonempty) (x : H) :
    subdifferential (∑ i, f i) x = ∑ i, subdifferential (f i) x := by
  obtain ⟨z, hz⟩ := h
  exact subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior (fun i _ ↦ hf i)
    (fun i _ ↦ .inr (mem_iInter.1 hz i)) x

end FiniteSum

end ConvexAnalysis
