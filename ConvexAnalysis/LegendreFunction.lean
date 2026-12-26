/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.BregmanProx
public import ConvexAnalysis.EssentiallySmooth
public import ConvexAnalysis.Recession
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Legendre functions

A Legendre function is a lower semicontinuous proper convex function that is essentially smooth and
essentially strictly convex. In finite dimension its gradient is a homeomorphism between the
interiors of the domains of `f` and `f*`, with inverse `∇f*`. This makes Legendre functions the
natural reference functions of Bregman distances and mirror descent.

## Main definitions

* `ConvexAnalysis.IsLegendre f`: `f` is a Legendre function.
* `ConvexAnalysis.IsLegendre.gradientHomeomorph`: the gradient of a Legendre function as an
  `OpenPartialHomeomorph` from `int (dom f)` to `int (dom f*)`.
* `ConvexAnalysis.IsCofinite f`: the recession function of `f` is `⊤` except at `0`.

## Main statements

* `ConvexAnalysis.ConvexFun.fenchelConjugate_gradient`: **the Legendre transform**,
  `f* (∇f x) = ⟪x, ∇f x⟫ - f x` [R, Theorem 26.4][R], in every Hilbert space and without lower
  semicontinuity. The range of the gradient is described by
  `ConvexAnalysis.IsEssentiallySmooth.image_gradient` and the statements after it
  [R, Corollary 26.4.1][R].
* `ConvexAnalysis.ConvexFun.isLegendre_fenchelConjugate_iff`: **`f` is a Legendre function iff `f*`
  is**; `ConvexAnalysis.IsLegendre.gradientHomeomorph`,
  `ConvexAnalysis.IsLegendre.gradient_fenchelConjugate_gradient` and
  `ConvexAnalysis.IsLegendre.bijOn_gradient`: **the gradients are inverse homeomorphisms**
  [R, Theorem 26.5][R].
* `ConvexAnalysis.bijective_gradient_iff`,
  `ConvexAnalysis.exists_fenchelConjugate_eq_coe_of_isCofinite`: the gradient of a differentiable
  convex function on the whole space is a **bijection iff the function is strictly convex and
  co-finite**, and then the conjugate has the same properties [R, Theorem 26.6][R], and the gradient
  is a homeomorphism (`ConvexAnalysis.isHomeomorph_gradient_iff`);
  `ConvexAnalysis.isCofinite_iff_tendsto_norm_gradient`: co-finite means `‖∇φ x‖ → ∞` as `‖x‖ → ∞`
  [R, Lemma 26.7][R].
* `ConvexAnalysis.IsLegendre.bregmanDist_eq_bregmanDist_fenchelConjugate`: **Bregman distances of
  conjugates**, `B_f (x, y) = B_{f*} (∇f y, ∇f x)`;
  `ConvexAnalysis.IsEssentiallyStrictlyConvex.bregmanDist_eq_zero_iff`: `B_f (x, y) = 0` only for
  `x = y`, also for `x` on the boundary of the domain.
* `ConvexAnalysis.IsEssentiallySmooth.existsUnique_isMirrorStep`,
  `ConvexAnalysis.IsEssentiallySmooth.exists_forall_isMirrorStep`: **mirror steps stay in the
  interior of the domain** of an essentially smooth function that is strongly convex on `dom g`.
* `ConvexAnalysis.IsLegendre.isMirrorStep_gradient_fenchelConjugate`: **the mirror step in closed
  form**, `∇ω* (∇ω x - t a)`; `ConvexAnalysis.IsLegendre.existsUnique_isMirrorStep`,
  `ConvexAnalysis.IsLegendre.existsUnique_isMirrorStep_of_isCofinite`: existence and uniqueness of
  the step **without strong convexity**, with an additional convex function `g`.

## Implementation notes

**The definition.** Rockafellar's functions of Legendre type are pairs of an open convex set `C` and
a real function on it. Here the function is defined on the whole space, as the theorems on
conjugates need it, and the pair is `int (dom f)` with the restriction of `f`:
`ConvexAnalysis.isLegendre_iff_strictConvexOn_interior`. To construct a Legendre function from a
real function on a set, use `ConvexAnalysis.isLegendre_coe_add_convexIndicator`.

**Degenerate cases.** [R, Theorem 26.5][R] is stated for closed convex functions, not only for
proper ones. This is correct: the constants `⊤` and `⊥`, conjugate to each other, are not Legendre
functions, so the equivalence needs no hypothesis of properness. It holds in dimension `0` as well.

**Infinite dimension.** `IsLegendre` is not self-dual there, see its docstring; the duality theorem
and the homeomorphism are for finite dimension.

**Mirror steps.** With strong convexity of `ω` on `dom g`, essential smoothness is enough
(`ConvexAnalysis.IsEssentiallySmooth.existsUnique_isMirrorStep`); these theorems are stated in
normed spaces, since the entropy is strongly convex for the `ℓ₁` norm. Without strong convexity, as
for the Burg entropy, the step need not exist (the function that it minimizes can be unbounded
below); uniqueness comes from strict convexity in the interior and existence from bounded sublevel
sets (`ConvexAnalysis.IsEssentiallySmooth.existsUnique_isMirrorStep_of_isBounded`). For Legendre
functions the condition `∇ω x - t (a + b) ∈ int (dom ω*)` with `b ∈ dom g*` implies them. In these
theorems `dom g` need not lie in `dom ω`, so `g = 0` is allowed, and the step is one on
`dom g ∩ dom ω`.

**Related work.** Mathlib has no Legendre transform of convex functions (searched on 2026-12-26,
also the open pull requests). ReasBook (branch `v4.26.0`) states [R, Theorems 26.4 and 26.5][R] on
`Fin n → ℝ`, the first with its own predicate of differentiability and the second for proper
functions, and Theorem 26.6 and Lemma 26.7 with Mathlib's gradient on `EuclideanSpace ℝ (Fin n)`.
The statements here are for inner product spaces, and the homeomorphism is one of Mathlib's bundled
maps. The results on Bregman distances and mirror steps are not in [R]. Nothing was adapted.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 13 and 26.
* [A. Beck, *First-Order Methods in Optimization*][Beck], MOS-SIAM Series on Optimization, SIAM,
  2017, Chapter 9.
* [H. H. Bauschke, J. M. Borwein, P. L. Combettes, *Essential smoothness, essential strict
  convexity, and Legendre functions in Banach spaces*][BauschkeBorweinCombettes2001], 2001.

## Tags

Legendre function, Legendre transform, conjugate function, Bregman distance, mirror descent,
co-finite
-/

@[expose] public section

open Set Filter Topology Gradient Bornology
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {u x y : H}

/-- A **Legendre function**: a lower semicontinuous proper convex function that is essentially
smooth and essentially strictly convex. In finite dimension these are the closed proper convex
functions whose restriction to the interior of the domain is a convex function of Legendre type in
the sense of [R, Section 26][R], see
`ConvexAnalysis.isLegendre_iff_strictConvexOn_interior`.

**Infinite dimension.** The conjugate of a Legendre function is a Legendre function in finite
dimension (`ConvexAnalysis.IsLegendre.fenchelConjugate`), but not in general, see
`ConvexAnalysis.exists_isLegendre_interior_effectiveDomain_fenchelConjugate_eq_empty`. The notion of
Bauschke, Borwein and Combettes, which is self-dual in reflexive spaces
([BauschkeBorweinCombettes2001, Corollary 5.5][BauschkeBorweinCombettes2001]), is stronger there. -/
structure IsLegendre (f : H → EReal) : Prop extends
    IsEssentiallySmooth f, IsEssentiallyStrictlyConvex f where
  /-- The function is lower semicontinuous. -/
  lowerSemicontinuous : LowerSemicontinuous f

/-- A Legendre function is essentially strictly convex. -/
add_decl_doc IsLegendre.toIsEssentiallyStrictlyConvex

/-! ### The conjugate on the range of the gradient -/

section Hilbert

variable [CompleteSpace H]

/-- **For an essentially smooth function, strict convexity in the interior of the domain is
enough**: a lower semicontinuous `f` is a Legendre function iff it is essentially smooth and
strictly convex on `int (dom f)`. The right side says that `f`, restricted to `int (dom f)`, is of
Legendre type in the sense of [R, Section 26][R]. -/
theorem isLegendre_iff_strictConvexOn_interior (hl : LowerSemicontinuous f) :
    IsLegendre f ↔ IsEssentiallySmooth f ∧
      StrictConvexOn ℝ (interior (effectiveDomain f)) fun x ↦ (f x).toReal := by
  constructor
  · intro h
    exact ⟨h.toIsEssentiallySmooth, h.strictConvexOn _
      h.toIsEssentiallySmooth.setOf_nonempty_subdifferential.ge
      h.convexFun.convex_effectiveDomain.interior⟩
  · rintro ⟨h, hs⟩
    exact ⟨h, fun S hS hSc ↦ hs.subset (hS.trans h.setOf_nonempty_subdifferential.le) hSc, hl⟩

/-- **Legendre functions from real functions on a set**: for `φ : H → ℝ` and `s ⊆ H`, the function
`φ + ι_s` (`φ` on `s`, `⊤` elsewhere) is a Legendre function if it is lower semicontinuous and `φ`
is convex on `s`, strictly convex and differentiable in the interior of `s`, which is not empty, and
`‖φ'(y)‖ → ∞` at the boundary points of the interior. -/
theorem isLegendre_coe_add_convexIndicator {φ : H → ℝ} {s : Set H} (hφ : ConvexOn ℝ s φ)
    (hne : (interior s).Nonempty) (hs : StrictConvexOn ℝ (interior s) φ)
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ φ x)
    (hb : ∀ x ∈ frontier (interior s), Tendsto (fun y ↦ ‖fderiv ℝ φ y‖) (𝓝[interior s] x) atTop)
    (hl : LowerSemicontinuous ((fun x ↦ (φ x : EReal)) + convexIndicator s)) :
    IsLegendre ((fun x ↦ (φ x : EReal)) + convexIndicator s) := by
  refine (isLegendre_iff_strictConvexOn_interior hl).2
    ⟨isEssentiallySmooth_coe_add_convexIndicator hφ hne hd hb, ?_⟩
  rw [effectiveDomain_coe_add_convexIndicator]
  exact hs.congr fun x hx ↦ (eventuallyEq_toReal_coe_add_convexIndicator hx).self_of_nhds.symm

/-- A differentiable strictly convex function on a Hilbert space is a Legendre function. -/
theorem isLegendre_coe {φ : H → ℝ} (hφ : StrictConvexOn ℝ univ φ) (hd : Differentiable ℝ φ) :
    IsLegendre fun x ↦ (φ x : EReal) := by
  have h := isLegendre_coe_add_convexIndicator hφ.convexOn (by simp) (by simpa using hφ)
    (fun x _ ↦ hd x) (by simp) (by
      simpa using Continuous.lowerSemicontinuous_coe hd.continuous)
  simpa using h

/-- **The Legendre transform of a convex function** [R, Theorem 26.4][R]: at an interior point `x`
of the domain where the proper convex function `f` is differentiable,
`f* (∇f x) = ⟪x, ∇f x⟫ - f x`. So the right side depends only on `∇f x`, and `f*` is finite on the
range of the gradient. No lower semicontinuity and no finite dimension is needed. -/
theorem ConvexFun.fenchelConjugate_gradient (hf : ConvexFun f) (hp : IsProper f)
    (hx : x ∈ interior (effectiveDomain f)) (hd : DifferentiableAt ℝ (fun y ↦ (f y).toReal) x) :
    fenchelConjugate f (∇ (fun y ↦ (f y).toReal) x) =
      ((⟪x, ∇ (fun y ↦ (f y).toReal) x⟫_ℝ - (f x).toReal : ℝ) : EReal) :=
  (hasSubgradientAt_iff_fenchelConjugate_eq (hp.coe_toReal_of_mem (interior_subset hx)).symm).1 (by
    rw [← mem_subdifferential, hf.subdifferential_eq_singleton_gradient hp hx hd]
    exact mem_singleton_self _)

/-- **The Legendre conjugate is well defined** (part of [R, Theorem 26.4][R]): if `∇f x = ∇f y` at
two interior points of the domain, then `⟪x, ∇f x⟫ - f x = ⟪y, ∇f y⟫ - f y`. -/
theorem ConvexFun.inner_gradient_sub_eq (hf : ConvexFun f) (hp : IsProper f)
    (hx : x ∈ interior (effectiveDomain f)) (hdx : DifferentiableAt ℝ (fun y ↦ (f y).toReal) x)
    (hy : y ∈ interior (effectiveDomain f)) (hdy : DifferentiableAt ℝ (fun y ↦ (f y).toReal) y)
    (h : ∇ (fun z ↦ (f z).toReal) x = ∇ (fun z ↦ (f z).toReal) y) :
    ⟪x, ∇ (fun z ↦ (f z).toReal) x⟫_ℝ - (f x).toReal =
      ⟪y, ∇ (fun z ↦ (f z).toReal) y⟫_ℝ - (f y).toReal := by
  rw [← EReal.coe_eq_coe_iff, ← hf.fenchelConjugate_gradient hp hx hdx,
    ← hf.fenchelConjugate_gradient hp hy hdy, h]

/-- **The range of the gradient of an essentially smooth function** (part of
[R, Corollary 26.4.1][R]): for a lower semicontinuous essentially smooth `f`, it is the set of
points where the conjugate `f*` has subgradients. -/
theorem IsEssentiallySmooth.image_gradient (hf : IsEssentiallySmooth f)
    (hl : LowerSemicontinuous f) :
    (∇ fun y ↦ (f y).toReal) '' interior (effectiveDomain f) =
      {u | (subdifferential (fenchelConjugate f) u).Nonempty} := by
  ext u
  simp only [← hf.convexFun.setOf_mem_subdifferential_eq hl, mem_image, mem_ofPred_eq,
    Set.Nonempty, hf.mem_subdifferential_iff]

/-- The range of the gradient of an essentially smooth function lies in the domain of the conjugate
(part of [R, Corollary 26.4.1][R]). -/
theorem IsEssentiallySmooth.image_gradient_subset (hf : IsEssentiallySmooth f) :
    (∇ fun y ↦ (f y).toReal) '' interior (effectiveDomain f) ⊆
      effectiveDomain (fenchelConjugate f) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_effectiveDomain, hf.convexFun.fenchelConjugate_gradient hf.isProper hx
    (hf.differentiableAt x hx)]
  exact EReal.coe_lt_top _

end Hilbert

section FiniteDimensional

variable [FiniteDimensional ℝ H]

/-- The range of the gradient of a lower semicontinuous essentially smooth function contains the
relative interior of the domain of the conjugate (part of [R, Corollary 26.4.1][R]). -/
theorem IsEssentiallySmooth.intrinsicInterior_subset_image_gradient (hf : IsEssentiallySmooth f)
    (hl : LowerSemicontinuous f) :
    intrinsicInterior ℝ (effectiveDomain (fenchelConjugate f)) ⊆
      (∇ fun y ↦ (f y).toReal) '' interior (effectiveDomain f) := by
  rw [hf.image_gradient hl, ← Convex.strongRelativeInterior_eq_intrinsicInterior
    (convexFun_fenchelConjugate f).convex_effectiveDomain]
  exact (convexFun_fenchelConjugate f).strongRelativeInterior_effectiveDomain_subset
    (lowerSemicontinuous_fenchelConjugate f)
    (hf.isProper.isProper_fenchelConjugate hf.convexFun hl).1

/-- The conjugate of a lower semicontinuous essentially smooth function is strictly convex on every
convex subset of the range of the gradient (part of [R, Corollary 26.4.1][R]). -/
theorem IsEssentiallySmooth.strictConvexOn_fenchelConjugate (hf : IsEssentiallySmooth f)
    (hl : LowerSemicontinuous f) {S : Set H}
    (hS : S ⊆ (∇ fun y ↦ (f y).toReal) '' interior (effectiveDomain f)) (hSc : Convex ℝ S) :
    StrictConvexOn ℝ S fun u ↦ (fenchelConjugate f u).toReal :=
  ((hf.convexFun.isEssentiallyStrictlyConvex_fenchelConjugate_iff hl).2 hf
    ).strictConvexOn S (hS.trans (hf.image_gradient hl).le) hSc

/-! ### Duality of Legendre functions -/

/-- The conjugate of a Legendre function on a finite-dimensional space is a Legendre function
(part of [R, Theorem 26.5][R]). -/
theorem IsLegendre.fenchelConjugate (hf : IsLegendre f) : IsLegendre (fenchelConjugate f) :=
  { (hf.convexFun.isEssentiallySmooth_fenchelConjugate_iff hf.lowerSemicontinuous).2
      hf.toIsEssentiallyStrictlyConvex,
    (hf.convexFun.isEssentiallyStrictlyConvex_fenchelConjugate_iff
      hf.lowerSemicontinuous).2 hf.toIsEssentiallySmooth with
    lowerSemicontinuous := lowerSemicontinuous_fenchelConjugate f }

/-- **[R, Theorem 26.5][R]**, the equivalence: a lower semicontinuous convex function on a
finite-dimensional space is a Legendre function iff its conjugate is. Properness is not assumed; it
is a part of `IsLegendre` and passes from `f*` to `f`. -/
theorem ConvexFun.isLegendre_fenchelConjugate_iff (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) :
    IsLegendre (ConvexAnalysis.fenchelConjugate f) ↔ IsLegendre f := by
  refine ⟨fun h ↦ ?_, IsLegendre.fenchelConjugate⟩
  have hp : IsProper f := IsProper.of_fenchelConjugate h.isProper
  have := h.fenchelConjugate
  rwa [hf.fenchelConjugate_fenchelConjugate_eq hl hp.ne_bot] at this

/-- **[R, Corollary 26.3.1][R]** for Legendre functions: a proper lower semicontinuous convex
function on a finite-dimensional space is a Legendre function iff its subdifferential is one-to-one,
that is, no point has two subgradients and no two points have a common one. -/
theorem ConvexFun.isLegendre_iff_forall_subsingleton (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) (hp : IsProper f) :
    IsLegendre f ↔ (∀ x, (subdifferential f x).Subsingleton) ∧
      ∀ u, {x | u ∈ subdifferential f x}.Subsingleton := by
  rw [hf.forall_subsingleton_and_iff hl hp, isLegendre_iff_strictConvexOn_interior hl, and_comm]

/-- The gradient of a Legendre function maps the interior of its domain into the interior of the
domain of the conjugate (part of [R, Theorem 26.5][R]). -/
theorem IsLegendre.gradient_mem_interior (hf : IsLegendre f)
    (hx : x ∈ interior (effectiveDomain f)) :
    ∇ (fun y ↦ (f y).toReal) x ∈
      interior (effectiveDomain (ConvexAnalysis.fenchelConjugate f)) := by
  rw [← hf.fenchelConjugate.toIsEssentiallySmooth.setOf_nonempty_subdifferential,
    ← hf.toIsEssentiallySmooth.image_gradient hf.lowerSemicontinuous]
  exact mem_image_of_mem _ hx

/-- **The gradient of the conjugate inverts the gradient** (part of [R, Theorem 26.5][R]):
`∇f* (∇f x) = x` for a Legendre function `f` and `x` in the interior of its domain. -/
theorem IsLegendre.gradient_fenchelConjugate_gradient (hf : IsLegendre f)
    (hx : x ∈ interior (effectiveDomain f)) :
    ∇ (fun u ↦ (ConvexAnalysis.fenchelConjugate f u).toReal) (∇ (fun y ↦ (f y).toReal) x) = x := by
  have h := HasSubgradientAt.hasSubgradientAt_fenchelConjugate
    (hf.toIsEssentiallySmooth.mem_subdifferential_iff.2 ⟨hx, rfl⟩)
  exact (hf.fenchelConjugate.toIsEssentiallySmooth.mem_subdifferential_iff.1 h).2

/-- **The gradient inverts the gradient of the conjugate** (part of [R, Theorem 26.5][R]):
`∇f (∇f* u) = u` for a Legendre function `f` and `u` in the interior of the domain of `f*`. -/
theorem IsLegendre.gradient_gradient_fenchelConjugate (hf : IsLegendre f)
    (hu : u ∈ interior (effectiveDomain (ConvexAnalysis.fenchelConjugate f))) :
    ∇ (fun y ↦ (f y).toReal) (∇ (fun u ↦ (ConvexAnalysis.fenchelConjugate f u).toReal) u) = u := by
  have h := hf.fenchelConjugate.gradient_fenchelConjugate_gradient hu
  rwa [hf.convexFun.fenchelConjugate_fenchelConjugate_eq hf.lowerSemicontinuous
    hf.isProper.ne_bot] at h

/-- **[R, Theorem 26.5][R]**: the gradient of a Legendre function `f` on a finite-dimensional space
is a homeomorphism from the interior of `dom f` onto the interior of `dom f*`, and its inverse is
the gradient of `f*`. As an `OpenPartialHomeomorph`, whose map and inverse are the gradients on the
whole space. -/
noncomputable def IsLegendre.gradientHomeomorph (hf : IsLegendre f) :
    OpenPartialHomeomorph H H where
  toFun := ∇ fun y ↦ (f y).toReal
  invFun := ∇ fun u ↦ (ConvexAnalysis.fenchelConjugate f u).toReal
  source := interior (effectiveDomain f)
  target := interior (effectiveDomain (ConvexAnalysis.fenchelConjugate f))
  map_source' _ hx := hf.gradient_mem_interior hx
  map_target' u hu := by
    have h := hf.fenchelConjugate.gradient_mem_interior hu
    rwa [hf.convexFun.fenchelConjugate_fenchelConjugate_eq hf.lowerSemicontinuous
      hf.isProper.ne_bot] at h
  left_inv' _ hx := hf.gradient_fenchelConjugate_gradient hx
  right_inv' _ hu := hf.gradient_gradient_fenchelConjugate hu
  open_source := isOpen_interior
  open_target := isOpen_interior
  continuousOn_toFun := hf.convexFun.continuousOn_gradient hf.isProper hf.differentiableAt
  continuousOn_invFun := hf.fenchelConjugate.convexFun.continuousOn_gradient
    hf.fenchelConjugate.isProper hf.fenchelConjugate.differentiableAt

/-- The map of `ConvexAnalysis.IsLegendre.gradientHomeomorph` is the gradient of `f`. -/
@[simp]
theorem IsLegendre.coe_gradientHomeomorph (hf : IsLegendre f) :
    ⇑hf.gradientHomeomorph = ∇ fun y ↦ (f y).toReal :=
  rfl

/-- The inverse of `ConvexAnalysis.IsLegendre.gradientHomeomorph` is the gradient of `f*`. -/
@[simp]
theorem IsLegendre.coe_gradientHomeomorph_symm (hf : IsLegendre f) :
    ⇑hf.gradientHomeomorph.symm = ∇ fun u ↦ (ConvexAnalysis.fenchelConjugate f u).toReal :=
  rfl

/-- The source of `ConvexAnalysis.IsLegendre.gradientHomeomorph` is the interior of `dom f`. -/
@[simp]
theorem IsLegendre.gradientHomeomorph_source (hf : IsLegendre f) :
    hf.gradientHomeomorph.source = interior (effectiveDomain f) :=
  rfl

/-- The target of `ConvexAnalysis.IsLegendre.gradientHomeomorph` is the interior of `dom f*`. -/
@[simp]
theorem IsLegendre.gradientHomeomorph_target (hf : IsLegendre f) :
    hf.gradientHomeomorph.target =
      interior (effectiveDomain (ConvexAnalysis.fenchelConjugate f)) :=
  rfl

/-- The gradient of a Legendre function is a bijection from the interior of `dom f` onto the
interior of `dom f*` (part of [R, Theorem 26.5][R]). -/
theorem IsLegendre.bijOn_gradient (hf : IsLegendre f) :
    BijOn (∇ fun y ↦ (f y).toReal) (interior (effectiveDomain f))
      (interior (effectiveDomain (ConvexAnalysis.fenchelConjugate f))) :=
  hf.gradientHomeomorph.bijOn

/-- **The conjugate of a Legendre function is its Legendre conjugate** (part of
[R, Theorem 26.5][R]): `f* u = ⟪∇f* u, u⟫ - f (∇f* u)` for `u` in the interior of `dom f*`, where
`∇f*` is the inverse of `∇f`. -/
theorem IsLegendre.fenchelConjugate_eq (hf : IsLegendre f)
    (hu : u ∈ interior (effectiveDomain (ConvexAnalysis.fenchelConjugate f))) :
    ConvexAnalysis.fenchelConjugate f u =
      ((⟪∇ (fun u ↦ (ConvexAnalysis.fenchelConjugate f u).toReal) u, u⟫_ℝ -
        (f (∇ (fun u ↦ (ConvexAnalysis.fenchelConjugate f u).toReal) u)).toReal : ℝ) : EReal) := by
  have hx := hf.gradientHomeomorph.map_target hu
  have h := hf.convexFun.fenchelConjugate_gradient hf.isProper hx (hf.differentiableAt _ hx)
  rwa [hf.coe_gradientHomeomorph_symm, hf.gradient_gradient_fenchelConjugate hu] at h

end FiniteDimensional

/-! ### Bregman distances of Legendre functions -/

section Bregman

variable [CompleteSpace H]

/-- **The Bregman distance through the conjugate**: `B(x, y) = f x + f* (∇f y) - ⟪x, ∇f y⟫` for a
proper convex `f`, an interior point `y` of `dom f` where `f` is differentiable, and every `x`, with
the real value `(f x).toReal`. For `x ∈ dom f` this is the gap in the Fenchel–Young inequality for
`x` and `∇f y`. -/
theorem ConvexFun.bregmanDist_eq_add_fenchelConjugate_sub (hf : ConvexFun f) (hp : IsProper f)
    (hy : y ∈ interior (effectiveDomain f)) (hd : DifferentiableAt ℝ (fun y ↦ (f y).toReal) y)
    (x : H) :
    bregmanDist (fun z ↦ (f z).toReal) (fderiv ℝ fun z ↦ (f z).toReal) x y =
      (f x).toReal + (fenchelConjugate f (∇ (fun z ↦ (f z).toReal) y)).toReal -
        ⟪x, ∇ (fun z ↦ (f z).toReal) y⟫_ℝ := by
  rw [hf.fenchelConjugate_gradient hp hy hd, EReal.toReal_coe, bregmanDist, ← toDual_gradient,
    InnerProductSpace.toDual_apply_apply, inner_sub_right, real_inner_comm x, real_inner_comm y]
  ring

/-- **The Bregman distance of an essentially strictly convex function vanishes only on the
diagonal**: `B(x, y) = 0` iff `x = y`, for `x ∈ dom f` and an interior point `y` of `dom f` where
`f` is differentiable. The point `x` may lie on the boundary of the domain. -/
theorem IsEssentiallyStrictlyConvex.bregmanDist_eq_zero_iff (hf : IsEssentiallyStrictlyConvex f)
    (hx : x ∈ effectiveDomain f) (hy : y ∈ interior (effectiveDomain f))
    (hd : DifferentiableAt ℝ (fun y ↦ (f y).toReal) y) :
    bregmanDist (fun z ↦ (f z).toReal) (fderiv ℝ fun z ↦ (f z).toReal) x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, bregmanDist_self]⟩
  have hp := hf.isProper
  have hy' : ∇ (fun z ↦ (f z).toReal) y ∈ subdifferential f y := by
    rw [hf.convexFun.subdifferential_eq_singleton_gradient hp hy hd]
    exact mem_singleton_self _
  refine (hf.convexFun.isEssentiallyStrictlyConvex_iff_forall_subsingleton hp).1 hf _ ?_ hy'
  rw [hf.convexFun.bregmanDist_eq_add_fenchelConjugate_sub hp hy hd] at h
  refine (hasSubgradientAt_iff_fenchelConjugate_eq (hp.coe_toReal_of_mem hx).symm).2 ?_
  rw [hf.convexFun.fenchelConjugate_gradient hp hy hd, EReal.toReal_coe] at h
  rw [hf.convexFun.fenchelConjugate_gradient hp hy hd, EReal.coe_eq_coe_iff]
  linarith

/-- **Bregman distances and conjugation**: for a Legendre function `f` on a finite-dimensional
space, `B_f (x, y) = B_{f*} (∇f y, ∇f x)` for `x` and `y` in the interior of `dom f`. -/
theorem IsLegendre.bregmanDist_eq_bregmanDist_fenchelConjugate [FiniteDimensional ℝ H]
    (hf : IsLegendre f) (hx : x ∈ interior (effectiveDomain f))
    (hy : y ∈ interior (effectiveDomain f)) :
    bregmanDist (fun z ↦ (f z).toReal) (fderiv ℝ fun z ↦ (f z).toReal) x y =
      bregmanDist (fun u ↦ (ConvexAnalysis.fenchelConjugate f u).toReal)
        (fderiv ℝ fun u ↦ (ConvexAnalysis.fenchelConjugate f u).toReal)
        (∇ (fun z ↦ (f z).toReal) y) (∇ (fun z ↦ (f z).toReal) x) := by
  have hx' := hf.gradient_mem_interior hx
  rw [hf.convexFun.bregmanDist_eq_add_fenchelConjugate_sub hf.isProper hy
      (hf.differentiableAt y hy),
    hf.fenchelConjugate.convexFun.bregmanDist_eq_add_fenchelConjugate_sub
      hf.fenchelConjugate.isProper hx' (hf.fenchelConjugate.differentiableAt _ hx'),
    hf.gradient_fenchelConjugate_gradient hx,
    hf.convexFun.fenchelConjugate_fenchelConjugate_eq hf.lowerSemicontinuous hf.isProper.ne_bot,
    real_inner_comm x]
  ring

end Bregman

section MirrorStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ω g : E → EReal} {σ : ℝ}

/-- **The Bregman step of an essentially smooth function stays in the interior of its domain**:
`ConvexAnalysis.existsUnique_isMirrorStep_mem_interior` with one hypothesis on `ω`. Let `ω` be
essentially smooth and lower semicontinuous on a finite-dimensional normed space, `g` proper, convex
and lower semicontinuous with `dom g ⊆ dom ω`, and `ω` `σ`-strongly convex on `dom g`, `σ > 0`. If
`dom g` meets the interior of `dom ω`, then for every `x`, functional `a` and `t > 0` there is
exactly one mirror step from `x` in this interior. A Legendre function is essentially smooth. -/
theorem IsEssentiallySmooth.existsUnique_isMirrorStep (hω : IsEssentiallySmooth ω)
    (hωl : LowerSemicontinuous ω) (hg : ConvexFun g) (hgp : IsProper g)
    (hgl : LowerSemicontinuous g) (hsub : effectiveDomain g ⊆ effectiveDomain ω)
    (hw : StrongConvexOn (effectiveDomain g) σ fun y ↦ (ω y).toReal) (hσ : 0 < σ)
    (hne : (effectiveDomain g ∩ interior (effectiveDomain ω)).Nonempty) {t : ℝ} (ht : 0 < t)
    (a : StrongDual ℝ E) (x : E) :
    ∃! x', x' ∈ effectiveDomain g ∩ interior (effectiveDomain ω) ∧
      IsMirrorStep (effectiveDomain g) (fun y ↦ (g y).toReal) (fderiv ℝ fun y ↦ (ω y).toReal) t a
        x x' :=
  existsUnique_isMirrorStep_mem_interior hg hgp hgl hω.convexFun hω.isProper hωl hsub hw hσ
    hω.hasFDerivAt_of_forall_le hne ht a x

/-- **Runs of Bregman steps of an essentially smooth function**:
`ConvexAnalysis.exists_forall_isMirrorStep_mem_interior` with one hypothesis on `ω`. Under the
hypotheses of `ConvexAnalysis.IsEssentiallySmooth.existsUnique_isMirrorStep`, from every
`x₀ ∈ dom g` in the interior of `dom ω`, for every choice of functionals `G k y` and steps
`T k y > 0`, there is a sequence of mirror steps in `dom g ∩ int (dom ω)`, where `ω` is
differentiable. -/
theorem IsEssentiallySmooth.exists_forall_isMirrorStep (hω : IsEssentiallySmooth ω)
    (hωl : LowerSemicontinuous ω) (hg : ConvexFun g) (hgp : IsProper g)
    (hgl : LowerSemicontinuous g) (hsub : effectiveDomain g ⊆ effectiveDomain ω)
    (hw : StrongConvexOn (effectiveDomain g) σ fun y ↦ (ω y).toReal) (hσ : 0 < σ)
    (G : ℕ → E → StrongDual ℝ E) {T : ℕ → E → ℝ}
    (hT : ∀ k, ∀ y ∈ effectiveDomain g ∩ interior (effectiveDomain ω), 0 < T k y) {x₀ : E}
    (hx₀ : x₀ ∈ effectiveDomain g ∩ interior (effectiveDomain ω)) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ ∀ k, x k ∈ effectiveDomain g ∩ interior (effectiveDomain ω) ∧
      IsMirrorStep (effectiveDomain g) (fun y ↦ (g y).toReal) (fderiv ℝ fun y ↦ (ω y).toReal)
        (T k (x k)) (G k (x k)) (x k) (x (k + 1)) := by
  obtain ⟨x, h0, h⟩ := exists_forall_isMirrorStep_mem_interior hg hgp hgl hω.convexFun hω.isProper
    hωl hsub hw hσ hω.hasFDerivAt_of_forall_le G hT hx₀
  exact ⟨x, h0, fun k ↦ ⟨(h k).1, (h k).2.2⟩⟩

/-- **The mirror step without strong convexity**: let `ω` be essentially smooth, lower
semicontinuous and strictly convex in the interior of its domain (as every Legendre function is),
and `g` proper, convex and lower semicontinuous, on a finite-dimensional normed space, and let
`dom g` meet the interior of `dom ω`. If the function `t (a y + g y) + B(y, x)` that the step
minimizes has bounded sublevel sets on `dom g ∩ dom ω`, then there is exactly one mirror step from
`x` in the interior of `dom ω`. The domain of `g` need not lie in that of `ω`; if it does, the set
of the step is `dom g`. For conditions that imply the boundedness see
`ConvexAnalysis.IsLegendre.existsUnique_isMirrorStep` and
`ConvexAnalysis.IsLegendre.existsUnique_isMirrorStep_of_isCofinite`. -/
theorem IsEssentiallySmooth.existsUnique_isMirrorStep_of_isBounded (hω : IsEssentiallySmooth ω)
    (hωl : LowerSemicontinuous ω)
    (hs : StrictConvexOn ℝ (interior (effectiveDomain ω)) fun y ↦ (ω y).toReal)
    (hg : ConvexFun g) (hgp : IsProper g) (hgl : LowerSemicontinuous g)
    (hne : (effectiveDomain g ∩ interior (effectiveDomain ω)).Nonempty) {t : ℝ} (ht : 0 < t)
    (a : StrongDual ℝ E) (x : E)
    (hb : ∀ c : ℝ, IsBounded {y ∈ effectiveDomain g ∩ effectiveDomain ω |
      t * (a y + (g y).toReal) +
        bregmanDist (fun y ↦ (ω y).toReal) (fderiv ℝ fun y ↦ (ω y).toReal) y x ≤ c}) :
    ∃! x', x' ∈ effectiveDomain g ∩ interior (effectiveDomain ω) ∧
      IsMirrorStep (effectiveDomain g ∩ effectiveDomain ω) (fun y ↦ (g y).toReal)
        (fderiv ℝ fun y ↦ (ω y).toReal) t a x x' := by
  have := FiniteDimensional.proper_real E
  set w' := fderiv ℝ fun y ↦ (ω y).toReal with hw'
  set C := effectiveDomain g ∩ effectiveDomain ω with hC
  have hCc : Convex ℝ C := hg.convex_effectiveDomain.inter hω.convexFun.convex_effectiveDomain
  have hh : ConvexOn ℝ C fun y ↦ (g y).toReal :=
    hg.convexOn_toReal hCc inter_subset_left fun y _ ↦ hgp.1 y
  have hw : ConvexOn ℝ C fun y ↦ (ω y).toReal :=
    hω.convexFun.convexOn_toReal hCc inter_subset_right fun y _ ↦ hω.isProper.1 y
  have hd : ∀ b ∈ interior (effectiveDomain ω), HasFDerivAt (fun y ↦ (ω y).toReal) (w' b) b :=
    fun b hb ↦ (hω.differentiableAt b hb).hasFDerivAt
  -- the objective as an extended valued function `ω + ψ`
  set ℓ : E → ℝ := fun y ↦ t * a y + (-(ω x).toReal - w' x (y - x)) with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  have hℓv : ConvexOn ℝ univ ℓ := by
    refine (((t • a - w' x).toLinearMap.convexOn convex_univ).add_const
      (-(ω x).toReal + w' x x)).congr fun y _ ↦ ?_
    simp [ℓ]
    ring
  set ψ : E → EReal := (fun y ↦ (t : EReal) * g y) + fun y ↦ (ℓ y : EReal) with hψ
  have htg := hgp.const_mul ht
  have hψc : ConvexFun ψ := (hg.const_mul ht.le).add (convexFun_coe_iff.2 hℓv) htg.1
  have hψl : LowerSemicontinuous ψ := LowerSemicontinuous.add_ereal
    (lowerSemicontinuous_const_mul hgl ht.le) (Continuous.lowerSemicontinuous_coe hℓc)
  have hψr : ∀ {y}, y ∈ effectiveDomain g → ψ y = ((t * (g y).toReal + ℓ y : ℝ) : EReal) :=
    fun {y} hy ↦ by
      change (t : EReal) * g y + (ℓ y : EReal) = _
      rw [EReal.coe_add (t * (g y).toReal), EReal.coe_mul t (g y).toReal,
        hgp.coe_toReal_of_mem hy]
  have hψt : ∀ {y}, y ∉ effectiveDomain g → ψ y = ⊤ := fun {y} hy ↦ by
    rw [mem_effectiveDomain, not_lt, top_le_iff] at hy
    rw [hψ, Pi.add_apply, hy, EReal.coe_mul_top_of_pos ht, EReal.top_add_coe]
  obtain ⟨y₀, hy₀g, hy₀ω⟩ := hne
  have hψp : IsProper ψ := by
    refine ⟨fun y ↦ ?_, y₀, ?_⟩
    · by_cases hy : y ∈ effectiveDomain g
      · rw [hψr hy]
        exact EReal.bot_lt_coe _
      · simp [hψt hy]
    · rw [mem_effectiveDomain, hψr hy₀g]
      exact EReal.coe_lt_top _
  have hFr : ∀ {y}, y ∈ C → (ω + ψ) y =
      ((t * (a y + (g y).toReal) + bregmanDist (fun y ↦ (ω y).toReal) w' y x : ℝ) : EReal) :=
    fun {y} hy ↦ by
      rw [Pi.add_apply, hψr hy.1, ← hω.isProper.coe_toReal_of_mem hy.2, ← EReal.coe_add]
      congr 1
      simp only [ℓ, bregmanDist]
      ring
  have hFt : ∀ {y}, y ∉ C → (ω + ψ) y = ⊤ := fun {y} hy ↦ by
    rw [Pi.add_apply]
    by_cases hyg : y ∈ effectiveDomain g
    · have hyω : ω y = ⊤ := by
        by_contra h
        exact hy ⟨hyg, lt_top_iff_ne_top.2 h⟩
      rw [hyω, EReal.top_add_of_ne_bot (hψp.1 y).ne']
    · rw [hψt hyg, EReal.add_top_of_ne_bot (hω.isProper.1 y).ne']
  -- it has a minimizer, since its sublevel sets are compact
  have hy₀ : y₀ ∈ C := ⟨hy₀g, interior_subset hy₀ω⟩
  have hFl : LowerSemicontinuous (ω + ψ) := LowerSemicontinuous.add_ereal hωl hψl
  obtain ⟨z, hz⟩ := LowerSemicontinuous.exists_isMinOn_of_isCompact_setOf_le hFl
    (a := (ω + ψ) y₀) ⟨y₀, le_refl ((ω + ψ) y₀)⟩
    (Metric.isCompact_of_isClosed_isBounded (hFl.isClosed_preimage _) ((hb _).subset fun y hy ↦ by
      have hyC : y ∈ C := by
        by_contra h
        have hy : (ω + ψ) y ≤ (ω + ψ) y₀ := hy
        rw [hFt h, hFr hy₀, top_le_iff] at hy
        exact EReal.coe_ne_top _ hy
      refine ⟨hyC, ?_⟩
      have hy : (ω + ψ) y ≤ (ω + ψ) y₀ := hy
      rwa [hFr hyC, hFr hy₀, EReal.coe_le_coe_iff] at hy))
  have hzC : z ∈ C := by
    by_contra h
    have := isMinOn_univ_iff.1 hz y₀
    rw [hFt h, hFr hy₀, top_le_iff] at this
    exact EReal.coe_ne_top _ this
  obtain ⟨L, hL⟩ := exists_strongDual_forall_le_of_isMinOn_add hω.convexFun hω.isProper hψc hψp hy₀ω
    (by rw [mem_effectiveDomain, hψr hy₀g]; exact EReal.coe_lt_top _) hz
  have hzi := (hω.mem_interior_and_eq_fderiv hL).1
  have hstep : IsMirrorStep C (fun y ↦ (g y).toReal) w' t a x z :=
    (isMirrorStep_iff_isMinOn hh hw ht.le fun _ ↦ (hd z hzi).hasFDerivWithinAt).2
      ⟨hzC, isMinOn_iff.2 fun y hy ↦ by
        have := isMinOn_univ_iff.1 hz y
        rwa [hFr hzC, hFr hy, EReal.coe_le_coe_iff] at this⟩
  exact ⟨z, ⟨⟨hzC.1, hzi⟩, hstep⟩, fun b hb ↦ hb.2.eq_of_strictConvexOn hstep hs hb.1.2 hzi
    (hd b hb.1.2).hasFDerivWithinAt (hd z hzi).hasFDerivWithinAt⟩

end MirrorStep

/-! ### Differentiable functions on the whole space -/

section Cofinite

/-- An extended valued function is **co-finite** if its recession function is `⊤` except at `0`. For
a closed proper convex function this means growth faster than linear in every direction. In
[R, Section 13][R] a co-finite function is also closed, proper and convex; here these are separate
hypotheses, and without them the predicate says little (`x ↦ -x²` satisfies it). -/
def IsCofinite {E : Type*} [AddCommGroup E] (f : E → EReal) : Prop :=
  ∀ d ≠ 0, recessionFunction f d = ⊤

variable [FiniteDimensional ℝ H] {φ : H → ℝ}

/-- **[R, Corollary 13.3.1][R]**: a proper lower semicontinuous convex function on a
finite-dimensional space is co-finite iff its conjugate is finite everywhere. -/
theorem ConvexFun.isCofinite_iff_effectiveDomain_fenchelConjugate (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) (hp : IsProper f) :
    IsCofinite f ↔ effectiveDomain (fenchelConjugate f) = univ := by
  rw [IsCofinite, hf.recessionFunction_eq_supportFunction hl hp]
  constructor
  · intro h
    by_contra hne
    obtain ⟨u, hu⟩ := (ne_univ_iff_exists_notMem _).1 hne
    obtain ⟨n, hn, h1⟩ := Convex.exists_ne_zero_forall_inner_sub_nonpos
      (convexFun_fenchelConjugate f).convex_effectiveDomain
      (hp.isProper_fenchelConjugate hf hl).nonempty_effectiveDomain
      (fun h ↦ hu (interior_subset h))
    refine (EReal.coe_lt_top ⟪u, n⟫_ℝ).not_ge ((h n hn).ge.trans (iSup₂_le fun v hv ↦ ?_))
    have := h1 v hv
    rw [inner_sub_left] at this
    exact EReal.coe_le_coe_iff.2 (by linarith)
  · intro h d hd
    rw [h, EReal.eq_top_iff_forall_lt]
    intro c
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_add_one c)) ?_
    have h1 := inner_le_supportFunction (mem_univ (((c + 1) / ‖d‖ ^ 2) • d)) d
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hd))] at h1

/-- **[R, Theorem 26.6][R]**, the equivalence: the gradient of a differentiable convex function
`φ : H → ℝ` on a finite-dimensional space is a bijection of `H` iff `φ` is strictly convex and
co-finite. -/
theorem bijective_gradient_iff (hφ : ConvexOn ℝ univ φ) (hd : Differentiable ℝ φ) :
    Function.Bijective (∇ φ) ↔ StrictConvexOn ℝ univ φ ∧ IsCofinite fun x ↦ (φ x : EReal) := by
  have hs := isEssentiallySmooth_coe hφ hd
  have hl : LowerSemicontinuous fun x ↦ (φ x : EReal) :=
    Continuous.lowerSemicontinuous_coe hd.continuous
  have hdom : effectiveDomain (fun x ↦ (φ x : EReal)) = univ :=
    eq_univ_of_forall fun x ↦ EReal.coe_lt_top (φ x)
  have hmem : ∀ x u, u ∈ subdifferential (fun x ↦ (φ x : EReal)) x ↔ ∇ φ x = u := fun x u ↦ by
    simpa [hdom] using hs.mem_subdifferential_iff (u := u) (x := x)
  rw [hs.convexFun.isCofinite_iff_effectiveDomain_fenchelConjugate hl hs.isProper]
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · have h := ((hs.convexFun.isEssentiallyStrictlyConvex_iff_forall_subsingleton hs.isProper).2
        fun u x hx y hy ↦ hinj (((hmem x u).1 hx).trans ((hmem y u).1 hy).symm)).strictConvexOn univ
        (fun x _ ↦ ⟨_, (hmem x _).2 rfl⟩) convex_univ
      simpa using h
    · refine eq_univ_of_forall fun u ↦ ?_
      obtain ⟨x, hx⟩ := hsurj u
      have h := hs.image_gradient_subset
      rw [hdom, interior_univ, image_univ] at h
      exact h ⟨x, by simpa using hx⟩
  · rintro ⟨h1, h2⟩
    have h := (isLegendre_coe h1 hd).bijOn_gradient
    rw [hdom, h2, interior_univ, bijOn_univ] at h
    simpa using h

/-- **The gradient as a homeomorphism of the space**: the gradient of a differentiable convex
function `φ : H → ℝ` on a finite-dimensional space is a homeomorphism of `H` onto itself iff `φ` is
strictly convex and co-finite. This is [R, Theorem 26.6][R], which speaks of a bijection, with the
continuity in both directions of [R, Theorem 26.5][R]. -/
theorem isHomeomorph_gradient_iff (hφ : ConvexOn ℝ univ φ) (hd : Differentiable ℝ φ) :
    IsHomeomorph (∇ φ) ↔ StrictConvexOn ℝ univ φ ∧ IsCofinite fun x ↦ (φ x : EReal) := by
  refine ⟨fun h ↦ (bijective_gradient_iff hφ hd).1 h.bijective, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hL := isLegendre_coe h1 hd
  have hdom : effectiveDomain (fun x ↦ (φ x : EReal)) = univ :=
    eq_univ_of_forall fun x ↦ EReal.coe_lt_top (φ x)
  have hdom' := (hL.convexFun.isCofinite_iff_effectiveDomain_fenchelConjugate
    hL.lowerSemicontinuous hL.isProper).1 h2
  have h := (hL.gradientHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
    (by rw [hL.gradientHomeomorph_source, hdom, interior_univ])
    (by rw [hL.gradientHomeomorph_target, hdom', interior_univ])).isHomeomorph
  exact h

/-- **[R, Theorem 26.6][R]**, the conjugate: for a strictly convex, co-finite and differentiable
`φ : H → ℝ` on a finite-dimensional space, `φ*` is a real valued function `ψ` with the same
properties, its gradient is the inverse of that of `φ`, and
`ψ u = ⟪∇ψ u, u⟫ - φ (∇ψ u)`, the Legendre conjugate. -/
theorem exists_fenchelConjugate_eq_coe_of_isCofinite (hφ : StrictConvexOn ℝ univ φ)
    (hd : Differentiable ℝ φ) (hc : IsCofinite fun x ↦ (φ x : EReal)) :
    ∃ ψ : H → ℝ, fenchelConjugate (fun x ↦ (φ x : EReal)) = (fun u ↦ (ψ u : EReal)) ∧
      StrictConvexOn ℝ univ ψ ∧ Differentiable ℝ ψ ∧ IsCofinite (fun u ↦ (ψ u : EReal)) ∧
      (∀ x, ∇ ψ (∇ φ x) = x) ∧ (∀ u, ∇ φ (∇ ψ u) = u) ∧ ∀ u, ψ u = ⟪∇ ψ u, u⟫_ℝ - φ (∇ ψ u) := by
  have hL := isLegendre_coe hφ hd
  have hdom : effectiveDomain (fun x ↦ (φ x : EReal)) = univ :=
    eq_univ_of_forall fun x ↦ EReal.coe_lt_top (φ x)
  have hdom' := (hL.convexFun.isCofinite_iff_effectiveDomain_fenchelConjugate
    hL.lowerSemicontinuous hL.isProper).1 hc
  have hL' := hL.fenchelConjugate
  set F := fenchelConjugate fun x ↦ (φ x : EReal) with hF
  have he : F = fun u ↦ ((F u).toReal : EReal) := funext fun u ↦
    (hL'.isProper.coe_toReal_of_mem (hdom' ▸ mem_univ u)).symm
  refine ⟨fun u ↦ (F u).toReal, he, ?_, fun u ↦ ?_, ?_, fun x ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have := ((isLegendre_iff_strictConvexOn_interior hL'.lowerSemicontinuous).1 hL').2
    rwa [hdom', interior_univ] at this
  · exact hL'.differentiableAt u (by rw [hdom', interior_univ]; exact mem_univ u)
  · rw [← he, hL'.convexFun.isCofinite_iff_effectiveDomain_fenchelConjugate
      hL'.lowerSemicontinuous hL'.isProper, hF, hL.convexFun.fenchelConjugate_fenchelConjugate_eq
      hL.lowerSemicontinuous hL.isProper.ne_bot, hdom]
  · simpa using hL.gradient_fenchelConjugate_gradient (x := x) (by simp [hdom])
  · simpa using hL.gradient_gradient_fenchelConjugate (u := u) (by simp [← hF, hdom'])
  · have h := hL.fenchelConjugate_eq (u := u) (by simp [← hF, hdom'])
    rw [← hF] at h
    simpa only [EReal.toReal_coe] using congrArg EReal.toReal h

/-- **[R, Lemma 26.7][R]**: a differentiable convex function `φ : H → ℝ` on a finite-dimensional
space is co-finite iff `‖∇φ x‖ → ∞` as `‖x‖ → ∞`. -/
theorem isCofinite_iff_tendsto_norm_gradient (hφ : ConvexOn ℝ univ φ) (hd : Differentiable ℝ φ) :
    IsCofinite (fun x ↦ (φ x : EReal)) ↔ Tendsto (fun x ↦ ‖∇ φ x‖) (cobounded H) atTop := by
  have hs := isEssentiallySmooth_coe hφ hd
  have hl : LowerSemicontinuous fun x ↦ (φ x : EReal) :=
    Continuous.lowerSemicontinuous_coe hd.continuous
  have hdom : effectiveDomain (fun x ↦ (φ x : EReal)) = univ :=
    eq_univ_of_forall fun x ↦ EReal.coe_lt_top (φ x)
  have hFc := convexFun_fenchelConjugate fun x ↦ (φ x : EReal)
  have hFl := lowerSemicontinuous_fenchelConjugate fun x ↦ (φ x : EReal)
  have hFp := hs.isProper.isProper_fenchelConjugate hs.convexFun hl
  -- `x ∈ ∂φ* u` iff `∇φ x = u`
  have hmem : ∀ x u, x ∈ subdifferential (fenchelConjugate fun x ↦ (φ x : EReal)) u ↔
      ∇ φ x = u := fun x u ↦ by
    rw [← hs.convexFun.setOf_mem_subdifferential_eq hl]
    simpa [hdom] using hs.mem_subdifferential_iff (u := u) (x := x)
  rw [hs.convexFun.isCofinite_iff_effectiveDomain_fenchelConjugate hl hs.isProper]
  constructor
  · intro h
    refine tendsto_atTop.2 fun R ↦ ?_
    by_contra hR
    obtain ⟨x, hx, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 hR)
    obtain ⟨u, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : H) R).tendsto_subseq
      fun k ↦ mem_closedBall_zero_iff.2 (not_le.1 (h1 k)).le
    obtain ⟨R', hR'⟩ := hFc.exists_eventually_norm_le_of_mem_interior (x := u)
      (by rw [h, interior_univ]; exact mem_univ u)
    obtain ⟨k, h2, h3⟩ := ((hlim.eventually hR').and
      ((tendsto_norm_cobounded_atTop.comp (hx.comp hψ.tendsto_atTop)).eventually_gt_atTop
        R')).exists
    exact (h2 _ ((hmem _ _).2 rfl)).not_gt h3
  · intro h
    set D := {u | (subdifferential (fenchelConjugate fun x ↦ (φ x : EReal)) u).Nonempty} with hD
    -- `D`, the range of the gradient, is closed, so it is the domain of the conjugate
    have hDcl : IsClosed D := by
      refine IsSeqClosed.isClosed fun v u hv hvu ↦ ?_
      choose x hx using hv
      have hb : ∃ R, ∃ᶠ k in atTop, x k ∈ Metric.closedBall (0 : H) R := by
        by_contra! hcon
        have h1 : Tendsto x atTop (cobounded H) := by
          rw [← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_atTop.2 fun R ↦ ?_
          filter_upwards [hcon R] with k hk
          rw [mem_closedBall_zero_iff, not_le] at hk
          exact hk.le
        have h2 : Tendsto (fun k ↦ ‖v k‖) atTop atTop :=
          (h.comp h1).congr fun k ↦ by rw [Function.comp_apply, (hmem _ _).1 (hx k)]
        exact not_tendsto_nhds_of_tendsto_atTop h2 _ hvu.norm
      obtain ⟨R, hR⟩ := hb
      obtain ⟨z, -, ψ, hψ, hlim⟩ :=
        tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hR
      exact ⟨z, hasSubgradientAt_of_tendsto (hFl u) (hvu.comp hψ.tendsto_atTop) hlim
        (Eventually.of_forall fun k ↦ hx (ψ k))⟩
    have hDdom : effectiveDomain (fenchelConjugate fun x ↦ (φ x : EReal)) = D :=
      ((hFc.effectiveDomain_subset_closure_setOf_nonempty_subdifferential hFl hFp.ne_bot).trans
        hDcl.closure_subset).antisymm fun u hu ↦ HasSubgradientAt.mem_effectiveDomain hu.some_mem
    rw [hDdom]
    -- and `D` is open, since a boundary point would have an unbounded set of subgradients
    refine IsClopen.eq_univ ⟨hDcl, subset_interior_iff_isOpen.1 fun u hu ↦ ?_⟩
      (hDdom ▸ hFp.nonempty_effectiveDomain)
    by_contra hui
    obtain ⟨n, hn, h1⟩ := Convex.exists_ne_zero_forall_inner_sub_nonpos
      (hDdom ▸ hFc.convex_effectiveDomain) ⟨u, hu⟩ hui
    obtain ⟨x, hx⟩ := hu
    have h2 : ∀ t : ℝ, 0 ≤ t → ∇ φ (x + t • n) = u := fun t ht ↦ (hmem _ _).1
      (HasSubgradientAt.add_of_forall_inner_sub_nonpos hx fun v hv ↦ by
        rw [real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos ht (h1 v (hDdom ▸ hv)))
    have h3 : Tendsto (fun t : ℝ ↦ x + t • n) atTop (cobounded H) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (f := fun t : ℝ ↦ t * ‖n‖ - ‖x‖) (fun t ↦ ?_)
        (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const (norm_pos_iff.2 hn)))
      have h4 := norm_sub_le (x + t • n) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h4
      nlinarith [le_abs_self t, norm_nonneg n]
    obtain ⟨t, h4, h5⟩ := (((h.comp h3).eventually_gt_atTop ‖u‖).and
      (eventually_ge_atTop (0 : ℝ))).exists
    rw [Function.comp_apply, h2 t h5] at h4
    exact h4.false

end Cofinite

/-! ### Mirror steps of Legendre functions -/

section LegendreStep

variable [FiniteDimensional ℝ H] {ω g : H → EReal} {t : ℝ} {a b : H}

/-- **The mirror step in closed form**: for a Legendre function `ω` and no additional term, the
mirror step from `x` with the functional `⟪a, ·⟫` is `∇ω* (∇ω x - t a)`, provided that `∇ω x - t a`
lies in the interior of `dom ω*`. It lies in the interior of `dom ω`, and no other mirror step does
(`ConvexAnalysis.IsMirrorStep.eq_of_strictConvexOn`). -/
theorem IsLegendre.isMirrorStep_gradient_fenchelConjugate (hω : IsLegendre ω)
    (hu : ∇ (fun y ↦ (ω y).toReal) x - t • a ∈
      interior (effectiveDomain (ConvexAnalysis.fenchelConjugate ω))) :
    IsMirrorStep (effectiveDomain ω) 0 (fderiv ℝ fun y ↦ (ω y).toReal) t (innerSL ℝ a) x
      (∇ (fun u ↦ (ConvexAnalysis.fenchelConjugate ω u).toReal)
        (∇ (fun y ↦ (ω y).toReal) x - t • a)) := by
  refine ⟨interior_subset (hω.gradientHomeomorph.map_target hu), fun y _ ↦ le_of_eq ?_⟩
  simp only [sub_apply, add_apply, smul_apply, ← toDual_gradient,
    InnerProductSpace.toDual_apply_apply, hω.gradient_gradient_fenchelConjugate hu,
    innerSL_apply_apply, inner_sub_left, real_inner_smul_left, smul_eq_mul, Pi.zero_apply]
  ring

/-- **The mirror step of a Legendre function without strong convexity**: let `ω` be a Legendre
function and `g` proper, convex and lower semicontinuous on a finite-dimensional space, and let
`dom g` meet the interior of `dom ω`. If `∇ω x - t (a + b)` lies in the interior of `dom ω*` for
some `b ∈ dom g*`, then there is exactly one mirror step from `x` in the interior of `dom ω`. If `g`
is bounded below, `b = 0` can be used, and the condition is the one of
`ConvexAnalysis.IsLegendre.isMirrorStep_gradient_fenchelConjugate`. -/
theorem IsLegendre.existsUnique_isMirrorStep (hω : IsLegendre ω) (hg : ConvexFun g)
    (hgp : IsProper g) (hgl : LowerSemicontinuous g)
    (hne : (effectiveDomain g ∩ interior (effectiveDomain ω)).Nonempty) (ht : 0 < t)
    (hb : b ∈ effectiveDomain (ConvexAnalysis.fenchelConjugate g))
    (hu : ∇ (fun y ↦ (ω y).toReal) x - t • (a + b) ∈
      interior (effectiveDomain (ConvexAnalysis.fenchelConjugate ω))) :
    ∃! x', x' ∈ effectiveDomain g ∩ interior (effectiveDomain ω) ∧
      IsMirrorStep (effectiveDomain g ∩ effectiveDomain ω) (fun y ↦ (g y).toReal)
        (fderiv ℝ fun y ↦ (ω y).toReal) t (innerSL ℝ a) x x' := by
  refine hω.toIsEssentiallySmooth.existsUnique_isMirrorStep_of_isBounded hω.lowerSemicontinuous
    ((isLegendre_iff_strictConvexOn_interior hω.lowerSemicontinuous).1 hω).2 hg hgp hgl hne ht
    (innerSL ℝ a) x fun c ↦ ?_
  set v := ∇ (fun y ↦ (ω y).toReal) x - t • (a + b) with hv
  -- `ω*` is bounded above near `v`, so `ω y - ⟪y, v⟫` grows at least linearly
  obtain ⟨M, hM⟩ := (convexFun_fenchelConjugate ω).exists_eventually_le_of_mem_interior hu
  obtain ⟨δ, hδ, hM⟩ := Metric.eventually_nhds_iff_ball.1 hM
  obtain ⟨β, hβ⟩ := mem_effectiveDomain_iff_exists_le.1 hb
  refine (Metric.isBounded_closedBall (x := (0 : H)) (r := (c + M + t * β + (ω x).toReal -
    ⟪x, ∇ (fun y ↦ (ω y).toReal) x⟫_ℝ) / (δ / 2))).subset fun y hy ↦ ?_
  obtain ⟨⟨hyg, hyω⟩, hyc⟩ := hy
  rw [mem_closedBall_zero_iff, le_div_iff₀ (half_pos hδ)]
  have h1 : ⟪y, b⟫_ℝ - (g y).toReal ≤ β := by
    have := (inner_sub_le_fenchelConjugate g y b).trans hβ
    rwa [← hgp.coe_toReal_of_mem hyg, ← EReal.coe_sub, EReal.coe_le_coe_iff] at this
  have h2 : ⟪y, v⟫_ℝ + ‖y‖ * (δ / 2) - (ω y).toReal ≤ M := by
    have hball : v + (δ / 2 / ‖y‖) • y ∈ Metric.ball v δ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
        Real.norm_of_nonneg (half_pos hδ).le]
      refine lt_of_le_of_lt ?_ (half_lt_self hδ)
      rcases eq_or_ne ‖y‖ 0 with h | h
      · rw [h, mul_zero]
        exact (half_pos hδ).le
      · rw [div_mul_cancel₀ _ h]
    have := (inner_sub_le_fenchelConjugate ω y _).trans (hM _ hball)
    rw [← hω.isProper.coe_toReal_of_mem hyω, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at this
    have e : δ / 2 / ‖y‖ * ‖y‖ ^ 2 = ‖y‖ * (δ / 2) := by
      rcases eq_or_ne ‖y‖ 0 with h | h
      · simp [h]
      · field_simp
    linarith
  rw [bregmanDist, ← toDual_gradient, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    inner_sub_right, real_inner_comm y, real_inner_comm y, real_inner_comm x] at hyc
  rw [hv, inner_sub_right, real_inner_smul_right, inner_add_right] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 ht.le
  linarith

/-- **Mirror steps of co-finite Legendre functions**: if the Legendre function `ω` is co-finite, as
the entropy and `‖x‖² / 2` are, then for every proper lower semicontinuous convex `g` whose domain
meets the interior of `dom ω`, every point `x`, every `a` and every `t > 0` there is exactly one
mirror step in the interior of `dom ω`. -/
theorem IsLegendre.existsUnique_isMirrorStep_of_isCofinite (hω : IsLegendre ω)
    (hc : IsCofinite ω) (hg : ConvexFun g) (hgp : IsProper g) (hgl : LowerSemicontinuous g)
    (hne : (effectiveDomain g ∩ interior (effectiveDomain ω)).Nonempty) (ht : 0 < t) (a x : H) :
    ∃! x', x' ∈ effectiveDomain g ∩ interior (effectiveDomain ω) ∧
      IsMirrorStep (effectiveDomain g ∩ effectiveDomain ω) (fun y ↦ (g y).toReal)
        (fderiv ℝ fun y ↦ (ω y).toReal) t (innerSL ℝ a) x x' := by
  obtain ⟨b, hb⟩ := (hgp.isProper_fenchelConjugate hg hgl).nonempty_effectiveDomain
  refine hω.existsUnique_isMirrorStep hg hgp hgl hne ht hb ?_
  rw [(hω.convexFun.isCofinite_iff_effectiveDomain_fenchelConjugate hω.lowerSemicontinuous
    hω.isProper).1 hc, interior_univ]
  exact mem_univ _

end LegendreStep

end ConvexAnalysis
