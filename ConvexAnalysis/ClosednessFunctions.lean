/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Closedness
public import ConvexAnalysis.FiniteSum
public import ConvexAnalysis.PolyhedralImage

/-!
# Images, partial infima and infimal convolutions of closed convex functions

The image of a convex function `f` under a linear map `A` is `y ↦ ⨅ x with A x = y, f x`; partial
minimization and infimal convolution are the special cases of a projection and of the addition.
It need not be lower semicontinuous, may take the value `⊥`, and the infimum need not be attained.
This file shows that nothing of this happens if the directions of recession of `f` in the kernel of
`A` satisfy a condition, and that then the recession function of the image is the image of the
recession function.

## Main statements

For a proper lower semicontinuous convex function `f` and a polyhedral function `g`, under the
condition that `A d = 0` and `rec f d + rec g d ≤ 0` imply `rec f (-d) ≤ rec g d`:
* `ConvexAnalysis.ConvexFun.lowerSemicontinuous_iInf_image_add`: **the image of `f + g` is lower
  semicontinuous**;
* `ConvexAnalysis.ConvexFun.bot_lt_iInf_image_add`: it never takes the value `⊥`;
* `ConvexAnalysis.ConvexFun.exists_eq_iInf_image_add`: **the infimum is attained**;
* `ConvexAnalysis.ConvexFun.recessionFunction_iInf_image_add`: **the recession function of the image
  is the image of `rec f + rec g`**.

The special cases, each with the same four statements:
* `ConvexAnalysis.ConvexFun.lowerSemicontinuous_iInf_image` and
  `ConvexAnalysis.ConvexFun.exists_eq_iInf_image`: images of one function;
* `ConvexAnalysis.ConvexFun.lowerSemicontinuous_iInf_prodMk` and
  `ConvexAnalysis.ConvexFun.exists_eq_iInf_prodMk`: partial minimization;
* `ConvexAnalysis.ConvexFun.lowerSemicontinuous_infimalConvolution_of_isPolyhedralFun`: infimal
  convolution of a closed and a polyhedral function;
* `ConvexAnalysis.ConvexFun.lowerSemicontinuous_infimalConvolution`: of two closed functions;
* `ConvexAnalysis.lowerSemicontinuous_iInf_sum`: of finitely many closed functions.

## Implementation notes

The epigraph of the image is, up to closedness, the image of the set
`{(x, s, t) | f x ≤ s ∧ g x ≤ t}` under `(x, s, t) ↦ (A x, s + t)`. This set is the intersection of
a closed convex and a polyhedral set, so everything follows from
`ConvexAnalysis.IsPolyhedralSet.isClosed_image_inter` and
`ConvexAnalysis.IsPolyhedralSet.recessionCone_image_inter`.

The functions `f` are proper, as in the book. The recession function of the library is
`rec f d = ⨆ x ∈ dom f, f (x + d) - f x`. Its epigraph is the recession cone of the epigraph of `f`
(`ConvexAnalysis.epigraph_recessionFunction`), also for improper `f`, where the book does not define
it; the constant `⊤` has the recession function `⊥`. A polyhedral `g` may be the constant `⊤`, but
the condition then fails. Dually, the lower semicontinuity and attainment
of infimal convolutions under conditions on the domains of the conjugates are in
`ConvexAnalysis.PolyhedralDualQualification` and `ConvexAnalysis.SriQualification`.

The domain is finite-dimensional, stated as `[ProperSpace E]`; Lean finds this instance for every
normed space with `[FiniteDimensional ℝ E]`. The target `F` carries a topology only where the
statement speaks of lower semicontinuity: for the other statements the proof replaces `F` by the
quotient `E ⧸ ker A`. The proof uses the compactness of bounded closed
sets. Already for sets this cannot be dropped, see the notes of `ConvexAnalysis.Closedness`. For
polyhedral functions no condition and no finite dimension are needed
(`ConvexAnalysis.PolyhedralImage`).

ReasBook (<https://github.com/optpku/ReasBook>) proves [R, Theorem 9.2][R] and its corollaries on
`Fin n → ℝ`, without a polyhedral summand. Nothing is adapted from it.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 8, 9 and 20.

## Tags

convex function, image under a linear map, partial minimization, infimal convolution,
recession function, lower semicontinuity, attainment
-/

@[expose] public section

open Set Filter Topology Module

namespace ConvexAnalysis

/-! ### The general theorem: a closed and a polyhedral function -/

section Main

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] {f g : E → EReal} {A : E →ₗ[ℝ] F}

/-- The points above the image of `f + g` under `A`, with the infimum attained. -/
private def imageSet (f g : E → EReal) (A : E →ₗ[ℝ] F) : Set (F × ℝ) :=
  {p | ∃ x, A x = p.1 ∧ f x + g x ≤ p.2}

private theorem iInf_le_coe_iff {y : F} (hc : IsClosed {t : ℝ | (y, t) ∈ imageSet f g A})
    (r : ℝ) : ⨅ (x) (_ : A x = y), f x + g x ≤ r ↔ ∃ x, A x = y ∧ f x + g x ≤ r := by
  rw [iInf_subtype', iInf_le_coe_iff_of_isClosed]
  · simp
  · convert hc using 1
    ext t
    simp [imageSet]

private theorem epigraph_eq (hc : ∀ y, IsClosed {t : ℝ | (y, t) ∈ imageSet f g A}) :
    epigraph (fun y ↦ ⨅ (x) (_ : A x = y), f x + g x) = imageSet f g A :=
  ext fun p ↦ iInf_le_coe_iff (hc p.1) p.2

private theorem isClosed_fiber [TopologicalSpace F]
    (hc : IsClosed (imageSet f g A)) (y : F) : IsClosed {t : ℝ | (y, t) ∈ imageSet f g A} :=
  hc.preimage (f := fun t : ℝ ↦ (y, t)) (by fun_prop)

private theorem map_eq_iff_mkQ (x x₀ : E) :
    A x = A x₀ ↔ (LinearMap.ker A).mkQ x = (LinearMap.ker A).mkQ x₀ := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub,
    sub_eq_zero]

/-- Without a topology on `F`, the quotient by the kernel of `A` takes the place of `F`. -/
private theorem isClosed_fiber_of_mkQ (hc : IsClosed (imageSet f g (LinearMap.ker A).mkQ)) (y : F) :
    IsClosed {t : ℝ | (y, t) ∈ imageSet f g A} := by
  by_cases hy : y ∈ range A
  · obtain ⟨x₀, rfl⟩ := hy
    simpa only [imageSet, mem_ofPred_eq, fun x ↦ map_eq_iff_mkQ (A := A) x x₀] using
      isClosed_fiber hc ((LinearMap.ker A).mkQ x₀)
  · rw [show {t : ℝ | (y, t) ∈ imageSet f g A} = ∅ from
      eq_empty_of_forall_notMem fun t ⟨x, hx, _⟩ ↦ hy ⟨x, hx⟩]
    exact isClosed_empty

/-- `(x, s, t) ↦ (A x, s + t)` -/
private def sumMap (A : E →ₗ[ℝ] F) : E × ℝ × ℝ →ₗ[ℝ] F × ℝ :=
  A.prodMap (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)

private theorem image_sumMap (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥) :
    sumMap A '' ({p | g p.1 ≤ p.2.2} ∩ {p | f p.1 ≤ p.2.1}) = imageSet f g A := by
  ext ⟨y, r⟩
  constructor
  · rintro ⟨⟨x, s, t⟩, ⟨ht, hs⟩, h⟩
    obtain ⟨h1 : A x = y, h2 : s + t = r⟩ := Prod.mk.inj h
    exact ⟨x, h1, by rw [← h2, EReal.coe_add]; exact add_le_add hs ht⟩
  · rintro ⟨x, h1 : A x = y, h2 : f x + g x ≤ r⟩
    have hf' : f x ≠ ⊤ := fun h ↦ by
      rw [h, EReal.top_add_of_ne_bot (hg x)] at h2
      exact absurd h2 (EReal.coe_lt_top r).not_ge
    refine ⟨(x, (f x).toReal, r - (f x).toReal), ⟨?_, EReal.le_coe_toReal hf'⟩,
      Prod.ext h1 (add_sub_cancel _ _)⟩
    rw [← EReal.coe_toReal hf' (hf x), add_comm] at h2
    change g x ≤ ((r - (f x).toReal : ℝ) : EReal)
    rw [EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 h2

private theorem recessionCone_fst (f : E → EReal) :
    recessionCone {p : E × ℝ × ℝ | f p.1 ≤ p.2.1} = {p | recessionFunction f p.1 ≤ p.2.1} := by
  have h := recessionCone_preimage_of_surjective
    (q := LinearMap.id.prodMap (LinearMap.fst ℝ ℝ ℝ) (M := E))
    (fun p ↦ ⟨(p.1, p.2, 0), rfl⟩) (epigraph f)
  rwa [← epigraph_recessionFunction] at h

private theorem recessionCone_snd (g : E → EReal) :
    recessionCone {p : E × ℝ × ℝ | g p.1 ≤ p.2.2} = {p | recessionFunction g p.1 ≤ p.2.2} := by
  have h := recessionCone_preimage_of_surjective
    (q := LinearMap.id.prodMap (LinearMap.snd ℝ ℝ ℝ) (M := E))
    (fun p ↦ ⟨(p.1, 0, p.2), rfl⟩) (epigraph g)
  rwa [← epigraph_recessionFunction] at h

/-- The condition of the theorems excludes `g = ⊤`, whose recession function is `⊥`. -/
private theorem isProper_of_condition (hf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) : IsProper g := by
  refine ⟨hg.bot_lt, ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have h0 : recessionFunction g 0 = ⊥ := by simp [recessionFunction, hne]
  have := h 0 (map_zero A) (by rw [h0, EReal.add_bot]; exact bot_le)
  rw [h0, le_bot_iff] at this
  exact (hf.bot_lt_recessionFunction _).ne' this

private theorem condition
    (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) :
    ∀ d ∈ recessionCone {p : E × ℝ × ℝ | g p.1 ≤ p.2.2},
      d ∈ recessionCone {p : E × ℝ × ℝ | f p.1 ≤ p.2.1} → sumMap A d = 0 →
        -d ∈ recessionCone {p : E × ℝ × ℝ | f p.1 ≤ p.2.1} := by
  rw [recessionCone_fst, recessionCone_snd]
  rintro ⟨d, s, t⟩ (ht : _ ≤ (t : EReal)) (hs : _ ≤ (s : EReal)) h0
  obtain ⟨h1 : A d = 0, h2 : s + t = 0⟩ := Prod.mk.inj h0
  obtain rfl : t = -s := by linarith
  exact (h d h1 ((add_le_add hs ht).trans (by rw [← EReal.coe_add, h2, EReal.coe_zero]))).trans ht

private theorem isPolyhedralSet_snd (hg : IsPolyhedralFun g) :
    IsPolyhedralSet {p : E × ℝ × ℝ | g p.1 ≤ p.2.2} :=
  hg.isPolyhedralSet_epigraph.preimage
    ((ContinuousLinearMap.fst ℝ E (ℝ × ℝ)).prod (.snd ℝ ℝ ℝ ∘L .snd ℝ E (ℝ × ℝ)))

private theorem convex_fst (hf : ConvexFun f) : Convex ℝ {p : E × ℝ × ℝ | f p.1 ≤ p.2.1} :=
  hf.linear_preimage ((LinearMap.fst ℝ E (ℝ × ℝ)).prod (.fst ℝ ℝ ℝ ∘ₗ .snd ℝ E (ℝ × ℝ)))

omit [NormedSpace ℝ E] in
private theorem isClosed_fst (hlf : LowerSemicontinuous f) :
    IsClosed {p : E × ℝ × ℝ | f p.1 ≤ p.2.1} :=
  (ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph.1 hlf).preimage
    (f := fun p : E × ℝ × ℝ ↦ (p.1, p.2.1)) (by fun_prop)

variable [ProperSpace E]

private theorem recessionCone_imageSet (hf : ConvexFun f) (hlf : LowerSemicontinuous f)
    (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d)
    (hx : ∃ x, f x + g x < ⊤) :
    recessionCone (imageSet f g A) = imageSet (recessionFunction f) (recessionFunction g) A := by
  have hpg := isProper_of_condition hpf hg h
  rw [← image_sumMap hpf.ne_bot hpg.ne_bot, ← image_sumMap
    (fun x ↦ (hpf.bot_lt_recessionFunction x).ne') (fun x ↦ (hpg.bot_lt_recessionFunction x).ne'),
    ← recessionCone_fst, ← recessionCone_snd]
  refine (isPolyhedralSet_snd hg).recessionCone_image_inter (convex_fst hf) (isClosed_fst hlf) _
    ?_ (condition h)
  rw [← image_nonempty (f := sumMap A), image_sumMap hpf.ne_bot hpg.ne_bot]
  obtain ⟨x, hx⟩ := hx
  exact ⟨(A x, (f x + g x).toReal), x, rfl, EReal.le_coe_toReal hx.ne⟩

private theorem isClosed_imageSet [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] (hf : ConvexFun f) (hlf : LowerSemicontinuous f)
    (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) : IsClosed (imageSet f g A) := by
  rw [← image_sumMap hpf.ne_bot fun x ↦ (hg.bot_lt x).ne']
  exact (isPolyhedralSet_snd hg).isClosed_image_inter (convex_fst hf) (isClosed_fst hlf) _
    (condition h)

private theorem isClosed_imageSet_mkQ (hf : ConvexFun f) (hlf : LowerSemicontinuous f)
    (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) :
    IsClosed (imageSet f g (LinearMap.ker A).mkQ) := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  have : IsClosed (LinearMap.ker A : Set E) := Submodule.isClosed_of_finiteDimensional _
  exact isClosed_imageSet hf hlf hpf hg fun d hd ↦ h d (by simpa using hd)

/-- **The image of a convex function under a linear map is lower semicontinuous** if directions in
the kernel along which `f + g` recedes are harmless, more general than [R, Theorem 9.2][R]. Here `f`
is a proper lower semicontinuous convex function and `g` a polyhedral one on a finite-dimensional
space, `A` is a linear map into any Hausdorff topological vector space, and the condition is: if `A
d = 0` and `rec f d + rec g d ≤ 0`, then `rec f (-d) ≤ rec g d`. It is one-sided: nothing is asked
of `rec g (-d)`. For `g = 0` it is the condition of the book. It cannot hold for `g = ⊤`, whose
recession function is `⊥`; so it implies that `g` is proper. The domains of `f` and `g` need not
meet; then the image is the constant `⊤`. -/
theorem ConvexFun.lowerSemicontinuous_iInf_image_add [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) :
    LowerSemicontinuous fun y ↦ ⨅ (x) (_ : A x = y), f x + g x := by
  have hc := isClosed_imageSet hf hlf hpf hg h
  rw [ConvexAnalysis.lowerSemicontinuous_iff_isClosed_epigraph, epigraph_eq (isClosed_fiber hc)]
  exact hc

private theorem bot_lt_aux [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [T2Space F] (hf : ConvexFun f) (hlf : LowerSemicontinuous f) (hpf : IsProper f)
    (hg : IsPolyhedralFun g) (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) (y : F) :
    ⊥ < ⨅ (x) (_ : A x = y), f x + g x := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hc := isClosed_imageSet hf hlf hpf hg h
  have hmem : ∀ r : ℝ, (y, r) ∈ imageSet f g A := fun r ↦
    (iInf_le_coe_iff (isClosed_fiber hc y) r).1 (hbot ▸ bot_le)
  obtain ⟨x, -, hx⟩ := hmem 0
  have hcv : Convex ℝ (imageSet f g A) := by
    rw [← image_sumMap hpf.ne_bot fun x ↦ (hg.bot_lt x).ne']
    exact ((isPolyhedralSet_snd hg).convex.inter (convex_fst hf)).linear_image _
  -- `(0, -1)` is a direction of recession
  have h1 : ((0 : F), (-1 : ℝ)) ∈ recessionCone (imageSet f g A) :=
    Convex.mem_recessionCone_of_forall_add_smul_mem hcv hc (x := (y, 0)) fun t _ ↦ by
      simpa using hmem (-t)
  rw [recessionCone_imageSet hf hlf hpf hg h ⟨x, hx.trans_lt (EReal.coe_lt_top 0)⟩] at h1
  obtain ⟨d, hd, hd1⟩ := h1
  have h2 : ((-1 : ℝ) : EReal) < 0 := by exact_mod_cast neg_one_lt_zero (R := ℝ)
  have h3 := hpf.recessionFunction_add_le d (-d)
  rw [add_neg_cancel, hpf.recessionFunction_zero] at h3
  exact absurd (h3.trans ((add_le_add le_rfl (h d hd (hd1.trans h2.le))).trans hd1)) h2.not_ge

/-- The image of `f + g` under `A` never takes the value `⊥`, under the condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_iInf_image_add`. With
`ConvexAnalysis.ConvexFun.exists_eq_iInf_image_add` this says that `f + g` is bounded below on every
fiber of `A`. -/
theorem ConvexFun.bot_lt_iInf_image_add (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) (y : F) :
    ⊥ < ⨅ (x) (_ : A x = y), f x + g x := by
  by_cases hy : y ∈ range A
  · obtain ⟨x₀, rfl⟩ := hy
    have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
    have : IsClosed (LinearMap.ker A : Set E) := Submodule.isClosed_of_finiteDimensional _
    simp_rw [fun x ↦ map_eq_iff_mkQ (A := A) x x₀]
    exact bot_lt_aux hf hlf hpf hg (fun d hd ↦ h d (by simpa using hd)) _
  · rw [iInf₂_eq_top.2 fun x hx ↦ absurd ⟨x, hx⟩ hy]
    exact bot_lt_top

/-- **The infimum over a fiber is attained**, more general than [R, Theorem 9.2][R]: under the
condition of `ConvexAnalysis.ConvexFun.lowerSemicontinuous_iInf_image_add`, the function `f + g` has
a minimizer on `{x | A x = y}` for every `y` in the range of `A`. For the other `y` the fiber is
empty and the infimum is `⊤`. If `f + g` is `⊤` on the fiber, every point of it is a minimizer. -/
theorem ConvexFun.exists_eq_iInf_image_add (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) {y : F} (hy : y ∈ range A) :
    ∃ x, A x = y ∧ f x + g x = ⨅ (x) (_ : A x = y), f x + g x := by
  have hc := isClosed_fiber_of_mkQ (isClosed_imageSet_mkQ hf hlf hpf hg h) y
  have hbot := hf.bot_lt_iInf_image_add hlf hpf hg h y
  by_cases htop : ⨅ (x) (_ : A x = y), f x + g x = ⊤
  · obtain ⟨x, hx⟩ := hy
    exact ⟨x, hx, (top_le_iff.1 (htop.symm.trans_le (iInf₂_le x hx))).trans htop.symm⟩
  have hr := EReal.coe_toReal htop hbot.ne'
  obtain ⟨x, hx, hxr⟩ := (iInf_le_coe_iff hc _).1 hr.ge
  exact ⟨x, hx, (hxr.trans hr.le).antisymm (iInf₂_le x hx)⟩

/-- **The recession function of an image is the image of the recession function**, more general than
[R, Theorem 9.2][R], under the condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_iInf_image_add`. The domains of `f` and `g` must meet:
otherwise the image is the constant `⊤`, with recession function `⊥`. -/
theorem ConvexFun.recessionFunction_iInf_image_add (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, A d = 0 → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) (hx : ∃ x, f x + g x < ⊤) :
    recessionFunction (fun y ↦ ⨅ (x) (_ : A x = y), f x + g x) =
      fun z ↦ ⨅ (d) (_ : A d = z), recessionFunction f d + recessionFunction g d := by
  have hc := isClosed_imageSet_mkQ hf hlf hpf hg h
  have hcv : Convex ℝ (imageSet f g (LinearMap.ker A).mkQ) := by
    rw [← image_sumMap hpf.ne_bot fun x ↦ (hg.bot_lt x).ne']
    exact ((isPolyhedralSet_snd hg).convex.inter (convex_fst hf)).linear_image _
  have hc' : IsClosed (imageSet (recessionFunction f) (recessionFunction g)
      (LinearMap.ker A).mkQ) := by
    rw [← recessionCone_imageSet hf hlf hpf hg (fun d hd ↦ h d (by simpa using hd)) hx]
    exact Convex.isClosed_recessionCone hcv hc
  refine epigraph_injective ?_
  rw [epigraph_recessionFunction, epigraph_eq (isClosed_fiber_of_mkQ hc),
    epigraph_eq (isClosed_fiber_of_mkQ hc'), recessionCone_imageSet hf hlf hpf hg h hx]

end Main

/-! ### Images and partial minimization of one closed function -/

section Image

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [AddCommGroup F] [Module ℝ F] {f : E → EReal}

omit [NormedSpace ℝ E] [ProperSpace E] in
private theorem recessionFunction_zero_fun (d : E) :
    recessionFunction (fun _ : E ↦ (0 : EReal)) d = 0 :=
  recessionFunction_const 0 d

omit [ProperSpace E] in
private theorem condition_zero {A : E →ₗ[ℝ] F}
    (h : ∀ d, A d = 0 → recessionFunction f d ≤ 0 → recessionFunction f (-d) ≤ 0) :
    ∀ d, A d = 0 → recessionFunction f d + recessionFunction (fun _ : E ↦ (0 : EReal)) d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction (fun _ : E ↦ (0 : EReal)) d := by
  simpa only [recessionFunction_zero_fun, add_zero] using h

omit [ProperSpace E] in
private theorem isPolyhedralFun_zero : IsPolyhedralFun fun _ : E ↦ (0 : EReal) :=
  isPolyhedralFun_const 0

/-- **The image of a proper lower semicontinuous convex function under a linear map is lower
semicontinuous**, part of [R, Theorem 9.2][R], if `rec f (-d) ≤ 0` for every `d` in the kernel with
`rec f d ≤ 0`. The space `E` is finite-dimensional; the target is any Hausdorff topological vector
space. In particular the condition holds if `rec f d > 0` for all `d ≠ 0` in the kernel. -/
theorem ConvexFun.lowerSemicontinuous_iInf_image [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] (hf : ConvexFun f) (hlf : LowerSemicontinuous f)
    (hpf : IsProper f) (A : E →ₗ[ℝ] F)
    (h : ∀ d, A d = 0 → recessionFunction f d ≤ 0 → recessionFunction f (-d) ≤ 0) :
    LowerSemicontinuous fun y ↦ ⨅ (x) (_ : A x = y), f x := by
  simpa using hf.lowerSemicontinuous_iInf_image_add hlf hpf isPolyhedralFun_zero
    (condition_zero h)

/-- The image of a proper lower semicontinuous convex function under a linear map is proper, part of
[R, Theorem 9.2][R], if `rec f (-d) ≤ 0` for every `d` in the kernel with `rec f d ≤ 0`. -/
theorem ConvexFun.isProper_iInf_image (hf : ConvexFun f) (hlf : LowerSemicontinuous f)
    (hpf : IsProper f) (A : E →ₗ[ℝ] F)
    (h : ∀ d, A d = 0 → recessionFunction f d ≤ 0 → recessionFunction f (-d) ≤ 0) :
    IsProper fun y ↦ ⨅ (x) (_ : A x = y), f x := by
  refine ⟨fun y ↦ by
    simpa using hf.bot_lt_iInf_image_add hlf hpf isPolyhedralFun_zero (condition_zero h) y, ?_⟩
  obtain ⟨x, hx⟩ := hpf.nonempty_effectiveDomain
  exact ⟨A x, (iInf₂_le (f := fun x' (_ : A x' = A x) ↦ f x') x rfl).trans_lt hx⟩

/-- The infimum over each nonempty fiber of a linear map is attained, part of [R, Theorem 9.2][R],
if `rec f (-d) ≤ 0` for every `d` in the kernel with `rec f d ≤ 0`. -/
theorem ConvexFun.exists_eq_iInf_image (hf : ConvexFun f) (hlf : LowerSemicontinuous f)
    (hpf : IsProper f) (A : E →ₗ[ℝ] F)
    (h : ∀ d, A d = 0 → recessionFunction f d ≤ 0 → recessionFunction f (-d) ≤ 0) {y : F}
    (hy : y ∈ range A) : ∃ x, A x = y ∧ f x = ⨅ (x) (_ : A x = y), f x := by
  simpa using hf.exists_eq_iInf_image_add hlf hpf isPolyhedralFun_zero (condition_zero h) hy

/-- The recession function of the image is the image of the recession function, part of
[R, Theorem 9.2][R], if `rec f (-d) ≤ 0` for every `d` in the kernel with `rec f d ≤ 0`. -/
theorem ConvexFun.recessionFunction_iInf_image (hf : ConvexFun f) (hlf : LowerSemicontinuous f)
    (hpf : IsProper f) (A : E →ₗ[ℝ] F)
    (h : ∀ d, A d = 0 → recessionFunction f d ≤ 0 → recessionFunction f (-d) ≤ 0) :
    recessionFunction (fun y ↦ ⨅ (x) (_ : A x = y), f x) =
      fun z ↦ ⨅ (d) (_ : A d = z), recessionFunction f d := by
  have := hf.recessionFunction_iInf_image_add hlf hpf isPolyhedralFun_zero (condition_zero h)
    (hpf.nonempty_effectiveDomain.imp fun x hx ↦ (add_zero (f x)).trans_lt hx)
  simpa only [recessionFunction_zero_fun, add_zero] using this

end Image

section PartialMinimization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] {Φ : E × F → EReal}

private theorem iInf_snd_eq {E F : Type*} (Ψ : E × F → EReal) (y : F) :
    ⨅ (p) (_ : Prod.snd p = y), Ψ p = ⨅ x, Ψ (x, y) := by
  rw [iInf_prod]
  exact iInf_congr fun x ↦ iInf_iInf_eq_left

omit [ProperSpace E] [ProperSpace F] in
private theorem condition_snd
    (h : ∀ d, recessionFunction Φ (d, 0) ≤ 0 → recessionFunction Φ (-d, 0) ≤ 0) :
    ∀ p, LinearMap.snd ℝ E F p = 0 → recessionFunction Φ p ≤ 0 → recessionFunction Φ (-p) ≤ 0 := by
  rintro ⟨d, e⟩ (rfl : e = 0) h1
  simpa using h d h1

/-- **Partial minimization preserves lower semicontinuity**, special case of [R, Theorem 9.2][R],
the map being the projection: `y ↦ ⨅ x, Φ (x, y)` is lower semicontinuous if `Φ` is proper, lower
semicontinuous and convex on a product of finite-dimensional spaces and `rec Φ (d, 0) ≤ 0` implies
`rec Φ (-d, 0) ≤ 0`. -/
theorem ConvexFun.lowerSemicontinuous_iInf_prodMk (hf : ConvexFun Φ)
    (hlf : LowerSemicontinuous Φ) (hpf : IsProper Φ)
    (h : ∀ d, recessionFunction Φ (d, 0) ≤ 0 → recessionFunction Φ (-d, 0) ≤ 0) :
    LowerSemicontinuous fun y ↦ ⨅ x, Φ (x, y) := by
  simpa only [LinearMap.snd_apply, iInf_snd_eq] using
    hf.lowerSemicontinuous_iInf_image hlf hpf (.snd ℝ E F) (condition_snd h)

omit [ProperSpace F] in
/-- The infimum in a partial minimization is attained for every `y`, special case of
[R, Theorem 9.2][R], under the condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_iInf_prodMk`. The space `F` may have any dimension. -/
theorem ConvexFun.exists_eq_iInf_prodMk (hf : ConvexFun Φ)
    (hlf : LowerSemicontinuous Φ) (hpf : IsProper Φ)
    (h : ∀ d, recessionFunction Φ (d, 0) ≤ 0 → recessionFunction Φ (-d, 0) ≤ 0) (y : F) :
    ∃ x, Φ (x, y) = ⨅ x, Φ (x, y) := by
  by_cases hy : ∃ x₀, Φ (x₀, y) < ⊤
  · obtain ⟨x₀, hx₀⟩ := hy
    -- `Φ (·, y)` has the directions of recession of `Φ` in `E × {0}`
    have hc : ConvexFun fun x ↦ Φ (x, y) := by
      change Convex ℝ (epigraph _)
      convert hf.affine_preimage (((LinearMap.inl ℝ E F).prodMap .id).toAffineMap
        + AffineMap.const ℝ (E × ℝ) ((0, y), 0)) using 1
      ext p
      simp
    have hl : LowerSemicontinuous fun x ↦ Φ (x, y) := hlf.comp (by fun_prop)
    have hp : IsProper fun x ↦ Φ (x, y) := ⟨fun x ↦ hpf.bot_lt _, x₀, hx₀⟩
    have hr : ∀ d, recessionFunction (fun x ↦ Φ (x, y)) d ≤ 0 ↔ recessionFunction Φ (d, 0) ≤ 0 :=
      fun d ↦ by
        rw [hc.recessionFunction_nonpos_iff hl hp (x := x₀) hx₀,
          hf.recessionFunction_nonpos_iff hlf hpf (x := (x₀, y)) hx₀]
        simp
    obtain ⟨x, -, hx⟩ := hc.exists_eq_iInf_image hl hp (0 : E →ₗ[ℝ] ℝ)
      (fun d _ hd ↦ (hr _).2 (h d ((hr d).1 hd))) (y := 0) ⟨0, rfl⟩
    exact ⟨x, by simpa using hx⟩
  · simp only [not_exists, not_lt, top_le_iff] at hy
    exact ⟨0, by simp [hy]⟩

omit [ProperSpace F] in
/-- Partial minimization preserves properness, special case of [R, Theorem 9.2][R], under the
condition of `ConvexAnalysis.ConvexFun.lowerSemicontinuous_iInf_prodMk`. The space `F` may have any
dimension. -/
theorem ConvexFun.isProper_iInf_prodMk (hf : ConvexFun Φ)
    (hlf : LowerSemicontinuous Φ) (hpf : IsProper Φ)
    (h : ∀ d, recessionFunction Φ (d, 0) ≤ 0 → recessionFunction Φ (-d, 0) ≤ 0) :
    IsProper fun y ↦ ⨅ x, Φ (x, y) := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hf.exists_eq_iInf_prodMk hlf hpf h y
    exact hx ▸ hpf.bot_lt _
  · obtain ⟨⟨x, y⟩, hx⟩ := hpf.nonempty_effectiveDomain
    exact ⟨y, (iInf_le (fun x ↦ Φ (x, y)) x).trans_lt hx⟩

/-- The recession function of `y ↦ ⨅ x, Φ (x, y)` is `e ↦ ⨅ d, rec Φ (d, e)`, special case of
[R, Theorem 9.2][R], under the condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_iInf_prodMk`. For polyhedral `Φ` no condition and no
finite dimension are needed (`ConvexAnalysis.IsPolyhedralFun.recessionFunction_iInf_prodMk`). -/
theorem ConvexFun.recessionFunction_iInf_prodMk (hf : ConvexFun Φ)
    (hlf : LowerSemicontinuous Φ) (hpf : IsProper Φ)
    (h : ∀ d, recessionFunction Φ (d, 0) ≤ 0 → recessionFunction Φ (-d, 0) ≤ 0) :
    recessionFunction (fun y ↦ ⨅ x, Φ (x, y)) = fun e ↦ ⨅ d, recessionFunction Φ (d, e) := by
  simpa only [LinearMap.snd_apply, iInf_snd_eq] using
    hf.recessionFunction_iInf_image hlf hpf (.snd ℝ E F) (condition_snd h)

end PartialMinimization

/-! ### Infimal convolution -/

section InfimalConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → EReal}

/-- The addition `(y, z) ↦ y + z` as a linear map. -/
private def addMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E × E →ₗ[ℝ] E :=
  LinearMap.fst ℝ E E + LinearMap.snd ℝ E E

private theorem iInf_add_eq (f g : E → EReal) (x : E) :
    ⨅ (p) (_ : addMap E p = x), f p.1 + g p.2 = infimalConvolution f g x := by
  refine le_antisymm (le_iInf fun y ↦ iInf₂_le (y, x - y) (add_sub_cancel y x))
    (le_iInf₂ fun p hp ↦ ?_)
  have : p.2 = x - p.1 := eq_sub_of_add_eq' hp
  rw [this]
  exact infimalConvolution_le f g x p.1

private theorem recessionFunction_fst (f : E → EReal) (p : E × E) :
    recessionFunction (fun p : E × E ↦ f p.1) p = recessionFunction f p.1 :=
  recessionFunction_comp_of_surjective (q := LinearMap.fst ℝ E E) Prod.fst_surjective p

private theorem recessionFunction_snd (g : E → EReal) (p : E × E) :
    recessionFunction (fun p : E × E ↦ g p.2) p = recessionFunction g p.2 :=
  recessionFunction_comp_of_surjective (q := LinearMap.snd ℝ E E) Prod.snd_surjective p

omit [NormedSpace ℝ E] in
private theorem isProper_fst (hf : IsProper f) : IsProper fun p : E × E ↦ f p.1 :=
  ⟨fun p ↦ hf.bot_lt p.1, hf.nonempty_effectiveDomain.elim fun x hx ↦ ⟨(x, 0), hx⟩⟩

omit [NormedSpace ℝ E] in
private theorem isProper_snd (hf : IsProper f) : IsProper fun p : E × E ↦ f p.2 :=
  ⟨fun p ↦ hf.bot_lt p.2, hf.nonempty_effectiveDomain.elim fun x hx ↦ ⟨(0, x), hx⟩⟩

private theorem isPolyhedralFun_snd (hg : IsPolyhedralFun g) :
    IsPolyhedralFun fun p : E × E ↦ g p.2 := by
  simpa using hg.comp_add_const (.snd ℝ E E) 0

private theorem condition_add
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g (-d)) :
    ∀ p, addMap E p = 0 → recessionFunction (fun p : E × E ↦ f p.1) p +
      recessionFunction (fun p : E × E ↦ g p.2) p ≤ 0 →
        recessionFunction (fun p : E × E ↦ f p.1) (-p) ≤
          recessionFunction (fun p : E × E ↦ g p.2) p := by
  simp only [recessionFunction_fst, recessionFunction_snd]
  rintro ⟨d, e⟩ (h0 : d + e = 0)
  obtain rfl := eq_neg_of_add_eq_zero_right h0
  exact h d

variable [ProperSpace E]

section Polyhedral

/-- **The infimal convolution of a closed and a polyhedral convex function is lower
semicontinuous**, variant of [R, Corollary 9.2.1][R] for a closed and a polyhedral function: if
`rec f d + rec g (-d) ≤ 0`, only `rec f (-d) ≤ rec g (-d)` is asked, and nothing of `rec g d`. The
condition of the book, `rec f (-d) + rec g d ≤ 0`, implies it, since `0 ≤ rec g d + rec g (-d)`. -/
theorem ConvexFun.lowerSemicontinuous_infimalConvolution_of_isPolyhedralFun (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g (-d)) :
    LowerSemicontinuous (ConvexAnalysis.infimalConvolution f g) := by
  have := (hf.comp_linearMap (.fst ℝ E E)).lowerSemicontinuous_iInf_image_add
    (hlf.comp continuous_fst) (isProper_fst hpf) (isPolyhedralFun_snd hg) (condition_add h)
  exact (funext (iInf_add_eq f g)) ▸ this

/-- The infimal convolution of a closed and a polyhedral convex function is proper, under the
condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_infimalConvolution_of_isPolyhedralFun`. -/
theorem ConvexFun.isProper_infimalConvolution_of_isPolyhedralFun (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g (-d)) :
    IsProper (ConvexAnalysis.infimalConvolution f g) := by
  have hpg : IsProper fun p : E × E ↦ g p.2 :=
    isProper_of_condition (isProper_fst hpf) (isPolyhedralFun_snd hg) (condition_add h)
  refine ⟨fun x ↦ iInf_add_eq f g x ▸ (hf.comp_linearMap (.fst ℝ E E)).bot_lt_iInf_image_add
    (hlf.comp continuous_fst) (isProper_fst hpf) (isPolyhedralFun_snd hg) (condition_add h) x, ?_⟩
  obtain ⟨x, hx⟩ := hpf.nonempty_effectiveDomain
  obtain ⟨p, hp⟩ := hpg.nonempty_effectiveDomain
  exact ⟨x + p.2, add_subset_effectiveDomain_infimalConvolution f g (add_mem_add hx hp)⟩

/-- The infimal convolution of a closed and a polyhedral convex function is attained at every point,
under the condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_infimalConvolution_of_isPolyhedralFun`. -/
theorem ConvexFun.exists_infimalConvolution_eq_add_of_isPolyhedralFun (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g (-d)) (x : E) :
    ∃ y, ConvexAnalysis.infimalConvolution f g x = f y + g (x - y) := by
  obtain ⟨p, hp, hx⟩ := (hf.comp_linearMap (.fst ℝ E E)).exists_eq_iInf_image_add
    (hlf.comp continuous_fst) (isProper_fst hpf) (isPolyhedralFun_snd hg) (condition_add h)
    (y := x) ⟨(x, 0), add_zero x⟩
  refine ⟨p.1, ?_⟩
  have hp' : x - p.1 = p.2 := (eq_sub_of_add_eq' hp).symm
  rw [← iInf_add_eq, hp']
  exact hx.symm

/-- The recession function of the infimal convolution of a closed and a polyhedral convex function
is the infimal convolution of the recession functions, under the condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_infimalConvolution_of_isPolyhedralFun`. -/
theorem ConvexFun.recessionFunction_infimalConvolution_of_isPolyhedralFun (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g (-d)) :
    recessionFunction (ConvexAnalysis.infimalConvolution f g) =
      ConvexAnalysis.infimalConvolution (recessionFunction f) (recessionFunction g) := by
  have hpg : IsProper fun p : E × E ↦ g p.2 :=
    isProper_of_condition (isProper_fst hpf) (isPolyhedralFun_snd hg) (condition_add h)
  obtain ⟨x, hx⟩ := hpf.nonempty_effectiveDomain
  obtain ⟨p, hp⟩ := hpg.nonempty_effectiveDomain
  have := (hf.comp_linearMap (.fst ℝ E E)).recessionFunction_iInf_image_add
    (hlf.comp continuous_fst) (isProper_fst hpf) (isPolyhedralFun_snd hg) (condition_add h)
    ⟨(x, p.2), EReal.add_lt_top hx.ne hp.ne⟩
  rw [← funext (iInf_add_eq f g), ← funext (iInf_add_eq (recessionFunction f) _)]
  refine this.trans (funext fun z ↦ iInf_congr fun p ↦ iInf_congr fun _ ↦ ?_)
  exact congrArg₂ _ (recessionFunction_fst f p) (recessionFunction_snd g p)

end Polyhedral

section Closed

omit [ProperSpace E] in
/-- The joint function `(y, z) ↦ f y + g z` with what the image theorems need. -/
private theorem joint (hf : ConvexFun f) (hlf : LowerSemicontinuous f) (hpf : IsProper f)
    (hg : ConvexFun g) (hlg : LowerSemicontinuous g) (hpg : IsProper g) :
    ConvexFun (fun p : E × E ↦ f p.1 + g p.2) ∧
      LowerSemicontinuous (fun p : E × E ↦ f p.1 + g p.2) ∧
      IsProper (fun p : E × E ↦ f p.1 + g p.2) ∧ ∀ p, recessionFunction
        (fun p : E × E ↦ f p.1 + g p.2) p = recessionFunction f p.1 + recessionFunction g p.2 := by
  obtain ⟨x, hx⟩ := hpf.nonempty_effectiveDomain
  obtain ⟨y, hy⟩ := hpg.nonempty_effectiveDomain
  have hf' : ConvexFun fun p : E × E ↦ f p.1 := hf.comp_linearMap (.fst ℝ E E)
  have hg' : ConvexFun fun p : E × E ↦ g p.2 := hg.comp_linearMap (.snd ℝ E E)
  have hlf' : LowerSemicontinuous fun p : E × E ↦ f p.1 := hlf.comp continuous_fst
  have hlg' : LowerSemicontinuous fun p : E × E ↦ g p.2 := hlg.comp continuous_snd
  refine ⟨hf'.add hg' fun p ↦ hpf.bot_lt p.1, LowerSemicontinuous.add_ereal hlf' hlg',
    ⟨fun p ↦ EReal.bot_lt_add_iff.2 ⟨hpf.bot_lt _, hpg.bot_lt _⟩, (x, y),
      EReal.add_lt_top hx.ne hy.ne⟩, fun p ↦ ?_⟩
  rw [hf'.recessionFunction_add hlf' (isProper_fst hpf) hg' hlg' (isProper_snd hpg)
    ⟨(x, y), hx, hy⟩, recessionFunction_fst, recessionFunction_snd]

omit [ProperSpace E] in
private theorem condition_joint
    (hr : ∀ p, recessionFunction (fun p : E × E ↦ f p.1 + g p.2) p =
      recessionFunction f p.1 + recessionFunction g p.2)
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) + recessionFunction g d ≤ 0) :
    ∀ p, addMap E p = 0 → recessionFunction (fun p : E × E ↦ f p.1 + g p.2) p ≤ 0 →
      recessionFunction (fun p : E × E ↦ f p.1 + g p.2) (-p) ≤ 0 := by
  simp only [hr]
  rintro ⟨d, e⟩ (h0 : d + e = 0)
  obtain rfl := eq_neg_of_add_eq_zero_right h0
  simpa using h d

/-- **The infimal convolution of two closed proper convex functions is lower semicontinuous**,
special case of [R, Corollary 9.2.1][R] for two functions, if `rec f d + rec g (-d) ≤ 0` implies
`rec f (-d) + rec g d ≤ 0`. In particular this holds if `rec f d + rec g (-d) > 0` for all `d ≠ 0`,
the condition of [R, Corollary 9.2.2][R]. -/
theorem ConvexFun.lowerSemicontinuous_infimalConvolution (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : ConvexFun g)
    (hlg : LowerSemicontinuous g) (hpg : IsProper g)
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) + recessionFunction g d ≤ 0) :
    LowerSemicontinuous (ConvexAnalysis.infimalConvolution f g) := by
  obtain ⟨h1, h2, h3, hr⟩ := joint hf hlf hpf hg hlg hpg
  exact funext (iInf_add_eq f g) ▸
    h1.lowerSemicontinuous_iInf_image h2 h3 (addMap E) (condition_joint hr h)

/-- The infimal convolution of two closed proper convex functions is proper, special case of
[R, Corollary 9.2.1][R], under the condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_infimalConvolution`. -/
theorem ConvexFun.isProper_infimalConvolution (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : ConvexFun g)
    (hlg : LowerSemicontinuous g) (hpg : IsProper g)
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) + recessionFunction g d ≤ 0) :
    IsProper (ConvexAnalysis.infimalConvolution f g) := by
  obtain ⟨h1, h2, h3, hr⟩ := joint hf hlf hpf hg hlg hpg
  exact funext (iInf_add_eq f g) ▸
    h1.isProper_iInf_image h2 h3 (addMap E) (condition_joint hr h)

/-- The infimal convolution of two closed proper convex functions is attained at every point,
special case of [R, Corollary 9.2.1][R], under the condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_infimalConvolution`. -/
theorem ConvexFun.exists_infimalConvolution_eq_add (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : ConvexFun g)
    (hlg : LowerSemicontinuous g) (hpg : IsProper g)
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) + recessionFunction g d ≤ 0) (x : E) :
    ∃ y, ConvexAnalysis.infimalConvolution f g x = f y + g (x - y) := by
  obtain ⟨h1, h2, h3, hr⟩ := joint hf hlf hpf hg hlg hpg
  obtain ⟨p, hp, hx⟩ := h1.exists_eq_iInf_image h2 h3 (addMap E) (condition_joint hr h) (y := x)
    ⟨(x, 0), add_zero x⟩
  refine ⟨p.1, ?_⟩
  have hp' : x - p.1 = p.2 := (eq_sub_of_add_eq' hp).symm
  rw [← iInf_add_eq, hp']
  exact hx.symm

/-- The recession function of an infimal convolution is the infimal convolution of the recession
functions, special case of [R, Corollary 9.2.1][R], under the condition of
`ConvexAnalysis.ConvexFun.lowerSemicontinuous_infimalConvolution`. -/
theorem ConvexFun.recessionFunction_infimalConvolution (hf : ConvexFun f)
    (hlf : LowerSemicontinuous f) (hpf : IsProper f) (hg : ConvexFun g)
    (hlg : LowerSemicontinuous g) (hpg : IsProper g)
    (h : ∀ d, recessionFunction f d + recessionFunction g (-d) ≤ 0 →
      recessionFunction f (-d) + recessionFunction g d ≤ 0) :
    recessionFunction (ConvexAnalysis.infimalConvolution f g) =
      ConvexAnalysis.infimalConvolution (recessionFunction f) (recessionFunction g) := by
  obtain ⟨h1, h2, h3, hr⟩ := joint hf hlf hpf hg hlg hpg
  have := h1.recessionFunction_iInf_image h2 h3 (addMap E) (condition_joint hr h)
  rw [← funext (iInf_add_eq f g), ← funext (iInf_add_eq (recessionFunction f) _), this]
  exact funext fun z ↦ iInf_congr fun p ↦ iInf_congr fun _ ↦ hr p

end Closed

end InfimalConvolution

/-! ### Infimal convolution of finitely many functions -/

section Family

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Fintype ι]
  {f : ι → E → EReal}

omit [ProperSpace E] in
private theorem family (hf : ∀ i, ConvexFun (f i)) (hl : ∀ i, LowerSemicontinuous (f i))
    (hp : ∀ i, IsProper (f i)) :
    ConvexFun (fun z : ι → E ↦ ∑ i, f i (z i)) ∧
      LowerSemicontinuous (fun z : ι → E ↦ ∑ i, f i (z i)) ∧
      IsProper (fun z : ι → E ↦ ∑ i, f i (z i)) ∧ ∀ z, recessionFunction
        (fun z : ι → E ↦ ∑ i, f i (z i)) z = ∑ i, recessionFunction (f i) (z i) := by
  classical
  choose z hz using fun i ↦ (hp i).nonempty_effectiveDomain
  have hc : ∀ i ∈ Finset.univ, ConvexFun fun z : ι → E ↦ f i (z i) :=
    fun i _ ↦ (hf i).comp_linearMap (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i)
  have hl' : ∀ i ∈ Finset.univ, LowerSemicontinuous fun z : ι → E ↦ f i (z i) :=
    fun i _ ↦ (hl i).comp (continuous_apply i)
  have hp' : ∀ i ∈ Finset.univ, IsProper fun z : ι → E ↦ f i (z i) :=
    fun i _ ↦ ⟨fun z ↦ (hp i).bot_lt _, z, hz i⟩
  refine ⟨?_, lowerSemicontinuous_sum_ereal hl', ⟨fun w ↦ ?_, z, sum_lt_top fun i _ ↦ hz i⟩,
    fun w ↦ ?_⟩
  · simpa only [Finset.sum_fn] using ConvexFun.sum hc fun i hi ↦ (hp' i hi).bot_lt
  · simpa only [Finset.sum_apply] using
      bot_lt_sum_apply (f := fun i (z : ι → E) ↦ f i (z i)) (s := Finset.univ) (x := w)
        fun i _ ↦ (hp i).bot_lt (w i)
  · rw [ConvexFun.recessionFunction_sum hc hl' hp' ⟨z, fun i _ ↦ hz i⟩]
    exact Finset.sum_congr rfl fun i _ ↦
      recessionFunction_comp_of_surjective (q := LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i)
        (Function.surjective_eval i) w

/-- The addition of a finite family as a linear map. -/
private def sumLin (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ι → E) →ₗ[ℝ] E := ∑ i, LinearMap.proj i

omit [ProperSpace E] in
private theorem sumLin_apply (z : ι → E) : sumLin ι E z = ∑ i, z i := by simp [sumLin]

/-- **The infimal convolution of finitely many closed proper convex functions is lower
semicontinuous**, part of [R, Corollary 9.2.1][R], if for all `z` with sum `0` and
`∑ i, rec (f i) (z i) ≤ 0` also `∑ i, rec (f i) (-z i) ≤ 0`. The index set may be empty: the
function is then the indicator of `{0}`. -/
theorem lowerSemicontinuous_iInf_sum (hf : ∀ i, ConvexFun (f i))
    (hl : ∀ i, LowerSemicontinuous (f i)) (hp : ∀ i, IsProper (f i))
    (h : ∀ z : ι → E, ∑ i, z i = 0 → ∑ i, recessionFunction (f i) (z i) ≤ 0 →
      ∑ i, recessionFunction (f i) (-z i) ≤ 0) :
    LowerSemicontinuous fun x ↦ ⨅ (z : ι → E) (_ : ∑ i, z i = x), ∑ i, f i (z i) := by
  obtain ⟨h1, h2, h3, hr⟩ := family hf hl hp
  simpa only [sumLin_apply] using h1.lowerSemicontinuous_iInf_image h2 h3 (sumLin ι E)
    (by simpa only [hr, sumLin_apply, Pi.neg_apply] using h)

/-- The infimal convolution of finitely many closed proper convex functions is proper, part of
[R, Corollary 9.2.1][R], under the condition of `ConvexAnalysis.lowerSemicontinuous_iInf_sum`. -/
theorem isProper_iInf_sum (hf : ∀ i, ConvexFun (f i))
    (hl : ∀ i, LowerSemicontinuous (f i)) (hp : ∀ i, IsProper (f i))
    (h : ∀ z : ι → E, ∑ i, z i = 0 → ∑ i, recessionFunction (f i) (z i) ≤ 0 →
      ∑ i, recessionFunction (f i) (-z i) ≤ 0) :
    IsProper fun x ↦ ⨅ (z : ι → E) (_ : ∑ i, z i = x), ∑ i, f i (z i) := by
  obtain ⟨h1, h2, h3, hr⟩ := family hf hl hp
  simpa only [sumLin_apply] using h1.isProper_iInf_image h2 h3 (sumLin ι E)
    (by simpa only [hr, sumLin_apply, Pi.neg_apply] using h)

/-- The infimal convolution of finitely many closed proper convex functions is attained at every
point, part of [R, Corollary 9.2.1][R], under the condition of
`ConvexAnalysis.lowerSemicontinuous_iInf_sum`. The index set must be nonempty: the empty sum is
`0`, so no family has another sum. -/
theorem exists_eq_iInf_sum [Nonempty ι] (hf : ∀ i, ConvexFun (f i))
    (hl : ∀ i, LowerSemicontinuous (f i)) (hp : ∀ i, IsProper (f i))
    (h : ∀ z : ι → E, ∑ i, z i = 0 → ∑ i, recessionFunction (f i) (z i) ≤ 0 →
      ∑ i, recessionFunction (f i) (-z i) ≤ 0) (x : E) :
    ∃ z : ι → E, ∑ i, z i = x ∧
      ∑ i, f i (z i) = ⨅ (z : ι → E) (_ : ∑ i, z i = x), ∑ i, f i (z i) := by
  classical
  obtain ⟨h1, h2, h3, hr⟩ := family hf hl hp
  simpa only [sumLin_apply] using h1.exists_eq_iInf_image h2 h3 (sumLin ι E)
    (by simpa only [hr, sumLin_apply, Pi.neg_apply] using h) (y := x)
    ⟨Pi.single (Classical.arbitrary ι) x, by simp [sumLin_apply]⟩

/-- The recession function of the infimal convolution of finitely many closed proper convex
functions is the infimal convolution of the recession functions, part of [R, Corollary 9.2.1][R],
under the condition of `ConvexAnalysis.lowerSemicontinuous_iInf_sum`. -/
theorem recessionFunction_iInf_sum (hf : ∀ i, ConvexFun (f i))
    (hl : ∀ i, LowerSemicontinuous (f i)) (hp : ∀ i, IsProper (f i))
    (h : ∀ z : ι → E, ∑ i, z i = 0 → ∑ i, recessionFunction (f i) (z i) ≤ 0 →
      ∑ i, recessionFunction (f i) (-z i) ≤ 0) :
    recessionFunction (fun x ↦ ⨅ (z : ι → E) (_ : ∑ i, z i = x), ∑ i, f i (z i)) =
      fun x ↦ ⨅ (z : ι → E) (_ : ∑ i, z i = x), ∑ i, recessionFunction (f i) (z i) := by
  obtain ⟨h1, h2, h3, hr⟩ := family hf hl hp
  simpa only [sumLin_apply, hr] using h1.recessionFunction_iInf_image h2 h3 (sumLin ι E)
    (by simpa only [hr, sumLin_apply, Pi.neg_apply] using h)

end Family

end ConvexAnalysis
