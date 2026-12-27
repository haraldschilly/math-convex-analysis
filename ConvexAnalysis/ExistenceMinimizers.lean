/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ClosednessFunctions
public import ConvexAnalysis.HoffmanBound

/-!
# Existence of minimizers over closed convex and polyhedral sets

A lower semicontinuous convex function on a finite-dimensional space attains its infimum over a
closed convex set if they have no common direction of recession. Over a polyhedral set it suffices
that the function is constant along the common directions of recession.

## Main statements

For real valued functions, with conditions on the function values:
* `ConvexAnalysis.ConvexOn.exists_isMinOn_of_isClosed`: over a closed convex set `C`, if `φ`
  increases somewhere in `C` along every `d ∈ rec C`, `d ≠ 0`;
* `ConvexAnalysis.ConvexOn.exists_isMinOn_of_isPolyhedralSet`: over a polyhedral set `P`, if `φ` is
  constant on `P` along every `d ∈ rec P` along which it never increases;
  `ConvexAnalysis.ConvexOn.exists_isMinOn_of_isPolyhedralSet_of_le`: if `φ` is bounded below on `P`
  and affine along these directions;
* `ConvexAnalysis.ConvexOn.exists_isMinOn_inter`: over the intersection `P ∩ C`, which contains the
  first two results;
* `ConvexAnalysis.ConvexOn.exists_isMinOn_comp_of_isPolyhedralSet`: for `x ↦ φ (L x)` with a linear
  map `L`;
* `ConvexAnalysis.LowerSemicontinuousOn.exists_isMinOn_of_isBounded` and
  `ConvexAnalysis.IsPolyhedralSet.exists_isMinOn_comp_of_isBounded`: if one sublevel set is nonempty
  and bounded, no condition on directions and no convexity is needed.

For extended real valued functions, with conditions on the recession function:
* `ConvexAnalysis.ConvexFun.exists_isMinOn_of_isClosed` and
  `ConvexAnalysis.ConvexFun.exists_isMinOn_of_isPolyhedralSet`: the two parts of
  [R, Theorem 27.3][R]; `ConvexAnalysis.ConvexFun.exists_isMinOn_inter`: **both at once**, for the
  intersection of a polyhedral and a closed convex set;
* `ConvexAnalysis.ConvexFun.exists_isMinOn_setOf_forall_le`: under constraints `g i x ≤ 0`, any
  number of them, finitely many of them polyhedral;
* `ConvexAnalysis.ConvexFun.exists_isMinOn_of_isPolyhedralSet_of_le`: over polyhedral sets on which
  the function is bounded below, if it is affine along its directions of recession;
* `ConvexAnalysis.ConvexFun.exists_isMinOn_add_of_isPolyhedralFun` and
  `ConvexAnalysis.ConvexFun.exists_isMinOn_add_of_isPolyhedralFun_of_le`: for sums with a polyhedral
  function;
* `ConvexAnalysis.ConvexFun.exists_isMinOn_of_recessionFunction_nonpos_imp`: over the whole space.

## Implementation notes

The minimum of `f + g` is the image of `f + g` under the map `0`, so the first result is a case of
`ConvexAnalysis.ConvexFun.exists_eq_iInf_image_add`; the results on sets take indicators for `g` or
add them to `f`. The book proves the polyhedral case with Helly's theorem instead.

Finite dimension is stated as `[ProperSpace E]`, as in the rest of the library; Lean finds this
instance for every normed space with `[FiniteDimensional ℝ E]`.

For a real valued `φ` that is convex on `P` only, `φ + ι_P` does not satisfy the condition of the
polyhedral case. Here we divide by the span of the directions of constancy: `φ` is a function on the
image of `P` in the quotient, which is polyhedral, and there no direction of recession is left. A
closed convex set `C` whose lineality space contains these directions passes to the quotient. That
this function is lower semicontinuous follows from Hoffman's bound
(`ConvexAnalysis.exists_hoffman_of_eq`): a fiber close to `x ∈ P` contains a point of `P` close to
`x`.

The sets must be nonempty. A function may be `⊤` on the set; then every point is a minimizer. The
recession function is the one of the library, which agrees with the book for proper functions, and
all `f` are proper.

Finite dimension cannot be dropped: `x ↦ ‖T x - v‖` with a continuous linear operator `T` on `ℓ²`
and a point `v` in the closure of its range, but not in the range, is constant along its directions
of recession and has no minimizer (`verify/NonVacuity.lean`).

ReasBook (<https://github.com/optpku/ReasBook>) proves [R, Theorems 27.1 to 27.3][R] and the
corollaries on `Fin n → ℝ`. Nothing is adapted from it. Mathlib has no such criterion (searched
2026-12-27).

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 27.

## Tags

existence of minimizers, convex function, recession cone, recession function, polyhedral set,
constrained minimization
-/

@[expose] public section

open Set Filter Topology Module Bornology

namespace ConvexAnalysis

/-! ### Extended real valued functions -/

section EReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {f g : E → EReal} {P C : Set E}

/-- **A closed plus a polyhedral convex function attains its infimum**, more general than
[R, Theorem 27.3][R], which is the case of the indicator of a polyhedral set: here `f` is a proper
lower semicontinuous convex function on a finite-dimensional space, `g` is polyhedral, and
`rec f d + rec g d ≤ 0` implies `rec f (-d) ≤ rec g d`. If the domains do not meet, `f + g` is the
constant `⊤` and every point is a minimizer. -/
theorem ConvexFun.exists_isMinOn_add_of_isPolyhedralFun (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ recessionFunction g d) :
    ∃ z, IsMinOn (fun x ↦ f x + g x) univ z := by
  obtain ⟨z, -, hz⟩ := hf.exists_eq_iInf_image_add hlsc hp hg (A := (0 : E →ₗ[ℝ] ℝ))
    (fun d _ ↦ h d) (y := 0) ⟨0, rfl⟩
  exact ⟨z, fun x _ ↦ hz.trans_le (iInf₂_le (f := fun x (_ : (0 : E →ₗ[ℝ] ℝ) x = 0) ↦ f x + g x)
    x rfl)⟩

/-- **A closed plus a polyhedral convex function attains its infimum if it is bounded below**, more
general than [R, Corollary 27.3.1][R], which is the case of the indicator of a polyhedral set
(`ConvexAnalysis.ConvexFun.exists_isMinOn_of_isPolyhedralSet_of_le`). The condition: `f` is affine,
`rec f (-d) ≤ -rec f d`, along the directions with finite `rec f d` in which `f + g` recedes. Convex
quadratic functions have this property for every `g`; for these see also
`ConvexAnalysis.IsPolyhedralFun.exists_isMinOn_quadratic_add`. It does not suffice to consider the
`d` with `rec f d ≤ 0`: for `f x = √(1 + x²)` there are none except `0`, but `√(1 + x²) - x` is
positive and has no minimizer. -/
theorem ConvexFun.exists_isMinOn_add_of_isPolyhedralFun_of_le (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hg : IsPolyhedralFun g)
    (h : ∀ d, recessionFunction f d < ⊤ → recessionFunction f d + recessionFunction g d ≤ 0 →
      recessionFunction f (-d) ≤ -recessionFunction f d)
    {m : ℝ} (hm : ∀ x, (m : EReal) ≤ f x + g x) :
    ∃ z, IsMinOn (fun x ↦ f x + g x) univ z := by
  by_cases hx : ∃ x, f x + g x < ⊤
  swap
  · push Not at hx
    exact ⟨0, fun x _ ↦ le_top.trans (hx x)⟩
  obtain ⟨x, hx⟩ := hx
  have hxf : f x < ⊤ := lt_top_iff_ne_top.2 fun h ↦ by
    simp [h, EReal.top_add_of_ne_bot (hg.bot_lt x).ne'] at hx
  have hxg : g x < ⊤ := lt_top_iff_ne_top.2 fun h ↦ by
    simp [h, EReal.add_top_of_ne_bot (hp.ne_bot x)] at hx
  have hpg : IsProper g := ⟨hg.bot_lt, x, hxg⟩
  have hps : IsProper fun x ↦ f x + g x :=
    ⟨fun y ↦ (EReal.bot_lt_coe m).trans_le (hm y), x, hx⟩
  refine hf.exists_isMinOn_add_of_isPolyhedralFun hlsc hp hg fun d hd ↦ ?_
  have h0 := hps.recessionFunction_nonneg hm d
  rw [hf.recessionFunction_add hlsc hp hg.convexFun hg.lowerSemicontinuous hpg ⟨x, hxf, hxg⟩] at h0
  have hfb := (hp.bot_lt_recessionFunction d).ne'
  have hgb := (hpg.bot_lt_recessionFunction d).ne'
  have hft : recessionFunction f d ≠ ⊤ := fun h ↦ by
    simp [h, EReal.top_add_of_ne_bot hgb] at hd
  refine (h d (lt_top_iff_ne_top.2 hft) hd).trans ?_
  rw [← zero_sub]
  exact EReal.sub_le_of_le_add' h0

/-- **Existence of minimizers over the intersection of a polyhedral and a closed convex set**, more
general than [R, Theorem 27.3][R]: a proper lower semicontinuous convex function `f` on a
finite-dimensional space attains its infimum over the nonempty set `P ∩ C` if every common direction
of recession `d` of `P`, `C` and `f` is a lineality direction of `C` and a direction of constancy of
`f`. Nothing is asked of `-d ∈ rec P`. The function may be `⊤` on `P ∩ C`; then every point of the
set is a minimizer. -/
theorem ConvexFun.exists_isMinOn_inter (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (hP : IsPolyhedralSet P) (hC : Convex ℝ C) (hCc : IsClosed C)
    (hne : (P ∩ C).Nonempty)
    (h : ∀ d ∈ recessionCone P, d ∈ recessionCone C → recessionFunction f d ≤ 0 →
      recessionFunction f (-d) ≤ 0 ∧ -d ∈ recessionCone C) :
    ∃ z ∈ P ∩ C, IsMinOn f (P ∩ C) z := by
  by_cases hx : ∃ x ∈ P ∩ C, f x < ⊤
  swap
  · push Not at hx
    exact hne.imp fun z hz ↦ ⟨hz, fun x hx' ↦ le_top.trans (hx x hx')⟩
  obtain ⟨x, ⟨hxP, hxC⟩, hx⟩ := hx
  have hCf := convexFun_convexIndicator_iff.2 hC
  have hCl := lowerSemicontinuous_convexIndicator_iff.2 hCc
  have hv : ∀ y ∈ P ∩ C, f y + convexIndicator C y + convexIndicator P y = f y := fun y hy ↦ by
    rw [convexIndicator_of_mem hy.1, convexIndicator_of_mem hy.2, add_zero, add_zero]
  have hrec := hf.recessionFunction_add_convexIndicator hlsc hp hC hCc ⟨x, hx, hxC⟩
  obtain ⟨z, hz⟩ := (hf.add hCf hp.bot_lt).exists_isMinOn_add_of_isPolyhedralFun
    (LowerSemicontinuous.add_ereal hlsc hCl)
    ⟨fun y ↦ EReal.bot_lt_add_iff.2 ⟨hp.bot_lt y, (convexIndicator_ne_bot C y).bot_lt⟩, x, by
      simpa [mem_effectiveDomain, convexIndicator_of_mem hxC] using hx⟩
    hP.isPolyhedralFun_convexIndicator fun d hd ↦ by
      change recessionFunction (fun x ↦ f x + convexIndicator C x) d + _ ≤ 0 at hd
      change recessionFunction (fun x ↦ f x + convexIndicator C x) (-d) ≤ _
      rw [recessionFunction_convexIndicator ⟨x, hxP⟩, hrec] at hd ⊢
      have hdC : d ∈ recessionCone C := by
        by_contra hdC
        rw [convexIndicator_of_notMem hdC, EReal.add_top_of_ne_bot
          (hp.bot_lt_recessionFunction d).ne',
          EReal.top_add_of_ne_bot (convexIndicator_ne_bot (recessionCone P) d)] at hd
        exact absurd hd EReal.zero_lt_top.not_ge
      rw [convexIndicator_of_mem hdC, add_zero] at hd
      have hdP : d ∈ recessionCone P := by
        by_contra hdP
        simp [convexIndicator_of_notMem hdP, EReal.add_top_of_ne_bot
          (hp.bot_lt_recessionFunction d).ne'] at hd
      rw [convexIndicator_of_mem hdP, add_zero] at hd
      rw [convexIndicator_of_mem hdP]
      obtain ⟨h1, h2⟩ := h d hdP hdC hd
      rwa [convexIndicator_of_mem h2, add_zero]
  have hzx : f z + convexIndicator C z + convexIndicator P z ≤ f x :=
    (hz (mem_univ x)).trans_eq (hv x ⟨hxP, hxC⟩)
  have hzC : z ∈ C := by
    by_contra hzC
    rw [convexIndicator_of_notMem hzC, EReal.add_top_of_ne_bot (hp.bot_lt z).ne',
      EReal.top_add_of_ne_bot (convexIndicator_ne_bot P z)] at hzx
    exact hzx.not_gt hx
  have hzP : z ∈ P := by
    by_contra hzP
    rw [convexIndicator_of_notMem hzP, convexIndicator_of_mem hzC, add_zero,
      EReal.add_top_of_ne_bot (hp.bot_lt z).ne'] at hzx
    exact hzx.not_gt hx
  exact ⟨z, ⟨hzP, hzC⟩, fun y hy ↦
    ((hv z ⟨hzP, hzC⟩).symm.trans_le (hz (mem_univ y))).trans_eq (hv y hy)⟩

/-- **Existence of minimizers over a closed convex set**, part of [R, Theorem 27.3][R]: a proper
lower semicontinuous convex function `f` on a finite-dimensional space attains its infimum over a
nonempty closed convex set `C` if they have no common direction of recession: `rec f d > 0` for
every `d ∈ rec C`, `d ≠ 0`. By `ConvexAnalysis.IsProper.recessionFunction_pos_iff` this says that
`f x < f (x + d)` for some `x`. For real valued functions see
`ConvexAnalysis.ConvexOn.exists_isMinOn_of_isClosed`. If `C` contains lines along which `f` is
constant, use `ConvexAnalysis.ConvexFun.exists_isMinOn_inter` with `P = univ`. -/
theorem ConvexFun.exists_isMinOn_of_isClosed (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (hC : Convex ℝ C) (hCc : IsClosed C) (hne : C.Nonempty)
    (h : ∀ d ∈ recessionCone C, d ≠ 0 → 0 < recessionFunction f d) : ∃ z ∈ C, IsMinOn f C z := by
  simpa only [univ_inter] using hf.exists_isMinOn_inter hlsc hp isPolyhedralSet_univ hC hCc
    (by rwa [univ_inter]) fun d _ hd hd0 ↦ by
      obtain rfl : d = 0 := by_contra fun h0 ↦ (h d hd h0).not_ge hd0
      simpa using And.intro hd0 hd

/-- **Existence of minimizers over a polyhedral set**, part of [R, Theorem 27.3][R]: a proper lower
semicontinuous convex function `f` on a finite-dimensional space attains its infimum over a nonempty
polyhedral set `P` if every common direction of recession is a direction of constancy of `f`: for
`d ∈ rec P`, `rec f d ≤ 0` implies `rec f (-d) ≤ 0`. For real valued functions see
`ConvexAnalysis.ConvexOn.exists_isMinOn_of_isPolyhedralSet`, where convexity is needed on `P`
only. -/
theorem ConvexFun.exists_isMinOn_of_isPolyhedralSet (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hP : IsPolyhedralSet P) (hne : P.Nonempty)
    (h : ∀ d ∈ recessionCone P, recessionFunction f d ≤ 0 → recessionFunction f (-d) ≤ 0) :
    ∃ z ∈ P, IsMinOn f P z := by
  simpa only [inter_univ] using hf.exists_isMinOn_inter hlsc hp hP convex_univ isClosed_univ
    (by rwa [inter_univ]) fun d hd _ hd0 ↦ ⟨h d hd hd0, by simp⟩

/-- **Existence of minimizers when every direction of recession is a direction of constancy**
[R, Theorem 27.1(b)][R]: in finite dimension, a proper lower semicontinuous convex function `f`
such that `rec f d ≤ 0` implies `rec f (-d) ≤ 0` has a minimizer. The hypothesis holds in particular
if `rec f ≥ 0` and `rec f d = 0` implies `rec f (-d) = 0`. -/
theorem ConvexFun.exists_isMinOn_of_recessionFunction_nonpos_imp (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f)
    (h : ∀ d, recessionFunction f d ≤ 0 → recessionFunction f (-d) ≤ 0) :
    ∃ z, IsMinOn f univ z := by
  obtain ⟨z, -, hz⟩ := hf.exists_isMinOn_of_isPolyhedralSet hlsc hp isPolyhedralSet_univ
    univ_nonempty fun d _ ↦ h d
  exact ⟨z, hz⟩

/-- **A convex function that is affine along its directions of recession attains its infimum over
every polyhedral set on which it is bounded below** [R, Corollary 27.3.1][R]. The condition
`rec f (-d) ≤ -rec f d` is asked only for the `d ∈ rec P` with `rec f d ≤ 0`; it holds for convex
quadratic functions. For polyhedral `f` no condition is needed
(`ConvexAnalysis.IsPolyhedralFun.exists_isMinOn_of_isPolyhedralSet`). -/
theorem ConvexFun.exists_isMinOn_of_isPolyhedralSet_of_le (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hP : IsPolyhedralSet P) (hne : P.Nonempty)
    (h : ∀ d ∈ recessionCone P, recessionFunction f d ≤ 0 →
      recessionFunction f (-d) ≤ -recessionFunction f d)
    {m : ℝ} (hm : ∀ x ∈ P, (m : EReal) ≤ f x) : ∃ z ∈ P, IsMinOn f P z := by
  by_cases hx : ∃ x ∈ P, f x < ⊤
  swap
  · push Not at hx
    exact hne.imp fun z hz ↦ ⟨hz, fun x hx' ↦ le_top.trans (hx x hx')⟩
  obtain ⟨x, hxP, hx⟩ := hx
  have hv : ∀ y ∈ P, f y + convexIndicator P y = f y := fun y hy ↦ by
    rw [convexIndicator_of_mem hy, add_zero]
  have hv' : ∀ y ∉ P, f y + convexIndicator P y = ⊤ := fun y hy ↦ by
    rw [convexIndicator_of_notMem hy, EReal.add_top_of_ne_bot (hp.ne_bot y)]
  obtain ⟨z, hz⟩ := hf.exists_isMinOn_add_of_isPolyhedralFun_of_le hlsc hp
    hP.isPolyhedralFun_convexIndicator (m := m) (fun d _ hd0 ↦ by
      rw [recessionFunction_convexIndicator hne] at hd0
      by_cases hd : d ∈ recessionCone P
      · exact h d hd (by simpa [convexIndicator_of_mem hd] using hd0)
      · simp [convexIndicator_of_notMem hd,
          EReal.add_top_of_ne_bot (hp.bot_lt_recessionFunction d).ne'] at hd0) fun y ↦ by
      by_cases hy : y ∈ P
      · exact (hm y hy).trans_eq (hv y hy).symm
      · exact le_top.trans_eq (hv' y hy).symm
  have hzP : z ∈ P := by
    by_contra hzP
    exact ((hv' z hzP).symm.trans_le ((hz (mem_univ x)).trans_eq (hv x hxP))).not_gt hx
  exact ⟨z, hzP, fun y hy ↦ ((hv z hzP).symm.trans_le (hz (mem_univ y))).trans_eq (hv y hy)⟩

/-- **Existence of minimizers under convex constraints** `g i x ≤ 0` [R, Corollary 27.3.3][R]: the
index set may be infinite, finitely many `g i`, `i ∈ J`, are polyhedral, the other ones and `f` are
proper, lower semicontinuous and convex, and there is a feasible point. The infimum of `f` is
attained if every direction of recession `d` common to `f` and all `g i` is a direction of constancy
of `f` and of the `g i` with `i ∉ J`. In particular this holds if there is no common direction of
recession except `0`. -/
theorem ConvexFun.exists_isMinOn_setOf_forall_le {ι : Type*} {g : ι → E → EReal} {J : Set ι}
    (hf : ConvexFun f) (hlsc : LowerSemicontinuous f) (hp : IsProper f) (hJ : J.Finite)
    (hg : ∀ i ∈ J, IsPolyhedralFun (g i))
    (hg' : ∀ i ∉ J, ConvexFun (g i) ∧ LowerSemicontinuous (g i) ∧ IsProper (g i))
    (hne : ∃ x, ∀ i, g i x ≤ 0)
    (h : ∀ d, recessionFunction f d ≤ 0 → (∀ i, recessionFunction (g i) d ≤ 0) →
      recessionFunction f (-d) ≤ 0 ∧ ∀ i ∉ J, recessionFunction (g i) (-d) ≤ 0) :
    ∃ z ∈ {x | ∀ i, g i x ≤ 0}, IsMinOn f {x | ∀ i, g i x ≤ 0} z := by
  obtain ⟨x, hx⟩ := hne
  have hcc : ∀ i, ConvexFun (g i) ∧ LowerSemicontinuous (g i) ∧ IsProper (g i) := fun i ↦ by
    by_cases hi : i ∈ J
    · exact ⟨(hg i hi).convexFun, (hg i hi).lowerSemicontinuous, (hg i hi).bot_lt, x,
        (hx i).trans_lt EReal.zero_lt_top⟩
    · exact hg' i hi
  have hcv : ∀ i, Convex ℝ {x | g i x ≤ 0} := fun i ↦ by
    simpa using (hcc i).1.convex_setOf_le_coe 0
  have hcl : ∀ i, IsClosed {x | g i x ≤ 0} := fun i ↦ (hcc i).2.1.isClosed_preimage 0
  have hr : ∀ i, recessionCone {x | g i x ≤ 0} = {d | recessionFunction (g i) d ≤ 0} := fun i ↦ by
    simpa using (hcc i).1.recessionCone_setOf_le (hcc i).2.1 (hcc i).2.2 (α := 0) (x := x)
      (by simpa using hx i)
  have e : {x | ∀ i, g i x ≤ 0} =
      (⋂ i ∈ J, {x | g i x ≤ 0}) ∩ ⋂ i : {i // i ∉ J}, {x | g i x ≤ 0} := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall, ← forall_and]
    exact forall_congr' fun i ↦ by tauto
  have hrP : ∀ d ∈ recessionCone (⋂ i ∈ J, {x | g i x ≤ 0}), ∀ i ∈ J,
      recessionFunction (g i) d ≤ 0 := fun d hd i hi ↦ by
    have := Convex.recessionCone_mono (hcv i) (hcl i) (convex_iInter₂ fun i _ ↦ hcv i)
      (iInter₂_subset i hi) ⟨x, mem_iInter₂.2 fun i _ ↦ hx i⟩ hd
    rwa [hr] at this
  have hrC : recessionCone (⋂ i : {i // i ∉ J}, {x | g i x ≤ 0}) =
      ⋂ i : {i // i ∉ J}, {d | recessionFunction (g i) d ≤ 0} := by
    exact (Convex.recessionCone_iInter (C := fun i : {i // i ∉ J} ↦ {x | g i x ≤ 0})
      (fun i ↦ hcv i) (fun i ↦ hcl i) ⟨x, mem_iInter.2 fun i ↦ hx i⟩).trans
        (iInter_congr fun i ↦ hr i)
  rw [e]
  refine hf.exists_isMinOn_inter hlsc hp
    (.biInter hJ fun i hi ↦ by simpa using (hg i hi).isPolyhedralSet_setOf_le 0)
    (convex_iInter fun i ↦ hcv i) (isClosed_iInter fun i ↦ hcl i)
    ⟨x, mem_iInter₂.2 fun i _ ↦ hx i, mem_iInter.2 fun i ↦ hx i⟩ fun d hdP hdC hd ↦ ?_
  rw [hrC] at hdC ⊢
  obtain ⟨h1, h2⟩ := h d hd fun i ↦ by
    by_cases hi : i ∈ J
    · exact hrP d hdP i hi
    · exact mem_iInter.1 hdC ⟨i, hi⟩
  exact ⟨h1, mem_iInter.2 fun i ↦ h2 i i.2⟩

/-- **Existence of minimizers of `f ∘ L` over a polyhedral set**, more general than
[R, Theorem 27.3][R]: only the range of the linear map `L` must be finite-dimensional, so the
polyhedral set `S` may lie in any space. If `f` has no direction of recession, the condition holds
for every `S` and every `L`. -/
theorem ConvexFun.exists_isMinOn_comp_of_isPolyhedralSet {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {S : Set X} (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (L : X →ₗ[ℝ] E) (hS : IsPolyhedralSet S) (hne : S.Nonempty)
    (h : ∀ d ∈ recessionCone S, recessionFunction f (L d) ≤ 0 → recessionFunction f (-L d) ≤ 0) :
    ∃ z ∈ S, IsMinOn (fun x ↦ f (L x)) S z := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  obtain ⟨_, ⟨z, hz, rfl⟩, hmin⟩ := hf.exists_isMinOn_of_isPolyhedralSet hlsc hp (hS.image L)
    (hne.image L) fun d hd ↦ by
      rw [hS.recessionCone_image hne] at hd
      obtain ⟨d, hd, rfl⟩ := hd
      exact h d hd
  exact ⟨z, hz, fun x hx ↦ hmin (mem_image_of_mem L hx)⟩

end EReal

/-! ### Real valued functions -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} {P C : Set E}

/-- **Existence of minimizers of a real valued convex function over a closed convex set**, variant
of [R, Theorem 27.3][R] with a condition that can be checked on `φ`: for every direction `d ≠ 0` of
recession of `C`, the function `φ` increases somewhere along `d`, that is, `φ x < φ (x + t d)` for
some `x ∈ C` and `t ≥ 0`. Convexity and lower semicontinuity are needed on `C` only; the values of
`φ` outside of `C` do not matter. A bounded `C` has no such directions. -/
theorem ConvexOn.exists_isMinOn_of_isClosed [ProperSpace E] (hφ : ConvexOn ℝ C φ)
    (hlsc : LowerSemicontinuousOn φ C) (hCc : IsClosed C) (hne : C.Nonempty)
    (h : ∀ d ∈ recessionCone C, d ≠ 0 → ∃ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ φ x < φ (x + t • d)) :
    ∃ z ∈ C, IsMinOn φ C z := by
  set F : E → EReal := (fun x ↦ (φ x : EReal)) + convexIndicator C
  have hF : ∀ x ∈ C, F x = φ x := fun x hx ↦ by simp [F, convexIndicator_of_mem hx]
  have hFt : ∀ x ∉ C, F x = ⊤ := fun x hx ↦ by simp [F, convexIndicator_of_notMem hx]
  have hf : ConvexFun F := convexFun_coe_add_convexIndicator_iff.2 hφ
  have hp : IsProper F := ⟨fun x ↦ by
    by_cases hx : x ∈ C
    · rw [hF x hx]; exact EReal.bot_lt_coe _
    · rw [hFt x hx]; exact bot_lt_top,
    hne.imp fun x hx ↦ by rw [mem_effectiveDomain, hF x hx]; exact EReal.coe_lt_top _⟩
  obtain ⟨z, hz, hmin⟩ := hf.exists_isMinOn_of_isClosed
    ((lowerSemicontinuous_coe_add_convexIndicator_iff hCc).2 hlsc) hp hφ.1 hCc hne fun d hd hd0 ↦ by
      obtain ⟨x, hx, t, ht, hlt⟩ := h d hd hd0
      have hxt := Convex.add_smul_mem_of_mem_recessionCone hφ.1 hd hx ht
      by_contra h0
      have h1 : recessionFunction F (t • d) ≤ 0 := by
        rw [hf.recessionFunction_smul hp ht]
        exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 ht) (not_lt.1 h0)
      have h2 := hp.recessionFunction_nonpos_iff.1 h1 x
      rw [hF x hx, hF _ hxt, EReal.coe_le_coe_iff] at h2
      exact h2.not_gt hlt
  refine ⟨z, hz, fun x hx ↦ ?_⟩
  have := hmin hx
  rwa [mem_ofPred_eq, hF z hz, hF x hx, EReal.coe_le_coe_iff] at this

/-- **A lower semicontinuous function attains its infimum over a closed set if one of its nonempty
sublevel sets there is bounded**, in finite dimension. No convexity is needed. -/
theorem LowerSemicontinuousOn.exists_isMinOn_of_isBounded {X β : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [LinearOrder β] {f : X → β} {C : Set X} (hf : LowerSemicontinuousOn f C)
    (hC : IsClosed C) {x₀ : X} (hx₀ : x₀ ∈ C) (hb : IsBounded {x ∈ C | f x ≤ f x₀}) :
    ∃ z ∈ C, IsMinOn f C z := by
  obtain ⟨v, hv, h⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hf (f x₀)
  have hc : IsClosed {x ∈ C | f x ≤ f x₀} := by
    change IsClosed (C ∩ f ⁻¹' Iic (f x₀))
    exact h ▸ hC.inter hv
  have hsub : {x ∈ C | f x ≤ f x₀} ⊆ C := fun x hx ↦ hx.1
  have hne : {x ∈ C | f x ≤ f x₀}.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  obtain ⟨z, hz, hmin⟩ := (hf.mono hsub).exists_isMinOn hne
    (Metric.isCompact_of_isClosed_isBounded hc hb)
  exact ⟨z, hz.1, fun x hx ↦ (le_total (f x) (f x₀)).elim (fun h ↦ hmin ⟨hx, h⟩) hz.2.trans⟩

/-- The directions of recession of `P` along which `φ` never increases. -/
private def flat (φ : E → ℝ) (P : Set E) : Set E :=
  {d | d ∈ recessionCone P ∧ ∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → φ (x + t • d) ≤ φ x}

/-- **Existence of minimizers of a real valued convex function over the intersection of a polyhedral
and a closed convex set**, variant of [R, Theorem 27.3][R] with a condition that can be checked on
`φ`: if `φ` never increases on `P ∩ C` along a common direction of recession `d`, then it is
constant there along `d`, and `d` is a lineality direction of `C`. Convexity, lower semicontinuity
and the condition are needed on `P ∩ C` only. Nothing is asked of `-d ∈ rec P`. -/
theorem ConvexOn.exists_isMinOn_inter [ProperSpace E] (hφ : ConvexOn ℝ (P ∩ C) φ)
    (hlsc : LowerSemicontinuousOn φ (P ∩ C)) (hP : IsPolyhedralSet P) (hC : Convex ℝ C)
    (hCc : IsClosed C) (hne : (P ∩ C).Nonempty)
    (h : ∀ d ∈ recessionCone P, d ∈ recessionCone C →
      (∀ x ∈ P ∩ C, ∀ t : ℝ, 0 ≤ t → φ (x + t • d) ≤ φ x) →
        (∀ x ∈ P ∩ C, φ (x + d) = φ x) ∧ -d ∈ recessionCone C) :
    ∃ z ∈ P ∩ C, IsMinOn φ (P ∩ C) z := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  set S := P ∩ C
  have hS : Convex ℝ S := hφ.1
  have hPne : P.Nonempty := hne.mono inter_subset_left
  have hrS : recessionCone S = recessionCone P ∩ recessionCone C :=
    Convex.recessionCone_inter hP.convex hP.isClosed hC hCc hne
  -- the convex cone `D` of the directions of constancy and its span `K`
  set D := flat φ S
  have hD' : ∀ d ∈ D, (∀ x ∈ S, φ (x + d) = φ x) ∧ -d ∈ recessionCone C := fun d hd ↦
    h d (hrS ▸ hd.1).1 (hrS ▸ hd.1).2 hd.2
  have hD : ∀ d ∈ D, ∀ x ∈ S, φ (x + d) = φ x := fun d hd ↦ (hD' d hd).1
  have hadd : ∀ d ∈ D, ∀ e ∈ D, d + e ∈ D := fun d hd e he ↦
    ⟨add_mem_recessionCone hd.1 he.1, fun x hx t ht ↦ by
      rw [smul_add, ← add_assoc]
      exact (he.2 _ (Convex.add_smul_mem_of_mem_recessionCone hS hd.1 hx ht) t ht).trans
        (hd.2 x hx t ht)⟩
  have hsmul : ∀ c : ℝ, 0 ≤ c → ∀ d ∈ D, c • d ∈ D := fun c hc d hd ↦
    ⟨fun x hx ↦ Convex.add_smul_mem_of_mem_recessionCone hS hd.1 hx hc, fun x hx t ht ↦ by
      rw [smul_smul]
      exact hd.2 x hx _ (mul_nonneg ht hc)⟩
  have h0 : (0 : E) ∈ D := ⟨zero_mem_recessionCone S, by simp⟩
  let K : Submodule ℝ E :=
    { carrier := {v | ∃ d ∈ D, ∃ e ∈ D, v = d - e}
      add_mem' := by
        rintro _ _ ⟨d, hd, e, he, rfl⟩ ⟨d', hd', e', he', rfl⟩
        exact ⟨_, hadd d hd d' hd', _, hadd e he e' he', by abel⟩
      zero_mem' := ⟨0, h0, 0, h0, by simp⟩
      smul_mem' := by
        rintro c _ ⟨d, hd, e, he, rfl⟩
        rcases le_total 0 c with hc | hc
        · exact ⟨_, hsmul c hc d hd, _, hsmul c hc e he, smul_sub ..⟩
        · exact ⟨_, hsmul (-c) (neg_nonneg.2 hc) e he, _, hsmul (-c) (neg_nonneg.2 hc) d hd, by
            module⟩ }
  have hKC : K ≤ Convex.linealitySpace hC := by
    rintro _ ⟨d, hd, e, he, rfl⟩
    have hdC := (hrS ▸ hd.1).2
    have heC := (hrS ▸ he.1).2
    refine ⟨?_, ?_⟩
    · exact sub_eq_add_neg d e ▸ add_mem_recessionCone hdC (hD' e he).2
    · change -(d - e) ∈ recessionCone C
      exact neg_sub d e ▸ sub_eq_add_neg e d ▸ add_mem_recessionCone heC (hD' d hd).2
  have hKc : IsClosed (K : Set E) := K.isClosed_of_finiteDimensional
  have : ProperSpace (E ⧸ K) := FiniteDimensional.proper_real _
  -- `φ` depends only on the class in the quotient
  have hφK : ∀ x ∈ S, ∀ y ∈ S, K.mkQ x = K.mkQ y → φ x = φ y := fun x hx y hy hxy ↦ by
    obtain ⟨d, hd, e, he, hde⟩ : x - y ∈ K := (Submodule.Quotient.eq K).1 hxy
    have hxy' : x + e = y + d := by
      rw [← sub_eq_zero] at hde ⊢
      rw [← hde]
      abel
    rw [← hD e he x hx, ← hD d hd y hy, hxy']
  let r : E ⧸ K → E := Function.invFunOn K.mkQ S
  have hr : ∀ y ∈ K.mkQ '' S, r y ∈ S ∧ K.mkQ (r y) = y := fun y hy ↦
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  set ψ : E ⧸ K → ℝ := fun y ↦ φ (r y)
  have hψ : ∀ x ∈ S, ψ (K.mkQ x) = φ x := fun x hx ↦
    hφK _ (hr _ (mem_image_of_mem _ hx)).1 _ hx (hr _ (mem_image_of_mem _ hx)).2
  have hcv : ConvexOn ℝ (K.mkQ '' S) ψ := by
    refine ⟨hS.linear_image _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    rw [← map_smul, ← map_smul, ← map_add, hψ _ (hS hx hy ha hb hab), hψ x hx, hψ y hy]
    exact hφ.2 hx hy ha hb hab
  -- lower semicontinuity: points of a fiber close to a given one, by Hoffman's bound
  have hl : LowerSemicontinuousOn ψ (K.mkQ '' S) := by
    obtain ⟨n, c, b, hPeq⟩ := id hP
    let e : (E ⧸ K) ≃L[ℝ] (Fin (finrank ℝ (E ⧸ K)) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    obtain ⟨κ, hκ, hH⟩ := exists_hoffman_of_eq (fun j ↦ (c j : E →ₗ[ℝ] ℝ))
      fun i ↦ LinearMap.proj i ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ K.mkQ
    rintro _ ⟨x, hx, rfl⟩ t ht
    rw [hψ x hx] at ht
    obtain ⟨δ, hδ, hδP⟩ := Metric.mem_nhdsWithin_iff.1 (hlsc x hx t ht)
    have hcont : Tendsto (fun y ↦ κ * ‖e (K.mkQ x) - e y‖) (𝓝 (K.mkQ x)) (𝓝 0) := by
      have : Continuous fun y ↦ κ * ‖e (K.mkQ x) - e y‖ := by fun_prop
      simpa using this.tendsto (K.mkQ x)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcont.eventually_lt_const hδ)]
    rintro _ ⟨y, hy, rfl⟩ hlt
    obtain ⟨x', h1, h2, h3⟩ := hH b (fun i ↦ e (K.mkQ y) i) ⟨y,
      (hPeq ▸ hy.1 : y ∈ {x | ∀ j, c j x ≤ b j}), fun _ ↦ rfl⟩ x
      ‖e (K.mkQ x) - e (K.mkQ y)‖ (norm_nonneg _)
      (fun i ↦ ((hPeq ▸ hx.1 : x ∈ {x | ∀ j, c j x ≤ b j}) i).trans
        (le_add_of_nonneg_right (norm_nonneg _)))
      (fun i ↦ norm_le_pi_norm (e (K.mkQ x) - e (K.mkQ y)) i)
    have hq : K.mkQ x' = K.mkQ y := e.injective (funext h2)
    have hx' : x' ∈ S := by
      refine ⟨hPeq ▸ h1, ?_⟩
      rw [← Convex.preimage_mkQ_image_mkQ hC hKC]
      exact ⟨y, hy.2, hq.symm⟩
    rw [← hq, hψ x' hx']
    exact hδP ⟨by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h3.trans_lt hlt, hx'⟩
  have hSim : K.mkQ '' S = K.mkQ '' P ∩ K.mkQ '' C := by
    refine (image_inter_subset _ _ _).antisymm ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hxC⟩
    exact ⟨x, ⟨hx, (Convex.preimage_mkQ_image_mkQ hC hKC).subset hxC⟩, rfl⟩
  have hPim := hP.image K.mkQ
  have hCim := Convex.isClosed_image_mkQ hC hCc hKC
  obtain ⟨_, ⟨z, hz, rfl⟩, hmin⟩ := ConvexOn.exists_isMinOn_of_isClosed hcv hl
    (hSim ▸ hPim.isClosed.inter hCim) (hne.image _) fun d hd hd0 ↦ by
      rw [hSim, Convex.recessionCone_inter hPim.convex hPim.isClosed (hC.linear_image _) hCim
        (hSim ▸ hne.image _), hP.recessionCone_image hPne] at hd
      obtain ⟨⟨d, hdP, rfl⟩, hdC⟩ := hd
      have hd : d ∈ recessionCone S := by
        rw [hrS]
        exact ⟨hdP, (Convex.mkQ_mem_recessionCone_image_iff hC hKC).1 hdC⟩
      by_contra hcon
      push Not at hcon
      refine hd0 ((Submodule.Quotient.mk_eq_zero K).2 ⟨d, ⟨hd, fun x hx t ht ↦ ?_⟩, 0, h0, by simp⟩)
      have := hcon _ (mem_image_of_mem _ hx) t ht
      rwa [← map_smul, ← map_add, hψ x hx,
        hψ _ (Convex.add_smul_mem_of_mem_recessionCone hS hd hx ht)] at this
  refine ⟨z, hz, fun x hx ↦ ?_⟩
  have := hmin (mem_image_of_mem K.mkQ hx)
  rwa [mem_ofPred_eq, hψ z hz, hψ x hx] at this

/-- **Existence of minimizers of a real valued convex function over a polyhedral set**, variant of
[R, Theorem 27.3][R] with a condition that can be checked on `φ`: if `φ` never increases along
`d ∈ rec P` on `P`, then it is constant along `d`. Convexity, lower semicontinuity and the condition
are needed on `P` only, and only for steps in the direction `d`. This is weaker than the condition
of the book for the function that is `⊤` outside of `P`, which is never constant along `d` if
`-d ∉ rec P`. For a closed convex set that is not polyhedral the condition does not suffice: the
function `x` on `{(x, y) | x > 0, x y ≥ 1}` has no minimizer. -/
theorem ConvexOn.exists_isMinOn_of_isPolyhedralSet [ProperSpace E] (hφ : ConvexOn ℝ P φ)
    (hlsc : LowerSemicontinuousOn φ P) (hP : IsPolyhedralSet P) (hne : P.Nonempty)
    (h : ∀ d ∈ recessionCone P, (∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → φ (x + t • d) ≤ φ x) →
      ∀ x ∈ P, φ (x + d) = φ x) :
    ∃ z ∈ P, IsMinOn φ P z := by
  rw [← inter_univ P] at hφ hlsc hne
  simpa only [inter_univ] using ConvexOn.exists_isMinOn_inter hφ hlsc hP convex_univ isClosed_univ
    hne fun d hd _ hd' ↦ ⟨by simpa only [inter_univ] using h d hd (by simpa using hd'), by simp⟩

/-- **A real valued convex function that is bounded below on a polyhedral set attains its infimum
there if it is affine along the directions in which it never increases**, variant of
[R, Corollary 27.3.1][R]: if `φ` never increases along `d ∈ rec P` on `P`, then on every half-line
`x + t d`, `t ≥ 0`, with `x ∈ P` it has the form `φ x + t ν`. The slope `ν` may depend on `x`. -/
theorem ConvexOn.exists_isMinOn_of_isPolyhedralSet_of_le [ProperSpace E] (hφ : ConvexOn ℝ P φ)
    (hlsc : LowerSemicontinuousOn φ P) (hP : IsPolyhedralSet P) (hne : P.Nonempty)
    (h : ∀ d ∈ recessionCone P, (∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → φ (x + t • d) ≤ φ x) →
      ∀ x ∈ P, ∃ ν : ℝ, ∀ t : ℝ, 0 ≤ t → φ (x + t • d) = φ x + t * ν)
    {m : ℝ} (hm : ∀ x ∈ P, m ≤ φ x) : ∃ z ∈ P, IsMinOn φ P z := by
  refine ConvexOn.exists_isMinOn_of_isPolyhedralSet hφ hlsc hP hne fun d hd hd' x hx ↦ ?_
  obtain ⟨ν, hν⟩ := h d hd hd' x hx
  have h1 : φ (x + d) = φ x + ν := by simpa using hν 1 zero_le_one
  have h2 : φ (x + d) ≤ φ x := by simpa using hd' x hx 1 zero_le_one
  have h3 : 0 ≤ ν := by
    by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt ((φ x - m) / -ν)
    rw [div_lt_iff₀ (neg_pos.2 hneg)] at hn
    have h4 := hm _ (Convex.add_smul_mem_of_mem_recessionCone hP.convex hd hx n.cast_nonneg)
    rw [hν n n.cast_nonneg] at h4
    linarith
  linarith

/-- **Existence of minimizers of `φ (L x)` over a polyhedral set**, variant of
[R, Theorem 27.3][R]: least squares, sums of exponentials of linear functions and similar problems
with linear constraints. Only the target of the linear map `L` must be finite-dimensional. The
condition: if `φ (L x + t L d) ≤ φ (L x)` for all `x ∈ S`, `t ≥ 0` for a direction of recession `d`
of `S`, then `φ (L x + L d) = φ (L x)` for all `x ∈ S`. If the sublevel sets of `φ` are bounded, use
`ConvexAnalysis.IsPolyhedralSet.exists_isMinOn_comp_of_isBounded`. -/
theorem ConvexOn.exists_isMinOn_comp_of_isPolyhedralSet [ProperSpace E] {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {S : Set X} (L : X →ₗ[ℝ] E)
    (hφ : ConvexOn ℝ (L '' S) φ) (hlsc : LowerSemicontinuousOn φ (L '' S))
    (hS : IsPolyhedralSet S) (hne : S.Nonempty)
    (h : ∀ d ∈ recessionCone S, (∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → φ (L x + t • L d) ≤ φ (L x)) →
      ∀ x ∈ S, φ (L x + L d) = φ (L x)) :
    ∃ z ∈ S, IsMinOn (fun x ↦ φ (L x)) S z := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  obtain ⟨_, ⟨z, hz, rfl⟩, hmin⟩ := ConvexOn.exists_isMinOn_of_isPolyhedralSet hφ hlsc
    (hS.image L) (hne.image L) fun d hd ↦ by
      rw [hS.recessionCone_image hne] at hd
      obtain ⟨d, hd, rfl⟩ := hd
      simpa only [forall_mem_image] using h d hd
  exact ⟨z, hz, fun x hx ↦ hmin (mem_image_of_mem L hx)⟩

/-- **Existence of minimizers of `φ (L x)` over a polyhedral set if `φ` has a bounded sublevel
set**: `φ` is lower semicontinuous on the image `L '' S` in a finite-dimensional space, and the set
of the `y ∈ L '' S` with `φ y ≤ φ (L x₀)` is bounded for some `x₀ ∈ S`. The sublevel sets in `S` may
be unbounded, if `L` is not injective. No convexity is needed, since the image of a polyhedral set
is closed. The case `φ y = ‖y - b‖ ^ 2` is least squares with linear constraints. -/
theorem IsPolyhedralSet.exists_isMinOn_comp_of_isBounded [ProperSpace E] {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {S : Set X} (hS : IsPolyhedralSet S)
    (L : X →ₗ[ℝ] E) (hlsc : LowerSemicontinuousOn φ (L '' S)) {x₀ : X} (hx₀ : x₀ ∈ S)
    (hb : IsBounded {y ∈ L '' S | φ y ≤ φ (L x₀)}) :
    ∃ z ∈ S, IsMinOn (fun x ↦ φ (L x)) S z := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  obtain ⟨_, ⟨z, hz, rfl⟩, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn_of_isBounded hlsc
    (hS.image L).isClosed (mem_image_of_mem L hx₀) hb
  exact ⟨z, hz, fun x hx ↦ hmin (mem_image_of_mem L hx)⟩

end Real

end ConvexAnalysis
