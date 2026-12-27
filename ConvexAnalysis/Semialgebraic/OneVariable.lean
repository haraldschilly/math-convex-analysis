/-
Copyright (c) 2026 Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten. All rights reserved.
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten, Harald Schilly, Claude Opus 5.6

Adapted from the project oka (https://github.com/chrisflav/oka, Apache License 2.0),
commit 60e2b6115f79362c3e0f96899499808f451c494d, files
`Oka/Geometry/RealAlgebraic/Semialgebraic/OneVariable.lean`,
`Oka/Geometry/RealAlgebraic/Semialgebraic/Monotonicity.lean`,
`Oka/Geometry/RealAlgebraic/Semialgebraic/Growth.lean` and
`Oka/Topology/Order/LocalMonotone.lean`.
Changes: the notions of `Basic.lean` and `Definable.lean` instead of separate ones for subsets of
`ℝ` and functions `ℝ → ℝ`; one theorem on the two alternatives at an end for all ends of the line;
the monotonicity theorem for the whole line with a finite exceptional set and with strict
monotonicity, instead of monotonicity to the right of a point; the growth bound at any point. The
arguments for constant or injective, injective to strictly monotone, local to global monotonicity
and the growth bound follow the source. The description by finite unions of intervals, functions on
subsets, limits, and everything on curves with values in a vector space are new.
-/
module

public import ConvexAnalysis.Semialgebraic.Functions
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Semialgebraic functions of one real variable

The semialgebraic subsets of the line are the finite unions of intervals and points. So a
semialgebraic property of a real number `t` holds for all small `t > 0` or for none, and a
semialgebraic function of one variable is continuous and constant or strictly monotone between
finitely many points, has a limit in `[-∞, ∞]` at each end, and if it tends to `0` for `t → 0+`,
then at least like a power of `t`. Similar statements follow for curves `ℝ → W` in a vector space,
coordinate by coordinate.

## Main statements

* `ConvexAnalysis.isSemialgebraic_real_iff_exists_sUnion`: **a subset of the line is semialgebraic
  if and only if it is a finite union of intervals**;
  `ConvexAnalysis.IsSemialgebraic.exists_finset_forall_uIcc`: membership changes only at finitely
  many points.
* `ConvexAnalysis.IsSemialgebraic.eventually_or_eventually_not`: a semialgebraic property holds near
  an end or fails near it; `ConvexAnalysis.IsSemialgebraic.eventually_nhdsGT_or` for `t → a+`.
* `ConvexAnalysis.IsSemialgebraicFun.exists_finset_continuousAt_strictMonoOn`: the **monotonicity
  theorem** on the line; `ConvexAnalysis.IsSemialgebraic.exists_finset_continuousAt_strictMonoOn`
  for functions on a subset, for example an interval;
  `ConvexAnalysis.IsSemialgebraicFun.exists_strictMonoOn_Ioo_right` and
  `ConvexAnalysis.IsSemialgebraicFun.exists_strictMonoOn_Ioo_left` next to a point.
* `ConvexAnalysis.IsSemialgebraicFun.exists_tendsto_or`: **limits** at an end;
  `ConvexAnalysis.IsSemialgebraicFun.exists_tendsto_of_norm_le` for bounded curves.
* `ConvexAnalysis.IsSemialgebraicFun.exists_abs_pow_le`: the **growth bound**
  `|h t| ^ N ≤ t - a` if `h t → 0` for `t → a+`;
  `ConvexAnalysis.IsSemialgebraicFun.exists_norm_sub_pow_le` for curves, with
  `ConvexAnalysis.IsSemialgebraicFun.exists_norm_sub_pow_le_nhdsLT`,
  `ConvexAnalysis.IsSemialgebraicFun.exists_norm_sub_pow_le_atTop` and
  `ConvexAnalysis.IsSemialgebraicFun.exists_norm_sub_pow_le_atBot` at the other ends.
* `ConvexAnalysis.IsSemialgebraicFun.exists_norm_sub_le_sub`: a function `L` that bounds the length
  of a curve near its end point, with the same growth bound.
* `ConvexAnalysis.isSemialgebraicFun_indicator`: a function on a subset, extended by `0`.

## Implementation notes

The ends of the line and of intervals are the filters `𝓝[>] a`, `𝓝[<] a`, `atTop` and `atBot`.
What the proofs use of them is `TendstoIxxClass Icc l l` (intervals between points near the end are
near the end), which Mathlib has as instances, and `l ≤ cofinite`, which is
`ConvexAnalysis.nhdsGT_le_cofinite`, `ConvexAnalysis.nhdsLT_le_cofinite`, `Filter.atTop_le_cofinite`
or `Filter.atBot_le_cofinite`. Intervals are order-connected sets, `Set.OrdConnected`.

The functions are defined on all of `ℝ`. A function that is semialgebraic only on a subset `s` is
covered by `ConvexAnalysis.isSemialgebraicFun_indicator`: its extension by `0` is semialgebraic, and
it agrees with the function on `s`, so statements on limits and germs carry over.

The growth bound has a proof without Puiseux series, taken from the project oka: the graph lies on
an algebraic curve, and one monomial of its equation would dominate all others if the bound failed.
There is no bound for the exponent `N`. Differentiability outside a finite set, which
[Kurdyka, Lemma 2][Kurdyka1998] includes, is not proved here.

**Mathlib** has no semialgebraic sets, no o-minimal structures and no monotonicity theorem, and no
open pull request has them (searched for "o-minimal", "semialgebraic", "monotonicity theorem",
"definable"; the open pull requests on definable sets and functions, for example 26398, 28700, 38397
and 42026, are about model theory in general). TauCeti (`TauCetiProject/TauCeti`) and
PaperLib (`google-deepmind/formal-papers`) have the monotonicity theorem in o-minimal structures on
dense linear orders, the first for functions on definable sets, the second for functions on an
interval; in both the semialgebraic sets are an instance. PaperLib also has one-sided limits of
bounded functions and polynomial bounds for semialgebraic functions. Nothing is adapted from these
two.

## References

* [K. Kurdyka, *On gradients of functions definable in o-minimal structures*][Kurdyka1998],
  Ann. Inst. Fourier 48 (1998), 769–783, Section 1.
* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][BochnakCosteRoy1998], Springer, 1998,
  Chapter 2.

## Tags

semialgebraic function, o-minimality, monotonicity theorem, one-sided limit, growth, Puiseux
-/

@[expose] public section

open Filter Module Set
open scoped Topology

namespace ConvexAnalysis

/-! ### Semialgebraic subsets of the line -/

namespace IsSemialgebraic

variable {S : Set ℝ}

/-- **Semialgebraic subsets of the line**, first form: outside a finite set `Z` membership does not
change. Two points between which there is no point of `Z` (and which are not in `Z` themselves) are
both in `S` or both outside. -/
theorem exists_finset_forall_uIcc (hS : IsSemialgebraic S) :
    ∃ Z : Finset ℝ, ∀ x y, Disjoint (uIcc x y) Z → (x ∈ S ↔ y ∈ S) := by
  classical
  obtain ⟨F, hF⟩ := isSemialgebraic_real_iff.1 hS
  have key (x y : ℝ) (h : Disjoint (uIcc x y) (F.biUnion fun q ↦ q.roots.toFinset : Finset ℝ))
      (hx : x ∈ S) : y ∈ S := by
    refine hF x y (fun q hq ↦ ?_) hx
    rcases eq_or_ne q 0 with rfl | h0
    · simp
    · refine Polynomial.sign_eval_eq_of_forall_ne_zero fun t ht hr ↦ disjoint_left.1 h ht ?_
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨q, hq, by simpa [h0] using hr⟩)
  exact ⟨_, fun x y h ↦ ⟨key x y h, key y x (by rwa [uIcc_comm])⟩⟩

/-- Order-connected subsets of the line, that is points, intervals and half-lines, are
semialgebraic. -/
theorem _root_.ConvexAnalysis.isSemialgebraic_of_ordConnected (hS : S.OrdConnected) :
    IsSemialgebraic S := by
  have h := hS.isPreconnected.mem_intervals
  simp only [mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> semialg

/-- **The semialgebraic subsets of the line are the finite unions of intervals.** An interval is
here an order-connected set, so it is empty, a point, an interval with or without its end points,
a half-line or the line. -/
theorem _root_.ConvexAnalysis.isSemialgebraic_real_iff_exists_sUnion :
    IsSemialgebraic S ↔ ∃ C : Set (Set ℝ), C.Finite ∧ (∀ I ∈ C, I.OrdConnected) ∧ S = ⋃₀ C := by
  classical
  constructor
  · intro hS
    obtain ⟨Z, hZ⟩ := hS.exists_finset_forall_uIcc
    -- the cell of the points outside `Z` that have exactly the points of `T` on their left
    let cell (T : Finset ℝ) : Set ℝ := {y | y ∉ Z ∧ ∀ z ∈ Z, z < y ↔ z ∈ T}
    have hcell (T : Finset ℝ) {x y w : ℝ} (hx : x ∈ cell T) (hy : y ∈ cell T) (hw : w ∈ Icc x y) :
        w ∈ cell T := by
      have h1 (z : ℝ) (hz : z ∈ Z) (h : z ≤ w) : z < x := by
        refine (hx.2 z hz).2 ((hy.2 z hz).1 ((h.trans hw.2).lt_of_ne ?_))
        rintro rfl
        exact hy.1 hz
      exact ⟨fun hwZ ↦ (h1 w hwZ le_rfl).not_ge hw.1, fun z hz ↦
        ⟨fun h ↦ (hx.2 z hz).1 (h1 z hz h.le), fun h ↦ ((hx.2 z hz).2 h).trans_le hw.1⟩⟩
    refine ⟨((fun z ↦ {z}) '' ((Z : Set ℝ) ∩ S)) ∪ (cell '' (Z.powerset : Set (Finset ℝ)) ∩ 𝒫 S),
      ((Z.finite_toSet.inter_of_left S).image _).union
        ((Z.powerset.finite_toSet.image cell).inter_of_left _), ?_, ?_⟩
    · rintro I (⟨z, -, rfl⟩ | ⟨⟨T, -, rfl⟩, -⟩)
      · exact ordConnected_singleton
      · exact ⟨fun x hx y hy w hw ↦ hcell T hx hy hw⟩
    · refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset ?_)
      · by_cases hxZ : x ∈ Z
        · exact ⟨{x}, .inl ⟨x, ⟨hxZ, hx⟩, rfl⟩, rfl⟩
        · have hxT : x ∈ cell (Z.filter (· < x)) := ⟨hxZ, fun z hz ↦ by simp [hz]⟩
          refine ⟨_, .inr ⟨⟨_, Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)),
            rfl⟩, fun y hy ↦ (hZ x y ?_).1 hx⟩, hxT⟩
          refine disjoint_left.2 fun w hw ↦ ?_
          rcases mem_uIcc.1 hw with hw | hw
          · exact (hcell _ hxT hy hw).1
          · exact (hcell _ hy hxT hw).1
      · rintro I (⟨z, hz, rfl⟩ | ⟨-, hI⟩)
        · exact singleton_subset_iff.2 hz.2
        · exact hI
  · rintro ⟨C, hC, hI, rfl⟩
    have := hC.to_subtype
    rw [sUnion_eq_iUnion]
    exact .iUnion fun I ↦ isSemialgebraic_of_ordConnected (hI I I.2)

/-- **A semialgebraic property holds near an end or fails near it.** The filter `l` is one of `𝓝[>]
a`, `𝓝[<] a`, `atTop`, `atBot`, for which `hl` is `ConvexAnalysis.nhdsGT_le_cofinite a` and the
like; in general the condition is that intervals between points near the end are near the end. -/
theorem eventually_or_eventually_not (hS : IsSemialgebraic S) {l : Filter ℝ}
    [TendstoIxxClass Icc l l] (hl : l ≤ cofinite) : (∀ᶠ t in l, t ∈ S) ∨ ∀ᶠ t in l, t ∉ S := by
  obtain ⟨Z, hZ⟩ := hS.exists_finset_forall_uIcc
  have h1 : ∀ᶠ I in l.smallSets, Disjoint I (Z : Set ℝ) := by
    exact eventually_smallSets.2 ⟨(Z : Set ℝ)ᶜ, hl Z.finite_toSet.compl_mem_cofinite,
      fun I hI ↦ disjoint_left.2 hI⟩
  have h2 : ∀ᶠ p in l ×ˢ l, p.1 ∈ S ↔ p.2 ∈ S :=
    ((tendsto_fst.uIcc tendsto_snd).eventually h1).mono fun p hp ↦ hZ _ _ hp
  obtain ⟨U, hU, h⟩ := eventually_prod_self_iff'.1 h2
  by_cases hne : ∃ t ∈ U, t ∈ S
  · obtain ⟨t, htU, htS⟩ := hne
    exact .inl (mem_of_superset hU fun s hs ↦ (h t htU s hs).1 htS)
  · exact .inr (mem_of_superset hU fun s hs hsS ↦ hne ⟨s, hs, hsS⟩)

/-- Punctured one-sided neighbourhoods avoid finite sets; the condition `hl` of
`ConvexAnalysis.IsSemialgebraic.eventually_or_eventually_not` for `𝓝[>] a`. -/
protected theorem _root_.ConvexAnalysis.nhdsGT_le_cofinite (a : ℝ) : 𝓝[>] a ≤ cofinite :=
  (nhdsWithin_mono a fun _ h ↦ ne_of_gt h).trans (nhdsNE_le_cofinite a)

/-- Punctured one-sided neighbourhoods avoid finite sets; the condition `hl` of
`ConvexAnalysis.IsSemialgebraic.eventually_or_eventually_not` for `𝓝[<] a`. -/
protected theorem _root_.ConvexAnalysis.nhdsLT_le_cofinite (a : ℝ) : 𝓝[<] a ≤ cofinite :=
  (nhdsWithin_mono a fun _ h ↦ ne_of_lt h).trans (nhdsNE_le_cofinite a)

/-- A semialgebraic property of a real number `t` holds for all `t > a` close to `a` or for none. -/
theorem eventually_nhdsGT_or (hS : IsSemialgebraic S) (a : ℝ) :
    (∀ᶠ t in 𝓝[>] a, t ∈ S) ∨ ∀ᶠ t in 𝓝[>] a, t ∉ S :=
  hS.eventually_or_eventually_not (ConvexAnalysis.nhdsGT_le_cofinite a)

/-- A semialgebraic property of a real number `t` holds for all `t < a` close to `a` or for none. -/
theorem eventually_nhdsLT_or (hS : IsSemialgebraic S) (a : ℝ) :
    (∀ᶠ t in 𝓝[<] a, t ∈ S) ∨ ∀ᶠ t in 𝓝[<] a, t ∉ S :=
  hS.eventually_or_eventually_not (ConvexAnalysis.nhdsLT_le_cofinite a)

/-- A semialgebraic property that holds at points arbitrarily near an end holds at all points near
it. The hypotheses on the filter `l` are those of
`ConvexAnalysis.IsSemialgebraic.eventually_or_eventually_not`. -/
theorem eventually_of_frequently (hS : IsSemialgebraic S) {l : Filter ℝ}
    [TendstoIxxClass Icc l l] (hl : l ≤ cofinite) (h : ∃ᶠ t in l, t ∈ S) : ∀ᶠ t in l, t ∈ S :=
  (hS.eventually_or_eventually_not hl).resolve_right h

/-- A semialgebraic property that holds for some `t > a` arbitrarily close to `a` holds for all
`t > a` close to `a`. -/
theorem eventually_nhdsGT_of_frequently (hS : IsSemialgebraic S) {a : ℝ}
    (h : ∃ᶠ t in 𝓝[>] a, t ∈ S) : ∀ᶠ t in 𝓝[>] a, t ∈ S :=
  hS.eventually_of_frequently (ConvexAnalysis.nhdsGT_le_cofinite a) h

/-- A semialgebraic subset of the line without interior points is finite. -/
theorem finite_of_interior_eq_empty (hS : IsSemialgebraic S) (h : interior S = ∅) :
    S.Finite := by
  obtain ⟨Z, hZ⟩ := hS.exists_finset_forall_uIcc
  refine Z.finite_toSet.subset fun x hx ↦ by_contra fun hxZ ↦ ?_
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hxZ)
  have : Ioo a b ⊆ S := fun y hy ↦
    (hZ x y (disjoint_left.2 fun w hw ↦ hsub (ordConnected_Ioo.uIcc_subset hab hy hw))).1 hx
  exact (h ▸ interior_maximal this isOpen_Ioo hab : x ∈ (∅ : Set ℝ))

/-- An infinite semialgebraic subset of the line contains an open interval. -/
theorem exists_Ioo_subset_of_infinite (hS : IsSemialgebraic S) (h : S.Infinite) :
    ∃ a b, a < b ∧ Ioo a b ⊆ S := by
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 fun h0 ↦ h (hS.finite_of_interior_eq_empty h0)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  exact ⟨a, b, hab.1.trans hab.2, hsub⟩

end IsSemialgebraic

/-! ### Functions defined on a part of a space -/

section Indicator

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Functions on a subset.** If the graph of `f` over `s` is semialgebraic, the function that is
`f` on `s` and `0` elsewhere is semialgebraic. So the theorems for functions on a whole space apply
to functions on an interval. -/
theorem isSemialgebraicFun_indicator [FiniteDimensional ℝ W] {f : V → W} {s : Set V}
    (hf : IsSemialgebraic {p : V × W | p.1 ∈ s ∧ f p.1 = p.2}) :
    IsSemialgebraicFun (s.indicator f) := by
  have hs : IsSemialgebraic {p : V × W | p.1 ∈ s} := by
    refine (congrArg _ (ext fun v ↦ ?_)).mp (hf.image_fst.preimage_linearMap (LinearMap.fst ℝ V W))
    simp
  have h0 : IsSemialgebraic {p : V × W | (0 : W) = p.2} :=
    (isSemialgebraicFun_const (V := V) (0 : W))
  refine (congrArg _ (ext fun p ↦ ?_)).mp (hf.ofPred_or (hs.ofPred_not.ofPred_and h0))
  by_cases h : p.1 ∈ s <;> simp [h]

/-- A semialgebraic map has a semialgebraic graph over each semialgebraic set. -/
theorem IsSemialgebraicFun.isSemialgebraic_graphOn {f : V → W} (hf : IsSemialgebraicFun f)
    {s : Set V} (hs : IsSemialgebraic s) : IsSemialgebraic {p : V × W | p.1 ∈ s ∧ f p.1 = p.2} :=
  (hs.preimage_linearMap (LinearMap.fst ℝ V W)).ofPred_and hf

end Indicator

/-! ### Limits -/

namespace IsSemialgebraicFun

variable {h : ℝ → ℝ} {l : Filter ℝ} [TendstoIxxClass Icc l l]

/-- **A semialgebraic function of one variable has a limit in `[-∞, ∞]` at each end**: for
`t → a+`, `t → a-`, `t → ∞` and `t → -∞` (the filters `l` of
`ConvexAnalysis.IsSemialgebraic.eventually_or_eventually_not`). -/
theorem exists_tendsto_ereal (hh : IsSemialgebraicFun h) (hl : l ≤ cofinite) :
    ∃ y : EReal, Tendsto (fun t ↦ (h t : EReal)) l (𝓝 y) := by
  refine tendsto_of_no_upcrossings dense_univ fun a _ b _ hab ⟨h1, h2⟩ ↦ ?_
  obtain ⟨c, hac, hcb⟩ := EReal.lt_iff_exists_real_btwn.1 hab
  have hS : IsSemialgebraic {t | h t < c} := by semialg
  rcases hS.eventually_or_eventually_not hl with h3 | h3
  · obtain ⟨t, ht, ht'⟩ := (h2.and_eventually h3).exists
    exact (hcb.trans ht).not_gt (EReal.coe_lt_coe_iff.2 ht')
  · obtain ⟨t, ht, ht'⟩ := (h1.and_eventually h3).exists
    exact ht' (EReal.coe_lt_coe_iff.1 (ht.trans hac))

/-- At each end a semialgebraic function of one variable converges, tends to `∞` or tends to `-∞`.
The ends are `𝓝[>] a`, `𝓝[<] a`, `atTop` and `atBot`. -/
theorem exists_tendsto_or (hh : IsSemialgebraicFun h) (hl : l ≤ cofinite) :
    (∃ y, Tendsto h l (𝓝 y)) ∨ Tendsto h l atTop ∨ Tendsto h l atBot := by
  obtain ⟨y, hy⟩ := hh.exists_tendsto_ereal hl
  induction y with
  | bot =>
    refine .inr (.inr (tendsto_atBot.2 fun c ↦ ?_))
    exact ((EReal.tendsto_nhds_bot_iff_real.1 hy) c).mono fun t ht ↦ (EReal.coe_lt_coe_iff.1 ht).le
  | coe y => exact .inl ⟨y, EReal.tendsto_coe.1 hy⟩
  | top =>
    refine .inr (.inl (tendsto_atTop.2 fun c ↦ ?_))
    exact ((EReal.tendsto_nhds_top_iff_real.1 hy) c).mono fun t ht ↦ (EReal.coe_lt_coe_iff.1 ht).le

/-- **A bounded semialgebraic curve converges at each end.** The curve has values in a normed space
(of finite dimension, by `ConvexAnalysis.IsSemialgebraicFun.finiteDimensional`), and it suffices
that it is bounded near the end `l`, which is `𝓝[>] a`, `𝓝[<] a`, `atTop` or `atBot`. -/
theorem exists_tendsto_of_norm_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {γ : ℝ → W}
    (hγ : IsSemialgebraicFun γ) (hl : l ≤ cofinite) {C : ℝ} (hC : ∀ᶠ t in l, ‖γ t‖ ≤ C) :
    ∃ q, Tendsto γ l (𝓝 q) := by
  rcases l.eq_or_neBot with rfl | hne
  · exact ⟨0, tendsto_bot⟩
  have := hγ.finiteDimensional
  let e := (finBasis ℝ W).equivFunL
  have he (w : W) : ‖e w‖ ≤ ‖(e : W →L[ℝ] Fin (finrank ℝ W) → ℝ)‖ * ‖w‖ :=
    (e : W →L[ℝ] Fin (finrank ℝ W) → ℝ).le_opNorm w
  set M := ‖(e : W →L[ℝ] Fin (finrank ℝ W) → ℝ)‖
  have key (i) : ∃ y, Tendsto (fun t ↦ e (γ t) i) l (𝓝 y) := by
    have hi : IsSemialgebraicFun fun t ↦ e (γ t) i := by fun_prop
    have hb : ∀ᶠ t in l, |e (γ t) i| ≤ M * C := hC.mono fun t ht ↦
      (norm_le_pi_norm (e (γ t)) i).trans ((he _).trans
        (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
    rcases hi.exists_tendsto_or hl with h1 | h1 | h1
    · exact h1
    · obtain ⟨t, h2, h3⟩ := (hb.and (h1.eventually_gt_atTop (M * C))).exists
      exact absurd ((le_abs_self _).trans h2) h3.not_ge
    · obtain ⟨t, h2, h3⟩ := (hb.and (h1.eventually_lt_atBot (-(M * C)))).exists
      exact absurd (neg_le_of_abs_le h2) h3.not_ge
  choose y hy using key
  refine ⟨e.symm y, ?_⟩
  refine ((e.symm.continuous.tendsto y).comp
    (tendsto_pi_nhds.2 hy : Tendsto (fun t ↦ e (γ t)) l (𝓝 y))).congr fun t ↦ ?_
  exact e.symm_apply_apply (γ t)

end IsSemialgebraicFun

/-! ### Local and global monotonicity

These lemmas hold for all functions `ℝ → ℝ`. -/

section Local

variable {h : ℝ → ℝ} {I : Set ℝ} {a b : ℝ}

/-- A function whose values are smaller just to the left and larger just to the right of each point
of an interval is strictly increasing on it. No continuity is assumed. -/
private theorem strictMonoOn_of_local (hI : I.OrdConnected)
    (hloc : ∀ t ∈ I, (∃ u < t, ∀ s ∈ Ioo u t, h s < h t) ∧ ∃ u > t, ∀ s ∈ Ioo t u, h t < h s) :
    StrictMonoOn h I := by
  intro s hs s' hs' hss'
  -- the supremum `m` of the points up to which all values are larger than `h s`
  set T := {w | w ∈ Icc s s' ∧ ∀ u ∈ Ioc s w, h s < h u}
  have hsT : s ∈ T := ⟨⟨le_rfl, hss'.le⟩, fun u hu ↦ absurd hu.2 hu.1.not_ge⟩
  have hbdd : BddAbove T := ⟨s', fun w hw ↦ hw.1.2⟩
  set m := sSup T
  have hms' : m ≤ s' := csSup_le ⟨s, hsT⟩ fun w hw ↦ hw.1.2
  have hmI : m ∈ I := hI.out hs hs' ⟨le_csSup hbdd hsT, hms'⟩
  have below (u : ℝ) (hsu : s < u) (hum : u < m) : h s < h u := by
    obtain ⟨w, hwT, huw⟩ := exists_lt_of_lt_csSup ⟨s, hsT⟩ hum
    exact hwT.2 u ⟨hsu, huw.le⟩
  have hsm : s < m := by
    obtain ⟨u, hu, hu'⟩ := (hloc s hs).2
    obtain ⟨w, hsw, hw⟩ := exists_between (lt_min hu hss')
    exact hsw.trans_le (le_csSup hbdd ⟨⟨hsw.le, (hw.trans_le (min_le_right _ _)).le⟩, fun v hv ↦
      hu' v ⟨hv.1, hv.2.trans_lt (hw.trans_le (min_le_left _ _))⟩⟩)
  have hm : h s < h m := by
    obtain ⟨u, hu, hu'⟩ := (hloc m hmI).1
    obtain ⟨x, hx, hxm⟩ := exists_between (max_lt hu hsm)
    exact (below x ((le_max_right _ _).trans_lt hx) hxm).trans
      (hu' x ⟨(le_max_left _ _).trans_lt hx, hxm⟩)
  rcases hms'.eq_or_lt with h1 | h1
  · rwa [← h1]
  exfalso
  obtain ⟨u, hu, hu'⟩ := (hloc m hmI).2
  obtain ⟨w, hmw, hw⟩ := exists_between (lt_min hu h1)
  refine (le_csSup hbdd (show w ∈ T from ⟨⟨(hsm.trans hmw).le, (hw.trans_le (min_le_right _ _)).le⟩,
    fun v hv ↦ ?_⟩)).not_gt hmw
  rcases lt_trichotomy v m with h2 | rfl | h2
  · exact below v hv.1 h2
  · exact hm
  · exact hm.trans (hu' v ⟨h2, hv.2.trans_lt (hw.trans_le (min_le_left _ _))⟩)

/-- A function that is constant near each point of an interval is constant on it. -/
private theorem exists_eq_of_local (hI : I.OrdConnected)
    (hloc : ∀ t ∈ I, ∀ᶠ s in 𝓝 t, h s = h t) : ∃ c, ∀ t ∈ I, h t = c := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
  · exact ⟨0, by simp⟩
  have := isPreconnected_iff_preconnectedSpace.1 hI.isPreconnected
  have hc : IsLocallyConstant (I.domRestrict h) := (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦
    continuous_subtypeVal.continuousAt.eventually (hloc t t.2)
  exact ⟨h t₀, fun t ht ↦ hc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₀, h₀⟩⟩

/-- The strict local maxima of any function `ℝ → ℝ` form a countable set. -/
private theorem countable_setOf_strict_local_max (h : ℝ → ℝ) :
    {t : ℝ | (∃ u < t, ∀ s ∈ Ioo u t, h s < h t) ∧
      ∃ u > t, ∀ s ∈ Ioo t u, h s < h t}.Countable := by
  set M := {t : ℝ | (∃ u < t, ∀ s ∈ Ioo u t, h s < h t) ∧ ∃ u > t, ∀ s ∈ Ioo t u, h s < h t}
  have key : ∀ t ∈ M, ∃ q : ℚ × ℚ, (q.1 : ℝ) < t ∧ t < q.2 ∧
      ∀ s ∈ Ioo (q.1 : ℝ) q.2, s ≠ t → h s < h t := by
    rintro t ⟨⟨u, hu, h1⟩, u', hu', h2⟩
    obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn hu
    obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn hu'
    exact ⟨(q₁, q₂), hq₁', hq₂, fun s hs hst ↦ hst.lt_or_gt.elim
      (fun h3 ↦ h1 s ⟨hq₁.trans hs.1, h3⟩) fun h3 ↦ h2 s ⟨h3, hs.2.trans hq₂'⟩⟩
  choose! q hq using key
  refine (mapsTo_univ q M).countable_of_injOn (fun t ht t' ht' htt' ↦ ?_) countable_univ
  by_contra hne
  obtain ⟨h1, h2, h3⟩ := hq t ht
  obtain ⟨h1', h2', h3'⟩ := hq t' ht'
  rw [htt'] at h1 h2 h3
  exact lt_asymm (h3 t' ⟨h1', h2'⟩ (Ne.symm hne)) (h3' t ⟨h1, h2⟩ hne)

/-- A strictly increasing function on an open interval whose image contains an open interval is
continuous at some point. -/
private theorem exists_continuousAt_of_strictMonoOn (hmono : StrictMonoOn h (Ioo a b)) {c d : ℝ}
    (hcd : c < d) (hsub : Ioo c d ⊆ h '' Ioo a b) : ∃ t ∈ Ioo a b, ContinuousAt h t := by
  obtain ⟨v, hv⟩ := nonempty_Ioo.2 hcd
  obtain ⟨t, ht, rfl⟩ := hsub hv
  exact ⟨t, ht, continuousAt_of_monotoneOn_of_image_mem_nhds hmono.monotoneOn
    (Ioo_mem_nhds ht.1 ht.2) (mem_of_superset (Ioo_mem_nhds hv.1 hv.2) hsub)⟩

end Local

/-! ### The monotonicity theorem -/

namespace IsSemialgebraicFun

variable {h : ℝ → ℝ} {a b : ℝ}

/-- On some open subinterval of a given interval, a semialgebraic function is constant or
injective. -/
private theorem exists_Ioo_const_or_injOn (hh : IsSemialgebraicFun h) (hab : a < b) :
    ∃ a' b', a' < b' ∧ Ioo a' b' ⊆ Ioo a b ∧
      ((∃ y, ∀ t ∈ Ioo a' b', h t = y) ∨ InjOn h (Ioo a' b')) := by
  by_cases hfib : ∃ y, {t | t ∈ Ioo a b ∧ h t = y}.Infinite
  · obtain ⟨y, hy⟩ := hfib
    have hS : IsSemialgebraic {t | t ∈ Ioo a b ∧ h t = y} := by semialg
    obtain ⟨a', b', hab', hsub⟩ := hS.exists_Ioo_subset_of_infinite hy
    exact ⟨a', b', hab', fun t ht ↦ (hsub ht).1, .inl ⟨y, fun t ht ↦ (hsub ht).2⟩⟩
  simp only [not_exists, Set.not_infinite] at hfib
  -- the image is infinite, so it contains an interval
  have himg : (h '' Ioo a b).Infinite := fun hfin ↦
    Ioo_infinite hab ((hfin.biUnion fun y _ ↦ hfib y).subset fun t ht ↦
      mem_biUnion (mem_image_of_mem h ht) ⟨ht, rfl⟩)
  obtain ⟨c, d, hcd, hsubcd⟩ := (IsSemialgebraic.image (by semialg)
    hh).exists_Ioo_subset_of_infinite himg
  -- the smallest point of each fibre
  have hmin : ∀ y ∈ Ioo c d, ∃ m, (m ∈ Ioo a b ∧ h m = y) ∧
      ∀ s, s ∈ Ioo a b ∧ h s = y → m ≤ s := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hsubcd hy
    exact exists_min_image _ id (hfib (h t)) ⟨t, ht, rfl⟩
  choose! g hg hg' using hmin
  -- the points that are the smallest of their fibres are infinitely many
  have hT : IsSemialgebraic {t | t ∈ Ioo a b ∧ ∀ s, s ∈ Ioo a b → s < t → h s ≠ h t} := by semialg
  have hTinf : {t | t ∈ Ioo a b ∧ ∀ s, s ∈ Ioo a b → s < t → h s ≠ h t}.Infinite := by
    refine infinite_of_injOn_mapsTo (f := g) (s := Ioo c d) (fun y hy y' hy' hyy' ↦ ?_)
      (fun y hy ↦ ⟨(hg y hy).1, fun s hs hsy hsy' ↦ ?_⟩) (Ioo_infinite hcd)
    · rw [← (hg y hy).2, ← (hg y' hy').2, hyy']
    · rw [(hg y hy).2] at hsy'
      exact (hg' y hy s ⟨hs, hsy'⟩).not_gt hsy
  obtain ⟨a', b', hab', hsub⟩ := hT.exists_Ioo_subset_of_infinite hTinf
  refine ⟨a', b', hab', fun t ht ↦ (hsub ht).1, .inr fun t ht t' ht' htt' ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hsub ht').2 t (hsub ht).1 hlt htt'
  · exact (hsub ht).2 t' (hsub ht').1 hlt htt'.symm

/-- An injective semialgebraic function on an open interval is strictly increasing or strictly
decreasing on some open subinterval. -/
private theorem exists_Ioo_strictMonoOn_of_injOn (hh : IsSemialgebraicFun h) (hab : a < b)
    (hinj : InjOn h (Ioo a b)) : ∃ a' b', a' < b' ∧ Ioo a' b' ⊆ Ioo a b ∧
      (StrictMonoOn h (Ioo a' b') ∨ StrictAntiOn h (Ioo a' b')) := by
  set Ll := {t | ∃ u < t, ∀ s ∈ Ioo u t, h s < h t}
  set Lg := {t | ∃ u < t, ∀ s ∈ Ioo u t, h t < h s}
  set Rl := {t | ∃ u > t, ∀ s ∈ Ioo t u, h s < h t}
  set Rg := {t | ∃ u > t, ∀ s ∈ Ioo t u, h t < h s}
  have hLl : IsSemialgebraic Ll := by semialg
  have hLg : IsSemialgebraic Lg := by semialg
  have hRl : IsSemialgebraic Rl := by semialg
  have hRg : IsSemialgebraic Rg := by semialg
  have hI : IsSemialgebraic (Ioo a b) := by semialg
  -- on each side of a point the values are all larger or all smaller than the value at the point
  have hside (t : ℝ) (ht : t ∈ Ioo a b) : (t ∈ Ll ∨ t ∈ Lg) ∧ (t ∈ Rl ∨ t ∈ Rg) := by
    have hS : IsSemialgebraic {s | h s < h t} := by semialg
    have hne : ∀ᶠ s in 𝓝[≠] t, h s ≠ h t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)]
        with s hst hs using fun h' ↦ hst (hinj hs ht h')
    constructor
    · refine (hS.eventually_nhdsLT_or t).imp (fun h1 ↦ mem_nhdsLT_iff_exists_Ioo_subset.1 h1)
        fun h1 ↦ (mem_nhdsLT_iff_exists_Ioo_subset (s := {s | h t < h s})).1 ?_
      filter_upwards [h1, hne.filter_mono (nhdsWithin_mono t fun _ h ↦ ne_of_lt h)] with s h2 h3
      exact (not_lt.1 h2).lt_of_ne h3.symm
    · refine (hS.eventually_nhdsGT_or t).imp (fun h1 ↦ mem_nhdsGT_iff_exists_Ioo_subset.1 h1)
        fun h1 ↦ (mem_nhdsGT_iff_exists_Ioo_subset (s := {s | h t < h s})).1 ?_
      filter_upwards [h1, hne.filter_mono (nhdsWithin_mono t fun _ h ↦ ne_of_gt h)] with s h2 h3
      exact (not_lt.1 h2).lt_of_ne h3.symm
  -- strict local extrema are countably many, so the other two types are uncountably many
  have hcount : ((Ioo a b ∩ (Ll ∩ Rg)) ∪ (Ioo a b ∩ (Lg ∩ Rl))).Infinite := by
    intro hfin
    have h1 : (Ll ∩ Rl).Countable := countable_setOf_strict_local_max h
    have h2 : (Lg ∩ Rg).Countable := by
      have := countable_setOf_strict_local_max fun t ↦ -h t
      simp only [neg_lt_neg_iff] at this
      exact this
    refine hab.not_ge (Cardinal.Real.Ioo_countable_iff.1
      ((hfin.countable.union (h1.union h2)).mono fun t ht ↦ ?_))
    obtain ⟨h3 | h3, h4 | h4⟩ := hside t ht
    · exact .inr (.inl ⟨h3, h4⟩)
    · exact .inl (.inl ⟨ht, h3, h4⟩)
    · exact .inl (.inr ⟨ht, h3, h4⟩)
    · exact .inr (.inr ⟨h3, h4⟩)
  rcases infinite_union.1 hcount with h1 | h1
  · obtain ⟨a', b', hab', hs⟩ := (hI.inter (hLl.inter hRg)).exists_Ioo_subset_of_infinite h1
    exact ⟨a', b', hab', fun t ht ↦ (hs ht).1,
      .inl (strictMonoOn_of_local ordConnected_Ioo fun t ht ↦ (hs ht).2)⟩
  · obtain ⟨a', b', hab', hs⟩ := (hI.inter (hLg.inter hRl)).exists_Ioo_subset_of_infinite h1
    have := strictMonoOn_of_local (h := fun t ↦ -h t) (I := Ioo a' b') ordConnected_Ioo
      fun t ht ↦ by
      simp only [neg_lt_neg_iff]
      exact (hs ht).2
    exact ⟨a', b', hab', fun t ht ↦ (hs ht).1,
      .inr fun s hs t ht hst ↦ neg_lt_neg_iff.1 (this hs ht hst)⟩

/-- **The monotonicity theorem** (part of [Kurdyka, Lemma 2][Kurdyka1998], for semialgebraic
functions). For a semialgebraic function `h : ℝ → ℝ` there is a finite set `Z` such that `h` is
continuous at each point outside `Z`, and constant, strictly increasing or strictly decreasing on
each interval without points of `Z`. An interval is an order-connected set. The source is on
o-minimal structures and also has that `h` is continuously differentiable outside a finite set. -/
theorem exists_finset_continuousAt_strictMonoOn (hh : IsSemialgebraicFun h) :
    ∃ Z : Finset ℝ, (∀ t ∉ Z, ContinuousAt h t) ∧ ∀ I : Set ℝ, I.OrdConnected → Disjoint I Z →
      (∃ c, ∀ t ∈ I, h t = c) ∨ StrictMonoOn h I ∨ StrictAntiOn h I := by
  classical
  set D := {t | ∀ ε > 0, ∃ δ > 0, ∀ s, |s - t| < δ → |h s - h t| < ε}
  set C := {t | ∃ δ > 0, ∀ s, |s - t| < δ → h s = h t}
  set P := {t | (∃ u < t, ∀ s ∈ Ioo u t, h s < h t) ∧ ∃ u > t, ∀ s ∈ Ioo t u, h t < h s}
  set N := {t | (∃ u < t, ∀ s ∈ Ioo u t, h t < h s) ∧ ∃ u > t, ∀ s ∈ Ioo t u, h s < h t}
  have hD : IsSemialgebraic D := by semialg
  have hC : IsSemialgebraic C := by semialg
  have hP : IsSemialgebraic P := by semialg
  have hN : IsSemialgebraic N := by semialg
  have hD' (t : ℝ) : t ∈ D ↔ ContinuousAt h t := by
    simp only [D, mem_ofPred_eq, Metric.continuousAt_iff, Real.dist_eq]
  have hC' (t : ℝ) : t ∈ C ↔ ∀ᶠ s in 𝓝 t, h s = h t := by
    simp only [C, mem_ofPred_eq, Metric.eventually_nhds_iff, Real.dist_eq]
  -- each interval contains a point of `D` that is in `C`, `P` or `N`
  have hbad : (D ∩ (C ∪ (P ∪ N)))ᶜ.Finite := by
    refine (hD.inter (hC.union (hP.union hN))).compl.finite_of_interior_eq_empty ?_
    refine not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ ↦ ?_
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
    suffices ∃ t ∈ Ioo a b, t ∈ D ∩ (C ∪ (P ∪ N)) from
      let ⟨t, ht, h1⟩ := this
      hsub ht h1
    obtain ⟨a₁, b₁, h₁, hs₁, hc⟩ := exists_Ioo_const_or_injOn hh (hab.1.trans hab.2)
    rcases hc with ⟨y, hy⟩ | hinj
    · obtain ⟨t, ht⟩ := nonempty_Ioo.2 h₁
      have h2 : ∀ᶠ s in 𝓝 t, h s = h t := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (hy s hs).trans (hy t ht).symm
      exact ⟨t, hs₁ ht, (hD' t).2 (continuousAt_const.congr (h2.mono fun s h ↦ h.symm)),
        .inl ((hC' t).2 h2)⟩
    obtain ⟨a₂, b₂, h₂, hs₂, hm⟩ := exists_Ioo_strictMonoOn_of_injOn hh h₁ hinj
    have himg {g : ℝ → ℝ} (hg : IsSemialgebraicFun g) (hm : StrictMonoOn g (Ioo a₂ b₂)) :
        ∃ t ∈ Ioo a₂ b₂, ContinuousAt g t := by
      obtain ⟨c, d, hcd, h3⟩ := (IsSemialgebraic.image (by semialg)
        hg).exists_Ioo_subset_of_infinite ((Ioo_infinite h₂).image hm.injOn)
      exact exists_continuousAt_of_strictMonoOn hm hcd h3
    rcases hm with hm | hm
    · obtain ⟨t, ht, hct⟩ := himg hh hm
      exact ⟨t, hs₁ (hs₂ ht), (hD' t).2 hct, .inr (.inl
        ⟨⟨a₂, ht.1, fun s hs ↦ hm ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2⟩,
          b₂, ht.2, fun s hs ↦ hm ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1⟩)⟩
    · obtain ⟨t, ht, hct⟩ := himg hh.neg fun s hs t ht hst ↦ neg_lt_neg (hm hs ht hst)
      exact ⟨t, hs₁ (hs₂ ht), (hD' t).2 (by simpa using hct.neg), .inr (.inr
        ⟨⟨a₂, ht.1, fun s hs ↦ hm ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2⟩,
          b₂, ht.2, fun s hs ↦ hm ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1⟩)⟩
  obtain ⟨Z₁, h₁⟩ := hC.exists_finset_forall_uIcc
  obtain ⟨Z₂, h₂⟩ := hP.exists_finset_forall_uIcc
  obtain ⟨Z₃, h₃⟩ := hN.exists_finset_forall_uIcc
  have hgood (t : ℝ) (ht : t ∉ hbad.toFinset) : t ∈ D ∩ (C ∪ (P ∪ N)) :=
    not_not.1 fun h ↦ ht (hbad.mem_toFinset.2 h)
  refine ⟨hbad.toFinset ∪ (Z₁ ∪ (Z₂ ∪ Z₃)), fun t ht ↦ (hD' t).1
    (hgood t fun h ↦ ht (Finset.mem_union_left _ h)).1, fun I hI hIZ ↦ ?_⟩
  simp only [Finset.coe_union, disjoint_union_right] at hIZ
  obtain ⟨hZ₀, hZ₁, hZ₂, hZ₃⟩ := hIZ
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact .inl ⟨0, by simp⟩
  -- all points of `I` have the same type as `t₀`
  rcases (hgood t₀ (disjoint_left.1 hZ₀ ht₀)).2 with h0 | h0 | h0
  · exact .inl (exists_eq_of_local hI fun t ht ↦ (hC' t).1
      ((h₁ t₀ t (hZ₁.mono_left (hI.uIcc_subset ht₀ ht))).1 h0))
  · exact .inr (.inl (strictMonoOn_of_local hI fun t ht ↦
      (h₂ t₀ t (hZ₂.mono_left (hI.uIcc_subset ht₀ ht))).1 h0))
  · have := strictMonoOn_of_local (h := fun t ↦ -h t) hI fun t ht ↦ by
      simp only [neg_lt_neg_iff]
      exact (h₃ t₀ t (hZ₃.mono_left (hI.uIcc_subset ht₀ ht))).1 h0
    exact .inr (.inr fun s hs t ht hst ↦ neg_lt_neg_iff.1 (this hs ht hst))

/-- **The monotonicity theorem for a function on a subset** `s` of the line, for example on an
interval: only the graph of `h` over `s` has to be semialgebraic. There is a finite set `Z` such
that `h` is continuous at each point of `s` outside `Z`, and constant, strictly increasing or
strictly decreasing on each interval in `s` without points of `Z`. -/
theorem _root_.ConvexAnalysis.IsSemialgebraic.exists_finset_continuousAt_strictMonoOn {s : Set ℝ}
    (hh : IsSemialgebraic {p : ℝ × ℝ | p.1 ∈ s ∧ h p.1 = p.2}) :
    ∃ Z : Finset ℝ, (∀ t ∈ s, t ∉ Z → ContinuousAt h t) ∧
      ∀ I ⊆ s, I.OrdConnected → Disjoint I Z →
        (∃ c, ∀ t ∈ I, h t = c) ∨ StrictMonoOn h I ∨ StrictAntiOn h I := by
  classical
  have hs : IsSemialgebraic s := by
    refine (congrArg _ (ext fun v ↦ ?_)).mp hh.image_fst
    simp
  have hfin : (s \ interior s).Finite := by
    refine (hs.diff hs.interior).finite_of_interior_eq_empty (subset_empty_iff.1 fun x hx ↦ ?_)
    exact (interior_subset hx).2 (interior_mono sdiff_subset hx)
  obtain ⟨Z, h1, h2⟩ :=
    (isSemialgebraicFun_indicator hh).exists_finset_continuousAt_strictMonoOn
  refine ⟨Z ∪ hfin.toFinset, fun t ht htZ ↦ ?_, fun I hI hIo hIZ ↦ ?_⟩
  · have h3 : t ∈ interior s := by_contra fun h3 ↦
      htZ (Finset.mem_union_right _ (hfin.mem_toFinset.2 ⟨ht, h3⟩))
    exact (h1 t fun h ↦ htZ (Finset.mem_union_left _ h)).congr
      (mem_of_superset (isOpen_interior.mem_nhds h3) fun u hu ↦
      indicator_of_mem (interior_subset hu) h)
  · rw [Finset.coe_union, disjoint_union_right] at hIZ
    have heq : EqOn (s.indicator h) h I := fun t ht ↦ indicator_of_mem (hI ht) h
    refine (h2 I hIo hIZ.1).imp (fun ⟨c, hc⟩ ↦ ⟨c, fun t ht ↦ (heq ht).symm.trans (hc t ht)⟩)
      (Or.imp (fun h ↦ h.congr heq) fun h ↦ h.congr heq)

/-- A finite set of real numbers leaves an interval `(a, b)` to the right of each point `a`. -/
private theorem exists_disjoint_Ioo_right (Z : Finset ℝ) (a : ℝ) :
    ∃ b > a, Disjoint (Ioo a b) (Z : Set ℝ) := by
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (ConvexAnalysis.nhdsGT_le_cofinite a Z.finite_toSet.compl_mem_cofinite)
  exact ⟨b, hb, disjoint_left.2 h⟩

/-- A finite set of real numbers leaves an interval `(b, a)` to the left of each point `a`. -/
private theorem exists_disjoint_Ioo_left (Z : Finset ℝ) (a : ℝ) :
    ∃ b < a, Disjoint (Ioo b a) (Z : Set ℝ) := by
  obtain ⟨b, hb, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (ConvexAnalysis.nhdsLT_le_cofinite a Z.finite_toSet.compl_mem_cofinite)
  exact ⟨b, hb, disjoint_left.2 h⟩

/-- **Monotonicity to the right of a point**: a semialgebraic function is continuous on some
interval `(a, b)`, and constant, strictly increasing or strictly decreasing there. -/
theorem exists_strictMonoOn_Ioo_right (hh : IsSemialgebraicFun h) (a : ℝ) :
    ∃ b > a, ContinuousOn h (Ioo a b) ∧
      ((∃ c, ∀ t ∈ Ioo a b, h t = c) ∨ StrictMonoOn h (Ioo a b) ∨ StrictAntiOn h (Ioo a b)) := by
  obtain ⟨Z, h1, h2⟩ := hh.exists_finset_continuousAt_strictMonoOn
  obtain ⟨b, hb, hZ⟩ := exists_disjoint_Ioo_right Z a
  exact ⟨b, hb, fun t ht ↦ (h1 t (disjoint_left.1 hZ ht)).continuousWithinAt,
    h2 _ ordConnected_Ioo hZ⟩

/-- **Monotonicity to the left of a point**: a semialgebraic function is continuous on some
interval `(b, a)`, and constant, strictly increasing or strictly decreasing there. -/
theorem exists_strictMonoOn_Ioo_left (hh : IsSemialgebraicFun h) (a : ℝ) :
    ∃ b < a, ContinuousOn h (Ioo b a) ∧
      ((∃ c, ∀ t ∈ Ioo b a, h t = c) ∨ StrictMonoOn h (Ioo b a) ∨ StrictAntiOn h (Ioo b a)) := by
  obtain ⟨Z, h1, h2⟩ := hh.exists_finset_continuousAt_strictMonoOn
  obtain ⟨b, hb, hZ⟩ := exists_disjoint_Ioo_left Z a
  exact ⟨b, hb, fun t ht ↦ (h1 t (disjoint_left.1 hZ ht)).continuousWithinAt,
    h2 _ ordConnected_Ioo hZ⟩

/-- **A semialgebraic curve is continuous outside a finite set.** -/
theorem exists_finset_continuousAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {γ : ℝ → W} (hγ : IsSemialgebraicFun γ) : ∃ Z : Finset ℝ, ∀ t ∉ Z, ContinuousAt γ t := by
  classical
  have := hγ.finiteDimensional
  let e := (finBasis ℝ W).equivFunL
  have hi (i) : IsSemialgebraicFun fun t ↦ e (γ t) i := by fun_prop
  choose Z hZ _ using fun i ↦ (hi i).exists_finset_continuousAt_strictMonoOn
  refine ⟨Finset.univ.biUnion Z, fun t ht ↦ ?_⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at ht
  have : ContinuousAt (fun t ↦ e (γ t)) t := continuousAt_pi.2 fun i ↦ hZ i t (ht i)
  refine (e.symm.continuous.continuousAt.comp this).congr (.of_forall fun t ↦ ?_)
  exact e.symm_apply_apply (γ t)

/-! ### Growth at an end point -/

/-- The graph of a semialgebraic function of one variable lies on an algebraic curve: `Q (t, h t)`
is `0` for all `t`, with a polynomial `Q ≠ 0` in two variables. -/
theorem exists_mvPolynomial_eval_eq_zero (hh : IsSemialgebraicFun h) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ ∀ t, MvPolynomial.eval ![t, h t] Q = 0 := by
  classical
  have hh' : IsSemialgebraic {w : Fin 2 → ℝ | h (w 0) = w 1} := by semialg
  obtain ⟨F, hF⟩ := isSemialgebraic_pi_iff.1 hh'
  refine ⟨∏ P ∈ F.filter (· ≠ 0), P, ?_, fun t ↦ ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun P hP ↦ (Finset.mem_filter.1 hP).2
  -- otherwise all polynomials keep their signs on a vertical segment through `(t, h t)`
  by_contra hne
  rw [map_prod] at hne
  replace hne := Finset.prod_ne_zero_iff.1 hne
  have hev : ∀ P ∈ F, ∀ᶠ y in 𝓝 (h t),
      SignType.sign (MvPolynomial.eval ![t, y] P) =
        SignType.sign (MvPolynomial.eval ![t, h t] P) := by
    intro P hP
    by_cases hP0 : P = 0
    · simp [hP0]
    have hne' := hne P (Finset.mem_filter.2 ⟨hP, hP0⟩)
    have hc : Continuous fun y : ℝ ↦ MvPolynomial.eval ![t, y] P :=
      (MvPolynomial.continuous_eval P).comp (by fun_prop)
    rcases hne'.lt_or_gt with hlt | hlt
    · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hlt] with y hy
      rw [sign_neg hy, sign_neg hlt]
    · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hlt] with y hy
      rw [sign_pos hy, sign_pos hlt]
  obtain ⟨y, hy, hyne⟩ := ((((eventually_all_finset F).2 hev).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {h t}ᶜ ∈ 𝓝[≠] (h t))).exists
  have := hF ![t, h t] ![t, y] (fun P hP ↦ (hy P hP).symm) (by simp)
  exact hyne (by simpa using this.symm)

/-- Each monomial that is not dominant is small compared to the dominant one. -/
private theorem abs_pow_mul_pow_le {t v : ℝ} {j₀ k₀ N : ℕ} (m : Fin 2 →₀ ℕ) (ht : 0 < t)
    (ht1 : t ≤ 1) (hv1 : |v| ≤ 1) (htv : t ≤ |v| ^ N) (hN : k₀ + 1 ≤ N + m 1)
    (hm : m 0 = j₀ ∧ k₀ + 1 ≤ m 1 ∨ j₀ < m 0) :
    |t ^ m 0 * v ^ m 1| ≤ |v| * (t ^ j₀ * |v| ^ k₀) := by
  rw [abs_mul, abs_pow, abs_pow, abs_of_pos ht]
  have hv0 := abs_nonneg v
  rcases hm with ⟨h0, h1⟩ | h0
  · rw [h0]
    calc t ^ j₀ * |v| ^ m 1 ≤ t ^ j₀ * |v| ^ (k₀ + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv0 hv1 h1) (pow_nonneg ht.le _)
      _ = |v| * (t ^ j₀ * |v| ^ k₀) := by ring
  · have h2 : t ^ m 0 ≤ t ^ j₀ * |v| ^ N := by
      calc t ^ m 0 ≤ t ^ (j₀ + 1) := pow_le_pow_of_le_one ht.le ht1 h0
        _ = t ^ j₀ * t := pow_succ t j₀
        _ ≤ t ^ j₀ * |v| ^ N := mul_le_mul_of_nonneg_left htv (pow_nonneg ht.le _)
    calc t ^ m 0 * |v| ^ m 1 ≤ t ^ j₀ * |v| ^ N * |v| ^ m 1 :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hv0 _)
      _ = t ^ j₀ * |v| ^ (N + m 1) := by ring
      _ ≤ t ^ j₀ * |v| ^ (k₀ + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv0 hv1 hN) (pow_nonneg ht.le _)
      _ = |v| * (t ^ j₀ * |v| ^ k₀) := by ring

/-- The growth bound at `0` for real functions. -/
private theorem exists_abs_pow_le_zero (hh : IsSemialgebraicFun h)
    (h0 : Tendsto h (𝓝[>] 0) (𝓝 0)) : ∃ N : ℕ, 0 < N ∧ ∀ᶠ t in 𝓝[>] 0, |h t| ^ N ≤ t := by
  classical
  obtain ⟨Q, hQ0, hQ⟩ := hh.exists_mvPolynomial_eval_eq_zero
  set S := Q.support
  have hS : S.Nonempty := MvPolynomial.support_nonempty.2 hQ0
  set K := S.sup fun m ↦ m 1
  refine ⟨K + 1, K.succ_pos, ?_⟩
  have hset : IsSemialgebraic {t | |h t| ^ (K + 1) ≤ t} := by semialg
  refine (hset.eventually_nhdsGT_or 0).resolve_right fun hbad ↦ ?_
  -- the dominant monomial `m₀`: the least power of `t`, and among these the least power of `y`
  obtain ⟨m₁, hm₁S, hm₁⟩ := S.exists_min_image (fun m ↦ m 0) hS
  obtain ⟨m₀, hm₀S₀, hm₀⟩ := (S.filter fun m ↦ m 0 = m₁ 0).exists_min_image (fun m ↦ m 1)
    ⟨m₁, Finset.mem_filter.2 ⟨hm₁S, rfl⟩⟩
  obtain ⟨hm₀S, hm₀1⟩ := Finset.mem_filter.1 hm₀S₀
  set a₀ := Q.coeff m₀
  have ha₀ : a₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hm₀S
  set A := ∑ m ∈ S, |Q.coeff m|
  have hA : |a₀| ≤ A := Finset.single_le_sum (f := fun m ↦ |Q.coeff m|)
    (fun m _ ↦ abs_nonneg _) hm₀S
  have hApos : 0 < A := (abs_pos.2 ha₀).trans_le hA
  -- choose a good small `t`
  have ev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  have ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |h t| < min 1 (|a₀| / A) := by
    have := h0.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds (lt_min one_pos (div_pos (abs_pos.2 ha₀) hApos)))
  have ev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := (ev1.and (ev2.and (ev3.and hbad))).exists
  simp only [mem_ofPred_eq, not_le] at ht4
  set v := h t
  have hv1 : |v| ≤ 1 := (ht2.trans_le (min_le_left _ _)).le
  have hvA : |v| * A < |a₀| := (lt_div_iff₀ hApos).1 (ht2.trans_le (min_le_right _ _))
  have hvpos : 0 < |v| := by
    refine (abs_nonneg v).lt_of_ne fun hv ↦ ?_
    rw [← hv, zero_pow K.succ_ne_zero] at ht4
    exact ht4.not_gt ht3
  have hK (m) (hm : m ∈ S) : m 1 ≤ K := Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 1) hm
  -- the relation `Q (t, h t) = 0` as a sum of monomials
  have key := hQ t
  rw [MvPolynomial.eval_eq'] at key
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  rw [← Finset.add_sum_erase S _ hm₀S] at key
  set B := t ^ m₀ 0 * |v| ^ m₀ 1
  have hBpos : 0 < B := mul_pos (pow_pos ht3 _) (pow_pos hvpos _)
  have hrest : |∑ m ∈ S.erase m₀, Q.coeff m * (t ^ m 0 * v ^ m 1)| ≤ A * |v| * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ S.erase m₀, |Q.coeff m * (t ^ m 0 * v ^ m 1)|
        ≤ ∑ m ∈ S.erase m₀, |Q.coeff m| * (|v| * B) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hmS := Finset.mem_of_mem_erase hm
          have hmne := Finset.ne_of_mem_erase hm
          refine abs_pow_mul_pow_le m ht3 ht1.le hv1 ht4.le ?_ ?_
          · have := hK m₀ hm₀S
            omega
          · rcases (hm₁ m hmS).lt_or_eq with hj | hj
            · exact .inr (hm₀1.trans_lt hj)
            · refine .inl ⟨hj.symm.trans hm₀1.symm, ?_⟩
              refine (hm₀ m (Finset.mem_filter.2 ⟨hmS, hj.symm⟩)).lt_of_ne fun hk ↦ hmne ?_
              ext i
              fin_cases i
              · exact hj.symm.trans hm₀1.symm
              · exact hk.symm
      _ ≤ ∑ m ∈ S, |Q.coeff m| * (|v| * B) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hBpos.le)
      _ = A * |v| * B := by rw [← Finset.sum_mul]; ring
  have hlead : |a₀ * (t ^ m₀ 0 * v ^ m₀ 1)| = |a₀| * B := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos ht3]
  have hT := congrArg abs (eq_neg_of_add_eq_zero_left key)
  rw [abs_neg, hlead] at hT
  nlinarith [hrest, mul_lt_mul_of_pos_right hvA hBpos]

/-- **Growth at an end point**: a semialgebraic function `h` with `h t → 0` for `t → a+` tends to
`0` at least like a power of `t - a`, that is `|h t| ^ N ≤ t - a` for some `N ≥ 1` and all `t > a`
close to `a`. -/
theorem exists_abs_pow_le (hh : IsSemialgebraicFun h) (h0 : Tendsto h (𝓝[>] a) (𝓝 0)) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ t in 𝓝[>] a, |h t| ^ N ≤ t - a := by
  have h1 : Tendsto (fun t ↦ t + a) (𝓝[>] 0) (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Continuous.tendsto (by fun_prop : Continuous fun t : ℝ ↦ t + a) 0).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using lt_add_of_pos_left a ht
  have h2 : Tendsto (fun t ↦ t - a) (𝓝[>] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Continuous.tendsto (by fun_prop : Continuous fun t : ℝ ↦ t - a) a).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 ht
  have hh' : IsSemialgebraicFun fun t ↦ h (t + a) := by fun_prop
  obtain ⟨N, hN, h3⟩ := hh'.exists_abs_pow_le_zero (h0.comp h1)
  exact ⟨N, hN, by simpa using h2.eventually h3⟩

/-- **A length bound for a semialgebraic curve that converges at an end point.** Let `γ t → q` for
`t → a+`. There are a semialgebraic function `L` and an exponent `N ≥ 1` such that on some interval
`(a, b)` the maps `γ` and `L` are continuous, `‖γ t - γ s‖ ≤ L t - L s` for `s ≤ t`,
`‖γ t - q‖ ≤ L t` and `L t ^ N ≤ t - a`. So `L` is nonnegative and monotone on `(a, b)`, and
`L t → 0` for `t → a+`. The function `L` is a multiple of the sum of the distances
of the coordinates to their limits, which are monotone near `a`; it bounds the length of the curve
from `q` to `γ t`, and no derivatives are needed. -/
theorem exists_norm_sub_le_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {γ : ℝ → W}
    (hγ : IsSemialgebraicFun γ) {q : W} (hq : Tendsto γ (𝓝[>] a) (𝓝 q)) :
    ∃ L : ℝ → ℝ, IsSemialgebraicFun L ∧ Tendsto L (𝓝[>] a) (𝓝 0) ∧ ∃ N : ℕ, 0 < N ∧ ∃ b > a,
      ContinuousOn γ (Ioo a b) ∧ ContinuousOn L (Ioo a b) ∧
      (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t → ‖γ t - γ s‖ ≤ L t - L s) ∧
      ∀ t ∈ Ioo a b, ‖γ t - q‖ ≤ L t ∧ L t ^ N ≤ t - a := by
  classical
  have := hγ.finiteDimensional
  let e := (finBasis ℝ W).equivFunL
  have hi (i) : IsSemialgebraicFun fun t ↦ e (γ t) i := by fun_prop
  have hlim (i) : Tendsto (fun t ↦ e (γ t) i) (𝓝[>] a) (𝓝 (e q i)) :=
    ((continuous_apply i).comp e.continuous).continuousAt.tendsto.comp hq
  set C := ‖(e.symm : (Fin (finrank ℝ W) → ℝ) →L[ℝ] W)‖
  let L (t : ℝ) : ℝ := C * ∑ i, |e (γ t) i - e q i|
  have hL : IsSemialgebraicFun L := by fun_prop
  have hnorm (w : W) : ‖w‖ ≤ C * ∑ i, |e w i| := by
    calc ‖w‖ = ‖e.symm (e w)‖ := by rw [e.symm_apply_apply]
      _ ≤ C * ‖e w‖ := ContinuousLinearMap.le_opNorm (e.symm : _ →L[ℝ] W) (e w)
      _ ≤ C * ∑ i, |e w i| := by
        refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg
          (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)).2 fun i ↦ ?_) (norm_nonneg _)
        exact Finset.single_le_sum (f := fun i ↦ |e w i|) (fun i _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
  have hL0 : Tendsto L (𝓝[>] a) (𝓝 0) := by
    have : Tendsto L (𝓝[>] a) (𝓝 (C * ∑ i, |e q i - e q i|)) :=
      (tendsto_finsetSum _ fun i _ ↦ ((hlim i).sub_const _).abs).const_mul C
    simpa using this
  obtain ⟨N, hN, hpow⟩ := hL.exists_abs_pow_le hL0
  choose Z hZ hZ' using fun i ↦ (hi i).exists_finset_continuousAt_strictMonoOn
  obtain ⟨b₁, hb₁, hd⟩ := exists_disjoint_Ioo_right (Finset.univ.biUnion Z) a
  obtain ⟨b₂, hb₂, hpow'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpow
  set b := min b₁ b₂
  have hd' : ∀ t ∈ Ioo a b, ∀ i, t ∉ Z i := fun t ht ↦ by
    simpa using disjoint_left.1 hd ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hc (i) : ContinuousOn (fun t ↦ e (γ t) i) (Ioo a b) := fun t ht ↦
    (hZ i t (hd' t ht i)).continuousWithinAt
  have hγc : ContinuousOn γ (Ioo a b) :=
    (e.symm.continuous.comp_continuousOn (continuousOn_pi.2 hc)).congr fun t _ ↦
      (e.symm_apply_apply (γ t)).symm
  -- each coordinate moves away from its limit, so its distance to the limit adds up
  have hmono (i) (s) (hs : s ∈ Ioo a b) (t) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      |e (γ t) i - e (γ s) i| = |e (γ t) i - e q i| - |e (γ s) i - e q i| := by
    have hsm : ∀ᶠ r in 𝓝[>] a, r ∈ Ioo a b ∧ r ≤ s := by
      filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr using ⟨⟨hr.1, hr.2.trans hs.2⟩, hr.2.le⟩
    have hcase : MonotoneOn (fun t ↦ e (γ t) i) (Ioo a b) ∨
        AntitoneOn (fun t ↦ e (γ t) i) (Ioo a b) := by
      rcases hZ' i (Ioo a b) ordConnected_Ioo (disjoint_left.2 fun t ht ↦ hd' t ht i)
        with ⟨c, hc⟩ | h1 | h1
      · exact .inl fun s hs t ht _ ↦ ((hc s hs).trans (hc t ht).symm).le
      · exact .inl h1.monotoneOn
      · exact .inr h1.antitoneOn
    rcases hcase with h1 | h1
    · have h2 : e q i ≤ e (γ s) i := le_of_tendsto (hlim i) (hsm.mono fun r hr ↦ h1 hr.1 hs hr.2)
      have h3 : e (γ s) i ≤ e (γ t) i := h1 hs ht hst
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · have h2 : e (γ s) i ≤ e q i := ge_of_tendsto (hlim i) (hsm.mono fun r hr ↦ h1 hr.1 hs hr.2)
      have h3 : e (γ t) i ≤ e (γ s) i := h1 hs ht hst
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
  refine ⟨L, hL, hL0, N, hN, b, lt_min hb₁ hb₂, hγc, ?_, fun s hs t ht hst ↦ ?_,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
      ((hc i).sub continuousOn_const).abs)
  · refine (hnorm _).trans_eq ?_
    simp only [L, ← mul_sub, ← Finset.sum_sub_distrib, map_sub, Pi.sub_apply]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ hmono i s hs t ht hst)
  · simpa only [map_sub, Pi.sub_apply] using hnorm (γ t - q)
  · have h1 : 0 ≤ L t := mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    have h2 : |L t| ^ N ≤ t - a := hpow' ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    rwa [abs_of_nonneg h1] at h2

/-- **Growth of a curve at an end point**: if the semialgebraic curve `γ` tends to `q` for `t → a+`,
then `‖γ t - q‖ ^ N ≤ t - a` for some `N ≥ 1` and all `t > a` close to `a`. -/
theorem exists_norm_sub_pow_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {γ : ℝ → W}
    (hγ : IsSemialgebraicFun γ) {q : W} (hq : Tendsto γ (𝓝[>] a) (𝓝 q)) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ t in 𝓝[>] a, ‖γ t - q‖ ^ N ≤ t - a := by
  obtain ⟨L, -, -, N, hN, b, hb, -, -, -, h⟩ := hγ.exists_norm_sub_le_sub hq
  refine ⟨N, hN, mem_of_superset (Ioo_mem_nhdsGT hb) fun t ht ↦ ?_⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (h t ht).1 N).trans (h t ht).2

/-- Growth of a curve at a left end: if `γ t → q` for `t → a-`, then `‖γ t - q‖ ^ N ≤ a - t` for
some `N ≥ 1` and all `t < a` close to `a`. For real functions take `W = ℝ`. -/
theorem exists_norm_sub_pow_le_nhdsLT {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {γ : ℝ → W} (hγ : IsSemialgebraicFun γ) {q : W} (hq : Tendsto γ (𝓝[<] a) (𝓝 q)) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ t in 𝓝[<] a, ‖γ t - q‖ ^ N ≤ a - t := by
  have h : IsSemialgebraicFun fun t ↦ γ (-t) := by fun_prop
  obtain ⟨N, hN, h1⟩ := h.exists_norm_sub_pow_le (hq.comp tendsto_neg_nhdsGT_neg)
  exact ⟨N, hN, (tendsto_neg_nhdsLT.eventually h1).mono fun t ht ↦ by
    simpa [add_comm, sub_eq_add_neg] using ht⟩

/-- Growth of a curve at `∞`: if `γ t → q` for `t → ∞`, then `‖γ t - q‖ ^ N ≤ t⁻¹` for some `N ≥ 1`
and all large `t`. For real functions take `W = ℝ`. -/
theorem exists_norm_sub_pow_le_atTop {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {γ : ℝ → W} (hγ : IsSemialgebraicFun γ) {q : W} (hq : Tendsto γ atTop (𝓝 q)) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ t in atTop, ‖γ t - q‖ ^ N ≤ t⁻¹ := by
  have h : IsSemialgebraicFun fun t ↦ γ t⁻¹ := by fun_prop
  obtain ⟨N, hN, h1⟩ := h.exists_norm_sub_pow_le (hq.comp tendsto_inv_nhdsGT_zero)
  exact ⟨N, hN, (tendsto_inv_atTop_nhdsGT_zero.eventually h1).mono fun t ht ↦ by simpa using ht⟩

/-- Growth of a curve at `-∞`: if `γ t → q` for `t → -∞`, then `‖γ t - q‖ ^ N ≤ (-t)⁻¹` for some
`N ≥ 1` and all `t` close to `-∞`. For real functions take `W = ℝ`. -/
theorem exists_norm_sub_pow_le_atBot {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {γ : ℝ → W} (hγ : IsSemialgebraicFun γ) {q : W} (hq : Tendsto γ atBot (𝓝 q)) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ t in atBot, ‖γ t - q‖ ^ N ≤ (-t)⁻¹ := by
  have h : IsSemialgebraicFun fun t ↦ γ (-t) := by fun_prop
  obtain ⟨N, hN, h1⟩ := h.exists_norm_sub_pow_le_atTop (hq.comp tendsto_neg_atTop_atBot)
  exact ⟨N, hN, (tendsto_neg_atBot_atTop.eventually h1).mono fun t ht ↦ by simpa using ht⟩

end IsSemialgebraicFun

end ConvexAnalysis
