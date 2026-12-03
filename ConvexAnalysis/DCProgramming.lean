/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.EpsSubdifferential
public import ConvexAnalysis.KurdykaLojasiewicz
public import ConvexAnalysis.UniformConvexity

/-!
# d.c. programming: duality, optimality and the DCA

For the minimization of a difference `g - h` of convex functions, the convexity of `h` gives a
dual problem and a global optimality condition, and the linearization of `h` gives a descent
method.

* **Toland–Singer duality** [BC, Corollary 14.20][BC]: for any `g` and `h` proper, convex and
  lower semicontinuous, `inf_{dom g} (g - h) = inf_{dom h*} (h* - g*)`.
* **Global optimality** ([Hiriart-Urruty][HiriartUrruty1989]): `x` minimizes `g - h` on
  `dom g` iff `∂_ε h x ⊆ ∂_ε g x` for every `ε > 0`. At a global minimizer `∂h x ⊆ ∂g x`, so `x`
  is a critical point (`∂g x ∩ ∂h x ≠ ∅`) when `∂h x ≠ ∅`.
* **The DCA** of Pham Dinh Tao and Le Thi Hoai An: `yᵏ ∈ ∂h(xᵏ)`, `xᵏ⁺¹ ∈ ∂g*(yᵏ)`, that is,
  `yᵏ ∈ ∂g(xᵏ⁺¹)` (`xᵏ⁺¹` minimizes `g - ⟪yᵏ, ·⟫`). The values of `g - h` decrease, by
  `(ρ_g + ρ_h) / 2 ‖xᵏ⁺¹ - xᵏ‖²` for moduli of strong convexity `ρ_g`, `ρ_h`; if
  `ρ_g + ρ_h > 0` and `g - h` is bounded below, the steps tend to `0`. Limits of convergent
  subsequences of `(xᵏ, yᵏ)` are critical pairs, `ȳ ∈ ∂g x̄ ∩ ∂h x̄`, for lower semicontinuous
  `g`, `h`, with no convexity at all: `yᵏ` is an approximate subgradient of `g` at `xᵏ` with error
  the decrease of `g - h`, which tends to `0`.

## Main definitions

* `ConvexAnalysis.IsDCASeq g h x y`: `x`, `y` are iterates of the DCA for `g - h`.

## Main statements

* `ConvexAnalysis.iInf_sub_eq_iInf_fenchelConjugate_sub`: **Toland–Singer duality**
  [BC, Corollary 14.20][BC].
* `ConvexAnalysis.IsMinOn.epsSubdifferential_subset`,
  `ConvexAnalysis.isMinOn_sub_iff_epsSubdifferential_subset`: **Hiriart-Urruty's global
  optimality condition** for d.c. programs.
* `ConvexAnalysis.IsMinOn.subdifferential_subset`, `ConvexAnalysis.IsMinOn.exists_mem_inter`:
  the necessary condition `∂h x ⊆ ∂g x` and criticality at a global minimizer.
* `ConvexAnalysis.IsDCASeq.sub_add_le`, `ConvexAnalysis.IsDCASeq.sub_le`: **descent of the DCA**
  ([Pham Dinh–Le Thi][PhamDinhLeThi1997]).
* `ConvexAnalysis.IsDCASeq.tendsto_norm_sub`: the steps tend to `0` (`ρ_g + ρ_h > 0`, `g - h`
  bounded below).
* `ConvexAnalysis.hasSubgradientAt_of_tendsto_hasEpsSubgradientAt`: the closed graph of
  approximate subgradients `∂_ε f` as `ε → 0`, for any lower semicontinuous `f`.
* `ConvexAnalysis.IsDCASeq.hasEpsSubgradientAt`: `y (k + 1) ∈ ∂_ε g (x (k + 1))` with `ε` the
  decrease of `g - h` in the next step.
* `ConvexAnalysis.IsDCASeq.hasSubgradientAt_of_tendsto`,
  `ConvexAnalysis.IsDCASeq.exists_hasSubgradientAt_of_mapClusterPt`: **limit points of the DCA
  are critical**, for lower semicontinuous `g`, `h` (and bounded `y` for cluster points).

## Implementation notes

* Functions are `EReal`-valued, as in the convex analysis files; `g - h` uses Mathlib's
  subtraction on `EReal`, where `⊤ - ⊤ = ⊥`. Following [BC], the d.c. program is the
  minimization of `g - h` on `dom g`, where `g` is finite; the dual problem minimizes
  `h* - g*` on `dom h*`. Off these domains the convention would change the infima.
* The global optimality condition is proved for `h` convex and lower semicontinuous and `g`
  arbitrary, with `g x` and `h x` finite; its necessity needs no convexity. The proof of
  sufficiency writes `h` as the supremum of its affine minorants `⟪v, ·⟫ - h* v` (Fenchel–Moreau)
  and uses that `v ∈ ∂_ε h x` for `ε = h x + h* v - ⟪x, v⟫` (plus any `η > 0`).
* The DCA step is the hypothesis `HasSubgradientAt g (y k) (x (k + 1))`, which is
  `x (k + 1) ∈ ∂g* (y k)` for `g ∈ Γ₀`
  (`ConvexAnalysis.ConvexFun.hasSubgradientAt_fenchelConjugate_iff`)
  and says that `x (k + 1)` minimizes `g - ⟪y k, ·⟫` with a finite value
  (`ConvexAnalysis.hasSubgradientAt_iff_isMinOn_add_inner`). The descent needs no convexity, only
  the subgradient inequalities; strong convexity enters through
  `ConvexAnalysis.StrongConvexFun.add_inner_add_le`; the steps tending to `0` use
  `ConvexAnalysis.tendsto_norm_sub_of_descent`. Criticality of limits needs neither convexity nor
  strong convexity nor steps tending to `0`: the values are bounded below along a convergent
  subsequence with `y` bounded there (by the subgradient inequalities at `x 0` and `x 1`), so
  they converge, and the approximate subgradients `y (k + 1) ∈ ∂_{εₖ} g (x (k + 1))` with
  `εₖ → 0` pass to the limit by lower semicontinuity.
* [HT] does not treat these topics: it points to Hiriart-Urruty (1989) for global optimality
  conditions of differences of convex functions ([HT, Section I.1][HT]) and to Toland and Singer
  for the duality ([HT, Section I.3.2][HT]); its d.c. chapters (Sections I.3 and X.1) work with
  the canonical d.c. program and outer approximation. The necessary optimality condition it
  derives from its duality between objective and constraints ([HT, Theorem X.1][HT]) is
  `ConvexAnalysis.IsMinOn.reverseConvex_nonpos` in `ConvexAnalysis.DCFunctions`, and the duality
  itself ([HT, Section X.1.1][HT]) is not formalized. The results here follow [BC],
  Hiriart-Urruty and Pham Dinh–Le Thi.
* Mathlib has none of this, and no open Mathlib pull request covers it (searched on 2026-12-03
  for "Toland", "DC programming", "difference of convex", "DCA"). ReasBook states
  [BC, Corollary 14.20][BC] (`toland_singer_inf_sub_eq_inf_conjugate_sub`) without proof
  (`sorry`, searched on 2026-12-03); optlib has none.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Section 14.5 (Proposition 14.19, Corollary 14.20).
* [J. F. Toland, *A duality principle for non-convex optimisation and the calculus of
  variations*][Toland1979], Arch. Rational Mech. Anal. 71 (1979), 41–61.
* [I. Singer, *A Fenchel–Rockafellar type duality theorem for maximization*][Singer1979], Bull.
  Austral. Math. Soc. 20 (1979), 193–198.
* [J.-B. Hiriart-Urruty, *From convex optimization to nonconvex optimization. Necessary and
  sufficient conditions for global optimality*][HiriartUrruty1989], in: Nonsmooth Optimization and
  Related Topics, Plenum, 1989, 219–239.
* [Pham Dinh Tao, Le Thi Hoai An, *Convex analysis approach to d.c. programming: theory,
  algorithms and applications*][PhamDinhLeThi1997], Acta Math. Vietnam. 22 (1997), 289–355.

## Tags

d.c. programming, difference of convex functions, Toland duality, Toland–Singer duality, global
optimality condition, ε-subdifferential, DCA, critical point
-/

@[expose] public section

open Set Filter Topology

open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g h : H → EReal}

/-- An `EReal` that is neither `⊥` nor `⊤` is a real number (Mathlib states it only as
`EReal.coe_toReal`). -/
private theorem exists_coe_of_ne {a : EReal} (h1 : a ≠ ⊥) (h2 : a ≠ ⊤) : ∃ r : ℝ, a = r :=
  ⟨a.toReal, (EReal.coe_toReal h2 h1).symm⟩

/-! ### Toland–Singer duality -/

section Toland

variable [CompleteSpace H]

/-- Toland–Singer duality for proper `g`; see
`ConvexAnalysis.iInf_sub_eq_iInf_fenchelConjugate_sub`. -/
private theorem iInf_sub_eq_iInf_fenchelConjugate_sub_of_isProper (hg : IsProper g)
    (hhc : ConvexFun h) (hhl : LowerSemicontinuous h) (hh : IsProper h) :
    ⨅ x ∈ effectiveDomain g, (g x - h x) =
      ⨅ v ∈ effectiveDomain (fenchelConjugate h),
        (fenchelConjugate h v - fenchelConjugate g v) := by
  obtain ⟨x₀, hx₀⟩ := hg.nonempty_effectiveDomain
  obtain ⟨v₀, hv₀⟩ := (hh.isProper_fenchelConjugate hhc hhl).nonempty_effectiveDomain
  have hbg : ∀ v, ⊥ < fenchelConjugate g v := bot_lt_fenchelConjugate hx₀
  have hbh : ∀ v, ⊥ < fenchelConjugate h v :=
    bot_lt_fenchelConjugate hh.nonempty_effectiveDomain.some_mem
  have hFM := hhc.fenchelConjugate_fenchelConjugate_eq hhl fun x ↦ (hh.bot_lt x).ne'
  apply le_antisymm
  · refine le_iInf₂ fun v hv ↦ ?_
    obtain ⟨s, hs⟩ := exists_coe_of_ne (hbh v).ne' hv.ne
    rw [hs]
    generalize hL : ⨅ x ∈ effectiveDomain g, (g x - h x) = L
    induction L using EReal.rec with
    | bot => exact bot_le
    | top =>
      exfalso
      have hle : (⊤ : EReal) ≤ g x₀ - h x₀ := hL ▸ iInf₂_le x₀ hx₀
      obtain ⟨r, hr⟩ := exists_coe_of_ne (hg.bot_lt x₀).ne' hx₀.ne
      rcases eq_top_or_lt_top (h x₀) with ht | ht
      · rw [hr, ht, EReal.sub_top] at hle; exact absurd hle (by simp)
      · obtain ⟨d, hd⟩ := exists_coe_of_ne (hh.bot_lt x₀).ne' ht.ne
        rw [hr, hd, ← EReal.coe_sub, top_le_iff] at hle
        exact EReal.coe_ne_top _ hle
    | coe ℓ =>
      have hgv : fenchelConjugate g v ≤ ((s - ℓ : ℝ) : EReal) := by
        refine fenchelConjugate_le_iff.2 fun x ↦ ?_
        rcases eq_top_or_lt_top (g x) with hgx | hgx
        · rw [hgx, EReal.sub_top]; exact bot_le
        obtain ⟨r, hr⟩ := exists_coe_of_ne (hg.bot_lt x).ne' hgx.ne
        have hle : (ℓ : EReal) ≤ g x - h x := hL ▸ iInf₂_le x hgx
        have hfy : ((⟪x, v⟫_ℝ : ℝ) : EReal) - h x ≤ s := hs ▸ inner_sub_le_fenchelConjugate h x v
        rcases eq_top_or_lt_top (h x) with hhx | hhx
        · rw [hr, hhx, EReal.sub_top] at hle; exact absurd hle (by simp)
        obtain ⟨d, hd⟩ := exists_coe_of_ne (hh.bot_lt x).ne' hhx.ne
        rw [hr, hd, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
        rw [hd, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
        rw [hr, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      obtain ⟨t, ht⟩ := exists_coe_of_ne (hbg v).ne' (hgv.trans_lt (EReal.coe_lt_top _)).ne
      rw [ht, EReal.coe_le_coe_iff] at hgv
      rw [ht, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  · refine le_iInf₂ fun x hx ↦ ?_
    obtain ⟨r, hr⟩ := exists_coe_of_ne (hg.bot_lt x).ne' hx.ne
    rw [hr]
    generalize hR : ⨅ v ∈ effectiveDomain (fenchelConjugate h),
      (fenchelConjugate h v - fenchelConjugate g v) = R
    induction R using EReal.rec with
    | bot => exact bot_le
    | top =>
      exfalso
      have hle : (⊤ : EReal) ≤ fenchelConjugate h v₀ - fenchelConjugate g v₀ := hR ▸ iInf₂_le v₀ hv₀
      obtain ⟨s, hs⟩ := exists_coe_of_ne (hbh v₀).ne' hv₀.ne
      rcases eq_top_or_lt_top (fenchelConjugate g v₀) with ht | ht
      · rw [hs, ht, EReal.sub_top] at hle; exact absurd hle (by simp)
      · obtain ⟨t, ht'⟩ := exists_coe_of_ne (hbg v₀).ne' ht.ne
        rw [hs, ht', ← EReal.coe_sub, top_le_iff] at hle
        exact EReal.coe_ne_top _ hle
    | coe ρ =>
      have hhx : h x ≤ ((r - ρ : ℝ) : EReal) := by
        rw [← hFM]
        refine fenchelConjugate_le_iff.2 fun v ↦ ?_
        rcases eq_top_or_lt_top (fenchelConjugate h v) with hv | hv
        · rw [hv, EReal.sub_top]; exact bot_le
        obtain ⟨s, hs⟩ := exists_coe_of_ne (hbh v).ne' hv.ne
        have hle : (ρ : EReal) ≤ fenchelConjugate h v - fenchelConjugate g v := hR ▸ iInf₂_le v hv
        have hfy : ((⟪x, v⟫_ℝ : ℝ) : EReal) - g x ≤ fenchelConjugate g v :=
          inner_sub_le_fenchelConjugate g x v
        rcases eq_top_or_lt_top (fenchelConjugate g v) with hgv | hgv
        · rw [hs, hgv, EReal.sub_top] at hle; exact absurd hle (by simp)
        obtain ⟨t, ht⟩ := exists_coe_of_ne (hbg v).ne' hgv.ne
        rw [hs, ht, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
        rw [hr, ht, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
        rw [hs, ← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_comm]
        linarith
      obtain ⟨d, hd⟩ := exists_coe_of_ne (hh.bot_lt x).ne' (hhx.trans_lt (EReal.coe_lt_top _)).ne
      rw [hd, EReal.coe_le_coe_iff] at hhx
      rw [hd, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- **Toland–Singer duality** [BC, Corollary 14.20][BC]: for `h` proper, convex and lower
semicontinuous and any `g`, `inf_{x ∈ dom g} (g x - h x) = inf_{v ∈ dom h*} (h* v - g* v)`. [BC]
assumes `g ∈ Γ₀(H)`; neither convexity nor lower semicontinuity nor properness of `g` is needed
(compare [BC, Proposition 14.19][BC]): if `g` takes the value `⊥`, both sides are `⊥`, and if
`g ≡ ⊤`, both are `⊤`. -/
theorem iInf_sub_eq_iInf_fenchelConjugate_sub (hhc : ConvexFun h) (hhl : LowerSemicontinuous h)
    (hh : IsProper h) :
    ⨅ x ∈ effectiveDomain g, (g x - h x) =
      ⨅ v ∈ effectiveDomain (fenchelConjugate h),
        (fenchelConjugate h v - fenchelConjugate g v) := by
  obtain ⟨v₀, hv₀⟩ := (hh.isProper_fenchelConjugate hhc hhl).nonempty_effectiveDomain
  have hbh : ∀ v, ⊥ < fenchelConjugate h v :=
    bot_lt_fenchelConjugate hh.nonempty_effectiveDomain.some_mem
  by_cases hbot : ∃ x, g x = ⊥
  · obtain ⟨x₀, hx₀⟩ := hbot
    have hdom : x₀ ∈ effectiveDomain g := by
      rw [mem_effectiveDomain, hx₀]; exact bot_lt_top
    have hL : ⨅ x ∈ effectiveDomain g, (g x - h x) = ⊥ :=
      le_bot_iff.1 ((iInf₂_le x₀ hdom).trans (by rw [hx₀, EReal.bot_sub]))
    have hR : ⨅ v ∈ effectiveDomain (fenchelConjugate h),
        (fenchelConjugate h v - fenchelConjugate g v) = ⊥ :=
      le_bot_iff.1 ((iInf₂_le v₀ hv₀).trans
        (by rw [fenchelConjugate_eq_top_of_eq_bot hx₀, EReal.sub_top]))
    rw [hL, hR]
  push Not at hbot
  rcases (effectiveDomain g).eq_empty_or_nonempty with he | hne
  · have hgtop : g = ⊤ := funext fun x ↦ by
      by_contra hx
      exact (he.subset (show x ∈ effectiveDomain g from lt_top_iff_ne_top.2 hx) :)
    rw [he, hgtop, fenchelConjugate_top]
    simp only [mem_empty_iff_false, iInf_false, iInf_top, Pi.bot_apply]
    refine (iInf₂_eq_top.2 fun v _ ↦ ?_).symm
    rw [sub_eq_add_neg, EReal.neg_bot]
    exact EReal.add_top_of_ne_bot (hbh v).ne'
  · exact iInf_sub_eq_iInf_fenchelConjugate_sub_of_isProper
      ⟨fun x ↦ bot_lt_iff_ne_bot.2 (hbot x), hne⟩ hhc hhl hh

end Toland

/-! ### Global optimality -/

section Optimality

variable {x : H}

/-- **Necessity of Hiriart-Urruty's condition**: if `x` minimizes `g - h` on `dom g` and `g x` is
finite, then `∂_ε h x ⊆ ∂_ε g x` for every `ε`. No convexity is needed. -/
theorem IsMinOn.epsSubdifferential_subset (hmin : IsMinOn (fun z ↦ g z - h z) (effectiveDomain g) x)
    (hgx : x ∈ effectiveDomain g) (hgb : ⊥ < g x) (ε : ℝ) :
    epsSubdifferential ε h x ⊆ epsSubdifferential ε g x := by
  intro u hu
  obtain ⟨a, ha⟩ := exists_coe_of_ne hgb.ne' hgx.ne
  obtain ⟨b, hb⟩ := exists_coe_of_ne (mem_epsSubdifferential.1 hu).bot_lt.ne'
    (mem_epsSubdifferential.1 hu).mem_effectiveDomain.ne
  rw [mem_epsSubdifferential, hasEpsSubgradientAt_iff_of_eq_coe hb] at hu
  rw [mem_epsSubdifferential, hasEpsSubgradientAt_iff_of_eq_coe ha]
  intro y
  rcases eq_top_or_lt_top (g y) with hgy | hgy
  · rw [hgy]; exact le_top
  have hle : g x - h x ≤ g y - h y := hmin hgy
  have huy := hu y
  rw [ha, hb, ← EReal.coe_sub] at hle
  rcases eq_bot_or_bot_lt (g y) with hgy' | hgy'
  · rw [hgy', EReal.bot_sub] at hle; exact absurd hle (not_le.2 (EReal.bot_lt_coe _))
  obtain ⟨c, hc⟩ := exists_coe_of_ne hgy'.ne' hgy.ne
  rcases eq_top_or_lt_top (h y) with hhy | hhy
  · rw [hc, hhy, EReal.sub_top] at hle; exact absurd hle (not_le.2 (EReal.bot_lt_coe _))
  obtain ⟨d, hd⟩ := exists_coe_of_ne (lt_of_lt_of_le (EReal.bot_lt_coe _) huy).ne' hhy.ne
  rw [hc, hd, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  rw [hd, EReal.coe_le_coe_iff] at huy
  rw [hc, EReal.coe_le_coe_iff]
  linarith

/-- At a global minimizer of `g - h` on `dom g` with `g x` finite, `∂h x ⊆ ∂g x`
(the case `ε = 0` of `ConvexAnalysis.IsMinOn.epsSubdifferential_subset`). -/
theorem IsMinOn.subdifferential_subset (hmin : IsMinOn (fun z ↦ g z - h z) (effectiveDomain g) x)
    (hgx : x ∈ effectiveDomain g) (hgb : ⊥ < g x) : subdifferential h x ⊆ subdifferential g x := by
  rw [← epsSubdifferential_zero, ← epsSubdifferential_zero]
  exact IsMinOn.epsSubdifferential_subset hmin hgx hgb 0

/-- **A global minimizer of a d.c. function is critical**: if `x` minimizes `g - h` on `dom g`,
`g x` is finite and `h` has a subgradient at `x`, then `∂g x ∩ ∂h x ≠ ∅`. -/
theorem IsMinOn.exists_mem_inter (hmin : IsMinOn (fun z ↦ g z - h z) (effectiveDomain g) x)
    (hgx : x ∈ effectiveDomain g) (hgb : ⊥ < g x) {u : H} (hu : HasSubgradientAt h u x) :
    ∃ u, HasSubgradientAt g u x ∧ HasSubgradientAt h u x :=
  ⟨u, IsMinOn.subdifferential_subset hmin hgx hgb hu, hu⟩

/-- **Hiriart-Urruty's global optimality condition** for d.c. programs
([Hiriart-Urruty][HiriartUrruty1989]): let `h` be convex and lower semicontinuous and `g x`,
`h x` finite. Then `x` minimizes `g - h` on `dom g` iff `∂_ε h x ⊆ ∂_ε g x` for every `ε > 0`.
Here `g` is arbitrary; the proof writes `h` as the supremum of its affine minorants. -/
theorem isMinOn_sub_iff_epsSubdifferential_subset [CompleteSpace H] (hhc : ConvexFun h)
    (hhl : LowerSemicontinuous h) (hgx : x ∈ effectiveDomain g) (hgb : ⊥ < g x)
    (hhx : x ∈ effectiveDomain h) (hhb : ⊥ < h x) :
    IsMinOn (fun z ↦ g z - h z) (effectiveDomain g) x ↔
      ∀ ε > 0, epsSubdifferential ε h x ⊆ epsSubdifferential ε g x := by
  refine ⟨fun hmin ε _ ↦ IsMinOn.epsSubdifferential_subset hmin hgx hgb ε, fun hsub ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_coe_of_ne hgb.ne' hgx.ne
  obtain ⟨b, hb⟩ := exists_coe_of_ne hhb.ne' hhx.ne
  have hne : ∀ z, h z ≠ ⊥ := hhc.ne_bot_of_lowerSemicontinuous (hhl x) hb
  have hFM := hhc.fenchelConjugate_fenchelConjugate_eq hhl hne
  intro y hy
  -- `g y > ⊥`: an `ε`-subgradient of `h` at `x` is one of `g`
  obtain ⟨u, hu⟩ := hhc.nonempty_epsSubdifferential hhl hhx hhb one_pos
  have hgu := hsub 1 one_pos hu
  rw [mem_epsSubdifferential, hasEpsSubgradientAt_iff_of_eq_coe ha] at hgu
  obtain ⟨c, hc⟩ := exists_coe_of_ne (lt_of_lt_of_le (EReal.bot_lt_coe _) (hgu y)).ne' hy.ne
  -- `h y ≤ c - a + b`, through `h = h**`
  have hhy : h y ≤ ((c - a + b : ℝ) : EReal) := by
    rw [← hFM]
    refine fenchelConjugate_le_iff.2 fun v ↦ ?_
    rcases eq_top_or_lt_top (fenchelConjugate h v) with hv | hv
    · rw [hv, EReal.sub_top]; exact bot_le
    obtain ⟨s, hs⟩ := exists_coe_of_ne (bot_lt_fenchelConjugate hhx v).ne' hv.ne
    have hfy : ((⟪x, v⟫_ℝ : ℝ) : EReal) - h x ≤ fenchelConjugate h v :=
      inner_sub_le_fenchelConjugate h x v
    rw [hb, hs, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
    rw [hs, ← EReal.coe_sub, EReal.coe_le_coe_iff, real_inner_comm]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hvh : v ∈ epsSubdifferential (b + s - ⟪x, v⟫_ℝ + η) h x := by
      rw [mem_epsSubdifferential, hasEpsSubgradientAt_iff_fenchelConjugate_le hb, hs,
        EReal.coe_le_coe_iff]
      linarith
    have hvg := hsub _ (by linarith) hvh
    rw [mem_epsSubdifferential, hasEpsSubgradientAt_iff_of_eq_coe ha] at hvg
    have := hvg y
    rw [hc, EReal.coe_le_coe_iff, inner_sub_left] at this
    linarith
  obtain ⟨d, hd⟩ := exists_coe_of_ne (hne y) (hhy.trans_lt (EReal.coe_lt_top _)).ne
  rw [hd, EReal.coe_le_coe_iff] at hhy
  show g x - h x ≤ g y - h y
  rw [ha, hb, hc, hd, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

end Optimality

/-! ### The DCA -/

section DCA

/-- `x` minimizes `g - ⟪y, ·⟫` with a finite value iff `y ∈ ∂g x`: the DCA step `xᵏ⁺¹ ∈ ∂g*(yᵏ)`
as a convex minimization. -/
theorem hasSubgradientAt_iff_isMinOn_add_inner {y x : H} :
    HasSubgradientAt g y x ↔
      x ∈ effectiveDomain g ∧ ⊥ < g x ∧
        IsMinOn (fun z ↦ g z + ((⟪-y, z⟫_ℝ : ℝ) : EReal)) univ x := by
  have e := hasSubgradientAt_add_inner_iff (f := g) (a := -y) (u := 0) (x := x)
  rw [zero_sub, neg_neg] at e
  rw [← e, hasSubgradientAt_zero_iff, mem_effectiveDomain, mem_effectiveDomain]
  have key : ∀ (a : EReal) (c : ℝ), (a + c < ⊤ ∧ ⊥ < a + c) ↔ (a < ⊤ ∧ ⊥ < a) := by
    intro a c
    induction a using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => simp [← EReal.coe_add]
  rw [← and_assoc, ← and_assoc, key]

/-- Iterates of the **DCA** (Pham Dinh Tao, Le Thi Hoai An) for minimizing `g - h`:
`y k ∈ ∂h (x k)` and `y k ∈ ∂g (x (k + 1))`, that is, `x (k + 1) ∈ ∂g* (y k)` for `g ∈ Γ₀`, or
`x (k + 1)` minimizes `g - ⟪y k, ·⟫` (`ConvexAnalysis.hasSubgradientAt_iff_isMinOn_add_inner`). -/
def IsDCASeq (g h : H → EReal) (x y : ℕ → H) : Prop :=
  ∀ k, HasSubgradientAt h (y k) (x k) ∧ HasSubgradientAt g (y k) (x (k + 1))

variable {x y : ℕ → H}

/-- The core of the descent of the DCA: the two subgradient inequalities with moduli
`ρg`, `ρh` give the decrease `(ρg + ρh) / 2 ‖x (k + 1) - x k‖²`. -/
private theorem sub_add_le_of_inequalities (hseq : IsDCASeq g h x y) {ρg ρh : ℝ} (k : ℕ)
    (hh' : h (x k) + ((⟪x (k + 1) - x k, y k⟫_ℝ + ρh / 2 * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤
      h (x (k + 1)))
    (hg' : g (x (k + 1)) + ((⟪x k - x (k + 1), y k⟫_ℝ + ρg / 2 * ‖x k - x (k + 1)‖ ^ 2 : ℝ) :
      EReal) ≤ g (x k)) :
    g (x (k + 1)) - h (x (k + 1)) + (((ρg + ρh) / 2 * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤
      g (x k) - h (x k) := by
  obtain ⟨b, hb⟩ := (hseq k).1.exists_coe
  obtain ⟨b', hb'⟩ := (hseq (k + 1)).1.exists_coe
  obtain ⟨a', ha'⟩ := (hseq k).2.exists_coe
  rcases eq_top_or_lt_top (g (x k)) with hgk | hgk
  · rw [hgk, hb, EReal.top_sub_coe]; exact le_top
  obtain ⟨a, ha⟩ := exists_coe_of_ne ((hseq k).2.isProper.bot_lt (x k)).ne' hgk.ne
  rw [hb, hb', ← EReal.coe_add, EReal.coe_le_coe_iff] at hh'
  rw [ha, ha', ← EReal.coe_add, EReal.coe_le_coe_iff] at hg'
  rw [ha, ha', hb, hb', ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have e1 : ⟪x k - x (k + 1), y k⟫_ℝ = -⟪x (k + 1) - x k, y k⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  have e2 : ‖x k - x (k + 1)‖ = ‖x (k + 1) - x k‖ := norm_sub_rev _ _
  rw [e1, e2] at hg'
  linarith

/-- **Descent of the DCA** ([Pham Dinh–Le Thi][PhamDinhLeThi1997]): if `g` and `h` are strongly
convex with moduli `ρg`, `ρh` (`StrongConvexFun 0` is convexity), then
`(g - h) (x (k + 1)) + (ρg + ρh) / 2 ‖x (k + 1) - x k‖² ≤ (g - h) (x k)`. -/
theorem IsDCASeq.sub_add_le (hseq : IsDCASeq g h x y) {ρg ρh : ℝ} (hg : StrongConvexFun ρg g)
    (hh : StrongConvexFun ρh h) (k : ℕ) :
    g (x (k + 1)) - h (x (k + 1)) + (((ρg + ρh) / 2 * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤
      g (x k) - h (x k) :=
  sub_add_le_of_inequalities hseq k (hh.add_inner_add_le (hseq k).1 _)
    (hg.add_inner_add_le (hseq k).2 _)

/-- **The DCA decreases `g - h`**: `(g - h) (x (k + 1)) ≤ (g - h) (x k)`. Only the subgradient
inequalities are used; no convexity is needed. -/
theorem IsDCASeq.sub_le (hseq : IsDCASeq g h x y) (k : ℕ) :
    g (x (k + 1)) - h (x (k + 1)) ≤ g (x k) - h (x k) := by
  have := sub_add_le_of_inequalities (ρg := 0) (ρh := 0) hseq k
    (by simpa using (hseq k).1.le (x (k + 1))) (by simpa using (hseq k).2.le (x k))
  simpa using this

/-- Along the DCA, `g - h` is bounded below by any lower bound on `dom g`. -/
theorem IsDCASeq.le_sub (hseq : IsDCASeq g h x y) {m : ℝ}
    (hm : ∀ z ∈ effectiveDomain g, (m : EReal) ≤ g z - h z) (k : ℕ) :
    (m : EReal) ≤ g (x k) - h (x k) := by
  rcases eq_top_or_lt_top (g (x k)) with hgk | hgk
  · obtain ⟨b, hb⟩ := (hseq k).1.exists_coe
    rw [hgk, hb, EReal.top_sub_coe]; exact le_top
  · exact hm _ hgk

/-- **The steps of the DCA tend to `0`** if `ρg + ρh > 0` (strong convexity moduli) and `g - h` is
bounded below on `dom g` ([Pham Dinh–Le Thi][PhamDinhLeThi1997]). -/
theorem IsDCASeq.tendsto_norm_sub (hseq : IsDCASeq g h x y) {ρg ρh : ℝ}
    (hg : StrongConvexFun ρg g) (hh : StrongConvexFun ρh h) (hρ : 0 < ρg + ρh) {m : ℝ}
    (hm : ∀ z ∈ effectiveDomain g, (m : EReal) ≤ g z - h z) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  refine tendsto_norm_sub_of_descent (f := fun z ↦ g z - h z) (a := (ρg + ρh) / 2)
    (by positivity) (hseq.sub_add_le hg hh) ?_ (hseq.le_sub hm)
  obtain ⟨a, ha⟩ := (hseq 0).2.exists_coe
  obtain ⟨b, hb⟩ := (hseq 1).1.exists_coe
  simp only [zero_add] at ha
  rw [ha, hb, ← EReal.coe_sub]
  exact EReal.coe_lt_top _

/-- Along the DCA, `y (k + 1)` is an approximate subgradient of `g` at `x (k + 1)` (not only at
`x (k + 2)`), with the error `(g - h) (x (k + 1)) - (g - h) (x (k + 2))`, the decrease of the
values: `g z ≥ g (x (k + 2)) + ⟪z - x (k + 2), y (k + 1)⟫` and
`h (x (k + 2)) ≥ h (x (k + 1)) + ⟪x (k + 2) - x (k + 1), y (k + 1)⟫`. -/
theorem IsDCASeq.hasEpsSubgradientAt (hseq : IsDCASeq g h x y) (k : ℕ) :
    HasEpsSubgradientAt (((g (x (k + 1))).toReal - (h (x (k + 1))).toReal) -
      ((g (x (k + 2))).toReal - (h (x (k + 2))).toReal)) g (y (k + 1)) (x (k + 1)) := by
  obtain ⟨a, ha⟩ := (hseq k).2.exists_coe
  obtain ⟨b, hb⟩ := (hseq (k + 1)).1.exists_coe
  obtain ⟨a', ha'⟩ := (hseq (k + 1)).2.exists_coe
  obtain ⟨b', hb'⟩ := (hseq (k + 2)).1.exists_coe
  have hh := (hasSubgradientAt_iff_of_eq_coe hb).1 (hseq (k + 1)).1 (x (k + 2))
  rw [hb', EReal.coe_le_coe_iff] at hh
  rw [ha, hb, ha', hb', EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe,
    hasEpsSubgradientAt_iff_of_eq_coe ha]
  intro z
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) ((hasSubgradientAt_iff_of_eq_coe ha').1
    (hseq (k + 1)).2 z)
  have e : ⟪z - x (k + 1), y (k + 1)⟫_ℝ =
      ⟪z - x (k + 2), y (k + 1)⟫_ℝ + ⟪x (k + 2) - x (k + 1), y (k + 1)⟫_ℝ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  rw [e]
  linarith

/-- The values `(g - h) (x (k + 1))` of the DCA, as real numbers, decrease. -/
theorem IsDCASeq.antitone_toReal (hseq : IsDCASeq g h x y) :
    Antitone fun k ↦ (g (x (k + 1))).toReal - (h (x (k + 1))).toReal := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have := hseq.sub_le (k + 1)
  obtain ⟨a, ha⟩ := (hseq k).2.exists_coe
  obtain ⟨b, hb⟩ := (hseq (k + 1)).1.exists_coe
  obtain ⟨a', ha'⟩ := (hseq (k + 1)).2.exists_coe
  obtain ⟨b', hb'⟩ := (hseq (k + 2)).1.exists_coe
  rw [ha, hb, ha', hb', ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at this
  simp only [ha, hb, ha', hb', EReal.toReal_coe]
  exact this

/-- **Closed graph of approximate subgradients**: if `f` is lower semicontinuous at `ū`,
`v i ∈ ∂_{ε i} f (u i)` eventually, `u i → ū`, `v i → v̄` and `ε i → 0`, then `v̄ ∈ ∂f ū`.
No convexity and no completeness are needed. -/
theorem hasSubgradientAt_of_tendsto_hasEpsSubgradientAt {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : H → EReal} {u v : ι → H} {ε : ι → ℝ} {ul vl : H} (hf : LowerSemicontinuousAt f ul)
    (hu : Tendsto u l (𝓝 ul)) (hv : Tendsto v l (𝓝 vl)) (hε : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ i in l, HasEpsSubgradientAt (ε i) f (v i) (u i)) : HasSubgradientAt f vl ul := by
  obtain ⟨i₀, hi₀⟩ := h.exists
  obtain ⟨a₀, ha₀⟩ := exists_coe_of_ne hi₀.bot_lt.ne' hi₀.mem_effectiveDomain.ne
  have hbot : ∀ z, ⊥ < f z := fun z ↦ by
    have := hi₀.le z
    rw [ha₀, ← EReal.coe_add] at this
    exact (EReal.bot_lt_coe _).trans_le this
  -- the inequality at every `z` with `f z < ⊤`, by lower semicontinuity at `ul`
  have key : ∀ z, f z < ⊤ → f ul ≤ (((f z).toReal - ⟪z - ul, vl⟫_ℝ : ℝ) : EReal) := by
    intro z hz
    obtain ⟨r, hr⟩ := exists_coe_of_ne (hbot z).ne' hz.ne
    rw [hr, EReal.toReal_coe]
    by_contra! hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    rw [EReal.coe_lt_coe_iff] at hc1
    have h1 : ∀ᶠ i in l, (c : EReal) < f (u i) := hu.eventually (hf c hc2)
    have hlim : Tendsto (fun i ↦ r - ⟪z - u i, v i⟫_ℝ + ε i) l (𝓝 (r - ⟪z - ul, vl⟫_ℝ)) := by
      simpa using (tendsto_const_nhds.sub ((tendsto_const_nhds.sub hu).inner hv)).add hε
    have h2 : ∀ᶠ i in l, r - ⟪z - u i, v i⟫_ℝ + ε i < c := hlim.eventually (gt_mem_nhds hc1)
    obtain ⟨i, h1i, h2i, h3i⟩ := (h1.and (h2.and h)).exists
    have h3 := h3i.le z
    obtain ⟨a, ha⟩ := exists_coe_of_ne h3i.bot_lt.ne' h3i.mem_effectiveDomain.ne
    rw [ha, hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
    rw [ha, EReal.coe_lt_coe_iff] at h1i
    linarith
  have hub : f ul < ⊤ := (key (u i₀) hi₀.mem_effectiveDomain).trans_lt (EReal.coe_lt_top _)
  obtain ⟨b, hb⟩ := exists_coe_of_ne (hbot ul).ne' hub.ne
  refine (hasSubgradientAt_iff_of_eq_coe hb).2 fun z ↦ ?_
  rcases eq_top_or_lt_top (f z) with hz | hz
  · rw [hz]; exact le_top
  have hk := key z hz
  obtain ⟨r, hr⟩ := exists_coe_of_ne (hbot z).ne' hz.ne
  rw [hr, EReal.toReal_coe, hb, EReal.coe_le_coe_iff] at hk
  rw [hr, EReal.coe_le_coe_iff]
  linarith

/-- **Limits of the DCA are critical**: if `(x (ψ j), y (ψ j))` tends to `(x̄, ȳ)` along a
subsequence and `g`, `h` are lower semicontinuous at `x̄`, then `ȳ ∈ ∂g x̄ ∩ ∂h x̄`. No convexity,
strong convexity, lower bound or completeness is needed: the values decrease, are bounded below
along the subsequence (by the subgradient inequalities at `x 0` and `x 1`), hence converge, and
`y (k + 1)` is a subgradient of `g` at `x (k + 1)` up to the decrease of the values
(`ConvexAnalysis.IsDCASeq.hasEpsSubgradientAt`), which tends to `0`. -/
theorem IsDCASeq.hasSubgradientAt_of_tendsto (hseq : IsDCASeq g h x y) {xl yl : H}
    (hgl : LowerSemicontinuousAt g xl) (hhl : LowerSemicontinuousAt h xl) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hx : Tendsto (x ∘ ψ) atTop (𝓝 xl)) (hy : Tendsto (y ∘ ψ) atTop (𝓝 yl)) :
    HasSubgradientAt g yl xl ∧ HasSubgradientAt h yl xl := by
  refine ⟨?_, hasSubgradientAt_of_tendsto_hasEpsSubgradientAt hhl hx hy tendsto_const_nhds
    (Eventually.of_forall fun j ↦ (hseq (ψ j)).1.hasEpsSubgradientAt le_rfl)⟩
  set w : ℕ → ℝ := fun k ↦ (g (x (k + 1))).toReal - (h (x (k + 1))).toReal
  have hanti : Antitone w := hseq.antitone_toReal
  -- bounds on the convergent subsequences
  obtain ⟨B, hB⟩ : ∃ B, ∀ j, ‖x (ψ j)‖ ≤ B :=
    (isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hx)).imp
      fun B hB j ↦ hB _ (mem_range_self j)
  obtain ⟨B', hB'⟩ : ∃ B', ∀ j, ‖y (ψ j)‖ ≤ B' :=
    (isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hy)).imp
      fun B hB j ↦ hB _ (mem_range_self j)
  obtain ⟨a₁, ha₁⟩ := (hseq 0).2.exists_coe
  obtain ⟨b₀, hb₀⟩ := (hseq 0).1.exists_coe
  set m := a₁ - (B + ‖x 1‖) * ‖y 0‖ - b₀ - (‖x 0‖ + B) * B'
  -- the values along the subsequence are at least `m`
  have hlow : ∀ j, m ≤ w (ψ (j + 1) - 1) := by
    intro j
    have h1 : 1 ≤ ψ (j + 1) := (Nat.le_add_left 1 j).trans (hψ.id_le (j + 1))
    simp only [w, Nat.sub_add_cancel h1]
    set k := ψ (j + 1)
    obtain ⟨a, ha⟩ := (hseq (k - 1)).2.exists_coe
    rw [Nat.sub_add_cancel h1] at ha
    obtain ⟨b, hb⟩ := (hseq k).1.exists_coe
    have hg := (hasSubgradientAt_iff_of_eq_coe ha₁).1 (hseq 0).2 (x k)
    have hh := (hasSubgradientAt_iff_of_eq_coe hb).1 (hseq k).1 (x 0)
    rw [ha, EReal.coe_le_coe_iff] at hg
    rw [hb₀, EReal.coe_le_coe_iff] at hh
    rw [ha, hb, EReal.toReal_coe, EReal.toReal_coe]
    have i1 := abs_real_inner_le_norm (x k - x 1) (y 0)
    have i2 := abs_real_inner_le_norm (x 0 - x k) (y k)
    have n1 : ‖x k - x 1‖ ≤ B + ‖x 1‖ := (norm_sub_le _ _).trans (by linarith [hB (j + 1)])
    have n2 : ‖x 0 - x k‖ ≤ ‖x 0‖ + B := (norm_sub_le _ _).trans (by linarith [hB (j + 1)])
    have m1 : ‖x k - x 1‖ * ‖y 0‖ ≤ (B + ‖x 1‖) * ‖y 0‖ :=
      mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
    have m2 : ‖x 0 - x k‖ * ‖y k‖ ≤ (‖x 0‖ + B) * B' :=
      mul_le_mul n2 (hB' (j + 1)) (norm_nonneg _) ((norm_nonneg _).trans n2)
    have := abs_le.1 i1
    have := abs_le.1 i2
    simp only [m]
    linarith
  -- hence all values are at least `m`, and they converge
  have hbdd : BddBelow (range w) := ⟨m, fun _ ⟨k, hk⟩ ↦ hk ▸
    (hlow k).trans (hanti (Nat.le_sub_one_of_lt (lt_of_lt_of_le (Nat.lt_succ_self k)
      (hψ.id_le (k + 1)))))⟩
  have hconv := tendsto_atTop_ciInf hanti hbdd
  have hdiff : Tendsto (fun k ↦ w k - w (k + 1)) atTop (𝓝 0) := by
    simpa using hconv.sub (hconv.comp (tendsto_add_atTop_nat 1))
  -- the shifted subsequence `ψ (j + 1) = ψ' j + 1`
  set ψ' : ℕ → ℕ := fun j ↦ ψ (j + 1) - 1
  have hψ' : ∀ j, ψ' j + 1 = ψ (j + 1) := fun j ↦
    Nat.sub_add_cancel ((Nat.le_add_left 1 j).trans (hψ.id_le (j + 1)))
  have hψ'top : Tendsto ψ' atTop atTop := by
    refine tendsto_atTop_mono (fun j ↦ ?_) tendsto_id
    have h1 : j + 1 ≤ ψ (j + 1) := hψ.id_le (j + 1)
    simp only [ψ', id]
    omega
  have hxs : Tendsto (fun j ↦ x (ψ' j + 1)) atTop (𝓝 xl) := by
    simp only [hψ']; exact hx.comp (tendsto_add_atTop_nat 1)
  have hys : Tendsto (fun j ↦ y (ψ' j + 1)) atTop (𝓝 yl) := by
    simp only [hψ']; exact hy.comp (tendsto_add_atTop_nat 1)
  exact hasSubgradientAt_of_tendsto_hasEpsSubgradientAt hgl hxs hys (hdiff.comp hψ'top)
    (Eventually.of_forall fun j ↦ hseq.hasEpsSubgradientAt (ψ' j))

/-- **Cluster points of the DCA are critical** ([Pham Dinh–Le Thi][PhamDinhLeThi1997]): in
finite dimension, for `g`, `h` lower semicontinuous at a cluster point `x̄` of the iterates and
bounded dual iterates `y k`, some `ȳ` lies in `∂g x̄ ∩ ∂h x̄`. No convexity, strong convexity or
lower bound is needed (see `ConvexAnalysis.IsDCASeq.hasSubgradientAt_of_tendsto`); bounded `y`
and lower semicontinuity cannot be dropped. -/
theorem IsDCASeq.exists_hasSubgradientAt_of_mapClusterPt [ProperSpace H]
    (hseq : IsDCASeq g h x y) {xl : H} (hgl : LowerSemicontinuousAt g xl)
    (hhl : LowerSemicontinuousAt h xl) (hyb : Bornology.IsBounded (range y))
    (hxl : MapClusterPt xl atTop x) :
    ∃ yl, HasSubgradientAt g yl xl ∧ HasSubgradientAt h yl xl := by
  obtain ⟨φ, hφ, hxφ⟩ := hxl.tendsto_subseq
  obtain ⟨yl, -, φ', hφ', hyφ⟩ := tendsto_subseq_of_bounded hyb (x := y ∘ φ)
    fun j ↦ mem_range_self _
  exact ⟨yl, hseq.hasSubgradientAt_of_tendsto hgl hhl (hφ.comp hφ') (hxφ.comp hφ'.tendsto_atTop)
    hyφ⟩

end DCA

end ConvexAnalysis
