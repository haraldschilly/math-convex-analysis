/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Schauder
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# The Leray–Schauder alternative and Schaefer's theorem

The nonlinear alternative of Leray and Schauder for compact maps on a convex set of a real normed
space, in the form of Granas and Dugundji, and its consequences: the conditions of Rothe and
Altman, the Leray–Schauder alternative for completely continuous maps, and Schaefer's theorem.
All are derived from Schauder's theorem; no degree theory is needed.

## Main statements

* `ConvexAnalysis.exists_isFixedPt_or_exists_eq_smul`: the **nonlinear alternative**
  ([Granas–Dugundji, Theorem (6.5.2)][GranasDugundji2003]). Let `C` be a convex set of a real
  normed space, `U = C ∩ O` with `O` open and `0 ∈ U`, and `Ū = C ∩ closure U` the closure of `U`
  in `C`. A continuous map `f` of `Ū` into a compact set `L ⊆ C` has a fixed point in `Ū`, or
  there are `x ∈ Ū \ U` (the boundary of `U` in `C`) and `t ∈ (0, 1)` with `x = t f x`.
  `ConvexAnalysis.exists_isFixedPt_or_exists_norm_eq_smul` is the form for a closed ball.
* `ConvexAnalysis.exists_isFixedPt_of_forall_apply_le` and
  `ConvexAnalysis.exists_isFixedPt_of_forall_sq_le`: the conditions of **Rothe**, `p (f x) ≤ p x`,
  and of **Altman**, `p (f x)² ≤ p (f x - x)² + p x²`, on the boundary of `U`, for a positively
  homogeneous `p` vanishing only at `0` (for example a norm)
  ([Granas–Dugundji, Corollary (6.5.3)][GranasDugundji2003]), give a fixed point.
* `ConvexAnalysis.exists_isFixedPt_of_isBounded_setOf_eq_smul`: the **Leray–Schauder alternative**
  ([Granas–Dugundji, Theorem (6.5.4)][GranasDugundji2003]). A completely continuous `f` on a
  convex set `C ∋ 0` (continuous, mapping bounded subsets of `C` into compact subsets of `C`) has a
  fixed point if `{x ∈ C | x = t f x for some t ∈ (0, 1)}` is bounded.
* `ConvexAnalysis.exists_isFixedPt_of_continuous_of_isBounded_setOf_eq_smul`: **Schaefer's
  theorem**, the case `C = E`.
* `ConvexAnalysis.exists_eq_sub_smul_of_forall_norm_le`: `y = x - μ • f x` is solvable for a
  completely continuous `f` whose quasinorm `limsup ‖f x‖ / ‖x‖` is less than `1 / |μ|`
  ([Granas–Dugundji, Theorem (6.5.6)][GranasDugundji2003]).

## Implementation notes

Granas and Dugundji derive the nonlinear alternative from topological transversality. Here it is
proved directly from Schauder's theorem in their form
(`ConvexAnalysis.exists_isFixedPt_of_convex_of_mapsTo_isCompact`, which needs neither a closed
`C` nor completeness), by the usual Urysohn argument: if the alternative fails, the set
`A = {x ∈ Ū | x = t f x for some t ∈ [0, 1]}` is compact (it lies in the compact set
`[0, 1] • L`) and contained in `O`, so a thickening of `A` of some width `δ > 0` lies in `O`;
with `μ x = max 0 (1 - 2 d(x, A) / δ)`, the map `x ↦ μ x • f x` is a continuous map of `C` into
`[0, 1] • L ⊆ C`, and its fixed point is a fixed point of `f`.

"Compact map" is [Granas–Dugundji, Definition (6.1.1)][GranasDugundji2003]: the image lies in a
compact set (of `C`); "completely continuous" means that the images of bounded sets do.

Mathlib has no Leray–Schauder alternative or Schaefer theorem (and no Schauder theorem); no open
pull request covers them (searched 2026-12-03 for Leray Schauder, Schaefer fixed point, nonlinear
alternative, Schauder).

## References

* [J. Leray, J. Schauder, *Topologie et équations fonctionnelles*][LeraySchauder1934],
  Ann. Sci. École Norm. Sup. (3) 51 (1934), 45–78.
* [H. Schaefer, *Über die Methode der a priori-Schranken*][Schaefer1955], Math. Ann. 129 (1955),
  415–416.
* [A. Granas, J. Dugundji, *Fixed Point Theory*][GranasDugundji2003], Springer, 2003,
  Section 6.5.

## Tags

Leray–Schauder alternative, nonlinear alternative, Schaefer's theorem, Rothe condition, Altman
condition, compact map, completely continuous map, Schauder fixed point theorem
-/

@[expose] public section

open Set Function Metric Filter Topology Bornology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **nonlinear alternative** of Leray and Schauder
([Granas–Dugundji, Theorem (6.5.2)][GranasDugundji2003]). Let `C` be a convex set of a real normed
space, `O` an open set with `0 ∈ C ∩ O`, and `f` continuous on `Ū = C ∩ closure (C ∩ O)` (the
closure of `U = C ∩ O` in `C`) with `f '' Ū` in a compact set `L ⊆ C`. Then `f` has a fixed point
in `Ū`, or some `x ∈ Ū \ O` (the boundary of `U` in `C`) satisfies `x = t • f x` with
`0 < t < 1`. -/
theorem exists_isFixedPt_or_exists_eq_smul {C O L : Set E} (hC : Convex ℝ C) (hO : IsOpen O)
    (h0 : (0 : E) ∈ C ∩ O) {f : E → E} (hf : ContinuousOn f (C ∩ closure (C ∩ O)))
    (hL : IsCompact L) (hLC : L ⊆ C) (hfL : MapsTo f (C ∩ closure (C ∩ O)) L) :
    (∃ x ∈ C ∩ closure (C ∩ O), IsFixedPt f x) ∨
      ∃ x ∈ C ∩ closure (C ∩ O), x ∉ O ∧ ∃ t ∈ Ioo (0 : ℝ) 1, x = t • f x := by
  set D := C ∩ closure (C ∩ O)
  by_contra! h
  obtain ⟨hfix, hbd⟩ := h
  have hCO : C ∩ O ⊆ D := fun x hx ↦ ⟨hx.1, subset_closure hx⟩
  have h0D : (0 : E) ∈ D := hCO h0
  -- the points `x = t • f x`, `t ∈ [0, 1]`, of `Ū`
  set A := {x ∈ D | ∃ t ∈ Icc (0 : ℝ) 1, x = t • f x}
  have h0A : (0 : E) ∈ A := ⟨h0D, 0, left_mem_Icc.2 zero_le_one, by simp⟩
  have hAO : A ⊆ O := by
    rintro x ⟨hxD, t, ht, hx⟩
    by_contra hxO
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hx
      exact hxO (hx ▸ h0.2)
    have ht1 : t ≠ 1 := by
      rintro rfl
      rw [one_smul] at hx
      exact hfix x hxD hx.symm
    exact hbd x hxD hxO t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩ hx
  -- `A` lies in the compact set `S = [0, 1] • L ⊆ C`
  set S := (fun p : ℝ × E ↦ p.1 • p.2) '' (Icc 0 1 ×ˢ L)
  have hS : IsCompact S := (isCompact_Icc.prod hL).image (continuous_fst.smul continuous_snd)
  have hSC : S ⊆ C := by
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact hC.smul_mem_of_zero_mem h0.1 (hLC hy) ht
  have hAS : A ⊆ S := by
    rintro x ⟨hxD, t, ht, hx⟩
    exact ⟨(t, f x), ⟨ht, hfL hxD⟩, hx.symm⟩
  have hAc : IsClosed A := by
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    obtain ⟨u, huA, hu⟩ := mem_closure_iff_seq_limit.1 hx
    choose t ht htu using fun n ↦ (huA n).2
    obtain ⟨⟨s, y⟩, ⟨hs, hy⟩, φ, hφ, hlim⟩ := (isCompact_Icc.prod hL).tendsto_subseq
      (x := fun n ↦ (t n, f (u n))) fun n ↦ ⟨ht n, hfL (huA n).1⟩
    have huφ : Tendsto (u ∘ φ) atTop (𝓝 x) := hu.comp hφ.tendsto_atTop
    have hxs : x = s • y := by
      refine tendsto_nhds_unique huφ ?_
      have := ((continuous_fst.smul continuous_snd).tendsto (s, y)).comp hlim
      refine this.congr fun n ↦ ?_
      simp only [comp_apply]
      exact (htu (φ n)).symm
    have hxD : x ∈ D := ⟨hSC ⟨(s, y), ⟨hs, hy⟩, hxs.symm⟩,
      isClosed_closure.mem_of_tendsto hu (Eventually.of_forall fun n ↦ (huA n).1.2)⟩
    have hfy : f x = y := by
      refine tendsto_nhds_unique ((hf x hxD).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨huφ, Eventually.of_forall fun n ↦ (huA (φ n)).1⟩)) ?_
      exact ((continuous_snd.tendsto (s, y)).comp hlim)
    exact ⟨hxD, s, hs, hfy ▸ hxs⟩
  -- a thickening of the compact set `A` lies in `O`
  obtain ⟨δ, hδ, hδO⟩ := (hS.of_isClosed_subset hAc hAS).exists_thickening_subset_open hO hAO
  have hthick : ∀ x, infDist x A < δ → x ∈ O := fun x hx ↦
    hδO ((mem_thickening_iff_infDist_lt ⟨0, h0A⟩).2 hx)
  -- the Urysohn function `μ`, `1` on `A` and `0` outside the `δ / 2`-thickening
  set μ : E → ℝ := fun x ↦ max 0 (1 - 2 * infDist x A / δ)
  have hμc : Continuous μ := continuous_const.max
    (continuous_const.sub ((continuous_const.mul (continuous_infDist_pt A)).div_const δ))
  have hμ1 : ∀ x, μ x ≤ 1 := fun x ↦ max_le zero_le_one
    (sub_le_self _ (div_nonneg (mul_nonneg zero_le_two infDist_nonneg) hδ.le))
  have hμO : ∀ x, 0 < μ x → x ∈ O := fun x hx ↦ by
    refine hthick x ?_
    have : 0 < 1 - 2 * infDist x A / δ := by
      rcases lt_max_iff.1 hx with h | h
      · exact absurd h (lt_irrefl 0)
      · exact h
    rw [sub_pos, div_lt_one hδ] at this
    linarith [infDist_nonneg (x := x) (s := A)]
  have hμA : ∀ x ∈ A, μ x = 1 := fun x hx ↦ by simp [μ, infDist_zero_of_mem hx]
  -- `g = μ • f` maps `C` continuously into `S`
  set g : E → E := fun x ↦ μ x • f x
  have hgc : ContinuousOn g C := by
    intro x hxC
    by_cases hx : infDist x A < δ
    · have hxO := hthick x hx
      have hfx : ContinuousWithinAt f C x := (hf x (hCO ⟨hxC, hxO⟩)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨O, hO, hxO, fun z hz ↦ hCO ⟨hz.2, hz.1⟩⟩)
      exact hμc.continuousWithinAt.smul hfx
    · replace hx := not_lt.1 hx
      have hev : ∀ᶠ z in 𝓝 x, δ / 2 < infDist z A :=
        (continuous_infDist_pt A).continuousAt.eventually_const_lt (by linarith)
      have hev' : g =ᶠ[𝓝 x] fun _ ↦ 0 := hev.mono fun z hz ↦ by
        have : 1 - 2 * infDist z A / δ ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hδ]
          linarith
        simp only [g, μ, max_eq_left this, zero_smul]
      exact (continuousAt_const.congr hev'.symm).continuousWithinAt
  have hgS : MapsTo g C S := by
    intro x hxC
    by_cases hμ : μ x = 0
    · exact ⟨(0, f 0), ⟨left_mem_Icc.2 zero_le_one, hfL h0D⟩, by simp [g, hμ]⟩
    · have hxO := hμO x (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hμ))
      exact ⟨(μ x, f x), ⟨⟨le_max_left _ _, hμ1 x⟩, hfL (hCO ⟨hxC, hxO⟩)⟩, rfl⟩
  obtain ⟨x, hxC, hx⟩ := exists_isFixedPt_of_convex_of_mapsTo_isCompact hC ⟨0, h0.1⟩ hgc hS hSC hgS
  -- the fixed point of `g` lies in `A`, so it is a fixed point of `f`
  have hμpos : 0 < μ x := by
    by_contra! hle
    have hμ0 : μ x = 0 := le_antisymm hle (le_max_left _ _)
    have hx0 : x = 0 := by
      rw [← hx.eq]
      simp [g, hμ0]
    rw [hx0, hμA 0 h0A] at hμ0
    exact one_ne_zero hμ0
  have hxD : x ∈ D := hCO ⟨hxC, hμO x hμpos⟩
  have hxA : x ∈ A := ⟨hxD, μ x, ⟨hμpos.le, hμ1 x⟩, hx.eq.symm⟩
  have hgf : g x = f x := by simp [g, hμA x hxA]
  exact hfix x hxD (show f x = x by rw [← hgf]; exact hx)

/-- The **nonlinear alternative** on a closed ball: a continuous map `f` of `closedBall 0 r`,
`r > 0`, into a compact set has a fixed point in the ball, or some `x` with `‖x‖ = r` satisfies
`x = t • f x` with `0 < t < 1`. -/
theorem exists_isFixedPt_or_exists_norm_eq_smul {r : ℝ} (hr : 0 < r) {f : E → E}
    (hf : ContinuousOn f (closedBall 0 r)) {L : Set E} (hL : IsCompact L)
    (hfL : MapsTo f (closedBall 0 r) L) :
    (∃ x ∈ closedBall 0 r, IsFixedPt f x) ∨ ∃ x, ‖x‖ = r ∧ ∃ t ∈ Ioo (0 : ℝ) 1, x = t • f x := by
  have hD : univ ∩ closure (univ ∩ ball (0 : E) r) = closedBall 0 r := by
    simp [closure_ball _ hr.ne']
  rcases exists_isFixedPt_or_exists_eq_smul convex_univ isOpen_ball
      ⟨mem_univ _, mem_ball_self hr⟩ (by rwa [hD]) hL (subset_univ _) (by rwa [hD]) with
    ⟨x, hx, hfx⟩ | ⟨x, hx, hxO, t, ht, hxt⟩
  · exact Or.inl ⟨x, hD ▸ hx, hfx⟩
  · rw [hD, mem_closedBall, dist_zero_right] at hx
    rw [mem_ball, dist_zero_right, not_lt] at hxO
    exact Or.inr ⟨x, le_antisymm hx hxO, t, ht, hxt⟩

/-- **Rothe's condition** ([Granas–Dugundji, Corollary (6.5.3) (1)][GranasDugundji2003]): in the
nonlinear alternative, if `p (f x) ≤ p x` on the boundary of `U = C ∩ O` in `C`, for some
`p : E → ℝ` with `p ≥ 0`, `p x = 0` only for `x = 0` and `p (t • x) = t * p x` for `t > 0` (for
example a norm), then `f` has a fixed point in `C ∩ closure (C ∩ O)`. -/
theorem exists_isFixedPt_of_forall_apply_le {C O L : Set E} (hC : Convex ℝ C) (hO : IsOpen O)
    (h0 : (0 : E) ∈ C ∩ O) {f : E → E} (hf : ContinuousOn f (C ∩ closure (C ∩ O)))
    (hL : IsCompact L) (hLC : L ⊆ C) (hfL : MapsTo f (C ∩ closure (C ∩ O)) L) {p : E → ℝ}
    (hpnn : ∀ x, 0 ≤ p x) (hp0 : ∀ x, p x = 0 → x = 0)
    (hp : ∀ t : ℝ, 0 < t → ∀ x, p (t • x) = t * p x)
    (hrothe : ∀ x ∈ C ∩ closure (C ∩ O), x ∉ O → p (f x) ≤ p x) :
    ∃ x ∈ C ∩ closure (C ∩ O), IsFixedPt f x := by
  refine (exists_isFixedPt_or_exists_eq_smul hC hO h0 hf hL hLC hfL).resolve_right ?_
  rintro ⟨x, hx, hxO, t, ht, hxt⟩
  have h1 : p x = t * p (f x) := by rw [← hp t ht.1]; exact congrArg p hxt
  have h2 := hrothe x hx hxO
  have h3 : p x = 0 := by
    have := hpnn (f x)
    nlinarith [ht.1, ht.2, hpnn x]
  exact hxO (hp0 x h3 ▸ h0.2)

/-- **Altman's condition** ([Granas–Dugundji, Corollary (6.5.3) (2)][GranasDugundji2003]): in the
nonlinear alternative, if `p (f x) ^ 2 ≤ p (f x - x) ^ 2 + p x ^ 2` on the boundary of `U = C ∩ O`
in `C`, for some `p : E → ℝ` with `p x = 0` only for `x = 0` and `p (t • x) = t * p x` for
`t > 0`, then `f` has a fixed point in `C ∩ closure (C ∩ O)`. -/
theorem exists_isFixedPt_of_forall_sq_le {C O L : Set E} (hC : Convex ℝ C) (hO : IsOpen O)
    (h0 : (0 : E) ∈ C ∩ O) {f : E → E} (hf : ContinuousOn f (C ∩ closure (C ∩ O)))
    (hL : IsCompact L) (hLC : L ⊆ C) (hfL : MapsTo f (C ∩ closure (C ∩ O)) L) {p : E → ℝ}
    (hp0 : ∀ x, p x = 0 → x = 0) (hp : ∀ t : ℝ, 0 < t → ∀ x, p (t • x) = t * p x)
    (haltman : ∀ x ∈ C ∩ closure (C ∩ O), x ∉ O → p (f x) ^ 2 ≤ p (f x - x) ^ 2 + p x ^ 2) :
    ∃ x ∈ C ∩ closure (C ∩ O), IsFixedPt f x := by
  refine (exists_isFixedPt_or_exists_eq_smul hC hO h0 hf hL hLC hfL).resolve_right ?_
  rintro ⟨x, hx, hxO, t, ht, hxt⟩
  have h1 : p x = t * p (f x) := by rw [← hp t ht.1]; exact congrArg p hxt
  have h2 : p (f x - x) = (1 - t) * p (f x) := by
    rw [← hp (1 - t) (sub_pos.2 ht.2)]
    congr 1
    nth_rw 2 [hxt]
    rw [sub_smul, one_smul]
  have h3 := haltman x hx hxO
  rw [h1, h2] at h3
  -- `(1 - t)² + t² < 1`, so `p (f x) = 0`
  have h4 : p (f x) ^ 2 * (t * (1 - t)) ≤ 0 := by nlinarith
  have h5 : p (f x) ^ 2 ≤ 0 := by
    by_contra! hc
    linarith [mul_pos hc (mul_pos ht.1 (sub_pos.2 ht.2))]
  have h6 : p x = 0 := by
    rw [h1, pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _)), mul_zero]
  exact hxO (hp0 x h6 ▸ h0.2)

/-- The **Leray–Schauder alternative** [Leray–Schauder][LeraySchauder1934],
[Granas–Dugundji, Theorem (6.5.4)][GranasDugundji2003]. Let `C` be a convex set of a real normed
space with `0 ∈ C` and `f` completely continuous on `C`: continuous on `C`, and every bounded
`S ⊆ C` is mapped into a compact set `L ⊆ C`. If the set of `x ∈ C` with `x = t • f x` for some
`0 < t < 1` is bounded, then `f` has a fixed point in `C`. -/
theorem exists_isFixedPt_of_isBounded_setOf_eq_smul {C : Set E} (hC : Convex ℝ C)
    (h0 : (0 : E) ∈ C) {f : E → E} (hf : ContinuousOn f C)
    (hcomp : ∀ S ⊆ C, IsBounded S → ∃ L, IsCompact L ∧ L ⊆ C ∧ MapsTo f S L)
    (hb : IsBounded {x ∈ C | ∃ t ∈ Ioo (0 : ℝ) 1, x = t • f x}) : ∃ x ∈ C, IsFixedPt f x := by
  obtain ⟨r, hr, hsub⟩ := hb.subset_ball_lt 0 0
  have hDb : IsBounded (C ∩ closure (C ∩ ball (0 : E) r)) :=
    isBounded_closedBall.subset fun x hx ↦
      closure_ball_subset_closedBall (closure_mono inter_subset_right hx.2)
  obtain ⟨L, hL, hLC, hfL⟩ := hcomp _ inter_subset_left hDb
  rcases exists_isFixedPt_or_exists_eq_smul hC isOpen_ball ⟨h0, mem_ball_self hr⟩
      (hf.mono inter_subset_left) hL hLC hfL with ⟨x, hx, hfx⟩ | ⟨x, hx, hxO, t, ht, hxt⟩
  · exact ⟨x, hx.1, hfx⟩
  · exact absurd (hsub ⟨hx.1, t, ht, hxt⟩) hxO

/-- **Schaefer's theorem** [Schaefer][Schaefer1955]: a continuous map `f` of a real normed space
that maps bounded sets into compact sets has a fixed point if the set of `x` with `x = t • f x`
for some `0 < t < 1` is bounded. The case `C = E` of the Leray–Schauder alternative
(`ConvexAnalysis.exists_isFixedPt_of_isBounded_setOf_eq_smul`). -/
theorem exists_isFixedPt_of_continuous_of_isBounded_setOf_eq_smul {f : E → E}
    (hf : Continuous f) (hcomp : ∀ S, IsBounded S → ∃ L, IsCompact L ∧ MapsTo f S L)
    (hb : IsBounded {x | ∃ t ∈ Ioo (0 : ℝ) 1, x = t • f x}) : ∃ x, IsFixedPt f x := by
  obtain ⟨x, -, hx⟩ := exists_isFixedPt_of_isBounded_setOf_eq_smul convex_univ (mem_univ 0)
    hf.continuousOn (fun S _ hS ↦ (hcomp S hS).imp fun L hL ↦ ⟨hL.1, subset_univ _, hL.2⟩)
    (by simpa using hb)
  exact ⟨x, hx⟩

/-- Equations `y = x - μ • f x` for quasi-bounded maps
([Granas–Dugundji, Theorem (6.5.6)][GranasDugundji2003]): let `f` be a continuous map of a real
normed space that maps bounded sets into compact sets, with `‖f x‖ ≤ c ‖x‖` for large `‖x‖` for
every `c > q` (the quasinorm of Granas and Dugundji, `limsup ‖f x‖ / ‖x‖`, is at most `q`). Then
for every `μ` with `|μ| q < 1` and every `y` the equation `y = x - μ • f x` has a solution. -/
theorem exists_eq_sub_smul_of_forall_norm_le {f : E → E} (hf : Continuous f)
    (hcomp : ∀ S, IsBounded S → ∃ L, IsCompact L ∧ MapsTo f S L) {q : ℝ}
    (hq : ∀ c > q, ∃ R, ∀ x, R ≤ ‖x‖ → ‖f x‖ ≤ c * ‖x‖) {μ : ℝ} (hμ : |μ| * q < 1) (y : E) :
    ∃ x, y = x - μ • f x := by
  -- some `c > q` with `|μ| c < 1`
  set q' := max q 0
  have hq' : |μ| * q' < 1 := by
    rcases le_total q 0 with h | h
    · simp [q', max_eq_right h]
    · simpa [q', max_eq_left h] using hμ
  set ε := (1 - |μ| * q') / (2 * (|μ| + 1))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hε' : (|μ| + 1) * ε = (1 - |μ| * q') / 2 := by
    simp only [ε]
    field_simp
  set c := q' + ε
  have hc : q < c := lt_of_le_of_lt (le_max_left q 0) (by linarith)
  have hμc : |μ| * c < 1 := by
    have : |μ| * ε < (|μ| + 1) * ε := by nlinarith
    simp only [c, mul_add]
    linarith
  obtain ⟨R, hR⟩ := hq c hc
  -- a radius `r` with `‖y + μ • f x‖ < r` on the sphere `‖x‖ = r`
  set r := max R 0 + (‖y‖ + 1) / (1 - |μ| * c)
  have hpos : 0 < 1 - |μ| * c := by linarith
  have hr : 0 < r := by positivity
  have hRr : R ≤ r := (le_max_left R 0).trans (le_add_of_nonneg_right (by positivity))
  have hyr : ‖y‖ + |μ| * c * r < r := by
    have : ‖y‖ + 1 ≤ (1 - |μ| * c) * r := by
      have h1 : (1 - |μ| * c) * ((‖y‖ + 1) / (1 - |μ| * c)) = ‖y‖ + 1 := by field_simp
      nlinarith [le_max_right R 0]
    nlinarith
  obtain ⟨L, hL, hfL⟩ := hcomp (closedBall 0 r) isBounded_closedBall
  rcases exists_isFixedPt_or_exists_norm_eq_smul hr (f := fun x ↦ y + μ • f x)
      (by fun_prop) (hL.image (by fun_prop : Continuous fun z : E ↦ y + μ • z))
      (fun x hx ↦ mem_image_of_mem _ (hfL hx)) with ⟨x, -, hx⟩ | ⟨x, hxr, t, ht, hxt⟩
  · exact ⟨x, eq_sub_of_add_eq hx.eq⟩
  · exfalso
    have h1 : ‖y + μ • f x‖ ≤ ‖y‖ + |μ| * c * r := by
      calc ‖y + μ • f x‖ ≤ ‖y‖ + |μ| * ‖f x‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
        _ ≤ ‖y‖ + |μ| * (c * r) := by
            gcongr
            rw [← hxr]; exact hR x (hxr ▸ hRr)
        _ = ‖y‖ + |μ| * c * r := by ring
    have h2 : r = t * ‖y + μ • f x‖ := by
      rw [← hxr]
      conv_lhs => rw [hxt]
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    nlinarith [ht.1, ht.2, norm_nonneg (y + μ • f x)]

end ConvexAnalysis
