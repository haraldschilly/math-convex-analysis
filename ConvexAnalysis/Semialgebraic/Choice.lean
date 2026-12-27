/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Semialgebraic.OneVariable

/-!
# Semialgebraic choice and curve selection

For a semialgebraic set `S` of pairs `(v, w)` there is a semialgebraic map `g` that chooses for each
`v` in the projection of `S` a point `g v` with `(v, g v) ∈ S`. Nothing is assumed on the fibres:
they may be unbounded and need not be closed. Together with the theorems on functions of one
variable this gives curves: near an end point of a parameter `t`, and in a set near a point of its
closure.

## Main statements

* `ConvexAnalysis.IsSemialgebraic.exists_isSemialgebraicFun_mem`: **semialgebraic choice**.
* `ConvexAnalysis.IsSemialgebraic.exists_isSemialgebraicFun_lt_sInf_add`: choice of nearly minimal
  points of a function on the fibres.
* `ConvexAnalysis.IsSemialgebraic.exists_curve_of_frequently`: choice of a curve that is continuous
  near an end point.
* `ConvexAnalysis.IsSemialgebraic.exists_curve_of_mem_closure`: the **curve selection lemma**.

## Implementation notes

The choice is made coordinate by coordinate. In a nonempty semialgebraic subset `A` of the line the
chosen point is the infimum of `A` if it belongs to `A`. Otherwise `A` contains an interval that
starts at the infimum, and its midpoint is chosen, with lengths restricted to at most `1`, so that
half-lines need no case of their own; if `A` is not bounded below, it contains a half-line
`(-∞, x)`, and the point at distance `1` from its end is chosen. This is the operator in the proof
of [Kurdyka, Proposition 1][Kurdyka1998] with other points in some cases. Each case is a first-order
description, so the result depends semialgebraically on parameters, and it depends only on `A`.

The space of parameters `V` may have infinite dimension: the set `S` is the preimage of a set over a
finite-dimensional quotient of `V`.

The project oka, from which other files of this directory are adapted, has choice for compact fibres
over the line (the lexicographically smallest point); nothing in this file is taken from it. TauCeti
(`TauCetiProject/TauCeti`) has definable choice for general fibres, with the same dependence on the
fibre only, and curve selection in o-minimal structures on ordered groups. PaperLib
(`google-deepmind/formal-papers`) has definable choice for general fibres in o-minimal structures on
`ℝ`. Both work in coordinates `Fin n → ℝ`. Nothing is adapted from them. **Mathlib** has neither
statement, see `OneVariable.lean`.

## References

* [K. Kurdyka, *On gradients of functions definable in o-minimal structures*][Kurdyka1998],
  Ann. Inst. Fourier 48 (1998), 769–783, Section 1.
* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][BochnakCosteRoy1998], Springer, 1998,
  Chapter 2.

## Tags

semialgebraic choice, definable choice, selection, curve selection lemma
-/

@[expose] public section

open Filter Module Set
open scoped Topology

namespace ConvexAnalysis

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-! ### Choice in the line -/

open scoped Classical in
/-- A point of a nonempty semialgebraic subset `A` of the line: the infimum if it is in `A`; else,
if `A` is bounded below, the midpoint of the longest interval of length at most `1` in `A` that
starts at the infimum; else the point at distance `1` from the end of the half-line at `-∞` in `A`
(the point `-1` if `A` is the whole line, where the supremum is `0` by convention). -/
private noncomputable def linePick (A : Set ℝ) : ℝ :=
  if sInf A ∈ A then sInf A
  else if BddBelow A then sInf A + sSup {d | 0 < d ∧ d ≤ 1 ∧ Ioo (sInf A) (sInf A + d) ⊆ A} / 2
  else sSup {x | Iio x ⊆ A} - 1

/-- The point `linePick A` is in `A`. -/
private theorem linePick_mem {A : Set ℝ} (hA : IsSemialgebraic A) (hne : A.Nonempty) :
    linePick A ∈ A := by
  unfold linePick
  split_ifs with h1 h2
  · exact h1
  · set m := sInf A
    set D := {d | 0 < d ∧ d ≤ 1 ∧ Ioo m (m + d) ⊆ A}
    have hlt : ∀ t ∈ A, m < t := fun t ht ↦ (csInf_le h2 ht).lt_of_ne fun h ↦
      h1 (show sInf A ∈ A by rwa [h])
    have hfreq : ∃ᶠ t in 𝓝[>] m, t ∈ A := by
      refine fun hev ↦ ?_
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
      obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne hu
      exact hsub ⟨hlt t ht, htu⟩ ht
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (hA.eventually_nhdsGT_of_frequently hfreq)
    have hmem : min (u - m) 1 ∈ D := by
      refine ⟨lt_min (sub_pos.2 hu) one_pos, min_le_right _ _, fun t ht ↦ hsub ⟨ht.1, ?_⟩⟩
      linarith [ht.2, min_le_left (u - m) 1]
    have hbdd : BddAbove D := ⟨1, fun d hd ↦ hd.2.1⟩
    have hpos : 0 < sSup D := hmem.1.trans_le (le_csSup hbdd hmem)
    obtain ⟨d, hd, hd'⟩ := exists_lt_of_lt_csSup ⟨_, hmem⟩ (half_lt_self hpos)
    exact hd.2.2 ⟨by linarith, by linarith⟩
  · have hev : ∀ᶠ t in atBot, t ∈ A := by
      refine (hA.eventually_or_eventually_not atBot_le_cofinite).resolve_right fun h ↦ h2 ?_
      obtain ⟨c, hc⟩ := eventually_atBot.1 h
      exact ⟨c, fun t ht ↦ (not_le.1 fun htc ↦ hc t htc ht).le⟩
    obtain ⟨c, hc⟩ := eventually_atBot.1 hev
    have hcE : c ∈ {x | Iio x ⊆ A} := fun t ht ↦ hc t (le_of_lt ht)
    by_cases hb : BddAbove {x | Iio x ⊆ A}
    · obtain ⟨x, hx, hx'⟩ := exists_lt_of_lt_csSup ⟨c, hcE⟩ (sub_one_lt (sSup {x | Iio x ⊆ A}))
      exact hx hx'
    · obtain ⟨x, hx, hx'⟩ := not_bddAbove_iff.1 hb (sSup {x | Iio x ⊆ A} - 1)
      exact hx hx'

/-- The point `linePick` of the fibres of a semialgebraic set depends semialgebraically on the
parameter. -/
private theorem isSemialgebraicFun_linePick [FiniteDimensional ℝ V] {S : Set (V × ℝ)}
    (hS : IsSemialgebraic S) : IsSemialgebraicFun fun v ↦ linePick {t | (v, t) ∈ S} := by
  classical
  -- a name for the infimum, so that `semialg` treats it as a function of the context
  obtain ⟨m, hm, hm'⟩ : ∃ m : V → ℝ, IsSemialgebraicFun m ∧ ∀ v, sInf {t | (v, t) ∈ S} = m v :=
    ⟨_, .sInf (S := fun v ↦ {t | (v, t) ∈ S}) hS, fun _ ↦ rfl⟩
  have h1 : IsSemialgebraicFun fun v ↦
      sSup {d | 0 < d ∧ d ≤ 1 ∧ ∀ t, m v < t → t < m v + d → (v, t) ∈ S} := .sSup (by semialg)
  have h2 : IsSemialgebraicFun fun v ↦ sSup {x | ∀ t, t < x → (v, t) ∈ S} := .sSup (by semialg)
  have h3 : IsSemialgebraic {v | (v, m v) ∈ S} := by semialg
  have h4 : IsSemialgebraic {v | ∃ c, ∀ t, (v, t) ∈ S → c ≤ t} := by semialg
  have := IsSemialgebraicFun.ite h3 hm (.ite h4 (hm.add (h1.div (isSemialgebraicFun_const 2)))
    (h2.sub (isSemialgebraicFun_const 1)))
  refine (congrArg _ (funext fun v ↦ ?_)).mp this
  simp only [linePick, hm', bddBelow_def, subset_def, mem_ofPred_eq, mem_Ioo, mem_Iio, and_imp]

/-! ### Semialgebraic choice -/

namespace IsSemialgebraic

/-- Choice for families of subsets of `Fin n → ℝ`, one coordinate after the other. -/
private theorem exists_choice_pi [FiniteDimensional ℝ V] (n : ℕ) :
    ∀ {S : Set (V × (Fin n → ℝ))}, IsSemialgebraic S → ∃ g : V → Fin n → ℝ, IsSemialgebraicFun g ∧
      (∀ v, (∃ w, (v, w) ∈ S) → (v, g v) ∈ S) ∧
      ∀ v v', (∀ w, (v, w) ∈ S ↔ (v', w) ∈ S) → g v = g v' := by
  induction n with
  | zero =>
    refine fun {S} _ ↦ ⟨fun _ ↦ 0, isSemialgebraicFun_const 0, fun v ⟨w, hw⟩ ↦ ?_, fun _ _ _ ↦ rfl⟩
    rwa [Subsingleton.elim 0 w]
  | succ n ih =>
    intro S hS
    -- the first coordinates of the points of the fibres
    have hT : IsSemialgebraic {p : V × ℝ | ∃ y : Fin n → ℝ, (p.1, Matrix.vecCons p.2 y) ∈ S} := by
      semialg
    obtain ⟨g₀, hg₀, hg₀'⟩ : ∃ g₀ : V → ℝ, IsSemialgebraicFun g₀ ∧ ∀ v, g₀ v =
        linePick {t | ∃ y : Fin n → ℝ, (v, Matrix.vecCons t y) ∈ S} :=
      ⟨_, isSemialgebraicFun_linePick hT, fun _ ↦ rfl⟩
    have hS' : IsSemialgebraic {p : V × (Fin n → ℝ) | (p.1, Matrix.vecCons (g₀ p.1) p.2) ∈ S} := by
      semialg
    obtain ⟨g₁, hg₁, h1, h2⟩ := ih hS'
    refine ⟨fun v ↦ Matrix.vecCons (g₀ v) (g₁ v), hg₀.vecCons hg₁, fun v ⟨w, hw⟩ ↦ h1 v ?_,
      fun v v' h ↦ ?_⟩
    · have hfib : IsSemialgebraic {t | ∃ y : Fin n → ℝ, (v, Matrix.vecCons t y) ∈ S} := by semialg
      have := linePick_mem hfib ⟨w 0, Fin.tail w, by
        rwa [show Matrix.vecCons (w 0) (Fin.tail w) = w from Fin.cons_self_tail w]⟩
      rwa [← hg₀'] at this
    · have h0 : g₀ v = g₀ v' := by simp only [hg₀', h]
      have h3 : g₁ v = g₁ v' := h2 v v' fun y ↦ by
        change (v, _) ∈ S ↔ (v', _) ∈ S
        rw [h, h0]
      simp only [h0, h3]

/-- **Semialgebraic choice.** Let `S` be a semialgebraic subset of `V × W`, `W` of finite dimension.
There is a semialgebraic map `g : V → W` whose graph over the projection of `S` lies in `S`:
`(v, g v) ∈ S` for each `v` for which there is a `w` with `(v, w) ∈ S`. The fibres
`{w | (v, w) ∈ S}` need not be closed or bounded. The value `g v` depends only on the fibre over
`v`; over all points with an empty fibre `g` has the same value, which has no meaning.

No hypothesis on the dimension of `V` is needed. The one on `W` is necessary, because a
semialgebraic map has values in a finite-dimensional space
(`ConvexAnalysis.IsSemialgebraicFun.finiteDimensional`). -/
theorem exists_isSemialgebraicFun_mem [FiniteDimensional ℝ W] {S : Set (V × W)}
    (hS : IsSemialgebraic S) : ∃ g : V → W, IsSemialgebraicFun g ∧
      (∀ v, (∃ w, (v, w) ∈ S) → (v, g v) ∈ S) ∧
      ∀ v v', (∀ w, (v, w) ∈ S ↔ (v', w) ∈ S) → g v = g v' := by
  -- `S` is the preimage of a semialgebraic set over a finite-dimensional quotient `V ⧸ M`
  obtain ⟨N, hN, h⟩ := hS.exists_cofg_forall_add_mem_iff
  have hN' : FiniteDimensional ℝ ((V × W) ⧸ N) := hN
  let M : Submodule ℝ V := LinearMap.ker (N.mkQ ∘ₗ LinearMap.inl ℝ V W)
  have hM : FiniteDimensional ℝ (V ⧸ M) := Submodule.CoFG.ker (N.mkQ ∘ₗ LinearMap.inl ℝ V W)
  let e := (finBasis ℝ W).equivFun
  obtain ⟨g, hg, h1, h2⟩ := exists_choice_pi (finrank ℝ W)
    (hS.image_linearMap (M.mkQ.prodMap e.toLinearMap))
  have key (v : V) (y) : (M.mkQ v, y) ∈ M.mkQ.prodMap e.toLinearMap '' S ↔ (v, e.symm y) ∈ S := by
    constructor
    · rintro ⟨⟨v', w⟩, hw, h3⟩
      obtain ⟨h4, rfl⟩ := Prod.ext_iff.1 h3
      have h5 : (v - v', 0) ∈ N := by
        simpa [M] using (Submodule.Quotient.eq M).1 h4.symm
      simpa using (h (v', w) (v - v', 0) h5).2 hw
    · exact fun h3 ↦ ⟨_, h3, by simp⟩
  refine ⟨fun v ↦ e.symm (g (M.mkQ v)), (hg.comp_linearMap M.mkQ).linearEquiv_comp e.symm,
    fun v ⟨w, hw⟩ ↦ (key v _).1 (h1 _ ⟨e w, (key v _).2 (by simpa using hw)⟩), fun v v' h3 ↦ ?_⟩
  exact congrArg e.symm (h2 _ _ fun y ↦ by rw [key, key, h3])

/-- **Choice of nearly minimal points.** Let `C v` be the fibres of a semialgebraic subset of
`V × W`, `W` of finite dimension, and let `f` and `ε` be semialgebraic. There is a semialgebraic `g`
such that for all `v` with `C v` nonempty and `ε v > 0`, `g v ∈ C v` and
`f v (g v) < inf {f v w | w ∈ C v} + ε v`. The infimum is `0` by convention if `f v` is not bounded
below on `C v`. -/
theorem exists_isSemialgebraicFun_lt_sInf_add [FiniteDimensional ℝ W] {C : V → Set W}
    (hC : IsSemialgebraic {p : V × W | p.2 ∈ C p.1}) {f : V → W → ℝ}
    (hf : IsSemialgebraicFun fun p : V × W ↦ f p.1 p.2) {ε : V → ℝ} (hε : IsSemialgebraicFun ε) :
    ∃ g : V → W, IsSemialgebraicFun g ∧ ∀ v, (C v).Nonempty → 0 < ε v →
      g v ∈ C v ∧ f v (g v) < sInf (f v '' C v) + ε v := by
  have hm := (IsSemialgebraicFun.sInf_image hf hC).add hε
  obtain ⟨g, hg, h, -⟩ := (hC.ofPred_and
    (.ofPred_lt hf (hm.comp_linearMap (LinearMap.fst ℝ V W)))).exists_isSemialgebraicFun_mem
  refine ⟨g, hg, fun v hv hpos ↦ h v ?_⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (hv.image (f v)) hpos
  exact ⟨w, hw, hlt⟩

/-! ### Curves -/

section Curve

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Choice of a curve near an end point.** Let `S` be a semialgebraic set of pairs `(t, w)` with
`t` real, and let there be points of `S` with `t > a` arbitrarily close to `a`. Then there is a
semialgebraic curve `γ` that is continuous on some interval `(a, b)` and satisfies `(t, γ t) ∈ S`
for all `t` in it. If the curve is bounded near `a`, it converges
(`ConvexAnalysis.IsSemialgebraicFun.exists_tendsto_of_norm_le`). -/
theorem exists_curve_of_frequently {S : Set (ℝ × W)} (hS : IsSemialgebraic S) {a : ℝ}
    (h : ∃ᶠ t in 𝓝[>] a, ∃ w, (t, w) ∈ S) :
    ∃ γ : ℝ → W, IsSemialgebraicFun γ ∧ ∃ b > a, ContinuousOn γ (Ioo a b) ∧
      ∀ t ∈ Ioo a b, (t, γ t) ∈ S := by
  obtain ⟨γ, hγ, h1, -⟩ := hS.exists_isSemialgebraicFun_mem
  have h2 : ∀ᶠ t in 𝓝[>] a, ∃ w, (t, w) ∈ S :=
    (IsSemialgebraic.ofPred_exists hS).eventually_nhdsGT_of_frequently h
  obtain ⟨Z, hZ⟩ := hγ.exists_finset_continuousAt
  obtain ⟨b, hb, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (h2.and (nhdsGT_le_cofinite a Z.finite_toSet.compl_mem_cofinite))
  exact ⟨γ, hγ, b, hb, fun t ht ↦ (hZ t (h3 ht).2).continuousWithinAt, fun t ht ↦ h1 t (h3 ht).1⟩

/-- **The curve selection lemma** (variant of [Kurdyka, Proposition 1][Kurdyka1998], for
semialgebraic sets). Each point `x` in the closure of a semialgebraic subset `A` of a
finite-dimensional normed space is the limit of a semialgebraic curve in `A`: `γ` is continuous on
some interval `(0, b)`, has values in `A` there, and `γ t → x` for `t → 0+`. For a curve that avoids
`x` apply the theorem to `A \ {x}`. The source is on o-minimal structures and has a curve that is
continuously differentiable up to the end point, which is not proved here. -/
theorem exists_curve_of_mem_closure {A : Set W} (hA : IsSemialgebraic A) {x : W}
    (hx : x ∈ closure A) :
    ∃ γ : ℝ → W, IsSemialgebraicFun γ ∧ ∃ b > 0, ContinuousOn γ (Ioo 0 b) ∧
      (∀ t ∈ Ioo 0 b, γ t ∈ A) ∧ Tendsto γ (𝓝[>] 0) (𝓝 x) := by
  -- the norm of `W` need not be semialgebraic, so distances are measured in coordinates
  let e := toEuclidean (E := W)
  have hS : IsSemialgebraic {p : ℝ × W | p.2 ∈ A ∧ ‖e p.2 - e x‖ < p.1} := by semialg
  have hne (t : ℝ) (ht : 0 < t) : ∃ w, w ∈ A ∧ ‖e w - e x‖ < t := by
    have hc : ContinuousAt (fun w ↦ ‖e w - e x‖) x := by fun_prop
    have h1 : ∀ᶠ w in 𝓝 x, ‖e w - e x‖ < t := hc.eventually_lt_const (by simpa using ht)
    obtain ⟨w, hw, hwA⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually h1).exists
    exact ⟨w, hw, hwA⟩
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ w, (t, w) ∈ {p : ℝ × W | p.2 ∈ A ∧ ‖e p.2 - e x‖ < p.1} := by
    filter_upwards [self_mem_nhdsWithin] with t ht using hne t ht
  obtain ⟨γ, hγ, b, hb, hc, h3⟩ := hS.exists_curve_of_frequently h2.frequently
  refine ⟨γ, hγ, b, hb, hc, fun t ht ↦ (h3 t ht).1, ?_⟩
  have h4 : Tendsto (fun t ↦ e (γ t)) (𝓝[>] 0) (𝓝 (e x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun t ↦ norm_nonneg _)
      (mem_of_superset (Ioo_mem_nhdsGT hb) fun t ht ↦ (h3 t ht).2.le) ?_)
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  refine ((e.symm.continuous.tendsto _).comp h4).congr' (.of_forall fun t ↦ ?_) |>.trans ?_
  · exact e.symm_apply_apply (γ t)
  · rw [e.symm_apply_apply]

end Curve

end IsSemialgebraic

end ConvexAnalysis
