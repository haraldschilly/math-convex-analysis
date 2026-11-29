/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly
-/
module

public import ConvexAnalysis.SubgradientExistence
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The sum rule, the chain rule and the optimality condition

## Main results

* `ConvexAnalysis.subdifferential_add_comp`: the sum rule with a bounded linear map
  `A : H → K` between Hilbert spaces, `∂(g + f ∘ A) x = ∂g x + A† (∂f (A x))`, if `f` is
  continuous at `A x₀` for a point `x₀ ∈ dom g` with `A x₀ ∈ dom f`.
* `ConvexAnalysis.subdifferential_comp`: the **chain rule** `∂(f ∘ A) x = A† (∂f (A x))`, if `f` is
  continuous at a point of `dom f` in the range of `A`.
* `ConvexAnalysis.subdifferential_add`: the **Moreau–Rockafellar sum rule**
  `∂(f + g) x = ∂f x + ∂g x` for convex `f`, `g : H → EReal` on a Hilbert space, if `f` is
  continuous at a point of `dom f ∩ dom g`. Variants: `subdifferential_add_of_continuousAt_right`
  (`g` continuous), `subdifferential_add_of_eventually_le` (`f` bounded above near a point of
  `dom g`, which for convex `f` is the same condition), and `subdifferential_add_of_mem_interior`
  (finite dimension, a point of `interior (dom f) ∩ dom g`).
* `ConvexAnalysis.subdifferential_add_convexIndicator`: `∂(f + ι_C) x = ∂f x + N_C x`.
* `ConvexAnalysis.isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone`: for a proper convex
  `f` that is continuous at a point of `dom f ∩ C`, a point `x ∈ C` minimizes `f` on `C` iff
  `0 ∈ ∂f x + N_C x`.
* `ConvexAnalysis.subdifferential_coe_add_convexIndicator` and
  `ConvexAnalysis.isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone`: the same for a
  continuous convex `f : H → ℝ`.

## Implementation notes

All rules are proved once, in `subdifferential_add_comp_of_eventually_le`; the sum rule is the case
`A = id` and the chain rule the case `g = 0`. The inclusion `⊇` holds for all `f` and `g`. For `⊆`,
let `u` be a subgradient of `g + f ∘ A` at `x`. The interior of `epi f ⊆ K × ℝ` is nonempty and
does not meet the convex set `B`, the image under `A × id` of
`{(y, t) | g y ≤ f (A x) + g x + ⟪y - x, u⟫ - t}`. A separating functional is not vertical, because
`B` contains points `(A x₀, t)` below the interior point `(A x₀, M + 1)` of `epi f`, and it supports
`epi f` at `(A x, f (A x))`. So it gives a subgradient `w` of `f` at `A x`
(`hasSubgradientAt_of_forall_mem_epigraph_le`), and the inequality on `B` says that `u - A† w` is a
subgradient of `g` at `x`.

No properness is assumed: if `f + g` has a subgradient anywhere, then `f` and `g` never take the
value `⊥`. Nor is lower semicontinuity assumed; this is the classical form of the theorem with a
continuity condition, as in [ET, Chapter I].

## References

* [BC] H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapter 16.
* [ET] I. Ekeland, R. Temam, *Convex Analysis and Variational Problems*, North-Holland, 1976,
  Chapter I.
* [R] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Sections 23 and 27.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section LinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- A subgradient `w` of `f` at `A x` gives the subgradient `A† w` of `f ∘ A` at `x`. -/
theorem HasSubgradientAt.comp_continuousLinearMap {f : K → EReal} {w : K} {x : H}
    (A : H →L[ℝ] K) (h : HasSubgradientAt f w (A x)) :
    HasSubgradientAt (f ∘ A) (ContinuousLinearMap.adjoint A w) x := by
  obtain ⟨r, hr⟩ := h.exists_coe
  rw [hasSubgradientAt_iff_of_eq_coe (f := f ∘ A) hr]
  intro y
  have hy := (hasSubgradientAt_iff_of_eq_coe hr).1 h (A y)
  rw [ContinuousLinearMap.adjoint_inner_right, map_sub]
  exact hy

/-- **Sum rule with a linear map** (Moreau–Rockafellar): for convex `g : H → EReal` and
`f : K → EReal` and a bounded linear map `A : H → K`, if `f` is bounded above near `A x₀` for a
point `x₀ ∈ dom g`, then `∂(g + f ∘ A) x = ∂g x + A† (∂f (A x))` for every `x`. The sum rule is the
case `A = id`, the chain rule the case `g = 0`. -/
theorem subdifferential_add_comp_of_eventually_le {g : H → EReal} {f : K → EReal}
    (hg : ConvexFun g) (hf : ConvexFun f) (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain g) {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), f z ≤ M) (x : H) :
    subdifferential (g + f ∘ A) x =
      subdifferential g x + ContinuousLinearMap.adjoint A '' subdifferential f (A x) := by
  refine Subset.antisymm (fun u hu ↦ ?_) ?_
  swap
  · rintro _ ⟨v, hv, _, ⟨w, hw, rfl⟩, rfl⟩
    exact hv.add (hw.comp_continuousLinearMap A)
  -- `g` and `f` are greater than `⊥`, and finite at `x` and `A x`
  have hb := fun y ↦ EReal.bot_lt_add_iff.1 (hu.isProper.bot_lt y)
  have hgb : ∀ y, ⊥ < g y := fun y ↦ (hb y).1
  have hint₀ : A x₀ ∈ interior (effectiveDomain f) := by
    rw [mem_interior_iff_mem_nhds]
    exact hM.mono fun z hz ↦ hz.trans_lt (EReal.coe_lt_top M)
  have hfb : ∀ z, ⊥ < f z := hf.bot_lt_of_mem_interior hint₀ (hb x₀).2
  obtain ⟨hgx, hfx⟩ :=
    (EReal.add_ne_top_iff_ne_top₂ (hgb x).ne' (hfb (A x)).ne').1 hu.mem_effectiveDomain.ne
  obtain ⟨a, ha⟩ : ∃ a : ℝ, f (A x) = a := ⟨_, (EReal.coe_toReal hfx (hfb (A x)).ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, g x = b := ⟨_, (EReal.coe_toReal hgx (hgb x).ne').symm⟩
  have hfg : (g + f ∘ A) x = ((b + a : ℝ) : EReal) := by simp [ha, hb]
  have hsub := (hasSubgradientAt_iff_of_eq_coe hfg).1 hu
  -- the set `B₀ ⊆ H × ℝ` below the shifted negative of `g`, and its image `B ⊆ K × ℝ`
  set B₀ : Set (H × ℝ) := {p | g p.1 ≤ ((a + b + ⟪p.1 - x, u⟫_ℝ - p.2 : ℝ) : EReal)}
  have hB₀c : Convex ℝ B₀ := by
    intro p hp q hq s t hs ht hst
    have h := hg.apply_smul_add_smul_le (show g p.1 ≤ _ from hp) (show g q.1 ≤ _ from hq) hs ht hst
    show g (s • p + t • q).1 ≤ ((a + b + ⟪(s • p + t • q).1 - x, u⟫_ℝ - (s • p + t • q).2 : ℝ) :
      EReal)
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    refine h.trans_eq ?_
    congr 1
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    obtain rfl : t = 1 - s := by linarith
    ring
  set L : H × ℝ →ₗ[ℝ] K × ℝ := (A : H →ₗ[ℝ] K).prodMap LinearMap.id with hL
  have hL' : ∀ p : H × ℝ, L p = (A p.1, p.2) := fun p ↦ rfl
  set B : Set (K × ℝ) := L '' B₀
  have hBc : Convex ℝ B := hB₀c.linear_image L
  have hdisj : Disjoint (interior (epigraph f)) B := by
    rw [Set.disjoint_left]
    rintro _ hA ⟨⟨y, t⟩, hyB, rfl⟩
    rw [hL'] at hA
    have h1 : f (A y) < t := lt_of_mem_interior_epigraph hA
    have h2 : g y ≤ ((a + b + ⟪y - x, u⟫_ℝ - t : ℝ) : EReal) := hyB
    have h3 := hsub y
    obtain ⟨α', hα'⟩ : ∃ r : ℝ, f (A y) = r :=
      ⟨_, (EReal.coe_toReal (h1.trans (EReal.coe_lt_top t)).ne (hfb _).ne').symm⟩
    obtain ⟨β', hβ'⟩ : ∃ r : ℝ, g y = r :=
      ⟨_, (EReal.coe_toReal (h2.trans_lt (EReal.coe_lt_top _)).ne (hgb y).ne').symm⟩
    rw [hα'] at h1
    rw [hβ'] at h2
    simp only [Pi.add_apply, Function.comp_apply, hα', hβ', ← EReal.coe_add] at h3
    have e1 := EReal.coe_lt_coe_iff.1 h1
    have e2 := EReal.coe_le_coe_iff.1 h2
    have e3 := EReal.coe_le_coe_iff.1 h3
    linarith
  have hint := mem_interior_epigraph_of_eventually_le hM (lt_add_one M)
  obtain ⟨φ, c, hφA, hφB⟩ := geometric_hahn_banach_open hf.interior isOpen_interior hBc hdisj
  have hφepi : ∀ p ∈ epigraph f, φ p ≤ c := by
    intro p hp
    have hcl : p ∈ closure (interior (epigraph f)) := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior hf ⟨_, hint⟩]
      exact subset_closure hp
    exact closure_minimal (fun q hq ↦ (hφA q hq).le)
      (isClosed_le φ.continuous continuous_const) hcl
  have hxa : ((A x, a) : K × ℝ) ∈ B := by
    refine ⟨(x, a), ?_, hL' _⟩
    show g x ≤ ((a + b + ⟪x - x, u⟫_ℝ - a : ℝ) : EReal)
    rw [hb]
    simp
  have hcxa : c ≤ φ (A x, a) := hφB _ hxa
  -- the functional is not vertical
  set T₀ : ℝ := a + b + ⟪x₀ - x, u⟫_ℝ - (g x₀).toReal
  have hx₀B : ((A x₀, min T₀ (M + 1)) : K × ℝ) ∈ B := by
    refine ⟨(x₀, min T₀ (M + 1)), ?_, hL' _⟩
    show g x₀ ≤ ((a + b + ⟪x₀ - x, u⟫_ℝ - min T₀ (M + 1) : ℝ) : EReal)
    rw [← EReal.coe_toReal (mem_effectiveDomain.1 hx₀).ne (hgb x₀).ne']
    exact EReal.coe_le_coe_iff.2 (by have := min_le_left T₀ (M + 1); linarith)
  have hφ0 : φ ((0 : K), (1 : ℝ)) < 0 := by
    have h1 := hφA _ hint
    have h2 := hφB _ hx₀B
    rw [strongDual_prod_apply φ] at h1 h2
    by_contra hα0
    rw [not_lt] at hα0
    have := mul_le_mul_of_nonneg_right (min_le_right T₀ (M + 1)) hα0
    linarith
  have hv := hasSubgradientAt_of_forall_mem_epigraph_le φ hφ0 ha
    (fun p hp ↦ (hφepi p hp).trans hcxa)
  set α : ℝ := φ ((0 : K), (1 : ℝ)) with hα
  set ω : StrongDual ℝ K := φ.comp (ContinuousLinearMap.inl ℝ K ℝ) with hω
  set w : K := (-α)⁻¹ • (InnerProductSpace.toDual ℝ K).symm ω with hwdef
  have hpos : 0 < -α := neg_pos.2 hφ0
  have hinner : ∀ y, ⟪y - x, ContinuousLinearMap.adjoint A w⟫_ℝ =
      (-α)⁻¹ * (ω (A y) - ω (A x)) := fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, map_sub, hwdef, real_inner_smul_right,
      real_inner_comm, InnerProductSpace.toDual_symm_apply, map_sub]
  -- `u - A† w` is a subgradient of `g`
  have hgv : HasSubgradientAt g (u - ContinuousLinearMap.adjoint A w) x := by
    rw [hasSubgradientAt_iff_of_eq_coe hb]
    intro y
    by_cases hy : g y = ⊤
    · rw [hy]
      exact le_top
    obtain ⟨β', hβ'⟩ : ∃ r : ℝ, g y = r := ⟨_, (EReal.coe_toReal hy (hgb y).ne').symm⟩
    have hyB : ((A y, a + b + ⟪y - x, u⟫_ℝ - β') : K × ℝ) ∈ B := by
      refine ⟨(y, a + b + ⟪y - x, u⟫_ℝ - β'), ?_, hL' _⟩
      show g y ≤ ((a + b + ⟪y - x, u⟫_ℝ - (a + b + ⟪y - x, u⟫_ℝ - β') : ℝ) : EReal)
      rw [hβ']
      exact EReal.coe_le_coe_iff.2 (le_of_eq (by ring))
    have h := (hφepi (A x, a) (mem_epigraph.2 ha.le)).trans (hφB _ hyB)
    rw [strongDual_prod_apply φ (A x) a, strongDual_prod_apply φ (A y), ← hω, ← hα] at h
    rw [hβ', inner_sub_right, hinner y]
    apply EReal.coe_le_coe_iff.2
    have key : (b + ⟪y - x, u⟫_ℝ - β') * -α ≤ ω (A y) - ω (A x) := by linarith
    have key' : b + ⟪y - x, u⟫_ℝ - β' ≤ (-α)⁻¹ * (ω (A y) - ω (A x)) := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact key
    linarith
  exact Set.mem_add.2 ⟨u - ContinuousLinearMap.adjoint A w, hgv, ContinuousLinearMap.adjoint A w,
    ⟨w, hv, rfl⟩, sub_add_cancel u _⟩

/-- **Sum rule with a linear map**: for convex `g : H → EReal` and `f : K → EReal` and a bounded
linear map `A`, if `f` is continuous at `A x₀` for a point `x₀ ∈ dom g` with `A x₀ ∈ dom f`, then
`∂(g + f ∘ A) x = ∂g x + A† (∂f (A x))` for every `x` [BC, Chapter 16]. -/
theorem subdifferential_add_comp {g : H → EReal} {f : K → EReal} (hg : ConvexFun g)
    (hf : ConvexFun f) (A : H →L[ℝ] K) {x₀ : H} (hx₀g : x₀ ∈ effectiveDomain g)
    (hx₀f : A x₀ ∈ effectiveDomain f) (hfc : ContinuousAt f (A x₀)) (x : H) :
    subdifferential (g + f ∘ A) x =
      subdifferential g x + ContinuousLinearMap.adjoint A '' subdifferential f (A x) := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc.upperSemicontinuousAt hx₀f
  exact subdifferential_add_comp_of_eventually_le hg hf A hx₀g hM x

/-- **Chain rule**: for a convex `f : K → EReal` and a bounded linear map `A`, if `f` is bounded
above near a point of the range of `A`, then `∂(f ∘ A) x = A† (∂f (A x))` for every `x`. -/
theorem subdifferential_comp_of_eventually_le {f : K → EReal} (hf : ConvexFun f)
    (A : H →L[ℝ] K) {x₀ : H} {M : ℝ} (hM : ∀ᶠ z in 𝓝 (A x₀), f z ≤ M) (x : H) :
    subdifferential (f ∘ A) x = ContinuousLinearMap.adjoint A '' subdifferential f (A x) := by
  have h := subdifferential_add_comp_of_eventually_le (g := fun _ ↦ ((0 : ℝ) : EReal))
    (convexFun_coe_iff.2 (convexOn_const 0 convex_univ)) hf A (x₀ := x₀) (by simp) hM x
  have h0 : (fun _ : H ↦ ((0 : ℝ) : EReal)) + f ∘ A = f ∘ A := by
    ext y
    simp
  rw [h0, subdifferential_const, Set.singleton_zero, zero_add] at h
  exact h

/-- **Chain rule** [BC, Chapter 16]: for a convex `f : K → EReal` and a bounded linear map `A`, if
`f` is continuous at a point `A x₀` of its domain, then `∂(f ∘ A) x = A† (∂f (A x))` for every
`x`. -/
theorem subdifferential_comp {f : K → EReal} (hf : ConvexFun f) (A : H →L[ℝ] K) {x₀ : H}
    (hx₀ : A x₀ ∈ effectiveDomain f) (hfc : ContinuousAt f (A x₀)) (x : H) :
    subdifferential (f ∘ A) x = ContinuousLinearMap.adjoint A '' subdifferential f (A x) := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc.upperSemicontinuousAt hx₀
  exact subdifferential_comp_of_eventually_le hf A hM x

end LinearMap

section SumRule

variable {f g : H → EReal}

/-- **Sum rule** (Moreau–Rockafellar): for convex `f` and `g`, if `f` is bounded above near a point
`x₀` of `dom g`, then `∂(f + g) x = ∂f x + ∂g x` for every `x`. For convex `f`, being bounded above
near `x₀` is the same as `x₀ ∈ dom f` with `f` continuous at `x₀` (`subdifferential_add`). -/
theorem subdifferential_add_of_eventually_le (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀ : x₀ ∈ effectiveDomain g) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x₀, f y ≤ M) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  have h := subdifferential_add_comp_of_eventually_le hg hf (ContinuousLinearMap.id ℝ H) hx₀
    (by simpa using hM) x
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', Function.comp_id,
    Set.image_id, id_eq] at h
  rw [add_comm f g, h, add_comm]

/-- **Sum rule** (Moreau–Rockafellar): for convex `f` and `g`, if `f` is continuous at a point
`x₀ ∈ dom f ∩ dom g`, then `∂(f + g) x = ∂f x + ∂g x` for every `x`. This is the classical form
with a continuity condition and without lower semicontinuity [ET, Chapter I]. [BC, Chapter 16]
gives sum rules for lower semicontinuous functions, and [R, Section 23] proves the rule on `ℝⁿ`
under `ri (dom f) ∩ ri (dom g) ≠ ∅`. -/
theorem subdifferential_add (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : x₀ ∈ effectiveDomain g) (hfc : ContinuousAt f x₀)
    (x : H) : subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  obtain ⟨M, hM⟩ := exists_eventually_le_of_upperSemicontinuousAt hfc.upperSemicontinuousAt hx₀f
  exact subdifferential_add_of_eventually_le hf hg hx₀g hM x

/-- The sum rule with the continuity condition on the second function. -/
theorem subdifferential_add_of_continuousAt_right (hf : ConvexFun f) (hg : ConvexFun g) {x₀ : H}
    (hx₀f : x₀ ∈ effectiveDomain f) (hx₀g : x₀ ∈ effectiveDomain g) (hgc : ContinuousAt g x₀)
    (x : H) : subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  rw [add_comm f g, subdifferential_add hg hf hx₀g hx₀f hgc x, add_comm]

omit [CompleteSpace H] in
/-- The sum rule in finite dimension: it suffices that some point of `dom g` is an interior point
of `dom f`. -/
theorem subdifferential_add_of_mem_interior [FiniteDimensional ℝ H] (hf : ConvexFun f)
    (hg : ConvexFun g) {x₀ : H} (hx₀f : x₀ ∈ interior (effectiveDomain f))
    (hx₀g : x₀ ∈ effectiveDomain g) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  obtain ⟨M, hM⟩ := hf.exists_eventually_le_of_mem_interior hx₀f
  exact subdifferential_add_of_eventually_le hf hg hx₀g hM x

end SumRule

section Indicator

variable {f : H → EReal} {C : Set H}

/-- **Sum rule** with an indicator function: for a convex `f` and a convex set `C`, if `f` is
continuous at a point of `dom f ∩ C`, then `∂(f + ι_C) x = ∂f x + N_C x` for every `x`. -/
theorem subdifferential_add_convexIndicator (hf : ConvexFun f) (hC : Convex ℝ C) {x₀ : H}
    (hx₀f : x₀ ∈ effectiveDomain f) (hx₀C : x₀ ∈ C) (hfc : ContinuousAt f x₀) (x : H) :
    subdifferential (f + convexIndicator C) x = subdifferential f x + normalCone C x := by
  rw [← subdifferential_convexIndicator]
  exact subdifferential_add hf (convexFun_convexIndicator_iff.2 hC) hx₀f (by simpa using hx₀C)
    hfc x

/-- **Optimality condition for nonsmooth convex problems**: for a proper convex `f` that is
continuous at a point of `dom f ∩ C`, with `C` convex, a point `x ∈ C` minimizes `f` on `C` iff
there is a subgradient `u ∈ ∂f x` with `-u ∈ N_C x`, that is, `0 ∈ ∂f x + N_C x`. Rockafellar
proves this on `ℝⁿ` under a relative interior condition [R, Section 27]. -/
theorem isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone (hf : ConvexFun f)
    (hp : IsProper f) (hC : Convex ℝ C) {x₀ : H} (hx₀f : x₀ ∈ effectiveDomain f) (hx₀C : x₀ ∈ C)
    (hfc : ContinuousAt f x₀) {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔ ∃ u ∈ subdifferential f x, -u ∈ normalCone C x := by
  refine ⟨fun hmin ↦ ?_, fun ⟨u, hu, hnu⟩ ↦
    isMinOn_of_mem_subdifferential_neg_mem_normalCone hu hnu⟩
  have htop : ∀ y, f y + ⊤ = ⊤ := fun y ↦ EReal.add_top_of_ne_bot (hp.bot_lt y).ne'
  have hpC : IsProper (f + convexIndicator C) := by
    refine ⟨fun y ↦ ?_, x₀, by simpa [hx₀C] using hx₀f⟩
    by_cases hy : y ∈ C
    · simpa [hy] using hp.bot_lt y
    · simp [hy, htop]
  have hmin' : IsMinOn (f + convexIndicator C) univ x := by
    rw [isMinOn_iff]
    intro y _
    by_cases hy : y ∈ C
    · simpa [hx, hy] using isMinOn_iff.1 hmin y hy
    · simp [hy, htop]
  have h0 := hpC.zero_mem_subdifferential_iff.2 hmin'
  rw [subdifferential_add_convexIndicator hf hC hx₀f hx₀C hfc x, Set.mem_add] at h0
  obtain ⟨u, hu, w, hw, huw⟩ := h0
  exact ⟨u, hu, by rwa [neg_eq_of_add_eq_zero_right huw]⟩

end Indicator

section RealValued

variable {f : H → ℝ} {C : Set H}

/-- **Sum rule** with an indicator function, for a continuous convex `f : H → ℝ` and a convex set
`C`: `∂(f + ι_C) x = ∂f x + N_C x` at every `x`. Both sides are empty if `x ∉ C`. -/
theorem subdifferential_coe_add_convexIndicator (hf : ConvexOn ℝ univ f) (hfc : Continuous f)
    (hC : Convex ℝ C) (x : H) :
    subdifferential ((fun y ↦ (f y : EReal)) + convexIndicator C) x =
      subdifferential (fun y ↦ (f y : EReal)) x + normalCone C x := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have htop : ((fun y ↦ (f y : EReal)) + convexIndicator (∅ : Set H)) x = ⊤ := by simp
    rw [subdifferential_eq_empty_of_eq_top htop, normalCone_of_notMem (notMem_empty x),
      add_empty]
  exact subdifferential_add_convexIndicator (convexFun_coe_iff.2 hf) hC (x₀ := x₀) (by simp) hx₀
    (continuous_coe_real_ereal.comp hfc).continuousAt x

/-- **Optimality condition** for a continuous convex `f : H → ℝ` and a convex set `C`: a point
`x ∈ C` minimizes `f` on `C` iff `0 ∈ ∂f x + N_C x`. -/
theorem isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone (hf : ConvexOn ℝ univ f)
    (hfc : Continuous f) (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔
      ∃ u ∈ subdifferential (fun y ↦ (f y : EReal)) x, -u ∈ normalCone C x := by
  have hp : IsProper ((fun y ↦ (f y : EReal)) + convexIndicator C) := by
    refine ⟨fun y ↦ ?_, x, by simp [hx]⟩
    by_cases hy : y ∈ C <;> simp [hy]
  -- `x` minimizes `f` on `C` iff it minimizes `f + ι_C`
  have hmin : IsMinOn f C x ↔ IsMinOn ((fun y ↦ (f y : EReal)) + convexIndicator C) univ x := by
    simp only [isMinOn_iff, mem_univ, true_implies, Pi.add_apply]
    constructor
    · intro h y
      by_cases hy : y ∈ C
      · simpa [hx, hy] using h y hy
      · simp [hy]
    · intro h y hy
      simpa [hx, hy] using h y
  rw [hmin, ← hp.zero_mem_subdifferential_iff, subdifferential_coe_add_convexIndicator hf hfc hC x,
    Set.mem_add]
  constructor
  · rintro ⟨u, hu, w, hw, huw⟩
    refine ⟨u, hu, ?_⟩
    rwa [neg_eq_of_add_eq_zero_right huw]
  · rintro ⟨u, hu, hnu⟩
    exact ⟨u, hu, -u, hnu, add_neg_cancel u⟩

omit [CompleteSpace H] in
/-- The optimality condition in finite dimension, where convexity implies continuity. -/
theorem isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone_of_finiteDimensional
    [FiniteDimensional ℝ H] (hf : ConvexOn ℝ univ f) (hC : Convex ℝ C) {x : H} (hx : x ∈ C) :
    IsMinOn f C x ↔
      ∃ u ∈ subdifferential (fun y ↦ (f y : EReal)) x, -u ∈ normalCone C x :=
  isMinOn_iff_exists_mem_subdifferential_coe_neg_mem_normalCone hf
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hC hx

end RealValued

end ConvexAnalysis
