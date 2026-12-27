/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ClarkeRegular
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Clarke's generalized gradient in normed spaces

For `f : E → ℝ` on a real normed space `E`, Clarke's generalized gradient `∂_C f x` is the set of
continuous linear functionals `ξ ∈ E*` with `ξ v ≤ f°(x; v)` in every direction `v`
[Clarke, Chapter 2][Clarke], [Clarke1980, Section 2][Clarke1980]. For `f` Lipschitz with constant
`K` near `x`, the function `f°(x; ·)` is sublinear and bounded by `K ‖·‖`, and the Hahn–Banach
theorem gives the main properties: `∂_C f x` is nonempty, convex, weak-* closed and contained in the
closed ball of radius `K`, hence weak-* compact (Banach–Alaoglu), and `f°(x; v)` is the largest
value of `ξ v` over `ξ ∈ ∂_C f x` (the max formula). This file is the single source of the
calculus of the generalized gradient: in a real inner product space, `∂_C f x` corresponds to
`clarkeSubdifferential f x` under the Riesz map, and `Clarke.lean` derives the Hilbert-space
results from the ones here.

## Main definitions

* `ConvexAnalysis.clarkeSubdifferentialDual f x`: Clarke's generalized gradient `∂_C f x`, a set
  of continuous linear functionals.

## Main statements

* `ConvexAnalysis.exists_continuous_extension_of_le_sublinear`,
  `ConvexAnalysis.exists_continuous_le_sublinear_eq`,
  `ConvexAnalysis.exists_continuous_le_sublinear_comp_eq`,
  `ConvexAnalysis.exists_continuous_le_sublinear_add`: the Hahn–Banach theorem for a sublinear
  `p` with `p v ≤ C ‖v‖`, with continuous extensions, and its consequences: `p` is the maximum of
  the continuous linear functionals below it, and the rules for `p ∘ A` and `p + q`.
* `ConvexAnalysis.convex_clarkeSubdifferentialDual`,
  `ConvexAnalysis.isClosed_toStrongDual_preimage_clarkeSubdifferentialDual`,
  `ConvexAnalysis.norm_le_of_mem_clarkeSubdifferentialDual`,
  `ConvexAnalysis.isCompact_toStrongDual_preimage_clarkeSubdifferentialDual`: `∂_C f x` is convex,
  weak-* closed, bounded by the Lipschitz constant and weak-* compact.
* `ConvexAnalysis.exists_mem_clarkeSubdifferentialDual_eq`,
  `ConvexAnalysis.isGreatest_image_clarkeSubdifferentialDual`,
  `ConvexAnalysis.clarkeDeriv_eq_iSup_clarkeSubdifferentialDual`: the **max formula**
  `f°(x; v) = max {ξ v | ξ ∈ ∂_C f x}`; `ConvexAnalysis.nonempty_clarkeSubdifferentialDual`.
* `ConvexAnalysis.zero_mem_clarkeSubdifferentialDual_of_isLocalMin`,
  `ConvexAnalysis.zero_mem_clarkeSubdifferentialDual_of_isLocalMax`: **Fermat's rule**.
* `ConvexAnalysis.clarkeSubdifferentialDual_neg`,
  `ConvexAnalysis.clarkeSubdifferentialDual_const_smul`: `∂_C (-f) x = -∂_C f x` and
  `∂_C (c f) x = c ∂_C f x`.
* `ConvexAnalysis.mem_clarkeSubdifferentialDual_of_hasFDerivAt`,
  `ConvexAnalysis.clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt`,
  `ConvexAnalysis.clarkeSubdifferentialDual_eq_singleton_of_contDiffAt`: a Fréchet derivative lies
  in `∂_C f x`, and `∂_C f x = {f'}` for a strict derivative `f'`.
* `ConvexAnalysis.setOf_forall_add_le_subset_clarkeSubdifferentialDual`,
  `ConvexAnalysis.clarkeSubdifferentialDual_eq_of_convexOn`: subgradients of convex analysis lie
  in `∂_C f x`, and for a convex `f` continuous at `x` they are all of `∂_C f x`.
* `ConvexAnalysis.ClarkeRegularAt.mem_clarkeSubdifferentialDual_iff`: for regular `f`, the
  generalized gradient in terms of one-sided directional derivatives.
* `ConvexAnalysis.clarkeSubdifferentialDual_add_subset`,
  `ConvexAnalysis.clarkeSubdifferentialDual_add_eq_of_clarkeRegularAt`: the **sum rule**
  `∂_C (f + g) x ⊆ ∂_C f x + ∂_C g x`, with equality for regular `f` and `g`;
  `ConvexAnalysis.clarkeSubdifferentialDual_add_eq_of_hasStrictFDerivAt`: equality if `g` is
  strictly differentiable; `ConvexAnalysis.clarkeSubdifferentialDual_sum_subset`,
  `ConvexAnalysis.clarkeSubdifferentialDual_sum_eq_of_clarkeRegularAt`: finite sums.
* `ConvexAnalysis.clarkeSubdifferentialDual_subset_clarkeSubdifferentialDual_iSup`,
  `ConvexAnalysis.convexHull_subset_clarkeSubdifferentialDual_iSup`: one inclusion of the max rule
  for regular functions, `convexHull (⋃ active i, ∂_C (F i) x) ⊆ ∂_C (⨆ i, F i) x`.
* `ConvexAnalysis.clarkeSubdifferentialDual_comp_subset_of_hasStrictFDerivAt`: the **chain rule**
  `∂_C (f ∘ G) x ⊆ ∂_C f (G x) ∘ G'`, and the linear case
  `ConvexAnalysis.clarkeSubdifferentialDual_comp_continuousLinearMap_subset`; equality for regular
  `f`
  (`ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_of_clarkeRegularAt`), for regular `-f`
  (`ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_of_clarkeRegularAt_neg`), for convex `f`
  (`ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_of_convexOn`) and for surjective `G'`
  between Banach spaces (`ConvexAnalysis.clarkeSubdifferentialDual_comp_eq_of_surjective`).
* `ConvexAnalysis.exists_mem_clarkeSubdifferentialDual_sub_eq`: **Lebourg's mean value
  theorem**.
* `ConvexAnalysis.mem_clarkeSubdifferentialDual_of_tendsto`,
  `ConvexAnalysis.isClosed_graph_clarkeSubdifferentialDual`: the graph of `∂_C f` is closed for the
  norm topology on `E` and the weak-* topology on `E*`.

## Implementation notes

Unlike most of the library, which works in real inner product spaces and represents subgradients
as vectors, this file works in a real normed space, and the elements of `∂_C f x` are continuous
linear functionals; the bridge lemmas in `Clarke.lean`
(`ConvexAnalysis.clarkeSubdifferential_eq_preimage_toDualMap`,
`ConvexAnalysis.clarkeSubdifferential_eq_image_toDual_symm`) relate the two. The max rule
`∂_C (⨆ i, F i) x ⊆ convexHull (⋃ active i, ∂_C (F i) x)` is proved only in Hilbert space so far,
through the max rule of convex analysis (`MaxRule.lean`).

The Hahn–Banach lemmas are named after Mathlib's `exists_extension_of_le_sublinear`; `continuous`
marks that they produce continuous linear functionals, which needs the bound `p v ≤ C ‖v‖`, as in
Mathlib's `Module.Dual.exists_continuous_extension_of_le_seminorm_real`. That lemma needs a
seminorm, which `f°(x; ·)` is not: it is sublinear but not symmetric.

The weak-* topology is the topology of `WeakDual ℝ E`, a type synonym of `StrongDual ℝ E`; weak-*
closedness and compactness are stated for the preimage under `WeakDual.toStrongDual`, as in
Mathlib's `WeakDual.isCompact_closedBall`.

The sum rule and the chain rule follow from one Hahn–Banach argument
(`ConvexAnalysis.exists_continuous_le_sublinear_comp_eq`): a linear functional `ζ ≤ p ∘ A` vanishes
on the kernel of `A`, so it defines a linear functional on the range of `A` below `p`, which extends
to `E*`. The sum rule is the case of the diagonal map `v ↦ (v, v)` into `E × E` and of
`p (v, w) = f°(x; v) + g°(x; w)`. No weak-* compactness or separation in `WeakDual` is needed.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Chapter 2.
* [F. H. Clarke, *Nonsmooth analysis and optimization*][Clarke1980], Proceedings of the
  International Congress of Mathematicians (Helsinki, 1978), Acad. Sci. Fennica, 1980, 847–853,
  Section 2.
* [G. Lebourg, *Valeur moyenne pour gradient généralisé*][Lebourg1975], C. R. Acad. Sci. Paris Sér.
  A 281 (1975), 795–797.

## Tags

Clarke generalized gradient, nonsmooth analysis, Hahn–Banach theorem, Banach–Alaoglu theorem, sum
rule, chain rule
-/

@[expose] public section

open Set Filter Topology Function
open scoped Pointwise NNReal

namespace ConvexAnalysis

/-! ### Hahn–Banach for sublinear functions bounded by a multiple of the norm -/

section Sublinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A positively homogeneous `p` vanishes at `0`. -/
private theorem sublinear_zero {p : E → ℝ}
    (hp_hom : ∀ c : ℝ, 0 < c → ∀ v, p (c • v) = c * p v) : p 0 = 0 := by
  have h := hp_hom 2 two_pos 0
  rw [smul_zero] at h
  linarith

/-- **Hahn–Banach theorem** for a sublinear `p` with `p v ≤ C ‖v‖`: a linear functional on a
subspace that lies below `p` extends to a continuous linear functional below `p`. -/
theorem exists_continuous_extension_of_le_sublinear (ℓ : E →ₗ.[ℝ] ℝ) {p : E → ℝ} {C : ℝ}
    (hp_hom : ∀ c : ℝ, 0 < c → ∀ v, p (c • v) = c * p v)
    (hp_add : ∀ v w, p (v + w) ≤ p v + p w) (hp_le : ∀ v, p v ≤ C * ‖v‖)
    (hℓ : ∀ v : ℓ.domain, ℓ v ≤ p v) :
    ∃ ξ : StrongDual ℝ E, (∀ v : ℓ.domain, ξ v = ℓ v) ∧ ∀ v, ξ v ≤ p v := by
  obtain ⟨g, hgℓ, hgp⟩ := exists_extension_of_le_sublinear ℓ p hp_hom hp_add hℓ
  refine ⟨g.mkContinuous C fun v ↦ ?_, hgℓ, hgp⟩
  have h1 := (hgp v).trans (hp_le v)
  have h2 := (hgp (-v)).trans (hp_le (-v))
  rw [map_neg, norm_neg] at h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- For a sublinear `p` with `p v ≤ C ‖v‖`, some continuous linear functional below `p` attains
`p` at a given `v`: `p` is the maximum of the continuous linear functionals below it. -/
theorem exists_continuous_le_sublinear_eq {p : E → ℝ} {C : ℝ}
    (hp_hom : ∀ c : ℝ, 0 < c → ∀ v, p (c • v) = c * p v)
    (hp_add : ∀ v w, p (v + w) ≤ p v + p w) (hp_le : ∀ v, p v ≤ C * ‖v‖) (v : E) :
    ∃ ξ : StrongDual ℝ E, (∀ w, ξ w ≤ p w) ∧ ξ v = p v := by
  have hp0 := sublinear_zero hp_hom
  have hH : ∀ c : ℝ, c • v = 0 → (RingHom.id ℝ) c • p v = 0 := by
    intro c hc
    rcases smul_eq_zero.1 hc with rfl | rfl
    · simp
    · simp [hp0]
  have hle : ∀ w : (LinearPMap.mkSpanSingleton' v (p v) hH).domain,
      LinearPMap.mkSpanSingleton' v (p v) hH w ≤ p w := by
    rintro ⟨w, hw⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h1 : p (c • v) = -c * p (-v) := by
        rw [← hp_hom (-c) (neg_pos.2 hc), smul_neg, neg_smul, neg_neg]
      have h2 := hp_add v (-v)
      rw [add_neg_cancel, hp0] at h2
      rw [h1]
      nlinarith
    · simp [hp0]
    · rw [hp_hom c hc]
  obtain ⟨ξ, hξ, hξp⟩ := exists_continuous_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton' v (p v) hH) hp_hom hp_add hp_le hle
  exact ⟨ξ, hξp, (hξ ⟨v, Submodule.mem_span_singleton_self v⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self v (p v) hH _)⟩

/-- **Hahn–Banach theorem for a composition**: if a linear functional `ζ` lies below `p ∘ A` for a
linear map `A : E → F` and a sublinear `p` with `p w ≤ C ‖w‖`, then `ζ = η ∘ A` for a continuous
linear functional `η` below `p`. -/
theorem exists_continuous_le_sublinear_comp_eq {p : F → ℝ} {C : ℝ}
    (hp_hom : ∀ c : ℝ, 0 < c → ∀ w, p (c • w) = c * p w)
    (hp_add : ∀ v w, p (v + w) ≤ p v + p w) (hp_le : ∀ w, p w ≤ C * ‖w‖) (A : E →ₗ[ℝ] F)
    (ζ : E →ₗ[ℝ] ℝ) (hζ : ∀ v, ζ v ≤ p (A v)) :
    ∃ η : StrongDual ℝ F, (∀ w, η w ≤ p w) ∧ ∀ v, η (A v) = ζ v := by
  have hp0 := sublinear_zero hp_hom
  -- `ζ` vanishes on the kernel of `A`
  have hker : LinearMap.ker A ≤ LinearMap.ker ζ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h1 := hζ v
    have h2 := hζ (-v)
    rw [hv, hp0] at h1
    rw [map_neg, map_neg, hv, neg_zero, hp0] at h2
    linarith
  -- so it defines a linear functional on the range of `A`
  let ℓ : F →ₗ.[ℝ] ℝ := ⟨LinearMap.range A,
    ((LinearMap.ker A).liftQ ζ hker).comp A.quotKerEquivRange.symm.toLinearMap⟩
  have hℓ : ∀ v, ℓ ⟨A v, LinearMap.mem_range_self A v⟩ = ζ v := fun v ↦ by
    simp [ℓ, LinearMap.quotKerEquivRange_symm_apply_image]
  have hle : ∀ w : ℓ.domain, ℓ w ≤ p w := by
    rintro ⟨_, v, rfl⟩
    exact (hℓ v).trans_le (hζ v)
  obtain ⟨η, hη, hηp⟩ := exists_continuous_extension_of_le_sublinear ℓ hp_hom hp_add hp_le hle
  exact ⟨η, hηp, fun v ↦ (hη ⟨A v, LinearMap.mem_range_self A v⟩).trans (hℓ v)⟩

/-- **Hahn–Banach theorem for a sum**: if a linear functional `ζ` lies below `p + q` for
sublinear `p` and `q` with `p v ≤ C ‖v‖` and `q v ≤ D ‖v‖`, then `ζ = ξ + η` for continuous
linear functionals `ξ ≤ p` and `η ≤ q`. -/
theorem exists_continuous_le_sublinear_add {p q : E → ℝ} {C D : ℝ}
    (hp_hom : ∀ c : ℝ, 0 < c → ∀ v, p (c • v) = c * p v)
    (hp_add : ∀ v w, p (v + w) ≤ p v + p w) (hp_le : ∀ v, p v ≤ C * ‖v‖)
    (hq_hom : ∀ c : ℝ, 0 < c → ∀ v, q (c • v) = c * q v)
    (hq_add : ∀ v w, q (v + w) ≤ q v + q w) (hq_le : ∀ v, q v ≤ D * ‖v‖) (ζ : E →ₗ[ℝ] ℝ)
    (hζ : ∀ v, ζ v ≤ p v + q v) :
    ∃ ξ η : StrongDual ℝ E, (∀ v, ξ v ≤ p v) ∧ (∀ v, η v ≤ q v) ∧ ∀ v, ξ v + η v = ζ v := by
  have hp0 := sublinear_zero hp_hom
  have hq0 := sublinear_zero hq_hom
  obtain ⟨θ, hθ, hθA⟩ := exists_continuous_le_sublinear_comp_eq
    (p := fun z : E × E ↦ p z.1 + q z.2) (C := max C 0 + max D 0)
    (fun c hc z ↦ by simp only [Prod.smul_fst, Prod.smul_snd, hp_hom c hc, hq_hom c hc, mul_add])
    (fun z w ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      linarith [hp_add z.1 w.1, hq_add z.2 w.2])
    (fun z ↦ by
      have h1 := mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg z.1)
      have h2 := mul_le_mul_of_nonneg_right (le_max_left D 0) (norm_nonneg z.2)
      have h3 := mul_le_mul_of_nonneg_left (norm_fst_le z) (le_max_right C 0)
      have h4 := mul_le_mul_of_nonneg_left (norm_snd_le z) (le_max_right D 0)
      linarith [hp_le z.1, hq_le z.2])
    (LinearMap.id.prod LinearMap.id) ζ hζ
  refine ⟨θ.comp (ContinuousLinearMap.inl ℝ E E), θ.comp (ContinuousLinearMap.inr ℝ E E),
    fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · simpa [hq0] using hθ (v, 0)
  · simpa [hp0] using hθ (0, v)
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simpa using hθA v

end Sublinear

/-! ### Clarke's generalized gradient in the dual space -/

section Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
  {ξ : StrongDual ℝ E} {K L : ℝ≥0} {U V : Set E}

/-- **Clarke's generalized gradient** `∂_C f x` of `f : E → ℝ` on a real normed space: the
continuous linear functionals `ξ` with `ξ v ≤ f°(x; v)` in every direction `v`
[Clarke, Chapter 2][Clarke], [Clarke1980, Section 2][Clarke1980] (there for locally Lipschitz `f`
on a Banach space; here `E` need not be complete). In a real inner product space it corresponds to
`clarkeSubdifferential f x` under the Riesz map (`clarkeSubdifferential_eq_preimage_toDualMap`). As
for `clarkeSubdifferential`, the set is Clarke's generalized gradient only for `f` Lipschitz near
`x`. -/
def clarkeSubdifferentialDual (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {ξ | ∀ v, ((ξ v : ℝ) : EReal) ≤ clarkeDeriv f x v}

/-- Membership in `∂_C f x`, unfolded. -/
@[simp]
theorem mem_clarkeSubdifferentialDual :
    ξ ∈ clarkeSubdifferentialDual f x ↔ ∀ v, ((ξ v : ℝ) : EReal) ≤ clarkeDeriv f x v :=
  Iff.rfl

/-- For `f` Lipschitz near `x`, membership in `∂_C f x` with the real values of `f°(x; ·)`. -/
theorem mem_clarkeSubdifferentialDual_iff (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    ξ ∈ clarkeSubdifferentialDual f x ↔ ∀ v, ξ v ≤ (clarkeDeriv f x v).toReal :=
  forall_congr' fun v ↦ by rw [← EReal.coe_le_coe_iff, coe_toReal_clarkeDeriv hU hf v]

/-- `∂_C f x` depends only on the values of `f` near `x`. -/
theorem clarkeSubdifferentialDual_congr (h : f =ᶠ[𝓝 x] g) :
    clarkeSubdifferentialDual f x = clarkeSubdifferentialDual g x := by
  ext ξ
  simp only [mem_clarkeSubdifferentialDual, clarkeDeriv_congr h]

/-- `v ↦ f°(x; v)` is positively homogeneous, as a real function. -/
private theorem toReal_clarkeDeriv_smul (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (c : ℝ)
    (hc : 0 < c) (v : E) :
    (clarkeDeriv f x (c • v)).toReal = c * (clarkeDeriv f x v).toReal := by
  rw [clarkeDeriv_smul f x v hc.le, ← coe_toReal_clarkeDeriv hU hf v, ← EReal.coe_mul,
    EReal.toReal_coe, EReal.toReal_coe]

/-- `v ↦ f°(x; v)` is subadditive, as a real function. -/
private theorem toReal_clarkeDeriv_add_le (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v w : E) :
    (clarkeDeriv f x (v + w)).toReal ≤
      (clarkeDeriv f x v).toReal + (clarkeDeriv f x w).toReal := by
  have h := clarkeDeriv_add_le_add hU hf v w
  rwa [← coe_toReal_clarkeDeriv hU hf v, ← coe_toReal_clarkeDeriv hU hf w,
    ← coe_toReal_clarkeDeriv hU hf (v + w), ← EReal.coe_add, EReal.coe_le_coe_iff] at h

/-- `f°(x; v) ≤ K ‖v‖`, as a real function. -/
private theorem toReal_clarkeDeriv_le (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) (v : E) :
    (clarkeDeriv f x v).toReal ≤ K * ‖v‖ :=
  (abs_le.1 (abs_toReal_clarkeDeriv_le hU hf v)).2

/-- Clarke's generalized gradient of a constant function is `{0}`. -/
@[simp]
theorem clarkeSubdifferentialDual_const (c : ℝ) (x : E) :
    clarkeSubdifferentialDual (fun _ ↦ c) x = {0} := by
  ext ξ
  simp only [mem_clarkeSubdifferentialDual, clarkeDeriv_const, EReal.coe_nonpos,
    mem_singleton_iff]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ le_antisymm (h v) ?_, fun h v ↦ by simp [h]⟩
  have h' := h (-v)
  rw [map_neg, neg_nonpos] at h'
  exact h'

/-- `∂_C f x` is convex, for every `f`. -/
theorem convex_clarkeSubdifferentialDual (f : E → ℝ) (x : E) :
    Convex ℝ (clarkeSubdifferentialDual f x) := by
  intro ξ hξ η hη a b ha hb hab v
  have h1 := hξ v
  have h2 := hη v
  generalize clarkeDeriv f x v = c at h1 h2 ⊢
  induction c using EReal.rec with
  | bot => exact absurd h1 (not_le.2 (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff] at h1 h2 ⊢
    have e : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- `∂_C f x` is closed in the norm topology, for every `f`. -/
theorem isClosed_clarkeSubdifferentialDual (f : E → ℝ) (x : E) :
    IsClosed (clarkeSubdifferentialDual f x) := by
  have e : clarkeSubdifferentialDual f x =
      ⋂ v, (fun ξ : StrongDual ℝ E ↦ ((ξ v : ℝ) : EReal)) ⁻¹' Iic (clarkeDeriv f x v) := by
    ext
    simp
  rw [e]
  exact isClosed_iInter fun v ↦ isClosed_Iic.preimage
    (continuous_coe_real_ereal.comp (ContinuousLinearMap.apply ℝ ℝ v).continuous)

/-- `∂_C f x` is **weak-* closed**, for every `f`. -/
theorem isClosed_toStrongDual_preimage_clarkeSubdifferentialDual (f : E → ℝ) (x : E) :
    IsClosed (WeakDual.toStrongDual ⁻¹' clarkeSubdifferentialDual f x) := by
  have e : WeakDual.toStrongDual ⁻¹' clarkeSubdifferentialDual f x =
      ⋂ v, (fun ξ : WeakDual ℝ E ↦ ((ξ v : ℝ) : EReal)) ⁻¹' Iic (clarkeDeriv f x v) := by
    ext
    simp [WeakDual.toStrongDual_apply]
  rw [e]
  exact isClosed_iInter fun v ↦ isClosed_Iic.preimage
    (continuous_coe_real_ereal.comp (WeakDual.continuous_eval continuous_id v))

/-- The elements of `∂_C f x` have norm at most the Lipschitz constant of `f` near `x`. -/
theorem norm_le_of_mem_clarkeSubdifferentialDual (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hξ : ξ ∈ clarkeSubdifferentialDual f x) : ‖ξ‖ ≤ K := by
  rw [mem_clarkeSubdifferentialDual_iff hU hf] at hξ
  refine ContinuousLinearMap.opNorm_le_bound _ K.2 fun v ↦ ?_
  have h1 := (hξ v).trans (toReal_clarkeDeriv_le hU hf v)
  have h2 := (hξ (-v)).trans (toReal_clarkeDeriv_le hU hf (-v))
  rw [map_neg, norm_neg] at h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- For `f` Lipschitz with constant `K` near `x`, `∂_C f x` lies in the closed ball of radius
`K`. -/
theorem clarkeSubdifferentialDual_subset_closedBall (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) : clarkeSubdifferentialDual f x ⊆ Metric.closedBall 0 K :=
  fun _ hξ ↦ mem_closedBall_zero_iff.2 (norm_le_of_mem_clarkeSubdifferentialDual hU hf hξ)

/-- For `f` Lipschitz near `x`, `∂_C f x` is bounded. -/
theorem isBounded_clarkeSubdifferentialDual (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    Bornology.IsBounded (clarkeSubdifferentialDual f x) :=
  Metric.isBounded_closedBall.subset (clarkeSubdifferentialDual_subset_closedBall hU hf)

/-- For `f` Lipschitz near `x`, `∂_C f x` is **weak-* compact** [Clarke, Chapter 2][Clarke]: it is
weak-* closed and lies in a closed ball, which is weak-* compact by the Banach–Alaoglu theorem. -/
theorem isCompact_toStrongDual_preimage_clarkeSubdifferentialDual (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) :
    IsCompact (WeakDual.toStrongDual ⁻¹' clarkeSubdifferentialDual f x) :=
  (WeakDual.isCompact_closedBall 0 K).of_isClosed_subset
    (isClosed_toStrongDual_preimage_clarkeSubdifferentialDual f x)
    (preimage_mono (clarkeSubdifferentialDual_subset_closedBall hU hf))

/-- **Max formula** for Clarke's generalized gradient [Clarke, Chapter 2][Clarke]: for `f` Lipschitz
near `x`, some `ξ ∈ ∂_C f x` has `ξ v = f°(x; v)`. The proof is the Hahn–Banach theorem for the
sublinear function `f°(x; ·)`. -/
theorem exists_mem_clarkeSubdifferentialDual_eq (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v : E) : ∃ ξ ∈ clarkeSubdifferentialDual f x, ((ξ v : ℝ) : EReal) = clarkeDeriv f x v := by
  obtain ⟨ξ, hξ, hξv⟩ := exists_continuous_le_sublinear_eq (toReal_clarkeDeriv_smul hU hf)
    (toReal_clarkeDeriv_add_le hU hf) (toReal_clarkeDeriv_le hU hf) v
  exact ⟨ξ, (mem_clarkeSubdifferentialDual_iff hU hf).2 hξ, by
    rw [hξv, coe_toReal_clarkeDeriv hU hf]⟩

/-- **Max formula**: for `f` Lipschitz near `x`, `f°(x; v)` is the largest value of `ξ v` over
`ξ ∈ ∂_C f x` [Clarke, Chapter 2][Clarke]. -/
theorem isGreatest_image_clarkeSubdifferentialDual (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (v : E) :
    IsGreatest ((fun ξ : StrongDual ℝ E ↦ ξ v) '' clarkeSubdifferentialDual f x)
      (clarkeDeriv f x v).toReal := by
  obtain ⟨ξ, hξ, he⟩ := exists_mem_clarkeSubdifferentialDual_eq hU hf v
  refine ⟨⟨ξ, hξ, ?_⟩, ?_⟩
  · rw [← he, EReal.toReal_coe]
  · rintro _ ⟨η, hη, rfl⟩
    exact (mem_clarkeSubdifferentialDual_iff hU hf).1 hη v

/-- `f°(x; ·)` is the support function of `∂_C f x`, for `f` Lipschitz near `x`
[Clarke, Chapter 2][Clarke]. -/
theorem clarkeDeriv_eq_iSup_clarkeSubdifferentialDual (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (v : E) :
    clarkeDeriv f x v = ⨆ ξ ∈ clarkeSubdifferentialDual f x, ((ξ v : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun ξ hξ ↦ hξ v)
  obtain ⟨ξ, hξ, he⟩ := exists_mem_clarkeSubdifferentialDual_eq hU hf v
  rw [← he]
  exact le_iSup₂ (f := fun ξ (_ : ξ ∈ clarkeSubdifferentialDual f x) ↦ ((ξ v : ℝ) : EReal)) ξ hξ

/-- For `f` Lipschitz near `x`, Clarke's generalized gradient is nonempty
[Clarke, Chapter 2][Clarke]. -/
theorem nonempty_clarkeSubdifferentialDual (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    (clarkeSubdifferentialDual f x).Nonempty :=
  let ⟨ξ, hξ, _⟩ := exists_mem_clarkeSubdifferentialDual_eq hU hf 0
  ⟨ξ, hξ⟩

/-- **Fermat's rule**: `0 ∈ ∂_C f x` at a local minimum. -/
theorem zero_mem_clarkeSubdifferentialDual_of_isLocalMin (h : IsLocalMin f x) :
    (0 : StrongDual ℝ E) ∈ clarkeSubdifferentialDual f x := fun v ↦ by
  simpa using clarkeDeriv_nonneg_of_isLocalMin h v

/-- `∂_C (-f) x = -∂_C f x`. No hypothesis on `f` is needed. -/
theorem clarkeSubdifferentialDual_neg (f : E → ℝ) (x : E) :
    clarkeSubdifferentialDual (-f) x = -clarkeSubdifferentialDual f x := by
  ext ξ
  simp only [Set.mem_neg, mem_clarkeSubdifferentialDual, clarkeDeriv_neg]
  constructor <;> intro h v <;> simpa using h (-v)

/-- **Fermat's rule**: `0 ∈ ∂_C f x` at a local maximum. -/
theorem zero_mem_clarkeSubdifferentialDual_of_isLocalMax (h : IsLocalMax f x) :
    (0 : StrongDual ℝ E) ∈ clarkeSubdifferentialDual f x := by
  have h' := zero_mem_clarkeSubdifferentialDual_of_isLocalMin (f := -f) h.neg
  rw [clarkeSubdifferentialDual_neg] at h'
  simpa using h'

/-- `∂_C (c f) x = c ∂_C f x` for `c > 0`. No hypothesis on `f` is needed. -/
theorem clarkeSubdifferentialDual_const_smul_of_pos (f : E → ℝ) (x : E) {c : ℝ} (hc : 0 < c) :
    clarkeSubdifferentialDual (c • f) x = c • clarkeSubdifferentialDual f x := by
  ext ξ
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_clarkeSubdifferentialDual,
    mem_clarkeSubdifferentialDual]
  refine forall_congr' fun v ↦ ?_
  rw [clarkeDeriv_const_smul f x v hc.le,
    ← coe_mul_le_coe_mul_iff hc (a := ((((c⁻¹ • ξ) v : ℝ)) : EReal)), ← EReal.coe_mul,
    smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc.ne']

/-- `∂_C (c f) x = c ∂_C f x` for every real `c`, for `f` Lipschitz near `x`. -/
theorem clarkeSubdifferentialDual_const_smul (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (c : ℝ) : clarkeSubdifferentialDual (c • f) x = c • clarkeSubdifferentialDual f x := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have e : c • f = -((-c) • f) := by rw [neg_smul, neg_neg]
    ext ξ
    rw [e, clarkeSubdifferentialDual_neg,
      clarkeSubdifferentialDual_const_smul_of_pos f x (neg_pos.2 hc), Set.mem_neg,
      mem_smul_set_iff_inv_smul_mem₀ (neg_ne_zero.2 hc.ne), mem_smul_set_iff_inv_smul_mem₀ hc.ne,
      inv_neg, neg_smul_neg]
  · rw [zero_smul_set (nonempty_clarkeSubdifferentialDual hU hf), zero_smul]
    exact clarkeSubdifferentialDual_const 0 x
  · exact clarkeSubdifferentialDual_const_smul_of_pos f x hc

/-- A Fréchet derivative lies in `∂_C f x` [Clarke, Chapter 2][Clarke]; no Lipschitz hypothesis is
needed. -/
theorem mem_clarkeSubdifferentialDual_of_hasFDerivAt {f' : StrongDual ℝ E}
    (hf : HasFDerivAt f f' x) : f' ∈ clarkeSubdifferentialDual f x :=
  le_clarkeDeriv_of_hasFDerivAt hf

/-- `∂_C (f + g) x = ∂_C f x + {g'}` for `g` strictly differentiable at `x`; nothing is assumed
on `f`. -/
theorem clarkeSubdifferentialDual_add_eq_of_hasStrictFDerivAt {g' : StrongDual ℝ E}
    (hg : HasStrictFDerivAt g g' x) :
    clarkeSubdifferentialDual (f + g) x = clarkeSubdifferentialDual f x + {g'} := by
  ext ξ
  rw [Set.add_singleton, Set.image_add_right, mem_preimage, mem_clarkeSubdifferentialDual,
    mem_clarkeSubdifferentialDual]
  refine forall_congr' fun v ↦ ?_
  rw [clarkeDeriv_add_of_hasStrictFDerivAt hg, add_apply, neg_apply, ← sub_eq_add_neg,
    EReal.coe_sub, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]

/-- For a strictly differentiable `f`, Clarke's generalized gradient is the derivative:
`∂_C f x = {f'}` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt {f' : StrongDual ℝ E}
    (hf : HasStrictFDerivAt f f' x) : clarkeSubdifferentialDual f x = {f'} := by
  have h := clarkeSubdifferentialDual_add_eq_of_hasStrictFDerivAt (f := fun _ ↦ 0) hf
  rwa [clarkeSubdifferentialDual_const, singleton_add_singleton, zero_add,
    show (fun _ ↦ (0 : ℝ)) + f = f from zero_add f] at h

/-- For `f` continuously differentiable near `x`, Clarke's generalized gradient is
`{fderiv ℝ f x}`. -/
theorem clarkeSubdifferentialDual_eq_singleton_of_contDiffAt (hf : ContDiffAt ℝ 1 f x) :
    clarkeSubdifferentialDual f x = {fderiv ℝ f x} :=
  clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt
    (hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)

/-- Every subgradient of convex analysis, a `ξ` with `f x + ξ (y - x) ≤ f y` for all `y`, lies in
Clarke's generalized gradient; no convexity is needed. -/
theorem setOf_forall_add_le_subset_clarkeSubdifferentialDual (f : E → ℝ) (x : E) :
    {ξ : StrongDual ℝ E | ∀ y, f x + ξ (y - x) ≤ f y} ⊆ clarkeSubdifferentialDual f x := by
  intro ξ hξ v
  refine le_trans ?_ (limsup_le_clarkeDeriv f x v)
  refine le_limsup_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h := hξ (x + t • v)
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
  rw [EReal.coe_le_coe_iff, le_div_iff₀ ht]
  linarith

/-- For a convex `f : E → ℝ` continuous at `x`, Clarke's generalized gradient is the
subdifferential of convex analysis, the `ξ` with `f x + ξ (y - x) ≤ f y` for all `y`
[Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferentialDual_eq_of_convexOn (hf : ConvexOn ℝ univ f)
    (hfc : ContinuousAt f x) :
    clarkeSubdifferentialDual f x = {ξ | ∀ y, f x + ξ (y - x) ≤ f y} := by
  refine subset_antisymm (fun ξ hξ y ↦ ?_)
    (setOf_forall_add_le_subset_clarkeSubdifferentialDual f x)
  have h := (hξ (y - x)).trans (clarkeDeriv_le_sub_of_convexOn hf hfc (y - x))
  rw [add_sub_cancel, EReal.coe_le_coe_iff] at h
  linarith

/-- **Sum rule** for Clarke's generalized gradient [Clarke, Chapter 2][Clarke]:
`∂_C (f + g) x ⊆ ∂_C f x + ∂_C g x` for `f` and `g` Lipschitz near `x`. The proof is the
Hahn–Banach theorem for `f°(x; ·) + g°(x; ·)` (`exists_continuous_le_sublinear_add`). -/
theorem clarkeSubdifferentialDual_add_subset (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U)
    (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V) :
    clarkeSubdifferentialDual (f + g) x ⊆
      clarkeSubdifferentialDual f x + clarkeSubdifferentialDual g x := by
  intro ζ hζ
  obtain ⟨ξ, η, hξ, hη, hsum⟩ := exists_continuous_le_sublinear_add
    (toReal_clarkeDeriv_smul hU hf) (toReal_clarkeDeriv_add_le hU hf) (toReal_clarkeDeriv_le hU hf)
    (toReal_clarkeDeriv_smul hV hg) (toReal_clarkeDeriv_add_le hV hg) (toReal_clarkeDeriv_le hV hg)
    ζ.toLinearMap fun v ↦ by
      have h := (hζ v).trans (clarkeDeriv_add_le hV hg v)
      rwa [← coe_toReal_clarkeDeriv hU hf v, ← coe_toReal_clarkeDeriv hV hg v, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h
  refine ⟨ξ, (mem_clarkeSubdifferentialDual_iff hU hf).2 hξ, η,
    (mem_clarkeSubdifferentialDual_iff hV hg).2 hη, ?_⟩
  ext v
  exact hsum v

/-- For regular `f` and `g` Lipschitz near `x`, `∂_C f x + ∂_C g x ⊆ ∂_C (f + g) x`. -/
theorem add_subset_clarkeSubdifferentialDual_add_of_clarkeRegularAt (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V)
    (hfr : ClarkeRegularAt f x) (hgr : ClarkeRegularAt g x) :
    clarkeSubdifferentialDual f x + clarkeSubdifferentialDual g x ⊆
      clarkeSubdifferentialDual (f + g) x := by
  rintro _ ⟨ξ, hξ, η, hη, rfl⟩ v
  rw [hfr.clarkeDeriv_add hU hf hV hg hgr, add_apply, EReal.coe_add]
  exact add_le_add (hξ v) (hη v)

/-- **Sum rule with equality** for regular functions [Clarke, Chapter 2][Clarke]:
`∂_C (f + g) x = ∂_C f x + ∂_C g x` for `f` and `g` regular and Lipschitz near `x`. -/
theorem clarkeSubdifferentialDual_add_eq_of_clarkeRegularAt (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hV : V ∈ 𝓝 x) (hg : LipschitzOnWith L g V)
    (hfr : ClarkeRegularAt f x) (hgr : ClarkeRegularAt g x) :
    clarkeSubdifferentialDual (f + g) x =
      clarkeSubdifferentialDual f x + clarkeSubdifferentialDual g x :=
  (clarkeSubdifferentialDual_add_subset hU hf hV hg).antisymm
    (add_subset_clarkeSubdifferentialDual_add_of_clarkeRegularAt hU hf hV hg hfr hgr)

/-- For a regular `f` Lipschitz near `x`, `ξ ∈ ∂_C f x` iff `ξ v ≤ f'(x; v)` for every `v`, where
`f'(x; v)` is the right derivative of `t ↦ f (x + t • v)` at `0` [Clarke, Chapter 2][Clarke]. -/
theorem ClarkeRegularAt.mem_clarkeSubdifferentialDual_iff (hU : U ∈ 𝓝 x)
    (hf : LipschitzOnWith K f U) (hr : ClarkeRegularAt f x) :
    ξ ∈ clarkeSubdifferentialDual f x ↔
      ∀ v, ξ v ≤ derivWithin (fun t : ℝ ↦ f (x + t • v)) (Ici 0) 0 := by
  rw [ConvexAnalysis.mem_clarkeSubdifferentialDual_iff hU hf]
  exact forall_congr' fun v ↦ by rw [hr.derivWithin_eq hU hf v]

section Sum

variable {ι : Type*} {s : Finset ι} {F : ι → E → ℝ}

/-- **Sum rule** for finitely many functions Lipschitz near `x`:
`∂_C (∑ i, F i) x ⊆ ∑ i, ∂_C (F i) x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferentialDual_sum_subset
    (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U) :
    clarkeSubdifferentialDual (∑ i ∈ s, F i) x ⊆ ∑ i ∈ s, clarkeSubdifferentialDual (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Pi.zero_def, clarkeSubdifferentialDual_const,
      Set.singleton_zero]
  | insert a s ha ih =>
    have hF' : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨K, U, hU, hK⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨L, V, hV, hL⟩ := exists_lipschitzOnWith_sum hF'
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (clarkeSubdifferentialDual_add_subset hU hK hV hL).trans (add_subset_add_left (ih hF'))

/-- For finitely many regular functions Lipschitz near `x`,
`∑ i, ∂_C (F i) x ⊆ ∂_C (∑ i, F i) x`. -/
theorem sum_subset_clarkeSubdifferentialDual_sum_of_clarkeRegularAt
    (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U)
    (hr : ∀ i ∈ s, ClarkeRegularAt (F i) x) :
    ∑ i ∈ s, clarkeSubdifferentialDual (F i) x ⊆ clarkeSubdifferentialDual (∑ i ∈ s, F i) x := by
  intro ξ hξ v
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum _ _ _).1 hξ
  rw [clarkeDeriv_sum_of_clarkeRegularAt hF hr v, sum_apply,
    ← Real.coe_toERealAddHom, map_sum]
  exact Finset.sum_le_sum fun i hi ↦ hg hi v

/-- **Sum rule with equality** for finitely many regular functions Lipschitz near `x`:
`∂_C (∑ i, F i) x = ∑ i, ∂_C (F i) x` [Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferentialDual_sum_eq_of_clarkeRegularAt
    (hF : ∀ i ∈ s, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F i) U)
    (hr : ∀ i ∈ s, ClarkeRegularAt (F i) x) :
    clarkeSubdifferentialDual (∑ i ∈ s, F i) x = ∑ i ∈ s, clarkeSubdifferentialDual (F i) x :=
  (clarkeSubdifferentialDual_sum_subset hF).antisymm
    (sum_subset_clarkeSubdifferentialDual_sum_of_clarkeRegularAt hF hr)

end Sum

section Max

variable {ι : Type*} [Finite ι] [Nonempty ι] {F : ι → E → ℝ}

/-- For finitely many `F i` continuous at `x` whose active members (those with
`F i x = ⨆ j, F j x`) are regular, the Clarke gradient of an active `F i` lies in that of
`⨆ j, F j`. -/
theorem clarkeSubdifferentialDual_subset_clarkeSubdifferentialDual_iSup
    (hc : ∀ i, ContinuousAt (F i) x)
    (hr : ∀ i, F i x = ⨆ j, F j x → ClarkeRegularAt (F i) x) {i : ι} (hi : F i x = ⨆ j, F j x) :
    clarkeSubdifferentialDual (F i) x ⊆ clarkeSubdifferentialDual (fun y ↦ ⨆ j, F j y) x := by
  intro ξ hξ v
  rw [clarkeDeriv_iSup hc hr v]
  exact (hξ v).trans (le_iSup₂ (f := fun i (_ : F i x = ⨆ j, F j x) ↦ clarkeDeriv (F i) x v) i hi)

/-- One half of the **max rule with equality** [Clarke, Chapter 2][Clarke]: for finitely many `F i`
continuous at `x` whose active members are regular, the convex hull of the `∂_C (F i) x` over the
active indices lies in `∂_C (⨆ i, F i) x`. The other inclusion is proved in Hilbert space
(`ConvexAnalysis.clarkeSubdifferential_iSup_subset`). -/
theorem convexHull_subset_clarkeSubdifferentialDual_iSup (hc : ∀ i, ContinuousAt (F i) x)
    (hr : ∀ i, F i x = ⨆ j, F j x → ClarkeRegularAt (F i) x) :
    convexHull ℝ (⋃ (i) (_ : F i x = ⨆ j, F j x), clarkeSubdifferentialDual (F i) x) ⊆
      clarkeSubdifferentialDual (fun y ↦ ⨆ i, F i y) x :=
  convexHull_min (iUnion₂_subset fun _ hi ↦
    clarkeSubdifferentialDual_subset_clarkeSubdifferentialDual_iSup hc hr hi)
    (convex_clarkeSubdifferentialDual _ x)

end Max

/-- **Lebourg's mean value theorem** ([Lebourg][Lebourg1975]; [Clarke, Chapter 2][Clarke]): if `f`
is Lipschitz near every point of the segment `[x, y]`, then `f y - f x = ξ (y - x)` for some
`ξ ∈ ∂_C f z` at a point `z` of the open segment. -/
theorem exists_mem_clarkeSubdifferentialDual_sub_eq {x y : E}
    (hf : ∀ z ∈ segment ℝ x y, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z, LipschitzOnWith K f U) :
    ∃ z ∈ openSegment ℝ x y, ∃ ξ ∈ clarkeSubdifferentialDual f z, f y - f x = ξ (y - x) := by
  obtain ⟨z, hzmem, hle₁, hle₂⟩ := exists_mem_openSegment_le_clarkeDeriv hf
  obtain ⟨K, U, hU, hL⟩ := hf z (openSegment_subset_segment ℝ x y hzmem)
  -- the values of `ξ (y - x)` on `∂_C f z` form an interval that contains `f y - f x`
  obtain ⟨ξ₁, hξ₁, he₁⟩ := exists_mem_clarkeSubdifferentialDual_eq hU hL (y - x)
  obtain ⟨ξ₂, hξ₂, he₂⟩ := exists_mem_clarkeSubdifferentialDual_eq hU hL (x - y)
  have hb₁ : f y - f x ≤ ξ₁ (y - x) := by
    rwa [← he₁, EReal.coe_le_coe_iff] at hle₁
  have hb₂ : ξ₂ (y - x) ≤ f y - f x := by
    rw [← he₂, EReal.coe_le_coe_iff, ← neg_sub y x, map_neg] at hle₂
    linarith
  set A := (ContinuousLinearMap.apply ℝ ℝ (y - x)).toLinearMap
  have hconv := ((convex_clarkeSubdifferentialDual f z).linear_image A).ordConnected
  obtain ⟨ξ, hξ, hξe⟩ : f y - f x ∈ A '' clarkeSubdifferentialDual f z :=
    hconv.out ⟨ξ₂, hξ₂, rfl⟩ ⟨ξ₁, hξ₁, rfl⟩ ⟨hb₂, hb₁⟩
  exact ⟨z, hzmem, ξ, hξ, hξe.symm⟩

/-- **Closed graph** of `∂_C f`, for every `f`, along weak-* convergent `ξᵢ`
[Clarke, Chapter 2][Clarke]. -/
theorem mem_clarkeSubdifferentialDual_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {xs : ι → E} {ξs : ι → StrongDual ℝ E} (hx : Tendsto xs l (𝓝 x))
    (hξ : ∀ v, Tendsto (fun i ↦ ξs i v) l (𝓝 (ξ v)))
    (hmem : ∀ᶠ i in l, ξs i ∈ clarkeSubdifferentialDual f (xs i)) :
    ξ ∈ clarkeSubdifferentialDual f x := by
  intro v
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have h1 : ∀ᶠ i in l, clarkeDeriv f (xs i) v < c :=
    hx.eventually (upperSemicontinuous_clarkeDeriv f v x c hc)
  have h2 : Tendsto (fun i ↦ ((ξs i v : ℝ) : EReal)) l (𝓝 ((ξ v : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (hξ v)
  refine le_of_tendsto h2 ?_
  filter_upwards [h1, hmem] with i hi hmi
  exact ((hmi v).trans_lt hi).le

/-- The graph of `∂_C f` is closed in `E × E*`, with the norm topology on `E` and the weak-*
topology on `E*`, for every `f` [Clarke, Chapter 2][Clarke]. -/
theorem isClosed_graph_clarkeSubdifferentialDual (f : E → ℝ) :
    IsClosed {p : E × WeakDual ℝ E |
      WeakDual.toStrongDual p.2 ∈ clarkeSubdifferentialDual f p.1} := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  rw [mem_closure_iff_clusterPt] at hp
  have := hp.neBot
  set S := {p : E × WeakDual ℝ E | WeakDual.toStrongDual p.2 ∈ clarkeSubdifferentialDual f p.1}
  refine mem_clarkeSubdifferentialDual_of_tendsto (l := 𝓝 p ⊓ 𝓟 S) (xs := Prod.fst)
    (ξs := fun q ↦ WeakDual.toStrongDual q.2)
    ((continuous_fst.tendsto p).mono_left inf_le_left) (fun v ↦ ?_)
    (eventually_inf_principal.2 (Eventually.of_forall fun q hq ↦ hq))
  have hc : Continuous fun q : E × WeakDual ℝ E ↦ q.2 v :=
    WeakDual.continuous_eval continuous_snd v
  exact (hc.tendsto p).mono_left inf_le_left

end Dual

/-! ### Chain rule -/

section ChainRule

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : F → ℝ} {G : E → F} {G' : E →L[ℝ] F} {x : E} {U : Set F} {L : ℝ≥0}

/-- **Chain rule** [Clarke, Chapter 2][Clarke]: `∂_C (f ∘ G) x ⊆ {η ∘ G' | η ∈ ∂_C f (G x)}` for `G`
strictly differentiable at `x` and `f` Lipschitz near `G x`. -/
theorem clarkeSubdifferentialDual_comp_subset_of_hasStrictFDerivAt
    (hG : HasStrictFDerivAt G G' x) (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) :
    clarkeSubdifferentialDual (f ∘ G) x ⊆
      (fun η : StrongDual ℝ F ↦ η.comp G') '' clarkeSubdifferentialDual f (G x) := by
  intro ζ hζ
  obtain ⟨η, hη, hηG⟩ := exists_continuous_le_sublinear_comp_eq (toReal_clarkeDeriv_smul hU hf)
    (toReal_clarkeDeriv_add_le hU hf) (toReal_clarkeDeriv_le hU hf) G'.toLinearMap
    ζ.toLinearMap fun v ↦ by
      have h := (hζ v).trans (clarkeDeriv_comp_le_of_hasStrictFDerivAt hG hU hf v)
      rwa [← coe_toReal_clarkeDeriv hU hf (G' v), EReal.coe_le_coe_iff] at h
  refine ⟨η, (mem_clarkeSubdifferentialDual_iff hU hf).2 hη, ?_⟩
  ext v
  exact hηG v

/-- **Chain rule** with a bounded linear inner map:
`∂_C (f ∘ A) x ⊆ {η ∘ A | η ∈ ∂_C f (A x)}` for `f` Lipschitz near `A x`
[Clarke, Chapter 2][Clarke]. -/
theorem clarkeSubdifferentialDual_comp_continuousLinearMap_subset (A : E →L[ℝ] F)
    (hU : U ∈ 𝓝 (A x)) (hf : LipschitzOnWith L f U) :
    clarkeSubdifferentialDual (f ∘ A) x ⊆
      (fun η : StrongDual ℝ F ↦ η.comp A) '' clarkeSubdifferentialDual f (A x) :=
  clarkeSubdifferentialDual_comp_subset_of_hasStrictFDerivAt A.hasStrictFDerivAt hU hf

/-- If `f°(G x; G' v) ≤ (f ∘ G)°(x; v)` in every direction `v`, then
`{η ∘ G' | η ∈ ∂_C f (G x)} ⊆ ∂_C (f ∘ G) x`; with the chain rule this gives equality. -/
theorem image_comp_subset_clarkeSubdifferentialDual_comp
    (h : ∀ v, clarkeDeriv f (G x) (G' v) ≤ clarkeDeriv (f ∘ G) x v) :
    (fun η : StrongDual ℝ F ↦ η.comp G') '' clarkeSubdifferentialDual f (G x) ⊆
      clarkeSubdifferentialDual (f ∘ G) x := by
  rintro _ ⟨η, hη, rfl⟩ v
  exact (hη (G' v)).trans (h v)

/-- **Chain rule with equality under regularity** [Clarke, Chapter 2][Clarke]:
`∂_C (f ∘ G) x = {η ∘ G' | η ∈ ∂_C f (G x)}` for `G` strictly differentiable at `x` and `f`
Lipschitz near `G x` and regular at `G x`. -/
theorem clarkeSubdifferentialDual_comp_eq_of_clarkeRegularAt (hG : HasStrictFDerivAt G G' x)
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) (hr : ClarkeRegularAt f (G x)) :
    clarkeSubdifferentialDual (f ∘ G) x =
      (fun η : StrongDual ℝ F ↦ η.comp G') '' clarkeSubdifferentialDual f (G x) :=
  (clarkeSubdifferentialDual_comp_subset_of_hasStrictFDerivAt hG hU hf).antisymm
    (image_comp_subset_clarkeSubdifferentialDual_comp fun v ↦
      (hr.clarkeDeriv_comp hG hU hf v).ge)

/-- **Chain rule with equality** if `-f` is regular at `G x` [Clarke, Chapter 2][Clarke]:
`∂_C (f ∘ G) x = {η ∘ G' | η ∈ ∂_C f (G x)}` for `G` strictly differentiable at `x` and `f`
Lipschitz near `G x`. -/
theorem clarkeSubdifferentialDual_comp_eq_of_clarkeRegularAt_neg (hG : HasStrictFDerivAt G G' x)
    (hU : U ∈ 𝓝 (G x)) (hf : LipschitzOnWith L f U) (hr : ClarkeRegularAt (-f) (G x)) :
    clarkeSubdifferentialDual (f ∘ G) x =
      (fun η : StrongDual ℝ F ↦ η.comp G') '' clarkeSubdifferentialDual f (G x) :=
  (clarkeSubdifferentialDual_comp_subset_of_hasStrictFDerivAt hG hU hf).antisymm
    (image_comp_subset_clarkeSubdifferentialDual_comp fun v ↦
      (clarkeDeriv_comp_eq_of_clarkeRegularAt_neg hr hG hU hf v).ge)

/-- **Chain rule for a convex outer function** [Clarke, Chapter 2][Clarke]: for `G` strictly
differentiable at `x` and `f` convex and continuous at `G x`,
`∂_C (f ∘ G) x = {η ∘ G' | η ∈ ∂ f (G x)}`, with the subdifferential of convex analysis, the `η`
with `f (G x) + η (y - G x) ≤ f y` for all `y`, on the right. -/
theorem clarkeSubdifferentialDual_comp_eq_of_convexOn (hG : HasStrictFDerivAt G G' x)
    (hf : ConvexOn ℝ univ f) (hfc : ContinuousAt f (G x)) :
    clarkeSubdifferentialDual (f ∘ G) x =
      (fun η : StrongDual ℝ F ↦ η.comp G') '' {η | ∀ y, f (G x) + η (y - G x) ≤ f y} := by
  have htfae := (hf.continuousOn_tfae isOpen_univ univ_nonempty).out 3 1
  have hloc : LocallyLipschitzOn univ f := htfae.1 ⟨G x, mem_univ _, hfc⟩
  obtain ⟨K, V, hV, hK⟩ := hloc (mem_univ (G x))
  rw [nhdsWithin_univ] at hV
  rw [clarkeSubdifferentialDual_comp_eq_of_clarkeRegularAt hG hV hK
    (clarkeRegularAt_of_convexOn hf hfc), clarkeSubdifferentialDual_eq_of_convexOn hf hfc]

/-- **Chain rule with equality** for a surjective derivative between Banach spaces
[Clarke, Chapter 2][Clarke]: `∂_C (f ∘ G) x = {η ∘ G' | η ∈ ∂_C f (G x)}` for `G` strictly
differentiable at `x` with `G'` surjective and `f` Lipschitz near `G x`. -/
theorem clarkeSubdifferentialDual_comp_eq_of_surjective [CompleteSpace E] [CompleteSpace F]
    (hG : HasStrictFDerivAt G G' x) (hG' : Surjective G') (hU : U ∈ 𝓝 (G x))
    (hf : LipschitzOnWith L f U) :
    clarkeSubdifferentialDual (f ∘ G) x =
      (fun η : StrongDual ℝ F ↦ η.comp G') '' clarkeSubdifferentialDual f (G x) :=
  (clarkeSubdifferentialDual_comp_subset_of_hasStrictFDerivAt hG hU hf).antisymm
    (image_comp_subset_clarkeSubdifferentialDual_comp fun v ↦
      (clarkeDeriv_comp_eq_of_surjective hG hG' hU hf v).ge)

end ChainRule

end ConvexAnalysis
