/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Prox

/-!
# Monotone operators

Monotone and maximal monotone set-valued operators `T : H → Set H` on a real inner product space,
their resolvents `(id + T)⁻¹`, and the maximal monotonicity of the subdifferential of a proper
lower semicontinuous convex function on a Hilbert space.

## Main definitions

* `ConvexAnalysis.IsMonotoneOp T`: a set-valued operator `T : H → Set H` is monotone,
  `⟪x - y, u - v⟫ ≥ 0` for `u ∈ T x`, `v ∈ T y`.
* `ConvexAnalysis.IsMaximalMonotone T`: `T` is monotone and every point `(x, u)` that is
  monotonically related to the graph of `T` lies on it.
* `ConvexAnalysis.resolvent T x = {p | x - p ∈ T p}`, the resolvent `(id + T)⁻¹`. It is
  `protected`, since Mathlib has a root `resolvent` in spectral theory.
* `ConvexAnalysis.resolventMap T x`: the resolvent `J_T x` as a function, the point `p` with
  `x - p ∈ T p` if there is one, and `x` otherwise (`ConvexAnalysis.IsMonotoneOp.resolventMap_eq`).

## Main statements

* `ConvexAnalysis.IsMonotoneOp.norm_sub_sq_le_inner`: the resolvent of a monotone operator is firmly
  nonexpansive, in particular single valued (`ConvexAnalysis.IsMonotoneOp.resolvent_subsingleton`)
  and nonexpansive.
* `ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_of_surjective`: the easy direction of **Minty's
  theorem**: a monotone `T` with `id + T` surjective is maximal monotone.
* `ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_of_continuous`: a continuous monotone
  single-valued operator `x ↦ {B x}` is maximal monotone.
* `ConvexAnalysis.ConvexFun.isMaximalMonotone_subdifferential`: **Rockafellar's theorem** for
  Hilbert spaces ([BC, Theorem 20.25][BC], which attributes it to Moreau): the subdifferential of a
  proper lower semicontinuous convex function is maximal monotone. The surjectivity of `id + ∂f` is
  the existence of proximal points.
* `ConvexAnalysis.ConvexFun.resolvent_subdifferential`: the resolvent of `∂f` is `prox f`; more
  generally `J_{γ ∂f} = prox (γ f)`
  (`ConvexAnalysis.ConvexFun.resolvent_const_smul_subdifferential`), also as functions
  (`ConvexAnalysis.ConvexFun.resolventMap_subdifferential`,
  `ConvexAnalysis.ConvexFun.resolventMap_const_smul_subdifferential`). The scaled resolvent
  `J_{γ T}` is `ConvexAnalysis.resolvent (fun x ↦ γ • T x)`, monotone for `γ ≥ 0` by
  `ConvexAnalysis.IsMonotoneOp.const_smul`; for `γ > 0`, `γ T` is maximal monotone iff `T` is
  (`ConvexAnalysis.isMaximalMonotone_const_smul_iff`).
* `ConvexAnalysis.isMaximalMonotone_iff_maximal`: `ConvexAnalysis.IsMaximalMonotone` is Mathlib's
  `Maximal` for `ConvexAnalysis.IsMonotoneOp`. A maximal monotone operator has closed convex values
  (`ConvexAnalysis.IsMaximalMonotone.isClosed_apply`,
  `ConvexAnalysis.IsMaximalMonotone.convex_apply`) and a closed graph
  (`ConvexAnalysis.IsMaximalMonotone.isClosed_graph`); its inverse is maximal monotone, and its
  set of zeros is closed and convex (`ConvexAnalysis.IsMaximalMonotone.isClosed_setOf_zero_mem`,
  `ConvexAnalysis.IsMaximalMonotone.convex_setOf_zero_mem`, [BC, Proposition 23.39][BC]).
* `ConvexAnalysis.isMaximalMonotone_normalCone`: the normal cone operator of a nonempty closed
  convex set is maximal monotone ([BC, Example 20.26][BC]); its domain is the set
  (`ConvexAnalysis.setOf_normalCone_nonempty`).

The hard direction of Minty's theorem (a maximal monotone operator has `id + T` surjective) is in
`Minty.lean`, with the properties of `resolventMap` for maximal monotone operators.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 20, 21 and 23.
* [R. T. Rockafellar, *On the maximal monotonicity of subdifferential mappings*][Rockafellar1970],
  Pacific J. Math. 33 (1970), 209–216.

## Tags

monotone operator, maximal monotone operator, resolvent, firmly nonexpansive map, Minty's
theorem, subdifferential
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → Set H}
  {f : H → EReal} {x y p q : H}

/-- A set-valued operator `T : H → Set H` is **monotone** if `⟪x - y, u - v⟫ ≥ 0` whenever
`u ∈ T x` and `v ∈ T y` [BC, Definition 20.1][BC]. -/
def IsMonotoneOp (T : H → Set H) : Prop :=
  ∀ ⦃x y u v⦄, u ∈ T x → v ∈ T y → 0 ≤ ⟪x - y, u - v⟫_ℝ

/-- A monotone operator is **maximal monotone** if every point `(x, u)` that is monotonically
related to its graph lies on the graph [BC, Definition 20.20][BC]. -/
def IsMaximalMonotone (T : H → Set H) : Prop :=
  IsMonotoneOp T ∧ ∀ x u, (∀ y v, v ∈ T y → 0 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ T x

/-- The **resolvent** `(id + T)⁻¹` of `T`: the points `p` with `x - p ∈ T p`
[BC, Definition 23.1][BC]. -/
protected def resolvent (T : H → Set H) (x : H) : Set H :=
  {p | x - p ∈ T p}

omit [InnerProductSpace ℝ H] in
/-- Membership in the resolvent: `p ∈ J_T x` iff `x - p ∈ T p`. -/
@[simp]
theorem mem_resolvent : p ∈ ConvexAnalysis.resolvent T x ↔ x - p ∈ T p :=
  Iff.rfl

/-- The subdifferential of any function is monotone [BC, Example 20.3][BC]. -/
theorem isMonotoneOp_subdifferential (f : H → EReal) : IsMonotoneOp (subdifferential f) :=
  fun _ _ _ _ hu hv ↦ inner_sub_sub_nonneg_of_mem_subdifferential hu hv

/-- `IsMaximalMonotone` is Mathlib's `Maximal` for `IsMonotoneOp`, in the pointwise order on
`H → Set H`, that is, inclusion of graphs. -/
theorem isMaximalMonotone_iff_maximal : IsMaximalMonotone T ↔ Maximal IsMonotoneOp T := by
  constructor
  · rintro ⟨hT, hmax⟩
    exact ⟨hT, fun S hS hTS x u hu ↦ hmax x u fun y v hv ↦ hS hu (hTS y hv)⟩
  · rintro ⟨hT, hmax⟩
    refine ⟨hT, fun x u hrel ↦ ?_⟩
    classical
    -- extend `T` by the point `(x, u)`
    let S : H → Set H := fun z ↦ if z = x then insert u (T x) else T z
    have hTS : T ≤ S := fun z ↦ by
      by_cases h : z = x
      · subst h; simp [S]
      · simp [S, h]
    have hmemS : ∀ {z w}, w ∈ S z ↔ (z = x ∧ w = u) ∨ w ∈ T z := by
      intro z w
      by_cases h : z = x
      · subst h; simp [S]
      · simp [S, h]
    have hS : IsMonotoneOp S := by
      intro a b w v hw hv
      rcases hmemS.1 hw with ⟨ha, hw'⟩ | hw <;> rcases hmemS.1 hv with ⟨hb, hv'⟩ | hv
      · simp [ha, hb, hw', hv']
      · rw [ha, hw']; exact hrel _ _ hv
      · have := hrel _ _ hw
        rw [hb, hv', ← neg_sub x a, ← neg_sub u w, inner_neg_neg]
        exact this
      · exact hT hw hv
    exact hmax hS hTS x (hmemS.2 (Or.inl ⟨rfl, rfl⟩))

/-- The values of a maximal monotone operator are intersections of half-spaces
(from the proof of [BC, Proposition 20.36][BC]). -/
theorem IsMaximalMonotone.apply_eq_iInter (hT : IsMaximalMonotone T) (x : H) :
    T x = ⋂ y, ⋂ v ∈ T y, {u | 0 ≤ ⟪x - y, u - v⟫_ℝ} := by
  ext u
  simp only [mem_iInter, mem_ofPred_eq]
  exact ⟨fun hu y v hv ↦ hT.1 hu hv, hT.2 x u⟩

/-- A maximal monotone operator has closed values [BC, Proposition 20.36][BC]. -/
theorem IsMaximalMonotone.isClosed_apply (hT : IsMaximalMonotone T) (x : H) :
    IsClosed (T x) := by
  rw [hT.apply_eq_iInter]
  refine isClosed_iInter fun y ↦ isClosed_biInter fun v _ ↦ ?_
  exact isClosed_le continuous_const (by fun_prop)

/-- A maximal monotone operator has convex values [BC, Proposition 20.36][BC]. -/
theorem IsMaximalMonotone.convex_apply (hT : IsMaximalMonotone T) (x : H) :
    Convex ℝ (T x) := by
  rw [hT.apply_eq_iInter]
  refine convex_iInter fun y ↦ convex_iInter₂ fun v _ ↦ ?_
  have : {u : H | 0 ≤ ⟪x - y, u - v⟫_ℝ} =
      (innerSL ℝ (x - y)).toLinearMap ⁻¹' Ici ⟪x - y, v⟫_ℝ := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, mem_Ici, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, inner_sub_right, sub_nonneg]
  rw [this]
  exact (convex_Ici _).linear_preimage _

/-- The graph of a maximal monotone operator is closed [BC, Proposition 20.38][BC]. -/
theorem IsMaximalMonotone.isClosed_graph (hT : IsMaximalMonotone T) :
    IsClosed {z : H × H | z.2 ∈ T z.1} := by
  have : {z : H × H | z.2 ∈ T z.1} =
      ⋂ y, ⋂ v ∈ T y, {z : H × H | 0 ≤ ⟪z.1 - y, z.2 - v⟫_ℝ} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun hz y v hv ↦ hT.1 hz hv, hT.2 z.1 z.2⟩
  rw [this]
  exact isClosed_iInter fun y ↦ isClosed_biInter fun v _ ↦
    isClosed_le continuous_const (by fun_prop)

/-- The inverse `T⁻¹ u = {x | u ∈ T x}` of a monotone operator is monotone. -/
theorem IsMonotoneOp.inv (hT : IsMonotoneOp T) : IsMonotoneOp fun u ↦ {x | u ∈ T x} :=
  fun _ _ _ _ hu hv ↦ by rw [real_inner_comm]; exact hT hu hv

/-- The inverse of a maximal monotone operator is maximal monotone. -/
theorem IsMaximalMonotone.inv (hT : IsMaximalMonotone T) :
    IsMaximalMonotone fun u ↦ {x | u ∈ T x} :=
  ⟨hT.1.inv, fun u x h ↦ hT.2 x u fun y v hv ↦ by rw [real_inner_comm]; exact h v y hv⟩

/-- The set of zeros of a maximal monotone operator is closed [BC, Proposition 23.39][BC]. -/
theorem IsMaximalMonotone.isClosed_setOf_zero_mem (hT : IsMaximalMonotone T) :
    IsClosed {x | 0 ∈ T x} :=
  hT.inv.isClosed_apply 0

/-- The set of zeros of a maximal monotone operator is convex [BC, Proposition 23.39][BC]. -/
theorem IsMaximalMonotone.convex_setOf_zero_mem (hT : IsMaximalMonotone T) :
    Convex ℝ {x | 0 ∈ T x} :=
  hT.inv.convex_apply 0

/-- A nonnegative multiple of a monotone operator is monotone. -/
theorem IsMonotoneOp.const_smul (hT : IsMonotoneOp T) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsMonotoneOp fun x ↦ γ • T x := by
  rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  rw [← smul_sub, real_inner_smul_right]
  exact mul_nonneg hγ (hT hu hv)

/-- A positive multiple of a maximal monotone operator is maximal monotone
[BC, Proposition 20.22][BC]. -/
theorem IsMaximalMonotone.const_smul (hT : IsMaximalMonotone T) {γ : ℝ} (hγ : 0 < γ) :
    IsMaximalMonotone fun x ↦ γ • T x := by
  refine ⟨hT.1.const_smul hγ.le, fun x u hrel ↦ ?_⟩
  have hu : γ⁻¹ • u ∈ T x := hT.2 x _ fun y v hv ↦ by
    have h := hrel y (γ • v) (smul_mem_smul_set hv)
    rw [show γ⁻¹ • u - v = γ⁻¹ • (u - γ • v) by
      rw [smul_sub, inv_smul_smul₀ hγ.ne'], real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.2 hγ.le) h
  simpa only [smul_inv_smul₀ hγ.ne'] using smul_mem_smul_set (a := γ) hu

/-- For `γ > 0`, `γ T` is maximal monotone iff `T` is. -/
theorem isMaximalMonotone_const_smul_iff {γ : ℝ} (hγ : 0 < γ) :
    IsMaximalMonotone (fun x ↦ γ • T x) ↔ IsMaximalMonotone T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_smul hγ⟩
  simpa only [inv_smul_smul₀ hγ.ne'] using h.const_smul (inv_pos.2 hγ)

/-- The pointwise (Minkowski) sum of monotone operators is monotone. -/
theorem IsMonotoneOp.add {S : H → Set H} (hT : IsMonotoneOp T) (hS : IsMonotoneOp S) :
    IsMonotoneOp fun x ↦ T x + S x := by
  rintro x y _ _ ⟨u, hu, u', hu', rfl⟩ ⟨v, hv, v', hv', rfl⟩
  rw [show u + u' - (v + v') = (u - v) + (u' - v') by abel, inner_add_right]
  exact add_nonneg (hT hu hv) (hS hu' hv')

omit [InnerProductSpace ℝ H] in
/-- The zeros of `T` are the fixed points of its resolvent. -/
theorem mem_resolvent_self_iff : x ∈ ConvexAnalysis.resolvent T x ↔ 0 ∈ T x := by
  simp

/-- The resolvent of `∂f` is contained in `{prox f x}` for every `f`; equality is
`ConvexFun.resolvent_subdifferential`. -/
theorem resolvent_subdifferential_subset (f : H → EReal) (x : H) :
    ConvexAnalysis.resolvent (subdifferential f) x ⊆ {prox f x} :=
  fun _ hp ↦ (HasSubgradientAt.prox_eq hp).symm

/-- The resolvent of a monotone operator is **firmly nonexpansive** [BC, Proposition 23.10][BC]:
`‖p - q‖² ≤ ⟪p - q, x - y⟫` for `p ∈ J_T x` and `q ∈ J_T y`. -/
theorem IsMonotoneOp.norm_sub_sq_le_inner (hT : IsMonotoneOp T)
    (hp : p ∈ ConvexAnalysis.resolvent T x) (hq : q ∈ ConvexAnalysis.resolvent T y) :
    ‖p - q‖ ^ 2 ≤ ⟪p - q, x - y⟫_ℝ := by
  have h := hT hp hq
  rw [show x - p - (y - q) = (x - y) - (p - q) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq] at h
  linarith

/-- The resolvent of a monotone operator is nonexpansive. -/
theorem IsMonotoneOp.norm_sub_le (hT : IsMonotoneOp T) (hp : p ∈ ConvexAnalysis.resolvent T x)
    (hq : q ∈ ConvexAnalysis.resolvent T y) : ‖p - q‖ ≤ ‖x - y‖ :=
  norm_le_norm_of_norm_sq_le_inner (hT.norm_sub_sq_le_inner hp hq)

/-- The resolvent of a monotone operator has at most one value at each point. -/
theorem IsMonotoneOp.resolvent_subsingleton (hT : IsMonotoneOp T) (x : H) :
    (ConvexAnalysis.resolvent T x).Subsingleton := fun p hp q hq ↦ by
  have h := hT.norm_sub_le hp hq
  rw [sub_self, norm_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- The resolvent `J_T = (id + T)⁻¹` as a function: the point `p` with `x - p ∈ T p` if there is
one, and `x` otherwise. Such a point is unique for monotone `T`
(`IsMonotoneOp.resolvent_subsingleton`) and exists for maximal monotone `T` on a Hilbert space
(Minty's theorem, `IsMaximalMonotone.resolvent_nonempty`). The set-valued resolvent is
`ConvexAnalysis.resolvent T x`. -/
noncomputable def resolventMap (T : H → Set H) (x : H) : H :=
  open Classical in if h : (ConvexAnalysis.resolvent T x).Nonempty then h.choose else x

omit [InnerProductSpace ℝ H] in
/-- If the resolvent of `T` at `x` is nonempty, `resolventMap T x` lies in it. -/
theorem resolventMap_mem_resolvent (h : (ConvexAnalysis.resolvent T x).Nonempty) :
    resolventMap T x ∈ ConvexAnalysis.resolvent T x := by
  rw [resolventMap, dite_eq_left h]
  exact h.choose_spec

/-- For a monotone `T`, `resolventMap T x = p` whenever `x - p ∈ T p`. -/
theorem IsMonotoneOp.resolventMap_eq (hT : IsMonotoneOp T) (hp : x - p ∈ T p) :
    resolventMap T x = p :=
  hT.resolvent_subsingleton x (resolventMap_mem_resolvent ⟨p, hp⟩) hp

/-- The easy direction of **Minty's theorem** [BC, Theorem 21.1][BC]: a monotone operator `T` such
that `id + T` is surjective (every resolvent value exists) is maximal monotone. -/
theorem IsMonotoneOp.isMaximalMonotone_of_surjective (hT : IsMonotoneOp T)
    (hsurj : ∀ z, (ConvexAnalysis.resolvent T z).Nonempty) : IsMaximalMonotone T := by
  refine ⟨hT, fun x u hrel ↦ ?_⟩
  obtain ⟨p, hp⟩ := hsurj (x + u)
  have h := hrel p (x + u - p) hp
  rw [show u - (x + u - p) = -(x - p) by abel, inner_neg_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at h
  have hpx : p = x := (sub_eq_zero.1 (norm_eq_zero.1 ((sq_nonpos_iff _).1 h))).symm
  rw [mem_resolvent, hpx, add_sub_cancel_left] at hp
  exact hp

/-- A single-valued operator `x ↦ {B x}` is monotone iff `⟪x - y, B x - B y⟫ ≥ 0` for all `x`,
`y`. -/
theorem isMonotoneOp_singleton_iff {B : H → H} :
    IsMonotoneOp (fun x ↦ {B x}) ↔ ∀ x y, 0 ≤ ⟪x - y, B x - B y⟫_ℝ :=
  ⟨fun h x y ↦ @h x y (B x) (B y) rfl rfl, fun h x y _ _ hu hv ↦ by
    rw [mem_singleton_iff] at hu hv
    rw [hu, hv]
    exact h x y⟩

/-- A continuous monotone single-valued operator `x ↦ {B x}` is maximal monotone
[BC, Corollary 20.28][BC]. Continuity along the segments `t ↦ B (x - t • w)` at `t = 0` is all the
proof uses. -/
theorem IsMonotoneOp.isMaximalMonotone_of_continuous {B : H → H}
    (hB : IsMonotoneOp fun x ↦ {B x}) (hc : Continuous B) : IsMaximalMonotone fun x ↦ {B x} := by
  refine ⟨hB, fun x u hrel ↦ ?_⟩
  set w := B x - u
  -- `⟪w, u - B (x - t • w)⟫ ≥ 0` for `t > 0`, hence for `t = 0`
  have hpos : ∀ t : ℝ, 0 < t → 0 ≤ ⟪w, u - B (x - t • w)⟫_ℝ := fun t ht ↦ by
    have h := hrel (x - t • w) _ rfl
    rw [sub_sub_cancel, real_inner_smul_left] at h
    exact (mul_nonneg_iff_of_pos_left ht).1 h
  have hlim : Tendsto (fun t : ℝ ↦ ⟪w, u - B (x - t • w)⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪w, u - B x⟫_ℝ) := by
    have : Continuous fun t : ℝ ↦ ⟪w, u - B (x - t • w)⟫_ℝ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : 0 ≤ ⟪w, u - B x⟫_ℝ :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ hpos t ht)
  rw [show u - B x = -w by simp [w], inner_neg_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at h0
  have hw : w = 0 := norm_eq_zero.1 ((sq_nonpos_iff _).1 h0)
  exact (sub_eq_zero.1 hw).symm

/-- The domain of the normal cone operator `N_C` is `C`. -/
theorem setOf_normalCone_nonempty (C : Set H) : {x | (normalCone C x).Nonempty} = C := by
  ext x
  exact ⟨fun ⟨_, hu⟩ ↦ (mem_normalCone.1 hu).1, fun hx ↦ ⟨0, zero_mem_normalCone hx⟩⟩

variable [CompleteSpace H]

/-- The resolvent of `∂f` is `prox f`, for proper lower semicontinuous convex `f`
[BC, Example 23.3][BC]. -/
theorem ConvexFun.resolvent_subdifferential (hf : ConvexFun f) (hlsc : LowerSemicontinuous f)
    (hp : IsProper f) (x : H) : ConvexAnalysis.resolvent (subdifferential f) x = {prox f x} := by
  ext q
  rw [mem_resolvent, mem_singleton_iff, mem_subdifferential, eq_comm, hf.prox_eq_iff hlsc hp]

/-- The resolvent `J_{γ ∂f} = (id + γ ∂f)⁻¹` is `prox (γ f)`, for `γ > 0` [BC, Example 23.3][BC]. -/
theorem ConvexFun.resolvent_const_smul_subdifferential (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    ConvexAnalysis.resolvent (fun y ↦ γ • subdifferential f y) x =
      {prox (fun y ↦ (γ : EReal) * f y) x} := by
  simp_rw [← subdifferential_const_mul hγ]
  exact (hf.const_mul hγ.le).resolvent_subdifferential (lowerSemicontinuous_const_mul hlsc hγ.le)
    (hp.const_mul hγ) x

/-- The resolvent of `∂f` is `prox f`, for proper lower semicontinuous convex `f`
[BC, Example 23.3][BC]. -/
theorem ConvexFun.resolventMap_subdifferential (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) :
    resolventMap (subdifferential f) = prox f :=
  funext fun x ↦
    (isMonotoneOp_subdifferential f).resolventMap_eq (hf.hasSubgradientAt_prox hlsc hp x)

/-- The resolvent `J_{γ ∂f}` is `prox (γ f)`, for proper lower semicontinuous convex `f` and
`γ > 0` [BC, Example 23.3][BC]. -/
theorem ConvexFun.resolventMap_const_smul_subdifferential (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) {γ : ℝ} (hγ : 0 < γ) :
    resolventMap (fun y ↦ γ • subdifferential f y) = prox (fun y ↦ (γ : EReal) * f y) :=
  funext fun x ↦ by
    have h := hf.resolvent_const_smul_subdifferential hlsc hp hγ x
    have hmem := resolventMap_mem_resolvent (h ▸ singleton_nonempty _)
    rwa [h, mem_singleton_iff] at hmem

/-- **Rockafellar's theorem** for Hilbert spaces [BC, Theorem 20.25][BC] (Moreau's theorem in [BC];
also [BC, Theorems 20.48 and 21.2][BC]): the subdifferential of a proper lower semicontinuous convex
function is maximal monotone. The proof, by the surjectivity of `id + ∂f` and the easy direction of
Minty's theorem, is that of [BC, Theorem 21.2][BC]. -/
theorem ConvexFun.isMaximalMonotone_subdifferential (hf : ConvexFun f)
    (hlsc : LowerSemicontinuous f) (hp : IsProper f) : IsMaximalMonotone (subdifferential f) :=
  (isMonotoneOp_subdifferential f).isMaximalMonotone_of_surjective fun z ↦
    ⟨prox f z, hf.hasSubgradientAt_prox hlsc hp z⟩

/-- The normal cone operator `N_C` of a nonempty closed convex set is maximal monotone
[BC, Example 20.26][BC]: it is the subdifferential of `ι_C`. -/
theorem isMaximalMonotone_normalCone {C : Set H} (hC : Convex ℝ C) (hcl : IsClosed C)
    (hne : C.Nonempty) : IsMaximalMonotone (normalCone C) := by
  have h := (convexFun_convexIndicator_iff.2 hC).isMaximalMonotone_subdifferential
    (lowerSemicontinuous_convexIndicator_iff.2 hcl) (isProper_convexIndicator_iff.2 hne)
  rwa [show subdifferential (convexIndicator C) = normalCone C from
    funext (subdifferential_convexIndicator C)] at h

end ConvexAnalysis
