/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Basic
public import ConvexAnalysis.RelativeInterior
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# Generalized interiors of convex sets

In infinite dimension the interior of a convex set is often empty, and qualification conditions
of convex analysis use weaker notions of interiority ([BC, Section 6.2][BC]). With the conical
hull `cone D = ⋃ t > 0, t • D`, a point `x` of a set `C` lies in
* the **core** of `C` if `cone (C - x) = H`,
* the **strong relative interior** `sri C` if `cone (C - x) = cl span (C - x)`,
* the **relative interior** `ri C` if `cone (C - x) = span (C - x)`,
* the **quasirelative interior** `qri C` if `cl cone (C - x) = cl span (C - x)`.

This file proves the chain `int C ⊆ core C ⊆ sri C ⊆ ri C ⊆ qri C ⊆ C`, the cases where they
agree, and the sufficient conditions for `0 ∈ sri (D - L C)` that the Attouch–Brézis theorem, the
Fenchel–Rockafellar duality theorem and the sum and chain rules for subdifferentials assume.

## Main definitions

* `ConvexAnalysis.conicalHull D`: the conical hull `⋃ t > 0, t • D` ([BC, Definition 6.1][BC],
  [BC, Proposition 6.2 (i)][BC]).
* `ConvexAnalysis.core C`, `ConvexAnalysis.strongRelativeInterior C`,
  `ConvexAnalysis.algebraicRelativeInterior C`, `ConvexAnalysis.quasiRelativeInterior C`: the
  core, the strong relative interior, the relative interior and the quasirelative interior of
  [BC, Definition 6.9][BC].

## Main statements

* `ConvexAnalysis.interior_subset_core`, `ConvexAnalysis.core_subset_strongRelativeInterior`,
  `ConvexAnalysis.strongRelativeInterior_subset_algebraicRelativeInterior`,
  `ConvexAnalysis.algebraicRelativeInterior_subset_quasiRelativeInterior`: the chain (6.11) of
  [BC][BC].
* `ConvexAnalysis.Convex.mem_algebraicRelativeInterior_iff`: for convex `C`, `x ∈ ri C` iff every
  segment from a point of `C` to `x` can be prolonged beyond `x` in `C` (the algebraic form of
  [R, Theorem 6.4][R]).
* `ConvexAnalysis.Convex.apply_eq_of_mem_algebraicRelativeInterior`: a linear functional that
  attains its maximum over a convex set at a relative interior point is constant on the set;
  `ConvexAnalysis.Convex.image_algebraicRelativeInterior_subset`: linear maps send relative interior
  points to relative interior points. `ConvexAnalysis.interior_subset_algebraicRelativeInterior`,
  `ConvexAnalysis.Convex.intrinsicInterior_subset_algebraicRelativeInterior` and
  `ConvexAnalysis.algebraicRelativeInterior_effectiveDomain_coe` give relative interior points.
* `ConvexAnalysis.zero_mem_strongRelativeInterior_iff_exists_submodule`: `0 ∈ sri D` iff some
  closed linear subspace `V` contains `D` and every ray from `0` in `V` meets `D`, the form in
  which `ConvexAnalysis.IsMaximalMonotone.add_of_submodule` states Rockafellar's sum theorem;
  `ConvexAnalysis.zero_mem_strongRelativeInterior_iff_zero_mem_core`: `0 ∈ sri D` iff `0` lies
  in the core of `D` within `V = cl span D`. With the translation
  `ConvexAnalysis.mem_strongRelativeInterior_iff_zero_mem_sub_singleton` and the flip
  `ConvexAnalysis.zero_mem_strongRelativeInterior_sub_comm`, these reduce conditions through
  `sri` to conditions through the core.
* **[BC, Proposition 6.12][BC]**: `core C = int C` if `int C ≠ ∅`
  (`ConvexAnalysis.Convex.core_eq_interior_of_nonempty_interior`), if `C` is closed in a Banach
  space (`ConvexAnalysis.Convex.core_eq_interior_of_isClosed`), or in finite dimension
  (`ConvexAnalysis.Convex.core_eq_interior`); the Baire argument for (ii) works for increasing
  sequences of closed convex sets (`ConvexAnalysis.exists_zero_mem_interior_of_monotone`).
* **[BC, Fact 6.14][BC]** (i): in finite dimension, `ri C = sri C = qri C` is Mathlib's
  `intrinsicInterior ℝ C` (`ConvexAnalysis.Convex.algebraicRelativeInterior_eq_intrinsicInterior`,
  `ConvexAnalysis.Convex.strongRelativeInterior_eq_intrinsicInterior`,
  `ConvexAnalysis.Convex.quasiRelativeInterior_eq_intrinsicInterior`), nonempty for nonempty `C`;
  (iii): if `int C ≠ ∅`, all notions agree with `int C`
  (`ConvexAnalysis.Convex.algebraicRelativeInterior_eq_interior`,
  `ConvexAnalysis.Convex.strongRelativeInterior_eq_interior`,
  `ConvexAnalysis.Convex.quasiRelativeInterior_eq_interior`). (v) and Corollary 6.15 are
  `ConvexAnalysis.Convex.intrinsicInterior_inter`, `ConvexAnalysis.Convex.intrinsicInterior_sub`
  and `ConvexAnalysis.Convex.intrinsicInterior_image_linearMap` in `RelativeInterior.lean`.
* **[BC, Proposition 6.19][BC]**: sufficient conditions for `0 ∈ sri (D - L C)`, (i)
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_sub_image_of_eq_submodule`), (ii)
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_sub_image_of_isClosed_add` and four variants),
  (iii) (`ConvexAnalysis.zero_mem_strongRelativeInterior_sub_image_of_isCone`), (iv) corrected
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_image_sub_image`, with the sharp form
  `ConvexAnalysis.Convex.zero_mem_strongRelativeInterior_sub_self_iff`), (v), (vi)
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_of_mem_core`,
  `ConvexAnalysis.zero_mem_strongRelativeInterior_of_mem_interior`), (vii)
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_sub_image_of_mem_interior`,
  `ConvexAnalysis.zero_mem_strongRelativeInterior_sub_image_of_mem_interior_image`; for `L = id`
  `ConvexAnalysis.zero_mem_strongRelativeInterior_sub_of_mem_interior_left`,
  `ConvexAnalysis.zero_mem_strongRelativeInterior_sub_of_mem_interior_right`), (viii)
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_sub_image_of_intrinsicInterior`) and (x)
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_sub_image_of_intrinsicInterior_image`).
* **[BC, Proposition 6.21 (i)][BC]**: `0 ∈ sri (D - L C)` iff `0 ∈ sri (C × D - gra L)`
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_sub_image_iff_prod_sub_graph`), for any sets.
* **[BC, Proposition 15.5][BC]**, the form for effective domains: (iv)
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_effectiveDomain_sub_of_continuousAt`) and (v)
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_effectiveDomain_sub_of_intrinsicInterior`);
  **[BC, Proposition 15.24 (vii)][BC]** with `L`
  (`ConvexAnalysis.zero_mem_strongRelativeInterior_effectiveDomain_sub_image_of_continuousAt`,
  and `ConvexAnalysis.zero_mem_strongRelativeInterior_effectiveDomain_sub_image_of_eventually_le`
  for the condition of the Fenchel–Rockafellar theorem, `g` bounded above near `L x₀`).
* **Corrections of [BC, Proposition 6.19][BC]**: (iv) fails as stated. If `L C = D` is a
  hyperplane `{φ = 1}` of a discontinuous linear functional `φ`, then `span D = H` is closed, but
  `D - D = ker φ` is a dense proper subspace and `0 ∉ sri (D - D)`
  (`ConvexAnalysis.zero_notMem_strongRelativeInterior_sub_of_not_continuous`); the condition
  needed is that `span (D - D)` be closed (and `D ≠ ∅`). In (ii) (b) and (c), the subspace of
  finite codimension must be closed, as in [BC, Fact 2.28][BC]: `ker φ` has codimension one
  (`ConvexAnalysis.finrank_quotient_ker`) and `0 ∉ sri (ker φ)`
  (`ConvexAnalysis.zero_notMem_strongRelativeInterior_ker`). Such `φ` exist in every
  infinite-dimensional normed space
  (`ConvexAnalysis.exists_not_continuous_of_not_finiteDimensional`).

## Implementation notes

The definitions follow [BC, Definition 6.9][BC] literally, for any set `C` in a real vector space
(`core`, `algebraicRelativeInterior`) or real topological vector space
(`strongRelativeInterior`, `quasiRelativeInterior`), with `C - {x}` for `C - x`. The membership
lemmas `ConvexAnalysis.mem_core_iff`, `ConvexAnalysis.mem_strongRelativeInterior_iff` and
`ConvexAnalysis.mem_algebraicRelativeInterior_iff` unfold them to `x + t • z ∈ C`, the form
`∀ z, ∃ t > 0, t • z ∈ D` in which `MonotoneSum.lean` writes `cone D = H`. The relative interior
of [BC] is called `algebraicRelativeInterior` here, because Rockafellar's relative interior, the
topological interior relative to the affine hull, is Mathlib's `intrinsicInterior`; the two agree
in finite dimension.

[BC, Proposition 6.19][BC] is stated for real normed spaces `E`, `F` and a bounded linear map
`L : E →L[ℝ] F`; the conditions (i)–(vii) use no inner product and no completeness. Condition
(iv) needs a nonempty `C` as well (for `C = ∅` the set `D - L C` is empty), and in place of
"`span D` is closed" the closedness of `span (D - D)`, the direction of the affine hull of `D`;
in finite dimension both conditions hold. Conditions (ii) (b), (c) are proved for a closed
subspace of finite codimension, and then the other subspace need not be closed. Condition (ix)
needs [BC, Fact 6.14 (iv)][BC] (Borwein–Lewis) and is not formalized; nor are
[BC, Example 6.11 (i)][BC] (it refers to Example 8.42 (iii)), Example 6.11 (iii)–(v), Fact 6.13
(`int (C - D) = core (C - D)` for closed convex sets), Fact 6.14 (ii), (iv), Propositions 6.16,
6.17, Example 6.18, Proposition 6.20 (several sets) and Proposition 6.21 (ii); no result of the
library needs them yet. [BC, Proposition 6.19 (iv)][BC] does not propagate: [BC] never cites it,
and [BC, Proposition 15.24][BC] has no analogue of it.

Mathlib (master, 2026-12-04) has no conical hull of a set (only the convex cones
`ConvexCone.hull` and `PointedCone.span`), no core and none of the generalized relative
interiors; no open pull request defines them (searched for core, algebraic interior, relative
interior, strong relative interior, quasi relative interior, conical hull). The open pull request
#46264 is about `intrinsicInterior` (see `RelativeInterior.lean`).

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Sections 6.1, 6.2, 15.1.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 6.

## Tags

core, algebraic interior, strong relative interior, relative interior, quasirelative interior,
conical hull, qualification condition
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace ConvexAnalysis

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C D : Set E} {x y z : E}

/-- The **conical hull** `cone D = ⋃ t > 0, t • D` of a set `D`, the smallest cone containing `D`
([BC, Definition 6.1][BC], [BC, Proposition 6.2 (i)][BC]). -/
def conicalHull (D : Set E) : Set E := ⋃ (t : ℝ) (_ : 0 < t), t • D

/-- `z ∈ cone D` iff some positive multiple of `z` lies in `D`. -/
theorem mem_conicalHull : z ∈ conicalHull D ↔ ∃ t : ℝ, 0 < t ∧ t • z ∈ D := by
  simp only [conicalHull, mem_iUnion, exists_prop, mem_smul_set]
  constructor
  · rintro ⟨t, ht, d, hd, rfl⟩
    exact ⟨t⁻¹, inv_pos.2 ht, by rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨t⁻¹, inv_pos.2 ht, t • z, hz, by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩

/-- A set lies in its conical hull. -/
theorem subset_conicalHull : D ⊆ conicalHull D := fun z hz ↦
  mem_conicalHull.2 ⟨1, one_pos, by rwa [one_smul]⟩

/-- The conical hull of a set lies in its linear span. -/
theorem conicalHull_subset_span : conicalHull D ⊆ Submodule.span ℝ D := fun z hz ↦ by
  obtain ⟨t, ht, hz⟩ := mem_conicalHull.1 hz
  have := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span hz : t • z ∈ Submodule.span ℝ D)
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- The conical hull of a convex set is convex ([BC, Proposition 6.2 (iii)][BC]). -/
theorem convex_conicalHull (hD : Convex ℝ D) : Convex ℝ (conicalHull D) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  obtain ⟨s₁, hs₁, h₁⟩ := mem_conicalHull.1 hz₁
  obtain ⟨s₂, hs₂, h₂⟩ := mem_conicalHull.1 hz₂
  have hq : 0 < a / s₁ + b / s₂ := by
    rcases ha.lt_or_eq with ha | rfl
    · exact add_pos_of_pos_of_nonneg (div_pos ha hs₁) (div_nonneg hb hs₂.le)
    · simp only [zero_add] at hab
      simp [hab, hs₂]
  set q := a / s₁ + b / s₂
  refine mem_conicalHull.2 ⟨q⁻¹, inv_pos.2 hq, ?_⟩
  convert hD h₁ h₂ (div_nonneg (div_nonneg ha hs₁.le) hq.le)
    (div_nonneg (div_nonneg hb hs₂.le) hq.le) (by rw [← add_div, div_self hq.ne']) using 1
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp

omit [Module ℝ E] in
private theorem mem_sub_singleton_iff : z ∈ C - {x} ↔ x + z ∈ C := by
  rw [sub_singleton, mem_image]
  exact ⟨fun ⟨c, hc, h⟩ ↦ by rwa [← h, add_sub_cancel], fun h ↦ ⟨_, h, add_sub_cancel_left _ _⟩⟩

/-- `z ∈ cone (C - x)` iff `x + t • z ∈ C` for some `t > 0`. -/
theorem mem_conicalHull_sub_singleton :
    z ∈ conicalHull (C - {x}) ↔ ∃ t : ℝ, 0 < t ∧ x + t • z ∈ C := by
  simp only [mem_conicalHull, mem_sub_singleton_iff]

/-- For `x ∈ C`, the linear span of `C - x` is the direction of the affine hull of `C`. -/
theorem span_sub_singleton_eq_vectorSpan (hx : x ∈ C) :
    Submodule.span ℝ (C - {x}) = vectorSpan ℝ C := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx, sub_singleton]
  rfl

/-- The **core** of `C` ([BC, Definition 6.9][BC], (6.7)), also called its algebraic interior:
the points `x ∈ C` with `cone (C - x) = H`. -/
def core (C : Set E) : Set E := {x ∈ C | conicalHull (C - {x}) = univ}

/-- The **relative interior** of `C` in the sense of [BC, Definition 6.9][BC], (6.9): the points
`x ∈ C` with `cone (C - x) = span (C - x)`. In finite dimension it is Mathlib's
`intrinsicInterior` (`ConvexAnalysis.Convex.algebraicRelativeInterior_eq_intrinsicInterior`). -/
def algebraicRelativeInterior (C : Set E) : Set E :=
  {x ∈ C | conicalHull (C - {x}) = Submodule.span ℝ (C - {x})}

/-- `x ∈ core C` iff `x ∈ C` and every ray from `x` meets `C` beyond `x`. -/
theorem mem_core_iff : x ∈ core C ↔ x ∈ C ∧ ∀ z, ∃ t : ℝ, 0 < t ∧ x + t • z ∈ C := by
  simp only [core, mem_ofPred_eq, eq_univ_iff_forall, mem_conicalHull_sub_singleton]

/-- `0 ∈ core D` iff every ray from `0` meets `D`, that is, `cone D = H` (then `0 ∈ D`, from the
ray in direction `0`). -/
theorem zero_mem_core_iff : (0 : E) ∈ core D ↔ ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈ D := by
  simp only [mem_core_iff, zero_add]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨t, -, ht⟩ := h 0
  rwa [smul_zero] at ht

omit [Module ℝ E] in
/-- Translating two sets by the same vector does not change their difference; with it, a
condition `z ∈ C ∩ D` with `0 ∈ sri (C - D)` can be moved to `z = 0`. -/
theorem sub_singleton_sub_sub_singleton (C D : Set E) (z : E) :
    (C - {z}) - (D - {z}) = C - D := by
  ext w
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨z + a, mem_sub_singleton_iff.1 ha, z + b, mem_sub_singleton_iff.1 hb,
      add_sub_add_left_eq_sub a b z⟩
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨c - z, mem_sub_singleton_iff.2 (by rwa [add_sub_cancel]), d - z,
      mem_sub_singleton_iff.2 (by rwa [add_sub_cancel]), sub_sub_sub_cancel_right c d z⟩

/-- The core of a set lies in the set. -/
theorem core_subset : core C ⊆ C := fun _ hx ↦ hx.1

/-- `x ∈ ri C` iff `x ∈ C` and every ray from `x` in a direction of `span (C - x)` meets `C`
beyond `x`. -/
theorem mem_algebraicRelativeInterior_iff :
    x ∈ algebraicRelativeInterior C ↔
      x ∈ C ∧ ∀ z ∈ Submodule.span ℝ (C - {x}), ∃ t : ℝ, 0 < t ∧ x + t • z ∈ C := by
  simp only [algebraicRelativeInterior, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ mem_conicalHull_sub_singleton.1 ?_,
    fun h ↦ Subset.antisymm conicalHull_subset_span fun z hz ↦
      mem_conicalHull_sub_singleton.2 (h z hz)⟩
  rw [h]
  exact hz

/-- The relative interior of a set lies in the set. -/
theorem algebraicRelativeInterior_subset : algebraicRelativeInterior C ⊆ C := fun _ hx ↦ hx.1

/-- [BC, (6.11)][BC]: `core C ⊆ ri C`. -/
theorem core_subset_algebraicRelativeInterior : core C ⊆ algebraicRelativeInterior C :=
  fun _ hx ↦ mem_algebraicRelativeInterior_iff.2
    ⟨(mem_core_iff.1 hx).1, fun z _ ↦ (mem_core_iff.1 hx).2 z⟩

/-- **The prolongation criterion** for the relative interior of [BC][BC]: a point `x` of a convex
set `C` lies in `ri C` iff every segment from a point `y ∈ C` to `x` can be prolonged beyond `x`
in `C`. With [R, Theorem 6.4][R] (`ConvexAnalysis.Convex.mem_intrinsicInterior_iff`) this shows
that `ri C` is Rockafellar's relative interior in finite dimension. -/
theorem Convex.mem_algebraicRelativeInterior_iff (hC : Convex ℝ C) :
    x ∈ algebraicRelativeInterior C ↔
      x ∈ C ∧ ∀ y ∈ C, ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ C := by
  rw [ConvexAnalysis.mem_algebraicRelativeInterior_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun z hz ↦ ?_⟩⟩
  · refine h _ (Submodule.neg_mem _ (Submodule.subset_span
      (mem_sub_singleton_iff.2 (by rwa [add_sub_cancel])))) |>.imp
      fun t ht ↦ by rwa [neg_sub] at ht
  induction hz using Submodule.span_induction with
  | mem z hz => exact ⟨1, one_pos, by rwa [one_smul, ← mem_sub_singleton_iff]⟩
  | zero => exact ⟨1, one_pos, by simpa using hx⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨t₁, ht₁, m₁⟩ := h₁
    obtain ⟨t₂, ht₂, m₂⟩ := h₂
    have hs : 0 < t₁ + t₂ := add_pos ht₁ ht₂
    refine ⟨t₁ * t₂ / (t₁ + t₂), by positivity, ?_⟩
    convert hC m₁ m₂ (div_nonneg ht₂.le hs.le) (div_nonneg ht₁.le hs.le)
      (by rw [← add_div, add_comm, div_self hs.ne']) using 1
    match_scalars <;> field_simp
    ring
  | smul a z _ hz =>
    obtain ⟨t, ht, m⟩ := hz
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · obtain ⟨s, hs, ms⟩ := h _ m
      have ha' : a ≠ 0 := ha.ne
      refine ⟨s * t / -a, div_pos (mul_pos hs ht) (neg_pos.2 ha), ?_⟩
      convert ms using 1
      match_scalars <;> field_simp
      ring
    · exact ⟨1, one_pos, by simpa using hx⟩
    · exact ⟨t / a, div_pos ht ha, by rwa [smul_smul, div_mul_cancel₀ _ ha.ne']⟩

/-- [BC, Example 6.10 (i)][BC]: `0` lies in the relative interior of a nonempty convex set `C` with
`C = -C`. -/
theorem Convex.zero_mem_algebraicRelativeInterior_of_neg_mem (hC : Convex ℝ C)
    (hne : C.Nonempty) (hneg : ∀ x ∈ C, -x ∈ C) : (0 : E) ∈ algebraicRelativeInterior C := by
  obtain ⟨c, hc⟩ := hne
  have h0 : (0 : E) ∈ C := by
    simpa using hC hc (hneg c hc) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
  refine (Convex.mem_algebraicRelativeInterior_iff hC).2 ⟨h0, fun y hy ↦ ⟨1, one_pos, ?_⟩⟩
  simpa using hneg y hy

/-- The core of a proper linear subspace is empty ([BC, Example 6.11 (ii)][BC], there for a
closed subspace). -/
theorem core_submodule_eq_empty (V : Submodule ℝ E) (hV : V ≠ ⊤) : core (V : Set E) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ hV (eq_top_iff.2 fun z _ ↦ ?_)
  obtain ⟨hxV, h⟩ := mem_core_iff.1 hx
  obtain ⟨t, ht, hz⟩ := h z
  have := V.smul_mem t⁻¹ (V.sub_mem hz hxV)
  rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- For `x ∈ V`, the span of `V - x` lies in the linear subspace `V`. -/
private theorem span_sub_singleton_le (V : Submodule ℝ E) (hx : x ∈ V) :
    Submodule.span ℝ ((V : Set E) - {x}) ≤ V :=
  Submodule.span_le.2 fun w hw ↦ by
    rw [sub_singleton] at hw
    obtain ⟨c, hc, rfl⟩ := hw
    exact V.sub_mem hc hx

/-- A linear subspace is its own relative interior in the sense of [BC][BC], closed or not. -/
theorem algebraicRelativeInterior_submodule (V : Submodule ℝ E) :
    algebraicRelativeInterior (V : Set E) = V :=
  Subset.antisymm algebraicRelativeInterior_subset fun x hx ↦
    mem_algebraicRelativeInterior_iff.2 ⟨hx, fun z hz ↦ ⟨1, one_pos, by
      rw [one_smul]
      exact V.add_mem hx (span_sub_singleton_le V hx hz)⟩⟩

/-- A linear functional that attains its maximum over a convex set `C` at a point of the relative
interior of `C` is constant on `C`; the relative interior is the one of [BC, Definition 6.9][BC], so
no topology is needed. -/
theorem Convex.apply_eq_of_mem_algebraicRelativeInterior (hC : Convex ℝ C)
    (hx : x ∈ algebraicRelativeInterior C) (w : E →ₗ[ℝ] ℝ) (h : ∀ y ∈ C, w y ≤ w x) {y : E}
    (hy : y ∈ C) : w y = w x := by
  obtain ⟨t, ht, hz⟩ := ((Convex.mem_algebraicRelativeInterior_iff hC).1 hx).2 y hy
  have h1 := h _ hz
  rw [map_add, map_smul, map_sub, smul_eq_mul] at h1
  have h2 : w x - w y ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ht
  linarith [h y hy]

/-- The image of the relative interior of a convex set under a linear map lies in the relative
interior of the image, in any dimension (relative interiors as in [BC, Definition 6.9][BC]). -/
theorem Convex.image_algebraicRelativeInterior_subset {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hC : Convex ℝ C) (A : E →ₗ[ℝ] F) :
    A '' algebraicRelativeInterior C ⊆ algebraicRelativeInterior (A '' C) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxC, h⟩ := (Convex.mem_algebraicRelativeInterior_iff hC).1 hx
  refine (Convex.mem_algebraicRelativeInterior_iff (hC.linear_image A)).2 ⟨⟨x, hxC, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t, ht, hz⟩ := h y hy
  exact ⟨t, ht, _, hz, by simp⟩

/-- Every point is a relative interior point of the whole space. -/
@[simp]
theorem algebraicRelativeInterior_univ : algebraicRelativeInterior (univ : Set E) = univ := by
  simpa using algebraicRelativeInterior_submodule (⊤ : Submodule ℝ E)

end Algebraic

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {C D : Set E} {x z : E}

/-- The **strong relative interior** of `C` ([BC, Definition 6.9][BC], (6.8)): the points
`x ∈ C` with `cone (C - x) = cl span (C - x)`. -/
def strongRelativeInterior (C : Set E) : Set E :=
  {x ∈ C | conicalHull (C - {x}) = closure (Submodule.span ℝ (C - {x}) : Set E)}

/-- The **quasirelative interior** of `C` ([BC, Definition 6.9][BC], (6.10)): the points
`x ∈ C` with `cl cone (C - x) = cl span (C - x)`. -/
def quasiRelativeInterior (C : Set E) : Set E :=
  {x ∈ C | closure (conicalHull (C - {x})) = closure (Submodule.span ℝ (C - {x}) : Set E)}

/-- `x ∈ sri C` iff `x ∈ C` and every ray from `x` in a direction of `cl span (C - x)` meets
`C` beyond `x`. -/
theorem mem_strongRelativeInterior_iff :
    x ∈ strongRelativeInterior C ↔ x ∈ C ∧
      ∀ z ∈ closure (Submodule.span ℝ (C - {x}) : Set E), ∃ t : ℝ, 0 < t ∧ x + t • z ∈ C := by
  simp only [strongRelativeInterior, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ mem_conicalHull_sub_singleton.1 ?_,
    fun h ↦ Subset.antisymm (conicalHull_subset_span.trans subset_closure) fun z hz ↦
      mem_conicalHull_sub_singleton.2 (h z hz)⟩
  rw [h]
  exact hz

/-- `0 ∈ sri D` iff `0 ∈ D` and every ray from `0` in `cl span D` meets `D`. -/
theorem zero_mem_strongRelativeInterior_iff :
    (0 : E) ∈ strongRelativeInterior D ↔ (0 : E) ∈ D ∧
      ∀ z ∈ closure (Submodule.span ℝ D : Set E), ∃ t : ℝ, 0 < t ∧ t • z ∈ D := by
  simp [mem_strongRelativeInterior_iff, sub_singleton]

/-- A constructor for `0 ∈ sri D`: every ray from `0` in `cl span D` meets `D` (then `0 ∈ D`,
from the ray in direction `0`). -/
theorem zero_mem_strongRelativeInterior_of_forall
    (h : ∀ z ∈ closure (Submodule.span ℝ D : Set E), ∃ t : ℝ, 0 < t ∧ t • z ∈ D) :
    (0 : E) ∈ strongRelativeInterior D := by
  refine zero_mem_strongRelativeInterior_iff.2 ⟨?_, h⟩
  obtain ⟨t, -, ht⟩ := h 0 (subset_closure (Submodule.span ℝ D).zero_mem)
  rwa [smul_zero] at ht

/-- **Translation**: `x ∈ sri C` iff `0 ∈ sri (C - x)`. -/
theorem mem_strongRelativeInterior_iff_zero_mem_sub_singleton :
    x ∈ strongRelativeInterior C ↔ (0 : E) ∈ strongRelativeInterior (C - {x}) := by
  have e : C - {x} - {(0 : E)} = C - {x} := by
    ext
    simp
  rw [mem_strongRelativeInterior_iff, mem_strongRelativeInterior_iff, e]
  simp only [mem_sub_singleton_iff, add_zero, zero_add]

/-- If `0 ∈ sri (C - D)`, then `C` and `D` meet. -/
theorem inter_nonempty_of_zero_mem_strongRelativeInterior_sub
    (h : (0 : E) ∈ strongRelativeInterior (C - D)) : (C ∩ D).Nonempty := by
  obtain ⟨c, hc, d, hd, h⟩ := h.1
  exact ⟨c, hc, by rwa [sub_eq_zero.1 h]⟩

/-- If `0 ∈ sri D`, then the span of `D` is closed: `cl span D = cone D ⊆ span D`. -/
theorem isClosed_span_of_zero_mem_strongRelativeInterior
    (h : (0 : E) ∈ strongRelativeInterior D) : IsClosed (Submodule.span ℝ D : Set E) := by
  refine closure_subset_iff_isClosed.1 fun z hz ↦ ?_
  obtain ⟨t, ht, h'⟩ := (zero_mem_strongRelativeInterior_iff.1 h).2 z hz
  have := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span h' : t • z ∈ Submodule.span ℝ D)
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- The strong relative interior of a set lies in the set. -/
theorem strongRelativeInterior_subset : strongRelativeInterior C ⊆ C := fun _ hx ↦ hx.1

/-- The quasirelative interior of a set lies in the set. -/
theorem quasiRelativeInterior_subset : quasiRelativeInterior C ⊆ C := fun _ hx ↦ hx.1

/-- [BC, (6.11)][BC]: `core C ⊆ sri C`. -/
theorem core_subset_strongRelativeInterior : core C ⊆ strongRelativeInterior C := fun _ hx ↦
  mem_strongRelativeInterior_iff.2 ⟨(mem_core_iff.1 hx).1, fun z _ ↦ (mem_core_iff.1 hx).2 z⟩

/-- [BC, (6.11)][BC]: `sri C ⊆ ri C`. -/
theorem strongRelativeInterior_subset_algebraicRelativeInterior :
    strongRelativeInterior C ⊆ algebraicRelativeInterior C := fun _ hx ↦
  mem_algebraicRelativeInterior_iff.2 ⟨(mem_strongRelativeInterior_iff.1 hx).1,
    fun z hz ↦ (mem_strongRelativeInterior_iff.1 hx).2 z (subset_closure hz)⟩

/-- [BC, (6.11)][BC]: `ri C ⊆ qri C`. -/
theorem algebraicRelativeInterior_subset_quasiRelativeInterior :
    algebraicRelativeInterior C ⊆ quasiRelativeInterior C := fun _ hx ↦ ⟨hx.1, by rw [hx.2]⟩

/-- `0 ∈ sri D` iff some closed linear subspace `V` contains `D` and every ray from `0` in `V`
meets `D`. This is the form of the condition `cone D = cl span D` in
`ConvexAnalysis.IsMaximalMonotone.add_of_submodule`. -/
theorem zero_mem_strongRelativeInterior_iff_exists_submodule [ContinuousAdd E]
    [ContinuousConstSMul ℝ E] :
    (0 : E) ∈ strongRelativeInterior D ↔ ∃ V : Submodule ℝ E, IsClosed (V : Set E) ∧
      D ⊆ V ∧ ∀ z ∈ V, ∃ t : ℝ, 0 < t ∧ t • z ∈ D := by
  rw [zero_mem_strongRelativeInterior_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨(Submodule.span ℝ D).topologicalClosure,
    Submodule.isClosed_topologicalClosure _,
    Submodule.subset_span.trans (Submodule.le_topologicalClosure _), h⟩,
    fun ⟨V, hV, hDV, h⟩ ↦ ⟨?_, fun z hz ↦ h z ?_⟩⟩
  · obtain ⟨t, -, ht⟩ := h 0 V.zero_mem
    rwa [smul_zero] at ht
  · exact closure_minimal (Submodule.span_le.2 hDV) hV hz

/-- `0 ∈ sri (-D)` iff `0 ∈ sri D`. -/
theorem zero_mem_strongRelativeInterior_neg_iff [ContinuousAdd E] [ContinuousConstSMul ℝ E] :
    (0 : E) ∈ strongRelativeInterior (-D) ↔ (0 : E) ∈ strongRelativeInterior D := by
  suffices h : ∀ D : Set E, (0 : E) ∈ strongRelativeInterior D →
      (0 : E) ∈ strongRelativeInterior (-D) from ⟨fun h' ↦ by simpa using h _ h', h D⟩
  intro D h
  obtain ⟨V, hV, hDV, h⟩ := zero_mem_strongRelativeInterior_iff_exists_submodule.1 h
  refine zero_mem_strongRelativeInterior_iff_exists_submodule.2
    ⟨V, hV, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simpa using V.neg_mem (hDV (Set.mem_neg.1 hz))
  · obtain ⟨t, ht, h'⟩ := h (-z) (V.neg_mem hz)
    exact ⟨t, ht, Set.mem_neg.2 (by rwa [← smul_neg])⟩

/-- **Flip**: `0 ∈ sri (C - D)` iff `0 ∈ sri (D - C)`. -/
theorem zero_mem_strongRelativeInterior_sub_comm [ContinuousAdd E] [ContinuousConstSMul ℝ E] :
    (0 : E) ∈ strongRelativeInterior (C - D) ↔ (0 : E) ∈ strongRelativeInterior (D - C) := by
  rw [← zero_mem_strongRelativeInterior_neg_iff, neg_sub]

/-- A set lies in the closure of its span. -/
theorem subset_topologicalClosure_span [ContinuousAdd E] [ContinuousConstSMul ℝ E] :
    D ⊆ (Submodule.span ℝ D).topologicalClosure :=
  Submodule.subset_span.trans (Submodule.le_topologicalClosure _)

/-- **Restriction to the closed span**: with `V = cl span D`, which contains `D`
(`ConvexAnalysis.subset_topologicalClosure_span`), `0 ∈ sri D` iff `0` lies in the core of `D`
seen as a subset of `V`. This reduces a qualification condition through the strong relative
interior to one through the core, in the space `V`. -/
theorem zero_mem_strongRelativeInterior_iff_zero_mem_core [ContinuousAdd E]
    [ContinuousConstSMul ℝ E] :
    (0 : E) ∈ strongRelativeInterior D ↔ (0 : (Submodule.span ℝ D).topologicalClosure) ∈
      core (((↑) : (Submodule.span ℝ D).topologicalClosure → E) ⁻¹' D) := by
  rw [zero_mem_core_iff]
  refine ⟨fun h z ↦ ?_, fun h ↦ zero_mem_strongRelativeInterior_of_forall fun z hz ↦ ?_⟩
  · obtain ⟨t, ht, h'⟩ := (zero_mem_strongRelativeInterior_iff.1 h).2 z z.2
    exact ⟨t, ht, h'⟩
  · obtain ⟨t, ht, h'⟩ := h ⟨z, hz⟩
    exact ⟨t, ht, h'⟩

/-- A closed linear subspace `V` is its own strong relative interior; in particular
`0 ∈ sri V`. -/
theorem strongRelativeInterior_submodule (V : Submodule ℝ E) (hV : IsClosed (V : Set E)) :
    strongRelativeInterior (V : Set E) = V := by
  refine Subset.antisymm strongRelativeInterior_subset fun x hx ↦
    mem_strongRelativeInterior_iff.2 ⟨hx, fun z hz ↦ ⟨1, one_pos, ?_⟩⟩
  rw [one_smul]
  exact V.add_mem hx (closure_minimal (span_sub_singleton_le V hx) hV hz)

/-- [BC, Example 6.11 (ii)][BC]: a proper closed linear subspace `V` has empty core and is its
own strong relative interior. -/
theorem core_eq_empty_and_strongRelativeInterior_eq (V : Submodule ℝ E) (hV : IsClosed (V : Set E))
    (hne : V ≠ ⊤) :
    core (V : Set E) = ∅ ∧ strongRelativeInterior (V : Set E) = V :=
  ⟨core_submodule_eq_empty V hne, strongRelativeInterior_submodule V hV⟩

/-- [BC, Example 6.10 (ii)][BC]: `0` lies in the strong relative interior of a nonempty convex set
`C` with `C = -C` whose span is closed. -/
theorem Convex.zero_mem_strongRelativeInterior_of_neg_mem (hC : Convex ℝ C) (hne : C.Nonempty)
    (hneg : ∀ x ∈ C, -x ∈ C) (hcl : IsClosed (Submodule.span ℝ C : Set E)) :
    (0 : E) ∈ strongRelativeInterior C := by
  have h := ConvexAnalysis.mem_algebraicRelativeInterior_iff.1
    (Convex.zero_mem_algebraicRelativeInterior_of_neg_mem hC hne hneg)
  refine mem_strongRelativeInterior_iff.2 ⟨h.1, fun z hz ↦ h.2 z ?_⟩
  have e : C - {(0 : E)} = C := by simp [sub_singleton]
  rw [e, hcl.closure_eq] at hz
  rwa [e]

/-- For a nonempty convex set `C`, `0 ∈ sri (C - C)` iff the span of `C - C`, the direction of the
affine hull of `C`, is closed. This is the sharp form of [BC, Proposition 6.19 (iv)][BC]
(corrected in `ConvexAnalysis.zero_mem_strongRelativeInterior_image_sub_image`): closedness of
`span C` does not suffice
(`ConvexAnalysis.zero_notMem_strongRelativeInterior_sub_of_not_continuous`). -/
theorem Convex.zero_mem_strongRelativeInterior_sub_self_iff (hC : Convex ℝ C)
    (hne : C.Nonempty) :
    (0 : E) ∈ strongRelativeInterior (C - C) ↔ IsClosed (Submodule.span ℝ (C - C) : Set E) := by
  refine ⟨isClosed_span_of_zero_mem_strongRelativeInterior, fun hcl ↦
    Convex.zero_mem_strongRelativeInterior_of_neg_mem (hC.sub hC) (hne.sub hne)
      (fun x hx ↦ ?_) hcl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨b, hb, a, ha, (neg_sub a b).symm⟩

/-- [BC, Proposition 6.19 (v)][BC] for any set: `0 ∈ core D` implies `0 ∈ sri D`. -/
theorem zero_mem_strongRelativeInterior_of_mem_core (h : (0 : E) ∈ core D) :
    (0 : E) ∈ strongRelativeInterior D :=
  core_subset_strongRelativeInterior h

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- [BC, (6.11)][BC]: `int C ⊆ core C`. -/
theorem interior_subset_core : interior C ⊆ core C := by
  intro x hx
  refine mem_core_iff.2 ⟨interior_subset hx, fun z ↦ ?_⟩
  have hc : Tendsto (fun t : ℝ ↦ x + t • z) (𝓝 0) (𝓝 x) :=
    (by fun_prop : Continuous fun t : ℝ ↦ x + t • z).tendsto' 0 x (by simp)
  obtain ⟨t, ht, h⟩ := (hc.eventually (mem_interior_iff_mem_nhds.1 hx)).exists_gt
  exact ⟨t, ht, h⟩

/-- An interior point is a relative interior point, in any real topological vector space. With
`ConvexAnalysis.algebraicRelativeInterior_effectiveDomain_coe` this covers the usual hypotheses on
the domain of a convex function: an interior point, or a real-valued function. -/
theorem interior_subset_algebraicRelativeInterior : interior C ⊆ algebraicRelativeInterior C :=
  interior_subset_core.trans core_subset_algebraicRelativeInterior

/-- The interior relative to the affine hull lies in the relative interior of
[BC, Definition 6.9][BC], for a convex set in any real topological vector space; in finite dimension
they agree (`ConvexAnalysis.Convex.algebraicRelativeInterior_eq_intrinsicInterior`). -/
theorem Convex.intrinsicInterior_subset_algebraicRelativeInterior (hC : Convex ℝ C) :
    intrinsicInterior ℝ C ⊆ algebraicRelativeInterior C := fun _ hx ↦
  (Convex.mem_algebraicRelativeInterior_iff hC).2 ⟨intrinsicInterior_subset hx, fun _ hy ↦
    exists_pos_add_smul_sub_mem_of_mem_intrinsicInterior hx (subset_affineSpan ℝ C hy)⟩

/-- [BC, Proposition 6.19 (vi)][BC] for any set: `0 ∈ int D` implies `0 ∈ sri D`. -/
theorem zero_mem_strongRelativeInterior_of_mem_interior (h : (0 : E) ∈ interior D) :
    (0 : E) ∈ strongRelativeInterior D :=
  core_subset_strongRelativeInterior (interior_subset_core h)

/-- [BC, Proposition 6.19 (vii)][BC] with `L = id`, for any sets: if some point of `C` lies in
the interior of `D`, then `0 ∈ sri (D - C)`. -/
theorem zero_mem_strongRelativeInterior_sub_of_mem_interior_left
    (h : (C ∩ interior D).Nonempty) : (0 : E) ∈ strongRelativeInterior (D - C) := by
  obtain ⟨y, hyC, hy⟩ := h
  exact zero_mem_strongRelativeInterior_of_mem_interior (interior_maximal
    (sub_subset_sub interior_subset (singleton_subset_iff.2 hyC)) isOpen_interior.sub_right
    ⟨y, hy, y, mem_singleton_self y, sub_self y⟩)

/-- [BC, Proposition 6.19 (vii)][BC] with `L = id`, for any sets: if some point of `D` lies in
the interior of `C`, then `0 ∈ sri (D - C)`. -/
theorem zero_mem_strongRelativeInterior_sub_of_mem_interior_right
    (h : (D ∩ interior C).Nonempty) : (0 : E) ∈ strongRelativeInterior (D - C) := by
  obtain ⟨y, hyD, hy⟩ := h
  exact zero_mem_strongRelativeInterior_of_mem_interior (interior_maximal
    (sub_subset_sub (singleton_subset_iff.2 hyD) interior_subset) isOpen_interior.sub_left
    ⟨y, mem_singleton_self y, y, hy, sub_self y⟩)

/-- [BC, Proposition 6.12 (i)][BC]: the core of a convex set with nonempty interior is its
interior. -/
theorem Convex.core_eq_interior_of_nonempty_interior (hC : Convex ℝ C)
    (h : (interior C).Nonempty) : core C = interior C := by
  refine Subset.antisymm (fun x hx ↦ ?_) interior_subset_core
  obtain ⟨y, hy⟩ := h
  obtain ⟨t, ht, hz⟩ := (mem_core_iff.1 hx).2 (x - y)
  exact hC.openSegment_interior_self_subset_interior hy hz (mem_openSegment_add_smul_sub ht)

omit [Module ℝ E] [ContinuousSMul ℝ E] in
/-- The interior of `C - {x}` is the translate of the interior of `C`. -/
private theorem interior_sub_singleton_nonempty (h : (interior C).Nonempty) (x : E) :
    (interior (C - {x})).Nonempty := by
  rw [sub_singleton, show (fun c ↦ c - x) = Homeomorph.subRight x from rfl,
    ← (Homeomorph.subRight x).image_interior]
  exact h.image _

/-- If `C` has nonempty interior, then `span (C - x) = H`. -/
private theorem span_sub_singleton_eq_top (h : (interior C).Nonempty) (x : E) :
    Submodule.span ℝ (C - {x}) = ⊤ :=
  Submodule.eq_top_of_nonempty_interior' _
    ((interior_sub_singleton_nonempty h x).mono (interior_mono Submodule.subset_span))

/-- [BC, Fact 6.14 (iii)][BC]: if `int C ≠ ∅`, the relative interior of a convex set `C` is its
interior. -/
theorem Convex.algebraicRelativeInterior_eq_interior (hC : Convex ℝ C)
    (h : (interior C).Nonempty) : algebraicRelativeInterior C = interior C := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_subset_core.trans core_subset_algebraicRelativeInterior)
  rw [← Convex.core_eq_interior_of_nonempty_interior hC h]
  obtain ⟨hxC, hx⟩ := ConvexAnalysis.mem_algebraicRelativeInterior_iff.1 hx
  exact mem_core_iff.2 ⟨hxC, fun z ↦ hx z (by
    rw [span_sub_singleton_eq_top h x]
    exact Submodule.mem_top)⟩

/-- [BC, Fact 6.14 (iii)][BC]: if `int C ≠ ∅`, the strong relative interior of a convex set `C`
is its interior. -/
theorem Convex.strongRelativeInterior_eq_interior (hC : Convex ℝ C)
    (h : (interior C).Nonempty) : strongRelativeInterior C = interior C :=
  Subset.antisymm ((Convex.algebraicRelativeInterior_eq_interior hC h) ▸
    strongRelativeInterior_subset_algebraicRelativeInterior)
    (interior_subset_core.trans core_subset_strongRelativeInterior)

/-- [BC, Fact 6.14 (iii)][BC]: if `int C ≠ ∅`, the quasirelative interior of a convex set `C` is
its interior. -/
theorem Convex.quasiRelativeInterior_eq_interior (hC : Convex ℝ C)
    (h : (interior C).Nonempty) : quasiRelativeInterior C = interior C := by
  refine Subset.antisymm (fun x hx ↦ ?_) ((Convex.algebraicRelativeInterior_eq_interior hC h) ▸
    algebraicRelativeInterior_subset_quasiRelativeInterior)
  obtain ⟨hxC, hx⟩ := hx
  have hK : Convex ℝ (conicalHull (C - {x})) := convex_conicalHull (hC.sub (convex_singleton x))
  have hint : (interior (conicalHull (C - {x}))).Nonempty :=
    (interior_sub_singleton_nonempty h x).mono (interior_mono subset_conicalHull)
  have huniv : conicalHull (C - {x}) = univ := by
    rw [span_sub_singleton_eq_top h x, Submodule.top_coe, closure_univ] at hx
    have := hK.interior_closure_eq_interior_of_nonempty_interior hint
    rw [hx, interior_univ] at this
    exact eq_univ_of_univ_subset (this.symm ▸ interior_subset)
  rw [← Convex.core_eq_interior_of_nonempty_interior hC h]
  exact ⟨hxC, huniv⟩

end Topological

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}

/-- **A Baire lemma for increasing convex sets**: if closed convex sets `C 0 ⊆ C 1 ⊆ ⋯` in a
Banach space absorb every vector (every ray from `0` meets their union), then `0` is an interior
point of one of them. This extends [BC, Proposition 6.12 (ii)][BC]
(`ConvexAnalysis.Convex.core_eq_interior_of_isClosed`, the case of a constant sequence) to
increasing sequences. The proof uses Baire's theorem. -/
theorem exists_zero_mem_interior_of_monotone [CompleteSpace E] {C : ℕ → Set E}
    (hmono : Monotone C)
    (hconv : ∀ n, Convex ℝ (C n)) (hcl : ∀ n, IsClosed (C n))
    (h : ∀ z, ∃ t : ℝ, 0 < t ∧ ∃ n, t • z ∈ C n) : ∃ n, (0 : E) ∈ interior (C n) := by
  obtain ⟨t₀, -, n₀, h₀⟩ := h 0
  rw [smul_zero] at h₀
  set B : ℕ → Set E := fun n ↦ (fun z ↦ ((n : ℝ) + 1)⁻¹ • z) ⁻¹' C n
  have hB : ∀ n, IsClosed (B n) := fun n ↦ (hcl n).preimage (by fun_prop)
  have hU : ⋃ n, B n = univ := eq_univ_of_forall fun z ↦ by
    obtain ⟨t, ht, m, hz⟩ := h z
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht
    refine mem_iUnion.2 ⟨max k (max m n₀), ?_⟩
    have hkn : (k : ℝ) ≤ (max k (max m n₀) : ℕ) := by exact_mod_cast le_max_left _ _
    have hn' : ((max k (max m n₀) : ℕ) + 1 : ℝ)⁻¹ / t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one ht).2 ?_⟩
      calc ((max k (max m n₀) : ℕ) + 1 : ℝ)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by gcongr
        _ ≤ t := by simpa using hk.le
    have := (hconv (max k (max m n₀))).smul_mem_of_zero_mem
      (hmono ((le_max_right m n₀).trans (le_max_right k _)) h₀)
      (hmono ((le_max_left m n₀).trans (le_max_right k _)) hz) hn'
    rwa [smul_smul, div_mul_cancel₀ _ ht.ne'] at this
  obtain ⟨n, p, hp⟩ := nonempty_interior_of_iUnion_of_closed hB hU
  have hc : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
  let φ : E ≃ₜ E := Homeomorph.smulOfNeZero _ hc
  have hφ : B n = φ ⁻¹' C n := rfl
  rw [hφ, ← φ.preimage_interior] at hp
  obtain ⟨s, hs, m, hm⟩ := h (-(φ p))
  have hy : φ p ∈ interior (C (max n m)) := interior_mono (hmono (le_max_left _ _)) hp
  have hz : (0 : E) + s • ((0 : E) - φ p) ∈ C (max n m) := by
    simpa using hmono (le_max_right n m) hm
  exact ⟨max n m, (hconv _).openSegment_interior_self_subset_interior hy hz
    (mem_openSegment_add_smul_sub hs)⟩

/-- [BC, Proposition 6.12 (ii)][BC]: the core of a closed convex set in a Banach space is its
interior. The proof uses Baire's theorem (`ConvexAnalysis.exists_zero_mem_interior_of_monotone`). -/
theorem Convex.core_eq_interior_of_isClosed [CompleteSpace E] (hC : Convex ℝ C)
    (hcl : IsClosed C) : core C = interior C := by
  refine Subset.antisymm (fun x hx ↦ ?_) interior_subset_core
  obtain ⟨hxC, h⟩ := mem_core_iff.1 hx
  obtain ⟨-, hn⟩ := exists_zero_mem_interior_of_monotone (C := fun _ ↦ (x + ·) ⁻¹' C)
    monotone_const (fun _ ↦ hC.translate_preimage_right x)
    (fun _ ↦ hcl.preimage (by fun_prop)) fun z ↦
      let ⟨t, ht, hz⟩ := h z
      ⟨t, ht, 0, hz⟩
  have e : (x + ·) ⁻¹' C = Homeomorph.addLeft x ⁻¹' C := rfl
  rw [e, ← (Homeomorph.addLeft x).preimage_interior] at hn
  simpa using hn

variable [FiniteDimensional ℝ E]

/-- [BC, Proposition 6.12 (iii)][BC]: in finite dimension the core of a convex set is its
interior; with `ConvexAnalysis.mem_core_iff` this is [R, Corollary 6.4.1][R]. -/
theorem Convex.core_eq_interior (hC : Convex ℝ C) : core C = interior C := by
  refine Subset.antisymm (fun x hx ↦ ?_) interior_subset_core
  obtain ⟨hxC, h⟩ := mem_core_iff.1 hx
  have htop : Submodule.span ℝ (C - {x}) = ⊤ := eq_top_iff.2 fun z _ ↦
    conicalHull_subset_span (mem_conicalHull_sub_singleton.2 (h z))
  have hint : (interior C).Nonempty := by
    rw [(Convex.interior_nonempty_iff_affineSpan_eq_top hC),
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨x, hxC⟩,
      ← span_sub_singleton_eq_vectorSpan hxC, htop]
  rw [← Convex.core_eq_interior_of_nonempty_interior hC hint]
  exact hx

/-- In finite dimension the strong relative interior and the relative interior of [BC][BC]
coincide, since linear subspaces are closed. -/
theorem strongRelativeInterior_eq_algebraicRelativeInterior (C : Set E) :
    strongRelativeInterior C = algebraicRelativeInterior C := by
  ext x
  simp only [strongRelativeInterior, algebraicRelativeInterior, mem_ofPred_eq,
    (Submodule.span ℝ (C - {x})).isClosed_of_finiteDimensional.closure_eq]

/-- [BC, Fact 6.14 (i)][BC]: in finite dimension the relative interior of [BC][BC] of a convex set
is Mathlib's `intrinsicInterior`, the interior relative to the affine hull. -/
theorem Convex.algebraicRelativeInterior_eq_intrinsicInterior (hC : Convex ℝ C) :
    algebraicRelativeInterior C = intrinsicInterior ℝ C := by
  ext x
  rw [Convex.mem_algebraicRelativeInterior_iff hC, Convex.mem_intrinsicInterior_iff hC]

/-- [BC, Fact 6.14 (i)][BC]: in finite dimension the strong relative interior of a convex set is
Mathlib's `intrinsicInterior`. -/
theorem Convex.strongRelativeInterior_eq_intrinsicInterior (hC : Convex ℝ C) :
    strongRelativeInterior C = intrinsicInterior ℝ C := by
  rw [strongRelativeInterior_eq_algebraicRelativeInterior,
    Convex.algebraicRelativeInterior_eq_intrinsicInterior hC]

/-- [BC, Fact 6.14 (i)][BC]: in finite dimension the strong relative interior of a nonempty
convex set is nonempty. -/
theorem Convex.strongRelativeInterior_nonempty (hC : Convex ℝ C) (hne : C.Nonempty) :
    (strongRelativeInterior C).Nonempty := by
  rw [Convex.strongRelativeInterior_eq_intrinsicInterior hC]
  exact hne.intrinsicInterior hC

/-- [BC, Fact 6.14 (i)][BC]: in finite dimension the quasirelative interior of a convex set is
Mathlib's `intrinsicInterior`. -/
theorem Convex.quasiRelativeInterior_eq_intrinsicInterior (hC : Convex ℝ C) :
    quasiRelativeInterior C = intrinsicInterior ℝ C := by
  rw [← Convex.algebraicRelativeInterior_eq_intrinsicInterior hC]
  refine Subset.antisymm (fun x hx ↦ ?_) algebraicRelativeInterior_subset_quasiRelativeInterior
  obtain ⟨hxC, hx⟩ := hx
  set V := Submodule.span ℝ (C - {x})
  set K := conicalHull (C - {x})
  have hVcl : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
  have hK : Convex ℝ K := convex_conicalHull (hC.sub (convex_singleton x))
  rw [hVcl.closure_eq] at hx
  have hVri : (V : Set E) ⊆ intrinsicInterior ℝ (V : Set E) := fun z hz ↦
    (Convex.mem_intrinsicInterior_iff V.convex).2
      ⟨hz, fun y hy ↦ ⟨1, one_pos, V.add_mem hz (by simpa using V.sub_mem hz hy)⟩⟩
  have hVK : (V : Set E) ⊆ K := by
    have h1 : intrinsicInterior ℝ (V : Set E) = intrinsicInterior ℝ K := by
      rw [← hx, Convex.intrinsicInterior_closure hK]
    exact hVri.trans (h1 ▸ intrinsicInterior_subset)
  exact ⟨hxC, Subset.antisymm conicalHull_subset_span hVK⟩

end Normed

section Qualification

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {C : Set E} {D : Set F}

/-- [BC, Proposition 6.19 (i)][BC]: if `D - L C` is a closed linear subspace, then
`0 ∈ sri (D - L C)`. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_eq_submodule (L : E →L[ℝ] F)
    (V : Submodule ℝ F) (hV : IsClosed (V : Set F)) (h : D - L '' C = V) :
    (0 : F) ∈ strongRelativeInterior (D - L '' C) := by
  rw [h, strongRelativeInterior_submodule V hV]
  exact V.zero_mem

/-- For linear subspaces `C` and `D`, `D - L C` is the subspace `D + L C`. -/
theorem coe_sub_image_submodule (L : E →L[ℝ] F) (C : Submodule ℝ E) (D : Submodule ℝ F) :
    (D : Set F) - L '' C = ((D ⊔ C.map (L : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) := by
  have h : -(L '' (C : Set E)) = L '' C := by
    ext y
    simp only [Set.mem_neg, mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨-c, C.neg_mem hc, by rw [map_neg, h, neg_neg]⟩,
      fun ⟨c, hc, h⟩ ↦ ⟨-c, C.neg_mem hc, by rw [map_neg, h]⟩⟩
  rw [Submodule.coe_sup, Submodule.map_coe, ContinuousLinearMap.coe_coe, sub_eq_add_neg, h]

/-- [BC, Proposition 6.19 (ii) (a)][BC]: if `C` and `D` are linear subspaces and `D + L C` is
closed, then `0 ∈ sri (D - L C)`. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_isClosed_add (L : E →L[ℝ] F)
    (C : Submodule ℝ E) (D : Submodule ℝ F) (h : IsClosed ((D : Set F) + L '' C)) :
    (0 : F) ∈ strongRelativeInterior ((D : Set F) - L '' C) := by
  have e := coe_sub_image_submodule L C D
  refine zero_mem_strongRelativeInterior_sub_image_of_eq_submodule L _ ?_ e
  rwa [Submodule.coe_sup, Submodule.map_coe, ContinuousLinearMap.coe_coe]

/-- [BC, Proposition 6.19 (ii) (b)][BC], finite-dimensional case: if `C` and `D` are linear
subspaces, `D` is closed and `L C` is finite-dimensional, then `0 ∈ sri (D - L C)`. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_finiteDimensional_image (L : E →L[ℝ] F)
    (C : Submodule ℝ E) (D : Submodule ℝ F) (hD : IsClosed (D : Set F))
    [FiniteDimensional ℝ (C.map (L : E →ₗ[ℝ] F))] :
    (0 : F) ∈ strongRelativeInterior ((D : Set F) - L '' C) :=
  zero_mem_strongRelativeInterior_sub_image_of_eq_submodule L _
    (Submodule.isClosed_sup_finiteDimensional D _ hD) (coe_sub_image_submodule L C D)

/-- [BC, Proposition 6.19 (ii) (c)][BC], finite-dimensional case: if `C` and `D` are linear
subspaces, `D` is finite-dimensional and `L C` is closed, then `0 ∈ sri (D - L C)`. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_finiteDimensional (L : E →L[ℝ] F)
    (C : Submodule ℝ E) (D : Submodule ℝ F) [FiniteDimensional ℝ D]
    (hC : IsClosed (L '' C)) : (0 : F) ∈ strongRelativeInterior ((D : Set F) - L '' C) := by
  refine zero_mem_strongRelativeInterior_sub_image_of_eq_submodule L _ ?_
    (coe_sub_image_submodule L C D)
  rw [sup_comm]
  exact Submodule.isClosed_sup_finiteDimensional _ D (by
    rwa [Submodule.map_coe, ContinuousLinearMap.coe_coe])

/-- [BC, Proposition 6.19 (ii) (b)][BC], finite-codimensional case: if `C` and `D` are linear
subspaces and `L C` is closed and of finite codimension, then `0 ∈ sri (D - L C)`. [BC][BC] does
not ask `L C` to be closed; this is needed
(`ConvexAnalysis.zero_notMem_strongRelativeInterior_ker`), while `D` need not be closed. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_finiteDimensional_quotient_image
    (L : E →L[ℝ] F) (C : Submodule ℝ E) (D : Submodule ℝ F)
    [FiniteDimensional ℝ (F ⧸ C.map (L : E →ₗ[ℝ] F))] (hC : IsClosed (L '' C)) :
    (0 : F) ∈ strongRelativeInterior ((D : Set F) - L '' C) :=
  zero_mem_strongRelativeInterior_sub_image_of_eq_submodule L _
    (Submodule.isClosed_mono_of_finiteDimensional_quotient
      (by rwa [Submodule.map_coe, ContinuousLinearMap.coe_coe]) le_sup_right)
    (coe_sub_image_submodule L C D)

/-- [BC, Proposition 6.19 (ii) (c)][BC], finite-codimensional case: if `C` and `D` are linear
subspaces and `D` is closed and of finite codimension, then `0 ∈ sri (D - L C)`. [BC][BC] does not
ask `D` to be closed; this is needed (`ConvexAnalysis.zero_notMem_strongRelativeInterior_ker`),
while `L C` need not be closed. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_finiteDimensional_quotient
    (L : E →L[ℝ] F) (C : Submodule ℝ E) (D : Submodule ℝ F) [FiniteDimensional ℝ (F ⧸ D)]
    (hD : IsClosed (D : Set F)) : (0 : F) ∈ strongRelativeInterior ((D : Set F) - L '' C) :=
  zero_mem_strongRelativeInterior_sub_image_of_eq_submodule L _
    (Submodule.isClosed_mono_of_finiteDimensional_quotient hD le_sup_left)
    (coe_sub_image_submodule L C D)

/-- [BC, Proposition 6.19 (iii)][BC]: if `D` is a cone and `D - cone (L C)` is a closed linear
subspace, then `0 ∈ sri (D - L C)`. Neither `C` nor `D` needs to be convex. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_isCone (L : E →L[ℝ] F)
    (hD : ∀ t : ℝ, 0 < t → ∀ y ∈ D, t • y ∈ D) (V : Submodule ℝ F) (hV : IsClosed (V : Set F))
    (h : D - conicalHull (L '' C) = V) : (0 : F) ∈ strongRelativeInterior (D - L '' C) := by
  refine zero_mem_strongRelativeInterior_iff_exists_submodule.2
    ⟨V, hV, h ▸ sub_subset_sub_left subset_conicalHull, fun z hz ↦ ?_⟩
  rw [← SetLike.mem_coe, ← h] at hz
  obtain ⟨d, hd, w, hw, rfl⟩ := hz
  obtain ⟨s, hs, hsw⟩ := mem_conicalHull.1 hw
  exact ⟨s, hs, s • d, hD s hs d hd, s • w, hsw, (smul_sub s d w).symm⟩

/-- [BC, Proposition 6.19 (iv)][BC], corrected: if `C` is nonempty and convex and the span of
`L C - L C` (the direction of the affine hull of `L C`) is closed, then `0 ∈ sri (L C - L C)`.
[BC][BC] assumes that `span (L C)` is closed, which does not suffice
(`ConvexAnalysis.zero_notMem_strongRelativeInterior_sub_of_not_continuous`). -/
theorem zero_mem_strongRelativeInterior_image_sub_image (L : E →L[ℝ] F) (hC : Convex ℝ C)
    (hne : C.Nonempty) (hcl : IsClosed (Submodule.span ℝ (L '' C - L '' C) : Set F)) :
    (0 : F) ∈ strongRelativeInterior (L '' C - L '' C) :=
  (Convex.zero_mem_strongRelativeInterior_sub_self_iff (hC.linear_image (L : E →ₗ[ℝ] F))
    (hne.image L)).2 hcl

/-- [BC, Proposition 6.19 (vii)][BC], first case: if some point of `D` lies in the interior of
`L C`, then `0 ∈ sri (D - L C)`. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_mem_interior_image (L : E →L[ℝ] F)
    (h : (D ∩ interior (L '' C)).Nonempty) : (0 : F) ∈ strongRelativeInterior (D - L '' C) :=
  zero_mem_strongRelativeInterior_sub_of_mem_interior_right h

/-- [BC, Proposition 6.19 (vii)][BC], second case: if some point of `L C` lies in the interior of
`D`, then `0 ∈ sri (D - L C)`. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_mem_interior (L : E →L[ℝ] F)
    (h : (L '' C ∩ interior D).Nonempty) : (0 : F) ∈ strongRelativeInterior (D - L '' C) :=
  zero_mem_strongRelativeInterior_sub_of_mem_interior_left h

/-- [BC, Proposition 6.21 (i)][BC]: `0 ∈ sri (D - L C)` iff `0 ∈ sri (C × D - gra L)`. [BC][BC]
assumes `C` and `D` to be nonempty and convex; the proof does not need it. -/
theorem zero_mem_strongRelativeInterior_sub_image_iff_prod_sub_graph (L : E →L[ℝ] F) :
    (0 : F) ∈ strongRelativeInterior (D - L '' C) ↔ (0 : E × F) ∈
      strongRelativeInterior (C ×ˢ D - (LinearMap.graph (L : E →ₗ[ℝ] F) : Set (E × F))) := by
  rw [zero_mem_strongRelativeInterior_iff_exists_submodule,
    zero_mem_strongRelativeInterior_iff_exists_submodule]
  constructor
  · rintro ⟨V, hV, hDV, h⟩
    let P : E × F →L[ℝ] F :=
      ContinuousLinearMap.snd ℝ E F - L.comp (ContinuousLinearMap.fst ℝ E F)
    have hP : ∀ p : E × F, P p = p.2 - L p.1 := fun p ↦ rfl
    refine ⟨V.comap (P : E × F →ₗ[ℝ] F), hV.preimage P.continuous, ?_, fun p hp ↦ ?_⟩
    · rintro _ ⟨p, ⟨hc, hd⟩, q, hq, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff, ContinuousLinearMap.coe_coe] at hq
      rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, hP]
      refine hDV ⟨p.2, hd, L p.1, mem_image_of_mem L hc, ?_⟩
      simp only [Prod.snd_sub, Prod.fst_sub, map_sub, hq]
      abel
    · rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at hp
      obtain ⟨t, ht, d, hd, _, ⟨c, hc, rfl⟩, hdc⟩ := h _ hp
      refine ⟨t, ht, (c, d), ⟨hc, hd⟩, (c - t • p.1, L (c - t • p.1)),
        (LinearMap.mem_graph_iff _ _).2 rfl, Prod.ext (by simp) ?_⟩
      have hd' : d = t • P p + L c := by rw [← hdc, sub_add_cancel]
      simp only [Prod.snd_sub, Prod.smul_snd, hd', hP, map_sub, map_smul, smul_sub]
      abel
  · rintro ⟨W, hW, hCW, h⟩
    refine ⟨W.comap (ContinuousLinearMap.inr ℝ E F : F →ₗ[ℝ] E × F),
      hW.preimage (ContinuousLinearMap.inr ℝ E F).continuous, ?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨d, hd, _, ⟨c, hc, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact hCW ⟨(c, d), ⟨hc, hd⟩, (c, L c), (LinearMap.mem_graph_iff _ _).2 rfl,
        Prod.ext (by simp) (by simp)⟩
    · rw [Submodule.mem_comap] at hw
      obtain ⟨t, ht, ⟨c, d⟩, ⟨hc, hd⟩, ⟨x, y⟩, hxy, heq⟩ := h _ hw
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hxy
      have h1 : c - x = 0 := by simpa using congrArg Prod.fst heq
      have h2 : d - y = t • w := by simpa using congrArg Prod.snd heq
      rw [sub_eq_zero] at h1
      refine ⟨t, ht, d, hd, L c, mem_image_of_mem L hc, ?_⟩
      rw [← h2, show y = L x from hxy, h1]

/-- [BC, Proposition 6.19 (viii)][BC]: if `F` is finite-dimensional and the relative interiors of
the convex sets `D` and `L C` meet, then `0 ∈ sri (D - L C)`. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_intrinsicInterior [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (hC : Convex ℝ C) (hD : Convex ℝ D)
    (h : (intrinsicInterior ℝ D ∩ intrinsicInterior ℝ (L '' C)).Nonempty) :
    (0 : F) ∈ strongRelativeInterior (D - L '' C) := by
  have hLC : Convex ℝ (L '' C) := hC.linear_image (L : E →ₗ[ℝ] F)
  rw [Convex.strongRelativeInterior_eq_intrinsicInterior (hD.sub hLC),
    Convex.intrinsicInterior_sub hD hLC]
  obtain ⟨y, hyD, hyC⟩ := h
  exact ⟨y, hyD, y, hyC, sub_self y⟩

/-- [BC, Proposition 6.19 (x)][BC]: if `E` and `F` are finite-dimensional and `ri D` meets the
image of `ri C`, then `0 ∈ sri (D - L C)`. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_intrinsicInterior_image
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (L : E →L[ℝ] F) (hC : Convex ℝ C)
    (hD : Convex ℝ D) (h : (intrinsicInterior ℝ D ∩ L '' intrinsicInterior ℝ C).Nonempty) :
    (0 : F) ∈ strongRelativeInterior (D - L '' C) := by
  refine zero_mem_strongRelativeInterior_sub_image_of_intrinsicInterior L hC hD ?_
  have := Convex.intrinsicInterior_image_linearMap hC (L : E →ₗ[ℝ] F)
  rw [ContinuousLinearMap.coe_coe] at this
  rwa [this]

end Qualification

section EffectiveDomain

/-- For a real-valued function every point is a relative interior point of the domain. -/
theorem algebraicRelativeInterior_effectiveDomain_coe {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) : algebraicRelativeInterior (effectiveDomain fun x ↦ (f x : EReal)) = univ := by
  rw [show effectiveDomain (fun x ↦ (f x : EReal)) = univ from
    eq_univ_of_forall fun x ↦ EReal.coe_lt_top (f x), algebraicRelativeInterior_univ]

/-- A function that is bounded above near `x` is finite near `x`: `x ∈ int dom f`. -/
theorem mem_interior_effectiveDomain_of_eventually_le {α : Type*} [TopologicalSpace α]
    {f : α → EReal} {x : α} {M : ℝ} (h : ∀ᶠ z in 𝓝 x, f z ≤ M) :
    x ∈ interior (effectiveDomain f) :=
  mem_interior_iff_mem_nhds.2 (h.mono fun _ hz ↦ hz.trans_lt (EReal.coe_lt_top M))

/-- A function that is continuous at `x` with `f x < ⊤` is finite near `x`: `x ∈ int dom f`. -/
theorem mem_interior_effectiveDomain_of_continuousAt {α : Type*} [TopologicalSpace α]
    {f : α → EReal} {x : α} (hc : ContinuousAt f x) (hfx : f x < ⊤) :
    x ∈ interior (effectiveDomain f) :=
  mem_interior_iff_mem_nhds.2 (hc.eventually (gt_mem_nhds hfx))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → EReal}

/-- [BC, Proposition 15.5 (iv)][BC]: if `f` is continuous at a point `x ∈ dom g` with
`f x < ⊤`, then `0 ∈ sri (dom f - dom g)`. Neither convexity nor lower semicontinuity is
needed. -/
theorem zero_mem_strongRelativeInterior_effectiveDomain_sub_of_continuousAt {x : E}
    (hxg : x ∈ effectiveDomain g) (hfx : f x < ⊤) (hc : ContinuousAt f x) :
    (0 : E) ∈ strongRelativeInterior (effectiveDomain f - effectiveDomain g) :=
  zero_mem_strongRelativeInterior_sub_of_mem_interior_left
    ⟨x, hxg, mem_interior_effectiveDomain_of_continuousAt hc hfx⟩

/-- [BC, Proposition 15.24 (vii)][BC] in the form of the Fenchel–Rockafellar theorem: if
`x₀ ∈ dom f` and `g` is bounded above near `L x₀`, then `0 ∈ sri (dom g - L (dom f))`. Neither
convexity nor lower semicontinuity is needed. -/
theorem zero_mem_strongRelativeInterior_effectiveDomain_sub_image_of_eventually_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → EReal} (L : E →L[ℝ] F)
    {x₀ : E} {M : ℝ} (hx₀ : x₀ ∈ effectiveDomain f) (hg : ∀ᶠ z in 𝓝 (L x₀), g z ≤ M) :
    (0 : F) ∈ strongRelativeInterior (effectiveDomain g - L '' effectiveDomain f) :=
  zero_mem_strongRelativeInterior_sub_of_mem_interior_left
    ⟨L x₀, mem_image_of_mem L hx₀, mem_interior_effectiveDomain_of_eventually_le hg⟩

/-- [BC, Proposition 15.24 (vii)][BC]: if `g` is continuous at `L x₀` with `g (L x₀) < ⊤` for
some `x₀ ∈ dom f`, then `0 ∈ sri (dom g - L (dom f))`. Neither convexity nor lower
semicontinuity is needed. -/
theorem zero_mem_strongRelativeInterior_effectiveDomain_sub_image_of_continuousAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → EReal} (L : E →L[ℝ] F)
    {x₀ : E} (hx₀ : x₀ ∈ effectiveDomain f) (hg : g (L x₀) < ⊤) (hc : ContinuousAt g (L x₀)) :
    (0 : F) ∈ strongRelativeInterior (effectiveDomain g - L '' effectiveDomain f) :=
  zero_mem_strongRelativeInterior_sub_of_mem_interior_left
    ⟨L x₀, mem_image_of_mem L hx₀, mem_interior_effectiveDomain_of_continuousAt hc hg⟩

/-- [BC, Proposition 15.5 (v)][BC]: in finite dimension, if the relative interiors of the domains
of convex functions `f` and `g` meet, then `0 ∈ sri (dom f - dom g)`. -/
theorem zero_mem_strongRelativeInterior_effectiveDomain_sub_of_intrinsicInterior
    [FiniteDimensional ℝ E] (hf : ConvexFun f) (hg : ConvexFun g)
    (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) :
    (0 : E) ∈ strongRelativeInterior (effectiveDomain f - effectiveDomain g) := by
  have := zero_mem_strongRelativeInterior_sub_image_of_intrinsicInterior
    (ContinuousLinearMap.id ℝ E) hg.convex_effectiveDomain hf.convex_effectiveDomain
    (by simpa using h)
  simpa using this

end EffectiveDomain

section Counterexamples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kernel of a nonzero linear functional has codimension one. -/
theorem finrank_quotient_ker (φ : E →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    Module.finrank ℝ (E ⧸ LinearMap.ker φ) = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, φ a ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  have htop : LinearMap.range φ = ⊤ :=
    LinearMap.range_eq_top.2 fun y ↦ ⟨(y / φ a) • a, by simp [ha]⟩
  rw [(LinearMap.quotKerEquivRange φ).finrank_eq, htop, finrank_top, Module.finrank_self]

/-- The kernel of a discontinuous linear functional `φ`, a subspace of codimension one
(`ConvexAnalysis.finrank_quotient_ker`), does not contain `0` in its strong relative interior:
`cone (ker φ) = ker φ` is not closed. (It is its own relative interior,
`ConvexAnalysis.algebraicRelativeInterior_submodule`.) With `D = {0}`, `L = id` and `C = ker φ`
(or `D = ker φ`, `C = {0}`), it shows that the subspace of finite codimension in
[BC, Proposition 6.19 (ii) (b), (c)][BC] must be closed. -/
theorem zero_notMem_strongRelativeInterior_ker (φ : E →ₗ[ℝ] ℝ) (hφ : ¬ Continuous φ) :
    (0 : E) ∉ strongRelativeInterior (LinearMap.ker φ : Set E) := by
  intro h
  refine hφ ((LinearMap.continuous_iff_isClosed_ker φ).2
    (closure_subset_iff_isClosed.1 fun z hz ↦ ?_))
  obtain ⟨t, ht, hz'⟩ :=
    (zero_mem_strongRelativeInterior_iff.1 h).2 z (by rwa [Submodule.span_eq])
  have := (LinearMap.ker φ).smul_mem t⁻¹ hz'
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- **[BC, Proposition 6.19 (iv)][BC] fails as stated**: for a discontinuous linear functional
`φ`, the hyperplane `D = {φ = 1}` is nonempty and convex with `span D = H` (closed), but
`0 ∉ sri (D - D)`, since `D - D = ker φ`. So `D = L C` with `C = D`, `L = id` satisfies the
hypotheses of (iv) and not its conclusion. The corrected condition, closedness of
`span (D - D)`, is `ConvexAnalysis.zero_mem_strongRelativeInterior_image_sub_image`. -/
theorem zero_notMem_strongRelativeInterior_sub_of_not_continuous (φ : E →ₗ[ℝ] ℝ)
    (hφ : ¬ Continuous φ) :
    Convex ℝ (φ ⁻¹' {1}) ∧ (φ ⁻¹' {1}).Nonempty ∧ Submodule.span ℝ (φ ⁻¹' {1}) = ⊤ ∧
      (0 : E) ∉ strongRelativeInterior (φ ⁻¹' {1} - φ ⁻¹' {1}) := by
  have hne : φ ≠ 0 := by rintro rfl; exact hφ (continuous_zero : Continuous (0 : E → ℝ))
  obtain ⟨a, ha⟩ : ∃ a, φ a ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  set d := (φ a)⁻¹ • a
  have hd : φ d = 1 := by simp [d, ha]
  have hsub : φ ⁻¹' {1} - φ ⁻¹' {1} = (LinearMap.ker φ : Set E) := by
    ext w
    simp only [Set.mem_sub, mem_preimage, mem_singleton_iff, SetLike.mem_coe, LinearMap.mem_ker]
    refine ⟨fun ⟨x, hx, y, hy, h⟩ ↦ by rw [← h, map_sub, hx, hy, sub_self], fun h ↦
      ⟨d + w, by simp [hd, h], d, hd, add_sub_cancel_left d w⟩⟩
  refine ⟨(convex_singleton (1 : ℝ)).linear_preimage φ, ⟨d, hd⟩, eq_top_iff.2 fun z _ ↦ ?_,
    hsub ▸ zero_notMem_strongRelativeInterior_ker φ hφ⟩
  have hdS : d ∈ Submodule.span ℝ (φ ⁻¹' {1}) := Submodule.subset_span hd
  have hk : z - φ z • d ∈ Submodule.span ℝ (φ ⁻¹' {1}) := by
    have h1 : d + (z - φ z • d) ∈ Submodule.span ℝ (φ ⁻¹' {1}) :=
      Submodule.subset_span (by simp [hd])
    simpa using Submodule.sub_mem _ h1 hdS
  simpa using Submodule.add_mem _ hk (Submodule.smul_mem _ (φ z) hdS)

/-- Every real normed space with a linearly independent sequence of vectors carries a
discontinuous linear functional: one with `φ (v n) = n ‖v n‖`, extended from the span of the
`v n`. -/
theorem exists_not_continuous_of_linearIndependent {v : ℕ → E} (hv : LinearIndependent ℝ v) :
    ∃ φ : E →ₗ[ℝ] ℝ, ¬ Continuous φ := by
  let b := Module.Basis.span hv
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.constr ℝ fun n : ℕ ↦ n * ‖v n‖)
  have hφv : ∀ n, φ (v n) = n * ‖v n‖ := fun n ↦ by
    have := congrArg (fun g : _ →ₗ[ℝ] ℝ ↦ g (b n)) hφ
    rw [Module.Basis.constr_basis] at this
    simpa [b, Module.Basis.span_apply] using this
  refine ⟨φ, fun hc ↦ ?_⟩
  let Φ : E →L[ℝ] ℝ := ⟨φ, hc⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖Φ‖
  have hv0 : 0 < ‖v n‖ := norm_pos_iff.2 (hv.ne_zero n)
  have h1 : ‖Φ (v n)‖ ≤ ‖Φ‖ * ‖v n‖ := Φ.le_opNorm _
  have h2 : Φ (v n) = n * ‖v n‖ := hφv n
  rw [h2, norm_mul, Real.norm_natCast, norm_norm] at h1
  nlinarith

/-- Every infinite-dimensional real normed space carries a discontinuous linear functional. -/
theorem exists_not_continuous_of_not_finiteDimensional (h : ¬ FiniteDimensional ℝ E) :
    ∃ φ : E →ₗ[ℝ] ℝ, ¬ Continuous φ := by
  let b := Module.Basis.ofVectorSpace ℝ E
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℝ E) := by
    refine not_finite_iff_infinite.1 fun hfin ↦ h ?_
    exact Module.Finite.of_basis b
  let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ E)
  exact exists_not_continuous_of_linearIndependent (b.linearIndependent.comp e e.injective)

end Counterexamples

end ConvexAnalysis
