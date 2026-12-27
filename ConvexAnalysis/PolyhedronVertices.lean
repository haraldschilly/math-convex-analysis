/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ConcaveMinimization
public import ConvexAnalysis.PolyhedralSet
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Vertices of polyhedra and minima of concave functions on unbounded sets

A concave function on a polytope attains its minimum at a vertex. This file proves the same for
unbounded polyhedra `P = {x | ∀ k, a k x ≤ β k}`, given by finitely many linear functionals `a k`
on a real vector space: if `P` contains no line and the function is bounded below on `P`, the
minimum is attained, and it is attained at a vertex. Horst and Tuy use this principle in
[HT, Chapters VIII, IX][HT], for bilinear programs and complementarity problems, whose feasible sets
may be unbounded.

## Main statements

* `ConvexAnalysis.mem_extremePoints_polyhedron_iff`: the **vertices** of `P` are the points whose
  active constraints determine them.
* `ConvexAnalysis.finite_extremePoints_polyhedron`, `ConvexAnalysis.finite_extremePoints_lp_le`:
  there are finitely many; `ConvexAnalysis.IsPolyhedralSet.finite_extremePoints` for polyhedral
  sets.
* `ConvexAnalysis.extremePoints_convexHull_add_hull_subset`: the extreme points of `conv V + cone U`
  are in `V`.

* `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn_polyhedron`: **the minimum of a
  concave function on a polyhedron** [R, Corollary 32.3.4][R], with
  `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_le_polyhedron`: below every point there is a
  vertex.
* `ConvexAnalysis.bddBelow_image_polyhedron_iff`, `ConvexAnalysis.bddBelow_image_lp_le_iff`: a
  linear functional is bounded below on a polyhedron if and only if it is nonnegative on the
  recession cone.
* `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn_lp`,
  `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn_lp_le`: the forms for
  `{x | x ≥ 0, A x = b}` and `{x | x ≥ 0, A x ≤ b}`.
* `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn_of_isCompact_inter`: a concave function
  that attains its minimum on a closed convex set, for example in the nonnegative orthant, attains
  it at an extreme point ([R, Corollary 32.3.1][R] for such sets).

## Implementation notes

* The proof moves from `x ∈ P` to a point with more active constraints and no larger value, as long
  as `x` is not a vertex: along a direction in the kernel of the active functionals the points of
  `P` form a segment or a half-line; on a segment concavity gives an end point that is not worse,
  and on a half-line a concave function that is bounded below is smallest at the end point. It needs
  neither continuity nor the representation of `P` by extreme points and directions
  (Minkowski–Weyl), from which [R] derives the result.
* The space need not be finite-dimensional, but the absence of lines forces this, since otherwise
  finitely many functionals have a common zero `v ≠ 0`.
* `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn_of_isCompact_inter` assumes a linear
  functional with compact sublevel sets instead of the absence of lines; this avoids Klee's
  theorem.
* `ConvexAnalysis.mem_extremePoints_lp_iff` characterizes the vertices in standard form by linearly
  independent columns.
* Mathlib has no extreme points of polyhedra given by inequalities, and no open Mathlib pull request
  adds them (searched on 2026-12-22 for "extreme points polyhedron", "polyhedron vertices",
  "Minkowski-Weyl", "concave minimization"). ReasBook proves [R, Corollary 32.3.4][R] for its own
  polyhedral sets in `Fin n → ℝ`; its proof was not used. ReasBook also characterizes the vertices
  of `{x | A x ≤ b}` by linearly independent active constraints (Conforti, Cornuéjols, Zambelli,
  *Integer Programming*, Theorem 3.34; branch `v4.30.0`).

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Sections 19 and 32.
* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996,
  Chapters I and IX.

## Tags

polyhedron, vertex, extreme point, concave minimization, active constraint, linear programming
-/

@[expose] public section

open scoped Pointwise
open Set Filter Topology

namespace ConvexAnalysis

/-! ### Vertices of polyhedra -/

section Polyhedron

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}

/-- A function that is concave on a set containing the half-line `y + s d`, `s ≥ 0`, and bounded
below on this half-line does not fall below its value at the end point `y` there. For a function
that is concave on the whole space, `ConvexAnalysis.ConcaveOn.le_apply_add_of_forall_le` gives this
for the direction `d` from every point. -/
theorem ConcaveOn.le_apply_add_smul_of_forall_le {C : Set E} (hf : ConcaveOn ℝ C f) {y d : E}
    (hray : ∀ s : ℝ, 0 ≤ s → y + s • d ∈ C) {m : ℝ} (hm : ∀ s : ℝ, 0 ≤ s → m ≤ f (y + s • d))
    {t : ℝ} (ht : 0 ≤ t) : f y ≤ f (y + t • d) := by
  by_contra! hlt
  have hy : y ∈ C := by simpa using hray 0 le_rfl
  have ht0 : 0 < t := by
    rcases ht.eq_or_lt with rfl | h
    · simp at hlt
    · exact h
  -- the point `y + t d` divides the segment from `y` to `y + s d` in the ratio `t : s - t`
  have key : ∀ s : ℝ, t ≤ s → (s - t) * (f y - f (y + t • d)) ≤ t * (f (y + t • d) - m) := by
    intro s hs
    have hs0 : 0 < s := ht0.trans_le hs
    have h := hf.2 hy (hray s hs0.le) (div_nonneg (sub_nonneg.2 hs) hs0.le)
      (div_nonneg ht0.le hs0.le) (by field_simp; ring)
    have he : ((s - t) / s) • y + (t / s) • (y + s • d) = y + t • d := by
      rw [smul_add, ← add_assoc, ← add_smul, smul_smul,
        show (s - t) / s + t / s = 1 by field_simp; ring, one_smul,
        div_mul_cancel₀ _ hs0.ne']
    rw [he] at h
    have hms := hm s hs0.le
    have h' : (s - t) * f y + t * f (y + s • d) ≤ s * f (y + t • d) := by
      have := mul_le_mul_of_nonneg_left h hs0.le
      simp only [smul_eq_mul] at this
      calc _ = s * ((s - t) / s * f y + t / s * f (y + s • d)) := by field_simp
        _ ≤ _ := this
    nlinarith [mul_le_mul_of_nonneg_left hms ht0.le]
  have hδ : 0 < f y - f (y + t • d) := sub_pos.2 hlt
  have h := key (t + (t * (f (y + t • d) - m) / (f y - f (y + t • d)) + 1))
    (by
      have := div_nonneg (mul_nonneg ht0.le
        (sub_nonneg.2 (hm t ht0.le))) hδ.le
      linarith)
  rw [add_sub_cancel_left, add_mul, div_mul_cancel₀ _ hδ.ne'] at h
  linarith

variable {κ : Type*} {a : κ → E →ₗ[ℝ] ℝ} {β : κ → ℝ} {x : E}

/-- **Vertices of a polyhedron** `P = {x | ∀ k, a k x ≤ β k}`: a point of `P` is an extreme point if
and only if `0` is the only common zero of the functionals of its active constraints, the `a k` with
`a k x = β k` ([R, Section 19][R]: the vertices are the points of `P` determined by a linearly
independent system of active constraints). -/
theorem mem_extremePoints_polyhedron_iff [Finite κ] :
    x ∈ {x | ∀ k, a k x ≤ β k}.extremePoints ℝ ↔
      (∀ k, a k x ≤ β k) ∧ ∀ v, (∀ k, a k x = β k → a k v = 0) → v = 0 := by
  constructor
  · intro hx
    refine ⟨hx.1, fun v hv ↦ ?_⟩
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ k, a k (x + t • v) ≤ β k := by
      rw [eventually_all]
      intro k
      rcases (hx.1 k).eq_or_lt with h | h
      · exact .of_forall fun t ↦ by simp [h, hv k h]
      · have hc : ContinuousAt (fun t : ℝ ↦ a k (x + t • v)) 0 := by
          simp only [map_add, map_smul, smul_eq_mul]
          fun_prop
        exact (hc.eventually_lt_const (by simpa using h)).mono fun t ht ↦ ht.le
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have h1 := hball (y := ε / 2) (by simp [abs_of_pos hε]; linarith)
    have h2 := hball (y := -(ε / 2)) (by simp [abs_of_pos hε]; linarith)
    have := hx.2 h1 h2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h3 : (ε / 2) • v = 0 := by simpa using this
    exact (smul_eq_zero.1 h3).resolve_left (by positivity)
  · rintro ⟨hx, hv⟩
    refine mem_extremePoints.2 ⟨hx, fun y hy z hz hxyz ↦ ?_⟩
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hxyz
    have hyz : y - z = 0 := by
      refine hv _ fun k hk ↦ ?_
      have hyk := hy k
      have hzk := hz k
      have hβ : p * β k + q * β k = β k := by rw [← add_mul, hpq, one_mul]
      simp only [map_add, map_smul, smul_eq_mul] at hk
      have e1 : a k y = β k := by
        by_contra hne
        have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hyk hne) hp
        have := mul_le_mul_of_nonneg_left hzk hq.le
        linarith
      have e2 : a k z = β k := by
        by_contra hne
        have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hzk hne) hq
        rw [e1] at hk
        linarith
      simp [e1, e2]
    obtain rfl := sub_eq_zero.1 hyz
    simp [← add_smul, hpq]

/-- A polyhedron has finitely many extreme points: each is determined by its active constraints
([R, Corollary 19.1.1][R], for the extreme points). -/
theorem finite_extremePoints_polyhedron [Finite κ] (a : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ) :
    ({x | ∀ k, a k x ≤ β k}.extremePoints ℝ).Finite := by
  refine Set.Finite.of_finite_image (f := fun x ↦ {k | a k x = β k}) (toFinite _) ?_
  intro x hx y hy hxy
  refine sub_eq_zero.1 ((mem_extremePoints_polyhedron_iff.1 hx).2 _ fun k hk ↦ ?_)
  have hk' : k ∈ {k | a k y = β k} := by
    have : k ∈ {k | a k x = β k} := hk
    simpa only [← show {k | a k x = β k} = {k | a k y = β k} from hxy] using this
  rw [map_sub, hk, show a k y = β k from hk', sub_self]

/-- A polyhedral set has finitely many extreme points, part of [R, Corollary 19.1.1][R], in every
dimension. The statement of the book on extreme directions is not formalized. -/
theorem IsPolyhedralSet.finite_extremePoints [TopologicalSpace E] {C : Set E}
    (hC : IsPolyhedralSet C) : (C.extremePoints ℝ).Finite := by
  obtain ⟨n, c, d, rfl⟩ := hC
  exact finite_extremePoints_polyhedron (fun j ↦ (c j : E →ₗ[ℝ] ℝ)) d

/-- **The extreme points of a set given by generators** are among the points `V`. No finiteness is
needed. -/
theorem extremePoints_convexHull_add_hull_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V U : Set E) : (convexHull ℝ V + (PointedCone.hull ℝ U : Set E)).extremePoints ℝ ⊆ V := by
  rintro _ ⟨⟨v, hv, u, hu, rfl⟩, hext⟩
  have hsub : ∀ w ∈ convexHull ℝ V, w ∈ convexHull ℝ V + (PointedCone.hull ℝ U : Set E) :=
    fun w hw ↦ ⟨w, hw, 0, zero_mem _, add_zero w⟩
  -- `v + u` is the midpoint of `v` and `v + 2 u`
  have h : v = v + u := hext (hsub v hv) ⟨v, hv, u + u, add_mem hu hu, rfl⟩
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  simp only [← h] at hext ⊢
  exact extremePoints_convexHull_subset ⟨hv, fun x hx y hy hxy ↦ hext (hsub x hx) (hsub y hy) hxy⟩

/-- One step along `v`: if the active functionals at `x ∈ P` vanish at `v` and some `a k v` is
positive, then the last point of `P` on the half-line from `x` along `v` has more active
constraints than `x`. -/
theorem exists_pos_add_smul_mem_polyhedron [Finite κ] {v : E} (hx : ∀ k, a k x ≤ β k)
    (hv : ∀ k, a k x = β k → a k v = 0) (hpos : ∃ k, 0 < a k v) :
    ∃ t : ℝ, 0 < t ∧ (∀ k, a k (x + t • v) ≤ β k) ∧
      {k | a k x = β k} ⊂ {k | a k (x + t • v) = β k} := by
  obtain ⟨k₀, hk₀, hmin⟩ := (toFinite {k | 0 < a k v}).exists_minimalFor
    (fun k ↦ (β k - a k x) / a k v) _ hpos
  have hmin' : ∀ k, 0 < a k v → (β k₀ - a k₀ x) / a k₀ v ≤ (β k - a k x) / a k v := by
    intro k hk
    rcases le_total ((β k₀ - a k₀ x) / a k₀ v) ((β k - a k x) / a k v) with h | h
    · exact h
    · exact hmin hk h
  have hlt : a k₀ x < β k₀ :=
    (hx k₀).lt_of_ne fun h ↦ (hk₀ : 0 < a k₀ v).ne' (hv k₀ h)
  refine ⟨(β k₀ - a k₀ x) / a k₀ v, div_pos (sub_pos.2 hlt) hk₀, fun k ↦ ?_, ?_⟩
  · rw [map_add, map_smul, smul_eq_mul]
    rcases le_or_gt (a k v) 0 with h | h
    · have h' : (β k₀ - a k₀ x) / a k₀ v * a k v ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_pos (sub_pos.2 hlt) hk₀).le h
      linarith [hx k]
    · have := (le_div_iff₀ h).1 (hmin' k h)
      linarith
  · refine ⟨fun k hk ↦ ?_, fun h ↦ hlt.ne (h ?_)⟩
    · simp [show a k x = β k from hk, hv k hk]
    · change a k₀ (x + _ • v) = β k₀
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hk₀ : 0 < a k₀ v).ne']
      ring

/-- **Moving to a point with more active constraints**: let `v` be a direction in the face of `x` in
which the polyhedron can be left both ways. One of the two exit points has no larger value of a
concave function, and more active constraints. -/
theorem ConcaveOn.exists_ssubset_active_apply_le [Finite κ]
    (hf : ConcaveOn ℝ {x | ∀ k, a k x ≤ β k} f) (hx : ∀ k, a k x ≤ β k) {v : E}
    (hv : ∀ k, a k x = β k → a k v = 0) (hp : ∃ k, 0 < a k v) (hq : ∃ k, 0 < a k (-v)) :
    ∃ t : ℝ, (∀ k, a k (x + t • v) ≤ β k) ∧
      {k | a k x = β k} ⊂ {k | a k (x + t • v) = β k} ∧ f (x + t • v) ≤ f x := by
  obtain ⟨t, ht, hfeas, hsub⟩ := exists_pos_add_smul_mem_polyhedron hx hv hp
  obtain ⟨s, hs, hfeas', hsub'⟩ := exists_pos_add_smul_mem_polyhedron hx (v := -v)
    (fun k hk ↦ by rw [map_neg, hv k hk, neg_zero]) hq
  have hmem : x ∈ segment ℝ (x + t • v) (x + s • -v) := by
    refine ⟨s / (s + t), t / (s + t), by positivity, by positivity, by field_simp, ?_⟩
    have : s / (s + t) * t = t / (s + t) * s := by ring
    rw [smul_add, smul_add, smul_smul, smul_smul, this, add_add_add_comm, ← add_smul,
      ← smul_add, add_neg_cancel, smul_zero, add_zero, ← add_div, div_self (by positivity),
      one_smul]
  rcases min_le_iff.1 (hf.min_le_of_mem_segment hfeas hfeas' hmem) with h | h
  · exact ⟨t, hfeas, hsub, h⟩
  · simp only [smul_neg, ← neg_smul] at hfeas' hsub' h
    exact ⟨-s, hfeas', hsub', h⟩

/-- **Every value of a concave function on a line-free polyhedron is at least the value at some
vertex**, if the function is bounded below on the polyhedron. The polyhedron
`P = {x | ∀ k, a k x ≤ β k}` contains no line if and only if the `a k` have no common zero other
than `0`. -/
theorem ConcaveOn.exists_mem_extremePoints_le_polyhedron [Finite κ]
    (hf : ConcaveOn ℝ {x | ∀ k, a k x ≤ β k} f) (hb : BddBelow (f '' {x | ∀ k, a k x ≤ β k}))
    (hline : ∀ v, (∀ k, a k v = 0) → v = 0) (hx : ∀ k, a k x ≤ β k) :
    ∃ v ∈ {x | ∀ k, a k x ≤ β k}.extremePoints ℝ, f v ≤ f x := by
  induction hn : {k | a k x = β k}ᶜ.ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hext : ∀ v, (∀ k, a k x = β k → a k v = 0) → v = 0
  · exact ⟨x, mem_extremePoints_polyhedron_iff.2 ⟨hx, hext⟩, le_rfl⟩
  push Not at hext
  obtain ⟨v, hv, hv0⟩ := hext
  -- it suffices to find a feasible point with more active constraints and no larger value
  suffices h : ∃ y, (∀ k, a k y ≤ β k) ∧ {k | a k x = β k} ⊂ {k | a k y = β k} ∧ f y ≤ f x by
    obtain ⟨y, hy, hsub, hle⟩ := h
    obtain ⟨w, hw, hwy⟩ := ih _ (hn ▸ ncard_lt_ncard (compl_lt_compl_iff_lt.2 hsub)) hy rfl
    exact ⟨w, hw, hwy.trans hle⟩
  have hv' : ∀ k, a k x = β k → a k (-v) = 0 := fun k hk ↦ by rw [map_neg, hv k hk, neg_zero]
  -- a half-line in one direction: the value at its end point is not larger
  have hhalf : ∀ w : E, (∀ k, a k x = β k → a k w = 0) → (∃ k, 0 < a k w) →
      (∀ k, 0 ≤ a k w) → ∃ y, (∀ k, a k y ≤ β k) ∧
        {k | a k x = β k} ⊂ {k | a k y = β k} ∧ f y ≤ f x := by
    intro w hw hpos hnn
    obtain ⟨t, ht, hfeas, hsub⟩ := exists_pos_add_smul_mem_polyhedron hx hw hpos
    refine ⟨_, hfeas, hsub, ?_⟩
    have hray : ∀ s : ℝ, 0 ≤ s → x + t • w + s • -w ∈ {x | ∀ k, a k x ≤ β k} := fun s hs k ↦ by
      have h1 := hfeas k
      have h2 := mul_nonneg hs (hnn k)
      rw [map_add, map_smul, map_neg, smul_eq_mul]
      linarith
    obtain ⟨m, hm⟩ := hb
    have := ConcaveOn.le_apply_add_smul_of_forall_le hf hray
      (fun s hs ↦ hm (mem_image_of_mem _ (hray s hs))) ht.le
    simpa using this
  by_cases hp : ∃ k, 0 < a k v
  · by_cases hq : ∃ k, 0 < a k (-v)
    · obtain ⟨t, h⟩ := ConcaveOn.exists_ssubset_active_apply_le hf hx hv hp hq
      exact ⟨_, h⟩
    · push Not at hq
      exact hhalf v hv hp fun k ↦ by simpa using hq k
  · push Not at hp
    refine hhalf (-v) hv' ?_ fun k ↦ by simpa using hp k
    by_contra! hq
    exact hv0 (hline v fun k ↦ le_antisymm (hp k) (by simpa using hq k))

/-- **Minimum of a concave function on a polyhedron** [R, Corollary 32.3.4][R]: a concave function
that is bounded below on a nonempty polyhedron without lines attains its minimum there at an extreme
point. No continuity is needed. -/
theorem ConcaveOn.exists_mem_extremePoints_isMinOn_polyhedron [Finite κ]
    (hf : ConcaveOn ℝ {x | ∀ k, a k x ≤ β k} f) (hb : BddBelow (f '' {x | ∀ k, a k x ≤ β k}))
    (hline : ∀ v, (∀ k, a k v = 0) → v = 0) (hne : {x | ∀ k, a k x ≤ β k}.Nonempty) :
    ∃ v ∈ {x | ∀ k, a k x ≤ β k}.extremePoints ℝ, IsMinOn f {x | ∀ k, a k x ≤ β k} v := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨w, hw, -⟩ := ConcaveOn.exists_mem_extremePoints_le_polyhedron hf hb hline hx
  obtain ⟨v, hv, hmin⟩ := (finite_extremePoints_polyhedron a β).exists_minimalFor f _ ⟨w, hw⟩
  refine ⟨v, hv, isMinOn_iff.2 fun y hy ↦ ?_⟩
  obtain ⟨u, hu, huy⟩ := ConcaveOn.exists_mem_extremePoints_le_polyhedron hf hb hline hy
  refine le_trans ?_ huy
  rcases le_total (f v) (f u) with h | h
  · exact h
  · exact hmin hu h

/-- **A linear functional is bounded below on a nonempty polyhedron** `{x | ∀ k, a k x ≤ β k}` if
and only if it is nonnegative on the recession cone `{u | ∀ k, a k u ≤ 0}` (from Farkas' lemma). -/
theorem bddBelow_image_polyhedron_iff [Finite κ] (hne : {x | ∀ k, a k x ≤ β k}.Nonempty)
    (ℓ : E →ₗ[ℝ] ℝ) :
    BddBelow (ℓ '' {x | ∀ k, a k x ≤ β k}) ↔ ∀ u, (∀ k, a k u ≤ 0) → 0 ≤ ℓ u := by
  have := Fintype.ofFinite κ
  constructor
  · intro hb u hu
    obtain ⟨z, hz⟩ := hne
    have hray : ∀ s : ℝ, 0 ≤ s → z + s • u ∈ {x | ∀ k, a k x ≤ β k} := fun s hs k ↦ by
      have h1 := mul_nonpos_of_nonneg_of_nonpos hs (hu k)
      have h2 : a k z ≤ β k := hz k
      rw [map_add, map_smul, smul_eq_mul]
      linarith
    obtain ⟨m, hm⟩ := hb
    have h := ConcaveOn.le_apply_add_smul_of_forall_le (ℓ.concaveOn (convex_setOf_forall_le a β))
      hray (fun s hs ↦ hm (mem_image_of_mem _ (hray s hs))) zero_le_one
    rw [one_smul, map_add] at h
    linarith
  · intro h
    obtain ⟨lam, hlam, hsum, -⟩ := exists_nonneg_sum_smul_eq_of_forall_le a 0 ⟨0, by simp⟩
      (ℓ₀ := -ℓ) (δ := 0) fun u hu ↦ by simpa using h u hu
    refine ⟨-∑ k, lam k * β k, forall_mem_image.2 fun y hy ↦ ?_⟩
    have h1 : -ℓ y = ∑ k, lam k * a k y := by
      rw [← LinearMap.neg_apply, ← hsum]
      simp
    have h2 : ∑ k, lam k * a k y ≤ ∑ k, lam k * β k :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy k) (hlam k)
    linarith

/-! ### Matrix forms -/

section Matrix

open Matrix

variable {m n : Type*} [Fintype n] [Finite m] {A : Matrix m n ℝ} {b : m → ℝ} {g : (n → ℝ) → ℝ}

omit [Finite m] in
/-- The polyhedron `{x | x ≥ 0, A x ≤ b}` in the form `{x | ∀ k, a k x ≤ β k}`. -/
private theorem setOf_nonneg_mulVec_le_eq (A : Matrix m n ℝ) (b : m → ℝ) :
    {x | 0 ≤ x ∧ A *ᵥ x ≤ b} = {x | ∀ k, (Sum.elim (fun j ↦ -LinearMap.proj j)
      (fun i ↦ LinearMap.proj i ∘ₗ A.mulVecLin) : n ⊕ m → (n → ℝ) →ₗ[ℝ] ℝ) k x ≤
        (Sum.elim 0 b : n ⊕ m → ℝ) k} := by
  ext x
  simp [Pi.le_def]

/-- The polyhedron `{x | x ≥ 0, A x ≤ b}` has finitely many extreme points. -/
theorem finite_extremePoints_lp_le (A : Matrix m n ℝ) (b : m → ℝ) :
    ({x | 0 ≤ x ∧ A *ᵥ x ≤ b}.extremePoints ℝ).Finite := by
  rw [setOf_nonneg_mulVec_le_eq]
  exact finite_extremePoints_polyhedron _ _

/-- A linear functional is bounded below on a nonempty polyhedron `{x | x ≥ 0, A x ≤ b}` if and only
if it is nonnegative at all `u ≥ 0` with `A u ≤ 0`. -/
theorem bddBelow_image_lp_le_iff (hne : {x | 0 ≤ x ∧ A *ᵥ x ≤ b}.Nonempty) (c : n → ℝ) :
    BddBelow ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) ↔ ∀ u, 0 ≤ u → A *ᵥ u ≤ 0 → 0 ≤ c ⬝ᵥ u := by
  rw [setOf_nonneg_mulVec_le_eq] at hne ⊢
  have h := bddBelow_image_polyhedron_iff hne (dotProductBilin ℝ ℝ c)
  refine h.trans (forall_congr' fun u ↦ ?_)
  simp [Pi.le_def, dotProductBilin]

/-- The minimum of a concave function on the polyhedron `{x | x ≥ 0, A x ≤ b}`, the form of the
constraints in [HT, Chapter IX][HT]: if the function is bounded below there and the polyhedron is
nonempty, the minimum is attained at a vertex. -/
theorem ConcaveOn.exists_mem_extremePoints_isMinOn_lp_le
    (hf : ConcaveOn ℝ {x | 0 ≤ x ∧ A *ᵥ x ≤ b} g) (hb : BddBelow (g '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}))
    (hne : {x | 0 ≤ x ∧ A *ᵥ x ≤ b}.Nonempty) :
    ∃ v ∈ {x | 0 ≤ x ∧ A *ᵥ x ≤ b}.extremePoints ℝ, IsMinOn g {x | 0 ≤ x ∧ A *ᵥ x ≤ b} v := by
  have h := setOf_nonneg_mulVec_le_eq A b
  rw [h] at hf hb hne ⊢
  refine ConcaveOn.exists_mem_extremePoints_isMinOn_polyhedron hf hb (fun v hv ↦ ?_) hne
  funext j
  simpa using hv (.inl j)

/-- The minimum of a concave function on the polyhedron `{x | x ≥ 0, A x = b}` in standard form: if
the function is bounded below there and the polyhedron is nonempty, the minimum is attained at a
vertex. The vertices are the feasible points with linearly independent support columns
(`ConvexAnalysis.mem_extremePoints_lp_iff`), and the basic feasible points if `A` has full row rank
(`ConvexAnalysis.mem_extremePoints_lp_iff_exists_isLPBasis`). -/
theorem ConcaveOn.exists_mem_extremePoints_isMinOn_lp
    (hf : ConcaveOn ℝ {x | 0 ≤ x ∧ A *ᵥ x = b} g) (hb : BddBelow (g '' {x | 0 ≤ x ∧ A *ᵥ x = b}))
    (hne : {x | 0 ≤ x ∧ A *ᵥ x = b}.Nonempty) :
    ∃ v ∈ {x | 0 ≤ x ∧ A *ᵥ x = b}.extremePoints ℝ, IsMinOn g {x | 0 ≤ x ∧ A *ᵥ x = b} v := by
  have h : {x | 0 ≤ x ∧ A *ᵥ x = b} =
      {x | 0 ≤ x ∧ (Matrix.fromRows A (-A)) *ᵥ x ≤ Sum.elim b (-b)} := by
    ext x
    simp only [mem_ofPred_eq, and_congr_right_iff, fromRows_mulVec, neg_mulVec, Pi.le_def,
      Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_le_neg_iff, funext_iff]
    exact fun _ ↦ ⟨fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ (h i).ge⟩,
      fun h i ↦ le_antisymm (h.1 i) (h.2 i)⟩
  rw [h] at hf hb hne ⊢
  exact ConcaveOn.exists_mem_extremePoints_isMinOn_lp_le hf hb hne

end Matrix

end Polyhedron

/-! ### Closed sets that may be unbounded -/

section Closed

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {M C : Set E} {f : E → ℝ}

/-- A nonempty set `M` on which a continuous linear functional `ℓ` has compact sublevel sets has an
extreme point. An example is a nonempty closed subset of the nonnegative orthant of `ℝⁿ`, with
`ℓ x = ∑ x i`. Convexity of `M` is not needed. -/
theorem exists_mem_extremePoints_of_isCompact_inter (ℓ : E →L[ℝ] ℝ)
    (hℓ : ∀ c, IsCompact (M ∩ {x | ℓ x ≤ c})) (hne : M.Nonempty) : ∃ x, x ∈ M.extremePoints ℝ := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨z, hz, hmin⟩ := (hℓ (ℓ x₀)).exists_isMinOn ⟨x₀, hx₀, le_refl (ℓ x₀)⟩
    ℓ.continuous.continuousOn
  have hzM : ∀ y ∈ M, ℓ z ≤ ℓ y := fun y hy ↦ by
    rcases le_total (ℓ y) (ℓ x₀) with h | h
    · exact isMinOn_iff.1 hmin y ⟨hy, h⟩
    · exact (show ℓ z ≤ ℓ x₀ from hz.2).trans h
  obtain ⟨x, hx⟩ := (hℓ (ℓ z)).extremePoints_nonempty ⟨z, hz.1, le_refl (ℓ z)⟩
  have hext : IsExtreme ℝ M (M ∩ {x | ℓ x ≤ ℓ z}) := by
    refine ⟨inter_subset_left, fun u hu v hv w hw huv ↦ ⟨hu, ?_⟩⟩
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := huv
    have h1 : ℓ (p • u + q • v) ≤ ℓ z := hw.2
    have h2 := mul_le_mul_of_nonneg_left (hzM v hv) hq.le
    simp only [map_add, map_smul, smul_eq_mul] at h1
    have h3 : p * ℓ z + q * ℓ z = ℓ z := by rw [← add_mul, hpq, one_mul]
    exact le_of_mul_le_mul_left (by linarith) hp
  exact ⟨x, hext.extremePoints_subset_extremePoints hx⟩

/-- **A concave function that attains its minimum attains it at an extreme point**
([R, Corollary 32.3.1][R], for closed convex sets without lines), for a lower semicontinuous
function on a set `C` on which some continuous linear functional has compact sublevel sets. The set
may be unbounded; the compact case is `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn`.
-/
theorem ConcaveOn.exists_mem_extremePoints_isMinOn_of_isCompact_inter (hf : ConcaveOn ℝ C f)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ c, IsCompact (C ∩ {x | ℓ x ≤ c}))
    (hlsc : LowerSemicontinuousOn f C) (hmin : ∃ z ∈ C, IsMinOn f C z) :
    ∃ x ∈ C.extremePoints ℝ, IsMinOn f C x := by
  obtain ⟨z, hz, hzmin⟩ := hmin
  have hcomp : ∀ c, IsCompact ({x | x ∈ C ∧ IsMinOn f C x} ∩ {x | ℓ x ≤ c}) := fun c ↦ by
    have h : {x | x ∈ C ∧ IsMinOn f C x} ∩ {x | ℓ x ≤ c} =
        (C ∩ {x | ℓ x ≤ c}) ∩ f ⁻¹' Iic (f z) := by
      ext x
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h3⟩, isMinOn_iff.1 h2 z hz⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨⟨h1, isMinOn_iff.2 fun w hw ↦ le_trans h2 (isMinOn_iff.1 hzmin w hw)⟩, h3⟩
    rw [h]
    exact (hlsc.mono inter_subset_left).isCompact_inter_preimage_Iic (hℓ c) _
  obtain ⟨x, hx⟩ := exists_mem_extremePoints_of_isCompact_inter ℓ hcomp ⟨z, hz, hzmin⟩
  exact ⟨x, (ConcaveOn.isExtreme_setOf_isMinOn hf).extremePoints_subset_extremePoints hx,
    (extremePoints_subset hx).2⟩

end Closed

end ConvexAnalysis
