/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ClusterPoints
public import ConvexAnalysis.ConcaveCuttingPlanes
public import ConvexAnalysis.ConcaveMinimization
public import ConvexAnalysis.OuterApproximation
public import ConvexAnalysis.PolyhedralSet
public import ConvexAnalysis.PolyhedronVertices

/-!
# Successive approximation methods for concave minimization

Methods for the minimization of a concave function `f` over a convex set `D` that solve a sequence
of easier problems, after [HT, Chapter VI][HT].

* **Outer approximation** (`ConvexAnalysis.OuterApproximation`) minimizes `f` over polyhedra
  `D k ⊇ D`. If `D` is unbounded, `f` may be unbounded below on `D k`; then an extreme direction of
  `D k` on which `f` decreases is cut off instead of a vertex.
* **Polyhedral annexation** (inner approximation) enlarges a polytope in `{f ≥ α}` by one point at a
  time until it contains `D`.
* **Successive underestimation** replaces `f` by its convex envelope over polytopes `S k ⊇ D`; the
  relaxed problem is a linear program (Falk–Hoffman).
* **Polyhedral underestimation** replaces `f` by the least concave function with the same values at
  finitely many points, and adds the minimizers of these functions to the points.

## Main definitions

* `ConvexAnalysis.relaxedSet D₁ A b S`: the relaxation with the constraints of `S` only.
* `ConvexAnalysis.annexSeq P₁ z`: the expanding polytopes `P (k + 1) = conv (P k ∪ {z k})`.
* `ConvexAnalysis.weightSet v D`: the feasible set of the linear program of
  [HT, Proposition VI.7][HT].
* `ConvexAnalysis.concaveInterpolant X f`: the least concave function with the values of `f` on `X`,
  whose hypograph is HT's trunk with base `X`.

## Main statements

* `ConvexAnalysis.ConcaveOn.le_apply_add_of_forall_le`: a concave function bounded below on one
  halfline does not decrease in this direction from any point [HT, Proposition VI.1][HT];
  `ConvexAnalysis.ConcaveOn.exists_isMinOn_convexHull_add_hull_or`: on a polyhedron
  `conv V + cone U` it attains its minimum in `V` or is unbounded below on the halflines in some
  direction `u ∈ U` [HT, Corollary VI.1][HT];
  `ConvexAnalysis.ConcaveOn.exists_isMinOn_of_isPolyhedralSet`: a function that is concave on a
  nonempty polyhedral set and bounded below there attains its minimum over the set, special case of
  [R, Corollary 32.3.3][R];
  `ConvexAnalysis.ConcaveOn.exists_isMinOn_of_isPolyhedralSet_of_forall_bddBelow` needs the bound
  only on the half-lines in the set.
* `ConvexAnalysis.outerApprox_length_le`: **finiteness of outer approximation** under `m` linear
  constraints, at most `m` iterations [HT, Theorems VI.1, VI.4][HT], with the two stopping tests
  `ConvexAnalysis.isMinOn_of_isMinOn_relaxedSet` and
  `ConvexAnalysis.add_smul_mem_relaxedSet_and_exists_lt`.
* `ConvexAnalysis.forall_mem_and_exists_lt_of_mapClusterPt`,
  `ConvexAnalysis.isBounded_range_and_isMinOn_supportingHyperplane`: **outer approximation of an
  unbounded convex set** `{g ≤ 0}` [HT, Theorem VI.2][HT]: cluster points of the directions are
  directions of halflines in `D` on which `f` is unbounded below, and the iterates `x k` are bounded
  and their cluster points are solutions.
* `ConvexAnalysis.annexation_length_le`, `ConvexAnalysis.le_of_subset_annexSeq`: a cycle of
  **polyhedral annexation** (Phase II of [HT, Theorem VI.3][HT]) is finite and its stopping test is
  correct.
* `ConvexAnalysis.isMinOn_convexEnvelope_of_isMinOn_weightSet`,
  `ConvexAnalysis.isMinOn_of_isMinOn_weightSet`: the relaxed problem of the **Falk–Hoffman
  algorithm** is a linear program, and its stopping test is correct
  [HT, Proposition VI.7, Algorithm VI.4][HT].
* `ConvexAnalysis.concaveInterpolant_le`, `ConvexAnalysis.ConcaveOn.concaveInterpolant_eq`,
  `ConvexAnalysis.ConcaveOn.concaveOn_concaveInterpolant`: the interpolant is the least concave
  function with the values of `f` on `X` [HT, Proposition VI.10][HT];
  `ConvexAnalysis.polyhedralUnderestimation_length_le`,
  `ConvexAnalysis.isMinOn_of_concaveInterpolant_eq`: **polyhedral underestimation** is finite
  [HT, Theorem VI.5][HT] and its stopping test is correct.

## Implementation notes

* [HT, Proposition VI.1][HT] is proved in [HT] with recession directions of the closed hypograph
  in `ℝⁿ⁺¹`. The proof here uses only that a concave function on a line is continuous, so it holds
  in any real vector space.
* The proof of [HT, Lemma VI.3][HT] here has no gauge function: if the parameters `t k` at which
  the halflines leave `D` are bounded along a subsequence, then two directions `u k`, `u j` with
  `k < j` are so close that the cut `k` removes the halfline `j` too; otherwise the limit halfline
  lies in `D`.
* **On the hypothesis of [HT, Theorem VI.2][HT]**: for some `α < f x₀` the level set `{f = α}` is
  bounded. For a constant `f` this holds with `{f = α} = ∅`, and the conclusion fails: for
  `D = {(a, b) | a > 0, a b ≥ 1}`, `D₁ = {a ≥ 0, b ≥ 0}` and `x₀ = (2, 2)` every vertex of `D k`
  minimizes `f`, and the choice of the rightmost vertex gives the points `(2, 0)`, `(4, 0)`,
  `(4 + 2 √3, 0)`, …, an unbounded sequence. HT's proof of Lemma VI.2 uses `f (x k) < f x₀`. The
  theorem here assumes that `{f ≥ α}` is bounded; for nonconstant concave `f` on `ℝⁿ`, `n ≥ 2`, this
  is equivalent to HT's condition, and for `n = 1` the method stops after at most two cuts (these
  remarks are on paper only).
* Finiteness of polyhedral annexation counts the vertices of `D`; the restarts (Phase I) of
  [HT, Algorithm VI.3][HT] and its concavity cuts are not modeled.
* Not formalized: the updates of vertex sets and extreme directions, the duality of facets and
  vertices [HT, Proposition VI.5][HT] beyond the polar of an annexed polytope
  (`ConvexAnalysis.forall_convexHull_insert_le_one_iff`), constraint dropping
  [HT, Proposition VI.3][HT], the error estimate of [HT, Proposition VI.6][HT], Rosen's algorithm
  [HT, Section VI.3.3][HT], and the computation of the interpolants from the facets of the trunks,
  their dual description and the separable case [HT, Sections VI.4.2–VI.4.6][HT].
* In [HT, Theorem VI.2][HT] `x₀` is an interior point of `D`; the theorems here assume `g x₀ < 0`,
  which HT's proof uses (for `g = max 0 (‖x‖ - 1)` and `x₀ = 0` the subgradient `0` gives no cut).
  Sequences with finitely many directions `u k` are covered by a shift of the index; once `f` is
  bounded below on some `D k`, no further directions occur.
* Mathlib has none of these methods, and no open Mathlib pull request covers them (searched on
  2026-12-22 for "outer approximation", "concave minimization", "recession cone").

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996,
  Chapter VI.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 32.
* [J. E. Falk, K. R. Hoffman, *A successive underestimation method for concave minimization
  problems*][FalkHoffman1976], Math. Oper. Res. 1 (1976), 251–259
  (cited through [HT]).

## Tags

concave minimization, outer approximation, polyhedral annexation, inner approximation, convex
underestimation, convex envelope, concave interpolant, recession direction, global optimization
-/

@[expose] public section

open Set Filter Topology Bornology

open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

/-! ### Concave functions on halflines and unbounded polyhedra -/

section Halfline

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {u : E}

/-- **[HT, Proposition VI.1][HT]**, in a stronger form: if a concave function is bounded below on
some halfline in the direction `u`, then it does not decrease in the direction `u`, from any
point. -/
theorem ConcaveOn.le_apply_add_of_forall_le (hf : ConcaveOn ℝ univ f) {x₀ : E} {c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → c ≤ f (x₀ + t • u)) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    f x ≤ f (x + t • u) := by
  have hφ : ConcaveOn ℝ univ fun ε : ℝ ↦ f (x + t • u + ε • (x₀ - x)) := by
    refine ⟨convex_univ, fun a _ b _ r s hr hs hrs ↦ ?_⟩
    have := hf.2 (mem_univ (x + t • u + a • (x₀ - x))) (mem_univ (x + t • u + b • (x₀ - x)))
      hr hs hrs
    refine this.trans_eq (congrArg f ?_)
    have he : r • (x + t • u + a • (x₀ - x)) + s • (x + t • u + b • (x₀ - x)) =
        (r + s) • (x + t • u) + (r * a + s * b) • (x₀ - x) := by module
    rw [he, hrs, one_smul]
    simp only [smul_eq_mul]
  have hc : Continuous fun ε : ℝ ↦ f (x + t • u + ε • (x₀ - x)) :=
    continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  have h1 : Tendsto (fun ε : ℝ ↦ f (x + t • u + ε • (x₀ - x))) (𝓝[>] 0) (𝓝 (f (x + t • u))) := by
    have := hc.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ (1 - ε) * f x + ε * c) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc' : Continuous fun ε : ℝ ↦ (1 - ε) * f x + ε * c := by fun_prop
    have := hc'.tendsto 0
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h2 h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  have h3 := hf.2 (mem_univ x) (mem_univ (x₀ + (t / ε) • u)) (sub_nonneg.2 hε.2.le) hε.1.le
    (sub_add_cancel 1 ε)
  have he : (1 - ε) • x + ε • (x₀ + (t / ε) • u) = x + t • u + ε • (x₀ - x) := by
    have : ε * (t / ε) = t := by field_simp [hε.1.ne']
    rw [smul_add, smul_smul, this]
    module
  rw [he] at h3
  refine le_trans ?_ h3
  simp only [smul_eq_mul]
  have := mul_le_mul_of_nonneg_left (h (t / ε) (div_nonneg ht hε.1.le)) hε.1.le
  linarith

/-- **The test for unboundedness on a halfline** ([HT, Algorithm VI.1][HT], Step 1): if a concave
function decreases somewhere on a halfline from `x₀` in the direction `u`, then it is unbounded
below on every halfline in the direction `u`. -/
theorem ConcaveOn.exists_lt_of_lt (hf : ConcaveOn ℝ univ f) {x₀ : E} {t : ℝ} (ht : 0 ≤ t)
    (h : f (x₀ + t • u) < f x₀) (x : E) (c : ℝ) : ∃ s : ℝ, 0 ≤ s ∧ f (x + s • u) < c := by
  by_contra! hc
  exact (ConcaveOn.le_apply_add_of_forall_le hf hc x₀ ht).not_gt h

/-- **[HT, Corollary VI.1][HT]**: a concave function on the set `conv V + cone U`, `V` finite and
nonempty, attains its minimum at a point of `V`, or it is unbounded below on every halfline in some
direction `u ∈ U`. In [HT] the set is a polyhedron with vertices `V` and extreme directions `U`;
by `ConvexAnalysis.IsPolyhedralSet.exists_finset` every polyhedral set in finite dimension has this
form. -/
theorem ConcaveOn.exists_isMinOn_convexHull_add_hull_or (hf : ConcaveOn ℝ univ f) {V : Set E}
    (hV : V.Finite) (hne : V.Nonempty) (U : Set E) :
    (∃ v ∈ V, IsMinOn f (convexHull ℝ V + (PointedCone.hull ℝ U : Set E)) v) ∨
      ∃ u ∈ U, ∀ x : E, ∀ c : ℝ, ∃ s : ℝ, 0 ≤ s ∧ f (x + s • u) < c := by
  by_cases h : ∃ u ∈ U, ∃ x : E, ∃ t : ℝ, 0 ≤ t ∧ f (x + t • u) < f x
  · obtain ⟨u, hu, x, t, ht, hlt⟩ := h
    exact Or.inr ⟨u, hu, ConcaveOn.exists_lt_of_lt hf ht hlt⟩
  · push Not at h
    obtain ⟨v, hv, hmin⟩ := ConcaveOn.exists_mem_isMinOn_convexHull
      (hf.subset (subset_univ _) (convex_convexHull ℝ V)) hV hne
    refine Or.inl ⟨v, hv, isMinOn_iff.2 ?_⟩
    rintro _ ⟨y, hy, u, hu, rfl⟩
    refine (isMinOn_iff.1 hmin y hy).trans ?_
    suffices key : ∀ y, ∀ t : ℝ, 0 ≤ t → f y ≤ f (y + t • u) by simpa using key y 1 zero_le_one
    clear hy
    induction hu using Submodule.span_induction with
    | mem u hu => exact h u hu
    | zero => simp
    | add u w _ _ hu hw =>
      intro y t ht
      rw [smul_add, ← add_assoc]
      exact (hu y t ht).trans (hw _ t ht)
    | smul r u _ hu =>
      intro y t ht
      rw [← Nonneg.coe_smul, smul_smul]
      exact hu y _ (mul_nonneg ht r.2)

/-- **Minima of concave functions on polyhedral sets** [R, Corollary 32.3.3][R], there for the
maximum of a convex function on `ℝⁿ`: a function that is concave on a nonempty polyhedral set `C`
and bounded below on every half-line in `C` attains its minimum over `C`. The space may have any
dimension, and `C` may contain lines. The proof uses the theorem of Minkowski and Weyl; for sets
without lines `ConvexAnalysis.ConcaveOn.exists_mem_extremePoints_isMinOn_polyhedron` gives an
extreme point. -/
theorem ConcaveOn.exists_isMinOn_of_isPolyhedralSet_of_forall_bddBelow [TopologicalSpace E]
    {C : Set E} (hf : ConcaveOn ℝ C f) (hC : IsPolyhedralSet C) (hne : C.Nonempty)
    (hb : ∀ x u : E, (∀ t : ℝ, 0 ≤ t → x + t • u ∈ C) →
      BddBelow ((fun t : ℝ ↦ f (x + t • u)) '' Ici 0)) : ∃ x ∈ C, IsMinOn f C x := by
  obtain ⟨m, q, hq, D, hD, rfl⟩ := hC.exists_surjective_eq_preimage
  -- `f` does not decrease along the half-lines in the set
  have hray : ∀ x u : E, (∀ t : ℝ, 0 ≤ t → x + t • u ∈ q ⁻¹' D) → f x ≤ f (x + u) := by
    intro x u hu
    obtain ⟨b, hb⟩ := hb x u hu
    simpa using ConcaveOn.le_apply_add_smul_of_forall_le hf hu
      (fun s hs ↦ hb (mem_image_of_mem _ hs)) zero_le_one
  obtain ⟨V, U, rfl⟩ := hD.exists_finset
  obtain ⟨g, hg⟩ := (q : E →ₗ[ℝ] Fin m → ℝ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hq)
  have hg' : ∀ w, q (g w) = w := fun w ↦ LinearMap.congr_fun hg w
  set D := convexHull ℝ (V : Set (Fin m → ℝ)) + (PointedCone.hull ℝ (U : Set (Fin m → ℝ)) : Set _)
  have hVD : ∀ v ∈ convexHull ℝ (V : Set (Fin m → ℝ)), v ∈ D := fun v hv ↦
    ⟨v, hv, 0, zero_mem _, add_zero v⟩
  have hsub : convexHull ℝ (g '' V) ⊆ q ⁻¹' D := by
    rw [← LinearMap.image_convexHull]
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_preimage, hg']
    exact hVD v hv
  have hV : (V : Set (Fin m → ℝ)).Nonempty := by
    obtain ⟨x, v, hv, -⟩ := hne
    exact convexHull_nonempty_iff.1 ⟨v, hv⟩
  obtain ⟨v, hv, hmin⟩ := ConcaveOn.exists_mem_isMinOn_convexHull
    (hf.subset hsub (convex_convexHull ℝ _)) (V.finite_toSet.image g) (hV.image g)
  refine ⟨v, hsub (subset_convexHull ℝ _ hv), isMinOn_iff.2 fun x hx ↦ ?_⟩
  -- `x = g v' + (x - g v')`, and `x - g v'` is a direction of the set
  obtain ⟨v', hv', u, hu, hxq⟩ := id hx
  have h1 : f v ≤ f (g v') := isMinOn_iff.1 hmin _ (by
    rw [← LinearMap.image_convexHull]
    exact mem_image_of_mem g hv')
  refine h1.trans ?_
  simpa using hray (g v') (x - g v') fun t ht ↦ ⟨v', hv', t • u, PointedCone.smul_mem _ ht hu, by
    have hxq' : q x = v' + u := hxq.symm
    simp [hg', hxq']⟩

/-- **A concave function that is bounded below on a nonempty polyhedral set attains its minimum
there**, special case of [R, Corollary 32.3.3][R]. It suffices that `f` is concave on the set, and
the space may have any dimension. Convexity is not enough: `exp` on `ℝ`. -/
theorem ConcaveOn.exists_isMinOn_of_isPolyhedralSet [TopologicalSpace E] {C : Set E}
    (hf : ConcaveOn ℝ C f) (hC : IsPolyhedralSet C) (hne : C.Nonempty)
    (hb : BddBelow (f '' C)) : ∃ x ∈ C, IsMinOn f C x :=
  ConcaveOn.exists_isMinOn_of_isPolyhedralSet_of_forall_bddBelow hf hC hne fun _ _ h ↦
    hb.mono (by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_image_of_mem f (h t ht))

end Halfline

/-! ### Outer approximation for linear constraints -/

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} {f : E → ℝ} {D₁ : Set E}
  {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- The relaxation of `{x ∈ D₁ | A i x ≤ b i for all i}` that keeps the constraints of `S` only. -/
def relaxedSet (D₁ : Set E) (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (S : Set ι) : Set E :=
  {x ∈ D₁ | ∀ i ∈ S, A i x ≤ b i}

/-- **Finiteness of outer approximation under linear constraints** ([HT, Theorem VI.1][HT], and
[HT, Theorem VI.4][HT] for the successive convex underestimation algorithm): suppose that the
constraint `i k` added in iteration `k` is violated by a point of the current relaxation, or by a
direction `u` with `A (i j) u ≤ 0` for the constraints added before. Then there are at most as many
iterations as constraints. -/
theorem outerApprox_length_le [Fintype ι] {N : ℕ} {i : Fin N → ι}
    (h : ∀ k, (∃ x ∈ relaxedSet D₁ A b (i '' Iio k), b (i k) < A (i k) x) ∨
      ∃ u, (∀ j < k, A (i j) u ≤ 0) ∧ 0 < A (i k) u) : N ≤ Fintype.card ι := by
  have key : ∀ j k, j < k → i j ≠ i k := fun j k hjk he ↦ by
    rcases h k with ⟨x, hx, hlt⟩ | ⟨u, hu, hlt⟩
    · exact (hx.2 (i j) (mem_image_of_mem i hjk)).not_gt (he ▸ hlt)
    · exact (hu j hjk).not_gt (he ▸ hlt)
  have hinj : Function.Injective i := fun j k he ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key j k hlt he
    · exact key k j hlt he.symm
  simpa using Fintype.card_le_of_injective i hinj

/-- **The stop at an optimal solution** ([HT, Algorithm VI.1][HT], Step 2a): a minimizer `x` over
a relaxation satisfies `f x ≤ f y` for all feasible `y` (`IsMinOn` does not contain that `x` is
feasible); so it is a solution if it satisfies all constraints. -/
theorem isMinOn_of_isMinOn_relaxedSet {S : Set ι} {x : E}
    (hmin : IsMinOn f (relaxedSet D₁ A b S) x) : IsMinOn f (relaxedSet D₁ A b univ) x :=
  hmin.of_subset fun _ hy ↦ ⟨hy.1, fun i _ ↦ hy.2 i (mem_univ i)⟩

/-- **The stop at an unbounded halfline** ([HT, Algorithm VI.1][HT], Step 1a): let `u` be a
direction in which `D₁` recedes, with `A i u ≤ 0` for all `i`, and let `f` decrease somewhere on the
halfline from some point `x₀` in the direction `u` (`x₀ = 0` in [HT]). Then from every feasible
point the halfline in the direction `u` is feasible and `f` is unbounded below on it. -/
theorem add_smul_mem_relaxedSet_and_exists_lt (hf : ConcaveOn ℝ univ f) {x₀ u : E}
    (hu₁ : ∀ x ∈ D₁, ∀ t : ℝ, 0 ≤ t → x + t • u ∈ D₁) (hu : ∀ i, A i u ≤ 0) {t : ℝ} (ht : 0 ≤ t)
    (hlt : f (x₀ + t • u) < f x₀) {x : E} (hx : x ∈ relaxedSet D₁ A b univ) :
    (∀ s : ℝ, 0 ≤ s → x + s • u ∈ relaxedSet D₁ A b univ) ∧
      ∀ c : ℝ, ∃ s : ℝ, 0 ≤ s ∧ f (x + s • u) < c := by
  refine ⟨fun s hs ↦ ⟨hu₁ x hx.1 s hs, fun i hi ↦ ?_⟩,
    ConcaveOn.exists_lt_of_lt hf ht hlt x⟩
  rw [map_add, map_smul, smul_eq_mul]
  nlinarith [hx.2 i hi, hu i]

end Linear

/-! ### Outer approximation for a convex constraint on an unbounded set -/

section Unbounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E} {α : ℝ}

/-- If one superlevel set `{f ≥ α}` of a concave function with `α < f x₀` is bounded, then all
superlevel sets are. -/
theorem ConcaveOn.isBounded_setOf_le (hf : ConcaveOn ℝ univ f) (hα : α < f x₀)
    (hb : IsBounded {x | α ≤ f x}) (β : ℝ) : IsBounded {x | β ≤ f x} := by
  rcases le_or_gt α β with h | h
  · exact hb.subset fun x hx ↦ h.trans hx
  obtain ⟨R, hR⟩ := hb.subset_closedBall x₀
  set s := (f x₀ - α) / (f x₀ - β) with hs
  have hd : 0 < f x₀ - β := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hd
  have hs1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
  have hsβ : s * (f x₀ - β) = f x₀ - α := div_mul_cancel₀ _ hd.ne'
  refine (Metric.isBounded_closedBall (x := x₀) (r := R / s)).subset fun x hx ↦ ?_
  have h1 := hf.2 (mem_univ x₀) (mem_univ x) (sub_nonneg.2 hs1) hs0.le (sub_add_cancel 1 s)
  have h2 : α ≤ f ((1 - s) • x₀ + s • x) := by
    refine le_trans ?_ h1
    simp only [smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (show β ≤ f x from hx) hs0.le]
  have h3 := hR h2
  rw [mem_closedBall_iff_norm] at h3 ⊢
  have he : (1 - s) • x₀ + s • x - x₀ = s • (x - x₀) := by module
  rw [he, norm_smul, Real.norm_of_nonneg hs0.le] at h3
  rwa [le_div_iff₀' hs0]

/-- **The iterates of outer approximation are bounded** (compare [HT, Lemma VI.2][HT]) if a
superlevel set `{f ≥ α}`, `α < f x₀`, of the concave objective is bounded. -/
theorem IsOuterApproxSeq.isBounded_range (hf : ConcaveOn ℝ univ f) (hα : α < f x₀)
    (hb : IsBounded {x | α ≤ f x}) {D : Set E} {Dk : ℕ → Set E} {l : ℕ → E → ℝ} {x : ℕ → E}
    (h : IsOuterApproxSeq f D Dk l x) : IsBounded (range x) :=
  (ConcaveOn.isBounded_setOf_le hf hα hb (f (x 0))).subset
    (range_subset_iff.2 fun k ↦ h.monotone_apply (Nat.zero_le k))

/-- **[HT, Lemma VI.1][HT]**: let the level set `{f = α}` of a concave function with `α < f x₀` be
bounded and let `u k → u ≠ 0`. If `f` is unbounded below on every halfline from `x₀` in the
direction `u k`, then it is unbounded below on the halfline in the direction `u`. -/
theorem ConcaveOn.exists_lt_of_tendsto [FiniteDimensional ℝ E] (hf : ConcaveOn ℝ univ f)
    (hα : α < f x₀) (hb : IsBounded {x | f x = α}) {u : ℕ → E} {uc : E}
    (hu : Tendsto u atTop (𝓝 uc)) (huc : uc ≠ 0)
    (h : ∀ k, ∀ c : ℝ, ∃ s : ℝ, 0 ≤ s ∧ f (x₀ + s • u k) < c) (x : E) (c : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ f (x + s • uc) < c := by
  have hcont : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have ht : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ f (x₀ + t • u k) = α := fun k ↦ by
    obtain ⟨s, hs, hlt⟩ := h k α
    have hc : ContinuousOn (fun t : ℝ ↦ f (x₀ + t • u k)) (Icc 0 s) := by fun_prop
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hs hc
      ⟨hlt.le, by simpa using hα.le⟩
    exact ⟨t, ht.1, hft⟩
  choose t ht0 hft using ht
  obtain ⟨R, hR⟩ := hb.subset_closedBall x₀
  have hn : 0 < ‖uc‖ := norm_pos_iff.2 huc
  have hev : ∀ᶠ k in atTop, t k ∈ Icc 0 (R / (‖uc‖ / 2)) := by
    filter_upwards [hu.norm.eventually (lt_mem_nhds (half_lt_self hn))] with k hk
    have h1 := hR (hft k)
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (ht0 k)] at h1
    refine ⟨ht0 k, (le_div_iff₀ (half_pos hn)).2 (le_trans ?_ h1)⟩
    exact mul_le_mul_of_nonneg_left hk.le (ht0 k)
  obtain ⟨τ, hτ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hev.frequently
  have h1 : Tendsto (fun k ↦ f (x₀ + t (φ k) • u (φ k))) atTop (𝓝 (f (x₀ + τ • uc))) :=
    (hcont.tendsto _).comp (tendsto_const_nhds.add (hlim.smul (hu.comp hφ.tendsto_atTop)))
  have h2 : f (x₀ + τ • uc) = α :=
    tendsto_nhds_unique h1 (by simp only [hft]; exact tendsto_const_nhds)
  exact ConcaveOn.exists_lt_of_lt hf hτ.1 (h2 ▸ hα) x c

end Unbounded

section UnboundedCuts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] {f g : E → ℝ}
  {x₀ : E}

/-- **[HT, Lemma VI.3][HT]**, first part: let `g` be convex with `g x₀ < 0`, let the halfline from
`x₀` in the direction `u k` leave `{g ≤ 0}` at `y k = x₀ + t k • u k`, `g (y k) = 0`, and let every
later halfline satisfy the cut `⟪p k, · - y k⟫ ≤ 0`, `p k ∈ ∂g(y k)`. Then for every cluster point
`uc` of the directions the halfline from `x₀` in the direction `uc` lies in `{g ≤ 0}`. -/
theorem forall_apply_add_smul_nonpos_of_mapClusterPt (hg : ConvexOn ℝ univ g) (hx₀ : g x₀ < 0)
    {u y p : ℕ → E} {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hy : ∀ k, y k = x₀ + t k • u k)
    (hgy : ∀ k, g (y k) = 0) (hp : ∀ k, HasSubgradientAt (fun z ↦ (g z : EReal)) (p k) (y k))
    (hcut : ∀ k j, k < j → ∀ s : ℝ, 0 ≤ s → ⟪p k, x₀ + s • u j - y k⟫_ℝ ≤ 0) {uc : E}
    (huc : MapClusterPt uc atTop u) {s : ℝ} (hs : 0 ≤ s) : g (x₀ + s • uc) ≤ 0 := by
  by_contra! hpos
  have : FiniteDimensional ℝ E := .of_isCompact_closedBall₀ ℝ one_pos (isCompact_closedBall 0 1)
  have hcont : Continuous g := continuousOn_univ.1 (hg.continuousOn isOpen_univ)
  obtain ⟨φ, hφ, hlim⟩ := huc.tendsto_subseq
  -- along the subsequence the halflines leave `{g ≤ 0}` before the parameter `s`
  have hev : ∀ᶠ n in atTop, 0 < g (x₀ + s • u (φ n)) :=
    ((hcont.tendsto _).comp (tendsto_const_nhds.add (hlim.const_smul s))).eventually
      (lt_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hts : ∀ n ≥ N, t (φ n) ≤ s := fun n hn ↦ by
    by_contra! hlt
    have ht0 : 0 < t (φ n) := hs.trans_lt hlt
    have h1 := hg.2 (mem_univ x₀) (mem_univ (y (φ n))) (sub_nonneg.2 ((div_le_one ht0).2 hlt.le))
      (div_nonneg hs ht0.le) (sub_add_cancel 1 (s / t (φ n)))
    have he : (1 - s / t (φ n)) • x₀ + (s / t (φ n)) • y (φ n) = x₀ + s • u (φ n) := by
      rw [hy, smul_add, smul_smul, div_mul_cancel₀ _ ht0.ne']
      module
    rw [he, hgy, smul_zero, add_zero, smul_eq_mul] at h1
    have h2 : 0 ≤ 1 - s / t (φ n) := sub_nonneg.2 ((div_le_one ht0).2 hlt.le)
    nlinarith [hN n hn]
  -- so the points `y k` and the subgradients are bounded
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
  have hR' : ∀ n, ‖u (φ n)‖ ≤ R := fun n ↦ hR _ (mem_range_self n)
  obtain ⟨P, hP⟩ := exists_norm_le_of_hasSubgradientAt hcont (‖x₀‖ + s * R)
  have hpn : ∀ n ≥ N, ‖p (φ n)‖ ≤ P := fun n hn ↦ by
    refine hP _ _ ?_ (hp _)
    rw [hy]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (ht _)]
    exact mul_le_mul (hts n hn) (hR' n) (norm_nonneg _) hs
  -- two directions of the subsequence are close, but the earlier cut separates them
  have hbdd : IsBounded (range fun n ↦ u (φ (N + n))) :=
    (Metric.isBounded_range_of_tendsto _ hlim).subset
      (range_subset_iff.2 fun n ↦ mem_range_self (N + n))
  obtain ⟨k, j, hkj, hlt⟩ := exists_lt_mul_norm_sub_lt_one hbdd (s * P / -g x₀)
  set a := φ (N + k)
  set b := φ (N + j)
  have hab : a < b := hφ (by omega)
  have h1 : ⟪p a, u b⟫_ℝ ≤ 0 := by
    by_contra! hc
    have h2 := hcut a b hab ((|⟪p a, x₀ - y a⟫_ℝ| + 1) / ⟪p a, u b⟫_ℝ) (by positivity)
    have he : x₀ + ((|⟪p a, x₀ - y a⟫_ℝ| + 1) / ⟪p a, u b⟫_ℝ) • u b - y a =
        (x₀ - y a) + ((|⟪p a, x₀ - y a⟫_ℝ| + 1) / ⟪p a, u b⟫_ℝ) • u b := by abel
    rw [he, inner_add_right, inner_smul_right, div_mul_cancel₀ _ hc.ne'] at h2
    linarith [neg_abs_le ⟪p a, x₀ - y a⟫_ℝ]
  have h2 : -g x₀ ≤ t a * ⟪p a, u a⟫_ℝ := by
    have h3 := linearizationCut_le (hp a) x₀
    have he : x₀ - y a = -(t a • u a) := by rw [hy]; abel
    rw [linearizationCut, hgy, he, inner_neg_right, inner_smul_right] at h3
    linarith
  have h3 : 0 < ⟪p a, u a⟫_ℝ := by
    by_contra! hc
    nlinarith [ht a]
  have h4 : ⟪p a, u a⟫_ℝ ≤ P * ‖u b - u a‖ := by
    have h5 : ⟪p a, u a - u b⟫_ℝ ≤ ‖p a‖ * ‖u a - u b‖ := real_inner_le_norm _ _
    rw [inner_sub_right, norm_sub_rev] at h5
    have h6 := mul_le_mul_of_nonneg_right (hpn (N + k) (by omega)) (norm_nonneg (u b - u a))
    linarith
  have h5 : t a ≤ s := hts (N + k) (by omega)
  have h6 : -g x₀ ≤ s * (P * ‖u b - u a‖) :=
    h2.trans (mul_le_mul h5 h4 h3.le hs)
  rw [div_mul_eq_mul_div, div_lt_one (by linarith)] at hlt
  have hlt' : s * P * ‖u b - u a‖ < -g x₀ := hlt
  linarith

/-- **[HT, Lemma VI.3][HT]**, for the outer approximation of [HT, Algorithm VI.2][HT] on an
unbounded set `D = {g ≤ 0}`: if moreover the level set `{f = α}` of the concave objective is bounded
for some `α < f x₀` and `f` is unbounded below on every halfline from `x₀` in the direction `u k`,
then for every cluster point `uc ≠ 0` of the directions the halfline from `x₀` in the direction `uc`
lies in `D`, and `f` is unbounded below on it. -/
theorem forall_mem_and_exists_lt_of_mapClusterPt (hf : ConcaveOn ℝ univ f) {α : ℝ} (hα : α < f x₀)
    (hb : IsBounded {x | f x = α}) (hg : ConvexOn ℝ univ g) (hx₀ : g x₀ < 0) {u y p : ℕ → E}
    {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) (hy : ∀ k, y k = x₀ + t k • u k) (hgy : ∀ k, g (y k) = 0)
    (hp : ∀ k, HasSubgradientAt (fun z ↦ (g z : EReal)) (p k) (y k))
    (hcut : ∀ k j, k < j → ∀ s : ℝ, 0 ≤ s → ⟪p k, x₀ + s • u j - y k⟫_ℝ ≤ 0)
    (hunb : ∀ k, ∀ c : ℝ, ∃ s : ℝ, 0 ≤ s ∧ f (x₀ + s • u k) < c) {uc : E} (huc0 : uc ≠ 0)
    (huc : MapClusterPt uc atTop u) :
    (∀ s : ℝ, 0 ≤ s → g (x₀ + s • uc) ≤ 0) ∧ ∀ c : ℝ, ∃ s : ℝ, 0 ≤ s ∧ f (x₀ + s • uc) < c := by
  have : FiniteDimensional ℝ E := .of_isCompact_closedBall₀ ℝ one_pos (isCompact_closedBall 0 1)
  obtain ⟨φ, -, hlim⟩ := huc.tendsto_subseq
  exact ⟨fun s hs ↦ forall_apply_add_smul_nonpos_of_mapClusterPt hg hx₀ ht hy hgy hp hcut huc hs,
    ConcaveOn.exists_lt_of_tendsto hf hα hb hlim huc0 (fun k ↦ hunb (φ k)) x₀⟩

/-- **Outer approximation with a bounded superlevel set** ([HT, Theorem VI.2, Lemma VI.2][HT], the
case of an infinite sequence `x k`): if `{f ≥ α}` is bounded for some `α < f x₀`, then the iterates
`x k` of the supporting hyperplane method for the minimization of the concave function `f` over
`D = {g ≤ 0}` are bounded, they have a cluster point, and every cluster point minimizes `f` on
`D`. -/
theorem isBounded_range_and_isMinOn_supportingHyperplane (hf : ConcaveOn ℝ univ f) {α : ℝ}
    (hα : α < f x₀) (hb : IsBounded {x | α ≤ f x}) (hg : ConvexOn ℝ univ g) (hx₀ : g x₀ < 0)
    {x y p : ℕ → E} {Dk : ℕ → Set E} (hy : ∀ k, y k ∈ segment ℝ x₀ (x k)) (hgy : ∀ k, g (y k) = 0)
    (hgx : ∀ k, 0 < g (x k)) (hp : ∀ k, HasSubgradientAt (fun z ↦ (g z : EReal)) (p k) (y k))
    (hD0 : {z | g z ≤ 0} ⊆ Dk 0)
    (hsucc : ∀ k, Dk (k + 1) = Dk k ∩ {z | ⟪p k, z - y k⟫_ℝ ≤ 0})
    (hmem : ∀ k, x k ∈ Dk k) (hmin : ∀ k, IsMinOn f (Dk k) (x k)) :
    IsBounded (range x) ∧ (∃ xc, MapClusterPt xc atTop x) ∧
      ∀ xc, MapClusterPt xc atTop x → g xc ≤ 0 ∧ IsMinOn f {z | g z ≤ 0} xc := by
  have : FiniteDimensional ℝ E := .of_isCompact_closedBall₀ ℝ one_pos (isCompact_closedBall 0 1)
  have hcont : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hanti : Antitone Dk :=
    antitone_nat_of_succ_le fun k ↦ by rw [hsucc k]; exact inter_subset_left
  have hbdd : IsBounded (range x) := (ConcaveOn.isBounded_setOf_le hf hα hb (f (x 0))).subset
    (range_subset_iff.2 fun k ↦ hmin 0 (hanti (Nat.zero_le k) (hmem k)))
  exact ⟨hbdd, nonempty_setOf_mapClusterPt hbdd, fun xc hxc ↦
    isMinOn_of_mapClusterPt_supportingHyperplane hg hx₀ hy hgy hgx hp
    hD0 hsucc hmem hmin hcont.continuousAt.lowerSemicontinuousAt hxc⟩

end UnboundedCuts

/-! ### Polyhedral annexation -/

section Annexation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {α : ℝ}

/-- **The test of polyhedral annexation** [HT, Proposition VI.4][HT]: if `D` lies in the cone `K₀`
and the polytope is `P = {x ∈ K₀ | v x ≤ 1 for v ∈ V}`, then `D ⊆ P` if and only if no `v ∈ V` takes
a value above `1` on `D`. A point of `D` with `v x > 1` lies in `D \ P`. -/
theorem subset_setOf_forall_le_one_iff {D K₀ : Set E} (hD : D ⊆ K₀) (V : Set (E →ₗ[ℝ] ℝ)) :
    D ⊆ {x ∈ K₀ | ∀ v ∈ V, v x ≤ 1} ↔ ∀ v ∈ V, ∀ x ∈ D, v x ≤ 1 :=
  ⟨fun h v hv _ hx ↦ (h hx).2 v hv, fun h x hx ↦ ⟨hD hx, fun v hv ↦ h v hv x hx⟩⟩

/-- **The polar of an annexed polytope**, a step in the proof of [HT, Corollary VI.2][HT]: the polar
of `conv (P ∪ {z})` is the polar of `P` with the constraint `v z ≤ 1` added. -/
theorem forall_convexHull_insert_le_one_iff (v : E →ₗ[ℝ] ℝ) (P : Set E) (z : E) :
    (∀ x ∈ convexHull ℝ (insert z P), v x ≤ 1) ↔ (∀ x ∈ P, v x ≤ 1) ∧ v z ≤ 1 := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ h x (subset_convexHull ℝ _ (mem_insert_of_mem _ hx)),
    h z (subset_convexHull ℝ _ (mem_insert_self _ _))⟩, fun h x hx ↦ ?_⟩
  exact convexHull_min (t := {x | v x ≤ 1}) (insert_subset h.2 fun y hy ↦ h.1 y hy)
    (convex_halfSpace_le v.isLinear 1) hx

/-- The expanding polytopes `P (k + 1) = conv (P k ∪ {z k})` of the polyhedral annexation method
([HT, Section VI.2.2][HT], (19)). -/
def annexSeq (P₁ : Set E) (z : ℕ → E) : ℕ → Set E
  | 0 => P₁
  | k + 1 => convexHull ℝ (insert (z k) (annexSeq P₁ z k))

/-- The annexed polytopes increase. -/
theorem monotone_annexSeq (P₁ : Set E) (z : ℕ → E) : Monotone (annexSeq P₁ z) :=
  monotone_nat_of_le_succ fun _ ↦ (subset_insert _ _).trans (subset_convexHull ℝ _)

/-- The annexed polytopes stay in the convex set `G = {f ≥ α}`. -/
theorem annexSeq_subset {G P₁ : Set E} (hG : Convex ℝ G) (hP : P₁ ⊆ G) {z : ℕ → E}
    {k : ℕ} (hz : ∀ j < k, z j ∈ G) : annexSeq P₁ z k ⊆ G := by
  induction k with
  | zero => exact hP
  | succ k ih => exact convexHull_min (insert_subset (hz k k.lt_succ_self)
      (ih fun j hj ↦ hz j (hj.trans k.lt_succ_self))) hG

/-- **Finiteness of polyhedral annexation** ([HT, Section VI.2.2, Theorem VI.3][HT], Phase II): let
`0 ∈ P₁` and let iteration `k` annex the point `z k = s k • y k`, `s k ≥ 1`, for a vertex `y k ∈ V`
of `D` that is not in `P k`. Then there are at most as many iterations as vertices. -/
theorem annexation_length_le {P₁ : Set E} (h0 : (0 : E) ∈ P₁) {V : Finset E} {y : ℕ → E}
    {s : ℕ → ℝ} {N : ℕ} (hs : ∀ k < N, 1 ≤ s k) (hyV : ∀ k < N, y k ∈ V)
    (hy : ∀ k < N, y k ∉ annexSeq P₁ (fun k ↦ s k • y k) k) : N ≤ V.card := by
  have hmem : ∀ k < N, y k ∈ annexSeq P₁ (fun k ↦ s k • y k) (k + 1) := fun k hk ↦ by
    have hs0 : 0 < s k := one_pos.trans_le (hs k hk)
    have h1 : (0 : E) ∈ convexHull ℝ (insert (s k • y k) (annexSeq P₁ (fun k ↦ s k • y k) k)) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ (monotone_annexSeq _ _ (Nat.zero_le k) h0))
    have h2 := (convex_convexHull ℝ _).smul_mem_of_zero_mem h1
      (subset_convexHull ℝ _ (mem_insert_self _ _))
      (⟨(inv_pos.2 hs0).le, inv_le_one_of_one_le₀ (hs k hk)⟩ : (s k)⁻¹ ∈ Icc (0 : ℝ) 1)
    rwa [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul] at h2
  have hinj : InjOn y (Finset.range N) := by
    have key : ∀ j k, k < N → j < k → y j ≠ y k := fun j k hk hjk he ↦
      hy k hk (he ▸ monotone_annexSeq _ _ hjk (hmem j (hjk.trans hk)))
    intro j hj k hk he
    simp only [Finset.coe_range, mem_Iio] at hj hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key j k hk hlt he
    · exact key k j hj hlt he.symm
  simpa using Finset.card_le_card_of_injOn y (fun k hk ↦ hyV k (Finset.mem_range.1 hk)) hinj

/-- **The stop of polyhedral annexation** ([HT, Section VI.2.2][HT]): if all vertices of `D` lie in
an annexed polytope, then `f ≥ α` on `D`; with `α = f x₀ - ε` the incumbent `x₀` is `ε`-optimal. -/
theorem le_of_subset_annexSeq (hf : ConcaveOn ℝ univ f) {P₁ V : Set E} {z : ℕ → E} {k : ℕ}
    (hP : ∀ x ∈ P₁, α ≤ f x) (hPc : Convex ℝ P₁) (hz : ∀ j < k, α ≤ f (z j))
    (hV : V ⊆ annexSeq P₁ z k) {x : E} (hx : x ∈ convexHull ℝ V) : α ≤ f x := by
  have hc : Convex ℝ (annexSeq P₁ z k) := by
    cases k with
    | zero => exact hPc
    | succ k => exact convex_convexHull ℝ _
  exact (annexSeq_subset (hf.convex_ge α) (fun x hx ↦ ⟨mem_univ x, hP x hx⟩)
    (fun j hj ↦ ⟨mem_univ _, hz j hj⟩) (convexHull_min hV hc hx)).2

end Annexation

/-! ### Successive convex underestimation -/

section Underestimation

/-- **The stop of successive underestimation** ([HT, Section VI.3.1][HT]): if `φ` underestimates `f`
on `D`, `x` minimizes `φ` on `D` and `φ x = f x`, then `x` minimizes `f` on `D`. -/
theorem isMinOn_of_underestimator {X : Type*} {f φ : X → ℝ} {D : Set X} {x : X}
    (h : ∀ y ∈ D, φ y ≤ f y) (hx : IsMinOn φ D x) (he : φ x = f x) : IsMinOn f D x :=
  isMinOn_iff.2 fun y hy ↦ he ▸ (isMinOn_iff.1 hx y hy).trans (h y hy)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {D : Set E} {ι : Type*} [Fintype ι]
  {v : ι → E}

/-- The feasible weights of the linear program of [HT, Proposition VI.7][HT]: the convex weights `w`
with `∑ w i • v i ∈ D`. -/
def weightSet (v : ι → E) (D : Set E) : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i ∈ D}

/-- **The relaxed problem is a linear program** [HT, Proposition VI.7][HT]: let `f` be concave on
the polytope `S = conv {v i} ⊇ D` with convex envelope `φ`. If the weights `w` minimize
`∑ w i f (v i)` subject to `w ≥ 0`, `∑ w i = 1`, `∑ w i • v i ∈ D`, then `x = ∑ w i • v i` minimizes
`φ` on `D`, and `φ x = ∑ w i f (v i)`. -/
theorem isMinOn_convexEnvelope_of_isMinOn_weightSet
    (hf : ConcaveOn ℝ (convexHull ℝ (range v)) f) (hD : D ⊆ convexHull ℝ (range v)) {w : ι → ℝ}
    (hw : w ∈ weightSet v D)
    (hmin : IsMinOn (fun w : ι → ℝ ↦ ∑ i, w i * f (v i)) (weightSet v D) w) :
    IsMinOn (convexEnvelope (convexHull ℝ (range v)) f) D (∑ i, w i • v i) ∧
      convexEnvelope (convexHull ℝ (range v)) f (∑ i, w i • v i) = ∑ i, w i * f (v i) := by
  have hlow : ∀ y ∈ D, ∑ i, w i * f (v i) ≤ convexEnvelope (convexHull ℝ (range v)) f y :=
    fun y hy ↦ by
      obtain ⟨w', h0, h1, h2, h3⟩ := exists_convexEnvelope_convexHull_eq_sum_mul hf (hD hy)
      rw [h3]
      exact isMinOn_iff.1 hmin w' ⟨h0, h1, h2 ▸ hy⟩
  have heq : convexEnvelope (convexHull ℝ (range v)) f (∑ i, w i • v i) = ∑ i, w i * f (v i) :=
    le_antisymm ((isGLB_convexEnvelope_convexHull hf (hD hw.2.2)).1 ⟨w, ⟨hw.1, hw.2.1, rfl⟩, rfl⟩)
      (hlow _ hw.2.2)
  exact ⟨isMinOn_iff.2 fun y hy ↦ heq ▸ hlow y hy, heq⟩

/-- **The stop of the Falk–Hoffman algorithm** ([HT, Algorithm VI.4][HT], Step 2, (29), (30)): if in
an optimal solution `w` of the linear program every vertex with positive weight lies in `D`, then
each of these vertices minimizes `f` on `D`. -/
theorem isMinOn_of_isMinOn_weightSet (hf : ConcaveOn ℝ (convexHull ℝ (range v)) f)
    (hD : D ⊆ convexHull ℝ (range v)) {w : ι → ℝ} (hw : w ∈ weightSet v D)
    (hmin : IsMinOn (fun w : ι → ℝ ↦ ∑ i, w i * f (v i)) (weightSet v D) w)
    (hvD : ∀ i, 0 < w i → v i ∈ D) {i : ι} (hi : 0 < w i) : IsMinOn f D (v i) := by
  obtain ⟨h1, h2⟩ := isMinOn_convexEnvelope_of_isMinOn_weightSet hf hD hw hmin
  have hb := ConcaveOn.bddBelow_image_convexHull_range hf
  have hlow : ∀ y ∈ D, ∑ i, w i * f (v i) ≤ f y := fun y hy ↦
    h2 ▸ (isMinOn_iff.1 h1 y hy).trans (convexEnvelope_le (convex_convexHull ℝ _) hb (hD hy))
  refine isMinOn_iff.2 fun y hy ↦ le_trans ?_ (hlow y hy)
  by_contra! hlt
  have h3 : ∑ j, w j * (∑ i, w i * f (v i)) < ∑ j, w j * f (v j) := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hi⟩
    rcases (hw.1 j).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (hlow _ (hvD j h0)) h0.le
  rw [← Finset.sum_mul, hw.2.1, one_mul] at h3
  exact h3.ne rfl

end Underestimation

/-! ### Concave polyhedral underestimation -/

section PolyhedralUnderestimation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ} {D X Y : Set E} {x : E}

/-- The **concave interpolant** of `f` on `X` [HT, Section VI.4.1][HT]: the supremum of the `t` such
that `(x, t)` lies in the convex hull of the points `(v, f v)`, `v ∈ X`. For finite `X` (the case of
[HT]) it is a maximum, and the hypograph over `conv X` is HT's trunk with base `X`; this is not
proved here. Outside `conv X`, and where these `t` are unbounded above, the value is the junk value
`0`. -/
noncomputable def concaveInterpolant (X : Set E) (f : E → ℝ) (x : E) : ℝ :=
  sSup {t | (x, t) ∈ convexHull ℝ ((fun v ↦ (v, f v)) '' X)}

/-- The convex hull of the points `(v, f v)`, `v ∈ X`, lies below every concave function `g ≥ f` on
`X` (the inclusion `P ⊆ G` in the proof of [HT, Proposition VI.10][HT]). -/
theorem ConcaveOn.le_of_mem_convexHull_graph (hg : ConcaveOn ℝ (convexHull ℝ X) g)
    (hfg : ∀ v ∈ X, f v ≤ g v) {t : ℝ}
    (ht : (x, t) ∈ convexHull ℝ ((fun v ↦ (v, f v)) '' X)) : t ≤ g x := by
  have h : convexHull ℝ ((fun v ↦ (v, f v)) '' X) ⊆
      {p : E × ℝ | p.1 ∈ convexHull ℝ X ∧ p.2 ≤ g p.1} :=
    convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨subset_convexHull ℝ X hv, hfg v hv⟩) hg.convex_hypograph
  exact (h ht).2

/-- Over every point of `conv X` lies a point of the convex hull of the graph of `f` on `X`. -/
theorem nonempty_setOf_mem_convexHull_graph (f : E → ℝ) (hx : x ∈ convexHull ℝ X) :
    {t | (x, t) ∈ convexHull ℝ ((fun v ↦ (v, f v)) '' X)}.Nonempty := by
  have h : LinearMap.fst ℝ E ℝ '' convexHull ℝ ((fun v ↦ (v, f v)) '' X) = convexHull ℝ X := by
    rw [LinearMap.image_convexHull, image_image]
    simp
  rw [← h] at hx
  obtain ⟨⟨y, t⟩, hy, rfl⟩ := hx
  exact ⟨t, hy⟩

/-- **The concave interpolant is the least concave function above the values of `f` on `X`**
[HT, Proposition VI.10][HT]: `φ ≤ g` on `conv X` for every concave `g` with `f ≤ g` on `X`. With
`g = f` it is an underestimator of a concave `f`. -/
theorem concaveInterpolant_le (hg : ConcaveOn ℝ (convexHull ℝ X) g) (hfg : ∀ v ∈ X, f v ≤ g v)
    (hx : x ∈ convexHull ℝ X) : concaveInterpolant X f x ≤ g x :=
  csSup_le (nonempty_setOf_mem_convexHull_graph f hx) fun _ ht ↦
    ConcaveOn.le_of_mem_convexHull_graph hg hfg ht

/-- The convex hull of the graph of a concave `f` on `X` lies below the concave interpolant. -/
theorem ConcaveOn.le_concaveInterpolant (hf : ConcaveOn ℝ (convexHull ℝ X) f) {t : ℝ}
    (ht : (x, t) ∈ convexHull ℝ ((fun v ↦ (v, f v)) '' X)) : t ≤ concaveInterpolant X f x :=
  le_csSup ⟨f x, fun _ hs ↦ ConcaveOn.le_of_mem_convexHull_graph hf (fun _ _ ↦ le_rfl) hs⟩ ht

/-- The concave interpolant of a concave `f` agrees with `f` on `X` [HT, Proposition VI.10][HT]. -/
theorem ConcaveOn.concaveInterpolant_eq (hf : ConcaveOn ℝ (convexHull ℝ X) f) (hx : x ∈ X) :
    concaveInterpolant X f x = f x :=
  (concaveInterpolant_le hf (fun _ _ ↦ le_rfl) (subset_convexHull ℝ X hx)).antisymm
    (ConcaveOn.le_concaveInterpolant hf (subset_convexHull ℝ _ ⟨x, hx, rfl⟩))

/-- The concave interpolant of a concave function is concave [HT, Proposition VI.10][HT]. -/
theorem ConcaveOn.concaveOn_concaveInterpolant (hf : ConcaveOn ℝ (convexHull ℝ X) f) :
    ConcaveOn ℝ (convexHull ℝ X) (concaveInterpolant X f) := by
  refine ⟨convex_convexHull ℝ X, fun x hx y hy a b ha hb hab ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup (nonempty_setOf_mem_convexHull_graph f hx)
    (sub_lt_self (concaveInterpolant X f x) hε)
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_lt_csSup (nonempty_setOf_mem_convexHull_graph f hy)
    (sub_lt_self (concaveInterpolant X f y) hε)
  have h : a * s + b * t ≤ concaveInterpolant X f (a • x + b • y) :=
    ConcaveOn.le_concaveInterpolant hf
      (convex_convexHull ℝ ((fun v ↦ (v, f v)) '' X) hs ht ha hb hab)
  simp only [smul_eq_mul]
  have e : ε = a * ε + b * ε := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hs'.le ha, mul_le_mul_of_nonneg_left ht'.le hb]

/-- More interpolation points give a better underestimator. -/
theorem ConcaveOn.concaveInterpolant_mono (hf : ConcaveOn ℝ (convexHull ℝ Y) f) (hXY : X ⊆ Y)
    (hx : x ∈ convexHull ℝ X) : concaveInterpolant X f x ≤ concaveInterpolant Y f x :=
  csSup_le (nonempty_setOf_mem_convexHull_graph f hx) fun _ ht ↦
    ConcaveOn.le_concaveInterpolant hf (convexHull_mono (image_mono hXY) ht)

/-- **The stop of polyhedral underestimation** ([HT, Section VI.4.1][HT]): if `x` minimizes the
interpolant on `D` and its value there is `f z` for a feasible point `z` (the incumbent), then `z`
minimizes `f` on `D`. -/
theorem isMinOn_of_concaveInterpolant_eq (hf : ConcaveOn ℝ (convexHull ℝ X) f)
    (hD : D ⊆ convexHull ℝ X) (hmin : IsMinOn (concaveInterpolant X f) D x) {z : E}
    (hz : concaveInterpolant X f x = f z) : IsMinOn f D z :=
  isMinOn_iff.2 fun y hy ↦ hz ▸ (isMinOn_iff.1 hmin y hy).trans
    (concaveInterpolant_le hf (fun _ _ ↦ le_rfl) (hD hy))

/-- **Finiteness of polyhedral underestimation** [HT, Theorem VI.5][HT]: the points `x k` are taken
from a finite set `V` (the vertices of `D`; HT's `x k` minimizes the interpolant on `D`), step `k`
adds `x k` to the interpolation points `X k`, and the stopping test fails: the bound
`φ k (x k)` is less than the incumbent value `γ k ≤ f (x k)`. Then there are at most `|V|` steps. -/
theorem polyhedralUnderestimation_length_le {M : Set E} (hf : ConcaveOn ℝ M f) {V : Finset E}
    {X : ℕ → Set E} {x : ℕ → E} {γ : ℕ → ℝ} {N : ℕ} (hXM : ∀ k < N, convexHull ℝ (X k) ⊆ M)
    (hsucc : ∀ k, X (k + 1) = insert (x k) (X k)) (hxV : ∀ k < N, x k ∈ V)
    (hγ : ∀ k < N, γ k ≤ f (x k)) (hstop : ∀ k < N, concaveInterpolant (X k) f (x k) < γ k) :
    N ≤ V.card := by
  have hmono : Monotone X := monotone_nat_of_le_succ fun k ↦ by
    rw [hsucc k]; exact subset_insert _ _
  have hnot : ∀ k < N, x k ∉ X k := fun k hk hx ↦ by
    have h := ConcaveOn.concaveInterpolant_eq (hf.subset (hXM k hk) (convex_convexHull ℝ _)) hx
    exact absurd (h ▸ hstop k hk) (not_lt.2 (hγ k hk))
  have hinj : InjOn x (Finset.range N) := by
    have key : ∀ i j, i < j → j < N → x i ≠ x j := fun i j hij hj he ↦
      hnot j hj (he ▸ hmono (Nat.succ_le_of_lt hij) (by rw [hsucc i]; exact mem_insert_self _ _))
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (key i j h (by simpa using hj))
    · exact h
    · exact absurd he.symm (key j i h (by simpa using hi))
  simpa using Finset.card_le_card_of_injOn x (fun k hk ↦ hxV k (Finset.mem_range.1 hk)) hinj

end PolyhedralUnderestimation

end ConvexAnalysis
