/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.PolyhedronVertices
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Special problems of concave minimization

Three problem classes of [HT, Chapter IX][HT] that reduce to the minimization of a concave function:
bilinear programs, complementarity problems, and linear programs with one additional reverse convex
constraint. This file proves the structure theorems on which their algorithms rest, for polyhedra
that may be unbounded.

## Main definitions

* `ConvexAnalysis.IsComplementaritySolution D g h x`: `x ∈ D`, `g x ≥ 0`, `h x ≥ 0` and
  `∑ i, g x i * h x i = 0`.
* `ConvexAnalysis.complementarityGap g h x`: the sum `∑ i, min (g x i) (h x i)`.
* `ConvexAnalysis.IsRegularLRCP D f α`: every point of `D` with `f x ≤ α` is a limit of points of
  `D` with `f x < α`.

## Main statements

*Bilinear programs* `min φ x y` for `x ∈ X`, `y ∈ Y`:
* `ConvexAnalysis.exists_mem_extremePoints_isMinOn_polyhedron_prod`: **a bilinear program that is
  bounded below has a solution at a pair of vertices** [HT, Proposition IX.1][HT].
* `ConvexAnalysis.concaveOn_sInf_image`: the function `inf_y φ x y` is concave where it is finite.
* `ConvexAnalysis.exists_mountainClimbing_stop`: the alternating minimization of Konno
  ("mountain climbing") over vertices stops.
* `ConvexAnalysis.eventually_forall_le_convexHull`,
  `ConvexAnalysis.eventually_forall_le_polyhedron`: **a unique best response gives a local
  minimizer** [HT, Proposition IX.2][HT], for a polytope and for an unbounded polyhedron `Y`.
* `ConvexAnalysis.forall_le_add_smul_iff`: boundedness below on a half-line
  [HT, Proposition IX.4][HT], with the counterexample
  `ConvexAnalysis.not_bddBelow_and_forall_nonneg`.

*Complementarity problems*:
* `ConvexAnalysis.isComplementaritySolution_iff_isMinOn`: a solvable complementarity problem is a
  concave minimization problem [HT, Theorem I.5 and Proposition IX.5][HT].
* `ConvexAnalysis.exists_mem_extremePoints_isComplementaritySolution`,
  `ConvexAnalysis.exists_mem_extremePoints_isComplementaritySolution_lcp`: **a solvable problem has
  a solution at an extreme point**, in the linear case at a vertex [HT, Proposition IX.6][HT].
* `ConvexAnalysis.exists_lcp_iff_exists_mip`, `ConvexAnalysis.lcp_inv_smul_of_mip`: the mixed
  integer formulation of Pardalos and Rosen [HT, Proposition IX.8][HT].

*Linear programs with a reverse convex constraint* `min c x` for `x ∈ D`, `f x ≤ α`, `f` concave:
* `ConvexAnalysis.isLeast_pcp_iff`: the equivalence with a parametric concave program
  [HT, Proposition IX.9][HT].
* `ConvexAnalysis.exists_isMinOn_reverseConvex_edge`: **some solution lies on an edge of `D` and on
  the surface `f = α`** [HT, Proposition IX.11][HT].
* `ConvexAnalysis.isMinOn_reverseConvex_iff`: **the optimality criterion**
  [HT, Theorem IX.4][HT].
* `ConvexAnalysis.isMinOn_of_mapClusterPt_reverseConvex`: convergence under perturbation
  [HT, Theorem IX.5][HT].
* `ConvexAnalysis.eventually_isRegularLRCP_sub`: small perturbations are regular
  [HT, Proposition IX.13][HT].

## Implementation notes

* Polyhedra are given by finitely many linear inequalities `a k x ≤ α k` without a common zero
  direction of the `a k` (that is, without lines). HT's `{x | A x ≤ b, x ≥ 0}` is of this form. The
  bilinear results hold for functions `φ` that are concave in each variable separately.
* [HT, Proposition IX.4][HT] is stated in the book for every point `x⁰ ∈ ℝⁿ`. It needs
  `f (x⁰) > -∞`: for the bilinear program `min x y - y` over `x, y ≥ 0`, that is
  `f x = inf_{y ≥ 0} (x - 1) y`, and `x⁰ = 0`, `u = 1`, every slope in the direction `u` is
  nonnegative, but `f (x⁰) = -∞`. The outer approximation method of Thieu
  [HT, Algorithm IX.4][HT] uses the proposition for unbounded `Y` and concludes in Step 2a that the
  minimum over `Y` at a vertex in `X` is finite. In this example it is not: the bilinear program is
  unbounded below, and the method has to check the finiteness. The same happens for bounded
  `X = [0, 5]`.
* The proof of [HT, Proposition IX.2][HT] replaces the minimum over `Y` by the minimum over the
  vertices of `Y`, which is justified for bounded `Y` only. For unbounded `Y` one also has to
  exclude that `F x ·` becomes unbounded below for `x` near the given point. It is excluded, since
  the unique minimizer makes `F x₀ ·` positive on the nonzero recession directions, and these can be
  normalized to a compact set.
* In the proof of [HT, Proposition IX.8][HT] the scaling factor `1 / max {xᵢ, Mᵢ x + qᵢ}` violates
  the constraint `α ≤ 1` if the maximum is less than `1`; `1 / max {1, xᵢ, Mᵢ x + qᵢ}` works. The
  statement here needs neither the assumption `qᵢ < 0` for some `i` nor the optimality of the
  solution of the mixed integer program.
* The reverse convex constraint is `f x ≤ α`; the book also writes `D \ int G` with
  `G = {f ≥ α}`, which is the same set for a continuous concave `f` with a value above `α`.
  In [HT, Theorem IX.4][HT] concavity of `f` and polyhedrality of `D` are not used: `D` convex and
  `f` continuous on `D` suffice, and only for the necessity. In [HT, Theorem IX.5][HT] the
  perturbations need not be convex.
* [HT, Proposition IX.11][HT] is proved from the vertices of the faces of `D` and not from the
  polyhedrality of the closed convex hull of the feasible set [HT, Proposition IX.10][HT].
  "On an edge" means that the linear functionals active at the point have a common kernel of
  dimension at most one.
* Not formalized: [HT, Proposition IX.10 and Corollary IX.3][HT], and the algorithms of the chapter
  with cuts, cone splitting and edge search. The theorem of Minkowski and Weyl is available
  (`ConvexAnalysis.isPolyhedralSet_iff_exists_finset`); the proposition also needs the extreme
  points of `D ∩ {f ≤ α}` on the edges of `D`.
* Mathlib has neither linear complementarity problems nor bilinear programs, and no open Mathlib
  pull request adds them (searched on 2026-12-22 for "linear complementarity", "bilinear program",
  "concave minimization").

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996,
  Section I.2.5 and Chapter IX.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 32.

## Tags

bilinear program, linear complementarity problem, reverse convex constraint, concave minimization,
global optimization, vertex, mixed integer programming
-/

@[expose] public section

open Set Filter Topology Matrix

namespace ConvexAnalysis

/-! ### Bilinear programs -/

section Bilinear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {κ₁ κ₂ : Type*} {a : κ₁ → E →ₗ[ℝ] ℝ} {α : κ₁ → ℝ} {b : κ₂ → F →ₗ[ℝ] ℝ} {β : κ₂ → ℝ}

/-- **Bilinear programs have solutions at vertices** ([HT, Proposition IX.1][HT], for unbounded
polyhedra): if `φ` is concave in each variable on the line-free nonempty polyhedra `X`, `Y` and
bounded below on `X × Y`, then it attains its minimum at a pair of vertices. -/
theorem exists_mem_extremePoints_isMinOn_polyhedron_prod [Finite κ₁] [Finite κ₂]
    {φ : E → F → ℝ}
    (h₁ : ∀ y ∈ {y | ∀ k, b k y ≤ β k}, ConcaveOn ℝ {x | ∀ k, a k x ≤ α k} (φ · y))
    (h₂ : ∀ x ∈ {x | ∀ k, a k x ≤ α k}, ConcaveOn ℝ {y | ∀ k, b k y ≤ β k} (φ x))
    (ha : ∀ v, (∀ k, a k v = 0) → v = 0) (hb : ∀ v, (∀ k, b k v = 0) → v = 0)
    (hX : {x | ∀ k, a k x ≤ α k}.Nonempty) (hY : {y | ∀ k, b k y ≤ β k}.Nonempty)
    {m : ℝ} (hm : ∀ x ∈ {x | ∀ k, a k x ≤ α k}, ∀ y ∈ {y | ∀ k, b k y ≤ β k}, m ≤ φ x y) :
    ∃ v ∈ {x | ∀ k, a k x ≤ α k}.extremePoints ℝ, ∃ w ∈ {y | ∀ k, b k y ≤ β k}.extremePoints ℝ,
      ∀ x ∈ {x | ∀ k, a k x ≤ α k}, ∀ y ∈ {y | ∀ k, b k y ≤ β k}, φ v w ≤ φ x y := by
  -- below every pair there is a pair of vertices
  have key : ∀ x ∈ {x | ∀ k, a k x ≤ α k}, ∀ y ∈ {y | ∀ k, b k y ≤ β k},
      ∃ v ∈ {x | ∀ k, a k x ≤ α k}.extremePoints ℝ,
      ∃ w ∈ {y | ∀ k, b k y ≤ β k}.extremePoints ℝ, φ v w ≤ φ x y := by
    intro x hx y hy
    obtain ⟨v, hv, hvx⟩ := ConcaveOn.exists_mem_extremePoints_le_polyhedron (h₁ y hy)
      ⟨m, forall_mem_image.2 fun x' hx' ↦ hm x' hx' y hy⟩ ha hx
    obtain ⟨w, hw, hwy⟩ := ConcaveOn.exists_mem_extremePoints_le_polyhedron
      (h₂ v (extremePoints_subset hv))
      ⟨m, forall_mem_image.2 fun y' hy' ↦ hm v (extremePoints_subset hv) y' hy'⟩ hb hy
    exact ⟨v, hv, w, hw, hwy.trans hvx⟩
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨y₀, hy₀⟩ := hY
  obtain ⟨v₀, hv₀, w₀, hw₀, -⟩ := key x₀ hx₀ y₀ hy₀
  obtain ⟨⟨v, w⟩, ⟨hv, hw⟩, hmin⟩ := exists_min_image
    ({x | ∀ k, a k x ≤ α k}.extremePoints ℝ ×ˢ {y | ∀ k, b k y ≤ β k}.extremePoints ℝ)
    (fun z ↦ φ z.1 z.2)
    ((finite_extremePoints_polyhedron a α).prod (finite_extremePoints_polyhedron b β))
    ⟨(v₀, w₀), hv₀, hw₀⟩
  refine ⟨v, hv, w, hw, fun x hx y hy ↦ ?_⟩
  obtain ⟨v', hv', w', hw', hle⟩ := key x hx y hy
  exact (hmin (v', w') ⟨hv', hw'⟩).trans hle

omit [AddCommGroup F] [Module ℝ F] in
/-- The function `x ↦ inf_{y ∈ Y} φ x y` is concave on the set where it is finite, if every
`φ · y` is concave. This reduces a bilinear program to a concave one ([HT, Section IX.1.1][HT]). -/
theorem concaveOn_sInf_image {φ : E → F → ℝ} {X : Set E} {Y : Set F} (hX : Convex ℝ X)
    (hY : Y.Nonempty) (hφ : ∀ y ∈ Y, ConcaveOn ℝ X (φ · y)) :
    ConcaveOn ℝ {x ∈ X | BddBelow (φ x '' Y)} fun x ↦ sInf (φ x '' Y) := by
  have key : ∀ x ∈ {x ∈ X | BddBelow (φ x '' Y)}, ∀ x' ∈ {x ∈ X | BddBelow (φ x '' Y)},
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → ∀ y ∈ Y,
      p * sInf (φ x '' Y) + q * sInf (φ x' '' Y) ≤ φ (p • x + q • x') y := by
    intro x hx x' hx' p q hp hq hpq y hy
    refine le_trans ?_ ((hφ y hy).2 hx.1 hx'.1 hp hq hpq)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (csInf_le hx.2 (mem_image_of_mem _ hy)) hp)
      (mul_le_mul_of_nonneg_left (csInf_le hx'.2 (mem_image_of_mem _ hy)) hq)
  refine ⟨fun x hx x' hx' p q hp hq hpq ↦ ⟨hX hx.1 hx'.1 hp hq hpq, _, forall_mem_image.2
    (key x hx x' hx' p q hp hq hpq)⟩, fun x hx x' hx' p q hp hq hpq ↦ ?_⟩
  exact le_csInf (hY.image _) (forall_mem_image.2 (key x hx x' hx' p q hp hq hpq))

/-- **Konno's mountain climbing stops** ([HT, Section IX.1.1][HT], p. 450): let `y h` minimize
`φ (x h)` on `Y` and `x (h + 1)` minimize `φ · (y h)` on `X`, with all iterates in finite sets (the
vertices of `X` and `Y`). Then for some `h` the step to `x (h + 1)` does not decrease the value, and
`(x h, y h)` satisfies HT's necessary condition (4): each of the two points is a best response to
the other. -/
theorem exists_mountainClimbing_stop {X' Y' : Type*} {φ : X' → Y' → ℝ} {X V : Set X'}
    {Y W : Set Y'} (hV : V.Finite) (hW : W.Finite) {x : ℕ → X'} {y : ℕ → Y'}
    (hx : ∀ h, x h ∈ V) (hy : ∀ h, y h ∈ W) (hVX : V ⊆ X)
    (hyx : ∀ h, IsMinOn (φ (x h)) Y (y h)) (hWY : W ⊆ Y)
    (hxy : ∀ h, IsMinOn (φ · (y h)) X (x (h + 1))) :
    ∃ h, φ (x (h + 1)) (y h) = φ (x h) (y h) ∧ IsMinOn (φ · (y h)) X (x h) ∧
      IsMinOn (φ (x h)) Y (y h) := by
  by_contra! hcon
  have hlt : ∀ h, φ (x (h + 1)) (y h) < φ (x h) (y h) := fun h ↦ by
    refine lt_of_le_of_ne (isMinOn_iff.1 (hxy h) _ (hVX (hx h))) fun he ↦ hcon h he ?_ (hyx h)
    exact isMinOn_iff.2 fun u hu ↦ he ▸ isMinOn_iff.1 (hxy h) u hu
  have hanti : StrictAnti fun h ↦ φ (x h) (y h) := strictAnti_nat_of_succ_lt fun h ↦
    (isMinOn_iff.1 (hyx (h + 1)) _ (hWY (hy h))).trans_lt (hlt h)
  refine infinite_range_of_injective hanti.injective
    (((hV.prod hW).image fun z ↦ φ z.1 z.2).subset ?_)
  rintro _ ⟨h, rfl⟩
  exact ⟨(x h, y h), ⟨hx h, hy h⟩, rfl⟩

/-- **Boundedness below on a half-line** ([HT, Proposition IX.4][HT]): an infimum
`f x = inf_j (r j x + s j)` of affine functions, finite at `x₀`, is bounded below on the half-line
from `x₀` in the direction `u` if and only if all slopes `r j u` are nonnegative. The hypothesis
`hx₀` is missing in the book; see `ConvexAnalysis.not_bddBelow_and_forall_nonneg`. -/
theorem forall_le_add_smul_iff {J : Type*} {r : J → E →ₗ[ℝ] ℝ} {s : J → ℝ} {x₀ u : E}
    (hx₀ : BddBelow (range fun j ↦ r j x₀ + s j)) :
    (∃ m, ∀ θ : ℝ, 0 ≤ θ → ∀ j, m ≤ r j (x₀ + θ • u) + s j) ↔ ∀ j, 0 ≤ r j u := by
  constructor
  · rintro ⟨m, hm⟩ j
    by_contra! hneg
    have h := hm (max 0 ((m - r j x₀ - s j - 1) / r j u)) (le_max_left _ _) j
    have h2 : max 0 ((m - r j x₀ - s j - 1) / r j u) * r j u ≤ m - r j x₀ - s j - 1 := by
      calc _ ≤ (m - r j x₀ - s j - 1) / r j u * r j u :=
            mul_le_mul_of_nonpos_right (le_max_right _ _) hneg.le
        _ = _ := div_mul_cancel₀ _ hneg.ne
    simp only [map_add, map_smul, smul_eq_mul] at h
    linarith
  · intro h
    obtain ⟨m, hm⟩ := hx₀
    refine ⟨m, fun θ hθ j ↦ ?_⟩
    have h1 : m ≤ r j x₀ + s j := hm ⟨j, rfl⟩
    have h2 := mul_nonneg hθ (h j)
    simp only [map_add, map_smul, smul_eq_mul]
    linarith

/-- **A counterexample to [HT, Proposition IX.4][HT] without a finite value at `x₀`**, also for the
bilinear program `min x y - y` for `x, y ≥ 0`: with `r y = y`, `s y = -y` over `y ≥ 0`, all slopes
in the direction `u = 1` are nonnegative, but the infimum is `-∞` at `x₀ = 0`. -/
theorem not_bddBelow_and_forall_nonneg :
    (∀ y : NNReal, 0 ≤ ((y : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1) ∧
      ¬ ∃ m, ∀ θ : ℝ, 0 ≤ θ → ∀ y : NNReal,
        m ≤ ((y : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (0 + θ • 1) + -(y : ℝ) := by
  refine ⟨fun y ↦ by simp, fun ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-m)
  have := hm 0 le_rfl n
  simp at this
  linarith

end Bilinear

section LocalMin

variable {E F : Type*} [TopologicalSpace E] {X : Set E} {x₀ : E} {φ : E → F → ℝ} {y₀ : F}

/-- **A unique best response gives a local minimizer** ([HT, Proposition IX.2][HT] for a polytope
`Y = conv t`): suppose that `x₀` minimizes `φ · y₀` on `X` and that `y₀` is the only minimizer of
`φ x₀` among the points of `t`. Then `φ x₀ y₀ ≤ φ x y` for all `x ∈ X` near `x₀` and all `y ∈ Y`:
`x₀` is a local minimizer of `x ↦ min_{y ∈ Y} φ x y`. -/
theorem eventually_forall_le_convexHull [AddCommGroup F] [Module ℝ F] {t : Set F} (ht : t.Finite)
    (hc : ∀ w ∈ t, ContinuousWithinAt (φ · w) X x₀)
    (hφ : ∀ x ∈ X, ConcaveOn ℝ (convexHull ℝ t) (φ x))
    (hx₀ : ∀ x ∈ X, φ x₀ y₀ ≤ φ x y₀)
    (hy₀ : ∀ w ∈ t, w ≠ y₀ → φ x₀ y₀ < φ x₀ w) :
    ∀ᶠ x in 𝓝[X] x₀, ∀ y ∈ convexHull ℝ t, φ x₀ y₀ ≤ φ x y := by
  have h : ∀ᶠ x in 𝓝[X] x₀, ∀ w ∈ t, φ x₀ y₀ ≤ φ x w := by
    rw [eventually_all_finite ht]
    intro w hw
    by_cases hwy : w = y₀
    · subst hwy
      exact eventually_mem_nhdsWithin.mono hx₀
    · exact ((hc w hw).eventually_const_lt (hy₀ w hw hwy)).mono fun x hx ↦ hx.le
  filter_upwards [h, eventually_mem_nhdsWithin] with x hx hxX y hy
  obtain ⟨w, hw, hwy⟩ := (hφ x hxX).exists_le_of_mem_convexHull (subset_convexHull ℝ t) hy
  exact (hx w hw).trans hwy

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} [Finite κ]
  {b : κ → F →L[ℝ] ℝ} {β : κ → ℝ}

/-- **A unique best response gives a local minimizer**, for an unbounded polyhedron
`Y = {y | ∀ k, b k y ≤ β k}` ([HT, Proposition IX.2][HT], whose proof covers bounded `Y`). The
uniqueness implies that `Y` contains no line. The objective is `c x + B x y`, with `B x` linear and
`B`, `c` continuous at `x₀` within `X`. -/
theorem eventually_forall_le_polyhedron {B : E → F →L[ℝ] ℝ} {c : E → ℝ}
    (hB : ContinuousWithinAt B X x₀) (hc : ContinuousWithinAt c X x₀)
    (hy₀Y : ∀ k, b k y₀ ≤ β k) (hx₀ : ∀ x ∈ X, c x₀ + B x₀ y₀ ≤ c x + B x y₀)
    (hy₀ : ∀ y, (∀ k, b k y ≤ β k) → y ≠ y₀ → B x₀ y₀ < B x₀ y) :
    ∀ᶠ x in 𝓝[X] x₀, ∀ y, (∀ k, b k y ≤ β k) → c x₀ + B x₀ y₀ ≤ c x + B x y := by
  have hline : ∀ v, (∀ k, b k v = 0) → v = 0 := by
    intro v hv
    by_contra hv0
    have h1 := hy₀ (y₀ + v) (fun k ↦ by simpa [hv k] using hy₀Y k) (by simpa using hv0)
    have h2 := hy₀ (y₀ - v) (fun k ↦ by simpa [hv k] using hy₀Y k) (by simpa using hv0)
    rw [map_add] at h1
    rw [map_sub] at h2
    linarith
  have : FiniteDimensional ℝ F := Module.Finite.of_injective
    (LinearMap.pi fun k ↦ (b k : F →ₗ[ℝ] ℝ)) ((injective_iff_map_eq_zero _).2 fun v hv ↦
      hline v fun k ↦ congrFun hv k)
  have : ProperSpace F := FiniteDimensional.proper_real F
  -- the recession directions of norm one form a compact set, on which `B x₀` is positive
  have hK : IsCompact ({u : F | ∀ k, b k u ≤ 0} ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left (isClosed_setOf_forall_le b fun _ ↦ 0)
  have hpos : ∀ u ∈ {u : F | ∀ k, b k u ≤ 0} ∩ Metric.sphere 0 1, 0 < B x₀ u := by
    rintro u ⟨hu, hu1⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    have := hy₀ (y₀ + u) (fun k ↦ by rw [map_add]; linarith [hy₀Y k, hu k]) (by simpa using hu0)
    rw [map_add] at this
    linarith
  have hrec : ∀ᶠ x in 𝓝[X] x₀, ∀ u, (∀ k, b k u ≤ 0) → 0 ≤ B x u := by
    have hev : ∀ᶠ x in 𝓝[X] x₀, ∀ u ∈ {u : F | ∀ k, b k u ≤ 0} ∩ Metric.sphere 0 1,
        0 < B x u := by
      rcases ({u : F | ∀ k, b k u ≤ 0} ∩ Metric.sphere 0 1).eq_empty_or_nonempty with h | h
      · simp [h]
      obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn h (B x₀).continuous.continuousOn
      have h0 := hpos u₀ hu₀
      filter_upwards [Metric.continuousWithinAt_iff'.1 hB _ h0] with x hx u hu
      have h1 := (B x - B x₀).le_opNorm u
      rw [mem_sphere_zero_iff_norm.1 hu.2, mul_one, ← dist_eq_norm] at h1
      have h2 := isMinOn_iff.1 hmin u hu
      have h4 := (abs_lt.1 ((Real.norm_eq_abs _).symm.trans_lt (h1.trans_lt hx))).1
      rw [show (B x - B x₀) u = B x u - B x₀ u from rfl] at h4
      linarith
    filter_upwards [hev] with x hx u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have := hx (‖u‖⁻¹ • u) ⟨fun k ↦ by
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hn.le) (hu k), by
        simp [norm_smul, hn.ne']⟩
      rw [map_smul, smul_eq_mul] at this
      exact (pos_of_mul_pos_right this (inv_nonneg.2 hn.le)).le
  have hfin := finite_extremePoints_polyhedron (fun k ↦ (b k : F →ₗ[ℝ] ℝ)) β
  have hvert : ∀ᶠ x in 𝓝[X] x₀, ∀ w ∈ {y | ∀ k, (b k : F →ₗ[ℝ] ℝ) y ≤ β k}.extremePoints ℝ,
      c x₀ + B x₀ y₀ ≤ c x + B x w := by
    rw [eventually_all_finite hfin]
    intro w hw
    by_cases hwy : w = y₀
    · subst hwy
      exact eventually_mem_nhdsWithin.mono hx₀
    · have hcont : ContinuousWithinAt (fun x ↦ c x + B x w) X x₀ :=
        hc.add (hB.clm_apply continuousWithinAt_const)
      exact (hcont.eventually_const_lt (u := c x₀ + B x₀ y₀)
        (by linarith [hy₀ w (extremePoints_subset hw) hwy])).mono fun x hx ↦ hx.le
  filter_upwards [hrec, hvert] with x hx hxv y hy
  obtain ⟨w, hw, hwy⟩ := ConcaveOn.exists_mem_extremePoints_le_polyhedron
    (a := fun k ↦ (b k : F →ₗ[ℝ] ℝ)) (β := β)
    ((B x : F →ₗ[ℝ] ℝ).concaveOn (convex_setOf_forall_le _ β))
    ((bddBelow_image_polyhedron_iff ⟨y₀, hy₀Y⟩ _).2 hx) hline hy
  have := hxv w hw
  have hwy' : B x w ≤ B x y := hwy
  linarith

end LocalMin

/-! ### Complementarity problems -/

section Complementarity

variable {E ι : Type*} [Fintype ι] {D : Set E} {g h : E → ι → ℝ} {x : E}

/-- `x` solves the complementarity problem of `g` and `h` on `D`: `x ∈ D`, `g x ≥ 0`, `h x ≥ 0`, and
for every `i` one of `g x i`, `h x i` is `0` (written as `g x ⬝ᵥ h x = 0`). The linear
complementarity problem is `D = univ`, `g = id`, `h x = M *ᵥ x + q` ([HT, Section IX.2][HT]). -/
def IsComplementaritySolution (D : Set E) (g h : E → ι → ℝ) (x : E) : Prop :=
  x ∈ D ∧ 0 ≤ g x ∧ 0 ≤ h x ∧ g x ⬝ᵥ h x = 0

/-- The objective `∑ i, min (g x i) (h x i)` of the concave minimization problem that belongs to a
complementarity problem ([HT, Section I.2.5][HT]). -/
def complementarityGap (g h : E → ι → ℝ) (x : E) : ℝ := ∑ i, min (g x i) (h x i)

/-- The gap is nonnegative at feasible points. -/
theorem complementarityGap_nonneg (hg : 0 ≤ g x) (hh : 0 ≤ h x) : 0 ≤ complementarityGap g h x :=
  Finset.sum_nonneg fun i _ ↦ le_min (hg i) (hh i)

/-- The solutions of a complementarity problem are the feasible points with gap `0`
([HT, Theorem I.5][HT]; [HT, Proposition IX.5][HT] for `g = id`). -/
theorem isComplementaritySolution_iff :
    IsComplementaritySolution D g h x ↔
      (x ∈ D ∧ 0 ≤ g x ∧ 0 ≤ h x) ∧ complementarityGap g h x = 0 := by
  rw [IsComplementaritySolution, ← and_assoc, ← and_assoc, ← and_assoc]
  refine and_congr_right fun ⟨⟨_, hg⟩, hh⟩ ↦ ?_
  rw [dotProduct, complementarityGap,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hg i) (hh i),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ le_min (hg i) (hh i)]
  refine forall₂_congr fun i _ ↦ ?_
  have hgi : 0 ≤ g x i := hg i
  have hhi : 0 ≤ h x i := hh i
  rw [mul_eq_zero]
  constructor
  · rintro (h0 | h0) <;> simp [h0, hgi, hhi]
  · intro h0
    rcases min_choice (g x i) (h x i) with h1 | h1
    · exact .inl (h1 ▸ h0)
    · exact .inr (h1 ▸ h0)

/-- **Complementarity as concave minimization** ([HT, Theorem I.5][HT]): if a complementarity
problem has a solution, its solutions are the minimizers of the gap on the feasible set. -/
theorem isComplementaritySolution_iff_isMinOn (hex : ∃ z, IsComplementaritySolution D g h z) :
    IsComplementaritySolution D g h x ↔ x ∈ {x ∈ D | 0 ≤ g x ∧ 0 ≤ h x} ∧
      IsMinOn (complementarityGap g h) {x ∈ D | 0 ≤ g x ∧ 0 ≤ h x} x := by
  obtain ⟨z, hz⟩ := hex
  rw [isComplementaritySolution_iff] at hz ⊢
  refine and_congr_right fun hx ↦ ⟨fun h0 ↦ isMinOn_iff.2 fun y hy ↦ ?_, fun hmin ↦ ?_⟩
  · exact h0 ▸ complementarityGap_nonneg hy.2.1 hy.2.2
  · exact le_antisymm (hz.2 ▸ isMinOn_iff.1 hmin z hz.1) (complementarityGap_nonneg hx.2.1 hx.2.2)

variable [AddCommGroup E] [Module ℝ E]

/-- The gap of concave functions is concave. -/
theorem concaveOn_complementarityGap {C : Set E} (hC : Convex ℝ C)
    (hg : ∀ i, ConcaveOn ℝ C (g · i)) (hh : ∀ i, ConcaveOn ℝ C (h · i)) :
    ConcaveOn ℝ C (complementarityGap g h) := by
  refine ⟨hC, fun x hx y hy p q hp hq hpq ↦ ?_⟩
  simp only [complementarityGap, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ ((hg i).inf (hh i)).2 hx hy hp hq hpq

omit [AddCommGroup E] [Module ℝ E] in
/-- **Solutions at extreme points** ([HT, Proposition IX.6][HT]): a solvable concave
complementarity problem (`g = id`, every `h · i` concave on `ℝⁿ`) has a solution that is an extreme
point of the feasible set `{x | x ≥ 0, h x ≥ 0}`. -/
theorem exists_mem_extremePoints_isComplementaritySolution {h : (ι → ℝ) → ι → ℝ}
    (hh : ∀ i, ConcaveOn ℝ univ (h · i)) (hex : ∃ z, IsComplementaritySolution univ id h z) :
    ∃ x ∈ {x | 0 ≤ x ∧ 0 ≤ h x}.extremePoints ℝ, IsComplementaritySolution univ id h x := by
  have hcont : ∀ i, Continuous (h · i) := fun i ↦ (hh i).locallyLipschitz.continuous
  have hset : {x ∈ (univ : Set (ι → ℝ)) | 0 ≤ id x ∧ 0 ≤ h x} = {x | 0 ≤ x ∧ 0 ≤ h x} := by
    ext x; simp
  have hconv : Convex ℝ {x | 0 ≤ x ∧ 0 ≤ h x} := by
    refine fun x hx y hy p q hp hq hpq ↦ ⟨?_, fun i ↦ ?_⟩
    · exact add_nonneg (smul_nonneg hp hx.1) (smul_nonneg hq hy.1)
    · refine le_trans ?_ ((hh i).2 (mem_univ x) (mem_univ y) hp hq hpq)
      exact add_nonneg (mul_nonneg hp (hx.2 i)) (mul_nonneg hq (hy.2 i))
  have hcl : IsClosed {x | 0 ≤ x ∧ 0 ≤ h x} :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (continuous_pi hcont))
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
  have hℓ : ∀ x, ℓ x = ∑ i, x i := fun x ↦ by simp [ℓ]
  have hcomp : ∀ c, IsCompact ({x | 0 ≤ x ∧ 0 ≤ h x} ∩ {x | ℓ x ≤ c}) := fun c ↦ by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ ↦ c)).of_isClosed_subset
      (hcl.inter (isClosed_le ℓ.continuous continuous_const)) fun x hx ↦ ⟨hx.1.1, fun i ↦ ?_⟩
    have h1 : ∑ i, x i ≤ c := hℓ x ▸ hx.2
    exact (Finset.single_le_sum (fun j _ ↦ hx.1.1 j) (Finset.mem_univ i)).trans h1
  have hgap : Continuous (complementarityGap id h) := by
    unfold complementarityGap
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).min (hcont i)
  obtain ⟨z, hz⟩ := hex
  have hz' := (isComplementaritySolution_iff_isMinOn ⟨z, hz⟩).1 hz
  rw [hset] at hz'
  obtain ⟨x, hx, hmin⟩ := ConcaveOn.exists_mem_extremePoints_isMinOn_of_isCompact_inter
    (concaveOn_complementarityGap hconv (g := id) (h := h)
      (fun i ↦ (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).concaveOn hconv)
      fun i ↦ (hh i).subset (subset_univ _) hconv)
    ℓ hcomp (hgap.lowerSemicontinuous.lowerSemicontinuousOn _) ⟨z, hz'⟩
  refine ⟨x, hx, (isComplementaritySolution_iff_isMinOn ⟨z, hz⟩).2 ?_⟩
  rw [hset]
  exact ⟨extremePoints_subset hx, hmin⟩

/-- **A solvable linear complementarity problem has a solution at a vertex** of
`{x | x ≥ 0, M x + q ≥ 0}` ([HT, Proposition IX.6][HT]). -/
theorem exists_mem_extremePoints_isComplementaritySolution_lcp (M : Matrix ι ι ℝ) (q : ι → ℝ)
    (hex : ∃ z, 0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧ z ⬝ᵥ (M *ᵥ z + q) = 0) :
    ∃ x ∈ {x | 0 ≤ x ∧ 0 ≤ M *ᵥ x + q}.extremePoints ℝ, x ⬝ᵥ (M *ᵥ x + q) = 0 := by
  obtain ⟨z, hz⟩ := hex
  obtain ⟨x, hx, hsol⟩ := exists_mem_extremePoints_isComplementaritySolution
    (h := fun x ↦ M *ᵥ x + q)
    (fun i ↦ ((LinearMap.proj i ∘ₗ M.mulVecLin).concaveOn convex_univ).add_const (q i))
    ⟨z, mem_univ z, hz⟩
  exact ⟨x, hx, hsol.2.2.2⟩

/-- **A solution from the mixed integer form** (the first half of [HT, Proposition IX.8][HT]): from
a feasible point `(α, y, z)` of the mixed integer program with `α > 0`, the point `α⁻¹ y` solves the
linear complementarity problem. The point need not be optimal. -/
theorem lcp_inv_smul_of_mip {M : Matrix ι ι ℝ} {q : ι → ℝ} {α : ℝ} {y z : ι → ℝ} (hα : 0 < α)
    (hz : ∀ i, z i = 0 ∨ z i = 1)
    (h : ∀ i, 0 ≤ (M *ᵥ y) i + q i * α ∧ (M *ᵥ y) i + q i * α ≤ 1 - z i ∧ 0 ≤ y i ∧ y i ≤ z i) :
    0 ≤ α⁻¹ • y ∧ 0 ≤ M *ᵥ (α⁻¹ • y) + q ∧ (α⁻¹ • y) ⬝ᵥ (M *ᵥ (α⁻¹ • y) + q) = 0 := by
  have e : ∀ i, (M *ᵥ (α⁻¹ • y) + q) i = α⁻¹ * ((M *ᵥ y) i + q i * α) := fun i ↦ by
    rw [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨fun i ↦ mul_nonneg (inv_pos.2 hα).le (h i).2.2.1, fun i ↦ ?_,
    Finset.sum_eq_zero fun i _ ↦ ?_⟩
  · rw [e]
    exact mul_nonneg (inv_pos.2 hα).le (h i).1
  · rw [e, Pi.smul_apply, smul_eq_mul]
    obtain ⟨h1, h2, h3, h4⟩ := h i
    rcases hz i with hi | hi
    · rw [hi] at h4
      simp [le_antisymm h4 h3]
    · rw [hi, sub_self] at h2
      simp [le_antisymm h2 h1]

/-- **The mixed integer form of the linear complementarity problem** (Pardalos–Rosen;
[HT, Proposition IX.8][HT]): the problem has a solution if and only if the mixed integer system has
one with `α > 0`. -/
theorem exists_lcp_iff_exists_mip (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    (∃ x, 0 ≤ x ∧ 0 ≤ M *ᵥ x + q ∧ x ⬝ᵥ (M *ᵥ x + q) = 0) ↔
      ∃ (α : ℝ) (y z : ι → ℝ), 0 < α ∧ α ≤ 1 ∧ (∀ i, z i = 0 ∨ z i = 1) ∧
        ∀ i, 0 ≤ (M *ᵥ y) i + q i * α ∧ (M *ᵥ y) i + q i * α ≤ 1 - z i ∧
          0 ≤ y i ∧ y i ≤ z i := by
  classical
  constructor
  · rintro ⟨x, hx, hw, h0⟩
    have h0' : ∀ i, x i = 0 ∨ (M *ᵥ x + q) i = 0 := fun i ↦ mul_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hx i) (hw i)).1 h0 i
        (Finset.mem_univ i))
    -- a bound for all components
    obtain ⟨c, hc1, hcx, hcw⟩ : ∃ c : ℝ, 1 ≤ c ∧ (∀ i, x i ≤ c) ∧ ∀ i, (M *ᵥ x + q) i ≤ c := by
      have h1 : ∀ i, x i ≤ ∑ j, x j := fun i ↦
        Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)
      have h2 : ∀ i, (M *ᵥ x + q) i ≤ ∑ j, (M *ᵥ x + q) j := fun i ↦
        Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i)
      have h3 : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
      have h4 : 0 ≤ ∑ j, (M *ᵥ x + q) j := Finset.sum_nonneg fun j _ ↦ hw j
      exact ⟨1 + ∑ j, x j + ∑ j, (M *ᵥ x + q) j, by linarith, fun i ↦ by linarith [h1 i],
        fun i ↦ by linarith [h2 i]⟩
    have hc : 0 < c := one_pos.trans_le hc1
    refine ⟨c⁻¹, c⁻¹ • x, fun i ↦ if x i = 0 then 0 else 1, inv_pos.2 hc, inv_le_one_of_one_le₀ hc1,
      fun i ↦ by dsimp only; split_ifs <;> simp, fun i ↦ ?_⟩
    have e : (M *ᵥ (c⁻¹ • x)) i + q i * c⁻¹ = c⁻¹ * (M *ᵥ x + q) i := by
      rw [mulVec_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hle : ∀ t ≤ c, c⁻¹ * t ≤ 1 := fun t ht ↦ by
      rw [inv_mul_le_iff₀ hc, mul_one]
      exact ht
    rw [e]
    refine ⟨mul_nonneg (inv_pos.2 hc).le (hw i), ?_, mul_nonneg (inv_pos.2 hc).le (hx i), ?_⟩
    · dsimp only
      split_ifs with h
      · simpa using hle _ (hcw i)
      · simp [(h0' i).resolve_left h]
    · dsimp only
      split_ifs with h
      · simp [h]
      · exact hle _ (hcx i)
  · rintro ⟨α, y, z, hα, -, hz, h⟩
    exact ⟨_, lcp_inv_smul_of_mip hα hz h⟩

end Complementarity

/-! ### Linear programs with a reverse convex constraint -/

section ReverseConvex

/-- The problem with the constraints `x ∈ D` and `f x ≤ α` is regular: every feasible point is a
limit of points of `D` with `f x < α` ([HT, Definition IX.1][HT]). -/
def IsRegularLRCP {E : Type*} [TopologicalSpace E] (D : Set E) (f : E → ℝ) (α : ℝ) : Prop :=
  D ∩ {x | f x ≤ α} ⊆ closure (D ∩ {x | f x < α})

/-- **The parametric form** ([HT, Proposition IX.9][HT]): the least `θ` for which some `x ∈ D` has
`c x ≤ θ` and `f x ≤ α` is the minimum of `c` under the constraints `x ∈ D`, `f x ≤ α`. -/
theorem isLeast_pcp_iff {E : Type*} {D : Set E} {f c : E → ℝ} {α θ : ℝ} :
    IsLeast {θ | ∃ x ∈ D, c x ≤ θ ∧ f x ≤ α} θ ↔
      ∃ x ∈ D ∩ {x | f x ≤ α}, c x = θ ∧ IsMinOn c (D ∩ {x | f x ≤ α}) x := by
  constructor
  · rintro ⟨⟨x, hx, hcx, hfx⟩, hθ⟩
    have h : c x = θ := le_antisymm hcx (hθ ⟨x, hx, le_rfl, hfx⟩)
    exact ⟨x, ⟨hx, hfx⟩, h, isMinOn_iff.2 fun y hy ↦ h ▸ hθ ⟨y, hy.1, le_rfl, hy.2⟩⟩
  · rintro ⟨x, hx, rfl, hmin⟩
    exact ⟨⟨x, hx.1, le_rfl, hx.2⟩, fun θ ⟨y, hy, hcy, hfy⟩ ↦
      (isMinOn_iff.1 hmin y ⟨hy, hfy⟩).trans hcy⟩

section Criterion

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {D : Set E} {f : E → ℝ} {α : ℝ} {x₀ w : E}

/-- Between a point with `f x < α` and one with `f w ≥ α` and a smaller value of `c` there is a
point with `f y = α` and `c y < c x`. -/
private theorem exists_apply_eq_and_lt {c : E →ₗ[ℝ] ℝ} (hD : Convex ℝ D) (hf : ContinuousOn f D)
    (hw : w ∈ D) (hfw : α ≤ f w) {x : E} (hx : x ∈ D) (hfx : f x < α) (hc : c w < c x) :
    ∃ y ∈ D, f y = α ∧ c y < c x := by
  have hseg : MapsTo (AffineMap.lineMap (k := ℝ) x w) (Icc 0 1) D := fun t ht ↦ by
    rw [AffineMap.lineMap_apply_module]
    exact hD hx hw (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hcont : ContinuousOn (fun t : ℝ ↦ f (AffineMap.lineMap x w t)) (Icc 0 1) :=
    hf.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn hseg
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hcont
    (show α ∈ Icc _ _ by simpa using ⟨hfx.le, hfw⟩)
  have hft' : f (AffineMap.lineMap x w t) = α := hft
  refine ⟨_, hseg ht, hft', ?_⟩
  have ht0 : 0 < t := by
    refine ht.1.lt_of_ne ?_
    rintro rfl
    rw [AffineMap.lineMap_apply_zero] at hft'
    exact hfx.ne hft'
  rw [AffineMap.lineMap_apply_module]
  simp only [map_add, map_smul, smul_eq_mul]
  nlinarith

/-- **Necessary condition** ([HT, Theorem IX.4][HT]): let `w ∈ D` be a point as in HT's (27), with
`f w ≥ α` and `c w < c x` for all `x ∈ D` with `f x < α`. If a feasible `x₀` is optimal, then
`f x ≥ α` for all `x ∈ D` with `c x ≤ c x₀`. -/
theorem le_apply_of_isMinOn_reverseConvex {c : E →ₗ[ℝ] ℝ} (hD : Convex ℝ D)
    (hf : ContinuousOn f D) (hw : w ∈ D) (hfw : α ≤ f w)
    (hcw : ∀ x ∈ D, f x < α → c w < c x) (hmin : IsMinOn c (D ∩ {x | f x ≤ α}) x₀) :
    ∀ x ∈ D, c x ≤ c x₀ → α ≤ f x := by
  intro x hx hcx
  by_contra! hfx
  obtain ⟨y, hy, hfy, hcy⟩ := exists_apply_eq_and_lt hD hf hw hfw hx hfx (hcw x hx hfx)
  exact ((isMinOn_iff.1 hmin y ⟨hy, hfy.le⟩).trans_lt hcy).not_ge hcx

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- **Sufficient condition** ([HT, Theorem IX.4][HT]) for a regular problem. It needs neither
convexity nor continuity of `f`, nor the point `w`. -/
theorem isMinOn_reverseConvex_of_le_apply {c : E →L[ℝ] ℝ} (hreg : IsRegularLRCP D f α)
    (h : ∀ x ∈ D, c x ≤ c x₀ → α ≤ f x) : IsMinOn c (D ∩ {x | f x ≤ α}) x₀ := by
  refine isMinOn_iff.2 fun x hx ↦ ?_
  by_contra! hlt
  obtain ⟨y, hcy, hy, hfy⟩ := mem_closure_iff.1 (hreg hx) {y | c y < c x₀}
    (isOpen_lt c.continuous continuous_const) hlt
  exact (h y hy (le_of_lt hcy)).not_gt hfy

/-- **The optimality criterion for a reverse convex constraint** ([HT, Theorem IX.4][HT]): in a
regular problem, a feasible point `x₀` is optimal if and only if no point of `D` with `c x ≤ c x₀`
satisfies `f x < α`. The feasibility of `x₀` is not a hypothesis, since `IsMinOn` does not contain
it; for other `x₀` the theorem characterizes when `c x₀` is a lower bound. -/
theorem isMinOn_reverseConvex_iff {c : E →L[ℝ] ℝ} (hD : Convex ℝ D)
    (hf : ContinuousOn f D) (hw : w ∈ D) (hfw : α ≤ f w)
    (hcw : ∀ x ∈ D, f x < α → c w < c x) (hreg : IsRegularLRCP D f α) :
    IsMinOn c (D ∩ {x | f x ≤ α}) x₀ ↔ ∀ x ∈ D, c x ≤ c x₀ → α ≤ f x :=
  ⟨le_apply_of_isMinOn_reverseConvex (c := (c : E →ₗ[ℝ] ℝ)) hD hf hw hfw hcw,
    isMinOn_reverseConvex_of_le_apply hreg⟩

/-- The reverse convex constraint is binding at every solution, if `c` has a smaller value somewhere
on `D` (a step in the proof of [HT, Proposition IX.11][HT]). -/
theorem apply_eq_of_isMinOn_reverseConvex {c : E →ₗ[ℝ] ℝ} (hD : Convex ℝ D)
    (hf : ContinuousOn f D) (hx₀ : x₀ ∈ D ∩ {x | f x ≤ α}) (hw : w ∈ D) (hcw : c w < c x₀)
    (hmin : IsMinOn c (D ∩ {x | f x ≤ α}) x₀) : f x₀ = α := by
  refine le_antisymm hx₀.2 (not_lt.1 fun hlt ↦ ?_)
  have hfw : α ≤ f w := by
    by_contra! h
    exact (isMinOn_iff.1 hmin w ⟨hw, h.le⟩).not_gt hcw
  obtain ⟨y, hy, hfy, hcy⟩ := exists_apply_eq_and_lt hD hf hw hfw hx₀.1 hlt hcw
  exact (isMinOn_iff.1 hmin y ⟨hy, hfy.le⟩).not_gt hcy

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- **Convergence under perturbation** ([HT, Theorem IX.5][HT]): let `x k ∈ D` satisfy the
perturbed constraint `f x - ε k x ≤ α` and the criterion of [HT, Theorem IX.4][HT] for it, where
`ε k > 0` tends to `0` uniformly on `D`. Then every cluster point of `x` is optimal for the original
problem, regular or not. -/
theorem isMinOn_of_mapClusterPt_reverseConvex {c : E →L[ℝ] ℝ} (hD : IsClosed D)
    (hf : ContinuousOn f D) {ε : ℕ → E → ℝ} {δ : ℕ → ℝ} (hε : ∀ k, ∀ y ∈ D, 0 < ε k y)
    (hεδ : ∀ k, ∀ y ∈ D, ε k y ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0)) {x : ℕ → E}
    (hxD : ∀ k, x k ∈ D) (hfx : ∀ k, f (x k) - ε k (x k) ≤ α)
    (hcrit : ∀ k, ∀ y ∈ D, c y ≤ c (x k) → α ≤ f y - ε k y) {z : E}
    (hz : MapClusterPt z atTop x) :
    z ∈ D ∩ {x | f x ≤ α} ∧ IsMinOn c (D ∩ {x | f x ≤ α}) z := by
  have hzD : z ∈ D := hD.mem_of_mapClusterPt hz (.of_forall hxD)
  refine ⟨⟨hzD, ?_⟩, isMinOn_iff.2 fun y hy ↦ ?_⟩
  · refine not_lt.1 fun (hlt : α < f z) ↦ ?_
    have h1 : ∀ᶠ y in 𝓝 z, y ∈ D → α + (f z - α) / 2 < f y := eventually_nhdsWithin_iff.1
      ((hf z hzD).eventually_const_lt (by linarith))
    have h2 : ∀ᶠ k in atTop, δ k < (f z - α) / 2 := hδ.eventually_lt_const (by linarith)
    obtain ⟨k, hk1, hk2⟩ := ((hz.frequently h1).and_eventually h2).exists
    linarith [hk1 (hxD k), hfx k, hεδ k _ (hxD k)]
  · refine (isClosed_le c.continuous continuous_const).mem_of_mapClusterPt hz
      (.of_forall fun k ↦ not_lt.1 fun (hlt : c y < c (x k)) ↦ ?_)
    have := hcrit k y hy.1 hlt.le
    have h1 : f y ≤ α := hy.2
    linarith [hε k y hy.1]

end Criterion

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E} {f : E → ℝ} {α : ℝ}

/-- **Small perturbations are regular** ([HT, Proposition IX.13][HT]): if `f` is concave on `D` and
`D` has finitely many extreme points, the problem with `f x - ε (‖x‖² + 1) ≤ α` is regular for all
small `ε > 0`. Neither continuity of `f` nor boundedness of `D` is needed. -/
theorem eventually_isRegularLRCP_sub (hf : ConcaveOn ℝ D f) (hfin : (D.extremePoints ℝ).Finite) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsRegularLRCP D (fun x ↦ f x - ε * (‖x‖ ^ 2 + 1)) α := by
  have hvert : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ D.extremePoints ℝ, f v - ε * (‖v‖ ^ 2 + 1) ≠ α := by
    rw [eventually_all_finite hfin]
    intro v _
    rcases le_or_gt (f v) α with h | h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have : 0 < ε * (‖v‖ ^ 2 + 1) := mul_pos hε (by positivity)
      exact ne_of_lt (by linarith)
    · have hc : Tendsto (fun ε : ℝ ↦ f v - ε * (‖v‖ ^ 2 + 1)) (𝓝[>] 0) (𝓝 (f v)) := by
        have : Continuous fun ε : ℝ ↦ f v - ε * (‖v‖ ^ 2 + 1) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (hc.eventually_const_lt h).mono fun ε hε ↦ hε.ne'
  filter_upwards [hvert, self_mem_nhdsWithin] with ε hvε hε x hx
  have hε0 : 0 < ε := hε
  rcases (show f x - ε * (‖x‖ ^ 2 + 1) ≤ α from hx.2).lt_or_eq with hlt | heq
  · exact subset_closure ⟨hx.1, hlt⟩
  -- `x` is no vertex: it divides a segment of `D`
  have hnot : x ∉ D.extremePoints ℝ := fun h ↦ hvε x h heq
  obtain ⟨y, hy, z, hz, hxyz, hne⟩ : ∃ y ∈ D, ∃ z ∈ D, x ∈ openSegment ℝ y z ∧ y ≠ z := by
    rw [mem_extremePoints] at hnot
    push Not at hnot
    obtain ⟨y, hy, z, hz, hxyz, h⟩ := hnot hx.1
    refine ⟨y, hy, z, hz, hxyz, ?_⟩
    rintro rfl
    rw [openSegment_same, mem_singleton_iff] at hxyz
    exact h hxyz.symm hxyz.symm
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hxyz
  set x := p • y + q • z with hxdef
  have hseg : ∀ s : ℝ, -q ≤ s → s ≤ p → x + s • (z - y) ∈ D := fun s h1 h2 ↦ by
    have : x + s • (z - y) = (p - s) • y + (q + s) • z := by rw [hxdef]; module
    rw [this]
    exact hf.1 hy hz (by linarith) (by linarith) (by linarith)
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • (z - y) ∈ U ∧ x + (-s) • (z - y) ∈ U ∧
      s < p ∧ s < q := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h1 : ContinuousAt (fun s : ℝ ↦ x + s • (z - y)) 0 := by fun_prop
    have h2 : ContinuousAt (fun s : ℝ ↦ x + (-s) • (z - y)) 0 := by fun_prop
    have h1' : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • (z - y) ∈ U := h1.preimage_mem_nhds (by simpa using hU)
    have h2' : ∀ᶠ s in 𝓝 (0 : ℝ), x + (-s) • (z - y) ∈ U := h2.preimage_mem_nhds (by simpa using hU)
    exact h1'.and (h2'.and ((eventually_lt_nhds hp).and (eventually_lt_nhds hq)))
  obtain ⟨s, ⟨hs1, hs2, hsp, hsq⟩, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs0' : 0 < s := hs0
  have hD1 := hseg s (by linarith) hsp.le
  have hD2 := hseg (-s) (by linarith) (by linarith)
  -- strict concavity at the midpoint `x`
  have hmid := hf.2 hD1 hD2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hx2 : (1 / 2 : ℝ) • (x + s • (z - y)) + (1 / 2 : ℝ) • (x + (-s) • (z - y)) = x := by module
  rw [hx2] at hmid
  simp only [smul_eq_mul] at hmid
  have hpar := parallelogram_law_with_norm ℝ x (s • (z - y))
  have hneg : x + (-s) • (z - y) = x - s • (z - y) := by module
  have hn : 0 < ‖s • (z - y)‖ := norm_pos_iff.2 (smul_ne_zero hs0'.ne' (sub_ne_zero.2 hne.symm))
  have hn2 : 0 < ε * ‖s • (z - y)‖ ^ 2 := by positivity
  rw [hneg] at hmid hD2 hs2
  have hsum : (f (x + s • (z - y)) - ε * (‖x + s • (z - y)‖ ^ 2 + 1)) +
      (f (x - s • (z - y)) - ε * (‖x - s • (z - y)‖ ^ 2 + 1)) < α + α := by
    have h1 := congrArg (ε * ·) hpar
    linarith
  rcases lt_or_ge (f (x + s • (z - y)) - ε * (‖x + s • (z - y)‖ ^ 2 + 1)) α with h | h
  · exact ⟨_, hs1, hD1, h⟩
  · have h2 : f (x - s • (z - y)) - ε * (‖x - s • (z - y)‖ ^ 2 + 1) < α := by linarith
    exact ⟨_, hs2, hD2, h2⟩

end Perturbation

section Edge

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Type*} [Finite κ] {a : κ → E →ₗ[ℝ] ℝ}
  {β : κ → ℝ} {f : E → ℝ} {α : ℝ} {c : E →ₗ[ℝ] ℝ}

/-- Below every feasible point of a reverse convex constraint there is one on an edge (or at a
vertex) of the polyhedron with the same value of `c`, if the polyhedron has no recession direction
in the kernel of `c`. -/
theorem exists_edge_apply_le (hf : ConcaveOn ℝ {x | ∀ k, a k x ≤ β k} f)
    (hray : ∀ v, c v = 0 → (∀ k, a k v ≤ 0) → v = 0) {x : E} (hx : ∀ k, a k x ≤ β k)
    (hfx : f x ≤ α) :
    ∃ y, (∀ k, a k y ≤ β k) ∧ f y ≤ α ∧ c y = c x ∧
      ∃ u, ∀ v, (∀ k, a k y = β k → a k v = 0) → ∃ t : ℝ, v = t • u := by
  induction hn : {k | a k x = β k}ᶜ.ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hedge : ∃ u, ∀ v, (∀ k, a k x = β k → a k v = 0) → ∃ t : ℝ, v = t • u
  · exact ⟨x, hx, hfx, rfl, hedge⟩
  push Not at hedge
  -- a direction in the face of `x` along which `c` is constant
  obtain ⟨v, hv, hv0, hcv⟩ : ∃ v, (∀ k, a k x = β k → a k v = 0) ∧ v ≠ 0 ∧ c v = 0 := by
    obtain ⟨v₁, hv₁, h₁⟩ := hedge 0
    have h₁0 : v₁ ≠ 0 := by simpa using h₁ 0
    by_cases hc : c v₁ = 0
    · exact ⟨v₁, hv₁, h₁0, hc⟩
    obtain ⟨v₂, hv₂, h₂⟩ := hedge v₁
    refine ⟨v₂ - (c v₂ / c v₁) • v₁, fun k hk ↦ by simp [hv₁ k hk, hv₂ k hk],
      sub_ne_zero.2 (h₂ _), ?_⟩
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]
  have hstep : ∀ w, (∀ k, a k x = β k → a k w = 0) → w ≠ 0 → c w = 0 → ∃ k, 0 < a k w := by
    intro w _ hw0 hcw
    by_contra! h
    exact hw0 (hray w hcw h)
  have hv' : ∀ k, a k x = β k → a k (-v) = 0 := fun k hk ↦ by rw [map_neg, hv k hk, neg_zero]
  have hcv' : c (-v) = 0 := by rw [map_neg, hcv, neg_zero]
  obtain ⟨t, hy, hsub, hle⟩ := ConcaveOn.exists_ssubset_active_apply_le hf hx hv
    (hstep v hv hv0 hcv) (hstep _ hv' (neg_ne_zero.2 hv0) hcv')
  obtain ⟨w, hw, hfw, hcw, hu⟩ :=
    ih _ (hn ▸ ncard_lt_ncard (compl_lt_compl_iff_lt.2 hsub)) hy (hle.trans hfx) rfl
  exact ⟨w, hw, hfw, hcw.trans (by simp [hcv]), hu⟩

end Edge

section EdgeOptimal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*} [Finite κ]
  {a : κ → E →ₗ[ℝ] ℝ} {β : κ → ℝ} {f : E → ℝ} {α : ℝ} {c : E →ₗ[ℝ] ℝ}

/-- **Solutions on edges** ([HT, Proposition IX.11][HT]): let `D` be a polyhedron, `f` concave and
continuous on it, `{x ∈ D | f x ≥ α}` bounded, and `c w` less than the optimal value for some
`w ∈ D`. If the problem is solvable, some solution satisfies `f x = α` and lies on an edge of `D`:
the functionals active at `x` have a common kernel of dimension at most one. -/
theorem exists_isMinOn_reverseConvex_edge (hf : ConcaveOn ℝ {x | ∀ k, a k x ≤ β k} f)
    (hcont : ContinuousOn f {x | ∀ k, a k x ≤ β k})
    (hb : Bornology.IsBounded {x | (∀ k, a k x ≤ β k) ∧ α ≤ f x}) {w : E} (hw : ∀ k, a k w ≤ β k)
    {x₀ : E} (hcw : c w < c x₀)
    (hx₀ : x₀ ∈ {x | ∀ k, a k x ≤ β k} ∩ {x | f x ≤ α})
    (hmin : IsMinOn c ({x | ∀ k, a k x ≤ β k} ∩ {x | f x ≤ α}) x₀) :
    ∃ x ∈ {x | ∀ k, a k x ≤ β k} ∩ {x | f x ≤ α},
      IsMinOn c ({x | ∀ k, a k x ≤ β k} ∩ {x | f x ≤ α}) x ∧ f x = α ∧
        ∃ u, ∀ v, (∀ k, a k x = β k → a k v = 0) → ∃ t : ℝ, v = t • u := by
  have hcw' : ∀ x, (∀ k, a k x ≤ β k) → f x ≤ α → c w < c x := fun x hx hfx ↦
    hcw.trans_le (isMinOn_iff.1 hmin x ⟨hx, hfx⟩)
  have hray : ∀ v, c v = 0 → (∀ k, a k v ≤ 0) → v = 0 := by
    intro v hcv hv
    by_contra hv0
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    have hmem : ∀ s : ℝ, 0 ≤ s → ‖w + s • v‖ ≤ R := fun s hs ↦ by
      have hfeas : ∀ k, a k (w + s • v) ≤ β k := fun k ↦ by
        have := mul_nonpos_of_nonneg_of_nonpos hs (hv k)
        rw [map_add, map_smul, smul_eq_mul]
        linarith [hw k]
      refine hR _ ⟨hfeas, ?_⟩
      by_contra! h
      have := hcw' _ hfeas h.le
      simp [hcv] at this
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have h0 : 0 ≤ R := (norm_nonneg _).trans (hmem 0 le_rfl)
    have h1 := hmem ((R + ‖w‖ + 1) / ‖v‖) (by positivity)
    have h2 : ‖((R + ‖w‖ + 1) / ‖v‖) • v‖ = R + ‖w‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    have h3 := norm_sub_le (w + ((R + ‖w‖ + 1) / ‖v‖) • v) w
    rw [add_sub_cancel_left, h2] at h3
    linarith
  obtain ⟨x, hx, hfx, hcx, hu⟩ := exists_edge_apply_le hf hray hx₀.1 hx₀.2
  have hxmin : IsMinOn c ({x | ∀ k, a k x ≤ β k} ∩ {x | f x ≤ α}) x :=
    isMinOn_iff.2 fun y hy ↦ hcx ▸ isMinOn_iff.1 hmin y hy
  exact ⟨x, ⟨hx, hfx⟩, hxmin,
    apply_eq_of_isMinOn_reverseConvex hf.1 hcont ⟨hx, hfx⟩ hw (hcw' x hx hfx) hxmin, hu⟩

end EdgeOptimal

end ReverseConvex

end ConvexAnalysis
