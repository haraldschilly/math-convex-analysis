/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Prox
public import ConvexAnalysis.SubgradientExistence
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Sequences

/-!
# Outer approximation

To minimize `f` over a closed set `D`, the **outer approximation method** minimizes `f` over a
decreasing sequence of simpler sets `D₀ ⊇ D₁ ⊇ ⋯ ⊇ D`: a minimizer `xᵏ` of `f` on `Dₖ` that is not
in `D` is cut off by a constraint `lₖ ≤ 0` that holds on `D` but fails at `xᵏ`, and
`Dₖ₊₁ = Dₖ ∩ {lₖ ≤ 0}` [HT, Section II.1][HT]. Under a condition linking the cuts with the limits
of the iterates, every cluster point of `xᵏ` lies in `D` and hence minimizes `f` on `D`
[HT, Theorem II.1][HT]. For a convex constraint `D = {g ≤ 0}` the affine cuts
`lₖ x = ⟪pᵏ, x - yᵏ⟫ + g yᵏ` with a subgradient `pᵏ ∈ ∂g(yᵏ)` at a point `yᵏ` between `xᵏ` and a
compact convex set `K` of Slater points satisfy this condition [HT, Theorem II.2][HT]; the
choices `yᵏ = xᵏ` and `K = {w}` are the **Kelley–Cheney–Goldstein** cutting plane method and
Veinott's **supporting hyperplane** method. For a closed convex `D`, the cuts through the
projection, `lₖ x = ⟪xᵏ - π xᵏ, x - π xᵏ⟫`, satisfy it as well [HT, Theorem II.3][HT].

## Main definitions

* `ConvexAnalysis.IsOuterApproxSeq f D Dk l x`: a run of the outer approximation method that does
  not stop: the conditions (3), (4), (6) of [HT, Section II.1][HT], with `x k` minimizing `f` on
  `Dk k`.

## Main statements

* `ConvexAnalysis.mem_of_tendsto_of_cuts`: the **convergence principle of outer approximation**
  [HT, Theorem II.1][HT], in a form that contains HT's: if `x (φ r) → xc` and along a further
  subsequence `lᵣ (xʳ) - lᵣ (xc) → 0`, and `lᵣ (xʳ) → 0` implies `xc ∈ D`, then `xc ∈ D`;
  `ConvexAnalysis.mem_of_tendsto_of_tendsto_cuts` with HT's hypotheses (ii), (iii).
* `ConvexAnalysis.IsOuterApproxSeq.mem_of_mapClusterPt`,
  `ConvexAnalysis.IsOuterApproxSeq.isMinOn_of_mapClusterPt`: every cluster point of a run lies in
  `D` and minimizes `f` on `D` ([HT, Theorem II.1][HT]); the values `f (x k)` increase and are lower
  bounds of `min_D f` ((7) of [HT]).
* `ConvexAnalysis.isOuterApproxSeq_linearizationCut`,
  `ConvexAnalysis.isMinOn_of_mapClusterPt_linearizationCut`: **outer approximation by cutting
  planes** for `D = {g ≤ 0}`, `g` convex on a finite-dimensional space [HT, Theorem II.2][HT]; the
  cuts are valid, cut off `xᵏ`, and every cluster point of the iterates solves the problem.
* `ConvexAnalysis.isMinOn_of_mapClusterPt_kelley`: the **Kelley–Cheney–Goldstein method**,
  `yᵏ = xᵏ`, with no Slater point.
* `ConvexAnalysis.isMinOn_of_mapClusterPt_supportingHyperplane`: Veinott's **supporting
  hyperplane method**, `K = {w}` with `g w < 0` and `yᵏ` the point of the segment `[w, xᵏ]` with
  `g yᵏ = 0`.
* `ConvexAnalysis.tendsto_projectionCut`,
  `ConvexAnalysis.isMinOn_of_mapClusterPt_projectionCut`: **outer approximation by projection
  cuts** [HT, Theorem II.3][HT], for a nonempty closed convex set of a real Hilbert space.

## Implementation notes

* Theorem II.1 is proved for any first-countable topological space; [HT] works in `ℝⁿ`. The
  hypothesis on the cuts asks, for every convergent subsequence, a further subsequence along which
  `lᵣ (xʳ) - lᵣ (xc) → 0` and on which `lᵣ (xʳ) → 0` forces `xc ∈ D`. [HT]'s (ii) and (iii) ask that
  `lᵣ (xʳ)` and `lᵣ (xc)` have the same limit and that this limit be `0` only for `xc ∈ D`; they
  imply the hypothesis here (`ConvexAnalysis.mem_of_tendsto_of_tendsto_cuts`), which needs no
  limit of the cuts and is what the cutting plane instance verifies directly, without HT's
  extraction of convergent subgradients.
* A run is modeled as an infinite sequence that never meets `D` (each `lₖ (xᵏ) > 0` while
  `lₖ ≤ 0` on `D`); the method stops at an optimal `xᵏ` as soon as `xᵏ ∈ D`. The relaxed problems
  are assumed solved: `x k` minimizes `f` on `Dk k`, the form `IsMinOn` used for the steps of
  other methods (`DESIGN.md`, section 5).
* In [HT, Theorem II.2][HT], `yᵏ ∈ conv (K ∪ {xᵏ}) \ D⁰` with `D⁰ = {g < 0}`; here this is
  `y k ∈ convexHull ℝ (insert (x k) K)` and `0 ≤ g (y k)`, and `K` may be empty (then `yᵏ = xᵏ`).
  [HT] assumes `∂g(x) \ {0} ≠ ∅` off `D⁰`; only `pᵏ ∈ ∂g(yᵏ)` is used. Subgradients are those of
  the real valued `g` as an `EReal`-valued function (`ConvexAnalysis.hasSubgradientAt_coe_iff`).
* Not formalized: constraint dropping, the construction of the initial polytope and of new
  vertices and extreme directions ([HT, Sections II.3, II.4][HT]).
* Mathlib has no outer approximation or cutting plane methods, and no open Mathlib pull request
  covers them (searched on 2026-12-03 for "outer approximation", "cutting plane", "Kelley");
  optlib has none. ReasBook (branch `v4.30.0`) has the cutting plane schemes of
  [Nesterov, Sections 3.2 and 3.3][Nesterov], which are another kind of method.

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996,
  Section II.1 (Theorem II.1) and Section II.2 (Theorems II.2, II.3).
* [J. E. Kelley, *The cutting-plane method for solving convex programs*][Kelley1960], J. Soc.
  Indust. Appl. Math. 8 (1960), 703–712.
* [E. W. Cheney, A. A. Goldstein, *Newton's method for convex programming and Tchebycheff
  approximation*][CheneyGoldstein1959], Numer. Math. 1 (1959), 253–268.
* [A. F. Veinott, *The supporting hyperplane method for unimodal programming*][Veinott1967],
  Oper. Res. 15 (1967), 147–152.

## Tags

outer approximation, relaxation, cutting plane, Kelley's method, supporting hyperplane method,
projection cut, global optimization
-/

@[expose] public section

open Set Filter Topology

open scoped InnerProductSpace

namespace ConvexAnalysis

section Run

variable {X : Type*} {D : Set X} {x : ℕ → X} {l : ℕ → X → ℝ}

/-- A run of the **outer approximation method** [HT, Section II.1][HT] for minimizing `f` over `D`
that does not stop: `D ⊆ Dk 0`; the cut `lₖ ≤ 0` holds on `D` ((3) of [HT]) and fails at `x k`
((4)); `Dk (k + 1) = Dk k ∩ {lₖ ≤ 0}` ((6)); `x k` minimizes `f` on `Dk k`. -/
structure IsOuterApproxSeq (f : X → ℝ) (D : Set X) (Dk : ℕ → Set X) (l : ℕ → X → ℝ)
    (x : ℕ → X) : Prop where
  /-- The initial relaxation contains `D`. -/
  subset_zero : D ⊆ Dk 0
  /-- (3): the cut does not remove any point of `D`. -/
  cut_le : ∀ k, ∀ y ∈ D, l k y ≤ 0
  /-- (4): the cut removes the current iterate. -/
  cut_pos : ∀ k, 0 < l k (x k)
  /-- (6): the next relaxation adds the cut. -/
  succ_eq : ∀ k, Dk (k + 1) = Dk k ∩ {y | l k y ≤ 0}
  /-- The iterate is feasible for the relaxed problem. -/
  mem : ∀ k, x k ∈ Dk k
  /-- The iterate solves the relaxed problem. -/
  isMinOn : ∀ k, IsMinOn f (Dk k) (x k)

namespace IsOuterApproxSeq

variable {f : X → ℝ} {Dk : ℕ → Set X} (h : IsOuterApproxSeq f D Dk l x)
include h

/-- The relaxations decrease. -/
theorem antitone : Antitone Dk :=
  antitone_nat_of_succ_le fun k ↦ by rw [h.succ_eq k]; exact inter_subset_left

/-- Every relaxation contains `D`: the sets form an outer approximation. -/
theorem subset (k : ℕ) : D ⊆ Dk k := by
  induction k with
  | zero => exact h.subset_zero
  | succ k ih => rw [h.succ_eq k]; exact fun y hy ↦ ⟨ih hy, h.cut_le k y hy⟩

/-- The iterates never lie in `D` (the method has not stopped). -/
theorem notMem (k : ℕ) : x k ∉ D := fun hk ↦ (h.cut_pos k).not_ge (h.cut_le k _ hk)

/-- Later iterates satisfy the earlier cuts. -/
theorem cut_le_of_lt {k j : ℕ} (hkj : k < j) : l k (x j) ≤ 0 := by
  have : x j ∈ Dk (k + 1) := h.antitone hkj (h.mem j)
  rw [h.succ_eq k] at this
  exact this.2

/-- The values `f (x k)` are lower bounds of `f` on `D` ((7) of [HT]). -/
theorem le_of_mem (k : ℕ) {y : X} (hy : y ∈ D) : f (x k) ≤ f y :=
  h.isMinOn k (h.subset k hy)

/-- The values `f (x k)` increase ((7) of [HT]). -/
theorem monotone_apply : Monotone fun k ↦ f (x k) :=
  monotone_nat_of_le_succ fun k ↦ h.isMinOn k (h.antitone (Nat.le_succ k) (h.mem (k + 1)))

end IsOuterApproxSeq

end Run

section Abstract

variable {X : Type*} [TopologicalSpace X] {D : Set X} {x : ℕ → X} {l : ℕ → X → ℝ} {xc : X}
  {φ : ℕ → ℕ}

/-- At a limit `xc` of a subsequence of the iterates, every cut is satisfied: `lₖ (xʲ) ≤ 0` for
`j > k` and lower semicontinuity give `lₖ (xc) ≤ 0` (the first step of the proof of
[HT, Theorem II.1][HT]). -/
theorem cut_le_zero_of_tendsto (hlsc : ∀ k, LowerSemicontinuous (l k))
    (hcut : ∀ k j, k < j → l k (x j) ≤ 0) (hφ : StrictMono φ)
    (hx : Tendsto (x ∘ φ) atTop (𝓝 xc)) (k : ℕ) : l k xc ≤ 0 := by
  by_contra! h
  have h1 : ∀ᶠ r in atTop, 0 < l k (x (φ r)) := hx.eventually (hlsc k xc 0 h)
  have h2 : ∀ᶠ r in atTop, l k (x (φ r)) ≤ 0 :=
    (eventually_gt_atTop k).mono fun r hr ↦ hcut k (φ r) (lt_of_lt_of_le hr (hφ.id_le r))
  obtain ⟨r, h1r, h2r⟩ := (h1.and h2).exists
  linarith

/-- **Convergence principle of outer approximation** [HT, Theorem II.1][HT]: let the cuts `lₖ` be
lower semicontinuous, satisfied by all later iterates (`lₖ (xʲ) ≤ 0` for `j > k`) and violated by
the current one (`lₖ (xᵏ) > 0`). If `x (φ r) → xc` and along a further subsequence
`lᵣ (xʳ) - lᵣ (xc) → 0`, where `lᵣ (xʳ) → 0` implies `xc ∈ D`, then `xc ∈ D`.
This contains HT's hypotheses (ii), (iii) (`ConvexAnalysis.mem_of_tendsto_of_tendsto_cuts`). -/
theorem mem_of_tendsto_of_cuts (hlsc : ∀ k, LowerSemicontinuous (l k))
    (hcut : ∀ k j, k < j → l k (x j) ≤ 0) (hpos : ∀ k, 0 < l k (x k)) (hφ : StrictMono φ)
    (hx : Tendsto (x ∘ φ) atTop (𝓝 xc))
    (hlim : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun r ↦ l (φ (ψ r)) (x (φ (ψ r))) - l (φ (ψ r)) xc) atTop (𝓝 0) ∧
      (Tendsto (fun r ↦ l (φ (ψ r)) (x (φ (ψ r)))) atTop (𝓝 0) → xc ∈ D)) : xc ∈ D := by
  obtain ⟨ψ, -, hdiff, hD⟩ := hlim
  refine hD (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun r ↦ (hpos _).le) fun r ↦ ?_)
  have := cut_le_zero_of_tendsto hlsc hcut hφ hx (φ (ψ r))
  dsimp only
  linarith

/-- **Convergence principle of outer approximation** [HT, Theorem II.1][HT]: the limit `xc` of a
subsequence `x (φ r)` lies in `D` if the cut `l k` is positive at `x k` and at most `0` at all later
points, and (i) the cuts are lower semicontinuous; (ii) the subsequence has a further subsequence
along which `lᵣ (xʳ)` and `lᵣ (xc)` tend to the same limit `c`; (iii) `c = 0` implies `xc ∈ D`. -/
theorem mem_of_tendsto_of_tendsto_cuts (hlsc : ∀ k, LowerSemicontinuous (l k))
    (hcut : ∀ k j, k < j → l k (x j) ≤ 0) (hpos : ∀ k, 0 < l k (x k)) (hφ : StrictMono φ)
    (hx : Tendsto (x ∘ φ) atTop (𝓝 xc))
    (hlim : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c : ℝ,
      Tendsto (fun r ↦ l (φ (ψ r)) (x (φ (ψ r)))) atTop (𝓝 c) ∧
      Tendsto (fun r ↦ l (φ (ψ r)) xc) atTop (𝓝 c) ∧ (c = 0 → xc ∈ D)) : xc ∈ D := by
  obtain ⟨ψ, hψ, c, h1, h2, h3⟩ := hlim
  refine mem_of_tendsto_of_cuts hlsc hcut hpos hφ hx ⟨ψ, hψ, ?_, fun h0 ↦ h3 ?_⟩
  · simpa using h1.sub h2
  · exact tendsto_nhds_unique h1 h0

namespace IsOuterApproxSeq

variable {f : X → ℝ} {Dk : ℕ → Set X} (h : IsOuterApproxSeq f D Dk l x)
include h

/-- **Convergence of outer approximation** [HT, Theorem II.1][HT]: under the hypothesis on the
cuts of `ConvexAnalysis.mem_of_tendsto_of_cuts` for every convergent subsequence, every cluster
point of the iterates lies in `D`. -/
theorem mem_of_mapClusterPt [FirstCountableTopology X] (hlsc : ∀ k, LowerSemicontinuous (l k))
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xc) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun r ↦ l (φ (ψ r)) (x (φ (ψ r))) - l (φ (ψ r)) xc) atTop (𝓝 0) ∧
        (Tendsto (fun r ↦ l (φ (ψ r)) (x (φ (ψ r)))) atTop (𝓝 0) → xc ∈ D))
    (hxc : MapClusterPt xc atTop x) : xc ∈ D := by
  obtain ⟨φ, hφ, hx⟩ := hxc.tendsto_subseq
  exact mem_of_tendsto_of_cuts hlsc (fun k j hkj ↦ h.cut_le_of_lt hkj) h.cut_pos hφ hx
    (hlim φ hφ hx)

/-- **Cluster points of outer approximation are optimal** [HT, Theorem II.1][HT]: if moreover `f`
is lower semicontinuous at the cluster point `xc` ([HT] assumes `f` continuous), then `xc ∈ D`
minimizes `f` on `D`. -/
theorem isMinOn_of_mapClusterPt [FirstCountableTopology X]
    (hlsc : ∀ k, LowerSemicontinuous (l k))
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 xc) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun r ↦ l (φ (ψ r)) (x (φ (ψ r))) - l (φ (ψ r)) xc) atTop (𝓝 0) ∧
        (Tendsto (fun r ↦ l (φ (ψ r)) (x (φ (ψ r)))) atTop (𝓝 0) → xc ∈ D))
    (hf : LowerSemicontinuousAt f xc) (hxc : MapClusterPt xc atTop x) :
    xc ∈ D ∧ IsMinOn f D xc := by
  refine ⟨h.mem_of_mapClusterPt hlsc hlim hxc, fun y hy ↦ ?_⟩
  obtain ⟨φ, -, hx⟩ := hxc.tendsto_subseq
  show f xc ≤ f y
  by_contra! hlt
  obtain ⟨r, hr⟩ := (hx.eventually (hf (f y) hlt)).exists
  exact (h.le_of_mem (φ r) hy).not_gt hr

end IsOuterApproxSeq

end Abstract

section CuttingPlanes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : E → ℝ}

/-- The affine cut of [HT, Section II.2][HT], (12), (13): `x ↦ ⟪p, x - y⟫ + g y`, for a
subgradient `p` of `g` at `y`. -/
def linearizationCut (g : E → ℝ) (p y : E) (x : E) : ℝ := ⟪p, x - y⟫_ℝ + g y

/-- The cut of a subgradient `p` of `g + ι_Q` at `y` is at most `g` on `Q`. -/
theorem linearizationCut_le_of_mem {Q : Set E} {p y z : E}
    (hp : HasSubgradientAt ((fun z ↦ (g z : EReal)) + convexIndicator Q) p y) (hz : z ∈ Q) :
    linearizationCut g p y z ≤ g z := by
  have := (hasSubgradientAt_coe_add_convexIndicator_iff_forall.1 hp).2 z hz
  rw [linearizationCut, real_inner_comm]
  linarith

/-- The cut `⟪p, x - y⟫ + g y ≤ 0` is valid for `D = {g ≤ 0}` when `p ∈ ∂g(y)` ((3) in the proof of
[HT, Theorem II.2][HT]): it lies below `g`. This is the case `Q = univ` of
`ConvexAnalysis.linearizationCut_le_of_mem`. -/
theorem linearizationCut_le {p y : E} (hp : HasSubgradientAt (fun z ↦ (g z : EReal)) p y) (z : E) :
    linearizationCut g p y z ≤ g z :=
  linearizationCut_le_of_mem (Q := univ) (by simpa using hp) (mem_univ z)

/-- The cut is continuous. -/
theorem continuous_linearizationCut (g : E → ℝ) (p y : E) :
    Continuous (linearizationCut g p y) := by
  unfold linearizationCut
  fun_prop

/-- The geometry of the cut at `yᵏ ∈ conv (K ∪ {xᵏ})` in the proof of [HT, Theorem II.2][HT]:
if `K` is convex, `g < 0` on `K`, `g x > 0`, `0 ≤ g y` and `p ∈ ∂g(y)`, then
`0 ≤ ⟪p, x - y⟫`, the cut removes `x` (`⟪p, x - y⟫ + g y > 0`, (4) of [HT]), and for `δ`
with `g ≤ -δ` on `K` and `R ≥ 0` bounding `K`, `δ ‖x - y‖ ≤ (‖x‖ + R) ⟪p, x - y⟫` and
`‖y‖ ≤ ‖x‖ + R`. -/
theorem linearizationCut_geometry {K : Set E} (hKc : Convex ℝ K) (hKg : ∀ z ∈ K, g z < 0)
    {x y p : E} (hy : y ∈ convexHull ℝ (insert x K)) (hgy : 0 ≤ g y) (hgx : 0 < g x)
    (hp : HasSubgradientAt (fun z ↦ (g z : EReal)) p y) {δ R : ℝ} (hδ : ∀ z ∈ K, g z ≤ -δ)
    (hR : ∀ z ∈ K, ‖z‖ ≤ R) (hR0 : 0 ≤ R) :
    0 ≤ ⟪p, x - y⟫_ℝ ∧ 0 < linearizationCut g p y x ∧ δ * ‖x - y‖ ≤ (‖x‖ + R) * ⟪p, x - y⟫_ℝ ∧
      ‖y‖ ≤ ‖x‖ + R := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hy
    subst hy
    simp [linearizationCut, hgx, hR0]
  rw [convexHull_insert hne, hKc.convexHull_eq, convexJoin_singleton_left] at hy
  obtain ⟨z, hz, a, b, ha, hb, hab, rfl⟩ := mem_iUnion₂.1 hy
  have hsub := hasSubgradientAt_coe_iff.1 hp z
  have hgz := hKg z hz
  have hδz := hδ z hz
  -- `x - y = b (x - z)` and `y - z = a (x - z)`
  have hxy : x - (a • x + b • z) = b • (x - z) := by
    calc x - (a • x + b • z) = (a + b) • x - (a • x + b • z) := by rw [hab, one_smul]
      _ = b • (x - z) := by module
  have hyz : z - (a • x + b • z) = -(a • (x - z)) := by
    calc z - (a • x + b • z) = (a + b) • z - (a • x + b • z) := by rw [hab, one_smul]
      _ = -(a • (x - z)) := by module
  rw [hyz, inner_neg_left, real_inner_smul_left, real_inner_comm] at hsub
  rw [hxy, real_inner_smul_right]
  set c := ⟪p, x - z⟫_ℝ
  -- `a > 0`, else `y = z ∈ K` has `g y < 0`
  have ha0 : 0 < a := by
    rcases ha.lt_or_eq with ha' | rfl
    · exact ha'
    · obtain rfl : b = 1 := by linarith
      simp only [zero_smul, one_smul, zero_add] at hgy
      linarith
  -- `a c ≥ g y - g z ≥ δ`
  have hac : δ ≤ a * c := by linarith
  have hc : 0 < c := by
    by_contra! hc'
    nlinarith
  have hnorm : ‖x - z‖ ≤ ‖x‖ + R := (norm_sub_le x z).trans (by linarith [hR z hz])
  refine ⟨mul_nonneg hb hc.le, ?_, ?_, ?_⟩
  · rw [linearizationCut, hxy, real_inner_smul_right]
    rcases hb.lt_or_eq with hb' | rfl
    · have := mul_pos hb' hc
      linarith
    · obtain rfl : a = 1 := by linarith
      simp only [zero_smul, one_smul, add_zero, zero_mul, zero_add]
      exact hgx
  · rw [norm_smul, Real.norm_of_nonneg hb]
    have h1 : δ * (b * ‖x - z‖) ≤ (a * c) * (b * ‖x - z‖) :=
      mul_le_mul_of_nonneg_right hac (by positivity)
    have h2 : (a * c) * (b * ‖x - z‖) ≤ c * b * (‖x‖ + R) := by
      have ha1 : a ≤ 1 := by linarith
      calc (a * c) * (b * ‖x - z‖) = a * (c * b * ‖x - z‖) := by ring
        _ ≤ 1 * (c * b * (‖x‖ + R)) := by gcongr
        _ = c * b * (‖x‖ + R) := one_mul _
    nlinarith
  · calc ‖a • x + b • z‖ ≤ a * ‖x‖ + b * ‖z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ ‖x‖ + R := by nlinarith [hR z hz, norm_nonneg x, norm_nonneg z]

/-- Subgradients of a continuous function are bounded on bounded sets, in a proper space: if
`‖y‖ ≤ B`, every `p ∈ ∂g(y)` has `‖p‖ ≤ P` for a `P` that depends only on `B`. -/
theorem exists_norm_le_of_hasSubgradientAt [ProperSpace E] (hg : Continuous g) (B : ℝ) :
    ∃ P : ℝ, ∀ y p, ‖y‖ ≤ B → HasSubgradientAt (fun z ↦ (g z : EReal)) p y → ‖p‖ ≤ P := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (B + 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨2 * M, fun y p hy hp ↦ ?_⟩
  have hb : ∀ z ∈ Metric.ball y 1, (g z : EReal) ≤ (M : ℝ) := fun z hz ↦ by
    have : z ∈ Metric.closedBall (0 : E) (B + 1) := by
      rw [mem_closedBall_zero_iff]
      have := mem_ball_iff_norm.1 hz
      calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ B + 1 := by linarith
    exact EReal.coe_le_coe_iff.2 ((le_abs_self _).trans (hM z this))
  have := norm_le_of_mem_subdifferential (f := fun z ↦ (g z : EReal)) one_pos hb hp
  have hy' : y ∈ Metric.closedBall (0 : E) (B + 1) := by
    rw [mem_closedBall_zero_iff]; linarith
  have hgy := neg_abs_le (g y)
  have hMy : |g y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy'
  simp only [EReal.toReal_coe, div_one] at this
  linarith

/-- **The cut removes the current point** ((4) in the proof of [HT, Theorem II.2][HT]): if `K` is
convex, `g < 0` on `K`, `y ∈ conv (K ∪ {x})`, `0 ≤ g y`, `g x > 0` and `p ∈ ∂g(y)`, then
`⟪p, x - y⟫ + g y > 0`. Neither compactness of `K` nor continuity of `g` is needed. -/
theorem linearizationCut_pos {K : Set E} (hKc : Convex ℝ K) (hKg : ∀ z ∈ K, g z < 0)
    {x y p : E} (hy : y ∈ convexHull ℝ (insert x K)) (hgy : 0 ≤ g y) (hgx : 0 < g x)
    (hp : HasSubgradientAt (fun z ↦ (g z : EReal)) p y) : 0 < linearizationCut g p y x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact (linearizationCut_geometry convex_empty (by simp) hy hgy hgx hp (δ := 0) (R := 0)
      (by simp) (by simp) le_rfl).2.1
  rw [convexHull_insert hne, hKc.convexHull_eq, convexJoin_singleton_left] at hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
  have hy' : y ∈ convexHull ℝ (insert x {z}) :=
    segment_subset_convexHull (mem_insert_self _ _) (mem_insert_of_mem _ (mem_singleton_self z)) hyz
  exact (linearizationCut_geometry (convex_singleton z) (by simpa using hKg z hz) hy' hgy hgx hp
    (δ := -g z) (R := ‖z‖) (by simp) (by simp) (norm_nonneg _)).2.1

omit [InnerProductSpace ℝ E] in
/-- The constants of the proof of [HT, Theorem II.2][HT]: on a compact set `K` where the continuous
function `g` is negative, `g ≤ -δ` for some `δ > 0`, and `‖z‖ ≤ R` for some `R ≥ 0`. -/
private theorem exists_bounds_of_isCompact {K : Set E} (hgc : Continuous g) (hK : IsCompact K)
    (hKg : ∀ z ∈ K, g z < 0) :
    ∃ δ > 0, (∀ z ∈ K, g z ≤ -δ) ∧ ∃ R, 0 ≤ R ∧ ∀ z ∈ K, ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hR' : ∃ R, 0 ≤ R ∧ ∀ z ∈ K, ‖z‖ ≤ R :=
    ⟨max R 0, le_max_right _ _, fun z hz ↦ (hR z hz).trans (le_max_left _ _)⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp, hR'⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hgc.continuousOn
  exact ⟨-g z₀, by linarith [hKg z₀ hz₀], fun z hz ↦ by linarith [isMaxOn_iff.1 hmax z hz], hR'⟩

variable [ProperSpace E] {K : Set E} {x y p : ℕ → E} {f : E → ℝ} {Dk : ℕ → Set E}

/-- **Outer approximation by cutting planes** [HT, Theorem II.2][HT]: for `D = {g ≤ 0}` with `g`
convex on a finite-dimensional space, `K` a compact convex set with `g < 0` on `K` (possibly
empty), `y k ∈ conv (K ∪ {x k})` with `g (y k) ≥ 0` and `p k ∈ ∂g(y k)`, the cuts
`lₖ = ⟪p k, · - y k⟫ + g (y k)` satisfy the conditions of the outer approximation method and of
its convergence principle ([HT, Theorem II.1][HT], in the form of
`ConvexAnalysis.mem_of_tendsto_of_cuts`): for every convergent subsequence
`lᵣ (xʳ) - lᵣ (xc) → 0`, and `lᵣ (xʳ) → 0` gives `g xc ≤ 0`. Here `g (x k) > 0` (`x k ∉ D`). -/
theorem tendsto_linearizationCut (hg : ConvexOn ℝ univ g) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKg : ∀ z ∈ K, g z < 0) (hy : ∀ k, y k ∈ convexHull ℝ (insert (x k) K))
    (hgy : ∀ k, 0 ≤ g (y k)) (hgx : ∀ k, 0 < g (x k))
    (hp : ∀ k, HasSubgradientAt (fun z ↦ (g z : EReal)) (p k) (y k)) {xc : E} {φ : ℕ → ℕ}
    (hx : Tendsto (x ∘ φ) atTop (𝓝 xc)) :
    Tendsto (fun r ↦ linearizationCut g (p (φ r)) (y (φ r)) (x (φ r)) -
        linearizationCut g (p (φ r)) (y (φ r)) xc) atTop (𝓝 0) ∧
      (Tendsto (fun r ↦ linearizationCut g (p (φ r)) (y (φ r)) (x (φ r))) atTop (𝓝 0) →
        g xc ≤ 0) := by
  have := FiniteDimensional.of_locallyCompactSpace ℝ (E := E)
  have hgc : Continuous g := continuousOn_univ.1 (hg.continuousOn isOpen_univ)
  obtain ⟨δ, hδ0, hδ, R, hR0, hR⟩ := exists_bounds_of_isCompact hgc hK hKg
  obtain ⟨B, hB⟩ : ∃ B, ∀ r, ‖x (φ r)‖ ≤ B :=
    (isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hx)).imp
      fun B hB r ↦ hB _ (mem_range_self r)
  obtain ⟨P, hP⟩ := exists_norm_le_of_hasSubgradientAt hgc (B + R)
  have geo := fun r ↦ linearizationCut_geometry hKc hKg (hy (φ r)) (hgy (φ r)) (hgx (φ r))
    (hp (φ r)) hδ hR hR0
  have hPr : ∀ r, ‖p (φ r)‖ ≤ P := fun r ↦
    hP _ _ ((geo r).2.2.2.trans (by linarith [hB r])) (hp (φ r))
  have hxx : Tendsto (fun r ↦ ‖x (φ r) - xc‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx)
  constructor
  · -- the difference is `⟪p, xʳ - xc⟫`, bounded by `P ‖xʳ - xc‖`
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun r ↦ norm_nonneg _) (fun r ↦ ?_) (by simpa using hxx.const_mul P)
    have e : linearizationCut g (p (φ r)) (y (φ r)) (x (φ r)) -
        linearizationCut g (p (φ r)) (y (φ r)) xc = ⟪p (φ r), x (φ r) - xc⟫_ℝ := by
      simp only [linearizationCut, inner_sub_right]
      ring
    rw [e, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hPr r) (norm_nonneg _))
  · intro h0
    -- both nonnegative parts of the cut value tend to `0`
    have hin : Tendsto (fun r ↦ ⟪p (φ r), x (φ r) - y (φ r)⟫_ℝ) atTop (𝓝 0) :=
      squeeze_zero (fun r ↦ (geo r).1) (fun r ↦ by
        have := hgy (φ r)
        simp only [linearizationCut] at h0 ⊢
        linarith [show linearizationCut g (p (φ r)) (y (φ r)) (x (φ r)) =
          ⟪p (φ r), x (φ r) - y (φ r)⟫_ℝ + g (y (φ r)) from rfl]) h0
    have hgy0 : Tendsto (fun r ↦ g (y (φ r))) atTop (𝓝 0) :=
      squeeze_zero (fun r ↦ hgy (φ r)) (fun r ↦ by
        have := (geo r).1
        show g (y (φ r)) ≤ linearizationCut g (p (φ r)) (y (φ r)) (x (φ r))
        simp only [linearizationCut]
        linarith) h0
    -- `δ ‖xʳ - yʳ‖ ≤ (B + R) ⟪p, xʳ - yʳ⟫ → 0`, so `yʳ → xc`
    have hxy : Tendsto (fun r ↦ ‖x (φ r) - y (φ r)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun r ↦ norm_nonneg _) (fun r ↦ ?_)
        (by simpa using hin.const_mul ((B + R) / δ))
      have h1 := (geo r).2.2.1
      have h3 : (‖x (φ r)‖ + R) * ⟪p (φ r), x (φ r) - y (φ r)⟫_ℝ ≤
          (B + R) * ⟪p (φ r), x (φ r) - y (φ r)⟫_ℝ :=
        mul_le_mul_of_nonneg_right (by linarith [hB r]) (geo r).1
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
      linarith
    have hyx : Tendsto (y ∘ φ) atTop (𝓝 xc) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun r ↦ norm_nonneg _) (fun r ↦ ?_) (by simpa using hxy.add hxx)
      calc ‖y (φ r) - xc‖ = ‖-(x (φ r) - y (φ r)) + (x (φ r) - xc)‖ := by congr 1; abel
        _ ≤ ‖x (φ r) - y (φ r)‖ + ‖x (φ r) - xc‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
    have := tendsto_nhds_unique ((hgc.tendsto xc).comp hyx) hgy0
    exact this.le

omit [ProperSpace E] in
/-- **Outer approximation by cutting planes is a run of the outer approximation method**
[HT, Theorem II.2][HT]: in the setting of `ConvexAnalysis.tendsto_linearizationCut`, relaxations
`Dk` with `{g ≤ 0} ⊆ Dk 0`, `Dk (k + 1) = Dk k ∩ {lₖ ≤ 0}` and `x k` minimizing `f` on `Dk k`
form an `IsOuterApproxSeq`. -/
theorem isOuterApproxSeq_linearizationCut (hKc : Convex ℝ K) (hKg : ∀ z ∈ K, g z < 0)
    (hy : ∀ k, y k ∈ convexHull ℝ (insert (x k) K)) (hgy : ∀ k, 0 ≤ g (y k))
    (hgx : ∀ k, 0 < g (x k)) (hp : ∀ k, HasSubgradientAt (fun z ↦ (g z : EReal)) (p k) (y k))
    (hD0 : {z | g z ≤ 0} ⊆ Dk 0)
    (hsucc : ∀ k, Dk (k + 1) = Dk k ∩ {z | linearizationCut g (p k) (y k) z ≤ 0})
    (hmem : ∀ k, x k ∈ Dk k) (hmin : ∀ k, IsMinOn f (Dk k) (x k)) :
    IsOuterApproxSeq f {z | g z ≤ 0} Dk (fun k ↦ linearizationCut g (p k) (y k)) x where
  subset_zero := hD0
  cut_le k z hz := (linearizationCut_le (hp k) z).trans hz
  cut_pos k := linearizationCut_pos hKc hKg (hy k) (hgy k) (hgx k) (hp k)
  succ_eq := hsucc
  mem := hmem
  isMinOn := hmin

/-- **Convergence of outer approximation by cutting planes** [HT, Theorems II.1 and II.2][HT]: for
`D = {g ≤ 0}` with `g` convex on a finite-dimensional space, `K` a compact convex set with
`g < 0` on `K` (possibly empty), points `y k ∈ conv (K ∪ {x k})` with `g (y k) ≥ 0`, subgradients
`p k ∈ ∂g(y k)`, and relaxations `Dk (k + 1) = Dk k ∩ {⟪p k, · - y k⟫ + g (y k) ≤ 0}` minimized by
`x k ∉ D`, every cluster point of the iterates at which `f` is lower semicontinuous lies in `D` and
minimizes `f` on `D`. -/
theorem isMinOn_of_mapClusterPt_linearizationCut (hg : ConvexOn ℝ univ g) (hK : IsCompact K)
    (hKc : Convex ℝ K) (hKg : ∀ z ∈ K, g z < 0) (hy : ∀ k, y k ∈ convexHull ℝ (insert (x k) K))
    (hgy : ∀ k, 0 ≤ g (y k)) (hgx : ∀ k, 0 < g (x k))
    (hp : ∀ k, HasSubgradientAt (fun z ↦ (g z : EReal)) (p k) (y k))
    (hD0 : {z | g z ≤ 0} ⊆ Dk 0)
    (hsucc : ∀ k, Dk (k + 1) = Dk k ∩ {z | linearizationCut g (p k) (y k) z ≤ 0})
    (hmem : ∀ k, x k ∈ Dk k) (hmin : ∀ k, IsMinOn f (Dk k) (x k)) {xc : E}
    (hf : LowerSemicontinuousAt f xc) (hxc : MapClusterPt xc atTop x) :
    g xc ≤ 0 ∧ IsMinOn f {z | g z ≤ 0} xc := by
  have hseq := isOuterApproxSeq_linearizationCut hKc hKg hy hgy hgx hp hD0 hsucc hmem hmin
  exact hseq.isMinOn_of_mapClusterPt
    (fun k ↦ (continuous_linearizationCut g (p k) (y k)).lowerSemicontinuous)
    (fun φ _ hx ↦ ⟨id, strictMono_id,
      (tendsto_linearizationCut hg hK hKc hKg hy hgy hgx hp hx).1,
      (tendsto_linearizationCut hg hK hKc hKg hy hgy hgx hp hx).2⟩) hf hxc

/-- **Kelley's cutting plane method** ([Kelley][Kelley1960],
[Cheney–Goldstein][CheneyGoldstein1959]; the KCG algorithm of [HT, Section II.2][HT]): for
`D = {g ≤ 0}` with `g` convex on a finite-dimensional space, subgradients `p k ∈ ∂g(x k)` and
relaxations `Dk (k + 1) = Dk k ∩ {g (x k) + ⟪p k, · - x k⟫ ≤ 0}` minimized by `x k ∉ D`, every
cluster point of the iterates at which `f` is lower semicontinuous lies in `D` and minimizes `f`
on `D`. This is `yᵏ = xᵏ` in [HT, Theorem II.2][HT]; no Slater point is needed. -/
theorem isMinOn_of_mapClusterPt_kelley (hg : ConvexOn ℝ univ g) (hgx : ∀ k, 0 < g (x k))
    (hp : ∀ k, HasSubgradientAt (fun z ↦ (g z : EReal)) (p k) (x k))
    (hD0 : {z | g z ≤ 0} ⊆ Dk 0)
    (hsucc : ∀ k, Dk (k + 1) = Dk k ∩ {z | linearizationCut g (p k) (x k) z ≤ 0})
    (hmem : ∀ k, x k ∈ Dk k) (hmin : ∀ k, IsMinOn f (Dk k) (x k)) {xc : E}
    (hf : LowerSemicontinuousAt f xc) (hxc : MapClusterPt xc atTop x) :
    g xc ≤ 0 ∧ IsMinOn f {z | g z ≤ 0} xc :=
  isMinOn_of_mapClusterPt_linearizationCut (K := ∅) hg isCompact_empty convex_empty (by simp)
    (fun k ↦ subset_convexHull ℝ _ (mem_insert_self _ _)) (fun k ↦ (hgx k).le) hgx hp hD0 hsucc hmem
    hmin hf hxc

/-- **Veinott's supporting hyperplane method** ([Veinott][Veinott1967], [HT, Section II.2][HT];
`K = {w}` in [HT, Theorem II.2][HT]): for `D = {g ≤ 0}` with `g` convex on a finite-dimensional
space, a Slater point `w` (`g w < 0`), points `y k` of the segment `[w, x k]` on the boundary
(`g (y k) = 0`), subgradients `p k ∈ ∂g(y k)` and relaxations
`Dk (k + 1) = Dk k ∩ {⟪p k, · - y k⟫ ≤ 0}` (the supporting hyperplanes) minimized by
`x k ∉ D`, every cluster point of the iterates at which `f` is lower semicontinuous lies in `D`
and minimizes `f` on `D`. -/
theorem isMinOn_of_mapClusterPt_supportingHyperplane (hg : ConvexOn ℝ univ g) {w : E}
    (hw : g w < 0) (hy : ∀ k, y k ∈ segment ℝ w (x k)) (hgy : ∀ k, g (y k) = 0)
    (hgx : ∀ k, 0 < g (x k)) (hp : ∀ k, HasSubgradientAt (fun z ↦ (g z : EReal)) (p k) (y k))
    (hD0 : {z | g z ≤ 0} ⊆ Dk 0)
    (hsucc : ∀ k, Dk (k + 1) = Dk k ∩ {z | ⟪p k, z - y k⟫_ℝ ≤ 0})
    (hmem : ∀ k, x k ∈ Dk k) (hmin : ∀ k, IsMinOn f (Dk k) (x k)) {xc : E}
    (hf : LowerSemicontinuousAt f xc) (hxc : MapClusterPt xc atTop x) :
    g xc ≤ 0 ∧ IsMinOn f {z | g z ≤ 0} xc :=
  isMinOn_of_mapClusterPt_linearizationCut (K := {w}) hg isCompact_singleton (convex_singleton w)
    (by simpa using hw)
    (fun k ↦ segment_subset_convexHull (mem_insert_of_mem _ (mem_singleton_self w))
      (mem_insert_self _ _) (hy k))
    (fun k ↦ (hgy k).ge) hgx hp hD0
    (fun k ↦ by rw [hsucc k]; simp only [linearizationCut, hgy k, add_zero]) hmem hmin hf hxc

end CuttingPlanes

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {D : Set H}

/-- The cut of [HT, Theorem II.3][HT], (27), at `x`: `z ↦ ⟪x - π x, z - π x⟫` with the projection
`π = P_D` onto `D` (`prox (convexIndicator D)`). -/
noncomputable def projectionCut (D : Set H) (x z : H) : ℝ :=
  ⟪x - prox (convexIndicator D) x, z - prox (convexIndicator D) x⟫_ℝ

/-- The projection cut is valid ((3) in the proof of [HT, Theorem II.3][HT]): it is `≤ 0` on a
nonempty closed convex `D`, by the variational inequality of the projection. -/
theorem projectionCut_le_zero (hD : Convex ℝ D) (hcl : IsClosed D) (hne : D.Nonempty) (x : H)
    {z : H} (hz : z ∈ D) : projectionCut D x z ≤ 0 := by
  rw [projectionCut, real_inner_comm]
  exact Convex.inner_sub_prox_convexIndicator_le hD hcl hne x hz

/-- The projection cut removes `x ∉ D` ((4) in the proof of [HT, Theorem II.3][HT]): its value at
`x` is `‖x - π x‖² > 0`. -/
theorem projectionCut_pos (hD : Convex ℝ D) (hcl : IsClosed D) (hne : D.Nonempty) {x : H}
    (hx : x ∉ D) : 0 < projectionCut D x x := by
  rw [projectionCut, real_inner_self_eq_norm_sq]
  refine pow_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hx ?_)) 2
  rw [h]
  exact Convex.prox_convexIndicator_mem hD hcl hne x

omit [CompleteSpace H] in
/-- The projection cut is continuous. -/
theorem continuous_projectionCut (D : Set H) (x : H) : Continuous (projectionCut D x) := by
  unfold projectionCut
  fun_prop

/-- **Projection cuts satisfy the convergence condition** [HT, Theorem II.3][HT]: for a nonempty
closed convex `D` and `x (φ r) → x̄`, `lᵣ (xʳ) - lᵣ (x̄) → 0`, and `lᵣ (xʳ) → 0` gives `x̄ ∈ D`
(the hypothesis of `ConvexAnalysis.mem_of_tendsto_of_cuts`, with `ψ = id`). The proof uses the
continuity of the projection. -/
theorem tendsto_projectionCut (hD : Convex ℝ D) (hcl : IsClosed D) (hne : D.Nonempty)
    {x : ℕ → H} {xc : H} {φ : ℕ → ℕ} (hx : Tendsto (x ∘ φ) atTop (𝓝 xc)) :
    Tendsto (fun r ↦ projectionCut D (x (φ r)) (x (φ r)) - projectionCut D (x (φ r)) xc) atTop
        (𝓝 0) ∧
      (Tendsto (fun r ↦ projectionCut D (x (φ r)) (x (φ r))) atTop (𝓝 0) → xc ∈ D) := by
  set P := prox (convexIndicator D)
  have hP : Continuous P := (Convex.lipschitzWith_prox_convexIndicator hD hcl hne).continuous
  have hPx : Tendsto (fun r ↦ P (x (φ r))) atTop (𝓝 (P xc)) := (hP.tendsto xc).comp hx
  have ha : Tendsto (fun r ↦ x (φ r) - P (x (φ r))) atTop (𝓝 (xc - P xc)) := hx.sub hPx
  constructor
  · have e : ∀ r, projectionCut D (x (φ r)) (x (φ r)) - projectionCut D (x (φ r)) xc =
        ⟪x (φ r) - P (x (φ r)), x (φ r) - xc⟫_ℝ := fun r ↦ by
      simp only [projectionCut, P, ← inner_sub_right]
      congr 1
      abel
    simp only [e]
    simpa using ha.inner (hx.sub_const xc)
  · intro h0
    have hl : Tendsto (fun r ↦ projectionCut D (x (φ r)) (x (φ r))) atTop
        (𝓝 ⟪xc - P xc, xc - P xc⟫_ℝ) := ha.inner ha
    have := tendsto_nhds_unique hl h0
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
    rw [this]
    exact Convex.prox_convexIndicator_mem hD hcl hne xc

/-- **Outer approximation by projection cuts** [HT, Theorems II.1 and II.3][HT]: for a nonempty
closed convex set `D` of a real Hilbert space and relaxations
`Dk (k + 1) = Dk k ∩ {⟪x k - π (x k), · - π (x k)⟫ ≤ 0}` minimized by `x k ∉ D`, every cluster
point of the iterates at which `f` is lower semicontinuous lies in `D` and minimizes `f` on `D`.
[HT] works in `ℝⁿ`; no finite dimension is needed. -/
theorem isMinOn_of_mapClusterPt_projectionCut (hD : Convex ℝ D) (hcl : IsClosed D)
    (hne : D.Nonempty) {f : H → ℝ} {Dk : ℕ → Set H} {x : ℕ → H} (hx : ∀ k, x k ∉ D)
    (hD0 : D ⊆ Dk 0) (hsucc : ∀ k, Dk (k + 1) = Dk k ∩ {z | projectionCut D (x k) z ≤ 0})
    (hmem : ∀ k, x k ∈ Dk k) (hmin : ∀ k, IsMinOn f (Dk k) (x k)) {xc : H}
    (hf : LowerSemicontinuousAt f xc) (hxc : MapClusterPt xc atTop x) :
    xc ∈ D ∧ IsMinOn f D xc := by
  have hseq : IsOuterApproxSeq f D Dk (fun k ↦ projectionCut D (x k)) x :=
    ⟨hD0, fun k z hz ↦ projectionCut_le_zero hD hcl hne (x k) hz,
      fun k ↦ projectionCut_pos hD hcl hne (hx k), hsucc, hmem, hmin⟩
  exact hseq.isMinOn_of_mapClusterPt
    (fun k ↦ (continuous_projectionCut D (x k)).lowerSemicontinuous)
    (fun φ _ hφ ↦ ⟨id, strictMono_id, (tendsto_projectionCut hD hcl hne hφ).1,
      (tendsto_projectionCut hD hcl hne hφ).2⟩) hf hxc

end Projection

end ConvexAnalysis
