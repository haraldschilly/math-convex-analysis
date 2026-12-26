/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ConcavityCuts
public import ConvexAnalysis.RelativeInterior
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Cutting plane methods for concave minimization

Let `f` be concave and `D` a polytope. A cutting algorithm keeps an incumbent value `γ`, cuts off
a vertex `x k` of the remaining polytope by a `γ`-valid cut `π k (x - x k) ≥ 1`, for example Tuy's
concavity cut (`ConvexAnalysis.ConcavityCuts`), and continues with what is left. This file
formalizes the finiteness results and the stronger cuts of [HT, Chapter V][HT].

* If the cuts are uniformly deep (`‖π k‖ ≤ C`), the algorithm is finite [HT, Theorem V.2][HT].
* Concavity cuts may become shallow. A **facial cut** eliminates a whole face of `D` and no vertex
  that is still needed; if it is used whenever the last concavity cut was too shallow, the algorithm
  is finite [HT, Theorem V.3][HT].
* If `f x = F x x` for a function `F` that is concave in `x` and satisfies
  `F u v ≥ min (f u) (f v)`, then a valid cut can be deepened [HT, Theorem V.4][HT]; for a concave
  quadratic function `F` is the associated bilinear form (Konno's cuts).
* The **cut and split** algorithm partitions a cone instead of adding cuts; it is finite if the
  hyperplanes generated later do not cut off the points generated before
  ([Jacobsen][Jacobsen1981], [HT, Proposition V.5][HT]).

## Main definitions

* `ConvexAnalysis.cutSet D x π k`: the part of `D` left over by the first `k` cuts.
* `ConvexAnalysis.tightSet`, `ConvexAnalysis.zeroFace`, `ConvexAnalysis.IsExtremeFaceRel`: active
  constraints, faces given by active constraints, and extreme faces relative to a set
  [HT, Definition V.2][HT].
* `ConvexAnalysis.generatingInf F M`: the function `Φ x = inf_{v ∈ M} F x v` of [HT, (35)][HT].
* `ConvexAnalysis.konnoForm p C`: the bilinear function `⟪p, u⟫ + ⟪p, v⟫ - ⟪u, C v⟫`.

## Main statements

* `ConvexAnalysis.not_forall_mem_cutSet`: **finiteness of the cutting algorithm** with bounded cuts
  [HT, Theorem V.2][HT], and `ConvexAnalysis.le_of_forall_cutSet_apply_le_one`, the correctness of
  its stopping test (with `ConvexAnalysis.one_lt_apply_sub_of_lt`, [HT, Theorem V.1][HT]).
* `ConvexAnalysis.Convex.mem_extremePoints_of_mem_nhds`: a vertex of the remaining polytope that
  satisfies the cuts strictly is a vertex of `D`.
* `ConvexAnalysis.isExtremeFaceRel_zeroFace_iff`: the characterization of **extreme faces**
  [HT, Proposition V.2][HT].
* `ConvexAnalysis.exists_facialCut`, `ConvexAnalysis.tightSet_subset_of_lt`,
  `ConvexAnalysis.notMem_extremePoints_of_tightSet_subset`: **facial cuts** exist and lose no vertex
  [HT, Proposition V.4][HT].
* `ConvexAnalysis.not_forall_mem_facialCut`: **finiteness of the facial cut algorithm**
  [HT, Theorem V.3][HT].
* `ConvexAnalysis.one_lt_sum_repr_div_of_generating`,
  `ConvexAnalysis.one_lt_sum_repr_div_of_generating_concavityCut`: **deeper cuts**
  [HT, Theorem V.4, Corollary V.1][HT]; `ConvexAnalysis.concaveOn_generatingInf`,
  `ConvexAnalysis.isGLB_image_generatingInf_iff` [HT, Proposition V.6][HT];
  `ConvexAnalysis.quasiconcaveOn_diag` [HT, Proposition V.7][HT].
* `ConvexAnalysis.min_le_konnoForm`, `ConvexAnalysis.min_lt_konnoForm`,
  `ConvexAnalysis.isGreatest_quadratic_root`: the concave quadratic case
  [HT, Propositions V.8, V.9][HT].
* `ConvexAnalysis.not_forall_dotProduct_smul_le_one`: **finiteness of cut and split**
  [HT, Proposition V.5][HT].

## Implementation notes

* Runs are modeled by their points and cuts; that `x k` is a vertex and a local minimizer is not
  needed for finiteness. In [HT, Algorithm V.1][HT] the cuts are kept when the incumbent changes
  (Step 4), so all points satisfy all earlier cuts and Theorem V.2 follows without HT's division
  into cycles; it needs `D` bounded, not polyhedral.
* The polyhedron is `D = {y ∈ A | ℓ i y ≥ 0}` with an affine subspace `A` and affine functions
  `ℓ i`; [HT] has `ℓ i y = y i`. That a face is not a vertex is stated by two distinct points; HT's
  condition `|Z| < n - m` is a rank condition for it.
* **The proof of [HT, Proposition V.5][HT]** (p. 210) has a gap. It infers from
  `0, θ i • e i, w 0 ∈ {p j ≤ 1}` that the distance `1 / ‖p j‖` from `0` to the hyperplane
  `{p j = 1}` is bounded below. This does not follow, since `0` is a vertex of the polytope spanned
  by these points: `p = (1, -M)` satisfies `p ≤ 1` at `0`, `e₁`, `e₂` and a given point with
  positive coordinates for all large `M`. The proposition holds: `D` has interior points (assumed on
  p. 181), so by continuity there is a feasible point `xs` better than the incumbent with positive
  coordinates, and `p j ⬝ᵥ xs ≥ 1` then bounds `p j` from below as well.
* `ConvexAnalysis.isGreatest_quadratic_root` assumes `c > 0`; in [HT, Proposition V.9][HT] this
  follows from the standing assumption (p. 181) that all level sets `{f ≥ α}` are bounded.
* In [HT, Algorithm V.2][HT] (p. 198) the initial threshold may be `δ₀ = 0`. Then no facial cut is
  ever made and the proof of [HT, Theorem V.3][HT] (`‖π k‖ ≤ 1 / δ`) does not apply;
  `ConvexAnalysis.not_forall_mem_facialCut` assumes `δ k > 0`.
* Not formalized: the linear programs that compute extreme faces, facial cuts and Konno's cuts
  ([HT, Procedure I, Propositions V.3, V.10][HT]), the extension of a concave function from `D` to
  the whole space [HT, Proposition V.1][HT], and the bilinear programming cuts of [HT, Section
  V.4.3][HT].
* Mathlib has no cutting plane methods, and no open Mathlib pull request covers them (searched on
  2026-12-22 for "cutting plane", "concave minimization", "extreme point polyhedron"); see also
  `ConvexAnalysis.ConcavityCuts`.

## References

* [R. Horst, H. Tuy, *Global Optimization: Deterministic Approaches*][HT], 3rd ed., Springer, 1996,
  Chapter V (Sections V.1–V.4).
* [S. E. Jacobsen, *Convergence of a Tuy-type algorithm for concave minimization subject to linear
  inequality constraints*][Jacobsen1981], Appl. Math. Optim. 7 (1981), 1–9.
* [H. Konno, *Maximization of a convex quadratic function under linear constraints*][Konno1976],
  Math. Programming 11 (1976), 117–127.
* [A. Majthay, A. Whinston, *Quasi-concave minimization subject to linear
  constraints*][MajthayWhinston1974], Discrete Math. 9 (1974), 35–59.

The three articles are cited through [HT]; they were not consulted.

## Tags

concave minimization, cutting plane, facial cut, extreme face, concavity cut, polar cut, cut and
split, global optimization
-/

@[expose] public section

open Set Filter Topology Bornology

open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Finiteness of cutting procedures -/

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- In a bounded sequence of a proper space two terms are arbitrarily close: for every `C` there are
`k < j` with `C ‖x j - x k‖ < 1`. -/
theorem exists_lt_mul_norm_sub_lt_one [ProperSpace E] {x : ℕ → E} (hx : IsBounded (range x))
    (C : ℝ) : ∃ k j, k < j ∧ C * ‖x j - x k‖ < 1 := by
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hx fun n ↦ mem_range_self n
  have hpos : 0 < 1 / (|C| + 1) := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq _ hpos
  refine ⟨φ N, φ (N + 1), hφ N.lt_succ_self, ?_⟩
  have h := hN (N + 1) N.le_succ
  rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h
  have h0 : 0 ≤ ‖x (φ (N + 1)) - x (φ N)‖ := norm_nonneg _
  simp only [Function.comp_apply] at h
  nlinarith [le_abs_self C]

/-- **Finiteness of cutting procedures with bounded cuts** [HT, Corollary III.2, Theorem V.2][HT]:
in a finite-dimensional space, no infinite bounded sequence `x k` satisfies all the cuts
`π k (x - x k) ≥ 1` generated before with `‖π k‖ ≤ C`: the cuts have depth at least `1 / C`. -/
theorem not_forall_one_le_apply_sub [ProperSpace E] {x : ℕ → E} {π : ℕ → E →L[ℝ] ℝ} {C : ℝ}
    (hx : IsBounded (range x)) (hπ : ∀ k, ‖π k‖ ≤ C) :
    ¬ ∀ k j, k < j → 1 ≤ π k (x j - x k) := by
  intro h
  obtain ⟨k, j, hkj, hlt⟩ := exists_lt_mul_norm_sub_lt_one hx C
  have h1 := h k j hkj
  have h2 := (le_abs_self _).trans ((π k).le_opNorm (x j - x k))
  have h3 := mul_le_mul_of_nonneg_right (hπ k) (norm_nonneg (x j - x k))
  linarith

/-- The part of `D` left over by the first `k` cuts `π i (x - x i) ≥ 1` of a cutting algorithm:
the polytope `D k` of [HT, Algorithm V.1][HT]. -/
def cutSet (D : Set E) (x : ℕ → E) (π : ℕ → E →L[ℝ] ℝ) (k : ℕ) : Set E :=
  {y ∈ D | ∀ i < k, 1 ≤ π i (y - x i)}

variable {D : Set E} {x : ℕ → E} {π : ℕ → E →L[ℝ] ℝ} {f : E → ℝ} {γ : ℕ → ℝ} {k : ℕ}

/-- **Finiteness of the cutting algorithm** [HT, Theorem V.2][HT]: over a bounded set `D`, a run
`x k ∈ D k` of [HT, Algorithm V.1][HT] with cuts of bounded norm is finite. -/
theorem not_forall_mem_cutSet [ProperSpace E] (hD : IsBounded D) {C : ℝ} (hπ : ∀ k, ‖π k‖ ≤ C) :
    ¬ ∀ k, x k ∈ cutSet D x π k := fun h ↦
  not_forall_one_le_apply_sub (hD.subset (range_subset_iff.2 fun k ↦ (h k).1)) hπ
    fun k j hkj ↦ (h j).2 k hkj

/-- **The cuts lose no better point** [HT, Section V.1.2][HT]: if every cut `i < k` is satisfied by
the points of `D i` with `f y < γ i` and the incumbent values `γ i` are at least `c`, then every
point of `D` with `f y < c` lies in `D k`. -/
theorem mem_cutSet_of_lt (hv : ∀ i < k, IsValidCut (γ i) f (cutSet D x π i)
    fun y ↦ π i (y - x i) - 1) {c : ℝ} (hγ : ∀ i < k, c ≤ γ i) {y : E} (hy : y ∈ D)
    (hf : f y < c) : y ∈ cutSet D x π k := by
  induction k with
  | zero => exact ⟨hy, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    have h := ih (fun i hi ↦ hv i (hi.trans k.lt_succ_self))
      fun i hi ↦ hγ i (hi.trans k.lt_succ_self)
    refine ⟨hy, fun i hi ↦ ?_⟩
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
    · exact h.2 i hi
    · have := hv i i.lt_succ_self y h (hf.trans_le (hγ i i.lt_succ_self))
      linarith

/-- **Correctness of the stopping test of the cutting algorithm** [HT, Algorithm V.1, Step 2][HT]:
if every point of `D k` better than the incumbent satisfies the current cut strictly and
`π k (y - x k) ≤ 1` on `D k`, then the incumbent value `γ k` is a lower bound of `f` on `D`. For
concavity cuts the first hypothesis holds by `ConvexAnalysis.one_lt_apply_sub_of_lt`, the first part
of [HT, Theorem V.1][HT]. -/
theorem le_of_forall_cutSet_apply_le_one (hv : ∀ i < k, IsValidCut (γ i) f (cutSet D x π i)
    fun y ↦ π i (y - x i) - 1) (hγ : ∀ i < k, γ k ≤ γ i)
    (hk : ∀ y ∈ cutSet D x π k, f y < γ k → 1 < π k (y - x k))
    (hstop : ∀ y ∈ cutSet D x π k, π k (y - x k) ≤ 1) {y : E} (hy : y ∈ D) : γ k ≤ f y := by
  by_contra! hlt
  have hmem := mem_cutSet_of_lt hv hγ hy hlt
  exact (hk y hmem hlt).not_ge (hstop y hmem)

end Finite

section ExtremePoints

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- An extreme point of `D ∩ C` in the interior of `C` is an extreme point of the convex set `D`.
So a vertex of the residual polytope that satisfies all previous cuts strictly is a vertex of `D`
([HT, Section V.1.2][HT]). -/
theorem Convex.mem_extremePoints_of_mem_nhds {D C : Set E} (hD : Convex ℝ D) {y : E}
    (hy : y ∈ (D ∩ C).extremePoints ℝ) (hC : C ∈ 𝓝 y) : y ∈ D.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left] at hy ⊢
  refine ⟨hy.1.1, fun a ha b hb hab ↦ ?_⟩
  have key : ∀ c, Tendsto (fun t : ℝ ↦ y + t • (c - y)) (𝓝[>] 0) (𝓝 y) := fun c ↦ by
    have : Tendsto (fun t : ℝ ↦ y + t • (c - y)) (𝓝 0) (𝓝 (y + (0 : ℝ) • (c - y))) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto _)
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨hta, htb⟩, ht0, ht1⟩⟩ := (((key a).eventually hC).and ((key b).eventually hC) |>.and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hin : ∀ c ∈ D, y + t • (c - y) ∈ D := fun c hc ↦
    hD.add_smul_sub_mem hy.1.1 hc ⟨ht0.le, ht1.le⟩
  have hseg : y ∈ openSegment ℝ (y + t • (a - y)) (y + t • (b - y)) := by
    obtain ⟨u, v, hu, hv, huv, h⟩ := hab
    refine ⟨u, v, hu, hv, huv, ?_⟩
    have h1 : u • (y + t • (a - y)) + v • (y + t • (b - y)) =
        (u + v) • y + t • ((u • a + v • b) - (u + v) • y) := by module
    rw [h1, h, huv, one_smul, sub_self, smul_zero, add_zero]
  have h := hy.2 _ ⟨hin a ha, hta⟩ _ ⟨hin b hb, htb⟩ hseg
  have h2 : t • (a - y) = 0 := by simpa using h
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 ht0.ne'
  · exact sub_eq_zero.1 h3

end ExtremePoints

/-! ### Extreme faces and facial cuts -/

section Facial

variable {E : Type*} {κ : Type*}

/-- The constraints `ℓ i y ≥ 0` that are active at `y`: the set `Z(x)` of [HT, Section V.2.2][HT],
where the constraints are `x i ≥ 0`. -/
def tightSet (ℓ : κ → E → ℝ) (y : E) : Set κ := {i | ℓ i y = 0}

/-- The face `{y ∈ D | ℓ i y = 0 for i ∈ Z}` of `D`. -/
def zeroFace (D : Set E) (ℓ : κ → E → ℝ) (Z : Set κ) : Set E := {y ∈ D | ∀ i ∈ Z, ℓ i y = 0}

variable {D M : Set E} {ℓ : κ → E → ℝ} {Z : Set κ}

/-- **Facial cuts are valid** [HT, Proposition V.4][HT], first step: if `∑_{i ∈ Z} a i ℓ i y < ρ`
forces `ℓ h y > 0` for `h ∉ Z` on `D ∩ M`, then the points of `D ∩ M` cut off by
`∑_{i ∈ Z} a i ℓ i y ≥ ρ` have no active constraint outside `Z`. -/
theorem tightSet_subset_of_lt {Z : Finset κ} {a : κ → ℝ} {ρ : ℝ}
    (hρ : ∀ y ∈ D ∩ M, ∑ i ∈ Z, a i * ℓ i y < ρ → ∀ h ∉ Z, 0 < ℓ h y) {y : E} (hy : y ∈ D ∩ M)
    (hlt : ∑ i ∈ Z, a i * ℓ i y < ρ) : tightSet ℓ y ⊆ Z := fun h hh ↦ by
  by_contra hZ
  exact (hρ y hy hlt h hZ).ne' hh

/-- **A facial cut exists** ([HT, Section V.2.3][HT], (28)): let `D ∩ M` be compact, the `ℓ i`
continuous and nonnegative on `D`, and let `ℓ h > 0` for `h ∉ Z` on `F ∩ M`, where `F` is the face
of `Z` (`F` is an extreme face of `D` relative to `M`). For weights `a i > 0` there is `ρ > 0` such
that on `D ∩ M` the inequality `∑_{i ∈ Z} a i ℓ i y < ρ` forces `ℓ h y > 0` for all `h ∉ Z`. -/
theorem exists_facialCut [TopologicalSpace E] [Finite κ] (hcomp : IsCompact (D ∩ M))
    (hℓ : ∀ i, Continuous (ℓ i)) (hnn : ∀ y ∈ D, ∀ i, 0 ≤ ℓ i y) {Z : Finset κ} {a : κ → ℝ}
    (ha : ∀ i ∈ Z, 0 < a i) (hF : ∀ y ∈ zeroFace D ℓ Z ∩ M, ∀ h ∉ Z, 0 < ℓ h y) :
    ∃ ρ > 0, ∀ y ∈ D ∩ M, ∑ i ∈ Z, a i * ℓ i y < ρ → ∀ h ∉ Z, 0 < ℓ h y := by
  set K : Set E := (D ∩ M) ∩ ⋃ h ∈ {h | h ∉ Z}, {y | ℓ h y = 0} with hK
  have hKc : IsCompact K := hcomp.inter_right
    ((Set.toFinite _).isClosed_biUnion fun h _ ↦ isClosed_eq (hℓ h) continuous_const)
  have hcont : Continuous fun y ↦ ∑ i ∈ Z, a i * ℓ i y := by fun_prop
  have hKpos : ∀ y ∈ K, 0 < ∑ i ∈ Z, a i * ℓ i y := by
    rintro y ⟨hy, hyK⟩
    obtain ⟨h, hh, hh0⟩ := mem_iUnion₂.1 hyK
    have hterm : ∀ i ∈ Z, 0 ≤ a i * ℓ i y := fun i hi ↦ mul_nonneg (ha i hi).le (hnn y hy.1 i)
    refine lt_of_le_of_ne (Finset.sum_nonneg hterm) fun h0 ↦ ?_
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0.symm
    exact (hF y ⟨⟨hy.1, fun i hi ↦ (mul_eq_zero.1 (hz i hi)).resolve_left (ha i hi).ne'⟩, hy.2⟩
      h hh).ne' hh0
  have hpos : ∃ ρ > 0, ∀ y ∈ K, ρ ≤ ∑ i ∈ Z, a i * ℓ i y := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨y, hy, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
      exact ⟨_, hKpos y hy, fun z hz ↦ hmin hz⟩
  obtain ⟨ρ, hρ, hle⟩ := hpos
  refine ⟨ρ, hρ, fun y hy hlt h hh ↦ (hnn y hy.1 h).lt_of_ne fun h0 ↦ hlt.not_ge ?_⟩
  exact hle y ⟨hy, mem_iUnion₂.2 ⟨h, hh, h0.symm⟩⟩

/-- A facial cut `∑_{i ∈ Z} a i ℓ i y ≥ ρ` with `ρ > 0` eliminates the whole face of `Z`. -/
theorem sum_mul_lt_of_mem_zeroFace {Z : Finset κ} {a : κ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {y : E}
    (hy : y ∈ zeroFace D ℓ Z) : ∑ i ∈ Z, a i * ℓ i y < ρ := by
  rwa [Finset.sum_eq_zero fun i hi ↦ by rw [hy.2 i hi, mul_zero]]

end Facial

section Polyhedral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*} [Finite κ]
  {A : AffineSubspace ℝ E} {ℓ : κ → E →ᵃ[ℝ] ℝ} {D : Set E} {Z : Set κ}

omit [Finite κ] in
/-- The value of an affine function at `y + t (b - a)`. -/
private theorem affineMap_add_smul_sub (h : E →ᵃ[ℝ] ℝ) (y a b : E) (t : ℝ) :
    h (y + t • (b - a)) = h y + t * (h b - h a) := by
  have h1 : h (y + t • (b - a)) = h.linear (t • (b - a)) + h y := by
    rw [add_comm, ← vadd_eq_add, h.map_vadd, vadd_eq_add]
  have h2 : h.linear (b - a) = h b - h a := by
    simpa using h.linear_apply_vsub b a
  rw [h1, map_smul, h2, smul_eq_mul, add_comm]

/-- Moving from a point `y` of the polyhedron `D = {y ∈ A | ℓ i y ≥ 0}` a little in a direction
`b - a` of its face with zero set `Z ⊇ tightSet y` stays in `D`. -/
theorem eventually_add_smul_sub_mem (hD : D = {y | y ∈ A ∧ ∀ i, 0 ≤ ℓ i y}) {y a b : E}
    (hy : y ∈ D) (hyZ : tightSet (fun i ↦ ⇑(ℓ i)) y ⊆ Z)
    (ha : a ∈ zeroFace D (fun i ↦ ⇑(ℓ i)) Z) (hb : b ∈ zeroFace D (fun i ↦ ⇑(ℓ i)) Z) :
    ∀ᶠ t : ℝ in 𝓝 0, y + t • (b - a) ∈ D := by
  subst hD
  have h : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ ℓ i (y + t • (b - a)) := fun i ↦ by
    by_cases hi : ℓ i y = 0
    · have hiZ : i ∈ Z := hyZ hi
      refine Eventually.of_forall fun t ↦ ?_
      have h1 : ℓ i a = 0 := ha.2 i hiZ
      have h2 : ℓ i b = 0 := hb.2 i hiZ
      rw [affineMap_add_smul_sub, hi, h1, h2]
      simp
    · have hpos : 0 < ℓ i y := (hy.2 i).lt_of_ne' hi
      have hc : Tendsto (fun t : ℝ ↦ ℓ i y + t * (ℓ i b - ℓ i a)) (𝓝 0) (𝓝 (ℓ i y)) := by
        have : Continuous fun t : ℝ ↦ ℓ i y + t * (ℓ i b - ℓ i a) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hc.eventually (lt_mem_nhds hpos)] with t ht
      rw [affineMap_add_smul_sub]
      exact ht.le
  filter_upwards [eventually_all.2 h] with t ht
  refine ⟨?_, ht⟩
  have := A.smul_vsub_vadd_mem t hb.1.1 ha.1.1 hy.1
  simpa [add_comm] using this

/-- **Facial cuts lose no vertex** [HT, Proposition V.4][HT]: let `D = {y ∈ A | ℓ i y ≥ 0}` and let
the face `F` of `Z` contain two points (it is not a vertex). Then no point `y ∈ D` whose active
constraints all lie in `Z` is an extreme point of `D`; by `ConvexAnalysis.tightSet_subset_of_lt`
this applies to every point of `D ∩ M` cut off by the facial cut. -/
theorem notMem_extremePoints_of_tightSet_subset (hD : D = {y | y ∈ A ∧ ∀ i, 0 ≤ ℓ i y}) {y : E}
    (hyZ : tightSet (fun i ↦ ⇑(ℓ i)) y ⊆ Z)
    (hF : (zeroFace D (fun i ↦ ⇑(ℓ i)) Z).Nontrivial) : y ∉ D.extremePoints ℝ := by
  intro hy
  obtain ⟨a, ha, b, hb, hab⟩ := hF
  rw [mem_extremePoints_iff_left] at hy
  have h1 := eventually_add_smul_sub_mem hD hy.1 hyZ ha hb
  have h2 := eventually_add_smul_sub_mem hD hy.1 hyZ hb ha
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((h1.filter_mono nhdsWithin_le_nhds).and
    (h2.filter_mono nhdsWithin_le_nhds)).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hmid : y ∈ openSegment ℝ (y + t • (b - a)) (y + t • (a - b)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h3 : t • (b - a) = 0 := by simpa using hy.2 _ h1 _ h2 hmid
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact (mem_Ioi.1 ht).ne' h4
  · exact hab (sub_eq_zero.1 h4).symm

variable [FiniteDimensional ℝ E]

/-- The **relative interior of a face of a polyhedron**: if some point `x₀` of `D` has the zero set
`Z`, then the relative interior of the face of `Z` consists of the points of the face at which no
other constraint is active ([HT, Section V.2.2][HT], in the proof of Proposition V.2). -/
theorem mem_intrinsicInterior_zeroFace_iff (hD : D = {y | y ∈ A ∧ ∀ i, 0 ≤ ℓ i y}) {x₀ y : E}
    (hx₀ : x₀ ∈ D) :
    y ∈ intrinsicInterior ℝ
        (zeroFace D (fun i ↦ ⇑(ℓ i)) (tightSet (fun i ↦ ⇑(ℓ i)) x₀)) ↔
      y ∈ zeroFace D (fun i ↦ ⇑(ℓ i)) (tightSet (fun i ↦ ⇑(ℓ i)) x₀) ∧
        ∀ i ∉ tightSet (fun i ↦ ⇑(ℓ i)) x₀, 0 < ℓ i y := by
  set Z := tightSet (fun i ↦ ⇑(ℓ i)) x₀
  set F := zeroFace D (fun i ↦ ⇑(ℓ i)) Z with hFdef
  have hx₀F : x₀ ∈ F := ⟨hx₀, fun i hi ↦ hi⟩
  have hFc : Convex ℝ F := by
    intro a ha b hb u v hu hv huv
    have hval : ∀ i, ℓ i (u • a + v • b) = u * ℓ i a + v * ℓ i b := fun i ↦
      Convex.combo_affine_apply huv
    rw [hFdef, hD] at ha hb ⊢
    refine ⟨⟨A.convex ha.1.1 hb.1.1 hu hv huv, fun i ↦ ?_⟩, fun i hi ↦ ?_⟩
    · rw [hval]; exact add_nonneg (mul_nonneg hu (ha.1.2 i)) (mul_nonneg hv (hb.1.2 i))
    · have h1 := ha.2 i hi
      have h2 := hb.2 i hi
      simp only at h1 h2 ⊢
      rw [hval, h1, h2]; simp
  rw [Convex.mem_intrinsicInterior_iff hFc]
  refine and_congr_right fun hy ↦ ⟨fun h i hi ↦ ?_, fun hpos a ha ↦ ?_⟩
  · obtain ⟨t, ht, hmem⟩ := h x₀ hx₀F
    rw [hFdef, hD] at hmem
    have h1 := hmem.1.2 i
    rw [affineMap_add_smul_sub] at h1
    rw [hD] at hx₀
    have h2 : 0 < ℓ i x₀ := (hx₀.2 i).lt_of_ne' hi
    by_contra! h3
    nlinarith
  · have hyZ : tightSet (fun i ↦ ⇑(ℓ i)) y ⊆ Z := fun i hi ↦ by
      by_contra h; exact (hpos i h).ne' hi
    obtain ⟨t, h1, ht⟩ := (((eventually_add_smul_sub_mem hD hy.1 hyZ ha hy).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨t, ht, h1, fun i hi ↦ ?_⟩
    have h2 : ℓ i a = 0 := ha.2 i hi
    have h3 : ℓ i y = 0 := hy.2 i hi
    simp only
    rw [affineMap_add_smul_sub, h2, h3]
    simp

/-- `F` is an **extreme face** of a polyhedron relative to `M` [HT, Definition V.2][HT]:
`∅ ≠ F ∩ M ⊆ ri F`. In [HT] `F` is a face; this is not part of the definition here. -/
def IsExtremeFaceRel (F M : Set E) : Prop :=
  (F ∩ M).Nonempty ∧ F ∩ M ⊆ intrinsicInterior ℝ F

/-- **Characterization of extreme faces** [HT, Proposition V.2][HT]: for `x₀ ∈ D ∩ M`, the smallest
face `F` of `D = {y ∈ A | ℓ i y ≥ 0}` that contains `x₀` is an extreme face of `D` relative to `M`
if and only if the constraints that are inactive at `x₀` are inactive on all of `F ∩ M`. -/
theorem isExtremeFaceRel_zeroFace_iff (hD : D = {y | y ∈ A ∧ ∀ i, 0 ≤ ℓ i y}) {M : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ D ∩ M) :
    IsExtremeFaceRel (zeroFace D (fun i ↦ ⇑(ℓ i)) (tightSet (fun i ↦ ⇑(ℓ i)) x₀)) M ↔
      ∀ y ∈ zeroFace D (fun i ↦ ⇑(ℓ i)) (tightSet (fun i ↦ ⇑(ℓ i)) x₀) ∩ M,
        ∀ i ∉ tightSet (fun i ↦ ⇑(ℓ i)) x₀, 0 < ℓ i y :=
  ⟨fun h _ hy ↦ ((mem_intrinsicInterior_zeroFace_iff hD hx₀.1).1 (h.2 hy)).2,
    fun h ↦ ⟨⟨x₀, ⟨hx₀.1, fun _ hi ↦ hi⟩, hx₀.2⟩,
      fun _ hy ↦ (mem_intrinsicInterior_zeroFace_iff hD hx₀.1).2 ⟨hy.1, h _ hy⟩⟩⟩

end Polyhedral

section FacialFinite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {κ : Type*} [Finite κ]
  {D : Set E} {ℓ : κ → E → ℝ}

/-- **Finiteness of the facial cut algorithm** [HT, Theorem V.3][HT]. In iteration `k` of [HT,
Algorithm V.2][HT] a cut with feasible set `C k` is added. If `k ∉ S` it is a concavity cut
`π k (y - x k) ≥ 1`, and after a cut of depth less than `δ k` (that is, `‖π k‖ δ k > 1`) the next
step is not of this kind. Here `δ k` is the threshold in force at the start of iteration `k` or
after it (`δ_{k-1}` or `δ_k` in [HT]); it does not change between two steps outside `S`. If `k ∈ S`,
the cut eliminates a face of `D` (with zero set `Z k`) that meets the region `⋂_{i < k} C i` left
over before; this covers the vertices and the facial cuts of [HT]. The statement covers all cycles
of the algorithm together (the cuts are kept when the incumbent changes), if the first step of each
cycle is counted in `S`: its point is a vertex of `D`
(`ConvexAnalysis.Convex.mem_extremePoints_of_mem_nhds`), a face removed by its cut. Then the run is
finite: no infinite sequence of points `x k ∈ D ∩ ⋂_{i < k} C i` exists, if `D` is bounded. -/
theorem not_forall_mem_facialCut (hD : IsBounded D) {x : ℕ → E} {π : ℕ → E →L[ℝ] ℝ}
    {C : ℕ → Set E} {δ : ℕ → ℝ} {S : Set ℕ} {Z : ℕ → Set κ} (hδ : ∀ k, 0 < δ k)
    (hC : ∀ k ∉ S, C k ⊆ {y | 1 ≤ π k (y - x k)})
    (hdeep : ∀ k ∉ S, k + 1 ∉ S → ‖π k‖ * δ k ≤ 1)
    (hδS : ∀ k ∉ S, k + 1 ∉ S → δ (k + 1) = δ k)
    (hmeet : ∀ k ∈ S, (zeroFace D ℓ (Z k) ∩ ⋂ i ∈ Iio k, C i).Nonempty)
    (hcut : ∀ k ∈ S, Disjoint (zeroFace D ℓ (Z k)) (C k)) :
    ¬ ∀ k, x k ∈ D ∩ ⋂ i ∈ Iio k, C i := by
  intro h
  have hinj : InjOn Z S := by
    have key : ∀ k ∈ S, ∀ j ∈ S, k < j → Z k ≠ Z j := fun k hk j hj hkj he ↦ by
      obtain ⟨y, hy, hyC⟩ := hmeet j hj
      exact (hcut k hk).ne_of_mem (he ▸ hy) (mem_iInter₂.1 hyC k hkj) rfl
    intro k hk j hj he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key k hk j hj hlt he
    · exact key j hj k hk hlt he.symm
  have hfin : S.Finite := Set.Finite.of_finite_image (Set.toFinite (Z '' S)) hinj
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hnot : ∀ k, N + 1 + k ∉ S := fun k hk ↦ by have := hN hk; omega
  have hconst : ∀ k, δ (N + 1 + k) = δ (N + 1) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, ← hδS _ (hnot k) (hnot (k + 1))]; rfl
  refine not_forall_one_le_apply_sub (x := fun k ↦ x (N + 1 + k)) (π := fun k ↦ π (N + 1 + k))
    (C := 1 / δ (N + 1)) (hD.subset (range_subset_iff.2 fun k ↦ (h _).1)) (fun k ↦ ?_)
    fun k j hkj ↦ ?_
  · rw [le_div_iff₀ (hδ _), ← hconst k]
    exact hdeep _ (hnot k) (hnot (k + 1))
  · exact hC _ (hnot k) (mem_iInter₂.1 (h (N + 1 + j)).2 (N + 1 + k) (by simpa using hkj))

end FacialFinite

/-! ### Deeper cuts from a function of two variables -/

section Generating

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {F : E → E → ℝ} {f : E → ℝ} {D M : Set E}
  {α : ℝ}

/-- The function `Φ x = inf_{v ∈ M} F x v` of [HT, Section V.4.1][HT], (35); meaningful where
`F x` is bounded below on `M ≠ ∅` (otherwise the value is the junk value `0`). -/
noncomputable def generatingInf (F : E → E → ℝ) (M : Set E) (x : E) : ℝ := ⨅ v : M, F x v

omit [AddCommGroup E] [Module ℝ E] in
/-- `α ≤ Φ x` if and only if `α ≤ F x v` for all `v ∈ M`. -/
theorem le_generatingInf_iff (hM : M.Nonempty) {x : E} (hb : BddBelow (F x '' M)) :
    α ≤ generatingInf F M x ↔ ∀ v ∈ M, α ≤ F x v := by
  have := hM.to_subtype
  have hb' : BddBelow (range fun v : M ↦ F x v) := by rwa [image_eq_range] at hb
  rw [generatingInf, le_ciInf_iff hb']
  exact Subtype.forall

/-- **[HT, Proposition V.6][HT]**, first part: `Φ` is concave, if `F · v` is concave for every
`v ∈ M`. -/
theorem concaveOn_generatingInf (hM : M.Nonempty) (hb : ∀ x, BddBelow (F x '' M))
    (hF : ∀ v ∈ M, ConcaveOn ℝ univ (F · v)) : ConcaveOn ℝ univ (generatingInf F M) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb' hab ↦
    (le_generatingInf_iff hM (hb _)).2 fun v hv ↦ ?_⟩
  have h1 := (le_generatingInf_iff hM (hb x)).1 le_rfl v hv
  have h2 := (le_generatingInf_iff hM (hb y)).1 le_rfl v hv
  refine le_trans ?_ ((hF v hv).2 (mem_univ x) (mem_univ y) ha hb' hab)
  exact add_le_add (smul_le_smul_of_nonneg_left h1 ha) (smul_le_smul_of_nonneg_left h2 hb')

omit [AddCommGroup E] [Module ℝ E] in
/-- **[HT, Proposition V.6][HT]**, (36): `Φ` and `f` have the same infimum on `M`, if
`F x x = f x` and `F u v ≥ min (f u) (f v)` on `M`. -/
theorem isGLB_image_generatingInf_iff (hb : ∀ x ∈ M, BddBelow (F x '' M))
    (hdiag : ∀ x ∈ M, F x x = f x) (hmin : ∀ u ∈ M, ∀ v ∈ M, min (f u) (f v) ≤ F u v) {m : ℝ} :
    IsGLB (generatingInf F M '' M) m ↔ IsGLB (f '' M) m := by
  have : lowerBounds (generatingInf F M '' M) = lowerBounds (f '' M) := by
    ext c
    simp only [mem_lowerBounds, forall_mem_image]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · exact hdiag x hx ▸ (le_generatingInf_iff ⟨x, hx⟩ (hb x hx)).1 (h hx) x hx
    · exact (le_generatingInf_iff ⟨x, hx⟩ (hb x hx)).2 fun v hv ↦
        (le_min (h hx) (h hv)).trans (hmin x hx v hv)
  rw [IsGLB, IsGLB, this]

/-- **[HT, Proposition V.7][HT]**: if `F` is concave in the first variable, affine (here: concave)
in the second and `F u v ≥ min (F u u) (F v v)`, then `x ↦ F x x` is quasiconcave. -/
theorem quasiconcaveOn_diag (hF₁ : ∀ v, ConcaveOn ℝ univ (F · v))
    (hF₂ : ∀ u, ConcaveOn ℝ univ (F u)) (hmin : ∀ u v, min (F u u) (F v v) ≤ F u v) :
    QuasiconcaveOn ℝ univ fun x ↦ F x x := by
  intro c x hx y hy a b ha hb hab
  refine ⟨mem_univ _, ?_⟩
  have hxy : ∀ u v, c ≤ F u u → c ≤ F v v → c ≤ F u v := fun u v hu hv ↦
    (le_min hu hv).trans (hmin u v)
  have key : ∀ v, c ≤ F x v → c ≤ F y v → c ≤ F (a • x + b • y) v := fun v h1 h2 ↦
    (((hF₁ v).convex_ge c) ⟨mem_univ x, h1⟩ ⟨mem_univ y, h2⟩ ha hb hab).2
  exact (((hF₂ (a • x + b • y)).convex_ge c) ⟨mem_univ x, key x hx.2 (hxy y x hy.2 hx.2)⟩
    ⟨mem_univ y, key y (hxy x y hx.2 hy.2) hy.2⟩ ha hb hab).2

variable {ι : Type*} [Fintype ι] {t t' : ι → ℝ}

/-- A point with nonnegative coordinates between the hyperplanes `∑ xᵢ / tᵢ = 1` and
`∑ xᵢ / t'ᵢ = 1` is a convex combination of the points `tᵢ bᵢ`, `t'ᵢ bᵢ` (in the proof of
[HT, Theorem V.4][HT]). -/
theorem Convex.mem_of_one_le_sum_div {G : Set E} (hG : Convex ℝ G) (b : Module.Basis ι ℝ E)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, 0 < t' i) (h : ∀ i, t i • b i ∈ G) (h' : ∀ i, t' i • b i ∈ G)
    {x : E} (hx : ∀ i, 0 ≤ b.repr x i) (h1 : 1 ≤ ∑ i, b.repr x i / t i)
    (h2 : ∑ i, b.repr x i / t' i ≤ 1) : x ∈ G := by
  set p := ∑ i, b.repr x i / t i
  set q := ∑ i, b.repr x i / t' i
  obtain ⟨u, v, hu, hv, huv, he⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ u * p + v * q = 1 := by
    have hmem : (1 : ℝ) ∈ Icc q p := ⟨h2, h1⟩
    rw [← segment_eq_Icc (h2.trans h1)] at hmem
    obtain ⟨u, v, hu, hv, huv, he⟩ := hmem
    exact ⟨v, u, hv, hu, by linarith, by simp only [smul_eq_mul] at he; linarith⟩
  have hmem := hG.sum_mem (t := (Finset.univ : Finset (ι ⊕ ι)))
    (w := Sum.elim (fun i ↦ u * (b.repr x i / t i)) fun i ↦ v * (b.repr x i / t' i))
    (z := Sum.elim (fun i ↦ t i • b i) fun i ↦ t' i • b i)
    (by
      rintro (i | i) -
      · exact mul_nonneg hu (div_nonneg (hx i) (ht i).le)
      · exact mul_nonneg hv (div_nonneg (hx i) (ht' i).le))
    (by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]; exact he)
    (by rintro (i | i) -; exacts [h i, h' i])
  convert hmem using 1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_smul]
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul]
  congr 1
  have h3 := (ht i).ne'
  have h4 := (ht' i).ne'
  field_simp
  linear_combination -(b.repr x i) * huv

/-- **Improvement of a valid cut** [HT, Theorem V.4][HT]: let `D` lie in the cone of the basis `b`
(vertex `0`), `F x x = f x` on `D` and `F · v` concave, and let `∑ xᵢ / tᵢ ≥ 1` be an `α`-valid cut
for `(f, D)`. If `F (tᵢ bᵢ) v ≥ α` and `F (t'ᵢ bᵢ) v ≥ α` for all `v ∈ D` with `∑ vᵢ / tᵢ ≥ 1`
(that is, `Φ_t ≥ α` at the points `tᵢ bᵢ` and `t'ᵢ bᵢ`, `ConvexAnalysis.le_generatingInf_iff`),
then every `x ∈ D` with `f x < α` satisfies `∑ xᵢ / t'ᵢ > 1`. In [HT] `t'ᵢ` is the largest number
with `Φ_t (t'ᵢ bᵢ) ≥ α`, so that `t' ≥ t` (finite; the case `t'ᵢ = +∞` is not covered), and `F u` is
affine; neither is needed. -/
theorem one_lt_sum_repr_div_of_generating (b : Module.Basis ι ℝ E)
    (hD : ∀ x ∈ D, ∀ i, 0 ≤ b.repr x i) (ht : ∀ i, 0 < t i) (ht' : ∀ i, 0 < t' i)
    (hdiag : ∀ x ∈ D, F x x = f x) (hF : ∀ v ∈ D, ConcaveOn ℝ univ (F · v))
    (hcut : IsValidCut α f D fun x ↦ ∑ i, b.repr x i / t i - 1)
    (h : ∀ i, ∀ v ∈ D, 1 ≤ ∑ j, b.repr v j / t j → α ≤ F (t i • b i) v)
    (h' : ∀ i, ∀ v ∈ D, 1 ≤ ∑ j, b.repr v j / t j → α ≤ F (t' i • b i) v) {x : E} (hx : x ∈ D)
    (hfx : f x < α) : 1 < ∑ i, b.repr x i / t' i := by
  by_contra! hle
  have h1 : 1 ≤ ∑ i, b.repr x i / t i := by linarith [hcut x hx hfx]
  have := (Convex.mem_of_one_le_sum_div ((hF x hx).convex_ge α) b ht ht'
    (fun i ↦ ⟨mem_univ _, h i x hx h1⟩) (fun i ↦ ⟨mem_univ _, h' i x hx h1⟩) (hD x hx) h1 hle).2
  rw [hdiag x hx] at this
  exact this.not_gt hfx

/-- **[HT, Corollary V.1][HT]**: the improvement of the concavity cut. Let `θᵢ > 0` with `f 0 ≥ α`,
`f (θᵢ bᵢ) ≥ α`, and let `F (θᵢ bᵢ) v ≥ F (θᵢ bᵢ) (y i)` for all `v ∈ D` with `∑ vⱼ / θⱼ ≥ 1` (in
[HT] `y i` is a minimizer). If `f (y i) ≥ α` for all `i` and `F (tᵢ bᵢ) v ≥ α` for all these `v`,
then `∑ xᵢ / tᵢ > 1` for every `x ∈ D` with `f x < α`. -/
theorem one_lt_sum_repr_div_of_generating_concavityCut (b : Module.Basis ι ℝ E) {θ : ι → ℝ}
    (hf : ConcaveOn ℝ univ f) (hD : ∀ x ∈ D, ∀ i, 0 ≤ b.repr x i) (h0 : α ≤ f 0)
    (hθ : ∀ i, 0 < θ i) (hfθ : ∀ i, α ≤ f (θ i • b i)) (ht : ∀ i, 0 < t i)
    (hdiag : ∀ x ∈ D, F x x = f x) (hF : ∀ v ∈ D, ConcaveOn ℝ univ (F · v))
    (hmin : ∀ u v, min (f u) (f v) ≤ F u v) {y : ι → E}
    (hy : ∀ i, IsMinOn (F (θ i • b i)) {v ∈ D | 1 ≤ ∑ j, b.repr v j / θ j} (y i))
    (hfy : ∀ i, α ≤ f (y i))
    (hFt : ∀ i, ∀ v ∈ D, 1 ≤ ∑ j, b.repr v j / θ j → α ≤ F (t i • b i) v) {x : E} (hx : x ∈ D)
    (hfx : f x < α) : 1 < ∑ i, b.repr x i / t i := by
  refine one_lt_sum_repr_div_of_generating b hD hθ ht hdiag hF ?_ (fun i v hv hv1 ↦ ?_) hFt hx hfx
  · simpa using isValidCut_concavityCut (x₀ := 0) b hf (by simpa using hD) (mem_univ _) h0 hθ
      (fun _ ↦ mem_univ _) (by simpa using hfθ)
  · exact (le_min (hfθ i) (hfy i)).trans ((hmin _ _).trans (hy i ⟨hv, hv1⟩))

end Generating

section Quadratic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : H} {C : H →ₗ[ℝ] H}

/-- The function `F u v = ⟪p, u⟫ + ⟪p, v⟫ - ⟪u, C v⟫` associated with the quadratic function
`f x = 2 ⟪p, x⟫ - ⟪x, C x⟫` ([HT, Section V.4.2][HT], (49)). -/
def konnoForm (p : H) (C : H →ₗ[ℝ] H) (u v : H) : ℝ := ⟪p, u⟫_ℝ + ⟪p, v⟫_ℝ - ⟪u, C v⟫_ℝ

/-- `F x x = f x` ([HT, Proposition V.8][HT], (32)). -/
theorem konnoForm_self (x : H) : konnoForm p C x x = 2 * ⟪p, x⟫_ℝ - ⟪x, C x⟫_ℝ := by
  rw [konnoForm]; ring

/-- `F` is affine, hence concave, in the first variable ([HT, Proposition V.8][HT], (34)). -/
theorem concaveOn_konnoForm_left (v : H) : ConcaveOn ℝ univ (konnoForm p C · v) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [konnoForm, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
    smul_eq_mul, RCLike.conj_to_real]
  linear_combination ⟪p, v⟫_ℝ * hab

/-- `F` is affine, hence concave, in the second variable ([HT, Proposition V.8][HT], (34)). -/
theorem concaveOn_konnoForm_right (u : H) : ConcaveOn ℝ univ (konnoForm p C u) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [konnoForm, inner_add_right, inner_smul_right, map_add, map_smul, smul_eq_mul]
  linear_combination ⟪p, u⟫_ℝ * hab

/-- The identity in the proof of [HT, Proposition V.8][HT]:
`(F u v - F u u) + (F u v - F v v) = ⟪v - u, C (v - u)⟫` for a symmetric `C`. -/
theorem two_mul_konnoForm_sub (hC : C.IsSymmetric) (u v : H) :
    2 * konnoForm p C u v - konnoForm p C u u - konnoForm p C v v = ⟪v - u, C (v - u)⟫_ℝ := by
  have h : ⟪v, C u⟫_ℝ = ⟪u, C v⟫_ℝ := by rw [← hC v u, real_inner_comm]
  simp only [konnoForm, map_sub, inner_sub_left, inner_sub_right, h]
  ring

/-- **[HT, Proposition V.8][HT]**: `F u v ≥ min (f u) (f v)` if `C` is symmetric and positive
semidefinite. -/
theorem min_le_konnoForm (hC : C.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪x, C x⟫_ℝ) (u v : H) :
    min (konnoForm p C u u) (konnoForm p C v v) ≤ konnoForm p C u v := by
  have h1 := two_mul_konnoForm_sub (p := p) hC u v
  have h2 := hpos (v - u)
  rcases le_total (konnoForm p C u u) (konnoForm p C v v) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- **[HT, Proposition V.8][HT]**, (50): the inequality is strict for `u ≠ v` if `C` is positive
definite. -/
theorem min_lt_konnoForm (hC : C.IsSymmetric) (hpos : ∀ x ≠ 0, 0 < ⟪x, C x⟫_ℝ) {u v : H}
    (huv : u ≠ v) : min (konnoForm p C u u) (konnoForm p C v v) < konnoForm p C u v := by
  have h1 := two_mul_konnoForm_sub (p := p) hC u v
  have h2 := hpos (v - u) (sub_ne_zero.2 huv.symm)
  rcases le_total (konnoForm p C u u) (konnoForm p C v v) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- **[HT, Proposition V.9][HT]**: for `f (τ e) = 2 π τ - c τ²` with `c > 0` and `α < 0`, the
largest `τ` with `f (τ e) ≥ α` is the larger root `(π + √(π² - c α)) / c` of `c τ² - 2 π τ + α = 0`
(here for every real `π`; [HT] has `π ≥ 0`). -/
theorem isGreatest_quadratic_root {π c α : ℝ} (hc : 0 < c) (hα : α < 0) :
    IsGreatest {τ : ℝ | α ≤ 2 * π * τ - c * τ ^ 2} ((π + √(π ^ 2 - c * α)) / c) ∧
      0 < (π + √(π ^ 2 - c * α)) / c := by
  have hd : 0 ≤ π ^ 2 - c * α := by nlinarith [sq_nonneg π]
  have hs := Real.sq_sqrt hd
  set s := √(π ^ 2 - c * α)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsπ : |π| < s := by
    refine abs_lt_of_sq_lt_sq ?_ hs0
    nlinarith
  refine ⟨⟨?_, fun τ hτ ↦ ?_⟩, div_pos (by linarith [neg_abs_le π]) hc⟩
  · have : 2 * π * ((π + s) / c) - c * ((π + s) / c) ^ 2 = α := by
      field_simp
      nlinarith
    exact this.ge
  · rw [le_div_iff₀ hc]
    by_contra! hlt
    have hτ' : α ≤ 2 * π * τ - c * τ ^ 2 := hτ
    nlinarith [mul_le_mul_of_nonneg_left hτ' hc.le]

/-- The largest `τ` with `f (τ e) ≥ α` for `f x = 2 ⟪p, x⟫ - ⟪x, C x⟫` ([HT, Proposition V.9][HT]),
the coefficient `θ` of the concavity cut in the direction `e`. -/
theorem isGreatest_konnoForm_smul {e : H} (he : 0 < ⟪e, C e⟫_ℝ) {α : ℝ} (hα : α < 0) :
    IsGreatest {τ : ℝ | α ≤ konnoForm p C (τ • e) (τ • e)}
      ((⟪p, e⟫_ℝ + √(⟪p, e⟫_ℝ ^ 2 - ⟪e, C e⟫_ℝ * α)) / ⟪e, C e⟫_ℝ) := by
  convert (isGreatest_quadratic_root (π := ⟪p, e⟫_ℝ) he hα).1 using 4 with τ
  rw [konnoForm_self, map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  ring

end Quadratic

/-! ### Cut and split: a finiteness criterion -/

section CutAndSplit

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {γ : ℝ}

/-- **Finiteness of cut and split** (Jacobsen; [HT, Proposition V.5][HT]) for a feasible point `xs`
better than the incumbent with positive coordinates. Along the cones of a Phase II of
[HT, Algorithm V.3][HT] that contain `xs`, let `p j` be the functional `e Q_j⁻¹` with value `1` at
the generators `z j i` (which satisfy `f (z j i) ≥ γ`), `w j` a maximizer of `p j` over `D ∩ K_j`,
and `s j • w j` (`s j ≥ 1`) its extension, at which the cone is split; let every `p j` be at most
`1` at the generators `θ i • e i` of the first cone. If the sequence of cones is infinite, then the
condition of [HT, Proposition V.5][HT] fails: some `p j` exceeds `1` at an earlier split point. In
[HT] `D` has interior points, so a feasible point better than the incumbent can be chosen with
positive coordinates. -/
theorem not_forall_dotProduct_smul_le_one (hf : ConcaveOn ℝ univ f) (hf0 : γ ≤ f 0) {θ : ι → ℝ}
    (hθ : ∀ i, 0 < θ i) {xs : ι → ℝ} (hpos : ∀ i, 0 < xs i) (hfx : f xs < γ)
    {z : ℕ → ι → ι → ℝ} {p w : ℕ → ι → ℝ} {s : ℕ → ℝ} (hz : ∀ j i, p j ⬝ᵥ z j i = 1)
    (hfz : ∀ j i, γ ≤ f (z j i)) (hcone : ∀ j, ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ xs = ∑ i, c i • z j i)
    (hw : IsBounded (range w)) (hmax : ∀ j, p j ⬝ᵥ xs ≤ p j ⬝ᵥ w j) (hs : ∀ j, 1 ≤ s j)
    (hbase : ∀ j i, p j i * θ i ≤ 1) : ¬ ∀ i j, i < j → p j ⬝ᵥ (s i • w i) ≤ 1 := by
  classical
  intro hprev
  -- the point where the ray through `xs` leaves `{f ≥ γ}` is bounded away from `xs`
  obtain ⟨η, hη, hηs⟩ : ∃ η > 0, ∀ j, 1 + η ≤ p j ⬝ᵥ xs := by
    have hc : Continuous fun t : ℝ ↦ f (t • xs) :=
      (continuousOn_univ.1 (hf.continuousOn isOpen_univ)).comp (by fun_prop)
    have hev : ∀ᶠ t : ℝ in 𝓝 1, f (t • xs) < γ :=
      hc.tendsto 1 |>.eventually (gt_mem_nhds (by simpa using hfx))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun j ↦ ?_⟩
    obtain ⟨c, hc0, hxs⟩ := hcone j
    have hL : p j ⬝ᵥ xs = ∑ i, c i := by
      rw [hxs, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, hz, smul_eq_mul, mul_one]
    have hge : ∀ L : ℝ, 0 < L → ∑ i, c i ≤ L → γ ≤ f (L⁻¹ • xs) := fun L hL0 hle ↦ by
      have hmem := Convex.add_sum_smul_mem (hf.convex_ge γ) (x₀ := 0) ⟨mem_univ _, hf0⟩
        (u := z j) (θ := fun _ ↦ 1) (t := fun i ↦ L⁻¹ * c i) (fun _ ↦ one_pos)
        (fun i ↦ ⟨mem_univ _, by simpa using hfz j i⟩)
        (fun i ↦ mul_nonneg (inv_nonneg.2 hL0.le) (hc0 i))
        (by simp only [div_one, ← Finset.mul_sum]; rw [inv_mul_le_iff₀ hL0, mul_one]; exact hle)
      have he : L⁻¹ • xs = 0 + ∑ i, (L⁻¹ * c i) • z j i := by
        rw [zero_add, hxs, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
      rw [he]
      exact hmem.2
    rw [hL]
    by_contra! hlt
    rcases le_or_gt (∑ i, c i) 1 with h1 | h1
    · exact (hge 1 one_pos h1).not_gt (by simpa using hfx)
    · refine (hge _ (one_pos.trans h1) le_rfl).not_gt (hball ?_)
      have hL1 : (∑ i, c i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have h2 : (∑ i, c i) * (∑ i, c i)⁻¹ = 1 := mul_inv_cancel₀ (one_pos.trans h1).ne'
      nlinarith [inv_pos.2 (one_pos.trans h1)]
  -- hence the functionals are bounded
  obtain ⟨B, hB⟩ : ∃ B : ι → ℝ, ∀ j i, |p j i| ≤ B i := by
    refine ⟨fun i ↦ max (1 / θ i) ((∑ k, xs k / θ k) / xs i), fun j i ↦ abs_le'.2 ⟨?_, ?_⟩⟩
    · exact ((le_div_iff₀ (hθ i)).2 (hbase j i)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (hpos i)]
      have h1 : 0 ≤ p j ⬝ᵥ xs := by linarith [hηs j]
      have hup : ∀ k, p j k * xs k ≤ xs k / θ k := fun k ↦ by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hθ k)).2 (hbase j k)) (hpos k).le
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
      have h2 : ∑ k ∈ Finset.univ.erase i, p j k * xs k ≤ ∑ k, xs k / θ k :=
        (Finset.sum_le_sum fun k _ ↦ hup k).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun k _ _ ↦ (div_pos (hpos k) (hθ k)).le)
      linarith
  -- so two maximizers are close, which contradicts the gap `η`
  obtain ⟨i, j, hij, hlt⟩ := exists_lt_mul_norm_sub_lt_one hw ((∑ i, B i) / η)
  have h1 : p j ⬝ᵥ w i ≤ 1 := by
    have h2 := hprev i j hij
    rw [dotProduct_smul, smul_eq_mul] at h2
    by_contra! h3
    nlinarith [hs i]
  have h2 : p j ⬝ᵥ (w j - w i) ≤ (∑ k, B k) * ‖w j - w i‖ := by
    rw [dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hB j k) (norm_le_pi_norm (w j - w i) k) (abs_nonneg _)
      ((abs_nonneg _).trans (hB j k))
  rw [dotProduct_sub] at h2
  rw [div_mul_eq_mul_div, div_lt_one hη] at hlt
  linarith [hηs j, hmax j]

end CutAndSplit

end ConvexAnalysis
