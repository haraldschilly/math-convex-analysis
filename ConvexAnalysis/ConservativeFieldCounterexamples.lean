/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.CirculationField

/-!
# Conservative fields without local boundedness: counterexamples

Conservative fields in the sense of [BoltePauwels2021, Definition 1][BoltePauwels2021]
(`ConvexAnalysis.IsCirculationConservative`) have a closed graph and nonempty compact values but
need not be locally bounded. [BoltePauwels2021, Remark 3 (d)][BoltePauwels2021] states that they
are, citing [BorweinMoorsWang2001, Lemma 3][BorweinMoorsWang2001], which is a lemma on upper
semicontinuous maps with compact values. This file gives the counterexample and two consequences:
the second sentence of [BoltePauwels2021, Remark 3 (e)][BoltePauwels2021] (the convex hull of a
conservative field is conservative) and [BoltePauwels2021, Theorem 9][BoltePauwels2021]
(convergence of mini-batch stochastic gradient descent) fail as stated. For locally bounded
fields, as in the library's `ConvexAnalysis.IsConservativeField`, the convex hull is conservative
(`ConvexAnalysis.IsConservativeField.isConservativeField_convexHull`). The conclusion of
Remark 3 (d), that potentials are locally Lipschitz, holds
(`ConvexAnalysis.IsCirculationPotential.locallyLipschitz`).

## Main definitions

* `ConvexAnalysis.sgdField` and `ConvexAnalysis.sgdPotential`: a field on `ℝ²` and its potential
  `f w = w₁ + w₂² / 2`; the field is the gradient `(1, w₂)` off the half-line
  `L = {(0, s) | s > 0}` and `{(1, s), (-1 / s, s)}` on `L`.
* `ConvexAnalysis.sgdStep`, `ConvexAnalysis.sgdDirection` and `ConvexAnalysis.sgdIterate`: step
  sizes, directions in `sgdField` and iterates of stochastic gradient descent for `sgdPotential`.

## Main statements

* `ConvexAnalysis.isCirculationConservative_spikeField` and
  `ConvexAnalysis.isCirculationPotential_spikeField`: the spike field `ConvexAnalysis.spikeField`
  (`{0, n + 1}` at `1 / (n + 1)`, `{0}` elsewhere) is conservative with potential `0`; it is not
  locally bounded (`ConvexAnalysis.not_locallyBounded_spikeField`), so
  `ConvexAnalysis.not_forall_locallyBounded_of_isCirculationConservative`: **Definition 1 does not
  imply local boundedness**, and `ConvexAnalysis.not_forall_locallyBounded_of_hasDerivAt_comp`:
  neither does the
  chain rule with closed graph and compact values.
* `ConvexAnalysis.not_isClosed_graph_convexHull_spikeField`: the convex hull of the spike field
  has no closed graph, so **Remark 3 (e), second sentence, fails**.
* `ConvexAnalysis.isCirculationConservative_sgdField` and
  `ConvexAnalysis.isCirculationPotential_sgdField` (via `ConvexAnalysis.isClosed_graph_sgdField` and
  the chain rule `ConvexAnalysis.ae_hasDerivAt_comp_sgdField`), which is not locally bounded
  (`ConvexAnalysis.not_locallyBounded_sgdField`),
  `ConvexAnalysis.zero_notMem_convexHull_sgdField` (no critical points) and
  `ConvexAnalysis.not_isClosed_graph_convexHull_sgdField`.
* `ConvexAnalysis.sgdIterate_succ` (the recursion), `ConvexAnalysis.tendsto_sgdStep_mul_log`,
  `ConvexAnalysis.not_summable_sgdStep`, `ConvexAnalysis.summable_sq_sgdStep`,
  `ConvexAnalysis.isBounded_range_sgdIterate` and `ConvexAnalysis.mapClusterPt_sgdIterate_iff`
  (the cluster points are `[0, 1] × {0}`).
* `ConvexAnalysis.not_theorem9`: **Theorem 9 fails as stated**: its hypotheses hold, there is a
  cluster point that is not critical, and the potential is not constant on the cluster points.

## Implementation notes

The plane is `EuclideanSpace ℝ (Fin 2)`, with coordinates `w 0`, `w 1` (`w₁`, `w₂` above). In the
setting of [BoltePauwels2021, Section 6.1][BoltePauwels2021] the example has `n = 1`,
`J = f₁ = sgdPotential`, `D₁ = sgdField`, the only mini-batch `{1}`, and
`D_J = conv D₁`, so `crit J = {w | 0 ∈ conv (sgdField w)}`; the iteration is deterministic, so the
event `B` of bounded iterates has probability one. The iterates are given in closed form and
satisfy the recursion. Cycle `m` makes `N m = (m + 2)²` steps with step size `1 / N m` in the
direction `(1, w₂)` from `(1, s m)` to `(0, σ m) ∈ L`, with `σ m = s m (1 - 1 / N m) ^ N m`, and one
step with step size `σ m` in the direction `(-1 / σ m, σ m)` to `(1, σ m (1 - σ m))`; the numbers
`s m` and `σ m` are computed in advance (`ConvexAnalysis.sgdStart`, `ConvexAnalysis.sgdLast`), so
the step sizes are deterministic. Theorem 9 does not state `∑ α k = ∞`, which the stochastic
approximation framework applied in its proof needs; the example satisfies it, and also
`∑ α k² < ∞`.

Not formalized: the example is semialgebraic, as Theorem 9 requires definability in an o-minimal
structure; Mathlib has no o-minimal structures, and the semialgebraic description of the graph is
on paper only. The probabilistic setting of Theorem 9 is not formalized either; with one function
it is not needed.

## References

The numbers of results of [BoltePauwels2021] are those of the journal version.

* [J. Bolte, E. Pauwels, *Conservative set valued fields, automatic differentiation, stochastic
  gradient methods and deep learning*][BoltePauwels2021], Math. Program. 188 (2021),
  Definitions 1, 2, Remark 3, Section 6.1, Theorem 9.
* [J. M. Borwein, W. B. Moors, X. Wang, *Generalized subdifferentials: a Baire categorical
  approach*][BorweinMoorsWang2001], Trans. Amer. Math. Soc. 353 (2001), Lemma 3.

## Tags

conservative field, local boundedness, counterexample, convex hull, stochastic gradient descent,
mini-batch, cluster point
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### The spike field -/

section Spike

private theorem isCirculationConservative_and_isCirculationPotential_spikeField :
    IsCirculationConservative spikeField ∧ IsCirculationPotential spikeField fun _ ↦ 0 :=
  isCirculationConservative_of_hasDerivAt_comp (fun _ ↦ ⟨0, mem_insert_self _ _⟩)
    isCompact_spikeField isClosed_graph_spikeField (LipschitzWith.const (0 : ℝ)).locallyLipschitz
    fun _ hγ ↦ ae_hasDerivAt_comp_spikeField hγ

/-- **The spike field is conservative in the sense of circulations**
[BoltePauwels2021, Definition 1][BoltePauwels2021]. -/
theorem isCirculationConservative_spikeField : IsCirculationConservative spikeField :=
  isCirculationConservative_and_isCirculationPotential_spikeField.1

/-- The zero function is a potential of the spike field
[BoltePauwels2021, Definition 2][BoltePauwels2021]. -/
theorem isCirculationPotential_spikeField : IsCirculationPotential spikeField fun _ ↦ 0 :=
  isCirculationConservative_and_isCirculationPotential_spikeField.2

/-- **Conservative fields in the sense of [BoltePauwels2021, Definition 1][BoltePauwels2021] need
not be locally bounded** (a counterexample to [BoltePauwels2021, Remark 3 (d)][BoltePauwels2021]):
the spike field is not locally bounded at `0`. -/
theorem not_forall_locallyBounded_of_isCirculationConservative :
    ¬∀ D : ℝ → Set ℝ, IsCirculationConservative D →
      ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, D y) :=
  fun h ↦ not_locallyBounded_spikeField (h spikeField isCirculationConservative_spikeField 0)

/-- **The chain rule does not imply local boundedness**: closed graph, nonempty compact values and
the chain rule along absolutely continuous curves for a locally Lipschitz `f` do not imply that
`D` is locally bounded. -/
theorem not_forall_locallyBounded_of_hasDerivAt_comp : ¬∀ (f : ℝ → ℝ) (D : ℝ → Set ℝ),
    LocallyLipschitz f → (∀ x, (D x).Nonempty) → (∀ x, IsCompact (D x)) →
    IsClosed {p : ℝ × ℝ | p.2 ∈ D p.1} →
    (∀ γ : ℝ → ℝ, AbsolutelyContinuousOnInterval γ 0 1 → ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ v ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪v, deriv γ t⟫_ℝ t) →
    ∀ x, ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ y ∈ U, D y) :=
  fun h ↦ not_locallyBounded_spikeField
    (h (fun _ ↦ 0) spikeField (LipschitzWith.const (0 : ℝ)).locallyLipschitz
      (fun _ ↦ ⟨0, Set.mem_insert_self _ _⟩) isCompact_spikeField isClosed_graph_spikeField
      (fun _ hγ ↦ ae_hasDerivAt_comp_spikeField hγ) 0)

/-- **The convex hull of the spike field has no closed graph**, so it is not conservative in the
sense of [BoltePauwels2021, Definition 1][BoltePauwels2021], a counterexample to [BoltePauwels2021,
Remark 3 (e)][BoltePauwels2021], second sentence: `1 ∈ [0, n + 1] = conv (D (1 / (n + 1)))` and
`1 / (n + 1) → 0`, but `conv (D 0) = {0}`. -/
theorem not_isClosed_graph_convexHull_spikeField :
    ¬IsClosed {p : ℝ × ℝ | p.2 ∈ convexHull ℝ (spikeField p.1)} := by
  intro hcl
  have hmem : ∀ n : ℕ, (1 / ((n : ℝ) + 1), (1 : ℝ)) ∈
      {p : ℝ × ℝ | p.2 ∈ convexHull ℝ (spikeField p.1)} := by
    intro n
    have hseg : segment ℝ (0 : ℝ) ((n : ℝ) + 1) ⊆ convexHull ℝ (spikeField (1 / ((n : ℝ) + 1))) :=
      segment_subset_convexHull (mem_insert_self _ _) (mem_insert_of_mem _ ⟨n, rfl, rfl⟩)
    apply hseg
    rw [segment_eq_Icc (by positivity)]
    exact ⟨zero_le_one, by simp⟩
  have ht : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1), (1 : ℝ))) atTop (𝓝 (0, 1)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  have h0 := hcl.mem_of_tendsto ht (Eventually.of_forall hmem)
  simp only [mem_ofPred_eq, spikeField_zero, convexHull_singleton, mem_singleton_iff] at h0
  exact one_ne_zero h0

end Spike

/-! ### A field in the plane: Theorem 9 of Bolte and Pauwels -/

section Plane

/-- The plane `ℝ²` as a Euclidean space. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A point of `ℝ²` is determined by its coordinates. -/
private theorem eq_toLp_iff {v : ℝ²} {a b : ℝ} : v = !₂[a, b] ↔ v 0 = a ∧ v 1 = b := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- The inner product on `ℝ²` in coordinates. -/
private theorem inner_eq_two (v w : ℝ²) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Convergence in `ℝ²` from convergence of the coordinates. -/
private theorem tendsto_of_tendsto_apply_two {α : Type*} {l : Filter α} {u : α → ℝ²} {x : ℝ²}
    (h0 : Tendsto (fun m ↦ u m 0) l (𝓝 (x 0))) (h1 : Tendsto (fun m ↦ u m 1) l (𝓝 (x 1))) :
    Tendsto u l (𝓝 x) := by
  have : Tendsto (fun m ↦ WithLp.ofLp (u m)) l (𝓝 (WithLp.ofLp x)) :=
    tendsto_pi_nhds.2 fun i ↦ by fin_cases i; exacts [h0, h1]
  simpa [Function.comp_def] using ((PiLp.continuous_toLp 2 _).tendsto _).comp this

/-- The coordinates of `ℝ²` are continuous. -/
private theorem continuous_apply_two (i : Fin 2) : Continuous fun v : ℝ² ↦ v i :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

/-- The sets `{v | v i = c}` are convex. -/
private theorem convex_setOf_apply_eq (i : Fin 2) (c : ℝ) : Convex ℝ {v : ℝ² | v i = c} := by
  intro x hx y hy a b _ _ hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy, ← add_mul, hab, one_mul]

/-- The potential `f (w) = w₁ + w₂² / 2` of the counterexample to
[BoltePauwels2021, Theorem 9][BoltePauwels2021] (coordinates numbered `0` and `1` in Lean). -/
noncomputable def sgdPotential (w : ℝ²) : ℝ := w 0 + w 1 ^ 2 / 2

/-- **The field of the counterexample to [BoltePauwels2021, Theorem 9][BoltePauwels2021]**: the
gradient `{(1, w₂)}` of `sgdPotential` off the half-line `L = {(0, s) | s > 0}`, and
`{(1, s), (-1 / s, s)}` at `(0, s) ∈ L`. It is semialgebraic, which is not formalized here. -/
noncomputable def sgdField (w : ℝ²) : Set ℝ² :=
  if w 0 = 0 ∧ 0 < w 1 then {!₂[1, w 1], !₂[-1 / w 1, w 1]} else {!₂[1, w 1]}

/-- Membership in `sgdField` in coordinates. -/
theorem mem_sgdField_iff {w v : ℝ²} : v ∈ sgdField w ↔
    (v 0 = 1 ∧ v 1 = w 1) ∨ (w 0 = 0 ∧ 0 ≤ w 1 ∧ v 0 * w 1 = -1 ∧ v 1 = w 1) := by
  unfold sgdField
  split_ifs with h
  · rw [mem_insert_iff, mem_singleton_iff, eq_toLp_iff, eq_toLp_iff]
    have hw : w 1 ≠ 0 := h.2.ne'
    constructor
    · rintro (h' | ⟨h1, h2⟩)
      · exact Or.inl h'
      · refine Or.inr ⟨h.1, h.2.le, ?_, h2⟩
        rw [h1]
        field_simp
    · rintro (h' | ⟨-, -, h1, h2⟩)
      · exact Or.inl h'
      · refine Or.inr ⟨?_, h2⟩
        field_simp
        linarith
  · rw [mem_singleton_iff, eq_toLp_iff]
    refine ⟨Or.inl, fun h' ↦ h'.elim id fun ⟨h0, h1, h2, _⟩ ↦ ?_⟩
    refine absurd ⟨h0, lt_of_le_of_ne h1 fun he ↦ ?_⟩ h
    rw [← he, mul_zero] at h2
    norm_num at h2

/-- The values of `sgdField` are nonempty. -/
theorem nonempty_sgdField (w : ℝ²) : (sgdField w).Nonempty :=
  ⟨!₂[1, w 1], mem_sgdField_iff.2 (Or.inl (by simp))⟩

/-- The values of `sgdField` are finite, hence compact. -/
theorem isCompact_sgdField (w : ℝ²) : IsCompact (sgdField w) := by
  unfold sgdField
  split_ifs
  · exact isCompact_singleton.insert _
  · exact isCompact_singleton

/-- **`sgdField` has a closed graph**: the points of the graph over `L` that escape do not
accumulate, since `-1 / s → -∞` as `s → 0`. -/
theorem isClosed_graph_sgdField : IsClosed {p : ℝ² × ℝ² | p.2 ∈ sgdField p.1} := by
  have e : {p : ℝ² × ℝ² | p.2 ∈ sgdField p.1} =
      {p | p.2 0 = 1 ∧ p.2 1 = p.1 1} ∪
        {p | p.1 0 = 0 ∧ 0 ≤ p.1 1 ∧ p.2 0 * p.1 1 = -1 ∧ p.2 1 = p.1 1} := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_sgdField_iff]
  rw [e]
  have c₁ : ∀ i : Fin 2, Continuous fun p : ℝ² × ℝ² ↦ p.1 i := fun i ↦
    (continuous_apply_two i).comp continuous_fst
  have c₂ : ∀ i : Fin 2, Continuous fun p : ℝ² × ℝ² ↦ p.2 i := fun i ↦
    (continuous_apply_two i).comp continuous_snd
  exact ((isClosed_eq (c₂ 0) continuous_const).inter (isClosed_eq (c₂ 1) (c₁ 1))).union
    ((isClosed_eq (c₁ 0) continuous_const).inter ((isClosed_le continuous_const (c₁ 1)).inter
      ((isClosed_eq ((c₂ 0).mul (c₁ 1)) continuous_const).inter (isClosed_eq (c₂ 1) (c₁ 1)))))

/-- The potential is `C¹`, so locally Lipschitz. -/
theorem contDiff_sgdPotential : ContDiff ℝ 1 sgdPotential := by
  have e : sgdPotential = fun w ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) w +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w ^ 2 / 2 := by
    ext w
    simp [sgdPotential]
  rw [e]
  fun_prop

/-- **The chain rule for `sgdField` and `sgdPotential`**: off `L` the field is the gradient, and a
curve spends almost all of its time on `L ⊆ {w₁ = 0}` with `γ₁' = 0`
(`ConvexAnalysis.ae_eq_zero_of_hasFDerivAt_of_mem`), where both values give `⟪v, γ'⟫ = s γ₂'`. -/
theorem ae_hasDerivAt_comp_sgdField {γ : ℝ → ℝ²} (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → ∀ v ∈ sgdField (γ t),
      HasDerivAt (sgdPotential ∘ γ) ⟪v, deriv γ t⟫_ℝ t := by
  filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt hγ,
    ae_eq_zero_of_hasFDerivAt_of_mem volume
    (g := fun t ↦ γ t 0) (countable_singleton (0 : ℝ))] with t hd h0 hmem v hv
  rw [uIcc_of_le zero_le_one] at hd
  have hγt := hd hmem
  have hc : ∀ i, HasDerivAt (fun s ↦ γ s i) (deriv γ t i) t := fun i ↦ by
    exact (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγt
  have hf : HasDerivAt (sgdPotential ∘ γ) (deriv γ t 0 + γ t 1 * deriv γ t 1) t := by
    have h2 : HasDerivAt (fun s ↦ γ s 1 ^ 2 / 2) (γ t 1 * deriv γ t 1) t := by
      convert ((hc 1).pow 2).div_const 2 using 1
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      push_cast
      ring
    exact (hc 0).add h2
  rw [inner_eq_two]
  convert hf using 1
  rcases mem_sgdField_iff.1 hv with ⟨h1, h2⟩ | ⟨hw0, -, h1, h2⟩
  · rw [h1, h2]
    ring
  · have hz : deriv γ t 0 = 0 := by
      have := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
        (h0 (mem_singleton_iff.2 hw0) _ (hc 0).hasFDerivAt)
      simpa using this
    rw [hz, h2]
    ring

private theorem isCirculationConservative_and_isCirculationPotential_sgdField :
    IsCirculationConservative sgdField ∧ IsCirculationPotential sgdField sgdPotential :=
  isCirculationConservative_of_hasDerivAt_comp nonempty_sgdField isCompact_sgdField
    isClosed_graph_sgdField (contDiff_sgdPotential.locallyLipschitz)
    fun _ hγ ↦ ae_hasDerivAt_comp_sgdField hγ

/-- **`sgdField` is conservative in the sense of circulations**
[BoltePauwels2021, Definition 1][BoltePauwels2021]. It is not locally bounded at the origin
(`ConvexAnalysis.not_locallyBounded_sgdField`). -/
theorem isCirculationConservative_sgdField : IsCirculationConservative sgdField :=
  isCirculationConservative_and_isCirculationPotential_sgdField.1

/-- `sgdPotential` is a potential of `sgdField` [BoltePauwels2021, Definition 2][BoltePauwels2021].
-/
theorem isCirculationPotential_sgdField : IsCirculationPotential sgdField sgdPotential :=
  isCirculationConservative_and_isCirculationPotential_sgdField.2

/-- **`sgdField` is not locally bounded at the origin**: `(-1 / s, s) ∈ sgdField (0, s)` for
`s > 0`. -/
theorem not_locallyBounded_sgdField :
    ¬∃ U ∈ 𝓝 (0 : ℝ²), Bornology.IsBounded (⋃ y ∈ U, sgdField y) := by
  rintro ⟨U, hU, hB⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hB
  have ht : Tendsto (fun n : ℕ ↦ (!₂[0, 1 / ((n : ℝ) + 1)] : ℝ²)) atTop (𝓝 0) :=
    tendsto_of_tendsto_apply_two (by simp)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 : ∀ᶠ n : ℕ in atTop, (!₂[0, 1 / ((n : ℝ) + 1)] : ℝ²) ∈ U := ht hU
  have h2 : ∀ᶠ n : ℕ in atTop, C < (n : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_gt_atTop C
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hv : (!₂[-((n : ℝ) + 1), 1 / ((n : ℝ) + 1)] : ℝ²) ∈ sgdField !₂[0, 1 / ((n : ℝ) + 1)] :=
    mem_sgdField_iff.2 (Or.inr ⟨by simp, by simpa using hpos.le, by simp; field_simp; ring,
      by simp⟩)
  have hle := hC _ (mem_iUnion₂.2 ⟨_, hn1, hv⟩)
  have h0 := PiLp.norm_apply_le (!₂[-((n : ℝ) + 1), 1 / ((n : ℝ) + 1)] : ℝ²) 0
  simp only [Matrix.cons_val_zero, Real.norm_eq_abs] at h0
  rw [abs_neg, abs_of_pos (by positivity)] at h0
  linarith

/-- **No critical points**: `0 ∉ conv (sgdField w)` for every `w`. Off `L` the field is
`{(1, w₂)}`; on `L` every element has second coordinate `s > 0`. -/
theorem zero_notMem_convexHull_sgdField (w : ℝ²) : (0 : ℝ²) ∉ convexHull ℝ (sgdField w) := by
  intro h
  by_cases hw : w 1 = 0
  · have hsub : sgdField w ⊆ {v : ℝ² | v 0 = 1} := fun v hv ↦ by
      rcases mem_sgdField_iff.1 hv with ⟨h1, -⟩ | ⟨-, -, h1, -⟩
      · exact h1
      · rw [hw, mul_zero] at h1
        norm_num at h1
    have := convexHull_min hsub (convex_setOf_apply_eq 0 1) h
    simp at this
  · have hsub : sgdField w ⊆ {v : ℝ² | v 1 = w 1} := fun v hv ↦ by
      rcases mem_sgdField_iff.1 hv with ⟨-, h2⟩ | ⟨-, -, -, h2⟩ <;> exact h2
    have := convexHull_min hsub (convex_setOf_apply_eq 1 (w 1)) h
    exact hw (by simpa using this.symm)

/-- **The convex hull of `sgdField` has no closed graph**: `(0, s) ∈ conv (sgdField (0, s))` for
`s > 0`, but `0 ∉ conv (sgdField 0)`. -/
theorem not_isClosed_graph_convexHull_sgdField :
    ¬IsClosed {p : ℝ² × ℝ² | p.2 ∈ convexHull ℝ (sgdField p.1)} := by
  intro hcl
  have hmem : ∀ s : ℝ, 0 < s →
      ((!₂[0, s] : ℝ²), (!₂[0, s] : ℝ²)) ∈ {p : ℝ² × ℝ² | p.2 ∈ convexHull ℝ (sgdField p.1)} := by
    intro s hs
    have hA : (!₂[1, s] : ℝ²) ∈ sgdField !₂[0, s] := mem_sgdField_iff.2 (Or.inl (by simp))
    have hB : (!₂[-1 / s, s] : ℝ²) ∈ sgdField !₂[0, s] :=
      mem_sgdField_iff.2 (Or.inr ⟨by simp, by simpa using hs.le, by simp [hs.ne'], by simp⟩)
    refine segment_subset_convexHull hA hB ⟨1 / (1 + s), s / (1 + s), by positivity,
      by positivity, by field_simp, ?_⟩
    dsimp only
    rw [eq_toLp_iff]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor
    · simp only [one_div, Fin.isValue, Matrix.cons_val_zero, mul_one]
      field_simp
      ring
    · simp only [one_div, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
  have ht : Tendsto (fun n : ℕ ↦ ((!₂[0, 1 / ((n : ℝ) + 1)] : ℝ²), (!₂[0, 1 / ((n : ℝ) + 1)] : ℝ²)))
      atTop (𝓝 (0, 0)) := by
    have h : Tendsto (fun n : ℕ ↦ (!₂[0, 1 / ((n : ℝ) + 1)] : ℝ²)) atTop (𝓝 0) :=
      tendsto_of_tendsto_apply_two
        (by simp) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h.prodMk_nhds h
  have h0 := hcl.mem_of_tendsto ht (Eventually.of_forall fun n ↦ hmem _ (by positivity))
  exact zero_notMem_convexHull_sgdField 0 h0

/-! ### The iteration of the counterexample to Theorem 9 -/

/-- The number `N m = (m + 2)²` of steps with step size `1 / N m` in cycle `m`. -/
def sgdLength (m : ℕ) : ℕ := (m + 2) ^ 2

/-- One step of the position counter: `(m, j)` is the `j`-th iterate of cycle `m`, `j ≤ N m`. -/
def sgdPosStep (q : ℕ × ℕ) : ℕ × ℕ :=
  if q.2 < sgdLength q.1 then (q.1, q.2 + 1) else (q.1 + 1, 0)

/-- The position `(m, j)` (cycle and index in the cycle) of the `k`-th iterate. -/
def sgdPos (k : ℕ) : ℕ × ℕ := sgdPosStep^[k] (0, 0)

/-- The factor `(1 - 1 / N m) ^ N m` by which the second coordinate shrinks in cycle `m`. -/
noncomputable def sgdShrink (m : ℕ) : ℝ := (1 - 1 / (sgdLength m : ℝ)) ^ sgdLength m

/-- The second coordinate `s m` of the first iterate `(1, s m)` of cycle `m`: `s 0 = 1 / 2`,
`s (m + 1) = σ m (1 - σ m)` with `σ m = s m (1 - 1 / N m) ^ N m`. -/
noncomputable def sgdStart : ℕ → ℝ
  | 0 => 1 / 2
  | m + 1 => sgdStart m * sgdShrink m * (1 - sgdStart m * sgdShrink m)

/-- The second coordinate `σ m` of the last iterate `(0, σ m)` of cycle `m`, which lies on `L`; it
is also the step size of the last step of the cycle. -/
noncomputable def sgdLast (m : ℕ) : ℝ := sgdStart m * sgdShrink m

/-- **The step sizes**: `1 / N m` for the `N m` gradient steps of cycle `m`, then `σ m` for the
step from `L`. They are deterministic, positive, `o(1 / log k)`, not summable and square
summable. -/
noncomputable def sgdStep (k : ℕ) : ℝ :=
  if (sgdPos k).2 < sgdLength (sgdPos k).1 then 1 / sgdLength (sgdPos k).1
  else sgdLast (sgdPos k).1

/-- **The directions**: the selection `(1, w₂)` of `sgdField` off `L` and `(-1 / s, s)` at
`(0, s) ∈ L`. -/
noncomputable def sgdDirection (w : ℝ²) : ℝ² :=
  if w 0 = 0 ∧ 0 < w 1 then !₂[-1 / w 1, w 1] else !₂[1, w 1]

/-- **The iterates in closed form**: the `j`-th iterate of cycle `m` is
`(1 - j / N m, s m (1 - 1 / N m) ^ j)`. They satisfy the recursion `w (k + 1) = w k - α k d k`
with `d k = sgdDirection (w k) ∈ sgdField (w k)` (`ConvexAnalysis.sgdIterate_succ`). -/
noncomputable def sgdIterate (k : ℕ) : ℝ² :=
  !₂[1 - (sgdPos k).2 / sgdLength (sgdPos k).1,
    sgdStart (sgdPos k).1 * (1 - 1 / (sgdLength (sgdPos k).1 : ℝ)) ^ (sgdPos k).2]

/-- A point of `ℝ²` is determined by its coordinates. -/
private theorem ext_two {v w : ℝ²} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  exacts [h0, h1]

/-- The direction lies in the field. -/
theorem sgdDirection_mem_sgdField (w : ℝ²) : sgdDirection w ∈ sgdField w := by
  unfold sgdDirection sgdField
  split_ifs <;> simp

private theorem sgdPos_zero : sgdPos 0 = (0, 0) := rfl

private theorem sgdPos_succ (k : ℕ) : sgdPos (k + 1) = sgdPosStep (sgdPos k) :=
  Function.iterate_succ_apply' _ _ _

private theorem four_le_sgdLength (m : ℕ) : 4 ≤ sgdLength m :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2

private theorem sgdLength_cast (m : ℕ) : (sgdLength m : ℝ) = ((m : ℝ) + 2) ^ 2 := by
  simp [sgdLength]

private theorem one_le_sgdLength_cast (m : ℕ) : (1 : ℝ) ≤ sgdLength m := by
  exact_mod_cast (show 1 ≤ sgdLength m by have := four_le_sgdLength m; omega)

private theorem sgdPos_snd_le (k : ℕ) : (sgdPos k).2 ≤ sgdLength (sgdPos k).1 := by
  induction k with
  | zero => simp [sgdPos_zero]
  | succ k ih =>
    rw [sgdPos_succ]
    unfold sgdPosStep
    split_ifs with h
    · exact h
    · exact Nat.zero_le _

private theorem sgdPos_fst_le (k : ℕ) : (sgdPos k).1 ≤ k := by
  induction k with
  | zero => simp [sgdPos_zero]
  | succ k ih =>
    rw [sgdPos_succ]
    unfold sgdPosStep
    split_ifs <;> simp <;> omega

private theorem monotone_sgdPos_fst : Monotone fun k ↦ (sgdPos k).1 :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [sgdPos_succ]
    unfold sgdPosStep
    split_ifs <;> simp

private theorem sgdPos_add {k m j : ℕ} (hk : sgdPos k = (m, j)) {i : ℕ} (hi : j + i ≤ sgdLength m) :
    sgdPos (k + i) = (m, j + i) := by
  induction i with
  | zero => simpa using hk
  | succ i ih =>
    rw [← add_assoc, sgdPos_succ, ih (by omega)]
    simp [sgdPosStep, show j + i < sgdLength m by omega, add_assoc]

private theorem exists_sgdPos_eq (m : ℕ) : ∃ k, sgdPos k = (m, 0) := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + sgdLength m + 1, ?_⟩
    rw [sgdPos_succ, sgdPos_add hk (by simp)]
    simp [sgdPosStep]

private theorem tendsto_sgdPos_fst : Tendsto (fun k ↦ (sgdPos k).1) atTop atTop :=
  monotone_sgdPos_fst.tendsto_atTop_atTop fun m ↦
    let ⟨k, hk⟩ := exists_sgdPos_eq m
    ⟨k, by simp [hk]⟩

/-! #### The numbers `s m` and `σ m` -/

private theorem sgdShrink_pos (m : ℕ) : 0 < sgdShrink m := by
  have := one_le_sgdLength_cast m
  have h4 : (4 : ℝ) ≤ sgdLength m := by exact_mod_cast four_le_sgdLength m
  unfold sgdShrink
  refine pow_pos (sub_pos.2 ?_) _
  rw [div_lt_one (by linarith)]
  linarith

private theorem sgdShrink_le (m : ℕ) : sgdShrink m ≤ Real.exp (-1) := by
  have hN := one_le_sgdLength_cast m
  have h1 : 1 - 1 / (sgdLength m : ℝ) ≤ Real.exp (-(1 / (sgdLength m : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (sgdLength m : ℝ)))
    linarith
  have h0 : 0 ≤ 1 - 1 / (sgdLength m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hN
  calc sgdShrink m ≤ Real.exp (-(1 / (sgdLength m : ℝ))) ^ sgdLength m :=
        pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-1) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        field_simp

/-- `0 < s m ≤ e⁻ᵐ / 2`. -/
theorem sgdStart_pos_le (m : ℕ) : 0 < sgdStart m ∧ sgdStart m ≤ 1 / 2 * Real.exp (-m) := by
  induction m with
  | zero => norm_num [sgdStart]
  | succ m ih =>
    obtain ⟨h0, h1⟩ := ih
    have hs := sgdShrink_pos m
    have hs1 := sgdShrink_le m
    have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have hσ0 : 0 < sgdStart m * sgdShrink m := mul_pos h0 hs
    have hσ1 : sgdStart m * sgdShrink m ≤ sgdStart m * Real.exp (-1) :=
      mul_le_mul_of_nonneg_left hs1 h0.le
    have hm : Real.exp (-m) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have hσ2 : sgdStart m * sgdShrink m < 1 := by nlinarith
    refine ⟨mul_pos hσ0 (by linarith), ?_⟩
    calc sgdStart (m + 1) = sgdStart m * sgdShrink m * (1 - sgdStart m * sgdShrink m) := rfl
      _ ≤ sgdStart m * sgdShrink m := mul_le_of_le_one_right hσ0.le (by linarith)
      _ ≤ 1 / 2 * Real.exp (-m) * Real.exp (-1) := by
          nlinarith [Real.exp_pos (-1)]
      _ = 1 / 2 * Real.exp (-((m + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
          push_cast
          ring_nf

/-- `σ m > 0`, so `(0, σ m)` lies on `L`. -/
theorem sgdLast_pos (m : ℕ) : 0 < sgdLast m :=
  mul_pos (sgdStart_pos_le m).1 (sgdShrink_pos m)

/-- `σ m ≤ 1 / N m`, from `σ m ≤ e^{-(m+1)} / 2` and `(m + 2)² ≤ 2 e^{m+1}`. -/
theorem sgdLast_le_one_div (m : ℕ) : sgdLast m ≤ 1 / sgdLength m := by
  obtain ⟨h0, h1⟩ := sgdStart_pos_le m
  have hσ : sgdLast m ≤ 1 / 2 * Real.exp (-m) * Real.exp (-1) :=
    (mul_le_mul_of_nonneg_left (sgdShrink_le m) h0.le).trans
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  have he : 1 / 2 * Real.exp (-m) * Real.exp (-1) = 1 / (2 * Real.exp ((m : ℝ) + 1)) := by
    rw [mul_assoc, ← Real.exp_add, show -(m : ℝ) + -1 = -((m : ℝ) + 1) by ring, Real.exp_neg]
    field_simp
  have hq := Real.quadratic_le_exp_of_nonneg (x := (m : ℝ) + 1) (by positivity)
  rw [he] at hσ
  refine hσ.trans (one_div_le_one_div_of_le (by linarith [one_le_sgdLength_cast m]) ?_)
  rw [sgdLength_cast]
  nlinarith

private theorem sgdStart_succ (m : ℕ) : sgdStart (m + 1) = sgdLast m * (1 - sgdLast m) := rfl

/-! #### The recursion -/

/-- The first coordinate of the iterates. -/
theorem sgdIterate_apply_zero (k : ℕ) :
    sgdIterate k 0 = 1 - (sgdPos k).2 / sgdLength (sgdPos k).1 := by
  simp [sgdIterate]

/-- The second coordinate of the iterates. -/
theorem sgdIterate_apply_one (k : ℕ) :
    sgdIterate k 1 =
      sgdStart (sgdPos k).1 * (1 - 1 / (sgdLength (sgdPos k).1 : ℝ)) ^ (sgdPos k).2 := by
  simp [sgdIterate]

/-- The starting point `w 0 = (1, 1/2)`. -/
theorem sgdIterate_zero : sgdIterate 0 = !₂[1, 1 / 2] := by
  rw [eq_toLp_iff, sgdIterate_apply_zero, sgdIterate_apply_one, sgdPos_zero]
  norm_num [sgdStart]

/-- **The iterates satisfy the recursion** `w (k + 1) = w k - α k d k` of mini-batch SGD
[BoltePauwels2021, Section 6.1][BoltePauwels2021] with the one function `f₁ = sgdPotential`, the
field `D₁ = sgdField`, the batch `{1}`, the step `α k = sgdStep k` and the direction
`d k = sgdDirection (w k) ∈ sgdField (w k)`. -/
theorem sgdIterate_succ (k : ℕ) :
    sgdIterate (k + 1) = sgdIterate k - sgdStep k • sgdDirection (sgdIterate k) := by
  rcases hk : sgdPos k with ⟨m, j⟩
  have hj : j ≤ sgdLength m := by simpa [hk] using sgdPos_snd_le k
  have hN := one_le_sgdLength_cast m
  have hN0 : (sgdLength m : ℝ) ≠ 0 := by linarith
  by_cases hc : j < sgdLength m
  · have h1 : sgdPos (k + 1) = (m, j + 1) := by simp [sgdPos_succ, hk, sgdPosStep, hc]
    have hw0 : sgdIterate k 0 ≠ 0 := by
      rw [sgdIterate_apply_zero, hk]
      intro h
      have h' : (j : ℝ) / sgdLength m = 1 := by simp only at h; linarith
      rw [div_eq_one_iff_eq hN0] at h'
      exact hc.ne (by exact_mod_cast h')
    have hdir : sgdDirection (sgdIterate k) = !₂[1, sgdIterate k 1] := by
      simp [sgdDirection, hw0]
    have hstep : sgdStep k = 1 / sgdLength m := by simp [sgdStep, hk, hc]
    rw [hdir, hstep]
    refine ext_two ?_ ?_
    · simp only [sgdIterate_apply_zero, h1, hk, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [Nat.cast_add, Nat.cast_one, one_div, Fin.isValue, Matrix.cons_val_zero, mul_one]
      field_simp
      ring
    · simp only [sgdIterate_apply_one, h1, hk, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [one_div, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  · have hjN : j = sgdLength m := le_antisymm hj (not_lt.1 hc)
    have h1 : sgdPos (k + 1) = (m + 1, 0) := by simp [sgdPos_succ, hk, sgdPosStep, hc]
    have hw0 : sgdIterate k 0 = 0 := by
      rw [sgdIterate_apply_zero, hk]
      simp [hjN, hN0]
    have hw1 : sgdIterate k 1 = sgdLast m := by
      rw [sgdIterate_apply_one, hk]
      simp [hjN, sgdLast, sgdShrink]
    have hdir : sgdDirection (sgdIterate k) = !₂[-1 / sgdLast m, sgdLast m] := by
      simp [sgdDirection, hw0, hw1, sgdLast_pos m]
    have hstep : sgdStep k = sgdLast m := by simp [sgdStep, hk, hc]
    have hσ := (sgdLast_pos m).ne'
    rw [hdir, hstep]
    refine ext_two ?_ ?_
    · simp only [sgdIterate_apply_zero, h1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw0]
      simp only [CharP.cast_eq_zero, zero_div, sub_zero, Fin.isValue, Matrix.cons_val_zero,
        zero_sub]
      field_simp
    · simp only [sgdIterate_apply_one, h1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw1,
        sgdStart_succ]
      simp only [one_div, pow_zero, mul_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring

/-! #### The step sizes -/

/-- The step sizes are positive. -/
theorem sgdStep_pos (k : ℕ) : 0 < sgdStep k := by
  unfold sgdStep
  split_ifs
  · exact one_div_pos.2 (by linarith [one_le_sgdLength_cast (sgdPos k).1])
  · exact sgdLast_pos _

/-- In cycle `m` the step sizes are at most `1 / N m = 1 / (m + 2)²`. -/
theorem sgdStep_le (k : ℕ) : sgdStep k ≤ 1 / sgdLength (sgdPos k).1 := by
  unfold sgdStep
  split_ifs
  · exact le_rfl
  · exact sgdLast_le_one_div _

/-- The partial sums of the step sizes grow at least like the number of cycles. -/
private theorem le_sum_sgdStep (k : ℕ) :
    ((sgdPos k).1 : ℝ) + (sgdPos k).2 / sgdLength (sgdPos k).1 ≤
      ∑ l ∈ Finset.range k, sgdStep l := by
  induction k with
  | zero => simp [sgdPos_zero]
  | succ k ih =>
    rcases hk : sgdPos k with ⟨m, j⟩
    rw [hk] at ih
    simp only at ih
    rw [Finset.sum_range_succ]
    have hj : j ≤ sgdLength m := by simpa [hk] using sgdPos_snd_le k
    have hN := one_le_sgdLength_cast m
    by_cases hc : j < sgdLength m
    · have h1 : sgdPos (k + 1) = (m, j + 1) := by simp [sgdPos_succ, hk, sgdPosStep, hc]
      have hstep : sgdStep k = 1 / sgdLength m := by simp [sgdStep, hk, hc]
      rw [h1, hstep]
      push_cast
      rw [add_div]
      linarith
    · have hjN : j = sgdLength m := le_antisymm hj (not_lt.1 hc)
      have h1 : sgdPos (k + 1) = (m + 1, 0) := by simp [sgdPos_succ, hk, sgdPosStep, hc]
      rw [h1]
      have : (j : ℝ) / sgdLength m = 1 := by
        rw [hjN, div_self (by linarith)]
      have hz : ((0 : ℕ) : ℝ) / (sgdLength (m + 1) : ℝ) = 0 := by simp
      rw [hz]
      push_cast
      linarith [sgdStep_pos k]

/-- **The step sizes are not summable**: each cycle contributes at least `N m · (1 / N m) = 1`. -/
theorem not_summable_sgdStep : ¬Summable sgdStep := by
  intro h
  obtain ⟨M, hM⟩ := exists_nat_gt (∑' k, sgdStep k)
  obtain ⟨k, hk⟩ := exists_sgdPos_eq M
  have h1 := le_sum_sgdStep k
  have h2 := h.sum_le_tsum (Finset.range k) fun i _ ↦ (sgdStep_pos i).le
  rw [hk] at h1
  simp only [CharP.cast_eq_zero, zero_div, add_zero] at h1
  linarith

/-- The partial sums of the squared step sizes stay below `2 - 2 / (m + 1) + j / N m ^ 2`. -/
private theorem sum_sq_sgdStep_le (k : ℕ) :
    ∑ l ∈ Finset.range k, sgdStep l ^ 2 ≤
      2 - 2 / ((sgdPos k).1 + 1 : ℝ) + (sgdPos k).2 / (sgdLength (sgdPos k).1 : ℝ) ^ 2 := by
  induction k with
  | zero => simp [sgdPos_zero]
  | succ k ih =>
    rcases hk : sgdPos k with ⟨m, j⟩
    rw [hk] at ih
    simp only at ih
    rw [Finset.sum_range_succ]
    have hj : j ≤ sgdLength m := by simpa [hk] using sgdPos_snd_le k
    have hN := one_le_sgdLength_cast m
    by_cases hc : j < sgdLength m
    · have h1 : sgdPos (k + 1) = (m, j + 1) := by simp [sgdPos_succ, hk, sgdPosStep, hc]
      have hstep : sgdStep k = 1 / sgdLength m := by simp [sgdStep, hk, hc]
      rw [h1, hstep]
      push_cast
      rw [add_div, div_pow, one_pow]
      linarith
    · have hjN : j = sgdLength m := le_antisymm hj (not_lt.1 hc)
      have h1 : sgdPos (k + 1) = (m + 1, 0) := by simp [sgdPos_succ, hk, sgdPosStep, hc]
      have hstep : sgdStep k = sgdLast m := by simp [sgdStep, hk, hc]
      rw [h1, hstep]
      have hσ0 := (sgdLast_pos m).le
      have hσ := sgdLast_le_one_div m
      have hjd : (j : ℝ) / (sgdLength m : ℝ) ^ 2 = 1 / sgdLength m := by
        rw [hjN]
        field_simp
      rw [hjd] at ih
      have hσ2 : sgdLast m ^ 2 ≤ 1 / sgdLength m := by
        have : sgdLast m ≤ 1 := hσ.trans (by rw [div_le_one (by linarith)]; exact hN)
        nlinarith
      have hx : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have key : 2 * (1 / (sgdLength m : ℝ)) ≤ 2 / ((m : ℝ) + 1) - 2 / ((m + 1 : ℕ) + 1 : ℝ) := by
        rw [mul_one_div, sgdLength_cast]
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      simp only [CharP.cast_eq_zero, zero_div, add_zero]
      linarith

/-- **The squared step sizes are summable.** -/
theorem summable_sq_sgdStep : Summable fun k ↦ sgdStep k ^ 2 := by
  refine summable_of_sum_range_le (c := 3) (fun k ↦ sq_nonneg _) fun k ↦
    (sum_sq_sgdStep_le k).trans ?_
  have hN := one_le_sgdLength_cast (sgdPos k).1
  have hj : ((sgdPos k).2 : ℝ) ≤ sgdLength (sgdPos k).1 := by exact_mod_cast sgdPos_snd_le k
  have h1 : ((sgdPos k).2 : ℝ) / (sgdLength (sgdPos k).1 : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h2 : 0 ≤ 2 / ((sgdPos k).1 + 1 : ℝ) := by positivity
  linarith

/-- The index grows at most like the cube of the cycle number. -/
private theorem sgdPos_bound (k : ℕ) :
    k + 1 + (sgdLength (sgdPos k).1 - (sgdPos k).2) ≤ ((sgdPos k).1 + 2) ^ 3 := by
  induction k with
  | zero => simp [sgdPos_zero, sgdLength]
  | succ k ih =>
    rcases hk : sgdPos k with ⟨m, j⟩
    rw [hk] at ih
    simp only at ih
    have hj : j ≤ sgdLength m := by simpa [hk] using sgdPos_snd_le k
    by_cases hc : j < sgdLength m
    · have h1 : sgdPos (k + 1) = (m, j + 1) := by simp [sgdPos_succ, hk, sgdPosStep, hc]
      rw [h1]
      simp only
      omega
    · have h1 : sgdPos (k + 1) = (m + 1, 0) := by simp [sgdPos_succ, hk, sgdPosStep, hc]
      rw [h1]
      simp only [sgdLength, Nat.sub_zero] at ih ⊢
      have : k + 1 ≤ (m + 2) ^ 3 := by omega
      have e : (m + 1 + 2) ^ 3 = (m + 2) ^ 3 + 3 * (m + 2) ^ 2 + 3 * (m + 2) + 1 := by ring
      have e2 : (m + 1 + 2) ^ 2 = (m + 2) ^ 2 + 2 * (m + 2) + 1 := by ring
      rw [e, e2]
      omega

/-- **The step sizes are `o(1 / log k)`**: `α k ≤ 1 / (m + 2)²` in cycle `m`, and
`k ≤ (m + 2)³`, so `α k log k ≤ 3 log (m + 2) / (m + 2)²`. -/
theorem tendsto_sgdStep_mul_log :
    Tendsto (fun k : ℕ ↦ sgdStep k * Real.log k) atTop (𝓝 0) := by
  set g : ℕ → ℝ := fun m ↦ 3 * (Real.log ((m : ℝ) + 2) / ((m : ℝ) + 2)) * (1 / ((m : ℝ) + 2))
  have hx : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hg : Tendsto g atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hx
    have h2 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hx
    have := (h1.const_mul 3).mul h2
    simpa [g, Function.comp_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hg.comp tendsto_sgdPos_fst) ?_ ?_
  · filter_upwards with k
    exact mul_nonneg (sgdStep_pos k).le (Real.log_natCast_nonneg k)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hb := sgdPos_bound k
    set m := (sgdPos k).1
    have hkm : (k : ℝ) ≤ ((m : ℝ) + 2) ^ 3 := by
      have : k ≤ (m + 2) ^ 3 := by omega
      exact_mod_cast this
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hlog : Real.log k ≤ 3 * Real.log ((m : ℝ) + 2) :=
      calc Real.log k ≤ Real.log (((m : ℝ) + 2) ^ 3) := Real.log_le_log hk0 hkm
        _ = 3 * Real.log ((m : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    have hstep : sgdStep k ≤ 1 / ((m : ℝ) + 2) ^ 2 := by
      rw [← sgdLength_cast]
      exact sgdStep_le k
    have hl0 := Real.log_natCast_nonneg k
    calc sgdStep k * Real.log k ≤ 1 / ((m : ℝ) + 2) ^ 2 * (3 * Real.log ((m : ℝ) + 2)) :=
          mul_le_mul hstep hlog hl0 (by positivity)
      _ = g m := by
          simp only [g]
          field_simp

/-! #### The iterates and their cluster points -/

/-- The first coordinate of the iterates lies in `[0, 1]`. -/
theorem sgdIterate_apply_zero_mem (k : ℕ) : sgdIterate k 0 ∈ Icc (0 : ℝ) 1 := by
  rw [sgdIterate_apply_zero]
  have hN := one_le_sgdLength_cast (sgdPos k).1
  have hj : ((sgdPos k).2 : ℝ) ≤ sgdLength (sgdPos k).1 := by exact_mod_cast sgdPos_snd_le k
  constructor
  · rw [sub_nonneg, div_le_one (by linarith)]
    exact hj
  · have : 0 ≤ ((sgdPos k).2 : ℝ) / sgdLength (sgdPos k).1 := by positivity
    linarith

/-- The second coordinate of the iterates lies in `(0, s m]` in cycle `m`. -/
theorem sgdIterate_apply_one_mem (k : ℕ) :
    0 < sgdIterate k 1 ∧ sgdIterate k 1 ≤ sgdStart (sgdPos k).1 := by
  rw [sgdIterate_apply_one]
  have hN := one_le_sgdLength_cast (sgdPos k).1
  have h4 : (4 : ℝ) ≤ sgdLength (sgdPos k).1 := by exact_mod_cast four_le_sgdLength _
  have hs := (sgdStart_pos_le (sgdPos k).1).1
  have hq0 : 0 < 1 - 1 / (sgdLength (sgdPos k).1 : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hq1 : 1 - 1 / (sgdLength (sgdPos k).1 : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (sgdLength (sgdPos k).1 : ℝ) := by positivity
    linarith
  exact ⟨mul_pos hs (pow_pos hq0 _), mul_le_of_le_one_right hs.le (pow_le_one₀ hq0.le hq1)⟩

/-- **The iterates are bounded**: they lie in `[0, 1] × (0, 1/2]`. -/
theorem isBounded_range_sgdIterate : Bornology.IsBounded (range sgdIterate) := by
  refine isBounded_iff_forall_norm_le.2 ⟨2, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h0 := sgdIterate_apply_zero_mem k
  have h1 := sgdIterate_apply_one_mem k
  have hs := (sgdStart_pos_le (sgdPos k).1).2
  have he : Real.exp (-((sgdPos k).1 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by nlinarith [h0.1, h0.2, h1.1])

/-- The second coordinate of the iterates tends to `0`. -/
theorem tendsto_sgdIterate_apply_one : Tendsto (fun k ↦ sgdIterate k 1) atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ ↦ 1 / 2 * Real.exp (-(m : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hs.comp tendsto_sgdPos_fst) (fun k ↦ (sgdIterate_apply_one_mem k).1.le) fun k ↦ ?_
  exact (sgdIterate_apply_one_mem k).2.trans (sgdStart_pos_le _).2

/-- **The cluster points of the iterates are the segment `[0, 1] × {0}`.** -/
theorem mapClusterPt_sgdIterate_iff {x : ℝ²} :
    MapClusterPt x atTop sgdIterate ↔ x 1 = 0 ∧ x 0 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    refine ⟨eq_of_forall_dist_le fun ε hε ↦ ?_, (isClosed_Icc.preimage
      (continuous_apply_two 0)).mem_of_mapClusterPt h
      (Eventually.of_forall sgdIterate_apply_zero_mem)⟩
    have hc : IsClosed {v : ℝ² | dist (v 1) 0 ≤ ε} :=
      isClosed_le ((continuous_apply_two 1).dist continuous_const) continuous_const
    exact hc.mem_of_mapClusterPt h
      ((Metric.tendsto_nhds.1 tendsto_sgdIterate_apply_one ε hε).mono fun k hk ↦ hk.le)
  · rintro ⟨h1, h0⟩
    set a := x 0
    have hN : ∀ m, (1 : ℝ) ≤ sgdLength m := one_le_sgdLength_cast
    choose start hstart using exists_sgdPos_eq
    set j : ℕ → ℕ := fun m ↦ ⌊(1 - a) * sgdLength m⌋₊
    have hj : ∀ m, j m ≤ sgdLength m := fun m ↦ Nat.floor_le_of_le (by
      have := hN m
      nlinarith [h0.1, h0.2])
    have hpos : ∀ m, sgdPos (start m + j m) = (m, j m) := fun m ↦ by
      simpa using sgdPos_add (hstart m) (i := j m) (by simpa using hj m)
    have hφ : Tendsto (fun m ↦ start m + j m) atTop atTop := by
      refine tendsto_atTop_mono (fun m ↦ ?_) tendsto_id
      have := sgdPos_fst_le (start m + j m)
      rw [hpos] at this
      exact this
    refine MapClusterPt.of_comp hφ (Tendsto.mapClusterPt ?_)
    have hinv : Tendsto (fun m : ℕ ↦ 1 / (sgdLength m : ℝ)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
        (fun m ↦ by have := hN m; positivity) fun m ↦ ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [sgdLength_cast]
      nlinarith
    refine tendsto_of_tendsto_apply_two ?_ ?_
    · simp only [Function.comp_apply, sgdIterate_apply_zero, hpos]
      have hup : ∀ m, 1 - (j m : ℝ) / sgdLength m ≤ a + 1 / sgdLength m := fun m ↦ by
        have h : (1 - a) * sgdLength m < (j m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hN' : (0 : ℝ) < sgdLength m := by linarith [hN m]
        have e : 1 - (j m : ℝ) / sgdLength m - (a + 1 / sgdLength m) =
            ((1 - a) * sgdLength m - (j m + 1)) / sgdLength m := by
          field_simp
          ring
        have : ((1 - a) * sgdLength m - (j m + 1)) / sgdLength m ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hN'.le
        linarith
      have hlow : ∀ m, a ≤ 1 - (j m : ℝ) / sgdLength m := fun m ↦ by
        have h : (j m : ℝ) ≤ (1 - a) * sgdLength m :=
          Nat.floor_le (by nlinarith [h0.2, hN m])
        have hN' : (0 : ℝ) < sgdLength m := by linarith [hN m]
        have : (j m : ℝ) / sgdLength m ≤ 1 - a := by
          rw [div_le_iff₀ hN']
          exact h
        linarith
      have := hinv.const_add a
      rw [add_zero] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this hlow hup
    · rw [h1]
      exact tendsto_sgdIterate_apply_one.comp hφ

/-- **[BoltePauwels2021, Theorem 9][BoltePauwels2021] fails as stated.** The data: one function
`f₁ = sgdPotential` (a polynomial), its field `D₁ = sgdField`, conservative in the sense of
[BoltePauwels2021, Definitions 1, 2][BoltePauwels2021] and semialgebraic (not formalized), the only
mini-batch `{1}`, the deterministic positive steps `α k = sgdStep k = o(1 / log k)` with
`∑ α k = ∞` and `∑ α k² < ∞`, and the iterates `w (k + 1) = w k - α k d k`,
`d k ∈ D₁ (w k)`, which are bounded (so the event `B` of the theorem has probability one).
Theorem 9 asserts that the cluster points `w̄` satisfy `∅ ≠ w̄ ⊆ crit J`, with
`crit J = {w | 0 ∈ conv (D₁ w)}`, and that `J = f₁` is constant on `w̄`. Both parts fail: `crit J`
is empty (`ConvexAnalysis.zero_notMem_convexHull_sgdField`), so a cluster point exists outside
it, and `J` takes the values `0` and `1` at the cluster points `(0, 0)` and `(1, 0)`. -/
theorem not_theorem9 :
    LocallyLipschitz sgdPotential ∧
      IsCirculationConservative sgdField ∧ IsCirculationPotential sgdField sgdPotential ∧
      (∀ k, 0 < sgdStep k) ∧ Tendsto (fun k : ℕ ↦ sgdStep k * Real.log k) atTop (𝓝 0) ∧
      ¬Summable sgdStep ∧ Summable (fun k ↦ sgdStep k ^ 2) ∧
      (∀ k, sgdDirection (sgdIterate k) ∈ sgdField (sgdIterate k)) ∧
      (∀ k, sgdIterate (k + 1) = sgdIterate k - sgdStep k • sgdDirection (sgdIterate k)) ∧
      Bornology.IsBounded (range sgdIterate) ∧
      (∃ x, MapClusterPt x atTop sgdIterate ∧ (0 : ℝ²) ∉ convexHull ℝ (sgdField x)) ∧
      ¬∃ c, ∀ x, MapClusterPt x atTop sgdIterate → sgdPotential x = c := by
  refine ⟨contDiff_sgdPotential.locallyLipschitz, isCirculationConservative_sgdField,
    isCirculationPotential_sgdField,
    sgdStep_pos, tendsto_sgdStep_mul_log, not_summable_sgdStep, summable_sq_sgdStep,
    fun k ↦ sgdDirection_mem_sgdField _, sgdIterate_succ, isBounded_range_sgdIterate,
    ⟨0, mapClusterPt_sgdIterate_iff.2 ⟨by simp, by simp⟩, zero_notMem_convexHull_sgdField 0⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h0 := hc 0 (mapClusterPt_sgdIterate_iff.2 ⟨by simp, by simp⟩)
  have h1 := hc !₂[1, 0] (mapClusterPt_sgdIterate_iff.2 ⟨by simp, by simp⟩)
  simp [sgdPotential] at h0 h1
  linarith

end Plane

end ConvexAnalysis
