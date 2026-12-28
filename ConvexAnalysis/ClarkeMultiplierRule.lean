/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ClarkeNormalCone
public import ConvexAnalysis.ConstraintResidual
public import ConvexAnalysis.NonlinearProgramming

/-!
# The Lagrange multiplier rule for Lipschitz data with a set constraint

We consider the problem

  minimize `f y` subject to `y ∈ C`, `g i y ≤ 0` (`i : ι`), `h j y = 0` (`j : κ`),

with finitely many constraints, all functions Lipschitz near `x`, and a set `C` that need be neither
convex nor smooth. A local solution `x` has multipliers `l ≥ 0`, `r ≥ 0` and `s`, not all zero, with
`r i * g i x = 0`, for which `x` is a critical point of a Lagrangian. If there is no such multiplier
with `l = 0`, one can take `l = 1`.

**Signs.** The constraints are `g i ≤ 0` and `h j = 0`, and all multipliers enter with a plus sign,
as in `KKT.lean`. The smooth theory in `NonlinearProgramming.lean` has `c i ≥ 0` and subtracts the
constraints; `ConvexAnalysis.isKKTPoint_iff_isClarkeMultiplier` translates.

## Main definitions

* `ConvexAnalysis.clarkeLagrangian`: Clarke's Lagrangian, with a multiple of the distance to `C`.
* `ConvexAnalysis.IsClarkeMultiplier`: multipliers at `x`.
* `ConvexAnalysis.NoAbnormalMultiplierAt`: the constraint qualification "every multiplier with
  `l = 0` is zero".

## Main statements

In Hilbert spaces, with generalized gradients `u₀`, `u i`, `w j` of `f`, `g i`, `h j` and
`n ∈ N_C x`:

* `ConvexAnalysis.IsLocalMinOn.exists_fritzJohn`: **Fritz John conditions**,
  `l • u₀ + ∑ r i • u i + ∑ s j • w j + n = 0`, for `C` complete near `x`;
  `ConvexAnalysis.IsLocalMinOn.exists_fritzJohn_of_inequalities` for any `C`, without equalities;
  `ConvexAnalysis.exists_fritzJohn_of_eventually_exists_le` for several objectives.
* `ConvexAnalysis.IsLocalMinOn.exists_kkt`: **KKT conditions**, `l = 1`, under
  `ConvexAnalysis.NoAbnormalMultiplierAt` for arbitrarily large `k`;
  `ConvexAnalysis.IsLocalMinOn.exists_kkt_of_forall_nonneg` with this qualification for all `k ≥ 0`,
  as the sufficient conditions below give it; without equalities, for any `C`,
  `ConvexAnalysis.IsLocalMinOn.exists_kkt_of_clarkeDeriv_neg` under a descent direction and
  `ConvexAnalysis.IsLocalMinOn.exists_kkt_of_slater` under Slater's condition.
* `ConvexAnalysis.IsLocalMinOn.exists_weights_of_iSup`: stationarity for minimax problems over any
  set.

In normed spaces, with functionals:

* `ConvexAnalysis.IsLocalMinOn.exists_isClarkeMultiplier`: **the Lagrange multiplier rule**, with
  one generalized gradient of the whole Lagrangian;
  `ConvexAnalysis.exists_multiplier_of_eventually_exists_le` for several objectives;
  `ConvexAnalysis.IsLocalMinOn.exists_isClarkeMultiplier_one` with `l = 1`.
* `ConvexAnalysis.IsLocalMinOn.exists_fritzJohn_dual`,
  `ConvexAnalysis.IsLocalMinOn.exists_fritzJohn_of_hasStrictFDerivAt`,
  `ConvexAnalysis.IsLocalMinOn.exists_kkt_dual`,
  `ConvexAnalysis.IsLocalMinOn.exists_kkt_dual_of_forall_nonneg`: the separated forms;
  `ConvexAnalysis.exists_fritzJohn_dual_of_convexOn`: for convex data with affine equations, where
  `C` need not be complete.
* `ConvexAnalysis.isClarkeMultiplier_of_tendsto`: limits of multipliers are multipliers;
  `ConvexAnalysis.zero_mem_clarkeSubdifferentialDual_clarkeLagrangian_of_tendsto`: limits of
  critical points of the Lagrangian are critical points.
* `ConvexAnalysis.isClarkeMultiplier_closure_iff`,
  `ConvexAnalysis.noAbnormalMultiplierAt_closure_iff`: multipliers do not change if `C` is replaced
  by its closure; `ConvexAnalysis.isClarkeMultiplier_univ_iff_of_hasStrictFDerivAt`: multipliers for
  smooth data without a set constraint.
* `ConvexAnalysis.IsLocalMinOn.exists_weights_dual_of_iSup`: stationarity for minimax problems over
  any set, and from it `ConvexAnalysis.exists_fritzJohn_dual_of_inequalities`,
  `ConvexAnalysis.IsLocalMinOn.exists_kkt_dual_of_clarkeDeriv_neg` and
  `ConvexAnalysis.IsLocalMinOn.exists_kkt_dual_of_slater`.

Sufficient conditions for `ConvexAnalysis.NoAbnormalMultiplierAt`:
`ConvexAnalysis.noAbnormalMultiplierAt_of_forall` (in terms of `N_C x`; in Hilbert spaces
`ConvexAnalysis.noAbnormalMultiplierAt_of_forall_add_eq_zero`; for strictly differentiable
equations `ConvexAnalysis.noAbnormalMultiplierAt_of_forall_of_hasStrictFDerivAt`),
`ConvexAnalysis.noAbnormalMultiplierAt_of_clarkeDeriv_neg_of_forall_mem` (a direction, with
Lipschitz equalities), `ConvexAnalysis.noAbnormalMultiplierAt_of_clarkeDeriv_neg` (with strictly
differentiable ones), `ConvexAnalysis.noAbnormalMultiplierAt_of_zero_notMem` (one Lipschitz
equality and nothing else),
`ConvexAnalysis.noAbnormalMultiplierAt_of_slater`,
`ConvexAnalysis.noAbnormalMultiplierAt_of_mfcq`, `ConvexAnalysis.MFCQAt.noAbnormalMultiplierAt`.

Counterexamples: without a qualification `l = 0` can be the only choice
(`ConvexAnalysis.isClarkeMultiplier_sq_iff`); the rule with equalities is false if `C` is not
complete near `x` (`ConvexAnalysis.eq_zero_of_fritzJohn_of_not_isComplete`); the qualification is
not monotone in `k` (`ConvexAnalysis.noAbnormalMultiplierAt_neg_abs_iff`).

## Implementation notes

*Proof.* The objective `f - f x + ε` is treated as one more inequality. At a local solution the
residual of this system is positive near `x` and at most `ε` at `x`, so Ekeland's principle gives a
point near `x` with an approximate unit multiplier (`ConstraintResidual.lean`). Unit multipliers
cluster in finite dimension, and the generalized directional derivative is upper semicontinuous.
Several objectives cost nothing more.

*Hypotheses.* All functions are Lipschitz near `x`, also the inactive constraints; an inactive
constraint that is only continuous can be dropped from the problem before the rule is applied.
Functions that are differentiable at `x` but not strictly are not covered; for those see
`ConvexAnalysis.IsLocalMinOn.exists_isKKTPoint_of_mfcqAt`, in which the objective and the active
inequalities need only be differentiable at `x`. With equalities `C` must be
complete near `x`, also in finite dimension:
`ConvexAnalysis.eq_zero_of_fritzJohn_of_not_isComplete` has a dense set `C` in the plane and linear
data. The proof uses completeness for Ekeland's principle. It is not needed without equalities,
where the max rule gives the Fritz John conditions directly, but only in the separated form, nor
for convex data with affine equations (`ConvexAnalysis.exists_fritzJohn_dual_of_convexOn`).

*The two forms.* `∂_C` of the Lagrangian is contained in the sum of the separate terms, in general
strictly. The separated form is easier to use, and the constraint qualification in terms of the
Lagrangian is weaker than the separated one.

*Not covered:* the alternate rule of [Clarke, Section 6.2][Clarke] and infinitely many constraints.

*Other libraries.* Mathlib has Lagrange multipliers for equality constraints with strict derivatives
(`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`), and no open pull request on Fritz John or
KKT conditions (searched on 2026-12-28 for "Fritz John", "Lagrange multipliers", "KKT", "Karush",
"Mangasarian" and "Slater"). Other projects were compared by reading statements; nothing is taken
from them.
* OptimizationDynamics (`phierhager/OptimizationDynamics`, commit 2cfec3a).
  `ClarkeConstraints.lean`, adapted there from PaperLib: KKT conditions with Lipschitz inequalities
  and any set, under a common descent direction in the tangent cone; compare
  `ConvexAnalysis.IsLocalMinOn.exists_kkt_dual_of_clarkeDeriv_neg`. `ClarkeEqIneq.lean`: Lipschitz
  objective and inequalities with equalities that are strictly differentiable with independent
  derivatives, without a set and without completeness.
* PaperLib (`google-deepmind/formal-papers`, commit a83cc06). `FritzJohn.lean`,
  `FritzJohnCurvature.lean` and `MFCQ.lean`: smooth data, no set. `BanachClarke.lean`: the max rule
  in the dual, exact penalization and normal cones of `C ∩ {G ≤ 0}`.
* ReasBook (`optpku/ReasBook`, branches `v4.26.0` at 1ca46da and `v4.30.0` at 27b1884) and optlib
  (`optsuite/optlib`, commit af1328b), by a text search of all Lean files for "Fritz John", "KKT",
  "Lagrange multiplier" and "Clarke". Fritz John conditions occur in ReasBook for convex data (see
  `KKT.lean`) and, after Sun and Yuan, for differentiable data without a set
  (`Theorem_8_2_16.lean`), where the proof is left open. Clarke's generalized gradient occurs in the
  chapter on nonsmooth optimization of the same book, without constraints in the files that treat
  minimizers.

In these files we did not find a rule with equality constraints that are only Lipschitz. The other
branches of ReasBook were not searched.

## References

* [F. H. Clarke, *Optimization and Nonsmooth Analysis*][Clarke], Wiley, 1983, Sections 6.1 and 6.3.

## Tags

Lagrange multiplier rule, Fritz John conditions, KKT conditions, constraint qualification,
Mangasarian–Fromovitz condition, Slater's condition, weak Pareto optimality, minimax problem,
nonsmooth optimization
-/

@[expose] public section

open Set Filter Topology Metric InnerProductSpace
open scoped NNReal Pointwise InnerProductSpace

namespace ConvexAnalysis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {g : ι → E → ℝ}
  {h : κ → E → ℝ} {C U : Set E} {x : E} {K : ℝ≥0} {k : ℝ}

/-! ### The rule with one Lagrangian -/

omit [NormedSpace ℝ E] in
/-- A closed set in a complete space satisfies the completeness hypothesis of the multiplier rules
at every point. -/
theorem IsClosed.exists_isComplete_inter [CompleteSpace E] (hC : IsClosed C) (x : E) :
    ∃ V ∈ 𝓝 x, IsComplete (C ∩ V) :=
  ⟨univ, univ_mem, by simpa using hC.isComplete⟩

/-- **The multiplier rule for several objectives**, more general than [Clarke, Theorem
6.1.3][Clarke]: let `x` be a local weak Pareto point, that is, no admissible `y` near `x` has `F a y
< F a x` for all `a`. Then there are `l ≥ 0`, `r ≥ 0` and `s`, together of Euclidean norm `1`, with
`r i * g i x = 0`, for which `x` is critical for `∑ l a • F a + ∑ r i • g i + ∑ s j • h j + k •
infDist · C`. Here `k` is any number `≥ K` for a Lipschitz constant `K` near `x` of the map `(F, g,
h)`. Clarke has a closed set `C` in a Banach space; here `C` is complete near `x`, in a normed
space. -/
theorem exists_multiplier_of_eventually_exists_le {o : Type*} [Fintype o] {F : o → E → ℝ}
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hmin : ∀ᶠ y in 𝓝[{y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}] x, ∃ a, F a x ≤ F a y)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap (Sum.elim F g) h) U) (hk : K ≤ k) :
    ∃ (l : o → ℝ) (r : ι → ℝ) (s : κ → ℝ), (∀ a, 0 ≤ l a) ∧ (∀ i, 0 ≤ r i) ∧
      (∀ i, r i * g i x = 0) ∧ ∑ a, l a ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 ∧
        (0 : StrongDual ℝ E) ∈ clarkeSubdifferentialDual
          (∑ a, l a • F a + ∑ i, r i • g i + ∑ j, s j • h j + k • (infDist · C)) x := by
  obtain ⟨V, hV, hCV⟩ := hC
  obtain ⟨ρ₀, hρ₀, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hV hU) (eventually_nhdsWithin_iff.1 hmin))
  -- for every small slope `σ` a point near `x` with an approximate multiplier
  have key : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ p : E × (o ⊕ ι → ℝ) × (κ → ℝ), dist p.1 x ≤ σ ∧
      (∀ c, 0 ≤ p.2.1 c) ∧ (∀ i, g i p.1 ≤ 0 → p.2.1 (.inr i) = 0) ∧
      ∑ c, p.2.1 c ^ 2 + ∑ j, p.2.2 j ^ 2 = 1 ∧ ∀ v, 0 ≤
        clarkeDeriv (∑ c, p.2.1 c • Sum.elim F g c + ∑ j, p.2.2 j • h j + (k + σ) • (infDist · C))
          p.1 v + ((σ * ‖v‖ : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hρ : 0 < min ρ₀ σ := lt_min hρ₀ hσ
    have hsub := (closedBall_subset_closedBall (min_le_left ρ₀ σ) (x := x)).trans hball
    set ε := σ * min ρ₀ σ / (√(Fintype.card o) + 1) with hε
    have hε0 : 0 < ε := div_pos (mul_pos hσ hρ) (by positivity)
    have hR : √(∑ c, max (Sum.elim F g c x + Sum.elim (fun a ↦ ε - F a x) 0 c) 0 ^ 2 +
        ∑ j, (h j x + (0 : κ → ℝ) j) ^ 2) < σ * min ρ₀ σ := by
      have e : ∑ c, max (Sum.elim F g c x + Sum.elim (fun a ↦ ε - F a x) 0 c) 0 ^ 2 +
          ∑ j, (h j x + (0 : κ → ℝ) j) ^ 2 = Fintype.card o * ε ^ 2 := by
        simp [Fintype.sum_sum_type, hhx, max_eq_right (hgx _), max_eq_left hε0.le]
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hε0.le, hε, mul_div_assoc',
        div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hσ hρ]
    obtain ⟨w, hwC, hw, hor⟩ := exists_residual_eq_zero_or_approx_multiplier hx
      (isComplete_inter_closedBall hCV fun y hy ↦ (hsub hy).1.1)
      (hL.mono fun y hy ↦ (hsub hy).1.2) hσ
      (add_le_add_left hk σ) hR
    have hwx : dist w x < min ρ₀ σ :=
      lt_of_mul_lt_mul_left (by linarith [Real.sqrt_nonneg (∑ c, max (Sum.elim F g c w +
        Sum.elim (fun a ↦ ε - F a x) 0 c) 0 ^ 2 + ∑ j, (h j w + (0 : κ → ℝ) j) ^ 2)]) hσ.le
    rcases hor with ⟨h1, h2⟩ | ⟨r, s, hr, hr0, hrs, happ⟩
    · -- the residual is positive, since `x` is a local solution
      obtain ⟨a, ha⟩ := (hsub (mem_closedBall.2 hwx.le)).2
        ⟨hwC, fun i ↦ by simpa using h1 (.inr i), fun j ↦ by simpa using h2 j⟩
      have := h1 (.inl a)
      simp only [Sum.elim_inl] at this
      linarith
    · exact ⟨(w, r, s), (hwx.le.trans (min_le_right _ _)), hr,
        fun i hi ↦ hr0 (.inr i) (by simpa using hi), hrs, happ⟩
  obtain ⟨p, hp⟩ := key.choice
  have hσ0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun σ ↦ (p σ).1) (𝓝[>] 0) (𝓝 x) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (hp.mono fun σ h ↦ h.1) hσ0)
  obtain ⟨r, s, hr, hr0, hrs, h0⟩ := exists_multiplier_of_tendsto
    (I := Sum.inr '' {i | g i x < 0}) hU hL hlim hσ0
    (by simpa using hσ0.const_add k : Tendsto (fun σ ↦ k + σ) _ (𝓝 k))
    (fun c ↦ hp.mono fun σ h ↦ h.2.1 c) (by
      rintro _ ⟨i, hi, rfl⟩
      have hc : ContinuousAt (g i) x :=
        (LipschitzOnWith.of_constraintMap_inl hL (.inr i)).continuousOn.continuousAt hU
      filter_upwards [hp, hlim.eventually (hc.eventually_lt_const hi)] with σ h h'
      exact h.2.2.1 i h'.le) (hp.mono fun σ h ↦ h.2.2.2.1)
    fun v ↦ hp.mono fun σ h ↦ h.2.2.2.2 v
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hrs h0
  refine ⟨fun a ↦ r (.inl a), fun i ↦ r (.inr i), s, fun a ↦ hr _, fun i ↦ hr _, fun i ↦ ?_, hrs,
    h0⟩
  rcases (hgx i).lt_or_eq with hi | hi
  · simp [hr0 _ ⟨i, hi, rfl⟩]
  · rw [hi, mul_zero]

/-! ### Multipliers of a problem -/

omit [NormedSpace ℝ E] in
/-- **The Lagrangian of a problem with a set constraint** [Clarke, Section 6.1][Clarke], for the
minimization of `f` over `y ∈ C` with `g i y ≤ 0` and `h j y = 0`: the function `l • f + ∑ r i • g i
+ ∑ s j • h j + k ‖(l, r, s)‖ • infDist · C`, with the Euclidean norm of the multipliers. All
constraints enter with a plus sign, unlike in `ConvexAnalysis.nlpLagrangian`. -/
noncomputable def clarkeLagrangian (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (C : Set E)
    (k l : ℝ) (r : ι → ℝ) (s : κ → ℝ) : E → ℝ :=
  l • f + ∑ i, r i • g i + ∑ j, s j • h j +
    (k * √(l ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2)) • (infDist · C)

omit [NormedSpace ℝ E] in
/-- The Lagrangian at a point. -/
theorem clarkeLagrangian_apply (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (C : Set E)
    (k l : ℝ) (r : ι → ℝ) (s : κ → ℝ) (y : E) :
    clarkeLagrangian f g h C k l r s y = l * f y + ∑ i, r i * g i y + ∑ j, s j * h j y +
      k * √(l ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2) * infDist y C := by
  simp [clarkeLagrangian]

/-- **Multipliers of a problem with a set constraint**, in the sense of [Clarke, Section
6.3][Clarke]: `l ≥ 0` for the objective, `r ≥ 0` for the inequalities `g i ≤ 0`, with `r i * g i x =
0`, and `s` of any sign for the equalities `h j = 0`, such that `0` lies in the generalized gradient
at `x` of the Lagrangian `ConvexAnalysis.clarkeLagrangian`. The multiplier `0` is allowed. The
feasibility of `x` is not part of it, unlike in `ConvexAnalysis.IsKKTPoint`; the theorems that need
it assume it. -/
structure IsClarkeMultiplier (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (C : Set E) (k : ℝ)
    (x : E) (l : ℝ) (r : ι → ℝ) (s : κ → ℝ) : Prop where
  /-- The multiplier of the objective is nonnegative. -/
  objective_nonneg : 0 ≤ l
  /-- The multipliers of the inequality constraints are nonnegative. -/
  nonneg : ∀ i, 0 ≤ r i
  /-- Complementary slackness. -/
  complementary : ∀ i, r i * g i x = 0
  /-- `x` is a critical point of the Lagrangian, in the sense of Clarke. -/
  zero_mem : (0 : StrongDual ℝ E) ∈ clarkeSubdifferentialDual (clarkeLagrangian f g h C k l r s) x

/-- **No abnormal multipliers**: only `(r, s) = 0` is a multiplier at `x` with `0` at the objective,
in the sense of the condition `M₀ᵏ(x) = {0}` of [Clarke, Section 6.3][Clarke]. This is the
constraint qualification under which the objective gets the multiplier `1`. The objective does not
occur in it, and the feasibility of `x` is not part of it.

The factor `k` matters, and the condition is monotone in `k` in neither direction: for the
constraint `-|y| + y / 2 ≤ 0` and `C = {0}` on the line it holds exactly for `1 / 2 < k < 3 / 2`
(`ConvexAnalysis.noAbnormalMultiplierAt_neg_abs_iff`). It is useful for `k` at least a Lipschitz
constant of the data: `ConvexAnalysis.IsLocalMinOn.exists_isClarkeMultiplier_one` needs it for one
such `k`. The sufficient conditions below give it for every `k ≥ 0`. -/
def NoAbnormalMultiplierAt (g : ι → E → ℝ) (h : κ → E → ℝ) (C : Set E) (k : ℝ) (x : E) : Prop :=
  ∀ r s, IsClarkeMultiplier 0 g h C k x 0 r s → r = 0 ∧ s = 0

omit [NormedSpace ℝ E] in
/-- The Lagrangian does not change if `C` is replaced by its closure. -/
@[simp]
theorem clarkeLagrangian_closure (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (C : Set E)
    (k l : ℝ) (r : ι → ℝ) (s : κ → ℝ) :
    clarkeLagrangian f g h (closure C) k l r s = clarkeLagrangian f g h C k l r s := by
  simp only [clarkeLagrangian, infDist_closure]

/-- The multipliers do not change if `C` is replaced by its closure. -/
@[simp]
theorem isClarkeMultiplier_closure_iff {l : ℝ} {r : ι → ℝ} {s : κ → ℝ} :
    IsClarkeMultiplier f g h (closure C) k x l r s ↔ IsClarkeMultiplier f g h C k x l r s :=
  ⟨fun H ↦ ⟨H.1, H.2, H.3, clarkeLagrangian_closure f g h C k l r s ▸ H.4⟩, fun H ↦
    ⟨H.1, H.2, H.3, (clarkeLagrangian_closure f g h C k l r s).symm ▸ H.4⟩⟩

/-- The constraint qualification does not change if `C` is replaced by its closure. -/
@[simp]
theorem noAbnormalMultiplierAt_closure_iff :
    NoAbnormalMultiplierAt g h (closure C) k x ↔ NoAbnormalMultiplierAt g h C k x := by
  simp only [NoAbnormalMultiplierAt, isClarkeMultiplier_closure_iff]

/-- The abnormal multipliers do not depend on the objective. -/
theorem isClarkeMultiplier_zero_left_iff {r : ι → ℝ} {s : κ → ℝ} :
    IsClarkeMultiplier f g h C k x 0 r s ↔ IsClarkeMultiplier 0 g h C k x 0 r s := by
  have e : clarkeLagrangian f g h C k 0 r s = clarkeLagrangian 0 g h C k 0 r s := by
    simp [clarkeLagrangian]
  exact ⟨fun H ↦ ⟨H.1, H.2, H.3, e ▸ H.4⟩, fun H ↦ ⟨H.1, H.2, H.3, e ▸ H.4⟩⟩

/-- **Multipliers for smooth data without a set constraint**: if the data are strictly
differentiable at `x`, then `(l, r, s)` is a multiplier for `C = univ` if and only if `l ≥ 0`,
`r ≥ 0`, `r i * g i x = 0` and `l • f' + ∑ r i • g' i + ∑ s j • h' j = 0`. The factor `k` plays no
role. -/
theorem isClarkeMultiplier_univ_iff_of_hasStrictFDerivAt {f' : StrongDual ℝ E}
    {g' : ι → StrongDual ℝ E} {h' : κ → StrongDual ℝ E} (hf : HasStrictFDerivAt f f' x)
    (hg : ∀ i, HasStrictFDerivAt (g i) (g' i) x) (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    {l : ℝ} {r : ι → ℝ} {s : κ → ℝ} :
    IsClarkeMultiplier f g h univ k x l r s ↔ 0 ≤ l ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
      l • f' + ∑ i, r i • g' i + ∑ j, s j • h' j = 0 := by
  have e : clarkeLagrangian f g h univ k l r s = l • f + ∑ i, r i • g i + ∑ j, s j • h j := by
    ext y
    simp [clarkeLagrangian_apply, infDist_zero_of_mem (mem_univ y)]
  have hL : HasStrictFDerivAt (l • f + ∑ i, r i • g i + ∑ j, s j • h j)
      (l • f' + ∑ i, r i • g' i + ∑ j, s j • h' j) x :=
    ((hf.const_smul l).add (HasStrictFDerivAt.sum fun i _ ↦ (hg i).const_smul (r i))).add
      (HasStrictFDerivAt.sum fun j _ ↦ (hh j).const_smul (s j))
  have h4 : (0 : StrongDual ℝ E) ∈ clarkeSubdifferentialDual (clarkeLagrangian f g h univ k l r s) x
      ↔ l • f' + ∑ i, r i • g' i + ∑ j, s j • h' j = 0 := by
    rw [e, clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt hL, mem_singleton_iff,
      eq_comm]
  exact ⟨fun H ↦ ⟨H.1, H.2, H.3, h4.1 H.4⟩, fun H ↦ ⟨H.1, H.2.1, H.2.2.1, h4.2 H.2.2.2⟩⟩

/-- The zero multiplier is always a multiplier. -/
theorem isClarkeMultiplier_zero : IsClarkeMultiplier f g h C k x 0 0 0 := by
  refine ⟨le_rfl, fun _ ↦ le_rfl, fun _ ↦ zero_mul _, ?_⟩
  have e : clarkeLagrangian f g h C k 0 0 0 = fun _ ↦ (0 : ℝ) := by
    ext y
    simp [clarkeLagrangian_apply]
  rw [e, clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt (hasStrictFDerivAt_const 0 x)]
  rfl

/-- **Limits of critical points of the Lagrangian are critical**: if `u a → x` is critical for the
Lagrangian with the factor `k a → k₀` and the multipliers `(l a, r a, s a) → (l₀, r₀, s₀)`, then `x`
is critical for the limit Lagrangian, for data Lipschitz near `x`. Any filter is allowed. -/
theorem zero_mem_clarkeSubdifferentialDual_clarkeLagrangian_of_tendsto {α : Type*} {L : Filter α}
    [L.NeBot] {u : α → E} {k l : α → ℝ} {r : α → ι → ℝ} {s : α → κ → ℝ} {k₀ l₀ : ℝ} {r₀ : ι → ℝ}
    {s₀ : κ → ℝ}
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hu : Tendsto u L (𝓝 x)) (hk : Tendsto k L (𝓝 k₀)) (hl : Tendsto l L (𝓝 l₀))
    (hr : Tendsto r L (𝓝 r₀)) (hs : Tendsto s L (𝓝 s₀))
    (H : ∀ᶠ a in L, (0 : StrongDual ℝ E) ∈
      clarkeSubdifferentialDual (clarkeLagrangian f g h C (k a) (l a) (r a) (s a)) (u a)) :
    (0 : StrongDual ℝ E) ∈
      clarkeSubdifferentialDual (clarkeLagrangian f g h C k₀ l₀ r₀ s₀) x := by
  obtain ⟨K, U, hU, hL⟩ := exists_lipschitzOnWith_constraintMap
    (g := Sum.elim (fun _ : Unit ↦ f) g) (Sum.rec (fun _ ↦ hf) hg) hh
  let N : ℝ × ℝ × (ι → ℝ) × (κ → ℝ) → ℝ := fun p ↦
    p.1 * √(p.2.1 ^ 2 + ∑ i, p.2.2.1 i ^ 2 + ∑ j, p.2.2.2 j ^ 2)
  have hN : Continuous N := by fun_prop
  have h0 := zero_mem_clarkeSubdifferentialDual_of_tendsto_multiplier (C := C) hU hL
    (r := fun a ↦ Sum.elim (fun _ ↦ l a) (r a)) (r₀ := Sum.elim (fun _ ↦ l₀) r₀) (σ := fun _ ↦ 0)
    hu tendsto_const_nhds ((hN.tendsto _).comp (hk.prodMk_nhds (hl.prodMk_nhds
      (hr.prodMk_nhds hs))))
    (tendsto_pi_nhds.2 (Sum.rec (fun _ ↦ hl) (tendsto_pi_nhds.1 hr))) hs fun v ↦ H.mono fun a h ↦ by
      have h1 := mem_clarkeSubdifferentialDual.1 h v
      simpa [Fintype.sum_sum_type, N, clarkeLagrangian] using h1
  simpa [Fintype.sum_sum_type, N, clarkeLagrangian] using h0

/-- **Limits of multipliers are multipliers**: if `(l a, r a, s a)` are multipliers at `u a` with
`u a → x` and `(l a, r a, s a) → (l₀, r₀, s₀)`, then `(l₀, r₀, s₀)` is a multiplier at `x`, for data
Lipschitz near `x`. The factors `k a → k₀` may vary, and any filter is allowed. -/
theorem isClarkeMultiplier_of_tendsto {α : Type*} {L : Filter α} [L.NeBot] {u : α → E} {l : α → ℝ}
    {k : α → ℝ} {r : α → ι → ℝ} {s : α → κ → ℝ} {k₀ l₀ : ℝ} {r₀ : ι → ℝ} {s₀ : κ → ℝ}
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hu : Tendsto u L (𝓝 x)) (hk : Tendsto k L (𝓝 k₀)) (hl : Tendsto l L (𝓝 l₀))
    (hr : Tendsto r L (𝓝 r₀)) (hs : Tendsto s L (𝓝 s₀))
    (H : ∀ᶠ a in L, IsClarkeMultiplier f g h C (k a) (u a) (l a) (r a) (s a)) :
    IsClarkeMultiplier f g h C k₀ x l₀ r₀ s₀ := by
  have hr' := tendsto_pi_nhds.1 hr
  refine ⟨ge_of_tendsto hl (H.mono fun a h ↦ h.1),
    fun i ↦ ge_of_tendsto (hr' i) (H.mono fun a h ↦ h.2 i), fun i ↦ ?_,
    zero_mem_clarkeSubdifferentialDual_clarkeLagrangian_of_tendsto hf hg hh hu hk hl hr hs
      (H.mono fun a h ↦ h.4)⟩
  obtain ⟨K, U, hU, hL⟩ := hg i
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hr' i).mul ((hL.continuousOn.continuousAt hU).tendsto.comp hu)) tendsto_const_nhds
    (H.mono fun a h ↦ h.3 i)

/-- Positive multiples of multipliers are multipliers. -/
theorem IsClarkeMultiplier.smul {l : ℝ} {r : ι → ℝ} {s : κ → ℝ}
    (H : IsClarkeMultiplier f g h C k x l r s) {c : ℝ} (hc : 0 < c) :
    IsClarkeMultiplier f g h C k x (c * l) (c • r) (c • s) := by
  refine ⟨mul_nonneg hc.le H.1, fun i ↦ mul_nonneg hc.le (H.2 i), fun i ↦ ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, mul_assoc, H.3, mul_zero]
  · have e : clarkeLagrangian f g h C k (c * l) (c • r) (c • s) =
        c • clarkeLagrangian f g h C k l r s := by
      have hs : √((c * l) ^ 2 + ∑ i, (c * r i) ^ 2 + ∑ j, (c * s j) ^ 2) =
          c * √(l ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2) := by
        simp only [mul_pow, ← Finset.mul_sum, ← mul_add]
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      ext y
      simp only [Pi.smul_apply, smul_eq_mul, clarkeLagrangian_apply, hs, mul_add, Finset.mul_sum,
        mul_assoc, mul_left_comm k c]
    rw [e, clarkeSubdifferentialDual_const_smul_of_pos _ _ hc]
    exact ⟨0, H.4, smul_zero c⟩

/-- There is no abnormal multiplier if and only if no unit multiplier `(r, s)` makes `x` critical
for `∑ r i • g i + ∑ s j • h j + k • infDist · C`. This is the form in which limits of approximate
multipliers contradict the qualification (`ConvexAnalysis.exists_multiplier_of_tendsto`). -/
theorem noAbnormalMultiplierAt_iff_forall_unit :
    NoAbnormalMultiplierAt g h C k x ↔ ∀ (r : ι → ℝ) (s : κ → ℝ), (∀ i, 0 ≤ r i) →
      (∀ i, r i * g i x = 0) → ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 → (0 : StrongDual ℝ E) ∉
        clarkeSubdifferentialDual (∑ i, r i • g i + ∑ j, s j • h j + k • (infDist · C)) x := by
  have e : ∀ (r : ι → ℝ) (s : κ → ℝ), ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 →
      clarkeLagrangian 0 g h C k 0 r s =
        ∑ i, r i • g i + ∑ j, s j • h j + k • (infDist · C) := fun r s hrs ↦ by
    simp [clarkeLagrangian, hrs]
  refine ⟨fun H r s hr hrg hrs h0 ↦ ?_, fun H r s hm ↦ by_contra fun hne ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := H r s ⟨le_rfl, hr, hrg, (e r s hrs).symm ▸ h0⟩
    simp at hrs
  · have hr0 : 0 ≤ ∑ i, r i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (r i)
    have hs0 : 0 ≤ ∑ j, s j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (s j)
    have hpos : 0 < ∑ i, r i ^ 2 + ∑ j, s j ^ 2 := by
      refine (add_nonneg hr0 hs0).lt_of_ne' fun h0 ↦ hne ?_
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg_left hr0 hs0).1 h0
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h1 h2
      exact ⟨funext fun i ↦ by simpa using h1 i (Finset.mem_univ i),
        funext fun j ↦ by simpa using h2 j (Finset.mem_univ j)⟩
    set N := √(∑ i, r i ^ 2 + ∑ j, s j ^ 2) with hN
    have hN0 : 0 < N := Real.sqrt_pos.2 hpos
    have hm' := hm.smul (inv_pos.2 hN0)
    have hu : ∑ i, (N⁻¹ • r) i ^ 2 + ∑ j, (N⁻¹ • s) j ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← mul_add]
      rw [inv_pow, hN, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have h4 := hm'.4
    rw [mul_zero, e _ _ hu] at h4
    exact H _ _ hm'.2 hm'.3 hu h4

/-- **The Lagrange multiplier rule**, more general than [Clarke, Theorem 6.1.1][Clarke]: a local
minimizer `x` of `f` over `y ∈ C` with `g i y ≤ 0` and `h j y = 0` has a multiplier `(l, r, s)` of
Euclidean norm `1`, for every `k ≥ K`, where `K` is a Lipschitz constant near `x` of the map `(f, g,
h)` for the Euclidean norm. There is no constraint qualification, and `l = 0` is possible. Clarke
has a closed set `C` in a Banach space, functions that are Lipschitz near every point of `C`, and `k
> K` [Clarke, Remark 6.1.2][Clarke]; here `C` is complete near `x`, in a normed space, and the
functions are Lipschitz near `x`. Without completeness this is false
(`ConvexAnalysis.eq_zero_of_fritzJohn_of_not_isComplete`). Closed sets in complete spaces satisfy
`hC` by `ConvexAnalysis.IsClosed.exists_isComplete_inter`. -/
theorem IsLocalMinOn.exists_isClarkeMultiplier
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k) :
    ∃ (l : ℝ) (r : ι → ℝ) (s : κ → ℝ), IsClarkeMultiplier f g h C k x l r s ∧
      l ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 := by
  obtain ⟨l, r, s, hl, hr, hrg, hsum, h0⟩ := exists_multiplier_of_eventually_exists_le
    (F := fun _ : Unit ↦ f) hx hgx hhx (Eventually.mono hmin fun _ hy ↦ ⟨(), hy⟩) hC hU hL hk
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hsum h0
  refine ⟨l (), r, s, ⟨hl _, hr, hrg, ?_⟩, hsum⟩
  rwa [clarkeLagrangian, hsum, Real.sqrt_one, mul_one]

/-- **The multiplier rule with multiplier `1` at the objective**, a corollary of
`ConvexAnalysis.IsLocalMinOn.exists_isClarkeMultiplier`: this holds if there is no abnormal
multiplier for the given `k`. -/
theorem IsLocalMinOn.exists_isClarkeMultiplier_one
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hU : U ∈ 𝓝 x)
    (hL : LipschitzOnWith K (constraintMap (Sum.elim (fun _ : Unit ↦ f) g) h) U) (hk : K ≤ k)
    (hcq : NoAbnormalMultiplierAt g h C k x) :
    ∃ (r : ι → ℝ) (s : κ → ℝ), IsClarkeMultiplier f g h C k x 1 r s := by
  obtain ⟨l, r, s, H, hsum⟩ :=
    IsLocalMinOn.exists_isClarkeMultiplier hmin hx hgx hhx hC hU hL hk
  rcases H.1.eq_or_lt with rfl | hl
  · obtain ⟨rfl, rfl⟩ := hcq r s (isClarkeMultiplier_zero_left_iff.1 H)
    simp at hsum
  · have := H.smul (inv_pos.2 hl)
    rw [inv_mul_cancel₀ hl.ne'] at this
    exact ⟨_, _, this⟩

/-! ### The separated form -/

/-- A critical point of a weighted sum plus a multiple of the distance function, separated. -/
private theorem exists_of_zero_mem_clarkeSubdifferentialDual_sum_add {α : Type*} [Fintype α]
    {G : α → E → ℝ} (hG : ∀ a, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (G a) U) (t : α → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ C)
    (h0 : (0 : StrongDual ℝ E) ∈
      clarkeSubdifferentialDual (∑ a, t a • G a + c • (infDist · C)) x) :
    ∃ ξ : α → StrongDual ℝ E, (∀ a, ξ a ∈ clarkeSubdifferentialDual (G a) x) ∧
      -∑ a, t a • ξ a ∈ clarkeNormalConeDual C x := by
  have hsm : ∀ a ∈ Finset.univ, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (t a • G a) U :=
    fun a _ ↦ let ⟨K, U, hU, hK⟩ := hG a
    ⟨_, U, hU, (lipschitzWith_smul (t a)).comp_lipschitzOnWith hK⟩
  obtain ⟨K, U, hU, hK⟩ := exists_lipschitzOnWith_sum hsm
  have hd : LipschitzOnWith 1 (infDist · C) univ := (lipschitz_infDist_pt C).lipschitzOnWith
  obtain ⟨ζ, hζ, η, hη, hsum⟩ := clarkeSubdifferentialDual_add_subset hU hK univ_mem
    ((lipschitzWith_smul c).comp_lipschitzOnWith hd) h0
  obtain ⟨ω, hω, rfl⟩ := (Set.mem_finsetSum _ _ _).1 (clarkeSubdifferentialDual_sum_subset hsm hζ)
  have hω' : ∀ a, ∃ ξ ∈ clarkeSubdifferentialDual (G a) x, t a • ξ = ω a := fun a ↦ by
    obtain ⟨K, U, hU, hK⟩ := hG a
    have := hω (Finset.mem_univ a)
    rwa [clarkeSubdifferentialDual_const_smul hU hK] at this
  choose ξ hξ hξω using hω'
  refine ⟨ξ, hξ, ?_⟩
  simp only [hξω]
  rw [neg_eq_of_add_eq_zero_right hsum]
  refine smul_clarkeSubdifferentialDual_infDist_subset hx hc ?_
  rwa [← clarkeSubdifferentialDual_const_smul univ_mem hd]

/-- **The separated form of a multiplier**, part of [Clarke, Remark 6.1.2][Clarke]: there are `ξ ∈
∂_C f x`, `η i ∈ ∂_C (g i) x`, `ζ j ∈ ∂_C (h j) x` with `-(l • ξ + ∑ r i • η i + ∑ s j • ζ j) ∈ N_C
x`. The converse fails in general: the form with one Lagrangian is sharper. -/
theorem IsClarkeMultiplier.exists_neg_mem_clarkeNormalConeDual {l : ℝ} {r : ι → ℝ} {s : κ → ℝ}
    (H : IsClarkeMultiplier f g h C k x l r s) (hk : 0 ≤ k) (hx : x ∈ C)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    ∃ (ξ : StrongDual ℝ E) (η : ι → StrongDual ℝ E) (ζ : κ → StrongDual ℝ E),
      ξ ∈ clarkeSubdifferentialDual f x ∧ (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
        (∀ j, ζ j ∈ clarkeSubdifferentialDual (h j) x) ∧
          -(l • ξ + ∑ i, r i • η i + ∑ j, s j • ζ j) ∈ clarkeNormalConeDual C x := by
  obtain ⟨ξ, hξ, hN⟩ := exists_of_zero_mem_clarkeSubdifferentialDual_sum_add
    (G := Sum.elim (Sum.elim (fun _ : Unit ↦ f) g) h) (t := Sum.elim (Sum.elim (fun _ ↦ l) r) s)
    (c := k * √(l ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2)) (C := C) (x := x)
    (Sum.rec (Sum.rec (fun _ ↦ hf) hg) hh) (by positivity) hx
    (by simpa [Fintype.sum_sum_type, clarkeLagrangian] using H.4)
  exact ⟨ξ (.inl (.inl ())), fun i ↦ ξ (.inl (.inr i)), fun j ↦ ξ (.inr j), hξ (.inl (.inl ())),
    fun i ↦ hξ (.inl (.inr i)), fun j ↦ hξ (.inr j), by simpa [Fintype.sum_sum_type] using hN⟩

/-- **Fritz John conditions for several objectives** in normed spaces, the separated form of
`ConvexAnalysis.exists_multiplier_of_eventually_exists_le`, at a local weak Pareto point `x`. -/
theorem exists_fritzJohn_dual_of_eventually_exists_le {o : Type*} [Fintype o] {F : o → E → ℝ}
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hmin : ∀ᶠ y in 𝓝[{y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}] x, ∃ a, F a x ≤ F a y)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hF : ∀ a, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F a) U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    ∃ (l : o → ℝ) (r : ι → ℝ) (s : κ → ℝ) (ξ : o → StrongDual ℝ E) (η : ι → StrongDual ℝ E)
      (ζ : κ → StrongDual ℝ E), (∀ a, 0 ≤ l a) ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
        ∑ a, l a ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 ∧
          (∀ a, ξ a ∈ clarkeSubdifferentialDual (F a) x) ∧
            (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
              (∀ j, ζ j ∈ clarkeSubdifferentialDual (h j) x) ∧
                -(∑ a, l a • ξ a + ∑ i, r i • η i + ∑ j, s j • ζ j) ∈
                  clarkeNormalConeDual C x := by
  obtain ⟨K, U, hU, hL⟩ := exists_lipschitzOnWith_constraintMap (g := Sum.elim F g)
    (Sum.rec hF hg) hh
  obtain ⟨l, r, s, hl, hr, hrg, hsum, h0⟩ := exists_multiplier_of_eventually_exists_le
    hx hgx hhx hmin hC hU hL (le_refl (K : ℝ))
  obtain ⟨ξ, hξ, hN⟩ := exists_of_zero_mem_clarkeSubdifferentialDual_sum_add
    (G := Sum.elim (Sum.elim F g) h) (t := Sum.elim (Sum.elim l r) s) (c := K) (C := C)
    (x := x) (Sum.rec (Sum.rec hF hg) hh) (by positivity) hx
    (by simpa [Fintype.sum_sum_type] using h0)
  exact ⟨l, r, s, fun a ↦ ξ (.inl (.inl a)), fun i ↦ ξ (.inl (.inr i)), fun j ↦ ξ (.inr j), hl, hr,
    hrg, hsum, fun a ↦ hξ (.inl (.inl a)), fun i ↦ hξ (.inl (.inr i)), fun j ↦ hξ (.inr j),
    by simpa [Fintype.sum_sum_type] using hN⟩

/-- **Fritz John conditions for Lipschitz data** in normed spaces: at a local minimizer `x` of `f`
over `y ∈ C` with `g i y ≤ 0` and `h j y = 0` there are `l ≥ 0`, `r ≥ 0` with `r i * g i x = 0`, and
`s`, together of Euclidean norm `1`, and `ξ ∈ ∂_C f x`, `η i ∈ ∂_C (g i) x`, `ζ j ∈ ∂_C (h j) x`
with `-(l • ξ + ∑ r i • η i + ∑ s j • ζ j) ∈ N_C x`. In Hilbert spaces use
`ConvexAnalysis.IsLocalMinOn.exists_fritzJohn`. Closed sets in complete spaces satisfy `hC` by
`ConvexAnalysis.IsClosed.exists_isComplete_inter`. -/
theorem IsLocalMinOn.exists_fritzJohn_dual
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    ∃ (l : ℝ) (r : ι → ℝ) (s : κ → ℝ) (ξ : StrongDual ℝ E) (η : ι → StrongDual ℝ E)
      (ζ : κ → StrongDual ℝ E), 0 ≤ l ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
        l ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 ∧ ξ ∈ clarkeSubdifferentialDual f x ∧
          (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
            (∀ j, ζ j ∈ clarkeSubdifferentialDual (h j) x) ∧
              -(l • ξ + ∑ i, r i • η i + ∑ j, s j • ζ j) ∈ clarkeNormalConeDual C x := by
  obtain ⟨l, r, s, ξ, η, ζ, hl, hr, hrg, hsum, hξ, hη, hζ, hN⟩ :=
    exists_fritzJohn_dual_of_eventually_exists_le (F := fun _ : Unit ↦ f) hx hgx hhx
      (Eventually.mono hmin fun _ hy ↦ ⟨(), hy⟩) hC (fun _ ↦ hf) hg hh
  exact ⟨l (), r, s, ξ (), η, ζ, hl _, hr, hrg, by simpa using hsum, hξ _, hη, hζ,
    by simpa using hN⟩

/-- **Fritz John conditions for strictly differentiable data**: at a local minimizer `x` of `f` over
`y ∈ C` with `g i y ≤ 0` and `h j y = 0`, some multiplier `(l, r, s)` of norm `1` has `-(l • f' + ∑
r i • g' i + ∑ s j • h' j) ∈ N_C x`. For `C = univ` this says that the sum is `0`
(`ConvexAnalysis.clarkeNormalConeDual_univ`). -/
theorem IsLocalMinOn.exists_fritzJohn_of_hasStrictFDerivAt {f' : StrongDual ℝ E}
    {g' : ι → StrongDual ℝ E} {h' : κ → StrongDual ℝ E}
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V)) (hf : HasStrictFDerivAt f f' x)
    (hg : ∀ i, HasStrictFDerivAt (g i) (g' i) x) (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x) :
    ∃ (l : ℝ) (r : ι → ℝ) (s : κ → ℝ), 0 ≤ l ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
      l ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 ∧
        -(l • f' + ∑ i, r i • g' i + ∑ j, s j • h' j) ∈ clarkeNormalConeDual C x := by
  obtain ⟨l, r, s, ξ, η, ζ, hl, hr, hrg, hsum, hξ, hη, hζ, hN⟩ :=
    IsLocalMinOn.exists_fritzJohn_dual hmin hx hgx hhx hC hf.exists_lipschitzOnWith
      (fun i ↦ (hg i).exists_lipschitzOnWith) fun j ↦ (hh j).exists_lipschitzOnWith
  simp only [clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt hf, mem_singleton_iff,
    clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt (hg _),
    clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt (hh _)] at hξ hη hζ
  exact ⟨l, r, s, hl, hr, hrg, hsum, by simpa only [hξ, hη, hζ] using hN⟩

/-- **Fritz John conditions for convex programs with affine equations** in normed spaces: let `x`
minimize the convex function `f` over the points `y` of a convex set `C` with `g i y ≤ 0`, for
convex functions `g i`, and `h' j y = h' j x`, for continuous linear functionals `h' j`. Then there
are multipliers `l ≥ 0`, `r ≥ 0` and `s`, not all zero, as in
`ConvexAnalysis.IsLocalMinOn.exists_fritzJohn_dual`. In contrast to that theorem `C` need not be
complete near `x`: instead of Ekeland's principle the proof uses separation in the
finite-dimensional space of the values of the data. -/
theorem exists_fritzJohn_dual_of_convexOn {h' : κ → StrongDual ℝ E} (hC : Convex ℝ C) (hx : x ∈ C)
    (hgx : ∀ i, g i x ≤ 0) (hf : ConvexOn ℝ univ f) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hfL : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hgL : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hmin : ∀ y ∈ C, (∀ i, g i y ≤ 0) → (∀ j, h' j y = h' j x) → f x ≤ f y) :
    ∃ (l : ℝ) (r : ι → ℝ) (s : κ → ℝ) (ξ : StrongDual ℝ E) (η : ι → StrongDual ℝ E),
      0 ≤ l ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ ¬(l = 0 ∧ r = 0 ∧ s = 0) ∧
        ξ ∈ clarkeSubdifferentialDual f x ∧ (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
          -(l • ξ + ∑ i, r i • η i + ∑ j, s j • h' j) ∈ clarkeNormalConeDual C x := by
  classical
  -- separate `0` from the strict upper bounds of the values of the data
  set A : Set (ℝ × (ι → ℝ) × (κ → ℝ)) := {q | ∃ y ∈ C, f y - f x < q.1 ∧ (∀ i, g i y < q.2.1 i) ∧
    ∀ j, h' j y - h' j x = q.2.2 j}
  have hA : Convex ℝ A := by
    rintro p ⟨y, hy, h1, h2, h3⟩ q ⟨z, hz, h4, h5, h6⟩ a b ha hb hab
    have hlt : ∀ {u v u' v' : ℝ}, u < u' → v < v' → a * u + b * v < a * u' + b * v' := by
      intro u v u' v' hu hv
      rcases ha.eq_or_lt with rfl | ha
      · have : b = 1 := by linarith
        simpa [this] using hv
      · nlinarith [mul_lt_mul_of_pos_left hu ha, mul_le_mul_of_nonneg_left hv.le hb]
    refine ⟨a • y + b • z, hC hy hz ha hb hab, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h7 := hf.2 (mem_univ y) (mem_univ z) ha hb hab
      have h8 := hlt h1 h4
      simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst] at h7 ⊢
      linear_combination h7 + h8 + f x * hab
    · have h7 := (hg i).2 (mem_univ y) (mem_univ z) ha hb hab
      exact h7.trans_lt (by simpa using hlt (h2 i) (h5 i))
    · simp only [map_add, map_smul, smul_eq_mul, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, ← h3, ← h6]
      linear_combination (h' j x) * hab
  have h0 : (0 : ℝ × (ι → ℝ) × (κ → ℝ)) ∉ A := by
    rintro ⟨y, hy, h1, h2, h3⟩
    have := hmin y hy (fun i ↦ (h2 i).le) fun j ↦ sub_eq_zero.1 (h3 j)
    exact absurd h1 (by simpa using this)
  have hmem : ∀ y ∈ C, ∀ ε > 0, ((f y - f x + ε, fun i ↦ g i y + ε, fun j ↦ h' j y - h' j x) :
      ℝ × (ι → ℝ) × (κ → ℝ)) ∈ A := fun y hy ε hε ↦
    ⟨y, hy, lt_add_of_pos_right _ hε, fun i ↦ lt_add_of_pos_right _ hε, fun j ↦ rfl⟩
  obtain ⟨w, hw, q₀, hq₀, hpos⟩ := Convex.exists_nonneg_of_zero_notMem_intrinsicInterior hA
    ⟨_, hmem x hx 1 one_pos⟩ fun h ↦ h0 (intrinsicInterior_subset h)
  set l := w (1, 0, 0) with hl
  set r : ι → ℝ := fun i ↦ w (0, Pi.single i 1, 0) with hr
  set s : κ → ℝ := fun j ↦ w (0, 0, Pi.single j 1) with hs
  have hwe : ∀ (a : ℝ) (b : ι → ℝ) (c : κ → ℝ),
      w (a, b, c) = l * a + ∑ i, r i * b i + ∑ j, s j * c j := fun a b c ↦ by
    have e : ((a, b, c) : ℝ × (ι → ℝ) × (κ → ℝ)) = a • (1, 0, 0) +
        ∑ i, b i • (0, Pi.single i 1, 0) + ∑ j, c j • (0, 0, Pi.single j 1) := by
      refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)) <;>
        simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hl, hr, hs, mul_comm]
  -- the coefficients of the inequalities are nonnegative, since the bounds may be enlarged
  have hray : ∀ a b : ℝ, (∀ t ≥ 0, 0 ≤ a + t * b) → 0 ≤ b := fun a b h ↦ by
    by_contra! hb
    have h1 := h ((|a| + 1) / -b) (div_nonneg (by positivity) (by linarith))
    have h2 : (|a| + 1) / -b * b = -(|a| + 1) := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hb.ne]
    linarith [le_abs_self a]
  have hl0 : 0 ≤ l := hray (l + ∑ i, r i) _ fun t ht ↦ by
    have h1 := hw (1 + t, fun _ ↦ 1, 0) ⟨x, hx, by simp; linarith,
      fun i ↦ (hgx i).trans_lt one_pos, by simp⟩
    rw [hwe] at h1
    simp only [mul_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h1
    linarith
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ hray (l + ∑ i, r i) _ fun t ht ↦ by
    have h1 := hw (1, fun k ↦ 1 + (Pi.single i t : ι → ℝ) k, 0) ⟨x, hx, by simp, fun k ↦
      (hgx k).trans_lt (add_pos_of_pos_of_nonneg one_pos (by
        rw [Pi.single_apply]; split_ifs <;> [exact ht; exact le_rfl])), by simp⟩
    rw [hwe] at h1
    simp only [mul_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_add,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    linarith
  have key : ∀ y ∈ C, 0 ≤ l * (f y - f x) + ∑ i, r i * g i y + ∑ j, s j * (h' j y - h' j x) := by
    intro y hy
    have hc : Continuous fun ε : ℝ ↦ l * (f y - f x + ε) + ∑ i, r i * (g i y + ε) +
      ∑ j, s j * (h' j y - h' j x) := by fun_prop
    refine ge_of_tendsto ((hc.tendsto' 0 _ (by simp)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hwe _ _ _ ▸ hw _ (hmem y hy ε hε)
  have hrg : ∀ i, r i * g i x = 0 := fun i ↦ by
    have h1 : ∀ i ∈ Finset.univ, r i * g i x ≤ 0 := fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hr0 i) (hgx i)
    exact (Finset.sum_eq_zero_iff_of_nonpos h1).1
      ((Finset.sum_nonpos h1).antisymm (by simpa using key x hx)) i (Finset.mem_univ i)
  have hne : ¬(l = 0 ∧ r = 0 ∧ s = 0) := by
    rintro ⟨h1, h2, h3⟩
    rw [show q₀ = (q₀.1, q₀.2.1, q₀.2.2) from rfl, hwe, h1, h2, h3] at hpos
    simp at hpos
  -- `x` minimizes the weighted sum over `C`
  let G : (Unit ⊕ ι) ⊕ κ → E → ℝ := Sum.elim (Sum.elim (fun _ ↦ f) g) fun j ↦ h' j
  let t : (Unit ⊕ ι) ⊕ κ → ℝ := Sum.elim (Sum.elim (fun _ ↦ l) r) s
  have hG : ∀ a, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (G a) U :=
    Sum.rec (Sum.rec (fun _ ↦ hfL) hgL) fun j ↦
      ⟨‖h' j‖₊, univ, univ_mem, (h' j).lipschitzWith.lipschitzOnWith⟩
  obtain ⟨K, U, hU, hK⟩ := exists_lipschitzOnWith_sum (s := Finset.univ) (F := fun a ↦ t a • G a)
    (x := x) fun a _ ↦ let ⟨K, U, hU, hK⟩ := hG a
      ⟨_, U, hU, (lipschitzWith_smul (t a)).comp_lipschitzOnWith hK⟩
  have hF : IsLocalMinOn (∑ a, t a • G a) C x := by
    refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    have h1 := key y hy
    simp only [mul_sub, Finset.sum_sub_distrib] at h1
    simp only [t, G, Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, hrg,
      Finset.sum_const_zero]
    linarith
  obtain ⟨ξ, hξ, hN⟩ := exists_of_zero_mem_clarkeSubdifferentialDual_sum_add hG t K.2 hx
    (zero_mem_clarkeSubdifferentialDual_of_isLocalMin
      ((isLocalMin_add_mul_infDist_iff hU hK hx le_rfl).2 hF))
  exact ⟨l, r, s, ξ (.inl (.inl ())), fun i ↦ ξ (.inl (.inr i)), hl0, hr0, hrg, hne,
    hξ (.inl (.inl ())), fun i ↦ hξ (.inl (.inr i)), by
      have h1 : ∀ j, ξ (.inr j) = h' j := fun j ↦ by
        simpa [G, clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt
          (h' j).hasStrictFDerivAt] using hξ (.inr j)
      simpa [t, Fintype.sum_sum_type, h1] using hN⟩

/-- **KKT conditions for Lipschitz data** in normed spaces: the Fritz John conditions with `l = 1`,
if there is no abnormal multiplier for arbitrarily large `k`. In Hilbert spaces use
`ConvexAnalysis.IsLocalMinOn.exists_kkt`, which also says how to verify `hcq`. -/
theorem IsLocalMinOn.exists_kkt_dual
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∃ᶠ k in atTop, NoAbnormalMultiplierAt g h C k x) :
    ∃ (r : ι → ℝ) (s : κ → ℝ) (ξ : StrongDual ℝ E) (η : ι → StrongDual ℝ E)
      (ζ : κ → StrongDual ℝ E), (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
        ξ ∈ clarkeSubdifferentialDual f x ∧ (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
          (∀ j, ζ j ∈ clarkeSubdifferentialDual (h j) x) ∧
            -(ξ + ∑ i, r i • η i + ∑ j, s j • ζ j) ∈ clarkeNormalConeDual C x := by
  obtain ⟨K, U, hU, hL⟩ := exists_lipschitzOnWith_constraintMap
    (g := Sum.elim (fun _ : Unit ↦ f) g) (Sum.rec (fun _ ↦ hf) hg) hh
  obtain ⟨k, hcq, hk⟩ := (hcq.and_eventually (eventually_ge_atTop (K : ℝ))).exists
  obtain ⟨r, s, H⟩ :=
    IsLocalMinOn.exists_isClarkeMultiplier_one hmin hx hgx hhx hC hU hL hk hcq
  obtain ⟨ξ, η, ζ, hξ, hη, hζ, hN⟩ :=
    H.exists_neg_mem_clarkeNormalConeDual (K.2.trans hk) hx hf hg hh
  exact ⟨r, s, ξ, η, ζ, H.2, H.3, hξ, hη, hζ, by simpa using hN⟩

/-- **KKT conditions for Lipschitz data** in normed spaces, with the constraint qualification for
all `k ≥ 0`, as `ConvexAnalysis.noAbnormalMultiplierAt_of_forall` and the other sufficient
conditions give it. For a weaker qualification see `ConvexAnalysis.IsLocalMinOn.exists_kkt_dual`. -/
theorem IsLocalMinOn.exists_kkt_dual_of_forall_nonneg
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∀ k, 0 ≤ k → NoAbnormalMultiplierAt g h C k x) :
    ∃ (r : ι → ℝ) (s : κ → ℝ) (ξ : StrongDual ℝ E) (η : ι → StrongDual ℝ E)
      (ζ : κ → StrongDual ℝ E), (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
        ξ ∈ clarkeSubdifferentialDual f x ∧ (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
          (∀ j, ζ j ∈ clarkeSubdifferentialDual (h j) x) ∧
            -(ξ + ∑ i, r i • η i + ∑ j, s j • ζ j) ∈ clarkeNormalConeDual C x :=
  IsLocalMinOn.exists_kkt_dual hmin hx hgx hhx hC hf hg hh
    ((eventually_ge_atTop 0).mono hcq).frequently

/-! ### Constraint qualifications -/

/-- **The separated constraint qualification**: there is no abnormal multiplier if `-(∑ r i • η i +
∑ s j • ζ j) ∈ N_C x` with `r ≥ 0`, `r i * g i x = 0` and generalized gradients `η i`, `ζ j` of the
constraints implies `r = 0` and `s = 0`. -/
theorem noAbnormalMultiplierAt_of_forall (hk : 0 ≤ k) (hx : x ∈ C)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∀ (r : ι → ℝ) (s : κ → ℝ) (η : ι → StrongDual ℝ E) (ζ : κ → StrongDual ℝ E),
      (∀ i, 0 ≤ r i) → (∀ i, r i * g i x = 0) → (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) →
        (∀ j, ζ j ∈ clarkeSubdifferentialDual (h j) x) →
          -(∑ i, r i • η i + ∑ j, s j • ζ j) ∈ clarkeNormalConeDual C x → r = 0 ∧ s = 0) :
    NoAbnormalMultiplierAt g h C k x := fun r s H ↦ by
  obtain ⟨ξ, η, ζ, -, hη, hζ, hN⟩ := H.exists_neg_mem_clarkeNormalConeDual hk hx
    ⟨0, univ, univ_mem, (LipschitzWith.const 0).lipschitzOnWith⟩ hg hh
  exact hcq r s η ζ H.2 H.3 hη hζ (by simpa using hN)

/-- **The separated constraint qualification for strictly differentiable equations:** as
`ConvexAnalysis.noAbnormalMultiplierAt_of_forall`, with the derivatives `h' j` in place of the
generalized gradients of the `h j`. -/
theorem noAbnormalMultiplierAt_of_forall_of_hasStrictFDerivAt {h' : κ → StrongDual ℝ E}
    (hk : 0 ≤ k) (hx : x ∈ C) (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x)
    (hcq : ∀ (r : ι → ℝ) (s : κ → ℝ) (η : ι → StrongDual ℝ E), (∀ i, 0 ≤ r i) →
      (∀ i, r i * g i x = 0) → (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) →
        -(∑ i, r i • η i + ∑ j, s j • h' j) ∈ clarkeNormalConeDual C x → r = 0 ∧ s = 0) :
    NoAbnormalMultiplierAt g h C k x :=
  noAbnormalMultiplierAt_of_forall hk hx hg (fun j ↦ (hh j).exists_lipschitzOnWith)
    fun r s η ζ hr hrg hη hζ hN ↦ by
      have h1 : ζ = h' := funext fun j ↦ by
        simpa [clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt (hh j)] using hζ j
      exact hcq r s η hr hrg hη (h1 ▸ hN)

omit [Fintype ι] [Fintype κ] in
/-- A convex active constraint decreases in the direction of a point where it is negative. -/
private theorem clarkeDeriv_sub_neg_of_convexOn {z : E} (hf : ConvexOn ℝ univ f)
    (hfL : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) (hfx : f x = 0) (hfz : f z < 0) :
    clarkeDeriv f x (z - x) < 0 := by
  obtain ⟨K, U, hU, hK⟩ := hfL
  refine (clarkeDeriv_le_sub_of_convexOn hf (hK.continuousOn.continuousAt hU) _).trans_lt ?_
  rw [add_sub_cancel, hfx, sub_zero]
  exact EReal.coe_neg'.2 hfz

omit [Fintype κ] in
/-- The multipliers of the inequalities vanish if some tangent direction decreases all active
ones and the remaining terms are nonnegative along it. -/
private theorem eq_zero_of_clarkeDeriv_neg {r : ι → ℝ} {η : ι → StrongDual ℝ E} {v : E}
    {ω : StrongDual ℝ E} (hv : v ∈ clarkeTangentCone C x)
    (hgv : ∀ i, g i x = 0 → clarkeDeriv (g i) x v < 0) (hr : ∀ i, 0 ≤ r i)
    (hrg : ∀ i, r i * g i x = 0) (hη : ∀ i, η i ∈ clarkeSubdifferentialDual (g i) x)
    (hω : ω v = 0) (hN : -(∑ i, r i • η i + ω) ∈ clarkeNormalConeDual C x) : r = 0 := by
  have h1 := hN.2 v hv
  simp only [neg_apply, add_apply, sum_apply, smul_apply, smul_eq_mul, hω, add_zero,
    Left.neg_nonpos_iff] at h1
  have h2 : ∀ i, r i * η i v ≤ 0 ∧ (r i * η i v = 0 → r i = 0) := fun i ↦ by
    rcases eq_or_ne (g i x) 0 with hi | hi
    · have h3 : η i v < 0 := EReal.coe_neg'.1 ((hη i v).trans_lt (hgv i hi))
      exact ⟨mul_nonpos_of_nonneg_of_nonpos (hr i) h3.le,
        fun h ↦ (mul_eq_zero.1 h).resolve_right h3.ne⟩
    · have := (mul_eq_zero.1 (hrg i)).resolve_right hi
      simp [this]
  have h3 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ (h2 i).1).1
    (le_antisymm (Finset.sum_nonpos fun i _ ↦ (h2 i).1) h1)
  exact funext fun i ↦ (h2 i).2 (h3 i (Finset.mem_univ i))

/-- **A Mangasarian–Fromovitz condition for Lipschitz equalities and a set constraint**: there is no
abnormal multiplier if some `v` in Clarke's tangent cone of `C` has `(g i)°(x; v) < 0` for the
active inequalities and `ζ v = 0` for all `ζ ∈ ∂_C (h j) x`, and no nontrivial combination
`∑ s j • ζ j` with `ζ j ∈ ∂_C (h j) x` is normal to `C`. Without active inequalities one can take
`v = 0`. -/
theorem noAbnormalMultiplierAt_of_clarkeDeriv_neg_of_forall_mem {v : E} (hk : 0 ≤ k) (hx : x ∈ C)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) (hv : v ∈ clarkeTangentCone C x)
    (hgv : ∀ i, g i x = 0 → clarkeDeriv (g i) x v < 0)
    (hhv : ∀ j, ∀ ζ ∈ clarkeSubdifferentialDual (h j) x, ζ v = 0)
    (hind : ∀ (s : κ → ℝ) (ζ : κ → StrongDual ℝ E), (∀ j, ζ j ∈ clarkeSubdifferentialDual (h j) x) →
      ∑ j, s j • ζ j ∈ clarkeNormalConeDual C x → s = 0) :
    NoAbnormalMultiplierAt g h C k x := by
  refine noAbnormalMultiplierAt_of_forall hk hx hg hh fun r s η ζ hr hrg hη hζ hN ↦ ?_
  have h0 := eq_zero_of_clarkeDeriv_neg hv hgv hr hrg hη (by simp [hhv _ _ (hζ _)]) hN
  have e : ∑ j, (-s) j • ζ j = -∑ j, s j • ζ j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ neg_smul (s j) (ζ j)
  exact ⟨h0, neg_eq_zero.1 (hind (-s) ζ hζ (by rw [e]; simpa [h0] using hN))⟩

/-- **A Mangasarian–Fromovitz condition with a set constraint** and strictly differentiable
equalities: there is no abnormal multiplier if some `v` in Clarke's tangent cone of `C` has
`(g i)°(x; v) < 0` for the active inequalities and `h' j v = 0` for all `j`, and no nontrivial
combination of the `h' j` is normal to `C`. -/
theorem noAbnormalMultiplierAt_of_clarkeDeriv_neg {h' : κ → StrongDual ℝ E} {v : E} (hk : 0 ≤ k)
    (hx : x ∈ C) (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x) (hv : v ∈ clarkeTangentCone C x)
    (hgv : ∀ i, g i x = 0 → clarkeDeriv (g i) x v < 0) (hhv : ∀ j, h' j v = 0)
    (hind : ∀ s : κ → ℝ, ∑ j, s j • h' j ∈ clarkeNormalConeDual C x → s = 0) :
    NoAbnormalMultiplierAt g h C k x := by
  refine noAbnormalMultiplierAt_of_clarkeDeriv_neg_of_forall_mem hk hx hg
    (fun j ↦ (hh j).exists_lipschitzOnWith) hv hgv ?_ ?_ <;>
    simp only [clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt (hh _),
      mem_singleton_iff]
  · rintro j _ rfl
    exact hhv j
  · intro s ζ hζ hN
    exact hind s (by simpa only [hζ] using hN)

/-- **One Lipschitz equality constraint** and nothing else: there is no abnormal multiplier if
`0 ∉ ∂_C h x`. -/
theorem noAbnormalMultiplierAt_of_zero_notMem [IsEmpty ι] [Unique κ]
    (hh : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h default) U)
    (h0 : (0 : StrongDual ℝ E) ∉ clarkeSubdifferentialDual (h default) x) :
    NoAbnormalMultiplierAt g h univ k x := by
  have e : ∀ r s, clarkeLagrangian 0 g h univ k 0 r s = clarkeLagrangian 0 g h univ 0 0 r s :=
    fun r s ↦ funext fun y ↦ by simp [clarkeLagrangian_apply, infDist_zero_of_mem (mem_univ y)]
  have key : NoAbnormalMultiplierAt g h univ 0 x :=
    noAbnormalMultiplierAt_of_clarkeDeriv_neg_of_forall_mem (v := 0) le_rfl (mem_univ x)
      isEmptyElim (Unique.forall_iff.2 hh) (by simp) isEmptyElim (by simp) fun s ζ hζ hN ↦ by
        rw [clarkeNormalConeDual_univ, mem_singleton_iff, Fintype.sum_unique, smul_eq_zero] at hN
        exact funext (Unique.forall_iff.2 (hN.resolve_right fun h ↦ h0 (h ▸ hζ default)))
  exact fun r s H ↦ key r s ⟨H.1, H.2, H.3, e r s ▸ H.4⟩

/-- **Slater's condition excludes abnormal multipliers**, more general than [Clarke, Proposition
6.3.1][Clarke]: there are no equalities, `C` is convex, the constraints active at `x` are convex,
and some point of `C` satisfies these strictly; the inactive constraints need only be Lipschitz near
`x`. Clarke has a closed `C` in a Banach space and asks convexity and strictness of all
constraints. If all `g i` are convex and `x` is feasible, then strictness of the active ones at a
point of `C` is not weaker: near `x` on the segment to this point all constraints are strict.
Convex functions continuous at `x` satisfy `hg` by
`ConvexAnalysis.ConvexOn.exists_lipschitzOnWith`. -/
theorem noAbnormalMultiplierAt_of_slater [IsEmpty κ] (hk : 0 ≤ k) (hx : x ∈ C) (hC : Convex ℝ C)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hconv : ∀ i, g i x = 0 → ConvexOn ℝ univ (g i))
    (hslater : ∃ z ∈ C, ∀ i, g i x = 0 → g i z < 0) :
    NoAbnormalMultiplierAt g h C k x := by
  obtain ⟨z, hz, hgz⟩ := hslater
  exact noAbnormalMultiplierAt_of_clarkeDeriv_neg (h' := isEmptyElim) hk hx hg isEmptyElim
    (Convex.sub_mem_clarkeTangentCone hC (subset_closure hx) hz)
    (fun i hi ↦ clarkeDeriv_sub_neg_of_convexOn (hconv i hi) (hg i) hi (hgz i hi))
    isEmptyElim fun s _ ↦ Subsingleton.elim _ _

/-- **The Mangasarian–Fromovitz condition excludes abnormal multipliers**, for strictly
differentiable constraints and no set constraint: the derivatives `h' j` are linearly independent,
and some `v` has `h' j v = 0` for all `j` and `g' i v < 0` for the active `i`. Compare [Clarke,
Section 6.3][Clarke], for continuously differentiable data. -/
theorem noAbnormalMultiplierAt_of_mfcq {g' : ι → StrongDual ℝ E} {h' : κ → StrongDual ℝ E}
    (hk : 0 ≤ k) (hg : ∀ i, HasStrictFDerivAt (g i) (g' i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (h' j) x) (hind : LinearIndependent ℝ h')
    (hv : ∃ v, (∀ i, g i x = 0 → g' i v < 0) ∧ ∀ j, h' j v = 0) :
    NoAbnormalMultiplierAt g h univ k x := by
  obtain ⟨v, hgv, hhv⟩ := hv
  refine noAbnormalMultiplierAt_of_clarkeDeriv_neg hk (mem_univ x)
    (fun i ↦ (hg i).exists_lipschitzOnWith) hh (v := v) (by simp) (fun i hi ↦ ?_) hhv fun s hs ↦ ?_
  · rw [clarkeDeriv_eq_of_hasStrictFDerivAt (hg i)]
    exact EReal.coe_neg'.2 (hgv i hi)
  · rw [clarkeNormalConeDual_univ, mem_singleton_iff] at hs
    exact funext (Fintype.linearIndependent_iff.1 hind s hs)

/-! ### Inequality constraints only -/

omit [Fintype κ] in
/-- **Stationarity for minimax problems over a set**: at a local minimizer `x` over `C` of the
maximum of finitely many functions `φ i` Lipschitz near `x` there are weights `μ i ≥ 0` with sum
`1`, zero at the inactive indices, and `ξ i ∈ ∂_C (φ i) x` with `-∑ μ i • ξ i ∈ N_C x`. The set `C`
is arbitrary. -/
theorem IsLocalMinOn.exists_weights_dual_of_iSup [Nonempty ι] {φ : ι → E → ℝ}
    (hmin : IsLocalMinOn (fun y ↦ ⨆ i, φ i y) C x) (hx : x ∈ C)
    (hφ : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (φ i) U) :
    ∃ (μ : ι → ℝ) (ξ : ι → StrongDual ℝ E), (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
      (∀ i, φ i x ≠ ⨆ j, φ j x → μ i = 0) ∧ (∀ i, ξ i ∈ clarkeSubdifferentialDual (φ i) x) ∧
        -∑ i, μ i • ξ i ∈ clarkeNormalConeDual C x := by
  obtain ⟨K, U, hU, hK⟩ := exists_lipschitzOnWith_iSup hφ
  obtain ⟨ζ, hζ, hN⟩ :=
    IsLocalMinOn.exists_mem_clarkeSubdifferentialDual_neg_mem_clarkeNormalConeDual hmin hU hK hx
  obtain ⟨μ, ξ, hμ, hμ1, hμ0, hξ, rfl⟩ :=
    exists_weights_of_mem_clarkeSubdifferentialDual_iSup hφ hζ
  exact ⟨μ, ξ, hμ, hμ1, hμ0, hξ, hN⟩

omit [Fintype κ] in
/-- **Fritz John conditions without equality constraints**, for any set `C` in any normed space:
neither closedness nor completeness is needed. Here `x` is a local weak Pareto point of the
objectives `F a`, and the multipliers have sum `1`. -/
theorem exists_fritzJohn_dual_of_inequalities {o : Type*} [Fintype o] {F : o → E → ℝ}
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hmin : ∀ᶠ y in 𝓝[{y ∈ C | ∀ i, g i y ≤ 0}] x, ∃ a, F a x ≤ F a y)
    (hF : ∀ a, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F a) U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U) :
    ∃ (l : o → ℝ) (r : ι → ℝ) (ξ : o → StrongDual ℝ E) (η : ι → StrongDual ℝ E),
      (∀ a, 0 ≤ l a) ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ ∑ a, l a + ∑ i, r i = 1 ∧
        (∀ a, ξ a ∈ clarkeSubdifferentialDual (F a) x) ∧
          (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
            -(∑ a, l a • ξ a + ∑ i, r i • η i) ∈ clarkeNormalConeDual C x := by
  obtain ⟨a₀, -⟩ := (mem_of_mem_nhdsWithin (show x ∈ {y ∈ C | ∀ i, g i y ≤ 0} from ⟨hx, hgx⟩) hmin)
  have : Nonempty (o ⊕ ι) := ⟨.inl a₀⟩
  set φ : o ⊕ ι → E → ℝ := Sum.elim (fun a y ↦ F a y + -F a x) g
  have hbdd : ∀ y, BddAbove (range fun c ↦ φ c y) := fun y ↦ (finite_range _).bddAbove
  have hsup : ⨆ c, φ c x = 0 := le_antisymm (ciSup_le (Sum.rec (fun a ↦ by simp [φ]) hgx))
    (le_ciSup_of_le (hbdd x) (.inl a₀) (by simp [φ]))
  have hmin' : IsLocalMinOn (fun y ↦ ⨆ c, φ c y) C x := by
    filter_upwards [eventually_nhdsWithin_iff.2 ((eventually_nhdsWithin_iff.1 hmin).mono
      fun y hy hyC hyg ↦ hy ⟨hyC, hyg⟩)] with y hy
    rw [hsup]
    by_contra! hneg
    have hlt : ∀ c, φ c y < 0 := fun c ↦ (le_ciSup (hbdd y) c).trans_lt hneg
    obtain ⟨a, ha⟩ := hy fun i ↦ (hlt (.inr i)).le
    have := hlt (.inl a)
    simp only [φ, Sum.elim_inl] at this
    linarith
  have hφ : ∀ c, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (φ c) U := Sum.rec (fun a ↦
    let ⟨K, U, hU, hK⟩ := hF a
    ⟨K, U, hU, fun y hy z hz ↦ by simpa [φ] using hK hy hz⟩) hg
  obtain ⟨μ, ξ, hμ, hμ1, hμ0, hξ, hN⟩ := IsLocalMinOn.exists_weights_dual_of_iSup hmin' hx hφ
  rw [Fintype.sum_sum_type] at hμ1 hN
  refine ⟨fun a ↦ μ (.inl a), fun i ↦ μ (.inr i), fun a ↦ ξ (.inl a), fun i ↦ ξ (.inr i),
    fun a ↦ hμ _, fun i ↦ hμ _, fun i ↦ ?_, hμ1, fun a ↦ ?_, fun i ↦ hξ (.inr i), hN⟩
  · rw [mul_eq_zero, or_iff_not_imp_right]
    exact fun hi ↦ hμ0 (.inr i) (by rwa [hsup])
  · have h1 := clarkeSubdifferentialDual_add_eq_of_hasStrictFDerivAt (f := F a)
      (hasStrictFDerivAt_const (-F a x) x)
    rw [Set.singleton_zero, add_zero] at h1
    exact h1 ▸ hξ (.inl a)

omit [Fintype κ] in
/-- **KKT conditions without equality constraints under a descent direction**, for any set `C` in
any normed space: some `v` in Clarke's tangent cone of `C` has `(g i)°(x; v) < 0` for all active
`i`. -/
theorem IsLocalMinOn.exists_kkt_dual_of_clarkeDeriv_neg {v : E}
    (hmin : IsLocalMinOn f {y ∈ C | ∀ i, g i y ≤ 0} x) (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hv : v ∈ clarkeTangentCone C x) (hgv : ∀ i, g i x = 0 → clarkeDeriv (g i) x v < 0) :
    ∃ (r : ι → ℝ) (ξ : StrongDual ℝ E) (η : ι → StrongDual ℝ E),
      (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ ξ ∈ clarkeSubdifferentialDual f x ∧
        (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
          -(ξ + ∑ i, r i • η i) ∈ clarkeNormalConeDual C x := by
  obtain ⟨l, r, ξ, η, hl, hr, hrg, hsum, hξ, hη, hN⟩ := exists_fritzJohn_dual_of_inequalities
    (F := fun _ : Unit ↦ f) hx hgx (Eventually.mono hmin fun _ hy ↦ ⟨(), hy⟩) (fun _ ↦ hf) hg
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hsum hN
  have hl0 : 0 < l () := (hl ()).lt_of_ne' fun h0 ↦ by
    have := eq_zero_of_clarkeDeriv_neg (ω := 0) hv hgv hr hrg hη rfl (by simpa [h0] using hN)
    simp [h0, this] at hsum
  refine ⟨(l ())⁻¹ • r, ξ (), η, fun i ↦ mul_nonneg (inv_nonneg.2 hl0.le) (hr i), fun i ↦ ?_,
    hξ _, hη, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, mul_assoc, hrg, mul_zero]
  · have := smul_mem_clarkeNormalConeDual hN (inv_nonneg.2 hl0.le)
    simpa [smul_add, Finset.smul_sum, smul_smul, hl0.ne'] using this

omit [Fintype κ] in
/-- **KKT conditions for a Lipschitz objective under Slater's condition**: `C` and the constraints
active at `x` are convex, and some point of `C` satisfies these constraints strictly. The objective
and the inactive constraints need only be Lipschitz near `x`, and `C` need not be closed. Convex
functions continuous at `x` satisfy `hg` by `ConvexAnalysis.ConvexOn.exists_lipschitzOnWith`. -/
theorem IsLocalMinOn.exists_kkt_dual_of_slater
    (hmin : IsLocalMinOn f {y ∈ C | ∀ i, g i y ≤ 0} x) (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) (hC : Convex ℝ C)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hconv : ∀ i, g i x = 0 → ConvexOn ℝ univ (g i))
    (hslater : ∃ z ∈ C, ∀ i, g i x = 0 → g i z < 0) :
    ∃ (r : ι → ℝ) (ξ : StrongDual ℝ E) (η : ι → StrongDual ℝ E),
      (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ ξ ∈ clarkeSubdifferentialDual f x ∧
        (∀ i, η i ∈ clarkeSubdifferentialDual (g i) x) ∧
          -(ξ + ∑ i, r i • η i) ∈ clarkeNormalConeDual C x := by
  obtain ⟨z, hz, hgz⟩ := hslater
  exact IsLocalMinOn.exists_kkt_dual_of_clarkeDeriv_neg hmin hx hgx hf hg
    (Convex.sub_mem_clarkeTangentCone hC (subset_closure hx) hz)
    fun i hi ↦ clarkeDeriv_sub_neg_of_convexOn (hconv i hi) (hg i) hi (hgz i hi)

end Dual

/-! ### Hilbert spaces -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {g : ι → H → ℝ} {h : κ → H → ℝ} {C : Set H} {x : H}

/-- **Fritz John conditions for several objectives** in Hilbert spaces, at a local weak Pareto point
`x`: no admissible `y` near `x` has `F a y < F a x` for all `a`. It is the separated form of
`ConvexAnalysis.exists_multiplier_of_eventually_exists_le`. -/
theorem exists_fritzJohn_of_eventually_exists_le {o : Type*} [Fintype o] {F : o → H → ℝ}
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hmin : ∀ᶠ y in 𝓝[{y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}] x, ∃ a, F a x ≤ F a y)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hF : ∀ a, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (F a) U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    ∃ (l : o → ℝ) (r : ι → ℝ) (s : κ → ℝ) (u₀ : o → H) (u : ι → H) (w : κ → H) (n : H),
      (∀ a, 0 ≤ l a) ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
        ∑ a, l a ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 ∧
          (∀ a, u₀ a ∈ clarkeSubdifferential (F a) x) ∧
            (∀ i, u i ∈ clarkeSubdifferential (g i) x) ∧
              (∀ j, w j ∈ clarkeSubdifferential (h j) x) ∧ n ∈ clarkeNormalCone C x ∧
                ∑ a, l a • u₀ a + ∑ i, r i • u i + ∑ j, s j • w j + n = 0 := by
  obtain ⟨l, r, s, ξ, η, ζ, hl, hr, hrg, hsum, hξ, hη, hζ, hN⟩ :=
    exists_fritzJohn_dual_of_eventually_exists_le hx hgx hhx hmin hC hF hg hh
  exact ⟨l, r, s, _, _, _, _, hl, hr, hrg, hsum,
    fun a ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hξ a),
    fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hη i),
    fun j ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hζ j),
    toDual_symm_mem_clarkeNormalCone_iff.2 hN,
    by simp [map_sum]⟩

/-- **Fritz John conditions for Lipschitz data** in Hilbert spaces: at a local minimizer `x` of `f`
over `y ∈ C` with `g i y ≤ 0` and `h j y = 0` there are multipliers `l ≥ 0`, `r ≥ 0` with `r i * g i
x = 0`, and `s`, together of Euclidean norm `1`, generalized gradients `u₀`, `u i`, `w j` of `f`, `g
i`, `h j` at `x` and a normal vector `n ∈ N_C x` with `l • u₀ + ∑ r i • u i + ∑ s j • w j + n = 0`.
For a closed set `C` the hypothesis `hC` is `ConvexAnalysis.IsClosed.exists_isComplete_inter`. -/
theorem IsLocalMinOn.exists_fritzJohn
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U) :
    ∃ (l : ℝ) (r : ι → ℝ) (s : κ → ℝ) (u₀ : H) (u : ι → H) (w : κ → H) (n : H),
      0 ≤ l ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧
        l ^ 2 + ∑ i, r i ^ 2 + ∑ j, s j ^ 2 = 1 ∧ u₀ ∈ clarkeSubdifferential f x ∧
          (∀ i, u i ∈ clarkeSubdifferential (g i) x) ∧
            (∀ j, w j ∈ clarkeSubdifferential (h j) x) ∧ n ∈ clarkeNormalCone C x ∧
              l • u₀ + ∑ i, r i • u i + ∑ j, s j • w j + n = 0 := by
  obtain ⟨l, r, s, u₀, u, w, n, hl, hr, hrg, hsum, hu₀, hu, hw, hn, h0⟩ :=
    exists_fritzJohn_of_eventually_exists_le (F := fun _ : Unit ↦ f) hx hgx hhx
      (Eventually.mono hmin fun _ hy ↦ ⟨(), hy⟩) hC (fun _ ↦ hf) hg hh
  exact ⟨l (), r, s, u₀ (), u, w, n, hl _, hr, hrg, by simpa using hsum, hu₀ _, hu, hw, hn,
    by simpa using h0⟩

/-- **KKT conditions for Lipschitz data** in Hilbert spaces: the Fritz John conditions
`ConvexAnalysis.IsLocalMinOn.exists_fritzJohn` with `l = 1`, if there is no abnormal multiplier for
arbitrarily large `k`. The sufficient conditions give this for every `k ≥ 0`; with them use
`ConvexAnalysis.IsLocalMinOn.exists_kkt_of_forall_nonneg`. If the qualification is known for one `k`
only, use `ConvexAnalysis.IsLocalMinOn.exists_isClarkeMultiplier_one`. -/
theorem IsLocalMinOn.exists_kkt
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∃ᶠ k in atTop, NoAbnormalMultiplierAt g h C k x) :
    ∃ (r : ι → ℝ) (s : κ → ℝ) (u₀ : H) (u : ι → H) (w : κ → H) (n : H),
      (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ u₀ ∈ clarkeSubdifferential f x ∧
        (∀ i, u i ∈ clarkeSubdifferential (g i) x) ∧
          (∀ j, w j ∈ clarkeSubdifferential (h j) x) ∧ n ∈ clarkeNormalCone C x ∧
            u₀ + ∑ i, r i • u i + ∑ j, s j • w j + n = 0 := by
  obtain ⟨r, s, ξ, η, ζ, hr, hrg, hξ, hη, hζ, hN⟩ :=
    IsLocalMinOn.exists_kkt_dual hmin hx hgx hhx hC hf hg hh hcq
  exact ⟨r, s, _, _, _, _, hr, hrg, toDual_symm_mem_clarkeSubdifferential_iff.2 hξ,
    fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hη i),
    fun j ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hζ j),
    toDual_symm_mem_clarkeNormalCone_iff.2 hN,
    by simp [map_sum]⟩

/-- **KKT conditions for Lipschitz data** in Hilbert spaces, with the constraint qualification for
all `k ≥ 0`. This is the form for the sufficient conditions
`ConvexAnalysis.noAbnormalMultiplierAt_of_forall`, `..._of_clarkeDeriv_neg`, `..._of_zero_notMem`,
`..._of_slater` and `..._of_mfcq`: for example `hcq` is `fun k hk ↦ noAbnormalMultiplierAt_of_mfcq
hk …`. -/
theorem IsLocalMinOn.exists_kkt_of_forall_nonneg
    (hmin : IsLocalMinOn f {y ∈ C | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0) (hhx : ∀ j, h j x = 0)
    (hC : ∃ V ∈ 𝓝 x, IsComplete (C ∩ V))
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∀ k, 0 ≤ k → NoAbnormalMultiplierAt g h C k x) :
    ∃ (r : ι → ℝ) (s : κ → ℝ) (u₀ : H) (u : ι → H) (w : κ → H) (n : H),
      (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ u₀ ∈ clarkeSubdifferential f x ∧
        (∀ i, u i ∈ clarkeSubdifferential (g i) x) ∧
          (∀ j, w j ∈ clarkeSubdifferential (h j) x) ∧ n ∈ clarkeNormalCone C x ∧
            u₀ + ∑ i, r i • u i + ∑ j, s j • w j + n = 0 :=
  IsLocalMinOn.exists_kkt hmin hx hgx hhx hC hf hg hh
    ((eventually_ge_atTop 0).mono hcq).frequently

/-- **The separated constraint qualification** in Hilbert spaces, for
`ConvexAnalysis.noAbnormalMultiplierAt_of_forall`: there is no abnormal multiplier if
`∑ r i • u i + ∑ s j • w j + n = 0` with `r ≥ 0`, `r i * g i x = 0`, generalized gradients `u i`,
`w j` of the constraints and `n ∈ N_C x` implies `r = 0` and `s = 0`. -/
theorem noAbnormalMultiplierAt_of_forall_add_eq_zero {k : ℝ} (hk : 0 ≤ k) (hx : x ∈ C)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hh : ∀ j, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (h j) U)
    (hcq : ∀ (r : ι → ℝ) (s : κ → ℝ) (u : ι → H) (w : κ → H), ∀ n ∈ clarkeNormalCone C x,
      (∀ i, 0 ≤ r i) → (∀ i, r i * g i x = 0) → (∀ i, u i ∈ clarkeSubdifferential (g i) x) →
        (∀ j, w j ∈ clarkeSubdifferential (h j) x) →
          ∑ i, r i • u i + ∑ j, s j • w j + n = 0 → r = 0 ∧ s = 0) :
    NoAbnormalMultiplierAt g h C k x :=
  noAbnormalMultiplierAt_of_forall hk hx hg hh fun r s _ _ hr hrg hη hζ hN ↦
    hcq r s _ _ _ (toDual_symm_mem_clarkeNormalCone_iff.2 hN) hr hrg
      (fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hη i))
      (fun j ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hζ j)) (by simp [map_sum])

omit [Fintype κ] in
/-- **Stationarity for minimax problems over a set** in Hilbert spaces: at a local minimizer `x`
over any set `C` of the maximum of finitely many functions `φ i` Lipschitz near `x` there are
weights `μ i ≥ 0` with sum `1`, zero at the inactive indices, `u i ∈ ∂_C (φ i) x` and `n ∈ N_C x`
with `∑ μ i • u i + n = 0`. -/
theorem IsLocalMinOn.exists_weights_of_iSup [Nonempty ι] {φ : ι → H → ℝ}
    (hmin : IsLocalMinOn (fun y ↦ ⨆ i, φ i y) C x) (hx : x ∈ C)
    (hφ : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (φ i) U) :
    ∃ (μ : ι → ℝ) (u : ι → H) (n : H), (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
      (∀ i, φ i x ≠ ⨆ j, φ j x → μ i = 0) ∧ (∀ i, u i ∈ clarkeSubdifferential (φ i) x) ∧
        n ∈ clarkeNormalCone C x ∧ ∑ i, μ i • u i + n = 0 := by
  obtain ⟨μ, ξ, hμ, hμ1, hμ0, hξ, hN⟩ := IsLocalMinOn.exists_weights_dual_of_iSup hmin hx hφ
  exact ⟨μ, _, _, hμ, hμ1, hμ0, fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hξ i),
    toDual_symm_mem_clarkeNormalCone_iff.2 hN, by simp [map_sum]⟩

omit [Fintype κ] in
/-- **Fritz John conditions without equality constraints** in Hilbert spaces, for any set `C`: the
multipliers have sum `1`. -/
theorem IsLocalMinOn.exists_fritzJohn_of_inequalities
    (hmin : IsLocalMinOn f {y ∈ C | ∀ i, g i y ≤ 0} x) (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U) :
    ∃ (l : ℝ) (r : ι → ℝ) (u₀ : H) (u : ι → H) (n : H),
      0 ≤ l ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ l + ∑ i, r i = 1 ∧
        u₀ ∈ clarkeSubdifferential f x ∧ (∀ i, u i ∈ clarkeSubdifferential (g i) x) ∧
          n ∈ clarkeNormalCone C x ∧ l • u₀ + ∑ i, r i • u i + n = 0 := by
  obtain ⟨l, r, ξ, η, hl, hr, hrg, hsum, hξ, hη, hN⟩ := exists_fritzJohn_dual_of_inequalities
    (F := fun _ : Unit ↦ f) hx hgx (Eventually.mono hmin fun _ hy ↦ ⟨(), hy⟩) (fun _ ↦ hf) hg
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hsum hN
  exact ⟨l (), r, _, _, _, hl _, hr, hrg, hsum, toDual_symm_mem_clarkeSubdifferential_iff.2 (hξ ()),
    fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hη i),
    toDual_symm_mem_clarkeNormalCone_iff.2 hN,
    by simp [map_sum]⟩

omit [Fintype κ] in
/-- **KKT conditions without equality constraints under a descent direction** in Hilbert spaces, for
any set `C`: some `v` in Clarke's tangent cone of `C` has `(g i)°(x; v) < 0` for all active `i`. -/
theorem IsLocalMinOn.exists_kkt_of_clarkeDeriv_neg {v : H}
    (hmin : IsLocalMinOn f {y ∈ C | ∀ i, g i y ≤ 0} x) (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hv : v ∈ clarkeTangentCone C x) (hgv : ∀ i, g i x = 0 → clarkeDeriv (g i) x v < 0) :
    ∃ (r : ι → ℝ) (u₀ : H) (u : ι → H) (n : H),
      (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ u₀ ∈ clarkeSubdifferential f x ∧
        (∀ i, u i ∈ clarkeSubdifferential (g i) x) ∧ n ∈ clarkeNormalCone C x ∧
          u₀ + ∑ i, r i • u i + n = 0 := by
  obtain ⟨r, ξ, η, hr, hrg, hξ, hη, hN⟩ :=
    IsLocalMinOn.exists_kkt_dual_of_clarkeDeriv_neg hmin hx hgx hf hg hv hgv
  exact ⟨r, _, _, _, hr, hrg, toDual_symm_mem_clarkeSubdifferential_iff.2 hξ,
    fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hη i),
    toDual_symm_mem_clarkeNormalCone_iff.2 hN, by simp [map_sum]⟩

omit [Fintype κ] in
/-- **KKT conditions for a Lipschitz objective under Slater's condition** in Hilbert spaces: `C` and
the constraints active at `x` are convex, and some point of `C` satisfies these constraints
strictly. The objective and the inactive constraints need only be Lipschitz near `x`; convex
functions continuous at `x` are, by `ConvexAnalysis.ConvexOn.exists_lipschitzOnWith`. For a convex
objective see `ConvexAnalysis.exists_kkt_of_isMinOn_of_convex`. -/
theorem IsLocalMinOn.exists_kkt_of_slater
    (hmin : IsLocalMinOn f {y ∈ C | ∀ i, g i y ≤ 0} x) (hx : x ∈ C) (hgx : ∀ i, g i x ≤ 0)
    (hf : ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) (hC : Convex ℝ C)
    (hg : ∀ i, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (g i) U)
    (hconv : ∀ i, g i x = 0 → ConvexOn ℝ univ (g i))
    (hslater : ∃ z ∈ C, ∀ i, g i x = 0 → g i z < 0) :
    ∃ (r : ι → ℝ) (u₀ : H) (u : ι → H) (n : H),
      (∀ i, 0 ≤ r i) ∧ (∀ i, r i * g i x = 0) ∧ u₀ ∈ clarkeSubdifferential f x ∧
        (∀ i, u i ∈ clarkeSubdifferential (g i) x) ∧ n ∈ clarkeNormalCone C x ∧
          u₀ + ∑ i, r i • u i + n = 0 := by
  obtain ⟨r, ξ, η, hr, hrg, hξ, hη, hN⟩ :=
    IsLocalMinOn.exists_kkt_dual_of_slater hmin hx hgx hf hC hg hconv hslater
  exact ⟨r, _, _, _, hr, hrg, toDual_symm_mem_clarkeSubdifferential_iff.2 hξ,
    fun i ↦ toDual_symm_mem_clarkeSubdifferential_iff.2 (hη i),
    toDual_symm_mem_clarkeNormalCone_iff.2 hN,
    by simp [map_sum]⟩

end Hilbert

/-! ### Relation to the smooth theory -/

section Smooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {E : Set ι} [DecidablePred (· ∈ E)] {f : H → ℝ} {c : ι → H → ℝ} {x : H} {k : ℝ}

/-- **Translation to the smooth theory**: for data strictly differentiable at `x`, `lam` is a KKT
multiplier for the constraints `c i = 0` (`i ∈ E`) and `c i ≥ 0` (`i ∉ E`) if and only if `x` is
feasible and `(1, lam, -lam)` is a multiplier for `-c i ≤ 0` and `c j = 0`. The sign at the
equalities changes, since `ConvexAnalysis.nlpLagrangian` subtracts the constraints. -/
theorem isKKTPoint_iff_isClarkeMultiplier {lam : ι → ℝ}
    (hf : HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hc : ∀ i, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x) :
    IsKKTPoint E f c x lam ↔ x ∈ feasibleSet E c ∧
      IsClarkeMultiplier f (fun i : {i // i ∉ E} ↦ -c i) (fun j : {i // i ∈ E} ↦ c j) univ k x
        1 (fun i ↦ lam i) (fun j ↦ -lam j) := by
  have e : clarkeLagrangian f (fun i : {i // i ∉ E} ↦ -c i) (fun j : {i // i ∈ E} ↦ c j) univ k
      1 (fun i ↦ lam i) (fun j ↦ -lam j) = f - ∑ i, lam i • c i := by
    ext y
    have := Fintype.sum_subtype_add_sum_subtype (· ∈ E) fun i ↦ lam i * c i y
    simp only [clarkeLagrangian_apply, infDist_zero_of_mem (mem_univ y), Pi.neg_apply,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg, neg_mul,
      Finset.sum_neg_distrib, ← this]
    ring
  have hL : HasStrictFDerivAt (f - ∑ i, lam i • c i)
      (fderiv ℝ f x - ∑ i, lam i • fderiv ℝ (c i) x) x :=
    hf.sub (HasStrictFDerivAt.sum fun i _ ↦ (hc i).const_smul (lam i))
  have hgrad : gradient f x = ∑ i, lam i • gradient (c i) x ↔
      (0 : StrongDual ℝ H) = fderiv ℝ f x - ∑ i, lam i • fderiv ℝ (c i) x := by
    rw [eq_comm (a := (0 : StrongDual ℝ H)), sub_eq_zero, ← (toDual ℝ H).symm.injective.eq_iff]
    simp [gradient, map_sum]
  constructor
  · intro H
    refine ⟨H.1, zero_le_one, fun i ↦ H.3 i i.2, fun i ↦ ?_, ?_⟩
    · rw [Pi.neg_apply, mul_neg, H.4, neg_zero]
    · rw [e, clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt hL, mem_singleton_iff]
      exact hgrad.1 H.2
  · rintro ⟨hx, H⟩
    have h4 := H.4
    rw [e, clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt hL, mem_singleton_iff] at h4
    refine ⟨hx, hgrad.2 h4, fun i hi ↦ H.2 ⟨i, hi⟩, fun i ↦ ?_⟩
    by_cases hi : i ∈ E
    · rw [hx.1 i hi, mul_zero]
    · simpa using H.3 ⟨i, hi⟩

/-- The Mangasarian–Fromovitz condition `ConvexAnalysis.MFCQAt` of the smooth theory excludes
abnormal multipliers, for constraints strictly differentiable at `x`. -/
theorem MFCQAt.noAbnormalMultiplierAt (hM : MFCQAt E c x) (hk : 0 ≤ k)
    (hc : ∀ i, HasStrictFDerivAt (c i) (fderiv ℝ (c i) x) x) :
    NoAbnormalMultiplierAt (fun i : {i // i ∉ E} ↦ -c i) (fun j : {i // i ∈ E} ↦ c j) univ k
      x := by
  obtain ⟨hind, w, hwE, hwI⟩ := hM
  have hin : ∀ i, ⟪gradient (c i) x, w⟫_ℝ = fderiv ℝ (c i) x w := fun i ↦ by
    rw [gradient, toDual_symm_apply]
  refine noAbnormalMultiplierAt_of_mfcq hk (fun i ↦ (hc i).neg) (fun j ↦ hc j) ?_
    ⟨w, fun i hi ↦ ?_, fun j ↦ by rw [← hin, hwE j j.2]⟩
  · rw [Fintype.linearIndependent_iff] at hind ⊢
    intro s hs
    refine hind s ?_
    have := congrArg (toDual ℝ H).symm hs
    simpa [map_sum, gradient] using this
  · rw [neg_apply, ← hin, Left.neg_neg_iff]
    exact hwI i i.2 (by simpa using hi)

end Smooth

/-! ### Counterexamples -/

/-- **The multiplier of the objective can be forced to be `0`**: for the minimization of `y` subject
to `y ^ 2 = 0` on the real line, `(l, r, s)` is a multiplier at the solution `0` if and only if `l =
0`. So the qualification in `ConvexAnalysis.IsLocalMinOn.exists_isClarkeMultiplier_one` cannot be
dropped. -/
theorem isClarkeMultiplier_sq_iff {k l : ℝ} {r : Empty → ℝ} {s : Unit → ℝ} :
    IsClarkeMultiplier (fun y : ℝ ↦ y) (fun _ : Empty ↦ 0) (fun _ : Unit ↦ fun y ↦ y ^ 2) univ k 0
      l r s ↔ l = 0 := by
  have e : clarkeLagrangian (fun y : ℝ ↦ y) (fun _ : Empty ↦ 0) (fun _ : Unit ↦ fun y ↦ y ^ 2)
      univ k l r s = fun y ↦ l * y + s () * y ^ 2 := by
    ext y
    simp [clarkeLagrangian_apply, infDist_zero_of_mem (mem_univ y)]
  have hd : HasStrictDerivAt (fun y : ℝ ↦ l * y + s () * y ^ 2) l 0 := by
    exact (((hasStrictDerivAt_id (0 : ℝ)).const_mul l).add
      (((hasStrictDerivAt_id (0 : ℝ)).pow 2).const_mul (s ()))).congr_deriv (by simp)
  have h0 : (0 : StrongDual ℝ ℝ) ∈ clarkeSubdifferentialDual (fun y : ℝ ↦ l * y + s () * y ^ 2) 0 ↔
      l = 0 := by
    rw [clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt hd.hasStrictFDerivAt,
      mem_singleton_iff, ContinuousLinearMap.ext_ring_iff]
    simp [eq_comm]
  refine ⟨fun H ↦ h0.1 (e ▸ H.4), fun hl ↦ ⟨hl.ge, isEmptyElim, isEmptyElim, ?_⟩⟩
  rw [e]
  exact h0.2 hl

/-- **Completeness cannot be dropped in the multiplier rule**: for `C = {0} ∪ {p | p.2 ≠ 0}` in the
plane, `0` is the only point of `C` with `p.2 = 0`, so it minimizes `p.1` there. But `C` is dense,
hence `N_C 0 = {0}`, and both forms of the Fritz John conditions hold only for the multiplier
`0`. -/
theorem eq_zero_of_fritzJohn_of_not_isComplete {C : Set (ℝ × ℝ)}
    (hC : C = {p | p = 0 ∨ p.2 ≠ 0}) :
    IsLocalMinOn Prod.fst {p ∈ C | (∀ _ : Empty, (0 : ℝ) ≤ 0) ∧ ∀ _ : Unit, p.2 = 0} 0 ∧
      (∀ l s : ℝ, -(l • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ) ∈
        clarkeNormalConeDual C 0 → l = 0 ∧ s = 0) ∧
      ∀ k l r s, IsClarkeMultiplier Prod.fst (fun _ : Empty ↦ 0) (fun _ : Unit ↦ Prod.snd) C k 0
        l r s → l = 0 ∧ s = 0 := by
  have h0 : (0 : ℝ × ℝ) ∈ C := by simp [hC]
  have hd : Dense C := ((dense_compl_singleton (0 : ℝ)).preimage isOpenMap_snd).mono fun p hp ↦ by
    rw [hC]
    exact .inr hp
  have key : ∀ l s : ℝ, l • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ = 0 →
      l = 0 ∧ s = 0 := fun l s h ↦
    ⟨by simpa using congrArg (· (1, 0)) h, by simpa using congrArg (· (0, 1)) h⟩
  refine ⟨eventually_nhdsWithin_of_forall fun p hp ↦ ?_, fun l s h ↦ ?_, fun k l r s H ↦ ?_⟩
  · have h1 := hp.1
    rw [hC] at h1
    rw [h1.resolve_right (not_not.2 (hp.2.2 ()))]
  · rw [← clarkeNormalConeDual_closure h0, hd.closure_eq, clarkeNormalConeDual_univ,
      mem_singleton_iff, neg_eq_zero] at h
    exact key l s h
  · have e : clarkeLagrangian Prod.fst (fun _ : Empty ↦ 0) (fun _ : Unit ↦ Prod.snd) C k l r s =
        ⇑(l • ContinuousLinearMap.fst ℝ ℝ ℝ + s () • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      ext p
      simp [clarkeLagrangian_apply, infDist_zero_of_mem_closure (hd p)]
    have h4 := H.4
    rw [e, clarkeSubdifferentialDual_eq_singleton_of_hasStrictFDerivAt
      (ContinuousLinearMap.hasStrictFDerivAt _), mem_singleton_iff] at h4
    obtain ⟨h1, h2⟩ := key l (s ()) h4.symm
    exact ⟨h1, funext fun _ ↦ h2⟩

/-- **The constraint qualification is not monotone in `k`**: for `C = {0}` and the constraint
`-|y| + y / 2 ≤ 0` on the real line there is no abnormal multiplier at `0` if and only if
`1 / 2 < k < 3 / 2`. -/
theorem noAbnormalMultiplierAt_neg_abs_iff {k : ℝ} :
    NoAbnormalMultiplierAt (fun _ : Unit ↦ fun y : ℝ ↦ -|y| + y / 2) (fun _ : Empty ↦ 0) {0} k 0 ↔
      1 / 2 < k ∧ k < 3 / 2 := by
  have hL : LipschitzOnWith 1 (fun y : ℝ ↦ |y|) univ := lipschitzWith_one_norm.lipschitzOnWith
  set ℓ : StrongDual ℝ ℝ := (1 / 2 : ℝ) • .id ℝ ℝ with hℓ
  have hmem : (0 : StrongDual ℝ ℝ) ∈
      clarkeSubdifferentialDual ((k - 1) • (fun y : ℝ ↦ |y|) + ⇑ℓ) 0 ↔ 1 / 2 ≤ |k - 1| := by
    rw [clarkeSubdifferentialDual_add_eq_of_hasStrictFDerivAt ℓ.hasStrictFDerivAt,
      clarkeSubdifferentialDual_const_smul univ_mem hL,
      clarkeSubdifferentialDual_eq_of_convexOn (f := fun y : ℝ ↦ |y|)
        (convexOn_norm (E := ℝ) convex_univ) continuous_abs.continuousAt]
    constructor
    · rintro ⟨_, ⟨ξ, hξ, rfl⟩, _, rfl, h⟩
      have h1 : (k - 1) * ξ 1 + 1 / 2 = 0 := by simpa [hℓ] using congrArg (· (1 : ℝ)) h
      have h2 : ξ 1 ≤ 1 := by simpa using hξ 1
      have h3 : -ξ 1 ≤ 1 := by simpa using hξ (-1)
      have h4 : |k - 1| * |ξ 1| = 1 / 2 := by
        rw [← abs_mul, show (k - 1) * ξ 1 = -(1 / 2) by linarith, abs_neg, abs_of_pos one_half_pos]
      nlinarith [abs_le.2 ⟨by linarith, h2⟩, abs_nonneg (k - 1)]
    · intro h
      have hk : k - 1 ≠ 0 := fun h0 ↦ by norm_num [h0] at h
      refine ⟨_, ⟨(-(1 / 2) / (k - 1)) • .id ℝ ℝ, fun v ↦ ?_, rfl⟩, ℓ, rfl, ?_⟩
      · have h1 : |-(1 / 2) / (k - 1)| ≤ 1 := by
          rw [abs_div, abs_neg, abs_of_pos one_half_pos]
          exact div_le_one_of_le₀ h (abs_nonneg _)
        have h2 := (le_abs_self (-(1 / 2) / (k - 1) * v)).trans_eq (abs_mul _ _)
        simpa using h2.trans (mul_le_of_le_one_left (abs_nonneg v) h1)
      · ext
        simp only [hℓ, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply, zero_apply]
        field_simp
        norm_num
  have e : ∀ (r : Unit → ℝ) (s : Empty → ℝ), r () = 1 →
      ∑ i, r i • (fun y : ℝ ↦ -|y| + y / 2) + ∑ j, s j • (0 : ℝ → ℝ) + k • (infDist · {0}) =
        (k - 1) • (fun y : ℝ ↦ |y|) + ⇑ℓ := fun r s hr ↦ by
    ext y
    simp [hr, hℓ]
    ring
  have hk : 1 / 2 < k ∧ k < 3 / 2 ↔ ¬1 / 2 ≤ |k - 1| := by
    rw [not_le, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [noAbnormalMultiplierAt_iff_forall_unit, hk, ← hmem]
  constructor
  · intro H
    have := H (fun _ ↦ 1) 0 (fun _ ↦ zero_le_one) (by simp) (by simp)
    rwa [e _ _ rfl] at this
  · intro H r s hr _ hrs
    have h1 : r () = 1 := (pow_eq_one_iff_of_nonneg (hr ()) two_ne_zero).1 (by simpa using hrs)
    rwa [e _ _ h1]

end ConvexAnalysis
