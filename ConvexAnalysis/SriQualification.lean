/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ConjugateCalculus
public import ConvexAnalysis.GeneralizedInteriors
public import ConvexAnalysis.WeakConvergence
public import ConvexAnalysis.FenchelMoreau
public import ConvexAnalysis.FiniteSum
public import ConvexAnalysis.Polar

/-!
# The `sri` qualification: Attouch–Brézis and Fenchel–Rockafellar in general form

Conjugate and subdifferential calculus for convex lower semicontinuous functions on real Hilbert
spaces under the qualification `0 ∈ sri (dom g - A (dom f))` of [BC, Chapters 15, 16][BC], with
the strong relative interior of `ConvexAnalysis.GeneralizedInteriors`: strong Fenchel–Rockafellar
duality, the conjugate of `f + g ∘ A`, the Attouch–Brézis theorem `(f + g)* = f* □ g*`, the sum
and chain rules for subdifferentials, and their consequences. The files
`ConvexAnalysis.FenchelRockafellar`, `ConvexAnalysis.ConjugateCalculus` and
`ConvexAnalysis.SumRule` prove the same results under the continuity condition "`g` bounded
above near a point of `A (dom f)`", which needs no lower semicontinuity.

## Main statements

* **Strong Fenchel–Rockafellar duality** [BC, Theorem 15.23][BC]:
  `exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior`
  says that for convex lower semicontinuous `f : H → EReal`, `g : K → EReal` and a bounded
  linear map `A` with `0 ∈ sri (dom g - A (dom f))`, some `w` has
  `-f* (A† w) - g* (-w) = inf_x f x + g (A x)`; the core case [BC, Proposition 15.22][BC] is
  `ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_core`, Fenchel
  duality (`A = id`, [BC, Proposition 15.13][BC]) is
  `ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_of_zero_mem_strongRelativeInterior`,
  and duality for the minimization over a closed convex cone [BC, Corollary 15.14][BC] is
  `exists_neg_fenchelConjugate_eq_iInf_of_zero_mem_strongRelativeInterior_sub_cone`.
* `ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior`:
  the **conjugate of `f + g ∘ A`** with attainment, `(f + g ∘ A)* u = f* (u - A† w) + g* w`
  [BC, Theorem 15.27 (i)][BC], and the conjugate of a composition with attainment
  [BC, Corollary 15.28 (i)][BC]
  (`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_zero_mem_strongRelativeInterior`,
  `ConvexAnalysis.fenchelConjugate_comp_eq_iInf_of_zero_mem_strongRelativeInterior`).
* `ConvexAnalysis.fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_strongRelativeInterior`:
  the **Attouch–Brézis theorem** [BC, Theorem 15.3][BC], `(f + g)* = f* □ g*` under
  `0 ∈ sri (dom f - dom g)`, with an exact infimal convolution
  (`ConvexAnalysis.exists_fenchelConjugate_add_eq_add_of_zero_mem_strongRelativeInterior`); the
  core case [BC, Proposition 15.2][BC] is
  `ConvexAnalysis.fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_core` (with attainment
  `ConvexAnalysis.exists_fenchelConjugate_add_eq_add_of_zero_mem_core`).
* `ConvexAnalysis.infimalConvolution_eq_fenchelConjugate_add_of_zero_mem_strongRelativeInterior`:
  `f □ g = (f* + g*)*` if `0 ∈ sri (dom f* - dom g*)`, and the infimal convolution is exact
  (`ConvexAnalysis.exists_infimalConvolution_eq_add_of_zero_mem_strongRelativeInterior`)
  [BC, Proposition 15.7 (i)][BC].
* `ConvexAnalysis.subdifferential_add_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior`:
  the **sum rule with a linear map** `∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))`
  [BC, Theorem 16.47 (i)][BC]; the chain rule [BC, Corollary 16.53 (i)][BC]
  (`ConvexAnalysis.subdifferential_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior`)
  and the optimality condition
  `ConvexAnalysis.isMinOn_add_comp_iff_of_zero_mem_strongRelativeInterior`.
* `ConvexAnalysis.subdifferential_add_of_zero_mem_strongRelativeInterior`: the **sum rule**
  `∂(f + g) = ∂f + ∂g` under `0 ∈ sri (dom f - dom g)` [BC, Corollary 16.48 (i)][BC], and in
  finite dimension under `ri dom f ∩ ri dom g ≠ ∅` [BC, Corollary 16.48 (iv)][BC]
  (`ConvexAnalysis.subdifferential_add_of_intrinsicInterior`); for `m` functions
  [BC, Corollary 16.50 (i), (v)][BC]
  (`ConvexAnalysis.subdifferential_sum_range_of_zero_mem_strongRelativeInterior`,
  `ConvexAnalysis.subdifferential_sum_range_of_intrinsicInterior`).
* `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_mem_strongRelativeInterior` (in finite
  dimension `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_mem_intrinsicInterior`):
  `sri (dom f) ⊆ dom ∂f` for convex lower semicontinuous `f` that never takes the value `⊥`
  [BC, Corollary 16.49][BC].
* The qualification is tight: it cannot be weakened to a closed conical hull of
  `dom f - dom g` (`ConvexAnalysis.exists_fenchelConjugate_add_ne_infimalConvolution`,
  [BC, Remark 15.4 (i)][BC]), and lower semicontinuity cannot be dropped, even under the core
  condition (`exists_fenchelConjugate_add_ne_infimalConvolution_of_not_finiteDimensional`,
  [BC, Remark 15.4 (iii)][BC]).

## Implementation notes

The proof of strong duality differs from [BC]. [BC] proves the core case of the Attouch–Brézis
theorem first (Proposition 15.2, by the uniform boundedness principle, weak compactness and the
Fenchel–Moreau theorem), derives the core case of Fenchel–Rockafellar duality from it
(Proposition 15.22), and then restricts `f` and `g` to closed subspaces after a translation
(Theorems 15.3 and 15.23). Here the value function `v y = inf_x f x + g (A x + y)` carries the
argument: it is convex (`ConvexAnalysis.ConvexFun.iInf_prodMk`, [BC, Proposition 8.35][BC]), its
domain is `D = dom g - A (dom f)`, and it is `⊤` outside the closed subspace `V = cl span D`.
The qualification says that `0` lies in the core of `D` within `V`
(`ConvexAnalysis.zero_mem_strongRelativeInterior_iff_zero_mem_core`), so the increasing closed
convex sets `{y ∈ V | ∃ x, ‖x‖ ≤ n, f x ≤ n, g (A x + y) ≤ n}` (closed by weak compactness of
balls and weak lower semicontinuity of `f` and `g`), whose union is `D`, absorb every vector of
`V`. By Baire's theorem (`ConvexAnalysis.exists_zero_mem_interior_of_monotone`, which extends
[BC, Proposition 6.12 (ii)][BC] to increasing sequences) one of them is a neighborhood of `0` in
`V`: `v` is bounded above near `0` in the Hilbert space `V`. A subgradient `w ∈ V` of `v` at
`0` (`ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_eventually_le`) solves the dual
problem. No translation, no restriction of `f` or `g` and no conjugate of a restriction
([BC, Proposition 13.23][BC]) is needed. The conjugate of `f + g ∘ A` follows by
tilting `f` (`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_exists_dual`, shared with
the continuity form, as is the step to `g ∘ A`,
`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_exists_add`), and the sum rule from strong
duality for the tilted problem with the primal–dual optimality conditions
(`ConvexAnalysis.hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq`), as [BC] derives
Theorem 16.47 from Theorem 15.27 and Proposition 16.42.

The two families of results relate as follows. The results here need lower semicontinuity, and
their qualification is weaker: if `g` is bounded above near `A x₀` for some `x₀ ∈ dom f`, then
`0 ∈ sri (dom g - A (dom f))`
(`ConvexAnalysis.zero_mem_strongRelativeInterior_effectiveDomain_sub_image_of_eventually_le`,
[BC, Proposition 15.24 (vii)][BC]), so for lower semicontinuous functions the theorems here
imply those of `ConvexAnalysis.FenchelRockafellar`, `ConvexAnalysis.ConjugateCalculus` and
`ConvexAnalysis.SumRule`; the latter hold without lower semicontinuity. The other sufficient
conditions of [BC, Proposition 15.24][BC] and [BC, Proposition 15.5][BC] are the cases
`C = dom f`, `D = dom g` of [BC, Proposition 6.19][BC] in `ConvexAnalysis.GeneralizedInteriors`.
No properness is assumed where lower semicontinuity gives it: if the primal value is greater
than `⊥`, `f` and `g` never take the value `⊥`
(`ConvexAnalysis.ConvexFun.ne_bot_of_lowerSemicontinuous`).

Left out: the polyhedral cases (ii), (iii) of [BC, Theorems 15.27, 16.47][BC] and
[BC, Fact 15.25][BC] (they rest on [R]'s polyhedral theory); the rest of [BC, Proposition 15.7][BC]
and [BC, Corollary 15.8][BC]; [BC, Corollary 16.50 (ii)–(iv)][BC] ((ii), (iii) through closed
subspaces; (iv), `dom f_m ∩ ⋂_{i<m} int dom f_i ≠ ∅`, follows from
`ConvexAnalysis.subdifferential_sum` with the continuity of lower semicontinuous convex functions
on the interior of their domain, `ConvexAnalysis.ConvexFun.continuousAt_of_lowerSemicontinuous`,
and in finite dimension is `ConvexAnalysis.subdifferential_sum_of_mem_interior`);
[BC, Remark 15.4 (ii)][BC] (it needs closed subspaces with a non-closed sum); the `sri` form of
the optimality condition with a normal cone
(`ConvexAnalysis.isMinOn_iff_exists_mem_subdifferential_neg_mem_normalCone`). [R, Theorem 23.8][R]
proves the finite-dimensional sum rule without lower semicontinuity, and [R, Theorem 16.4][R] the
Attouch–Brézis theorem in `ℝⁿ` for `m` proper convex functions whose domains have a common
relative interior point, also without lower semicontinuity (so [BC, Remark 15.4 (iii)][BC] needs
infinite dimension); here lower semicontinuity is assumed as in [BC].

Mathlib (master, 2026-12-05) has no Fenchel conjugates, infimal convolutions or subdifferentials
of extended-valued functions, and no open pull request on the Attouch–Brézis theorem,
Fenchel–Rockafellar duality, the subdifferential sum rule, infimal convolution, conjugates of
sums or the strong relative interior (searched for these terms).

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Propositions 6.12, 6.19, 8.35 and 13.23, Sections 15.1,
  15.3, 15.4 and 16.4, Theorem 27.2.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 16.4 and
  23.8.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorem 3.18.

## Tags

Attouch–Brézis theorem, Fenchel–Rockafellar duality, strong relative interior, qualification
condition, conjugate of a sum, infimal convolution, sum rule, chain rule, value function
-/

public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

section Duality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {f : H → EReal} {g : K → EReal}

omit [CompleteSpace H] [CompleteSpace K] in
/-- The sets `{y | ∃ x, ‖x‖ ≤ r, f x ≤ r, g (A x + y) ≤ r}` of the Baire argument are convex. -/
private theorem convex_setOf_exists_norm_le (hf : ConvexFun f) (hg : ConvexFun g)
    (A : H →L[ℝ] K) (r : ℝ) :
    Convex ℝ {y : K | ∃ x, ‖x‖ ≤ r ∧ f x ≤ r ∧ g (A x + y) ≤ r} := by
  rintro y ⟨x, hxr, hfx, hgx⟩ y' ⟨x', hxr', hfx', hgx'⟩ a b ha hb hab
  refine ⟨a • x + b • x', ?_, ?_, ?_⟩
  · simpa [mem_closedBall_zero_iff] using (convex_closedBall (0 : H) r)
      (mem_closedBall_zero_iff.2 hxr) (mem_closedBall_zero_iff.2 hxr') ha hb hab
  · exact (hf.convex_setOf_le_coe r) hfx hfx' ha hb hab
  · have e : A (a • x + b • x') + (a • y + b • y') = a • (A x + y) + b • (A x' + y') := by
      simp only [map_add, map_smul, smul_add]
      abel
    rw [e]
    exact (hg.convex_setOf_le_coe r) hgx hgx' ha hb hab

omit [CompleteSpace K] in
/-- The sets `{y | ∃ x, ‖x‖ ≤ r, f x ≤ r, g (A x + y) ≤ r}` of the Baire argument are closed, by
weak compactness of the ball and weak lower semicontinuity of `f` and `g`. -/
private theorem isClosed_setOf_exists_norm_le (hf : ConvexFun f) (hg : ConvexFun g)
    (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K) (r : ℝ) :
    IsClosed {y : K | ∃ x, ‖x‖ ≤ r ∧ f x ≤ r ∧ g (A x + y) ≤ r} := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  obtain ⟨y', hy'C, hy'⟩ := mem_closure_iff_seq_limit.1 hy
  choose x hxr hfx hgx using hy'C
  have hbdd : Bornology.IsBounded (range x) := (Metric.isBounded_closedBall (x := (0 : H))
    (r := r)).subset (range_subset_iff.2 fun k ↦ mem_closedBall_zero_iff.2 (hxr k))
  obtain ⟨z, φ, hφ, hz⟩ := tendsto_toWeakSpace_subseq_of_isBounded hbdd
  have hAz : Tendsto (fun k ↦ toWeakSpace ℝ K (A (x (φ k)) + y' (φ k))) atTop
      (𝓝 (toWeakSpace ℝ K (A z + y))) := by
    have := (tendsto_toWeakSpace_map A hz).add
      (tendsto_toWeakSpace_of_tendsto (hy'.comp hφ.tendsto_atTop))
    simpa only [← map_add, Function.comp_apply] using this
  refine ⟨z, ?_, ?_, ?_⟩
  · exact mem_closedBall_zero_iff.1 (Convex.mem_of_tendsto_toWeakSpace (convex_closedBall 0 r)
      Metric.isClosed_closedBall hz
      (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.2 (hxr (φ k))))
  · exact Convex.mem_of_tendsto_toWeakSpace (hf.convex_setOf_le_coe r)
      (hflsc.isClosed_preimage (r : EReal)) hz (Eventually.of_forall fun k ↦ hfx (φ k))
  · exact Convex.mem_of_tendsto_toWeakSpace (hg.convex_setOf_le_coe r)
      (hglsc.isClosed_preimage (r : EReal)) hAz (Eventually.of_forall fun k ↦ hgx (φ k))

/-- **Strong Fenchel–Rockafellar duality under the `sri` qualification** [BC, Theorem 15.23][BC]:
for convex lower semicontinuous `f : H → EReal`, `g : K → EReal` and a bounded linear map `A`
with `0 ∈ sri (dom g - A (dom f))`, some `w` attains the primal value in the dual problem:
`-f* (A† w) - g* (-w) = inf_x f x + g (A x)` ([BC]'s `inf (f + g ∘ A) = -min (f*∨ ∘ A† + g*)`
with `v = -w`). [BC] assumes `f`, `g` proper; here properness is not needed. For lower
semicontinuous functions this implies the continuity form
`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp` ("`g` bounded above near a point
of `A (dom f)`", which implies the qualification here by [BC, Proposition 15.24 (vii)][BC]); that
form needs no lower semicontinuity. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - A '' effectiveDomain f)) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  rcases eq_bot_or_bot_lt (⨅ x, f x + g (A x)) with hP | hP
  · refine ⟨0, ?_⟩
    rw [hP, ← le_bot_iff, ← hP]
    exact le_iInf fun x ↦ neg_fenchelConjugate_sub_le_add_comp f g A x 0
  set D := effectiveDomain g - A '' effectiveDomain f
  obtain ⟨_, hAx₀, x₀, hx₀, rfl⟩ := inter_nonempty_of_zero_mem_strongRelativeInterior_sub h
  -- `f` and `g` are greater than `⊥`, and the primal value `c` is real
  have hfb : ∀ x, ⊥ < f x := fun x ↦ (EReal.bot_lt_add_iff.1 (hP.trans_le (iInf_le _ x))).1
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, f x₀ = r :=
    ⟨_, (EReal.coe_toReal hx₀.ne (hfb x₀).ne').symm⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℝ, g (A x₀) = s := ⟨_, (EReal.coe_toReal hAx₀.ne
    (EReal.bot_lt_add_iff.1 (hP.trans_le (iInf_le _ x₀))).2.ne').symm⟩
  have hgb : ∀ z, ⊥ < g z := fun z ↦
    bot_lt_iff_ne_bot.2 (hg.ne_bot_of_lowerSemicontinuous (hglsc _) hs₀ z)
  have hPt : ⨅ x, f x + g (A x) < ⊤ :=
    (iInf_le _ x₀).trans_lt (by rw [hr₀, hs₀, ← EReal.coe_add]; exact EReal.coe_lt_top _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ⨅ x, f x + g (A x) = c :=
    ⟨_, (EReal.coe_toReal hPt.ne hP.ne').symm⟩
  -- the value function `v y = inf_x f x + g (A x + y)`, convex, with domain `D`
  set v : K → EReal := fun y ↦ ⨅ x, f x + g (A x + y)
  have hv0 : v 0 = c := by simp only [v, add_zero, hc]
  have hvle : ∀ x z, v (z - A x) ≤ f x + g z := fun x z ↦
    (iInf_le _ x).trans_eq (by rw [add_sub_cancel])
  have hvc : ConvexFun v := by
    have hΦ : ConvexFun fun p : H × K ↦ f p.1 + g (A p.1 + p.2) :=
      (hf.comp_linearMap (LinearMap.fst ℝ H K)).add
        (hg.comp_linearMap ((A : H →ₗ[ℝ] K).comp (LinearMap.fst ℝ H K) + LinearMap.snd ℝ H K))
        fun p ↦ hfb p.1
    exact hΦ.iInf_prodMk
  -- the closed subspace `V = cl span D`, outside of which `v = ⊤`
  set V := (Submodule.span ℝ D).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hDV : D ⊆ V := subset_topologicalClosure_span
  have hvtop : ∀ y ∉ V, v y = ⊤ := by
    intro y hy
    refine top_le_iff.1 (le_iInf fun x ↦ ?_)
    by_cases hx : f x < ⊤
    · have hgx : ¬ g (A x + y) < ⊤ := fun hg' ↦
        hy (hDV ⟨A x + y, hg', A x, mem_image_of_mem A hx, add_sub_cancel_left _ _⟩)
      rw [not_lt, top_le_iff] at hgx
      rw [hgx, EReal.add_top_of_ne_bot (hfb x).ne']
    · rw [not_lt, top_le_iff] at hx
      rw [hx, EReal.top_add_of_ne_bot (hgb _).ne']
  -- Baire: `v` is bounded above near `0` in `V`
  set C : ℕ → Set K := fun n ↦ {y | ∃ x, ‖x‖ ≤ (n : ℝ) ∧ f x ≤ ((n : ℝ) : EReal) ∧
    g (A x + y) ≤ ((n : ℝ) : EReal)}
  have hCmono : Monotone C := by
    intro n m hnm y ⟨x, hx, hfx, hgx⟩
    have h' : ((n : ℝ) : EReal) ≤ ((m : ℝ) : EReal) := by exact_mod_cast hnm
    exact ⟨x, hx.trans (by exact_mod_cast hnm), hfx.trans h', hgx.trans h'⟩
  have hDC : ∀ y ∈ D, ∃ n, y ∈ C n := by
    rintro _ ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ (max (f x).toReal (g a).toReal))
    refine ⟨n, x, (le_max_left _ _).trans hn, (EReal.le_coe_toReal hx.ne).trans
      (EReal.coe_le_coe_iff.2 ((le_max_left _ _).trans ((le_max_right _ _).trans hn))), ?_⟩
    rw [add_sub_cancel]
    exact (EReal.le_coe_toReal ha.ne).trans
      (EReal.coe_le_coe_iff.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hcore := zero_mem_core_iff.1 (zero_mem_strongRelativeInterior_iff_zero_mem_core.1 h)
  obtain ⟨N, hN⟩ := exists_zero_mem_interior_of_monotone (C := fun n ↦ ((↑) : V → K) ⁻¹' C n)
    (fun n m hnm ↦ preimage_mono (hCmono hnm))
    (fun n ↦ (convex_setOf_exists_norm_le hf hg A n).linear_preimage V.subtype)
    (fun n ↦ (isClosed_setOf_exists_norm_le hf hg hflsc hglsc A n).preimage
      continuous_subtypeVal)
    (fun z ↦ by
      obtain ⟨t, ht, hz⟩ := hcore z
      obtain ⟨n, hn⟩ := hDC _ hz
      exact ⟨t, ht, n, hn⟩)
  have hM : ∀ᶠ y in 𝓝 (0 : V), (v ∘ V.subtype) y ≤ ((N + N : ℝ) : EReal) := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hN] with y hy
    obtain ⟨x, -, hfx, hgx⟩ := hy
    exact (iInf_le _ x).trans ((add_le_add hfx hgx).trans_eq (EReal.coe_add _ _).symm)
  -- a subgradient `w` of `v` at `0`
  obtain ⟨w, hw⟩ := (hvc.comp_linearMap V.subtype).nonempty_subdifferential_of_eventually_le
    (x := 0) (by simp only [Function.comp_apply, map_zero, hv0]; exact EReal.bot_lt_coe c) hM
  have hwv : ∀ y : K, ((c + ⟪y, (w : K)⟫_ℝ : ℝ) : EReal) ≤ v y := by
    intro y
    by_cases hy : y ∈ V
    · have := (hasSubgradientAt_iff_of_eq_coe (f := v ∘ V.subtype) (x := 0) (r := c)
        (by simp only [Function.comp_apply, map_zero, hv0])).1 hw ⟨y, hy⟩
      simpa only [sub_zero, Submodule.coe_inner, Function.comp_apply, Submodule.subtype_apply]
        using this
    · rw [hvtop y hy]
      exact le_top
  -- the dual bound: `g* w ≤ f x + ⟪A x, w⟫ - c`
  have hkey : ∀ x (r : ℝ), f x = r →
      fenchelConjugate g (w : K) ≤ ((r + ⟪A x, (w : K)⟫_ℝ - c : ℝ) : EReal) := by
    intro x r hr
    refine fenchelConjugate_le_iff'.2 fun z ↦ ?_
    have h1 := (hwv (z - A x)).trans (hvle x z)
    rw [hr] at h1
    induction hgz : g z with
    | bot => exact absurd hgz (hgb z).ne'
    | top => exact le_top
    | coe s =>
      rw [hgz, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [inner_sub_left] at h1
      linarith
  have hG := hkey x₀ r₀ hr₀
  obtain ⟨s, hs⟩ : ∃ s : ℝ, fenchelConjugate g (w : K) = s :=
    ⟨_, (EReal.coe_toReal (hG.trans_lt (EReal.coe_lt_top _)).ne
      (bot_lt_fenchelConjugate hAx₀ _).ne').symm⟩
  have h1 : fenchelConjugate f ((A†) (-(w : K))) ≤ ((-c - s : ℝ) : EReal) := by
    refine fenchelConjugate_le_iff'.2 fun x ↦ ?_
    induction hfx : f x with
    | bot => exact absurd hfx (hfb x).ne'
    | top => exact le_top
    | coe r =>
      have := hkey x r hfx
      rw [hs, EReal.coe_le_coe_iff] at this
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, map_neg, inner_neg_right,
        ContinuousLinearMap.adjoint_inner_right]
      linarith
  refine ⟨-(w : K), le_antisymm (le_iInf fun x ↦ neg_fenchelConjugate_sub_le_add_comp f g A x _) ?_⟩
  rw [hc, neg_neg, hs, sub_eq_add_neg, ← EReal.coe_neg]
  have h1' := EReal.neg_le_neg_iff.2 h1
  rw [← EReal.coe_neg, neg_sub] at h1'
  calc (c : EReal) = ((s - -c : ℝ) : EReal) + ((-s : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
    _ ≤ _ := add_le_add h1' le_rfl

/-- **Zero duality gap under the `sri` qualification**: under the hypotheses of
`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior`,
the dual value equals the primal value. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - A '' effectiveDomain f)) :
    ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨w, hw⟩ :=
    exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior hf hg
      hflsc hglsc A h
  exact le_antisymm (iSup_neg_fenchelConjugate_sub_le_iInf_add_comp f g A)
    (hw ▸ le_iSup (fun w ↦ -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w)) w)

/-- Strong Fenchel–Rockafellar duality under the core qualification
`0 ∈ core (dom g - A (dom f))` [BC, Proposition 15.22][BC], a special case of
`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior`.
-/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_core (hf : ConvexFun f)
    (hg : ConvexFun g) (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g)
    (A : H →L[ℝ] K) (h : (0 : K) ∈ core (effectiveDomain g - A '' effectiveDomain f)) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) :=
  exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior hf hg hflsc
    hglsc A (zero_mem_strongRelativeInterior_of_mem_core h)

/-- **Fenchel duality under the `sri` qualification** [BC, Proposition 15.13][BC]: for convex lower
semicontinuous `f`, `g : H → EReal` with `0 ∈ sri (dom f - dom g)`, some `w` attains
`-f* w - g* (-w) = inf_x f x + g x`. [BC] assumes `f`, `g` proper. The continuity form, without
lower semicontinuity, is `ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add`. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_of_zero_mem_strongRelativeInterior
    {f g : H → EReal} (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g)
    (h : (0 : H) ∈ strongRelativeInterior (effectiveDomain f - effectiveDomain g)) :
    ∃ w : H, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  have h' := exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior
    hf hg hflsc hglsc (ContinuousLinearMap.id ℝ H)
    (by simpa using zero_mem_strongRelativeInterior_sub_comm.1 h)
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using h'

/-- **Duality for minimization over a cone under the `sri` qualification**
[BC, Corollary 15.14][BC]: for a convex lower semicontinuous `f` and a closed convex cone `K`
with `0 ∈ sri (dom f - K)`, some `w` in the dual cone `K⊕ = -K⊖` attains
`-f* w = inf_{x ∈ K} f x`; by weak duality `-f* v ≤ inf_{x ∈ K} f x` for every `v ∈ K⊕`, so this
is [BC]'s `inf f (K) = -min f* (K⊕)`. [BC] assumes `f` proper. -/
theorem exists_neg_fenchelConjugate_eq_iInf_of_zero_mem_strongRelativeInterior_sub_cone
    {f : H → EReal} (hf : ConvexFun f) (hflsc : LowerSemicontinuous f) (K : PointedCone ℝ H)
    (hK : IsClosed (K : Set H))
    (h : (0 : H) ∈ strongRelativeInterior (effectiveDomain f - (K : Set H))) :
    ∃ w, -w ∈ polarCone (K : Set H) ∧ -fenchelConjugate f w = ⨅ x ∈ (K : Set H), f x := by
  -- weak duality: `-f* w ≤ inf_K f` for `w ∈ K⊕`
  have hweak : ∀ w, -w ∈ polarCone (K : Set H) →
      -fenchelConjugate f w ≤ ⨅ x ∈ (K : Set H), f x := by
    intro w hw
    refine le_iInf₂ fun x hx ↦ EReal.neg_le.1 ?_
    have h1 : ((⟪x, w⟫_ℝ : ℝ) : EReal) - f x ≤ fenchelConjugate f w :=
      le_iSup (fun x ↦ ((⟪x, w⟫_ℝ : ℝ) : EReal) - f x) x
    have h2 : 0 ≤ ⟪x, w⟫_ℝ := by
      have := mem_polarCone.1 hw x hx
      rw [inner_neg_right] at this
      linarith
    refine le_trans ?_ h1
    simpa using EReal.sub_le_sub (EReal.coe_nonneg.2 h2) (le_refl (f x))
  have hK0 : -(0 : H) ∈ polarCone (K : Set H) := by
    rw [neg_zero]
    exact (polarCone (K : Set H)).zero_mem
  obtain ⟨x₀, hx₀f, hx₀K⟩ := inter_nonempty_of_zero_mem_strongRelativeInterior_sub h
  -- if `inf_K f = ⊥`, then `w = 0` works
  have hbot : ⨅ x ∈ (K : Set H), f x = ⊥ → ∃ w, -w ∈ polarCone (K : Set H) ∧
      -fenchelConjugate f w = ⨅ x ∈ (K : Set H), f x := fun hb ↦
    ⟨0, hK0, le_antisymm (hweak 0 hK0) (hb ▸ bot_le)⟩
  rcases eq_or_ne (f x₀) ⊥ with hb | hb
  · exact hbot (le_bot_iff.1 ((iInf₂_le x₀ hx₀K).trans hb.le))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x₀ = r := ⟨_, (EReal.coe_toReal hx₀f.ne hb).symm⟩
  have hfb : ∀ x, f x ≠ ⊥ := hf.ne_bot_of_lowerSemicontinuous (hflsc _) hr
  obtain ⟨w, hw⟩ := exists_neg_fenchelConjugate_sub_eq_iInf_add_of_zero_mem_strongRelativeInterior
    hf (convexFun_convexIndicator_iff.2 K.convex) hflsc
    (lowerSemicontinuous_convexIndicator_iff.2 hK) (by rwa [effectiveDomain_convexIndicator])
  rw [fenchelConjugate_convexIndicator_pointedCone] at hw
  have hQ : ⨅ x, f x + convexIndicator (K : Set H) x = ⨅ x ∈ (K : Set H), f x := by
    refine le_antisymm (le_iInf₂ fun x hx ↦ (iInf_le _ x).trans_eq ?_) (le_iInf fun x ↦ ?_)
    · rw [convexIndicator_of_mem hx, add_zero]
    by_cases hx : x ∈ (K : Set H)
    · rw [convexIndicator_of_mem hx, add_zero]
      exact iInf₂_le x hx
    · rw [convexIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hfb x)]
      exact le_top
  rw [hQ] at hw
  by_cases hwK : -w ∈ polarCone (K : Set H)
  · refine ⟨w, hwK, ?_⟩
    rwa [convexIndicator_of_mem (show -w ∈ (polarCone (K : Set H) : Set H) from hwK),
      sub_zero] at hw
  · refine hbot ?_
    rw [← hw, convexIndicator_of_notMem (show -w ∉ (polarCone (K : Set H) : Set H) from hwK),
      EReal.sub_top]

/-- **Conjugate of `f + g ∘ A` under the `sri` qualification, with attainment**
[BC, Theorem 15.27 (i)][BC]: for convex lower semicontinuous `f`, `g` with
`0 ∈ sri (dom g - A (dom f))`, every `u` has some `w` with
`(f + g ∘ A)* u = f* (u - A† w) + g* w`. [BC] assumes `f`, `g` proper. The continuity form, without
lower semicontinuity, is `ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add`. -/
theorem exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - A '' effectiveDomain f)) (u : H) :
    ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨_, hAx₀, x₀, hx₀, rfl⟩ := inter_nonempty_of_zero_mem_strongRelativeInterior_sub h
  exact exists_fenchelConjugate_add_comp_eq_add_of_exists_dual A ⟨x₀, hx₀⟩ ⟨_, hAx₀⟩
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior
      (hf.add_inner (-u)) hg (LowerSemicontinuous.add_inner hflsc (-u)) hglsc A
      (by rwa [effectiveDomain_add_inner]))

/-- **Conjugate of `f + g ∘ A` under the `sri` qualification** [BC, Theorem 15.27 (i)][BC]:
`(f + g ∘ A)* u = ⨅ w, f* (u - A† w) + g* w`, and the infimum is attained
(`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior`). -/
theorem fenchelConjugate_add_comp_eq_iInf_of_zero_mem_strongRelativeInterior
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - A '' effectiveDomain f)) (u : H) :
    fenchelConjugate (f + g ∘ A) u =
      ⨅ w, fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨_, hAx₀, x₀, hx₀, rfl⟩ := inter_nonempty_of_zero_mem_strongRelativeInterior_sub h
  refine le_antisymm (le_iInf (fenchelConjugate_add_comp_le A ⟨x₀, hx₀⟩ ⟨x₀, hAx₀⟩ u)) ?_
  obtain ⟨w, hw⟩ :=
    exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior hf hg hflsc hglsc
      A h u
  exact hw ▸ iInf_le _ w

omit [CompleteSpace H] [CompleteSpace K] in
/-- The `sri` qualification for `f = 0`: `0 ∈ sri (dom g - range A)` is
`0 ∈ sri (dom g - A (dom 0))`. -/
private theorem zero_mem_strongRelativeInterior_sub_image_effectiveDomain_zero {g : K → EReal}
    (A : H →L[ℝ] K) (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - range A)) :
    (0 : K) ∈ strongRelativeInterior (effectiveDomain g - A '' effectiveDomain 0) := by
  rwa [show effectiveDomain (0 : H → EReal) = univ from
    eq_univ_of_forall fun _ ↦ EReal.zero_lt_top, image_univ]

/-- **Conjugate of a composition under the `sri` qualification, with attainment**
[BC, Corollary 15.28 (i)][BC]: for a convex lower semicontinuous `g` with
`0 ∈ sri (dom g - range A)` and `u` in the range of `A†`, some `w` with `A† w = u` has
`g* w = (g ∘ A)* u`. [BC] assumes `g` proper. The continuity form, without lower
semicontinuity, is `ConvexAnalysis.exists_fenchelConjugate_comp_eq`. -/
theorem exists_fenchelConjugate_comp_eq_of_zero_mem_strongRelativeInterior (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - range A)) {u : H}
    (hu : u ∈ range (A†)) :
    ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u := by
  obtain ⟨_, hz, -⟩ := inter_nonempty_of_zero_mem_strongRelativeInterior_sub h
  exact exists_fenchelConjugate_comp_eq_of_exists_add A ⟨_, hz⟩ hu
    (exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior convexFun_zero
      hg lowerSemicontinuous_const hglsc A
      (zero_mem_strongRelativeInterior_sub_image_effectiveDomain_zero A h) u)

/-- **Conjugate of a composition under the `sri` qualification** [BC, Corollary 15.28 (i)][BC]:
for a convex lower semicontinuous `g` with `0 ∈ sri (dom g - range A)`,
`(g ∘ A)* u = ⨅ {g* w | A† w = u}`; the infimum is attained if `u ∈ range A†`
(`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_zero_mem_strongRelativeInterior`) and is `⊤`
otherwise. -/
theorem fenchelConjugate_comp_eq_iInf_of_zero_mem_strongRelativeInterior (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - range A)) (u : H) :
    fenchelConjugate (g ∘ A) u = ⨅ (w : K) (_ : (A†) w = u), fenchelConjugate g w := by
  obtain ⟨_, hz, -⟩ := inter_nonempty_of_zero_mem_strongRelativeInterior_sub h
  exact fenchelConjugate_comp_eq_iInf_of_exists_add A ⟨_, hz⟩
    (exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior convexFun_zero
      hg lowerSemicontinuous_const hglsc A
      (zero_mem_strongRelativeInterior_sub_image_effectiveDomain_zero A h) u)

/-- **The Attouch–Brézis theorem, with attainment** [BC, Theorem 15.3][BC]: for convex lower
semicontinuous `f`, `g` with `0 ∈ sri (dom f - dom g)`, every `u` has some `w` with
`(f + g)* u = f* w + g* (u - w)`; so `(f + g)* = f* □ g*` with an exact infimal convolution.
[BC] assumes `f`, `g` proper. It is the case `A = id` of
`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior`; the
continuity form, without lower semicontinuity, is
`ConvexAnalysis.exists_fenchelConjugate_add_eq_add`.
The condition cannot be weakened to a closed conical hull of `dom f - dom g`
(`ConvexAnalysis.exists_fenchelConjugate_add_ne_infimalConvolution`). -/
theorem exists_fenchelConjugate_add_eq_add_of_zero_mem_strongRelativeInterior {f g : H → EReal}
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g)
    (h : (0 : H) ∈ strongRelativeInterior (effectiveDomain f - effectiveDomain g)) (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) := by
  obtain ⟨w, hw⟩ := exists_fenchelConjugate_add_comp_eq_add_of_zero_mem_strongRelativeInterior
    hg hf hglsc hflsc (ContinuousLinearMap.id ℝ H) (by simpa using h) u
  refine ⟨w, ?_⟩
  rw [add_comm f g, add_comm (fenchelConjugate f w)]
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_id', Function.comp_id] using hw

/-- **The Attouch–Brézis theorem** [BC, Theorem 15.3][BC]: `(f + g)* = f* □ g*` for convex lower
semicontinuous `f`, `g` with `0 ∈ sri (dom f - dom g)`, and the infimal convolution is exact
(`ConvexAnalysis.exists_fenchelConjugate_add_eq_add_of_zero_mem_strongRelativeInterior`). -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_strongRelativeInterior
    {f g : H → EReal} (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g)
    (h : (0 : H) ∈ strongRelativeInterior (effectiveDomain f - effectiveDomain g)) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) := by
  ext u
  obtain ⟨_, hxf, hxg⟩ := inter_nonempty_of_zero_mem_strongRelativeInterior_sub h
  refine le_antisymm (fenchelConjugate_add_le_infimalConvolution ⟨_, hxf⟩ ⟨_, hxg⟩ u) ?_
  obtain ⟨w, hw⟩ :=
    exists_fenchelConjugate_add_eq_add_of_zero_mem_strongRelativeInterior hf hg hflsc hglsc h u
  exact hw ▸ infimalConvolution_le _ _ u w

/-- The Attouch–Brézis theorem under the core qualification `0 ∈ core (dom f - dom g)`, with
attainment [BC, Proposition 15.2][BC]: every `u` has some `w` with
`(f + g)* u = f* w + g* (u - w)`, a special case of
`ConvexAnalysis.exists_fenchelConjugate_add_eq_add_of_zero_mem_strongRelativeInterior`. -/
theorem exists_fenchelConjugate_add_eq_add_of_zero_mem_core {f g : H → EReal}
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) (h : (0 : H) ∈ core (effectiveDomain f - effectiveDomain g))
    (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) :=
  exists_fenchelConjugate_add_eq_add_of_zero_mem_strongRelativeInterior hf hg hflsc hglsc
    (zero_mem_strongRelativeInterior_of_mem_core h) u

/-- The Attouch–Brézis theorem under the core qualification `0 ∈ core (dom f - dom g)`
[BC, Proposition 15.2][BC]: `(f + g)* = f* □ g*`, a special case of
`ConvexAnalysis.fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_strongRelativeInterior`.
-/
theorem fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_core {f g : H → EReal}
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) (h : (0 : H) ∈ core (effectiveDomain f - effectiveDomain g)) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) :=
  fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_strongRelativeInterior hf hg hflsc hglsc
    (zero_mem_strongRelativeInterior_of_mem_core h)

/-- Under `0 ∈ sri (dom f* - dom g*)`, neither `f` nor `g` takes the value `⊥` (else its
conjugate would be `⊤`), and `f** = f`, `g** = g` for lower semicontinuous convex `f`, `g`. -/
private theorem fenchelConjugate_fenchelConjugate_eq_of_zero_mem_strongRelativeInterior
    {f g : H → EReal} (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g)
    (h : (0 : H) ∈ strongRelativeInterior
      (effectiveDomain (fenchelConjugate f) - effectiveDomain (fenchelConjugate g))) :
    fenchelConjugate (fenchelConjugate f) = f ∧ fenchelConjugate (fenchelConjugate g) = g := by
  obtain ⟨u₀, hf₀, hg₀⟩ := inter_nonempty_of_zero_mem_strongRelativeInterior_sub h
  refine ⟨hf.fenchelConjugate_fenchelConjugate_eq hflsc fun x hx ↦ ?_,
    hg.fenchelConjugate_fenchelConjugate_eq hglsc fun x hx ↦ ?_⟩
  · exact (mem_effectiveDomain.1 hf₀).ne (fenchelConjugate_eq_top_of_eq_bot hx u₀)
  · exact (mem_effectiveDomain.1 hg₀).ne (fenchelConjugate_eq_top_of_eq_bot hx u₀)

/-- **The infimal convolution as a conjugate** [BC, Proposition 15.7 (i)][BC]: for convex lower
semicontinuous `f`, `g` with `0 ∈ sri (dom f* - dom g*)`, `f □ g = (f* + g*)*`; so `f □ g` is
lower semicontinuous (`ConvexAnalysis.lowerSemicontinuous_fenchelConjugate`), and it is exact
(`ConvexAnalysis.exists_infimalConvolution_eq_add_of_zero_mem_strongRelativeInterior`). [BC]
assumes `f`, `g` proper; here the hypothesis excludes the value `⊥`. -/
theorem infimalConvolution_eq_fenchelConjugate_add_of_zero_mem_strongRelativeInterior
    {f g : H → EReal} (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g)
    (h : (0 : H) ∈ strongRelativeInterior
      (effectiveDomain (fenchelConjugate f) - effectiveDomain (fenchelConjugate g))) :
    infimalConvolution f g = fenchelConjugate (fenchelConjugate f + fenchelConjugate g) := by
  have e := fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_strongRelativeInterior
    (convexFun_fenchelConjugate f) (convexFun_fenchelConjugate g)
    (lowerSemicontinuous_fenchelConjugate f) (lowerSemicontinuous_fenchelConjugate g) h
  obtain ⟨hff, hgg⟩ :=
    fenchelConjugate_fenchelConjugate_eq_of_zero_mem_strongRelativeInterior hf hg hflsc hglsc h
  rw [e, hff, hgg]

/-- **Exact infimal convolution** [BC, Proposition 15.7 (i)][BC]: for convex lower semicontinuous
`f`, `g` with `0 ∈ sri (dom f* - dom g*)`, every `u` has some `w` with
`(f □ g) u = f w + g (u - w)`. -/
theorem exists_infimalConvolution_eq_add_of_zero_mem_strongRelativeInterior {f g : H → EReal}
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g)
    (h : (0 : H) ∈ strongRelativeInterior
      (effectiveDomain (fenchelConjugate f) - effectiveDomain (fenchelConjugate g))) (u : H) :
    ∃ w, infimalConvolution f g u = f w + g (u - w) := by
  obtain ⟨w, hw⟩ := exists_fenchelConjugate_add_eq_add_of_zero_mem_strongRelativeInterior
    (convexFun_fenchelConjugate f) (convexFun_fenchelConjugate g)
    (lowerSemicontinuous_fenchelConjugate f) (lowerSemicontinuous_fenchelConjugate g) h u
  obtain ⟨hff, hgg⟩ :=
    fenchelConjugate_fenchelConjugate_eq_of_zero_mem_strongRelativeInterior hf hg hflsc hglsc h
  rw [hff, hgg] at hw
  exact ⟨w, (congrFun (infimalConvolution_eq_fenchelConjugate_add_of_zero_mem_strongRelativeInterior
    hf hg hflsc hglsc h) u).trans hw⟩

/-- **Sum rule with a linear map under the `sri` qualification** [BC, Theorem 16.47 (i)][BC]:
for convex lower semicontinuous `f : H → EReal`, `g : K → EReal` and a bounded linear map `A`
with `0 ∈ sri (dom g - A (dom f))`, `∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x`.
[BC] assumes `f`, `g` proper. The continuity form, without lower semicontinuity, is
`ConvexAnalysis.subdifferential_add_comp_continuousLinearMap_of_eventually_le`. -/
theorem subdifferential_add_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - A '' effectiveDomain f)) (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) := by
  refine Subset.antisymm (fun u hu ↦ ?_)
    (subset_subdifferential_add_comp_continuousLinearMap f g A x)
  obtain ⟨r, hr⟩ := hu.exists_coe
  have hsub := (hasSubgradientAt_iff_of_eq_coe hr).1 hu
  have hF := hf.add_inner (-u)
  have hFlsc := LowerSemicontinuous.add_inner hflsc (-u)
  set F : H → EReal := fun y ↦ f y + ((⟪-u, y⟫_ℝ : ℝ) : EReal)
  have hFg : ∀ y, F y + g (A y) = (f + g ∘ A) y + ((⟪-u, y⟫_ℝ : ℝ) : EReal) := fun y ↦ by
    simp only [F, Pi.add_apply, Function.comp_apply]
    exact add_right_comm _ _ _
  have hFx : F x + g (A x) = ((r + ⟪-u, x⟫_ℝ : ℝ) : EReal) := by
    rw [hFg, hr, EReal.coe_add]
  -- `x` minimizes the tilted problem
  have hmin : ⨅ y, F y + g (A y) = F x + g (A x) := by
    refine le_antisymm (iInf_le _ x) (le_iInf fun y ↦ ?_)
    rw [hFx, hFg]
    refine le_trans (le_of_eq ?_) (add_le_add (hsub y) le_rfl)
    rw [← EReal.coe_add]
    congr 1
    rw [inner_neg_left, inner_neg_left, inner_sub_left, real_inner_comm u x,
      real_inner_comm u y]
    ring
  obtain ⟨w, hw⟩ :=
    exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior hF hg
      hFlsc hglsc A (by rwa [effectiveDomain_add_inner])
  rw [hmin] at hw
  obtain ⟨h1, h2⟩ := (hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq A hFx).2 hw
  rw [hasSubgradientAt_add_inner_iff, sub_neg_eq_add] at h1
  exact ⟨(A†) w + u, h1, (A†) (-w), ⟨-w, h2, rfl⟩, by simp⟩

/-- **Chain rule under the `sri` qualification** [BC, Corollary 16.53 (i)][BC]: for a convex lower
semicontinuous `g : K → EReal` and a bounded linear map `A` with `0 ∈ sri (dom g - range A)`,
`∂(g ∘ A) x = A† (∂g (A x))` for every `x`. -/
theorem subdifferential_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (A : H →L[ℝ] K)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - range A)) (x : H) :
    subdifferential (g ∘ A) x = (A†) '' subdifferential g (A x) := by
  have h := subdifferential_add_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior
    convexFun_zero hg lowerSemicontinuous_const hglsc A
    (zero_mem_strongRelativeInterior_sub_image_effectiveDomain_zero A h) x
  rwa [zero_add, subdifferential_zero, Set.singleton_zero, zero_add] at h

/-- **Primal optimality condition under the `sri` qualification**: for convex lower
semicontinuous `f`, `g` with `0 ∈ sri (dom g - A (dom f))`, `x` minimizes `f + g ∘ A` (with a
value greater than `⊥`) iff `-A† w ∈ ∂f x` for some `w ∈ ∂g (A x)` ([BC, Theorem 27.2][BC] under
the qualification of [BC, Theorem 16.47 (i)][BC]). The continuity form, without lower
semicontinuity, is `ConvexAnalysis.isMinOn_add_comp_iff`. -/
theorem isMinOn_add_comp_iff_of_zero_mem_strongRelativeInterior (hf : ConvexFun f)
    (hg : ConvexFun g) (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g)
    (A : H →L[ℝ] K)
    (h : (0 : K) ∈ strongRelativeInterior (effectiveDomain g - A '' effectiveDomain f)) {x : H}
    (hx : ⊥ < f x + g (A x)) :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  obtain ⟨_, hAx₀, x₀, hx₀, rfl⟩ := inter_nonempty_of_zero_mem_strongRelativeInterior_sub h
  have hdom : (f + g ∘ A) x₀ < ⊤ := EReal.add_lt_top hx₀.ne hAx₀.ne
  have key : IsMinOn (f + g ∘ A) univ x ↔ (0 : H) ∈ subdifferential (f + g ∘ A) x := by
    rw [mem_subdifferential, hasSubgradientAt_zero_iff]
    exact ⟨fun h ↦ ⟨(h (mem_univ x₀)).trans_lt hdom, hx, h⟩, fun h ↦ h.2.2⟩
  rw [key, subdifferential_add_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior hf hg
    hflsc hglsc A h]
  constructor
  · rintro ⟨v, hv, _, ⟨w, hw, rfl⟩, h0⟩
    exact ⟨w, hw, by rwa [← eq_neg_of_add_eq_zero_left h0]⟩
  · rintro ⟨w, hw, hv⟩
    exact ⟨_, hv, _, ⟨w, hw, rfl⟩, neg_add_cancel _⟩

end Duality

section SumRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}

/-- **Sum rule under the `sri` qualification** [BC, Corollary 16.48 (i)][BC]: for convex lower
semicontinuous `f`, `g` with `0 ∈ sri (dom f - dom g)`, `∂(f + g) x = ∂f x + ∂g x` for every
`x`. [BC] assumes `f`, `g` proper. The conditions (ii), (iii) of [BC] are
`ConvexAnalysis.subdifferential_add_of_lowerSemicontinuous` and
`ConvexAnalysis.subdifferential_add_of_effectiveDomain_eq_univ`, which need lower semicontinuity
only of `g`. -/
theorem subdifferential_add_of_zero_mem_strongRelativeInterior [CompleteSpace H]
    (hf : ConvexFun f) (hg : ConvexFun g) (hflsc : LowerSemicontinuous f)
    (hglsc : LowerSemicontinuous g)
    (h : (0 : H) ∈ strongRelativeInterior (effectiveDomain f - effectiveDomain g)) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  have h' := subdifferential_add_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior
    hf hg hflsc hglsc (ContinuousLinearMap.id ℝ H)
    (by simpa using zero_mem_strongRelativeInterior_sub_comm.1 h) x
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', Function.comp_id,
    Set.image_id, id_eq] using h'

/-- **Sum rule in finite dimension** [BC, Corollary 16.48 (iv)][BC]: for convex lower
semicontinuous `f`, `g` on a finite-dimensional space whose domains have intersecting relative
interiors, `∂(f + g) x = ∂f x + ∂g x` for every `x`. [R, Theorem 23.8][R] proves it without lower
semicontinuity. -/
theorem subdifferential_add_of_intrinsicInterior [FiniteDimensional ℝ H] (hf : ConvexFun f)
    (hg : ConvexFun g) (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g)
    (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x :=
  subdifferential_add_of_zero_mem_strongRelativeInterior hf hg hflsc hglsc
    (zero_mem_strongRelativeInterior_effectiveDomain_sub_of_intrinsicInterior hf hg h) x

/-- **Subgradients on the strong relative interior of the domain** [BC, Corollary 16.49][BC]: a
convex lower semicontinuous `f` with `f x > ⊥` has a subgradient at every point `x` of
`sri (dom f)`. -/
theorem ConvexFun.nonempty_subdifferential_of_mem_strongRelativeInterior [CompleteSpace H]
    {x : H} (hf : ConvexFun f) (hflsc : LowerSemicontinuous f)
    (hx : x ∈ strongRelativeInterior (effectiveDomain f)) (hbot : ⊥ < f x) :
    (subdifferential f x).Nonempty := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
    ⟨_, (EReal.coe_toReal (strongRelativeInterior_subset hx).ne hbot.ne').symm⟩
  have h : (0 : H) ∈ strongRelativeInterior
      (effectiveDomain f - effectiveDomain (convexIndicator {x})) := by
    rw [effectiveDomain_convexIndicator]
    exact mem_strongRelativeInterior_iff_zero_mem_sub_singleton.1 hx
  have hsum := subdifferential_add_of_zero_mem_strongRelativeInterior hf
    (convexFun_convexIndicator_iff.2 (convex_singleton x)) hflsc
    (lowerSemicontinuous_convexIndicator_iff.2 isClosed_singleton) h x
  have h0 : (0 : H) ∈ subdifferential (f + convexIndicator {x}) x := by
    rw [mem_subdifferential, hasSubgradientAt_iff_of_eq_coe (r := r)
      (by rw [Pi.add_apply, hr, convexIndicator_of_mem rfl, add_zero])]
    intro y
    by_cases hy : y = x
    · subst hy
      rw [Pi.add_apply, hr, convexIndicator_of_mem rfl, add_zero, sub_self, inner_zero_right,
        add_zero]
    · rw [Pi.add_apply, convexIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (hf.ne_bot_of_lowerSemicontinuous (hflsc x) hr y)]
      exact le_top
  rw [hsum] at h0
  obtain ⟨u, hu, -⟩ := h0
  exact ⟨u, hu⟩

/-- **Subgradients on the relative interior of the domain** (special case of
[Beck, Theorem 3.18][Beck], which does not need lower semicontinuity): in finite dimension a
convex lower semicontinuous `f` with `f x > ⊥` has a subgradient at every point `x` of the relative
interior of `dom f`. -/
theorem ConvexFun.nonempty_subdifferential_of_mem_intrinsicInterior [FiniteDimensional ℝ H]
    {x : H} (hf : ConvexFun f) (hflsc : LowerSemicontinuous f)
    (hx : x ∈ intrinsicInterior ℝ (effectiveDomain f)) (hbot : ⊥ < f x) :
    (subdifferential f x).Nonempty :=
  hf.nonempty_subdifferential_of_mem_strongRelativeInterior hflsc
    (by rwa [Convex.strongRelativeInterior_eq_intrinsicInterior hf.convex_effectiveDomain]) hbot

/-- [BC, Corollary 16.49][BC]: `sri (dom f) ⊆ dom ∂f` for a convex lower semicontinuous `f` that
never takes the value `⊥` ([BC] assumes `f` proper);
with `ConvexAnalysis.interior_subset_core`, `ConvexAnalysis.core_subset_strongRelativeInterior`
and `ConvexAnalysis.ConvexFun.setOf_continuousAt_inter_effectiveDomain_eq_interior` this is the
chain `int dom f = cont f ⊆ sri dom f ⊆ dom ∂f ⊆ dom f`. -/
theorem ConvexFun.strongRelativeInterior_effectiveDomain_subset [CompleteSpace H]
    (hf : ConvexFun f) (hflsc : LowerSemicontinuous f) (hbot : ∀ x, ⊥ < f x) :
    strongRelativeInterior (effectiveDomain f) ⊆ {x | (subdifferential f x).Nonempty} :=
  fun _ hx ↦ hf.nonempty_subdifferential_of_mem_strongRelativeInterior hflsc hx (hbot _)

/-- The `m`-fold sum rule for summands that never take the value `⊥`. -/
private theorem subdifferential_sum_range_of_bot_lt [CompleteSpace H]
    {f : ℕ → H → EReal} {m : ℕ} (hf : ∀ i < m, ConvexFun (f i))
    (hflsc : ∀ i < m, LowerSemicontinuous (f i)) (hbot : ∀ i < m, ∀ x, ⊥ < f i x)
    (h : ∀ i < m, 1 ≤ i → (0 : H) ∈ strongRelativeInterior
      (effectiveDomain (f i) - ⋂ j < i, effectiveDomain (f j))) (x : H) :
    subdifferential (∑ i ∈ Finset.range m, f i) x =
      ∑ i ∈ Finset.range m, subdifferential (f i) x := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero, subdifferential_zero, Set.singleton_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih (fun i hi ↦ hf i (by omega))
      (fun i hi ↦ hflsc i (by omega)) (fun i hi ↦ hbot i (by omega)) (fun i hi ↦ h i (by omega))]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Finset.sum_range_zero, zero_add, subdifferential_zero, Set.singleton_zero, zero_add]
    have hbot' : ∀ i ∈ Finset.range m, ∀ x, ⊥ < f i x := fun i hi ↦
      hbot i (by rw [Finset.mem_range] at hi; omega)
    refine subdifferential_add_of_zero_mem_strongRelativeInterior
      (ConvexFun.sum (fun i hi ↦ hf i (by rw [Finset.mem_range] at hi; omega)) hbot')
      (hf m (by omega)) ?_ (hflsc m (by omega)) ?_ x
    · rw [Finset.sum_fn]
      exact lowerSemicontinuous_sum_ereal fun i hi ↦
        hflsc i (by rw [Finset.mem_range] at hi; omega)
    · rw [effectiveDomain_sum hbot', zero_mem_strongRelativeInterior_sub_comm]
      simpa only [Finset.mem_range] using h m (by omega) hm

/-- **Sum rule for finitely many functions under the `sri` qualification**
[BC, Corollary 16.50 (i)][BC]: for convex lower semicontinuous `f 0, …, f (m - 1)` with
`0 ∈ sri (dom (f i) - ⋂ j < i, dom (f j))` for `1 ≤ i < m` (BC's (16.42), indexed from `0`),
`∂(∑ i < m, f i) x = ∑ i < m, ∂(f i) x` for every `x`. [BC] assumes the `f i` proper; if one of
them takes the value `⊥`, both sides are empty. -/
theorem subdifferential_sum_range_of_zero_mem_strongRelativeInterior [CompleteSpace H]
    {f : ℕ → H → EReal} {m : ℕ} (hf : ∀ i < m, ConvexFun (f i))
    (hflsc : ∀ i < m, LowerSemicontinuous (f i))
    (h : ∀ i < m, 1 ≤ i → (0 : H) ∈ strongRelativeInterior
      (effectiveDomain (f i) - ⋂ j < i, effectiveDomain (f j))) (x : H) :
    subdifferential (∑ i ∈ Finset.range m, f i) x =
      ∑ i ∈ Finset.range m, subdifferential (f i) x := by
  by_cases hbot : ∀ i < m, ∀ x, ⊥ < f i x
  · exact subdifferential_sum_range_of_bot_lt hf hflsc hbot h x
  push Not at hbot
  obtain ⟨j, hj, y, hy⟩ := hbot
  obtain ⟨h1, h2⟩ := subdifferential_sum_eq_empty_of_eq_bot (Finset.mem_range.2 hj)
    (le_bot_iff.1 hy) x
  rw [h1, h2]

/-- **Sum rule for finitely many functions in finite dimension** [BC, Corollary 16.50 (v)][BC]:
for convex lower semicontinuous `f 0, …, f (m - 1)` on a finite-dimensional space whose domains
have a common relative interior point, `∂(∑ i < m, f i) x = ∑ i < m, ∂(f i) x` for every `x`. -/
theorem subdifferential_sum_range_of_intrinsicInterior [FiniteDimensional ℝ H]
    {f : ℕ → H → EReal} {m : ℕ} (hf : ∀ i < m, ConvexFun (f i))
    (hflsc : ∀ i < m, LowerSemicontinuous (f i))
    (h : (⋂ i < m, intrinsicInterior ℝ (effectiveDomain (f i))).Nonempty) (x : H) :
    subdifferential (∑ i ∈ Finset.range m, f i) x =
      ∑ i ∈ Finset.range m, subdifferential (f i) x := by
  obtain ⟨z, hz⟩ := h
  simp only [mem_iInter] at hz
  refine subdifferential_sum_range_of_zero_mem_strongRelativeInterior hf hflsc
    (fun i hi _ ↦ ?_) x
  have hC : ∀ j : Fin i, Convex ℝ (effectiveDomain (f j)) := fun j ↦
    (hf j (j.2.trans hi)).convex_effectiveDomain
  have e : (⋂ j < i, effectiveDomain (f j)) = ⋂ j : Fin i, effectiveDomain (f j) := by
    ext y
    simp only [mem_iInter, Fin.forall_iff]
  have hD : Convex ℝ (⋂ j < i, effectiveDomain (f j)) := e ▸ convex_iInter hC
  have hzD : z ∈ intrinsicInterior ℝ (⋂ j < i, effectiveDomain (f j)) := by
    rw [e, intrinsicInterior_iInter hC ⟨z, mem_iInter.2 fun j ↦ hz j (j.2.trans hi)⟩]
    exact mem_iInter.2 fun j ↦ hz j (j.2.trans hi)
  have hfi := (hf i hi).convex_effectiveDomain
  rw [Convex.strongRelativeInterior_eq_intrinsicInterior (hfi.sub hD),
    Convex.intrinsicInterior_sub hfi hD]
  exact ⟨z, hz i hi, z, hzD, sub_self z⟩

/-- **Sum rule for a finite family in finite dimension**, variant of [R, Theorem 23.8][R]: for
convex lower semicontinuous functions `f i`, `i` in a finite type, whose domains have a common
relative interior point, `∂(∑ i, f i) x = ∑ i, ∂(f i) x`. Rockafellar assumes that the functions are
proper, but not that they are lower semicontinuous.
`ConvexAnalysis.subdifferential_sum_range_of_intrinsicInterior` is the form for a sequence. -/
theorem subdifferential_sum_univ_of_intrinsicInterior [FiniteDimensional ℝ H] {ι : Type*}
    [Fintype ι] {f : ι → H → EReal} (hf : ∀ i, ConvexFun (f i))
    (hflsc : ∀ i, LowerSemicontinuous (f i))
    (h : (⋂ i, intrinsicInterior ℝ (effectiveDomain (f i))).Nonempty) (x : H) :
    subdifferential (∑ i, f i) x = ∑ i, subdifferential (f i) x := by
  let e := Fintype.equivFin ι
  let F : ℕ → H → EReal := fun k ↦ if hk : k < Fintype.card ι then f (e.symm ⟨k, hk⟩) else 0
  have hF : ∀ k (hk : k < Fintype.card ι), F k = f (e.symm ⟨k, hk⟩) := fun k hk ↦ dite_eq_left hk
  obtain ⟨z, hz⟩ := h
  have key := subdifferential_sum_range_of_intrinsicInterior (f := F) (m := Fintype.card ι)
    (fun k hk ↦ hF k hk ▸ hf _) (fun k hk ↦ hF k hk ▸ hflsc _)
    ⟨z, mem_iInter₂.2 fun k hk ↦ hF k hk ▸ mem_iInter.1 hz _⟩ x
  rw [Finset.sum_range, Finset.sum_range] at key
  simp only [hF _ (Fin.is_lt _), Fin.eta] at key
  rwa [e.symm.sum_comp f, e.symm.sum_comp fun i ↦ subdifferential (f i) x] at key

end SumRule

section Counterexample

/-- The plane `ℝ²` as a Euclidean space. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The inner product on `ℝ²` in coordinates. -/
private theorem inner_eq_fin_two (v w : ℝ²) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The coordinates of `ℝ²` are continuous. -/
private theorem continuous_apply_fin_two (i : Fin 2) : Continuous fun v : ℝ² ↦ v i :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

/-- **The `sri` condition of the Attouch–Brézis theorem is tight** [BC, Remark 15.4 (i)][BC]: in
`ℝ²`, the proper convex lower semicontinuous functions `f (ξ₁, ξ₂) = -√(ξ₁ ξ₂)` on the quadrant
`ℝ₊²` (`⊤` elsewhere) and `g = ι_{0 × ℝ}` have the closed conical hull
`cone (dom f - dom g) = ℝ₊ × ℝ`, which is not a linear subspace, so
`0 ∉ sri (dom f - dom g)`; and `(f + g)* ≠ f* □ g*`: `(f + g)* 0 = 0`, while
`(f* □ g*) 0 = ⊤`. ([BC] computes both functions: `(f + g)* = ι_{ℝ × ℝ₋}` and
`f* □ g* = ι_{ℝ × ℝ₋₋}`.) -/
theorem exists_fenchelConjugate_add_ne_infimalConvolution :
    ∃ f g : ℝ² → EReal, ConvexFun f ∧ ConvexFun g ∧ LowerSemicontinuous f ∧
      LowerSemicontinuous g ∧ IsProper f ∧ IsProper g ∧
      IsClosed (conicalHull (effectiveDomain f - effectiveDomain g)) ∧
      (0 : ℝ²) ∉ strongRelativeInterior (effectiveDomain f - effectiveDomain g) ∧
      fenchelConjugate (f + g) 0 = 0 ∧
      infimalConvolution (fenchelConjugate f) (fenchelConjugate g) 0 = ⊤ := by
  set Q : Set ℝ² := {v | 0 ≤ v 0 ∧ 0 ≤ v 1}
  set D : Set ℝ² := {v | v 0 = 0}
  set φ : ℝ² → ℝ := fun v ↦ -√(v 0 * v 1)
  set f : ℝ² → EReal := (fun v ↦ (φ v : EReal)) + convexIndicator Q
  set g : ℝ² → EReal := convexIndicator D
  have hQc : Convex ℝ Q := fun x hx y hy a b ha hb _ ↦ by
    simp only [Q, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1],
      by nlinarith [mul_nonneg ha hx.2, mul_nonneg hb hy.2]⟩
  have hDc : Convex ℝ D := fun x hx y hy a b _ _ _ ↦ by
    simp only [D, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]
    ring
  have hQcl : IsClosed Q := (isClosed_le continuous_const (continuous_apply_fin_two 0)).inter
    (isClosed_le continuous_const (continuous_apply_fin_two 1))
  have hDcl : IsClosed D := isClosed_eq (continuous_apply_fin_two 0) continuous_const
  -- `φ = -√(ξ₁ ξ₂)` is convex on the quadrant
  have hφ : ConvexOn ℝ Q φ := by
    refine ⟨hQc, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Real.sqrt_mul hx.1, Real.sqrt_mul hy.1]
    have key : a * (√(x 0) * √(x 1)) + b * (√(y 0) * √(y 1)) ≤
        √((a * x 0 + b * y 0) * (a * x 1 + b * y 1)) := by
      have hp : 0 ≤ (a * x 0 + b * y 0) * (a * x 1 + b * y 1) :=
        mul_nonneg (by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1])
          (by nlinarith [mul_nonneg ha hx.2, mul_nonneg hb hy.2])
      rw [Real.le_sqrt (by positivity) hp]
      have e1 := Real.sq_sqrt hx.1
      have e2 := Real.sq_sqrt hx.2
      have e3 := Real.sq_sqrt hy.1
      have e4 := Real.sq_sqrt hy.2
      have e : (a * x 0 + b * y 0) * (a * x 1 + b * y 1) = (a * √(x 0) ^ 2 + b * √(y 0) ^ 2) *
          (a * √(x 1) ^ 2 + b * √(y 1) ^ 2) := by rw [e1, e2, e3, e4]
      rw [e]
      nlinarith [mul_nonneg (mul_nonneg ha hb)
        (sq_nonneg (√(x 0) * √(y 1) - √(x 1) * √(y 0)))]
    linarith
  have hf : ConvexFun f := convexFun_coe_add_convexIndicator_iff.2 hφ
  have hg : ConvexFun g := convexFun_convexIndicator_iff.2 hDc
  have hφc : Continuous φ :=
    (Real.continuous_sqrt.comp ((continuous_apply_fin_two 0).mul (continuous_apply_fin_two 1))).neg
  have hflsc : LowerSemicontinuous f :=
    LowerSemicontinuous.add_ereal (Continuous.lowerSemicontinuous_coe hφc)
      (lowerSemicontinuous_convexIndicator_iff.2 hQcl)
  have hglsc : LowerSemicontinuous g := lowerSemicontinuous_convexIndicator_iff.2 hDcl
  have hfQ : ∀ v ∈ Q, f v = φ v := fun v hv ↦ by
    simp only [f, Pi.add_apply, convexIndicator_of_mem hv, add_zero]
  have hfnQ : ∀ v ∉ Q, f v = ⊤ := fun v hv ↦ by
    simp only [f, Pi.add_apply, convexIndicator_of_notMem hv, EReal.coe_add_top]
  have hfb : ∀ v, ⊥ < f v := fun v ↦ by
    by_cases hv : v ∈ Q
    · rw [hfQ v hv]; exact EReal.bot_lt_coe _
    · rw [hfnQ v hv]; exact bot_lt_top
  have hdomf : effectiveDomain f = Q := ext fun v ↦ by
    by_cases hv : v ∈ Q
    · simp only [mem_effectiveDomain, hfQ v hv, EReal.coe_lt_top, hv]
    · simp only [mem_effectiveDomain, hfnQ v hv, lt_self_iff_false, hv]
  have hdomg : effectiveDomain g = D := effectiveDomain_convexIndicator D
  have h0Q : (0 : ℝ²) ∈ Q := ⟨by simp, by simp⟩
  have h0D : (0 : ℝ²) ∈ D := by simp [D]
  have hQD : Q - D = {v : ℝ² | 0 ≤ v 0} := by
    ext v
    constructor
    · rintro ⟨q, hq, d, hd, rfl⟩
      simp only [D, mem_ofPred_eq] at hd
      simpa [hd] using hq.1
    · intro hv
      refine ⟨!₂[v 0, 0], ⟨by simpa using hv, by simp⟩, !₂[v 0, 0] - v, ?_, sub_sub_cancel _ _⟩
      simp [D]
  refine ⟨f, g, hf, hg, hflsc, hglsc, ⟨hfb, 0, hdomf ▸ h0Q⟩,
    ⟨fun v ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot D v), 0, hdomg ▸ h0D⟩, ?_, ?_, ?_, ?_⟩
  · -- the conical hull `ℝ₊ × ℝ` is closed
    rw [hdomf, hdomg, hQD]
    have : conicalHull {v : ℝ² | 0 ≤ v 0} = {v : ℝ² | 0 ≤ v 0} := by
      ext z
      rw [mem_conicalHull]
      constructor
      · rintro ⟨t, ht, hz⟩
        simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hz
        exact nonneg_of_mul_nonneg_right (by linarith) ht
      · intro hz
        exact ⟨1, one_pos, by simpa using hz⟩
    rw [this]
    exact isClosed_le continuous_const (continuous_apply_fin_two 0)
  · -- it is not a linear subspace: `0 ∉ sri (dom f - dom g)`
    rw [hdomf, hdomg, hQD, zero_mem_strongRelativeInterior_iff]
    rintro ⟨-, h⟩
    have he : (!₂[1, 0] : ℝ²) ∈ {v : ℝ² | 0 ≤ v 0} := by simp
    obtain ⟨t, ht, hz⟩ := h (-!₂[1, 0]) (subset_closure (Submodule.neg_mem _
      (Submodule.subset_span he)))
    simp only [mem_ofPred_eq, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hz
    simp at hz
    linarith
  · -- `(f + g)* 0 = 0`
    refine le_antisymm (fenchelConjugate_le_iff.2 fun v ↦ ?_) ?_
    · rw [inner_zero_right, EReal.coe_zero, zero_sub, EReal.neg_le, neg_zero]
      by_cases hv : v ∈ Q
      · by_cases hvD : v ∈ D
        · simp only [D, mem_ofPred_eq] at hvD
          rw [Pi.add_apply, hfQ v hv, show g v = 0 from convexIndicator_of_mem (by exact hvD)]
          simp [φ, hvD]
        · rw [Pi.add_apply, show g v = ⊤ from convexIndicator_of_notMem hvD,
            EReal.add_top_of_ne_bot (hfb v).ne']
          exact le_top
      · rw [Pi.add_apply, hfnQ v hv, EReal.top_add_of_ne_bot (convexIndicator_ne_bot D v)]
        exact le_top
    · have h := inner_sub_le_fenchelConjugate (f + g) 0 0
      rw [Pi.add_apply, hfQ 0 h0Q, show g 0 = 0 from convexIndicator_of_mem h0D] at h
      simpa [φ] using h
  · -- `(f* □ g*) 0 = ⊤`
    refine top_le_iff.1 (le_iInf fun v ↦ ?_)
    rw [zero_sub]
    by_cases hv : v 1 = 0
    · have hfv : fenchelConjugate f v = ⊤ := by
        refine (EReal.eq_top_iff_forall_lt _).2 fun r ↦ ?_
        set n : ℝ := |r| + |v 0| + 1
        have hn : 0 ≤ n := by positivity
        have hmem : (!₂[1, n ^ 2] : ℝ²) ∈ Q := ⟨by simp, by simp [sq_nonneg]⟩
        refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate f (!₂[1, n ^ 2]) v)
        rw [hfQ _ hmem, ← EReal.coe_sub, EReal.coe_lt_coe_iff, inner_eq_fin_two]
        simp only [φ]
        simp [hv, Real.sqrt_sq hn]
        nlinarith [le_abs_self r, neg_abs_le (v 0)]
      rw [hfv, EReal.top_add_of_ne_bot (bot_lt_fenchelConjugate (hdomg ▸ h0D) _).ne']
    · have hgv : fenchelConjugate g (-v) = ⊤ := by
        refine (EReal.eq_top_iff_forall_lt _).2 fun r ↦ ?_
        have hmem : (!₂[0, -(r + 1) / v 1] : ℝ²) ∈ D := by simp [D]
        refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate g (!₂[0, -(r + 1) / v 1]) (-v))
        rw [show g (!₂[0, -(r + 1) / v 1]) = 0 from convexIndicator_of_mem hmem, sub_zero,
          EReal.coe_lt_coe_iff, inner_eq_fin_two]
        have e : 0 * -v 0 + -(r + 1) / v 1 * -v 1 = r + 1 := by
          field_simp
          ring
        simp only [PiLp.neg_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e ⊢
        linarith
      rw [hgv, EReal.add_top_of_ne_bot (bot_lt_fenchelConjugate (hdomf ▸ h0Q) _).ne']

end Counterexample

section NotLowerSemicontinuous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lower semicontinuity cannot be dropped in the Attouch–Brézis theorem**
[BC, Remark 15.4 (iii)][BC]: on every infinite-dimensional Hilbert space, a discontinuous linear
functional `f = φ` (`ConvexAnalysis.exists_not_continuous_of_not_finiteDimensional`) and
`g = ι_{0}` are proper and convex with `0 ∈ core (dom f - dom g)` (as `dom f = H`), and `g` is
lower semicontinuous; but `(f + g)* = ι_{0}* ≡ 0` while `f* ≡ ⊤` (a real upper bound of `f*` at
`u` would force `φ = ⟪·, u⟫`), so `f* □ g* ≡ ⊤`. So `f` is not lower semicontinuous, by
`ConvexAnalysis.fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_core`. -/
theorem exists_fenchelConjugate_add_ne_infimalConvolution_of_not_finiteDimensional
    (hH : ¬ FiniteDimensional ℝ H) :
    ∃ f g : H → EReal, ConvexFun f ∧ ConvexFun g ∧ ¬ LowerSemicontinuous f ∧
      LowerSemicontinuous g ∧ IsProper f ∧ IsProper g ∧
      (0 : H) ∈ core (effectiveDomain f - effectiveDomain g) ∧
      fenchelConjugate (f + g) = 0 ∧
      infimalConvolution (fenchelConjugate f) (fenchelConjugate g) = fun _ ↦ ⊤ := by
  obtain ⟨φ, hφ⟩ := exists_not_continuous_of_not_finiteDimensional hH
  set f : H → EReal := fun x ↦ (φ x : EReal)
  set g : H → EReal := convexIndicator {0}
  have hf : ConvexFun f := convexFun_coe_iff.2 (φ.convexOn convex_univ)
  have hg : ConvexFun g := convexFun_convexIndicator_iff.2 (convex_singleton 0)
  have hglsc : LowerSemicontinuous g :=
    lowerSemicontinuous_convexIndicator_iff.2 isClosed_singleton
  have hfg : f + g = g := by
    ext x
    by_cases hx : x = 0
    · subst hx
      simp [f, g, convexIndicator_of_mem]
    · simp [f, g, convexIndicator_of_notMem (show x ∉ ({0} : Set H) from hx)]
  have hg0 : fenchelConjugate g = 0 := by
    ext u
    simp [g, fenchelConjugate_convexIndicator, supportFunction]
  have hftop : ∀ u, fenchelConjugate f u = ⊤ := by
    intro u
    by_contra hne
    have hc := EReal.le_coe_toReal hne
    set c := (fenchelConjugate f u).toReal
    have hle : ∀ x, ⟪x, u⟫_ℝ - φ x ≤ c := fun x ↦ by
      have := (le_iSup (fun x ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x) x).trans hc
      rwa [← EReal.coe_sub, EReal.coe_le_coe_iff] at this
    have heq : ∀ x, φ x = ⟪x, u⟫_ℝ := by
      intro x
      by_contra hx
      have hd : ⟪x, u⟫_ℝ - φ x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      have := hle (((|c| + 1) / (⟪x, u⟫_ℝ - φ x)) • x)
      rw [real_inner_smul_left, map_smul, smul_eq_mul, ← mul_sub, div_mul_cancel₀ _ hd] at this
      linarith [le_abs_self c]
    exact hφ (by
      rw [show (φ : H → ℝ) = fun x ↦ ⟪x, u⟫_ℝ from funext heq]
      exact continuous_id.inner continuous_const)
  have hconv : infimalConvolution (fenchelConjugate f) (fenchelConjugate g) = fun _ ↦ ⊤ := by
    ext u
    simp [infimalConvolution, hftop, hg0]
  have hcore : (0 : H) ∈ core (effectiveDomain f - effectiveDomain g) :=
    zero_mem_core_iff.2 fun z ↦ ⟨1, one_pos, z, EReal.coe_lt_top _, 0,
      by simp [g], by simp⟩
  have hfg0 : fenchelConjugate (f + g) = 0 := by rw [hfg, hg0]
  refine ⟨f, g, hf, hg, fun hflsc ↦ ?_, hglsc, isProper_coe _,
    ⟨fun x ↦ bot_lt_iff_ne_bot.2 (convexIndicator_ne_bot _ x), 0,
      by simp [g]⟩, hcore, hfg0, hconv⟩
  have := congrFun (fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_core hf hg hflsc hglsc
    hcore) 0
  rw [hfg0, hconv] at this
  simp at this

end NotLowerSemicontinuous

end ConvexAnalysis
