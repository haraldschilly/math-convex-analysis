/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IterateConvergence
public import ConvexAnalysis.Minty

/-!
# Splitting methods for the sum of two maximal monotone operators

Splitting methods find a zero of `A + B`, `0 ∈ A x + B x`, for maximal monotone operators
`A, B : H → Set H` on a real Hilbert space, using the resolvents `J_{γ A} = (id + γ A)⁻¹` and
`J_{γ B}` (Minty's theorem, `Minty.lean`) separately and never the resolvent of the sum. With
`A = ∂g` and `B = ∂f` they minimize `f + g`. Both methods here are fixed point iterations of
averaged maps, so their convergence follows from the Krasnosel'skiĭ–Mann theorem in `Fejer.lean`.

* The **forward–backward method** `x (k + 1) = J_{γ A} (x k - γ B x k)` for a single-valued
  cocoercive `B`: an explicit (forward) step with `B` and an implicit (backward) step with `A`.
* The **Douglas–Rachford method**
  `x (k + 1) = x k + ρ k (J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k)` for two set-valued
  operators. The governing sequence `x k` converges weakly to a fixed point `z` of the
  Douglas–Rachford operator, the shadow sequence `J_{γ A} x k` weakly to the zero `J_{γ A} z`
  of `A + B`.

## Main definitions

* `ConvexAnalysis.douglasRachfordStep A B γ`: the Douglas–Rachford operator
  `T x = x + J_{γ B} (2 J_{γ A} x - x) - J_{γ A} x`, that is `(id + R_{γ B} R_{γ A}) / 2` with the
  reflected resolvents `R = 2 J - id`.

## Main statements

* `ConvexAnalysis.IsMaximalMonotone.mem_and_neg_mem_of_tendsto_toWeakSpace`: if `u k ∈ A (x k)`,
  `v k ∈ B (y k)`, `x ⇀ z`, `u ⇀ w`, `x k - y k → 0` and `u k + v k → 0`, then `w ∈ A z` and
  `-w ∈ B z` ([BC, Corollary 26.6][BC]); this identifies the weak limits of splitting methods.
* `ConvexAnalysis.IsMaximalMonotone.isAveraged_forwardBackward`: for a maximal monotone `A` and a
  `1 / L`-cocoercive `B`, the forward–backward map `x ↦ J_{γ A} (x - γ B x)` is
  `2 / (4 - γ L)`-averaged for `0 < γ < 2 / L`; its fixed points are the zeros of `A + B`
  (`ConvexAnalysis.IsMaximalMonotone.fixedPoints_forwardBackward`).
* `ConvexAnalysis.IsMaximalMonotone.forwardBackward_relaxed_exists_tendsto_toWeakSpace`: the
  **forward–backward method**, relaxed with `ρ k ∈ [0, 2 - γ L / 2]` and
  `∑ ρ k (2 - γ L / 2 - ρ k) = ∞`, converges weakly to a zero of `A + B` if there is one
  ([BC, Theorem 26.14 (i)][BC]); without relaxation
  `ConvexAnalysis.IsMaximalMonotone.forwardBackward_exists_tendsto_toWeakSpace`. With
  `A = ∂g` and `B = f'` this is the relaxed proximal gradient method for `f + g`
  (`ConvexAnalysis.forwardBackward_relaxed_exists_tendsto_toWeakSpace`,
  [BC, Corollary 28.9 (i)][BC]), whose case `ρ k = 1` is
  `ConvexAnalysis.forwardBackward_exists_tendsto_toWeakSpace` of `IterateConvergence.lean`.
* `ConvexAnalysis.IsMaximalMonotone.isFirmlyNonexpansive_douglasRachfordStep`: the
  Douglas–Rachford operator is firmly nonexpansive ([BC, Proposition 26.1 (iii)(a)][BC]), and
  `J_{γ A}` maps its fixed points onto the zeros of `A + B`
  (`ConvexAnalysis.IsMaximalMonotone.image_fixedPoints_douglasRachfordStep`,
  [BC, Proposition 26.1 (iii)(b)][BC]).
* `ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`: the
  **Douglas–Rachford method** with `ρ k ∈ [0, 2]` and `∑ ρ k (2 - ρ k) = ∞`: if `A + B` has a
  zero, then `x k ⇀ z` for a fixed point `z` of the Douglas–Rachford operator,
  `J_{γ A} z` is a zero of `A + B`, and the shadow sequence `J_{γ A} x k` converges weakly to
  `J_{γ A} z` ([BC, Theorem 26.11 (i)–(iii)][BC]); the residual
  `J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k` tends to `0`
  (`ConvexAnalysis.IsMaximalMonotone.douglasRachford_tendsto_sub`).
* `ConvexAnalysis.douglasRachford_exists_tendsto_toWeakSpace`: the Douglas–Rachford method for
  `f + g`, with `J_{γ ∂f} = prox_{γ f}`: if `∂f z + ∂g z ∋ 0` for some `z`, the shadow sequence
  `prox_{γ f} x k` converges weakly to a minimizer of `f + g` ([BC, Corollary 28.3][BC]).
* In finite dimension all these sequences converge in norm: the names without `toWeakSpace`.

## Implementation notes

The multiple `γ A` is written `fun y ↦ γ • A y` and the resolvent as the function
`ConvexAnalysis.resolventMap`, as in `Minty.lean`. The zeros of `A + B` are written
`0 ∈ A z + B z` (pointwise sum of sets), and `0 ∈ A z + {B z}` for a single-valued `B`, as in
`ConvexAnalysis.IsMaximalMonotone.resolventMap_const_smul_sub_smul_eq_self_iff`. Cocoercivity of
`B` is the hypothesis `‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫` with `L ≥ 0`, as in
`Cocoercive.lean`: `B` is `β`-cocoercive in the sense of [BC] with `β = 1 / L`, and the step
condition `γ < 2 β` of [BC] is `γ L < 2`.

[BC, (26.29)][BC] applies the resolvent of `B` first; here, as in [Lions–Mercier][LionsMercier1979],
the resolvent of `A` is applied first, which is [BC]'s iteration with `A` and `B` exchanged. The
governing sequence converges weakly by the Krasnosel'skiĭ–Mann theorem for the nonexpansive map
`R_{γ B} R_{γ A}`. For the shadow sequence, [BC] shows that the graph of `A × B⁻¹` plus a skew
operator is maximal monotone (Proposition 26.5); here the limit of the monotonicity inequalities
is tested directly with the resolvents of `A` and `B`, which needs only Minty's theorem
(`ConvexAnalysis.IsMaximalMonotone.mem_and_neg_mem_of_tendsto_toWeakSpace`).

Searched on 2026-12-01 (Mathlib `5a27f5e`): Mathlib has no monotone operators, resolvents or
splitting methods, and no open pull request on forward–backward or Douglas–Rachford splitting.
optlib formalizes ADMM in finite dimension (`Optlib/Algorithm/ADMM`) but has no monotone
operators and no Douglas–Rachford method; nothing was adapted.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 26 and 28.
* [P.-L. Lions, B. Mercier, *Splitting algorithms for the sum of two nonlinear
  operators*][LionsMercier1979], SIAM J. Numer. Anal. 16 (1979), 964–979.

## Tags

operator splitting, forward–backward splitting, Douglas–Rachford splitting, maximal monotone
operator, resolvent, cocoercive operator, Krasnosel'skiĭ–Mann iteration, weak convergence
-/

@[expose] public section

open Set Filter Topology Bornology Finset Function
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A B : H → Set H} {γ : ℝ}

section WeakClosedness

/-- **Weak closedness of a pair of maximal monotone operators** [BC, Corollary 26.6][BC]: if
`u k ∈ A (x k)`, `v k ∈ B (y k)`, `x ⇀ z` and `u ⇀ w` weakly, and `x k - y k → 0` and
`u k + v k → 0` in norm, then `w ∈ A z` and `-w ∈ B z`, so `0 ∈ A z + B z`. The graph of a
maximal monotone operator is not weakly sequentially closed; here the coupling of the two
sequences makes the cross terms `⟪x k, u k⟫ + ⟪y k, v k⟫` converge. [BC] derives the result from
[BC, Proposition 26.5][BC]; here the limit of the monotonicity inequalities is tested with the
resolvents `J_A (z + w)` and `J_B (z - w)`. -/
theorem IsMaximalMonotone.mem_and_neg_mem_of_tendsto_toWeakSpace [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {x u y v : ℕ → H} {z w : H}
    (hu : ∀ k, u k ∈ A (x k)) (hv : ∀ k, v k ∈ B (y k))
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H w)))
    (hxy : Tendsto (fun k ↦ x k - y k) atTop (𝓝 0))
    (huv : Tendsto (fun k ↦ u k + v k) atTop (𝓝 0)) : w ∈ A z ∧ -w ∈ B z := by
  -- `y ⇀ z` and `v ⇀ -w`
  have hy : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    have h := hx.sub (tendsto_toWeakSpace_of_tendsto hxy)
    rw [map_zero, sub_zero] at h
    exact h.congr fun k ↦ by rw [← map_sub, sub_sub_cancel]
  have hv' : Tendsto (fun k ↦ toWeakSpace ℝ H (v k)) atTop (𝓝 (toWeakSpace ℝ H (-w))) := by
    have h := (tendsto_toWeakSpace_of_tendsto huv).sub hw
    rw [map_zero, zero_sub, ← map_neg] at h
    exact h.congr fun k ↦ by rw [← map_sub, add_sub_cancel_left]
  -- the limit of the monotonicity inequalities
  have key : ∀ a a' b b', a' ∈ A a → b' ∈ B b →
      0 ≤ ⟪z - a, w - a'⟫_ℝ + ⟪z - b, -w - b'⟫_ℝ := by
    intro a a' b b' ha hb
    have h1 : Tendsto (fun k ↦ ⟪u k, x k - y k⟫_ℝ) atTop (𝓝 0) := by
      simpa using tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hw hxy
    have h2 : Tendsto (fun k ↦ ⟪y k, u k + v k⟫_ℝ) atTop (𝓝 0) := by
      simpa using tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hy huv
    have hlim := ((((h1.add h2).sub (tendsto_inner_of_tendsto_toWeakSpace hx a')).sub
      (tendsto_inner_of_tendsto_toWeakSpace hw a)).sub
      (tendsto_inner_of_tendsto_toWeakSpace hy b')).sub
      (tendsto_inner_of_tendsto_toWeakSpace hv' b)
    have hk : ∀ k, -(⟪a, a'⟫_ℝ + ⟪b, b'⟫_ℝ) ≤ ⟪u k, x k - y k⟫_ℝ + ⟪y k, u k + v k⟫_ℝ -
        ⟪x k, a'⟫_ℝ - ⟪u k, a⟫_ℝ - ⟪y k, b'⟫_ℝ - ⟪v k, b⟫_ℝ := by
      intro k
      have h := add_nonneg (hA.1 (hu k) ha) (hB.1 (hv k) hb)
      simp only [inner_sub_left, inner_sub_right, inner_add_right] at h ⊢
      linarith [real_inner_comm (u k) a, real_inner_comm (v k) b, real_inner_comm (u k) (x k),
        real_inner_comm (u k) (y k)]
    have h3 := ge_of_tendsto' hlim hk
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right] at h3 ⊢
    linarith [real_inner_comm w a, real_inner_comm w b]
  -- test with the resolvents at `z + w` and `z - w`
  have hp := hA.sub_resolventMap_mem (z + w)
  have hq := hB.sub_resolventMap_mem (z - w)
  set p := resolventMap A (z + w)
  set q := resolventMap B (z - w)
  have h := key p _ q _ hp hq
  rw [show w - (z + w - p) = -(z - p) by abel, show -w - (z - w - q) = -(z - q) by abel,
    inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  have hpz : p = z := by
    have h0 : ‖z - p‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z - p‖, sq_nonneg ‖z - q‖]
    exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))).symm
  have hqz : q = z := by
    have h0 : ‖z - q‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z - p‖, sq_nonneg ‖z - q‖]
    exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))).symm
  rw [hpz, add_sub_cancel_left] at hp
  rw [hqz, sub_sub_cancel_left] at hq
  exact ⟨hp, hq⟩

end WeakClosedness

section ForwardBackward

variable {B : H → H} {L : ℝ} {x : ℕ → H}

/-- **The forward–backward map is averaged** [BC, Proposition 26.1 (iv)(d)][BC]: for a maximal
monotone `A` and a `1 / L`-cocoercive `B`, `‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫` with `L ≥ 0`,
the map `x ↦ J_{γ A} (x - γ B x)` is `2 / (4 - γ L)`-averaged for `0 < γ < 2 / L`. -/
theorem IsMaximalMonotone.isAveraged_forwardBackward [CompleteSpace H] (hA : IsMaximalMonotone A)
    (hL0 : 0 ≤ L) (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ)
    (hγL : γ * L < 2) :
    IsAveraged (2 / (4 - γ * L)) fun x ↦ resolventMap (fun y ↦ γ • A y) (x - γ • B x) :=
  (hA.const_smul hγ).isFirmlyNonexpansive_resolventMap.isAveraged_comp_sub_smul hL0 hB hγ.le hγL

/-- The fixed points of the forward–backward map `x ↦ J_{γ A} (x - γ B x)`, for a maximal monotone
`A`, any `B : H → H` and `γ > 0`, are the zeros of `A + B` [BC, Proposition 26.1 (iv)(a)][BC]. -/
theorem IsMaximalMonotone.fixedPoints_forwardBackward [CompleteSpace H] (hA : IsMaximalMonotone A)
    (hγ : 0 < γ) :
    fixedPoints (fun x ↦ resolventMap (fun y ↦ γ • A y) (x - γ • B x)) =
      {z | 0 ∈ A z + {B z}} := by
  ext z
  exact hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ

/-- **Convergence of the relaxed forward–backward method** [BC, Theorem 26.14 (i)][BC]: for a
maximal monotone `A`, a `1 / L`-cocoercive `B` (`L ≥ 0`), a step `0 < γ < 2 / L`, relaxation
parameters `ρ k ∈ [0, δ]` with `δ = 2 - γ L / 2` and `∑ ρ k (δ - ρ k) = ∞`, and a zero of `A + B`,
the iterates `x (k + 1) = x k + ρ k (J_{γ A} (x k - γ B x k) - x k)` converge weakly to a zero of
`A + B`. -/
theorem IsMaximalMonotone.forwardBackward_relaxed_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (resolventMap (fun y ↦ γ • A y) (x k - γ • B (x k)) - x k))
    {xs : H} (hxs : 0 ∈ A xs + {B xs}) :
    ∃ z, 0 ∈ A z + {B z} ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hinv : (2 / (4 - γ * L))⁻¹ = 2 - γ * L / 2 := by
    rw [inv_div]
    ring
  rw [← hinv] at hρ hsum
  have hT := hA.isAveraged_forwardBackward hL0 hB hγ hγL
  obtain ⟨z, hz, h⟩ := hT.krasnoselskiiMann_exists_tendsto_toWeakSpace
    ⟨xs, (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).2 hxs⟩ hρ hsum hx
  exact ⟨z, (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).1 hz, h⟩

/-- **Convergence of the forward–backward method** [BC, Theorem 26.14 (i)][BC] (the case
`ρ k = 1`): for a maximal monotone `A`, a `1 / L`-cocoercive `B` (`L ≥ 0`), a step
`0 < γ < 2 / L` and a zero of `A + B`, the iterates `x (k + 1) = J_{γ A} (x k - γ B x k)` converge
weakly to a zero of `A + B`. -/
theorem IsMaximalMonotone.forwardBackward_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = resolventMap (fun y ↦ γ • A y) (x k - γ • B (x k)))
    {xs : H} (hxs : 0 ∈ A xs + {B xs}) :
    ∃ z, 0 ∈ A z + {B z} ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hT := hA.isAveraged_forwardBackward hL0 hB hγ hγL
  obtain ⟨z, hz, h⟩ := hT.picard_exists_tendsto_toWeakSpace
    ⟨xs, (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).2 hxs⟩ hx
  exact ⟨z, (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).1 hz, h⟩

/-- **Convergence of the relaxed forward–backward method** in finite dimension (from
[BC, Theorem 26.14 (i)][BC]): the iterates converge in norm to a zero of `A + B`. -/
theorem IsMaximalMonotone.forwardBackward_relaxed_exists_tendsto [FiniteDimensional ℝ H]
    (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (resolventMap (fun y ↦ γ • A y) (x k - γ • B (x k)) - x k))
    {xs : H} (hxs : 0 ∈ A xs + {B xs}) : ∃ z, 0 ∈ A z + {B z} ∧ Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ :=
    hA.forwardBackward_relaxed_exists_tendsto_toWeakSpace hL0 hB hγ hγL hρ hsum hx hxs
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

/-- **Convergence of the forward–backward method** in finite dimension (from
[BC, Theorem 26.14 (i)][BC]): the iterates `x (k + 1) = J_{γ A} (x k - γ B x k)` converge in norm
to a zero of `A + B`. -/
theorem IsMaximalMonotone.forwardBackward_exists_tendsto [FiniteDimensional ℝ H]
    (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = resolventMap (fun y ↦ γ • A y) (x k - γ • B (x k)))
    {xs : H} (hxs : 0 ∈ A xs + {B xs}) : ∃ z, 0 ∈ A z + {B z} ∧ Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ := hA.forwardBackward_exists_tendsto_toWeakSpace hL0 hB hγ hγL hx hxs
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

end ForwardBackward

section ProximalGradient

variable {f : H → ℝ} {f' : H → H} {L : ℝ} {g : H → EReal} {x : ℕ → H}

/-- For a convex `f` differentiable at `z` and a proper convex `g`, the zeros of `∂g + f'` are the
minimizers of `f + g`: `0 ∈ ∂g z + {f' z}` iff `z` minimizes `f + g`. -/
theorem zero_mem_subdifferential_add_singleton_iff [CompleteSpace H] (hf : ConvexOn ℝ univ f)
    {z : H} (hf' : HasGradientAt f (f' z) z) (hg : ConvexFun g) (hgp : IsProper g) :
    0 ∈ subdifferential g z + {f' z} ↔ IsMinOn (fun w ↦ (f w : EReal) + g w) univ z := by
  rw [← hasSubgradientAt_neg_iff_isMinOn hf hf' hg hgp, add_singleton, mem_image]
  simp only [add_eq_zero_iff_eq_neg, exists_eq_right, mem_subdifferential]

/-- **Convergence of the relaxed proximal gradient method** [BC, Corollary 28.9 (i)][BC]: for a
convex `f` with an `L`-Lipschitz gradient `f'` (`L ≥ 0`), a proper lower semicontinuous convex
`g`, a step `0 < γ < 2 / L`, relaxation parameters `ρ k ∈ [0, δ]`, `δ = 2 - γ L / 2`, with
`∑ ρ k (δ - ρ k) = ∞`, and a minimizer of `f + g`, the iterates
`x (k + 1) = x k + ρ k (prox_{γ g} (x k - γ f' (x k)) - x k)` converge weakly to a minimizer of
`f + g`. This is the forward–backward method with `A = ∂g` and `B = f'`
(`ConvexAnalysis.IsMaximalMonotone.forwardBackward_relaxed_exists_tendsto_toWeakSpace`); the case
`ρ k = 1` is `ConvexAnalysis.forwardBackward_exists_tendsto_toWeakSpace`. -/
theorem forwardBackward_relaxed_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (proxGradStep f' g γ (x k) - x k)) {xs : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hJ := hg.resolventMap_const_smul_subdifferential hglsc hgp hγ
  have hA := hg.isMaximalMonotone_subdifferential hglsc hgp
  obtain ⟨z, hz, h⟩ := hA.forwardBackward_relaxed_exists_tendsto_toWeakSpace hL0
    (norm_sub_sq_le_mul_inner hf hf' hL) hγ hγL hρ hsum (fun k ↦ by rw [hJ]; exact hx k)
    ((zero_mem_subdifferential_add_singleton_iff hf (hf' xs) hg hgp).2 hxs)
  exact ⟨z, (zero_mem_subdifferential_add_singleton_iff hf (hf' z) hg hgp).1 hz, h⟩

/-- **Convergence of the relaxed proximal gradient method** in finite dimension (from
[BC, Corollary 28.9 (i)][BC]): the iterates converge in norm to a minimizer of `f + g`. -/
theorem forwardBackward_relaxed_exists_tendsto [FiniteDimensional ℝ H]
    (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (proxGradStep f' g γ (x k) - x k)) {xs : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ∃ z, IsMinOn (fun w ↦ (f w : EReal) + g w) univ z ∧ Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ := forwardBackward_relaxed_exists_tendsto_toWeakSpace hf hf' hL0 hL hg hglsc hgp
    hγ hγL hρ hsum hx hxs
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

end ProximalGradient

section DouglasRachford

/-- The **Douglas–Rachford operator** of `A` and `B` with step `γ`,
`T x = x + J_{γ B} (2 J_{γ A} x - x) - J_{γ A} x` ([BC, (26.6)][BC] is `T_{γ B, γ A}` with the
roles of `A` and `B` exchanged). With the reflected resolvents `R = 2 J - id` it is
`(id + R_{γ B} R_{γ A}) / 2`. -/
noncomputable def douglasRachfordStep (A B : H → Set H) (γ : ℝ) (x : H) : H :=
  x + resolventMap (fun y ↦ γ • B y) ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x) -
    resolventMap (fun y ↦ γ • A y) x

/-- `x` is a fixed point of the Douglas–Rachford operator iff
`J_{γ B} (2 J_{γ A} x - x) = J_{γ A} x`. -/
theorem douglasRachfordStep_eq_self_iff {x : H} :
    douglasRachfordStep A B γ x = x ↔
      resolventMap (fun y ↦ γ • B y) ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x) =
        resolventMap (fun y ↦ γ • A y) x := by
  rw [douglasRachfordStep, add_sub_assoc, add_eq_left, sub_eq_zero]

/-- The Douglas–Rachford operator is `(id + R_{γ B} R_{γ A}) / 2`, with the reflected resolvents
`R = 2 J - id`. -/
theorem douglasRachfordStep_eq (x : H) :
    douglasRachfordStep A B γ x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) •
      ((2 : ℝ) • resolventMap (fun y ↦ γ • B y) ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x) -
        ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x)) := by
  rw [douglasRachfordStep]
  module

/-- The composition `R_{γ B} R_{γ A}` of the reflected resolvents of maximal monotone `A` and `B`
is nonexpansive [BC, Corollary 23.11 (ii)][BC]. -/
theorem IsMaximalMonotone.lipschitzWith_reflection_comp_reflection [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) :
    LipschitzWith 1 fun x ↦
      (2 : ℝ) • resolventMap (fun y ↦ γ • B y) ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x) -
        ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x) := by
  simpa [Function.comp_def] using (hB.const_smul hγ).lipschitzWith_two_smul_resolventMap_sub.comp
    (hA.const_smul hγ).lipschitzWith_two_smul_resolventMap_sub

/-- The **Douglas–Rachford operator is firmly nonexpansive** [BC, Proposition 26.1 (iii)(a)][BC]
for maximal monotone `A`, `B` and `γ > 0`. -/
theorem IsMaximalMonotone.isFirmlyNonexpansive_douglasRachfordStep [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) :
    IsFirmlyNonexpansive (douglasRachfordStep A B γ) := by
  rw [isFirmlyNonexpansive_iff_isAveraged_half]
  have h := isAveraged_one_sub_smul_add_smul (hA.lipschitzWith_reflection_comp_reflection hB hγ)
    (α := 1 / 2) (by norm_num)
  have e : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [e] at h
  convert h using 1
  funext x
  exact douglasRachfordStep_eq x

/-- At a fixed point `x` of the Douglas–Rachford operator, `J_{γ A} x` is a zero of `A + B`. -/
theorem IsMaximalMonotone.zero_mem_add_of_douglasRachfordStep_eq [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {x : H} (hx : douglasRachfordStep A B γ x = x) :
    0 ∈ A (resolventMap (fun y ↦ γ • A y) x) + B (resolventMap (fun y ↦ γ • A y) x) := by
  rw [douglasRachfordStep_eq_self_iff] at hx
  set p := resolventMap (fun y ↦ γ • A y) x
  have hpA : x - p ∈ γ • A p := (hA.const_smul hγ).sub_resolventMap_mem x
  have hpB : p - x ∈ γ • B p := by
    have h := (hB.const_smul hγ).sub_resolventMap_mem ((2 : ℝ) • p - x)
    rw [hx, show (2 : ℝ) • p - x - p = p - x by module] at h
    exact h
  rw [mem_smul_set_iff_inv_smul_mem₀ hγ.ne'] at hpA hpB
  refine ⟨_, hpA, _, hpB, ?_⟩
  change γ⁻¹ • (x - p) + γ⁻¹ • (p - x) = 0
  rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero]

/-- If `0 ∈ A p + B p`, with `a ∈ A p` and `-a ∈ B p`, then `p + γ a` is a fixed point of the
Douglas–Rachford operator, and `J_{γ A} (p + γ a) = p`. -/
theorem IsMaximalMonotone.douglasRachfordStep_add_smul [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {p a : H} (ha : a ∈ A p) (hb : -a ∈ B p) :
    resolventMap (fun y ↦ γ • A y) (p + γ • a) = p ∧
      douglasRachfordStep A B γ (p + γ • a) = p + γ • a := by
  have hJA : resolventMap (fun y ↦ γ • A y) (p + γ • a) = p :=
    (hA.const_smul hγ).resolventMap_eq_iff.2 (by
      rw [add_sub_cancel_left]
      exact smul_mem_smul_set ha)
  refine ⟨hJA, douglasRachfordStep_eq_self_iff.2 ?_⟩
  rw [hJA]
  refine (hB.const_smul hγ).resolventMap_eq_iff.2 ?_
  rw [show (2 : ℝ) • p - (p + γ • a) - p = γ • -a by module]
  exact smul_mem_smul_set hb

/-- `J_{γ A}` maps the fixed points of the Douglas–Rachford operator onto the zeros of `A + B`
[BC, Proposition 26.1 (iii)(b)][BC] (with `A` and `B` exchanged). In particular the operator has a
fixed point iff `A + B` has a zero [BC, Proposition 26.1 (iii)(d)][BC]. -/
theorem IsMaximalMonotone.image_fixedPoints_douglasRachfordStep [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) :
    resolventMap (fun y ↦ γ • A y) '' fixedPoints (douglasRachfordStep A B γ) =
      {z | 0 ∈ A z + B z} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hA.zero_mem_add_of_douglasRachfordStep_eq hB hγ hx
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [add_eq_zero_iff_eq_neg'] at hab
    subst hab
    obtain ⟨h1, h2⟩ := hA.douglasRachfordStep_add_smul hB hγ ha hb
    exact ⟨p + γ • a, h2, h1⟩

/-- The common core of the Douglas–Rachford theorems: the governing sequence converges weakly to a
fixed point of the operator, and the residual tends to `0`. -/
private theorem IsMaximalMonotone.douglasRachford_aux [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) -
        resolventMap (fun y ↦ γ • A y) (x k)))
    {xs : H} (hxs : 0 ∈ A xs + B xs) :
    (∃ z, douglasRachfordStep A B γ z = z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) ∧
    Tendsto (fun k ↦ resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) -
        resolventMap (fun y ↦ γ • A y) (x k)) atTop (𝓝 0) := by
  set JA := resolventMap (fun y ↦ γ • A y)
  set JB := resolventMap (fun y ↦ γ • B y)
  set N : H → H := fun x ↦ (2 : ℝ) • JB ((2 : ℝ) • JA x - x) - ((2 : ℝ) • JA x - x)
  have hN : LipschitzWith 1 N := hA.lipschitzWith_reflection_comp_reflection hB hγ
  have hNx : ∀ x, N x - x = (2 : ℝ) • (JB ((2 : ℝ) • JA x - x) - JA x) := fun x ↦ by
    simp only [N]
    module
  have hfixN : ∀ x, N x = x ↔ douglasRachfordStep A B γ x = x := fun x ↦ by
    rw [douglasRachfordStep_eq_self_iff, ← sub_eq_zero, hNx, smul_eq_zero, sub_eq_zero]
    simp only [two_ne_zero, false_or]
    exact Iff.rfl
  -- a fixed point of `N`
  obtain ⟨a, ha, b, hb, hab⟩ := hxs
  rw [add_eq_zero_iff_eq_neg'] at hab
  subst hab
  have hfix : (fixedPoints N).Nonempty :=
    ⟨_, (hfixN _).2 (hA.douglasRachfordStep_add_smul hB hγ ha hb).2⟩
  -- the iteration is the Krasnosel'skiĭ–Mann iteration of `N` with `t k = ρ k / 2`
  have ht : ∀ k, ρ k / 2 ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨by linarith [(hρ k).1], by linarith [(hρ k).2]⟩
  have hsum' : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k / 2 * (1 - ρ k / 2)) atTop atTop := by
    have e : ∀ N, ∑ k ∈ range N, ρ k / 2 * (1 - ρ k / 2) =
        1 / 4 * ∑ k ∈ range N, ρ k * (2 - ρ k) := fun N ↦ by
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    simp_rw [e]
    exact hsum.const_mul_atTop (by norm_num)
  have hx' : ∀ k, x (k + 1) = x k + (ρ k / 2) • (N (x k) - x k) := fun k ↦ by
    rw [hNx, smul_smul, div_mul_cancel₀ _ two_ne_zero]
    exact hx k
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, h⟩ := krasnoselskiiMann_exists_tendsto_toWeakSpace hN hfix ht hsum' hx'
    exact ⟨z, (hfixN z).1 hz, h⟩
  · have h := (krasnoselskiiMann_tendsto_sub hN hfix ht hsum' hx').const_smul (1 / 2 : ℝ)
    rw [smul_zero] at h
    refine h.congr fun k ↦ ?_
    rw [hNx, smul_smul]
    norm_num

/-- The **residual of the Douglas–Rachford method** tends to `0` [BC, Theorem 26.11 (ii)][BC]:
under the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`,
`J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k → 0`. -/
theorem IsMaximalMonotone.douglasRachford_tendsto_sub [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) -
        resolventMap (fun y ↦ γ • A y) (x k)))
    {xs : H} (hxs : 0 ∈ A xs + B xs) :
    Tendsto (fun k ↦ resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) -
        resolventMap (fun y ↦ γ • A y) (x k)) atTop (𝓝 0) :=
  (hA.douglasRachford_aux hB hγ hρ hsum hx hxs).2

/-- **Convergence of the Douglas–Rachford method** [BC, Theorem 26.11 (i)–(iii)][BC] (with `A`
and `B` exchanged; [Lions–Mercier][LionsMercier1979] for `ρ k = 1`): for maximal monotone `A`
and `B` such that `A + B` has a zero, a step `γ > 0` and relaxation parameters `ρ k ∈ [0, 2]` with
`∑ ρ k (2 - ρ k) = ∞`, the iteration
`x (k + 1) = x k + ρ k (J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k)` converges weakly to a fixed
point `z` of the Douglas–Rachford operator, `J_{γ A} z` is a zero of `A + B`, and the shadow
sequence `J_{γ A} x k` converges weakly to `J_{γ A} z`. -/
theorem IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) -
        resolventMap (fun y ↦ γ • A y) (x k)))
    {xs : H} (hxs : 0 ∈ A xs + B xs) :
    ∃ z, douglasRachfordStep A B γ z = z ∧
      0 ∈ A (resolventMap (fun y ↦ γ • A y) z) + B (resolventMap (fun y ↦ γ • A y) z) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (resolventMap (fun y ↦ γ • A y) (x k))) atTop
        (𝓝 (toWeakSpace ℝ H (resolventMap (fun y ↦ γ • A y) z))) := by
  obtain ⟨⟨z, hz, hxz⟩, hres⟩ := hA.douglasRachford_aux hB hγ hρ hsum hx hxs
  refine ⟨z, hz, hA.zero_mem_add_of_douglasRachfordStep_eq hB hγ hz, hxz, ?_⟩
  have hA' := hA.const_smul hγ
  have hB' := hB.const_smul hγ
  set JA := resolventMap (fun y ↦ γ • A y)
  set JB := resolventMap (fun y ↦ γ • B y)
  -- the shadow sequence is bounded
  have hbdd : IsBounded (range fun k ↦ JA (x k)) := by
    rw [show (fun k ↦ JA (x k)) = JA ∘ x from rfl, range_comp]
    exact hA'.lipschitzWith_resolventMap.isBounded_image
      (isBounded_range_of_tendsto_toWeakSpace hxz)
  refine tendsto_toWeakSpace_of_isBounded_of_forall_eq hbdd fun c φ hφ hc ↦ ?_
  -- a weak cluster point `c` of the shadow sequence is `J_{γ A} z`
  have hu : ∀ k, γ⁻¹ • (x (φ k) - JA (x (φ k))) ∈ A (JA (x (φ k))) := fun k ↦
    (mem_smul_set_iff_inv_smul_mem₀ hγ.ne' _ _).1 (hA'.sub_resolventMap_mem _)
  have hv : ∀ k, γ⁻¹ • ((2 : ℝ) • JA (x (φ k)) - x (φ k) - JB ((2 : ℝ) • JA (x (φ k)) - x (φ k)))
      ∈ B (JB ((2 : ℝ) • JA (x (φ k)) - x (φ k))) := fun k ↦
    (mem_smul_set_iff_inv_smul_mem₀ hγ.ne' _ _).1 (hB'.sub_resolventMap_mem _)
  have hres' := hres.comp hφ.tendsto_atTop
  have hxy : Tendsto (fun k ↦ JA (x (φ k)) - JB ((2 : ℝ) • JA (x (φ k)) - x (φ k))) atTop
      (𝓝 0) := by
    simpa using hres'.neg
  have huv : Tendsto (fun k ↦ γ⁻¹ • (x (φ k) - JA (x (φ k))) +
      γ⁻¹ • ((2 : ℝ) • JA (x (φ k)) - x (φ k) - JB ((2 : ℝ) • JA (x (φ k)) - x (φ k))))
      atTop (𝓝 0) := by
    have h := hxy.const_smul γ⁻¹
    rw [smul_zero] at h
    refine h.congr fun k ↦ ?_
    rw [← smul_add]
    congr 1
    module
  have hw : Tendsto (fun k ↦ toWeakSpace ℝ H (γ⁻¹ • (x (φ k) - JA (x (φ k))))) atTop
      (𝓝 (toWeakSpace ℝ H (γ⁻¹ • (z - c)))) := by
    have h := ((hxz.comp hφ.tendsto_atTop).sub hc).const_smul γ⁻¹
    rw [← map_sub, ← map_smul] at h
    exact h.congr fun k ↦ by simp only [Function.comp_apply, map_smul, map_sub]
  have h := (hA.mem_and_neg_mem_of_tendsto_toWeakSpace hB hu hv hc hw hxy huv).1
  rw [← mem_smul_set_iff_inv_smul_mem₀ hγ.ne'] at h
  exact (hA'.resolventMap_eq_iff.2 h).symm

/-- **Convergence of the Douglas–Rachford method** in finite dimension (from
[BC, Theorem 26.11][BC]): the governing sequence `x k` converges in norm to a fixed point `z` of
the Douglas–Rachford operator, and the shadow sequence `J_{γ A} x k` to the zero `J_{γ A} z` of
`A + B`. -/
theorem IsMaximalMonotone.douglasRachford_exists_tendsto [FiniteDimensional ℝ H]
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) -
        resolventMap (fun y ↦ γ • A y) (x k)))
    {xs : H} (hxs : 0 ∈ A xs + B xs) :
    ∃ z, douglasRachfordStep A B γ z = z ∧
      0 ∈ A (resolventMap (fun y ↦ γ • A y) z) + B (resolventMap (fun y ↦ γ • A y) z) ∧
      Tendsto x atTop (𝓝 z) ∧
      Tendsto (fun k ↦ resolventMap (fun y ↦ γ • A y) (x k)) atTop
        (𝓝 (resolventMap (fun y ↦ γ • A y) z)) := by
  obtain ⟨z, hz, h0, hxz, -⟩ :=
    hA.douglasRachford_exists_tendsto_toWeakSpace hB hγ hρ hsum hx hxs
  have hxz' := tendsto_of_tendsto_toWeakSpace hxz
  exact ⟨z, hz, h0, hxz',
    ((hA.const_smul hγ).continuous_resolventMap.tendsto z).comp hxz'⟩

end DouglasRachford

section DouglasRachfordMin

variable {f g : H → EReal} {x : ℕ → H}

/-- If `0 ∈ ∂f p + ∂g p`, then `p` minimizes `f + g` (the easy inclusion `∂f + ∂g ⊆ ∂(f + g)`
and Fermat's rule). -/
theorem isMinOn_add_of_zero_mem_subdifferential_add {p : H}
    (h : 0 ∈ subdifferential f p + subdifferential g p) : IsMinOn (fun w ↦ f w + g w) univ p := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  have h := HasSubgradientAt.add ha hb
  rw [show a + b = 0 from hab] at h
  exact (hasSubgradientAt_zero_iff.1 h).2.2

/-- **Convergence of the Douglas–Rachford method for `f + g`** [BC, Corollary 28.3 (i)–(iii)][BC]
(with `f` and `g` exchanged): for proper lower semicontinuous convex `f` and `g` such that
`0 ∈ ∂f x⋆ + ∂g x⋆` for some `x⋆` (given as `u ∈ ∂f x⋆`, `-u ∈ ∂g x⋆`), a step `γ > 0` and
`ρ k ∈ [0, 2]` with `∑ ρ k (2 - ρ k) = ∞`, the iteration
`x (k + 1) = x k + ρ k (prox_{γ g} (2 prox_{γ f} x k - x k) - prox_{γ f} x k)` converges weakly to
a point `z`, `prox_{γ f} z` minimizes `f + g`, and the shadow sequence `prox_{γ f} x k` converges
weakly to `prox_{γ f} z`. The hypothesis on `x⋆` is stronger than the existence of a minimizer;
the sum rule `ConvexAnalysis.subdifferential_add` gives it from a minimizer when `f` is continuous
at a point of `dom f ∩ dom g`. -/
theorem douglasRachford_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        prox (fun y ↦ (γ : EReal) * f y) (x k)))
    {xs u : H} (hu : HasSubgradientAt f u xs) (hu' : HasSubgradientAt g (-u) xs) :
    ∃ z, IsMinOn (fun w ↦ f w + g w) univ (prox (fun y ↦ (γ : EReal) * f y) z) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (prox (fun y ↦ (γ : EReal) * f y) (x k))) atTop
        (𝓝 (toWeakSpace ℝ H (prox (fun y ↦ (γ : EReal) * f y) z))) := by
  have eA := hf.resolventMap_const_smul_subdifferential hflsc hfp hγ
  have eB := hg.resolventMap_const_smul_subdifferential hglsc hgp hγ
  have hA := hf.isMaximalMonotone_subdifferential hflsc hfp
  obtain ⟨z, -, h0, hxz, hpz⟩ := hA.douglasRachford_exists_tendsto_toWeakSpace
    (hg.isMaximalMonotone_subdifferential hglsc hgp) hγ hρ hsum
    (fun k ↦ by rw [eA, eB]; exact hx k) ⟨u, hu, -u, hu', add_neg_cancel u⟩
  rw [eA] at h0 hpz
  exact ⟨z, isMinOn_add_of_zero_mem_subdifferential_add h0, hxz, hpz⟩

/-- **Convergence of the Douglas–Rachford method for `f + g`** in finite dimension (from
[BC, Corollary 28.3][BC]): `x k → z` in norm, and the shadow sequence `prox_{γ f} x k` converges in
norm to the minimizer `prox_{γ f} z` of `f + g`. -/
theorem douglasRachford_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        prox (fun y ↦ (γ : EReal) * f y) (x k)))
    {xs u : H} (hu : HasSubgradientAt f u xs) (hu' : HasSubgradientAt g (-u) xs) :
    ∃ z, IsMinOn (fun w ↦ f w + g w) univ (prox (fun y ↦ (γ : EReal) * f y) z) ∧
      Tendsto x atTop (𝓝 z) ∧
      Tendsto (fun k ↦ prox (fun y ↦ (γ : EReal) * f y) (x k)) atTop
        (𝓝 (prox (fun y ↦ (γ : EReal) * f y) z)) := by
  obtain ⟨z, hz, hxz, -⟩ :=
    douglasRachford_exists_tendsto_toWeakSpace hf hflsc hfp hg hglsc hgp hγ hρ hsum hx hu hu'
  have hxz' := tendsto_of_tendsto_toWeakSpace hxz
  exact ⟨z, hz, hxz', (((hf.const_mul hγ.le).lipschitzWith_prox
    (lowerSemicontinuous_const_mul hflsc hγ.le) (hfp.const_mul hγ)).continuous.tendsto z).comp
    hxz'⟩

end DouglasRachfordMin

end ConvexAnalysis
