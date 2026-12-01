/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.IterateConvergence
public import ConvexAnalysis.Minty
public import ConvexAnalysis.UniformConvexity

/-!
# Splitting methods for the sum of two maximal monotone operators

Splitting methods find a zero of `A + B`, `0 ∈ A x + B x`, for maximal monotone operators
`A, B : H → Set H` on a real Hilbert space, using the resolvents `J_{γ A} = (id + γ A)⁻¹` and
`J_{γ B}` (Minty's theorem, `Minty.lean`) separately and never the resolvent of the sum. With
`A = ∂g`, `B = ∇f` (forward–backward) or `A = ∂f`, `B = ∂g` (Douglas–Rachford) they minimize
`f + g`. Both methods here are fixed point iterations of averaged maps, so their convergence
follows from the Krasnosel'skiĭ–Mann theorem in `Fejer.lean`.

* The **forward–backward method** `x (k + 1) = J_{γ A} (x k - γ B x k)` for a single-valued
  cocoercive `B`: an explicit (forward) step with `B` and an implicit (backward) step with `A`.
* The **Douglas–Rachford method**
  `x (k + 1) = x k + ρ k (J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k)` for two set-valued
  operators. The governing sequence `x k` converges weakly to a fixed point `z` of the
  Douglas–Rachford operator ([Lions–Mercier][LionsMercier1979] for `ρ k = 1`), the shadow sequence
  `J_{γ A} x k` weakly to the zero `J_{γ A} z` of `A + B` ([Svaiter][Svaiter2011]).

## Main definitions

* `ConvexAnalysis.forwardBackwardStep A B γ`: the forward–backward operator
  `T x = J_{γ A} (x - γ B x)`; for `A = ∂g` it is the proximal gradient step
  `ConvexAnalysis.proxGradStep` (`ConvexAnalysis.proxGradStep_eq_forwardBackwardStep`).
* `ConvexAnalysis.douglasRachfordStep A B γ`: the Douglas–Rachford operator
  `T x = x + J_{γ B} (2 J_{γ A} x - x) - J_{γ A} x`, that is `(id + R_{γ B} R_{γ A}) / 2` with the
  reflected resolvents `R = 2 J - id`.

## Main statements

* `ConvexAnalysis.IsMaximalMonotone.mem_and_neg_mem_of_tendsto_toWeakSpace`: if `u k ∈ A (x k)`,
  `v k ∈ B (y k)`, `x ⇀ z`, `u ⇀ w`, `x k - y k → 0` and `u k + v k → 0`, then `w ∈ A z` and
  `-w ∈ B z` ([BC, Corollary 26.6][BC]); this identifies the weak limits of splitting methods.
* `ConvexAnalysis.IsMaximalMonotone.isAveraged_forwardBackwardStep`: for a maximal monotone `A` and
  a `1 / L`-cocoercive `B`, the forward–backward operator is `2 / (4 - γ L)`-averaged for
  `0 < γ < 2 / L`; its fixed points are the zeros of `A + B`
  (`ConvexAnalysis.IsMaximalMonotone.fixedPoints_forwardBackwardStep`).
* `ConvexAnalysis.IsMaximalMonotone.forwardBackward_relaxed_exists_tendsto_toWeakSpace`: the
  **forward–backward method**, relaxed with `ρ k ∈ [0, 2 - γ L / 2]` and
  `∑ ρ k (2 - γ L / 2 - ρ k) = ∞`, converges weakly to a zero of `A + B` if there is one
  ([BC, Theorem 26.14 (i)][BC]); without relaxation
  `ConvexAnalysis.IsMaximalMonotone.forwardBackward_exists_tendsto_toWeakSpace`. For every zero
  `x⋆`, `B (x k) → B x⋆` in norm
  (`ConvexAnalysis.IsMaximalMonotone.forwardBackward_relaxed_tendsto_apply`,
  [BC, Theorem 26.14 (ii)][BC]). With `A = ∂g` and `B = f'` this is the relaxed proximal gradient
  method for `f + g`, `ConvexAnalysis.forwardBackward_relaxed_exists_tendsto_toWeakSpace` in
  `IterateConvergence.lean`, and `f' (x k) → f' x⋆`
  (`ConvexAnalysis.forwardBackward_relaxed_tendsto_gradient`, [BC, Corollary 28.9 (ii)][BC]).
* `ConvexAnalysis.IsMaximalMonotone.isFirmlyNonexpansive_douglasRachfordStep`: the
  Douglas–Rachford operator is firmly nonexpansive ([BC, Proposition 26.1 (iii)(a)][BC]), and
  `J_{γ A}` maps its fixed points onto the zeros of `A + B`
  (`ConvexAnalysis.IsMaximalMonotone.image_fixedPoints_douglasRachfordStep`,
  [BC, Proposition 26.1 (iii)(b)][BC]); at a fixed point `z`, `u = (z - J_{γ A} z) / γ` is a dual
  solution, `u ∈ A (J_{γ A} z)` and `-u ∈ B (J_{γ A} z)`
  (`ConvexAnalysis.IsMaximalMonotone.mem_and_neg_mem_of_douglasRachfordStep_eq`).
* `ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`: the
  **Douglas–Rachford method** with `ρ k ∈ [0, 2]` and `∑ ρ k (2 - ρ k) = ∞`: if `A + B` has a
  zero, then `x k ⇀ z` for a fixed point `z` of the Douglas–Rachford operator,
  `J_{γ A} z` is a zero of `A + B`, the shadow sequence `J_{γ A} x k` and the sequence
  `J_{γ B} (2 J_{γ A} x k - x k)` converge weakly to `J_{γ A} z`, and the dual sequence
  `(x k - J_{γ A} x k) / γ` converges weakly to `(z - J_{γ A} z) / γ`
  ([BC, Theorem 26.11 (i)–(iv)][BC]); the residual
  `J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k` tends to `0`
  (`ConvexAnalysis.IsMaximalMonotone.douglasRachford_tendsto_sub`,
  [BC, Theorem 26.11 (ii)][BC]).
* `ConvexAnalysis.douglasRachford_exists_tendsto_toWeakSpace`: the Douglas–Rachford method for
  `f + g`, with `J_{γ ∂f} = prox_{γ f}`: if `0 ∈ ∂f x⋆ + ∂g x⋆` for some `x⋆`, the shadow sequence
  `prox_{γ f} x k` converges weakly to a minimizer of `f + g`, and `(x k - prox_{γ f} x k) / γ` to
  a solution of the dual problem `min_v f* v + g* (-v)` ([BC, Corollary 28.3 (i)–(iv)][BC]); the
  residual tends to `0`
  (`ConvexAnalysis.douglasRachford_tendsto_sub`).
* In finite dimension all these sequences converge in norm: the names without `toWeakSpace`.
* `ConvexAnalysis.IsMaximalMonotone.douglasRachford_normalCone_tendsto_toWeakSpace`: if `B = N_C`
  for a closed affine subspace `C`, the projections `P_C (x k)` of the governing sequence also
  converge weakly to the zero `J_{γ A} z` ([BC, Theorem 26.11 (v)][BC]).
* `ConvexAnalysis.IsMaximalMonotone.forwardBackward_relaxed_tendsto_of_uniformlyMonotone` and
  `ConvexAnalysis.IsMaximalMonotone.douglasRachford_tendsto_of_uniformlyMonotone`: **strong
  convergence for uniformly monotone operators**. If `A` or `B` is uniformly monotone on bounded
  sets (`ConvexAnalysis.IsUniformlyMonotoneOnBounded`), for example strongly monotone, then `A + B`
  has exactly one zero, and the forward–backward iterates ([BC, Theorem 26.14 (iii)][BC]) and the
  Douglas–Rachford shadow sequences ([BC, Theorem 26.11 (vi)][BC]) converge to it in norm. For
  `f + g`: `ConvexAnalysis.forwardBackward_relaxed_tendsto_of_uniformlyMonotone`
  ([BC, Corollary 28.9 (iii)][BC]) and `ConvexAnalysis.douglasRachford_tendsto_of_uniformlyMonotone`
  ([BC, Corollary 28.3 (v)][BC]).

## Implementation notes

The multiple `γ A` is written `fun y ↦ γ • A y` and the resolvent as the function
`ConvexAnalysis.resolventMap`, as in `Minty.lean`. The zeros of `A + B` are written
`0 ∈ A z + B z` (pointwise sum of sets), and `0 ∈ A z + {B z}` for a single-valued `B`, as in
`ConvexAnalysis.IsMaximalMonotone.resolventMap_const_smul_sub_smul_eq_self_iff`. Cocoercivity of
`B` is the hypothesis `‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫` with `L ≥ 0`, as in
`Cocoercive.lean`: `B` is `β`-cocoercive in the sense of [BC] with `β = 1 / L`, and the step
condition `γ < 2 β` of [BC] is `γ L < 2`. [BC] assumes `β > 0`; `L = 0`, a constant `B`, is
included here.

[BC, (26.6)][BC] defines `T_{A, B} = J_A R_B + id - J_B`, and the iteration
[BC, (26.29)][BC] applies the resolvent of `B` first. Here the resolvent of `A` is applied first:
`ConvexAnalysis.douglasRachfordStep A B γ` is [BC]'s `T_{γ B, γ A}`, and the results of [BC] are
used with `A` and `B` exchanged. The orientation is chosen so that `A = ∂f` gives the shadow
sequence `prox_{γ f} x k`. The governing sequence converges weakly by the Krasnosel'skiĭ–Mann
theorem for the firmly nonexpansive Douglas–Rachford operator. For the shadow sequence, [BC] shows
that the operator `A × B⁻¹` plus a skew operator is maximal monotone (Proposition 26.5); here the
limit of the monotonicity inequalities is tested directly with the resolvents of `A` and `B`,
which needs only Minty's theorem
(`ConvexAnalysis.IsMaximalMonotone.mem_and_neg_mem_of_tendsto_toWeakSpace`).

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 26 and 28.
* [P.-L. Lions, B. Mercier, *Splitting algorithms for the sum of two nonlinear
  operators*][LionsMercier1979], SIAM J. Numer. Anal. 16 (1979), 964–979.
* [B. F. Svaiter, *On weak convergence of the Douglas–Rachford method*][Svaiter2011], SIAM J.
  Control Optim. 49 (2011), 280–287.

## Tags

operator splitting, forward–backward splitting, Douglas–Rachford splitting, maximal monotone
operator, resolvent, cocoercive operator, Krasnosel'skiĭ–Mann iteration, weak convergence,
uniformly monotone operator, strong convergence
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
sequences makes the cross terms `⟪x k, u k⟫ + ⟪y k, v k⟫` converge. [BC] prints the conclusion as
`(x, -u) ∈ gra A` and `(x, u) ∈ gra B`, a sign slip: [BC, Proposition 26.5][BC] with `L = id`
and the proof of [BC, Theorem 26.11][BC] ((26.35)–(26.36)) give the form stated here. [BC]
derives the result from [BC, Proposition 26.5][BC]; here the limit of the monotonicity
inequalities is tested with the resolvents `J_A (z + w)` and `J_B (z - w)`. -/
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

/-- The **forward–backward operator** of `A` and a single-valued `B` with step `γ`,
`T x = J_{γ A} (x - γ B x)` ([BC, (26.7)][BC] is `T_{γ A, γ B}`): an explicit step with `B`
followed by an implicit step with `A`. -/
noncomputable def forwardBackwardStep (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) : H :=
  resolventMap (fun y ↦ γ • A y) (x - γ • B x)

omit [InnerProductSpace ℝ H] in
/-- `0 ∈ S + {b}` iff `-b ∈ S`; for operators, `0 ∈ A s + {B s}` iff `-B s ∈ A s`. -/
theorem zero_mem_add_singleton_iff {S : Set H} {b : H} : 0 ∈ S + {b} ↔ -b ∈ S := by
  rw [add_singleton, mem_image]
  constructor
  · rintro ⟨a, ha, hab⟩
    rwa [eq_neg_of_add_eq_zero_left hab] at ha
  · exact fun h ↦ ⟨-b, h, neg_add_cancel b⟩

/-- At the forward–backward point `z = J_{γ A} (x - γ B x)`, `(x - z) / γ - B x ∈ A z`. -/
theorem IsMaximalMonotone.inv_smul_sub_sub_mem_forwardBackwardStep [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hγ : 0 < γ) (x : H) :
    γ⁻¹ • (x - forwardBackwardStep A B γ x) - B x ∈ A (forwardBackwardStep A B γ x) := by
  have h := (mem_smul_set_iff_inv_smul_mem₀ hγ.ne' _ _).1
    ((hA.const_smul hγ).sub_resolventMap_mem (x - γ • B x))
  rwa [show x - γ • B x - resolventMap (fun y ↦ γ • A y) (x - γ • B x) =
      (x - resolventMap (fun y ↦ γ • A y) (x - γ • B x)) - γ • B x by abel, smul_sub,
    inv_smul_smul₀ hγ.ne'] at h

/-- The proximal gradient step is the forward–backward operator of `∂g` and `f'`:
`prox_{γ g} (x - γ f' x) = J_{γ ∂g} (x - γ f' x)`, for a proper lower semicontinuous convex `g`
and `γ > 0`. -/
theorem proxGradStep_eq_forwardBackwardStep [CompleteSpace H] {f' : H → H} {g : H → EReal}
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) :
    proxGradStep f' g γ = forwardBackwardStep (subdifferential g) f' γ := by
  funext x
  rw [proxGradStep, forwardBackwardStep, hg.resolventMap_const_smul_subdifferential hglsc hgp hγ]

/-- **The forward–backward operator is averaged** [BC, Proposition 26.1 (iv)(d)][BC] (there for
`L > 0`): for a maximal monotone `A` and a `1 / L`-cocoercive `B`,
`‖B x - B y‖² ≤ L ⟪B x - B y, x - y⟫` with `L ≥ 0`, the operator `x ↦ J_{γ A} (x - γ B x)` is
`2 / (4 - γ L)`-averaged for `0 < γ < 2 / L`. -/
theorem IsMaximalMonotone.isAveraged_forwardBackwardStep [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2) :
    IsAveraged (2 / (4 - γ * L)) (forwardBackwardStep A B γ) :=
  (hA.const_smul hγ).isFirmlyNonexpansive_resolventMap.isAveraged_comp_sub_smul hL0 hB hγ.le hγL

/-- The fixed points of the forward–backward operator `x ↦ J_{γ A} (x - γ B x)`, for a maximal
monotone `A`, any `B : H → H` and `γ > 0`, are the zeros of `A + B`
[BC, Proposition 26.1 (iv)(a)][BC]. -/
theorem IsMaximalMonotone.fixedPoints_forwardBackwardStep [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hγ : 0 < γ) :
    fixedPoints (forwardBackwardStep A B γ) = {z | 0 ∈ A z + {B z}} := by
  ext z
  exact hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ

/-- **Convergence of the relaxed forward–backward method** [BC, Theorem 26.14 (i)][BC] (there for
`L > 0`): for a maximal monotone `A`, a `1 / L`-cocoercive `B` (`L ≥ 0`), a step `0 < γ < 2 / L`,
relaxation parameters `ρ k ∈ [0, δ]` with `δ = 2 - γ L / 2` and `∑ ρ k (δ - ρ k) = ∞`, and a zero
of `A + B`, the iterates `x (k + 1) = x k + ρ k (J_{γ A} (x k - γ B x k) - x k)` converge weakly
to a zero of `A + B`. -/
theorem IsMaximalMonotone.forwardBackward_relaxed_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (forwardBackwardStep A B γ (x k) - x k))
    {xs : H} (hxs : 0 ∈ A xs + {B xs}) :
    ∃ z, 0 ∈ A z + {B z} ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hinv : (2 / (4 - γ * L))⁻¹ = 2 - γ * L / 2 := by
    rw [inv_div]
    ring
  rw [← hinv] at hρ hsum
  obtain ⟨z, hz, h⟩ := (hA.isAveraged_forwardBackwardStep hL0 hB hγ
    hγL).krasnoselskiiMann_exists_tendsto_toWeakSpace
    ⟨xs, (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).2 hxs⟩ hρ hsum hx
  exact ⟨z, (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).1 hz, h⟩

/-- **Convergence of the forward–backward method** [BC, Theorem 26.14 (i)][BC] (the case
`ρ k = 1`; there for `L > 0`): for a maximal monotone `A`, a `1 / L`-cocoercive `B` (`L ≥ 0`), a
step `0 < γ < 2 / L` and a zero of `A + B`, the iterates `x (k + 1) = J_{γ A} (x k - γ B x k)`
converge weakly to a zero of `A + B`. -/
theorem IsMaximalMonotone.forwardBackward_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = forwardBackwardStep A B γ (x k))
    {xs : H} (hxs : 0 ∈ A xs + {B xs}) :
    ∃ z, 0 ∈ A z + {B z} ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, hz, h⟩ := (hA.isAveraged_forwardBackwardStep hL0 hB hγ
    hγL).picard_exists_tendsto_toWeakSpace
    ⟨xs, (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).2 hxs⟩ hx
  exact ⟨z, (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).1 hz, h⟩

/-- **Convergence of the relaxed forward–backward method** in finite dimension (from
[BC, Theorem 26.14 (i)][BC]): the iterates converge in norm to a zero of `A + B`. -/
theorem IsMaximalMonotone.forwardBackward_relaxed_exists_tendsto [FiniteDimensional ℝ H]
    (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (forwardBackwardStep A B γ (x k) - x k))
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
    (hx : ∀ k, x (k + 1) = forwardBackwardStep A B γ (x k))
    {xs : H} (hxs : 0 ∈ A xs + {B xs}) : ∃ z, 0 ∈ A z + {B z} ∧ Tendsto x atTop (𝓝 z) :=
  let ⟨z, hz, h⟩ := hA.forwardBackward_exists_tendsto_toWeakSpace hL0 hB hγ hγL hx hxs
  ⟨z, hz, tendsto_of_tendsto_toWeakSpace h⟩

/-- **Strong convergence of the cocoercive part along the forward–backward method**
[BC, Theorem 26.14 (ii)][BC] (there for `L > 0`): under the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.forwardBackward_relaxed_exists_tendsto_toWeakSpace`,
`B (x k) → B x⋆` in norm for every zero `x⋆` of `A + B`. So `B` is constant on the zeros of
`A + B`, and `B x⋆` is the unique dual solution. -/
theorem IsMaximalMonotone.forwardBackward_relaxed_tendsto_apply [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (forwardBackwardStep A B γ (x k) - x k))
    {xs : H} (hxs : 0 ∈ A xs + {B xs}) :
    Tendsto (fun k ↦ B (x k)) atTop (𝓝 (B xs)) := by
  have hT := hA.isAveraged_forwardBackwardStep hL0 hB hγ hγL
  have hfix' : resolventMap (fun y ↦ γ • A y) (xs - γ • B xs) = xs :=
    (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).2 hxs
  have hfix : forwardBackwardStep A B γ xs = xs := hfix'
  have hinv : (2 / (4 - γ * L))⁻¹ = 2 - γ * L / 2 := by
    rw [inv_div]
    ring
  rw [← hinv] at hρ hsum
  have hres := hT.krasnoselskiiMann_tendsto_sub ⟨xs, hfix⟩ hρ hsum hx
  -- the iterates are bounded: `‖x k - x⋆‖ ≤ M`
  obtain ⟨z, -, hxz⟩ := hT.krasnoselskiiMann_exists_tendsto_toWeakSpace ⟨xs, hfix⟩ hρ hsum hx
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace hxz)
  set M := R + ‖xs‖
  have hM : ∀ k, ‖x k - xs‖ ≤ M := fun k ↦
    (norm_sub_le _ _).trans (by linarith [hR (x k) ⟨k, rfl⟩])
  -- `γ ‖B (x k) - B x⋆‖² ≤ L M (γ L + 1) ‖T (x k) - x k‖`, from firm nonexpansiveness of the
  -- resolvent and cocoercivity of `B`
  have hkey : ∀ k, γ * ‖B (x k) - B xs‖ ^ 2 ≤
      L * M * (γ * L + 1) * ‖forwardBackwardStep A B γ (x k) - x k‖ := by
    intro k
    set p := forwardBackwardStep A B γ (x k)
    have hFN : ‖p - xs‖ ^ 2 ≤ ⟪p - xs, (x k - γ • B (x k)) - (xs - γ • B xs)⟫_ℝ := by
      have h := (hA.const_smul hγ).isFirmlyNonexpansive_resolventMap (x k - γ • B (x k))
        (xs - γ • B xs)
      rw [hfix'] at h
      exact h
    have e1 : (x k - γ • B (x k)) - (xs - γ • B xs) =
        (x k - p) + (p - xs) - γ • (B (x k) - B xs) := by
      rw [smul_sub]
      abel
    rw [e1, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hFN
    have hC := hB (x k) xs
    rw [show x k - xs = (x k - p) + (p - xs) by abel, inner_add_right,
      real_inner_comm (p - xs) (B (x k) - B xs)] at hC
    have cs1 := real_inner_le_norm (B (x k) - B xs) (x k - p)
    have cs2 := real_inner_le_norm (p - xs) (x k - p)
    have hd : ‖B (x k) - B xs‖ ≤ L * M :=
      (norm_le_mul_norm_of_norm_sq_le_mul_inner hL0 (hB (x k) xs)).trans
        (mul_le_mul_of_nonneg_left (hM k) hL0)
    have ha : ‖p - xs‖ ≤ M := by
      have h := hT.lipschitzWith.norm_sub_le (x k) xs
      rw [hfix, NNReal.coe_one, one_mul] at h
      exact h.trans (hM k)
    rw [norm_sub_rev p (x k)]
    have hγL0 : 0 ≤ γ * L := mul_nonneg hγ.le hL0
    have hE := norm_nonneg (x k - p)
    nlinarith [mul_le_mul_of_nonneg_left hC hγ.le, mul_le_mul_of_nonneg_left cs1 hγL0,
      mul_le_mul_of_nonneg_left cs2 hL0, mul_le_mul_of_nonneg_left hd (mul_nonneg hγL0 hE),
      mul_le_mul_of_nonneg_left ha (mul_nonneg hL0 hE)]
  have hlim : Tendsto (fun k ↦ L * M * (γ * L + 1) * ‖forwardBackwardStep A B γ (x k) - x k‖ / γ)
      atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero, zero_div] using
      (hres.norm.const_mul (L * M * (γ * L + 1))).div_const γ
  have h2 : Tendsto (fun k ↦ ‖B (x k) - B xs‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ (le_div_iff₀' hγ).2 (hkey k)) hlim
  simpa using (tendsto_zero_of_tendsto_norm_sq h2).add_const (B xs)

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

/-- **Strong convergence of the gradients along the relaxed proximal gradient method**
[BC, Corollary 28.9 (ii)][BC] (there with `f` and `g` exchanged and `L > 0`): under the
hypotheses of `ConvexAnalysis.forwardBackward_relaxed_exists_tendsto_toWeakSpace`,
`f' (x k) → f' x⋆` in norm for every minimizer `x⋆` of `f + g`. This is the forward–backward
method with `A = ∂g` and `B = f'`
(`ConvexAnalysis.IsMaximalMonotone.forwardBackward_relaxed_tendsto_apply`). -/
theorem forwardBackward_relaxed_tendsto_gradient [CompleteSpace H]
    (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (proxGradStep f' g γ (x k) - x k)) {xs : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    Tendsto (fun k ↦ f' (x k)) atTop (𝓝 (f' xs)) := by
  rw [proxGradStep_eq_forwardBackwardStep hg hglsc hgp hγ] at hx
  exact (hg.isMaximalMonotone_subdifferential hglsc hgp).forwardBackward_relaxed_tendsto_apply hL0
    (norm_sub_sq_le_mul_inner hf hf' hL) hγ hγL hρ hsum hx
    ((zero_mem_subdifferential_add_singleton_iff hf (hf' xs) hg hgp).2 hxs)

end ProximalGradient

section DouglasRachford

/-- The **Douglas–Rachford operator** of `A` and `B` with step `γ`,
`T x = x + J_{γ B} (2 J_{γ A} x - x) - J_{γ A} x`, which applies `J_{γ A}` first. This is [BC]'s
`T_{γ B, γ A}` of [BC, (26.6)][BC]; [BC]'s theorems use `T_{γ A, γ B}`, which applies `J_{γ B}`
first. With the reflected resolvents `R = 2 J - id` it is `(id + R_{γ B} R_{γ A}) / 2`. -/
noncomputable def douglasRachfordStep (A B : H → Set H) (γ : ℝ) (x : H) : H :=
  x + resolventMap (fun y ↦ γ • B y) ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x) -
    resolventMap (fun y ↦ γ • A y) x

/-- The step of the Douglas–Rachford operator: `T x - x = J_{γ B} (2 J_{γ A} x - x) - J_{γ A} x`.
So the relaxed iteration `x (k + 1) = x k + ρ k (T (x k) - x k)` is
`x (k + 1) = x k + ρ k (J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k)`. -/
theorem douglasRachfordStep_sub_self (x : H) :
    douglasRachfordStep A B γ x - x =
      resolventMap (fun y ↦ γ • B y) ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x) -
        resolventMap (fun y ↦ γ • A y) x := by
  rw [douglasRachfordStep, add_sub_assoc, add_sub_cancel_left]

/-- `x` is a fixed point of the Douglas–Rachford operator iff
`J_{γ B} (2 J_{γ A} x - x) = J_{γ A} x`. -/
theorem douglasRachfordStep_eq_self_iff {x : H} :
    douglasRachfordStep A B γ x = x ↔
      resolventMap (fun y ↦ γ • B y) ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) x - x) =
        resolventMap (fun y ↦ γ • A y) x := by
  rw [← sub_eq_zero, douglasRachfordStep_sub_self, sub_eq_zero]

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
(with `A` and `B` exchanged) for maximal monotone `A`, `B` and `γ > 0`. -/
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

/-- **The dual solution at a fixed point of the Douglas–Rachford operator**
([BC, Proposition 26.1 (iii)(b)–(c)][BC], with `A` and `B` exchanged): if `x` is a fixed point,
`p = J_{γ A} x` and `u = (x - p) / γ`, then `u ∈ A p` and `-u ∈ B p`. -/
theorem IsMaximalMonotone.mem_and_neg_mem_of_douglasRachfordStep_eq [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {x : H} (hx : douglasRachfordStep A B γ x = x) :
    γ⁻¹ • (x - resolventMap (fun y ↦ γ • A y) x) ∈ A (resolventMap (fun y ↦ γ • A y) x) ∧
      -(γ⁻¹ • (x - resolventMap (fun y ↦ γ • A y) x)) ∈
        B (resolventMap (fun y ↦ γ • A y) x) := by
  rw [douglasRachfordStep_eq_self_iff] at hx
  set p := resolventMap (fun y ↦ γ • A y) x
  have hpA : x - p ∈ γ • A p := (hA.const_smul hγ).sub_resolventMap_mem x
  have hpB : p - x ∈ γ • B p := by
    have h := (hB.const_smul hγ).sub_resolventMap_mem ((2 : ℝ) • p - x)
    rw [hx, show (2 : ℝ) • p - x - p = p - x by module] at h
    exact h
  rw [mem_smul_set_iff_inv_smul_mem₀ hγ.ne'] at hpA hpB
  rw [← smul_neg, neg_sub]
  exact ⟨hpA, hpB⟩

/-- At a fixed point `x` of the Douglas–Rachford operator, `J_{γ A} x` is a zero of `A + B`. -/
theorem IsMaximalMonotone.zero_mem_add_of_douglasRachfordStep_eq [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {x : H} (hx : douglasRachfordStep A B γ x = x) :
    0 ∈ A (resolventMap (fun y ↦ γ • A y) x) + B (resolventMap (fun y ↦ γ • A y) x) :=
  let h := hA.mem_and_neg_mem_of_douglasRachfordStep_eq hB hγ hx
  ⟨_, h.1, _, h.2, add_neg_cancel _⟩

/-- If `a ∈ A p`, then `J_{γ A} (p + γ a) = p`. -/
theorem IsMaximalMonotone.resolventMap_const_smul_add_smul [CompleteSpace H]
    (hA : IsMaximalMonotone A) (hγ : 0 < γ) {p a : H} (ha : a ∈ A p) :
    resolventMap (fun y ↦ γ • A y) (p + γ • a) = p :=
  (hA.const_smul hγ).resolventMap_eq_iff.2 (by
    rw [add_sub_cancel_left]
    exact smul_mem_smul_set ha)

/-- If `0 ∈ A p + B p`, with `a ∈ A p` and `-a ∈ B p`, then `p + γ a` is a fixed point of the
Douglas–Rachford operator (and `J_{γ A} (p + γ a) = p`,
`ConvexAnalysis.IsMaximalMonotone.resolventMap_const_smul_add_smul`). -/
theorem IsMaximalMonotone.douglasRachfordStep_add_smul_eq_self [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {p a : H} (ha : a ∈ A p) (hb : -a ∈ B p) :
    douglasRachfordStep A B γ (p + γ • a) = p + γ • a := by
  refine douglasRachfordStep_eq_self_iff.2 ?_
  rw [hA.resolventMap_const_smul_add_smul hγ ha]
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
    exact ⟨p + γ • a, hA.douglasRachfordStep_add_smul_eq_self hB hγ ha hb,
      hA.resolventMap_const_smul_add_smul hγ ha⟩

/-- The common core of the Douglas–Rachford theorems: the governing sequence converges weakly to a
fixed point of the operator, and the residual tends to `0`. -/
private theorem IsMaximalMonotone.douglasRachford_aux [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (douglasRachfordStep A B γ (x k) - x k))
    {xs : H} (hxs : 0 ∈ A xs + B xs) :
    (∃ z, douglasRachfordStep A B γ z = z ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z))) ∧
    Tendsto (fun k ↦ resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) -
        resolventMap (fun y ↦ γ • A y) (x k)) atTop (𝓝 0) := by
  have hT := (hA.isFirmlyNonexpansive_douglasRachfordStep hB hγ).isAveraged
  obtain ⟨a, ha, b, hb, hab⟩ := hxs
  rw [add_eq_zero_iff_eq_neg'] at hab
  subst hab
  have hfix : (fixedPoints (douglasRachfordStep A B γ)).Nonempty :=
    ⟨_, hA.douglasRachfordStep_add_smul_eq_self hB hγ ha hb⟩
  -- the iteration is the relaxed Krasnosel'skiĭ–Mann iteration of a `1 / 2`-averaged map
  have e : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
  have hρ' : ∀ k, ρ k ∈ Icc (0 : ℝ) (1 / 2)⁻¹ := by
    rw [e]
    exact hρ
  have hsum' : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * ((1 / 2 : ℝ)⁻¹ - ρ k)) atTop atTop := by
    rw [e]
    exact hsum
  refine ⟨?_, (hT.krasnoselskiiMann_tendsto_sub hfix hρ' hsum' hx).congr fun k ↦
    douglasRachfordStep_sub_self (x k)⟩
  obtain ⟨z, hz, h⟩ := hT.krasnoselskiiMann_exists_tendsto_toWeakSpace hfix hρ' hsum' hx
  exact ⟨z, hz, h⟩

/-- The **residual of the Douglas–Rachford method** tends to `0` [BC, Theorem 26.11 (ii)][BC]
(with `A` and `B` exchanged): under the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`,
`J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k → 0`. -/
theorem IsMaximalMonotone.douglasRachford_tendsto_sub [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (douglasRachfordStep A B γ (x k) - x k))
    {xs : H} (hxs : 0 ∈ A xs + B xs) :
    Tendsto (fun k ↦ resolventMap (fun y ↦ γ • B y)
      ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k) -
        resolventMap (fun y ↦ γ • A y) (x k)) atTop (𝓝 0) :=
  (hA.douglasRachford_aux hB hγ hρ hsum hx hxs).2

/-- **Convergence of the Douglas–Rachford method** [BC, Theorem 26.11 (i)–(iv)][BC] (with `A`
and `B` exchanged; [Lions–Mercier][LionsMercier1979] for the governing sequence with `ρ k = 1`,
[Svaiter][Svaiter2011] for the shadow sequence): for maximal monotone `A` and `B` such that
`A + B` has a zero, a step `γ > 0` and relaxation parameters `ρ k ∈ [0, 2]` with
`∑ ρ k (2 - ρ k) = ∞`, the iteration `x (k + 1) = x k + ρ k (T (x k) - x k)` of the
Douglas–Rachford operator `T`, that is
`x (k + 1) = x k + ρ k (J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k)`
(`ConvexAnalysis.douglasRachfordStep_sub_self`), converges weakly to a fixed point `z` of `T`,
`J_{γ A} z` is a zero of `A + B` (the primal part of (i)), the shadow sequence `J_{γ A} x k` and
the sequence `J_{γ B} (2 J_{γ A} x k - x k)` converge weakly to `J_{γ A} z` ((iii)), and the
dual sequence `(x k - J_{γ A} x k) / γ` converges weakly to `u = (z - J_{γ A} z) / γ` ((iv)).
The dual part of (i), `u ∈ A (J_{γ A} z)` and `-u ∈ B (J_{γ A} z)`, is
`ConvexAnalysis.IsMaximalMonotone.mem_and_neg_mem_of_douglasRachfordStep_eq`, and (ii) is
`ConvexAnalysis.IsMaximalMonotone.douglasRachford_tendsto_sub`. -/
theorem IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hγ : 0 < γ) {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (douglasRachfordStep A B γ (x k) - x k))
    {xs : H} (hxs : 0 ∈ A xs + B xs) :
    ∃ z, douglasRachfordStep A B γ z = z ∧
      0 ∈ A (resolventMap (fun y ↦ γ • A y) z) + B (resolventMap (fun y ↦ γ • A y) z) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (resolventMap (fun y ↦ γ • A y) (x k))) atTop
        (𝓝 (toWeakSpace ℝ H (resolventMap (fun y ↦ γ • A y) z))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (resolventMap (fun y ↦ γ • B y)
        ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k))) atTop
        (𝓝 (toWeakSpace ℝ H (resolventMap (fun y ↦ γ • A y) z))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (γ⁻¹ • (x k - resolventMap (fun y ↦ γ • A y) (x k))))
        atTop (𝓝 (toWeakSpace ℝ H (γ⁻¹ • (z - resolventMap (fun y ↦ γ • A y) z)))) := by
  obtain ⟨⟨z, hz, hxz⟩, hres⟩ := hA.douglasRachford_aux hB hγ hρ hsum hx hxs
  have hA' := hA.const_smul hγ
  have hB' := hB.const_smul hγ
  set JA := resolventMap (fun y ↦ γ • A y)
  set JB := resolventMap (fun y ↦ γ • B y)
  -- the shadow sequence converges weakly to `J_{γ A} z`
  have hshadow : Tendsto (fun k ↦ toWeakSpace ℝ H (JA (x k))) atTop
      (𝓝 (toWeakSpace ℝ H (JA z))) := by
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
  refine ⟨z, hz, hA.zero_mem_add_of_douglasRachfordStep_eq hB hγ hz, hxz, hshadow, ?_, ?_⟩
  · -- `J_{γ B} (2 J_{γ A} x k - x k) = (J_{γ B} (2 J_{γ A} x k - x k) - J_{γ A} x k) + J_{γ A} x k`
    have h := (tendsto_toWeakSpace_of_tendsto hres).add hshadow
    rw [map_zero, zero_add] at h
    exact h.congr fun k ↦ by rw [← map_add, sub_add_cancel]
  · have h := (hxz.sub hshadow).const_smul γ⁻¹
    rw [← map_sub, ← map_smul] at h
    exact h.congr fun k ↦ by rw [map_smul, map_sub]

/-- **Convergence of the Douglas–Rachford method** in finite dimension (from
[BC, Theorem 26.11 (i)–(iv)][BC]): the governing sequence `x k` converges in norm to a fixed point
`z` of the Douglas–Rachford operator, the shadow sequence `J_{γ A} x k` and
`J_{γ B} (2 J_{γ A} x k - x k)` to the zero `J_{γ A} z` of `A + B`, and the dual sequence
`(x k - J_{γ A} x k) / γ` to `(z - J_{γ A} z) / γ`. -/
theorem IsMaximalMonotone.douglasRachford_exists_tendsto [FiniteDimensional ℝ H]
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (douglasRachfordStep A B γ (x k) - x k))
    {xs : H} (hxs : 0 ∈ A xs + B xs) :
    ∃ z, douglasRachfordStep A B γ z = z ∧
      0 ∈ A (resolventMap (fun y ↦ γ • A y) z) + B (resolventMap (fun y ↦ γ • A y) z) ∧
      Tendsto x atTop (𝓝 z) ∧
      Tendsto (fun k ↦ resolventMap (fun y ↦ γ • A y) (x k)) atTop
        (𝓝 (resolventMap (fun y ↦ γ • A y) z)) ∧
      Tendsto (fun k ↦ resolventMap (fun y ↦ γ • B y)
        ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k)) atTop
        (𝓝 (resolventMap (fun y ↦ γ • A y) z)) ∧
      Tendsto (fun k ↦ γ⁻¹ • (x k - resolventMap (fun y ↦ γ • A y) (x k))) atTop
        (𝓝 (γ⁻¹ • (z - resolventMap (fun y ↦ γ • A y) z))) := by
  obtain ⟨z, hz, h0, h1, h2, h3, h4⟩ :=
    hA.douglasRachford_exists_tendsto_toWeakSpace hB hγ hρ hsum hx hxs
  exact ⟨z, hz, h0, tendsto_of_tendsto_toWeakSpace h1, tendsto_of_tendsto_toWeakSpace h2,
    tendsto_of_tendsto_toWeakSpace h3, tendsto_of_tendsto_toWeakSpace h4⟩

/-- The projection onto a closed affine subspace `C` through `a ∈ C`: `q = a + Q (y - a)`, with `Q`
the orthogonal projection onto the direction of `C`, lies in `C`, and `y - q` is orthogonal to
`c - q` for every `c ∈ C`. -/
private theorem AffineSubspace.add_starProjection_spec (C : AffineSubspace ℝ H)
    [C.direction.HasOrthogonalProjection] {a : H} (ha : a ∈ C) (y : H) :
    a + C.direction.starProjection (y - a) ∈ C ∧
      ∀ c ∈ C, ⟪c - (a + C.direction.starProjection (y - a)),
        y - (a + C.direction.starProjection (y - a))⟫_ℝ = 0 := by
  refine ⟨?_, fun c hc ↦ ?_⟩
  · have h := AffineSubspace.vadd_mem_of_mem_direction
      (C.direction.starProjection_apply_mem (y - a)) ha
    rwa [vadd_eq_add, add_comm] at h
  · have hw : c - a - C.direction.starProjection (y - a) ∈ C.direction :=
      C.direction.sub_mem (AffineSubspace.vsub_mem_direction hc ha)
        (C.direction.starProjection_apply_mem _)
    have h := C.direction.starProjection_inner_eq_zero (y - a) _ hw
    rw [real_inner_comm] at h
    rw [show c - (a + C.direction.starProjection (y - a)) =
      c - a - C.direction.starProjection (y - a) by abel,
      show y - (a + C.direction.starProjection (y - a)) =
      y - a - C.direction.starProjection (y - a) by abel]
    exact h

/-- **Douglas–Rachford with a normal cone of an affine subspace** [BC, Theorem 26.11 (v)][BC]
(with `A` and `B` exchanged): if `B = N_C` is the normal cone operator of a closed affine subspace
`C`, then under the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace` the projections
`P_C (x k)` of the governing sequence converge weakly to the zero `J_{γ A} z` of `A + N_C`, where
`x k ⇀ z`. The projection onto `C` is affine and weakly continuous, and `P_C z = J_{γ A} z` at a
fixed point `z` of the Douglas–Rachford operator. -/
theorem IsMaximalMonotone.douglasRachford_normalCone_tendsto_toWeakSpace [CompleteSpace H]
    (hA : IsMaximalMonotone A) {C : AffineSubspace ℝ H} (hC : IsClosed (C : Set H))
    (hγ : 0 < γ) {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (douglasRachfordStep A (normalCone C) γ (x k) - x k))
    {xs : H} (hxs : 0 ∈ A xs + normalCone C xs) :
    ∃ z, douglasRachfordStep A (normalCone C) γ z = z ∧
      0 ∈ A (resolventMap (fun y ↦ γ • A y) z) +
        normalCone C (resolventMap (fun y ↦ γ • A y) z) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (prox (convexIndicator (C : Set H)) (x k))) atTop
        (𝓝 (toWeakSpace ℝ H (resolventMap (fun y ↦ γ • A y) z))) := by
  have hne : (C : Set H).Nonempty := by
    obtain ⟨_, -, _, hb, -⟩ := hxs
    exact ⟨xs, (mem_normalCone.1 hb).1⟩
  have hB := isMaximalMonotone_normalCone C.convex hC hne
  have : CompleteSpace C.direction :=
    ((AffineSubspace.isClosed_direction_iff C).2 hC).completeSpace_coe
  obtain ⟨a, ha⟩ := hne
  set Q := C.direction.starProjection
  have hspec := AffineSubspace.add_starProjection_spec C ha
  -- the projection onto `C` and the resolvent of `γ N_C` are `y ↦ a + Q (y - a)`
  have hP : ∀ y, prox (convexIndicator (C : Set H)) y = a + Q (y - a) := fun y ↦
    prox_convexIndicator_eq_of_inner_le (hspec y).1 fun c hc ↦ ((hspec y).2 c hc).le
  have hJ : ∀ y, resolventMap (fun v ↦ γ • normalCone C v) y = a + Q (y - a) := fun y ↦ by
    refine (hB.1.const_smul hγ.le).resolventMap_eq ?_
    rw [← smul_inv_smul₀ hγ.ne' (y - (a + Q (y - a)))]
    refine smul_mem_smul_set (mem_normalCone.2 ⟨(hspec y).1, fun c hc ↦ ?_⟩)
    rw [real_inner_smul_right, (hspec y).2 c hc, mul_zero]
  obtain ⟨z, hz, h0, hxz, -, -, -⟩ :=
    hA.douglasRachford_exists_tendsto_toWeakSpace hB hγ hρ hsum hx hxs
  set p := resolventMap (fun y ↦ γ • A y) z
  -- at the fixed point, `P_C z = J_{γ A} z`
  have hp : a + Q ((2 : ℝ) • p - z - a) = p := by
    rw [← hJ]
    exact douglasRachfordStep_eq_self_iff.1 hz
  have hpC : p ∈ C := hp ▸ (hspec _).1
  have hQp : Q (p - a) = p - a :=
    (C.direction.starProjection_eq_self_iff).2 (AffineSubspace.vsub_mem_direction hpC ha)
  have hPz : a + Q (z - a) = p := by
    rw [show (2 : ℝ) • p - z - a = (2 : ℝ) • (p - a) - (z - a) by module, map_sub, map_smul,
      hQp] at hp
    linear_combination (norm := module) -hp
  refine ⟨z, hz, h0, hxz, ?_⟩
  rw [tendsto_toWeakSpace_iff_forall_inner_tendsto]
  intro w
  have e : ∀ y, ⟪a + Q (y - a), w⟫_ℝ = ⟪a, w⟫_ℝ + (⟪y, Q w⟫_ℝ - ⟪a, Q w⟫_ℝ) := fun y ↦ by
    rw [inner_add_left, C.direction.inner_starProjection_left_eq_right, inner_sub_left]
  simp only [hP, e]
  convert ((tendsto_inner_of_tendsto_toWeakSpace hxz (Q w)).sub_const ⟪a, Q w⟫_ℝ).const_add
    ⟪a, w⟫_ℝ using 2
  rw [← e, hPz]

end DouglasRachford

section DouglasRachfordMin

variable [CompleteSpace H] {f g : H → EReal} {x : ℕ → H}

omit [CompleteSpace H] in
/-- If `0 ∈ ∂f x + ∂g x` for some `x`, then `f` and `g` are proper
(`ConvexAnalysis.HasSubgradientAt.isProper`). -/
theorem isProper_and_isProper_of_zero_mem_subdifferential_add {xs : H}
    (hxs : 0 ∈ subdifferential f xs + subdifferential g xs) : IsProper f ∧ IsProper g := by
  obtain ⟨a, ha, b, hb, -⟩ := hxs
  exact ⟨HasSubgradientAt.isProper ha, HasSubgradientAt.isProper hb⟩

/-- The Douglas–Rachford operator of `∂f` and `∂g`, for proper lower semicontinuous convex `f`
and `g` and `γ > 0`: `T x = x + prox_{γ g} (2 prox_{γ f} x - x) - prox_{γ f} x`. -/
theorem douglasRachfordStep_subdifferential (hf : ConvexFun f) (hflsc : LowerSemicontinuous f)
    (hfp : IsProper f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hγ : 0 < γ) (x : H) :
    douglasRachfordStep (subdifferential f) (subdifferential g) γ x =
      x + prox (fun y ↦ (γ : EReal) * g y) ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) x - x) -
        prox (fun y ↦ (γ : EReal) * f y) x := by
  rw [douglasRachfordStep, hf.resolventMap_const_smul_subdifferential hflsc hfp hγ,
    hg.resolventMap_const_smul_subdifferential hglsc hgp hγ]

/-- The Douglas–Rachford iteration for `f + g` in terms of proximal maps is the iteration of
the Douglas–Rachford operator of `∂f` and `∂g`. -/
private theorem douglasRachford_prox_iff (hf : ConvexFun f) (hflsc : LowerSemicontinuous f)
    (hfp : IsProper f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hx : ∀ k, x (k + 1) = x k + ρ k • (prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        prox (fun y ↦ (γ : EReal) * f y) (x k))) (k : ℕ) :
    x (k + 1) = x k +
      ρ k • (douglasRachfordStep (subdifferential f) (subdifferential g) γ (x k) - x k) := by
  rw [douglasRachfordStep_subdifferential hf hflsc hfp hg hglsc hgp hγ, add_sub_assoc,
    add_sub_cancel_left]
  exact hx k

/-- The **residual of the Douglas–Rachford method for `f + g`** tends to `0`
[BC, Corollary 28.3 (ii)][BC] (with `f` and `g` exchanged): under the hypotheses of
`ConvexAnalysis.douglasRachford_exists_tendsto_toWeakSpace`,
`prox_{γ g} (2 prox_{γ f} x k - x k) - prox_{γ f} x k → 0`. -/
theorem douglasRachford_tendsto_sub (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        prox (fun y ↦ (γ : EReal) * f y) (x k)))
    {xs : H} (hxs : 0 ∈ subdifferential f xs + subdifferential g xs) :
    Tendsto (fun k ↦ prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        prox (fun y ↦ (γ : EReal) * f y) (x k)) atTop (𝓝 0) := by
  obtain ⟨hfp, hgp⟩ := isProper_and_isProper_of_zero_mem_subdifferential_add hxs
  have h := (hf.isMaximalMonotone_subdifferential hflsc hfp).douglasRachford_tendsto_sub
    (hg.isMaximalMonotone_subdifferential hglsc hgp) hγ hρ hsum
    (douglasRachford_prox_iff hf hflsc hfp hg hglsc hgp hγ hx) hxs
  rwa [hf.resolventMap_const_smul_subdifferential hflsc hfp hγ,
    hg.resolventMap_const_smul_subdifferential hglsc hgp hγ] at h

/-- **Convergence of the Douglas–Rachford method for `f + g`** [BC, Corollary 28.3 (i)–(iv)][BC]
(with `f` and `g` exchanged): for lower semicontinuous convex `f` and `g` such that
`0 ∈ ∂f x⋆ + ∂g x⋆` for some `x⋆` (so `f` and `g` are proper), a step `γ > 0` and
`ρ k ∈ [0, 2]` with `∑ ρ k (2 - ρ k) = ∞`, the iteration
`x (k + 1) = x k + ρ k (prox_{γ g} (2 prox_{γ f} x k - x k) - prox_{γ f} x k)` converges weakly to
a point `z`, `prox_{γ f} z` minimizes `f + g` and `u = (z - prox_{γ f} z) / γ` solves the dual
problem `min_v f* v + g* (-v)` ((i); [BC, (28.12)][BC] is `min_v f* (-v) + g* v`, with `f` and
`g` exchanged), the shadow sequence `prox_{γ f} x k` and `prox_{γ g} (2 prox_{γ f} x k - x k)`
converge weakly to `prox_{γ f} z` ((iii)), and `(x k - prox_{γ f} x k) / γ` converges weakly to
`u` ((iv)). The residual (ii) is
`ConvexAnalysis.douglasRachford_tendsto_sub`. The hypothesis on `x⋆` is stronger than the
existence of a minimizer; the sum rule `ConvexAnalysis.subdifferential_add` gives it from a
minimizer when `f` is continuous at a point of `dom f ∩ dom g`. -/
theorem douglasRachford_exists_tendsto_toWeakSpace (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        prox (fun y ↦ (γ : EReal) * f y) (x k)))
    {xs : H} (hxs : 0 ∈ subdifferential f xs + subdifferential g xs) :
    ∃ z, IsMinOn (fun w ↦ f w + g w) univ (prox (fun y ↦ (γ : EReal) * f y) z) ∧
      IsMinOn (fun v ↦ fenchelConjugate f v + fenchelConjugate g (-v)) univ
        (γ⁻¹ • (z - prox (fun y ↦ (γ : EReal) * f y) z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (prox (fun y ↦ (γ : EReal) * f y) (x k))) atTop
        (𝓝 (toWeakSpace ℝ H (prox (fun y ↦ (γ : EReal) * f y) z))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (prox (fun y ↦ (γ : EReal) * g y)
        ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k))) atTop
        (𝓝 (toWeakSpace ℝ H (prox (fun y ↦ (γ : EReal) * f y) z))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (γ⁻¹ • (x k - prox (fun y ↦ (γ : EReal) * f y) (x k))))
        atTop (𝓝 (toWeakSpace ℝ H (γ⁻¹ • (z - prox (fun y ↦ (γ : EReal) * f y) z)))) := by
  obtain ⟨hfp, hgp⟩ := isProper_and_isProper_of_zero_mem_subdifferential_add hxs
  have eA := hf.resolventMap_const_smul_subdifferential hflsc hfp hγ
  have eB := hg.resolventMap_const_smul_subdifferential hglsc hgp hγ
  have hA := hf.isMaximalMonotone_subdifferential hflsc hfp
  have hB := hg.isMaximalMonotone_subdifferential hglsc hgp
  obtain ⟨z, hz, h0, hxz, h1, h2, h3⟩ := hA.douglasRachford_exists_tendsto_toWeakSpace hB hγ hρ
    hsum (douglasRachford_prox_iff hf hflsc hfp hg hglsc hgp hγ hx) hxs
  have hdual := hA.mem_and_neg_mem_of_douglasRachfordStep_eq hB hγ hz
  rw [eA] at h0 h1 h2 h3 hdual
  rw [eB] at h2
  exact ⟨z, isMinOn_add_of_zero_mem_subdifferential_add h0,
    isMinOn_fenchelConjugate_add_comp_neg_of_hasSubgradientAt hdual.1 hdual.2, hxz, h1, h2, h3⟩

/-- **Convergence of the Douglas–Rachford method for `f + g`** in finite dimension (from
[BC, Corollary 28.3 (i)–(iv)][BC]): `x k → z` in norm, the shadow sequence `prox_{γ f} x k` and
`prox_{γ g} (2 prox_{γ f} x k - x k)` converge in norm to the minimizer `prox_{γ f} z` of
`f + g`, and `(x k - prox_{γ f} x k) / γ` to the solution `(z - prox_{γ f} z) / γ` of the dual
problem `min_v f* v + g* (-v)`. -/
theorem douglasRachford_exists_tendsto [FiniteDimensional ℝ H] (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        prox (fun y ↦ (γ : EReal) * f y) (x k)))
    {xs : H} (hxs : 0 ∈ subdifferential f xs + subdifferential g xs) :
    ∃ z, IsMinOn (fun w ↦ f w + g w) univ (prox (fun y ↦ (γ : EReal) * f y) z) ∧
      IsMinOn (fun v ↦ fenchelConjugate f v + fenchelConjugate g (-v)) univ
        (γ⁻¹ • (z - prox (fun y ↦ (γ : EReal) * f y) z)) ∧
      Tendsto x atTop (𝓝 z) ∧
      Tendsto (fun k ↦ prox (fun y ↦ (γ : EReal) * f y) (x k)) atTop
        (𝓝 (prox (fun y ↦ (γ : EReal) * f y) z)) ∧
      Tendsto (fun k ↦ prox (fun y ↦ (γ : EReal) * g y)
        ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k)) atTop
        (𝓝 (prox (fun y ↦ (γ : EReal) * f y) z)) ∧
      Tendsto (fun k ↦ γ⁻¹ • (x k - prox (fun y ↦ (γ : EReal) * f y) (x k))) atTop
        (𝓝 (γ⁻¹ • (z - prox (fun y ↦ (γ : EReal) * f y) z))) := by
  obtain ⟨z, hz, hd, h1, h2, h3, h4⟩ :=
    douglasRachford_exists_tendsto_toWeakSpace hf hflsc hg hglsc hγ hρ hsum hx hxs
  exact ⟨z, hz, hd, tendsto_of_tendsto_toWeakSpace h1, tendsto_of_tendsto_toWeakSpace h2,
    tendsto_of_tendsto_toWeakSpace h3, tendsto_of_tendsto_toWeakSpace h4⟩

end DouglasRachfordMin

section UniformlyMonotone

variable {x : ℕ → H}

/-- If `‖a k‖ ≤ M` for all `k` and `b k → 0`, then `⟪a k, b k⟫ → 0`: the inner product of a
bounded sequence and a null sequence is a null sequence. -/
theorem tendsto_inner_zero_of_norm_le {a b : ℕ → H} {M : ℝ} (ha : ∀ k, ‖a k‖ ≤ M)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto (fun k ↦ ⟪a k, b k⟫_ℝ) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hb.norm.const_mul M)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _))

omit [InnerProductSpace ℝ H] in
/-- A sequence within distance `M` of `p`, together with `p`, is a bounded set; the form in which
the uniform monotonicity of an operator on bounded sets is applied to a sequence and its limit. -/
theorem isBounded_insert_range_of_norm_sub_le {s : ℕ → H} {p : H} {M : ℝ}
    (h : ∀ k, ‖s k - p‖ ≤ M) : IsBounded (insert p (range s)) := by
  refine (isBounded_iff_forall_norm_le.2 ⟨M + ‖p‖, ?_⟩).insert p
  rintro _ ⟨k, rfl⟩
  have h1 := norm_le_norm_add_norm_sub' (s k) p
  have h2 := h k
  linarith

/-- A `1 / L`-cocoercive single-valued operator, `L ≥ 0`, is monotone. -/
private theorem isMonotoneOp_singleton_of_cocoercive {B : H → H} {L : ℝ} (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) :
    IsMonotoneOp fun x ↦ ({B x} : Set H) := by
  refine isMonotoneOp_singleton_iff.2 fun x y ↦ ?_
  rw [real_inner_comm]
  by_contra hneg
  rw [not_le] at hneg
  have h1 : ‖B x - B y‖ ^ 2 ≤ 0 := (hB x y).trans (mul_nonpos_of_nonneg_of_nonpos hL0 hneg.le)
  have h2 : B x - B y = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (B x - B y)]
  rw [h2, inner_zero_left] at hneg
  exact lt_irrefl _ hneg

variable [CompleteSpace H]

/-- **Strong convergence of the forward–backward method for uniformly monotone operators**
[BC, Theorem 26.14 (iii)][BC] (there for `L > 0`): under the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.forwardBackward_relaxed_exists_tendsto_toWeakSpace`, if `A` or
`B` is uniformly monotone on bounded sets, then `A + B` has exactly one zero `z`, and the iterates
converge to it in norm. Strongly monotone operators are uniformly monotone on bounded sets
(`ConvexAnalysis.IsStronglyMonotone.isUniformlyMonotoneOnBounded`). -/
theorem IsMaximalMonotone.forwardBackward_relaxed_tendsto_of_uniformlyMonotone
    {B : H → H} {L : ℝ} (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (forwardBackwardStep A B γ (x k) - x k))
    {xs : H} (hxs : 0 ∈ A xs + {B xs})
    (hunif : IsUniformlyMonotoneOnBounded A ∨ IsUniformlyMonotoneOnBounded fun x ↦ {B x}) :
    ∃ z, {z' | 0 ∈ A z' + {B z'}} = {z} ∧ Tendsto x atTop (𝓝 z) := by
  have hBmono := isMonotoneOp_singleton_of_cocoercive hL0 hB
  have hsumU : IsUniformlyMonotoneOnBounded fun x ↦ A x + {B x} :=
    hunif.elim (fun h ↦ h.add hBmono) (fun h ↦ h.add_left hA.1)
  obtain ⟨z, hz, hxz⟩ :=
    hA.forwardBackward_relaxed_exists_tendsto_toWeakSpace hL0 hB hγ hγL hρ hsum hx hxs
  refine ⟨z, (hsumU.subsingleton_setOf_mem 0).eq_singleton_of_mem hz, ?_⟩
  -- the residual `T (x k) - x k` and `B (x k) - B z` tend to `0`
  have hT := hA.isAveraged_forwardBackwardStep hL0 hB hγ hγL
  have hfix : forwardBackwardStep A B γ z = z :=
    (hA.resolventMap_const_smul_sub_smul_eq_self_iff hγ).2 hz
  have hinv : (2 / (4 - γ * L))⁻¹ = 2 - γ * L / 2 := by
    rw [inv_div]
    ring
  have hρ' : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 / (4 - γ * L))⁻¹ := by
    rw [hinv]
    exact hρ
  have hsum' : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * ((2 / (4 - γ * L))⁻¹ - ρ k)) atTop
      atTop := by
    rw [hinv]
    exact hsum
  have hres := hT.krasnoselskiiMann_tendsto_sub ⟨z, hfix⟩ hρ' hsum' hx
  have hBx : Tendsto (fun k ↦ B (x k) - B z) atTop (𝓝 0) := by
    simpa using (hA.forwardBackward_relaxed_tendsto_apply hL0 hB hγ hγL hρ hsum hx hz).sub_const
      (B z)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace hxz)
  have hxb : ∀ k, ‖x k - z‖ ≤ R + ‖z‖ := fun k ↦
    (norm_sub_le _ _).trans (by linarith [hR (x k) ⟨k, rfl⟩])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rcases hunif with hU | hU
  · -- `A` uniformly monotone: `φ ‖p k - z‖ ≤ ⟪p k - z, (x k - p k) / γ - (B (x k) - B z)⟫`
    set p := fun k ↦ forwardBackwardStep A B γ (x k) with hp_def
    have hpb : ∀ k, ‖p k - z‖ ≤ R + ‖z‖ := fun k ↦ by
      have h := hT.lipschitzWith.norm_sub_le (x k) z
      rw [hfix, NNReal.coe_one, one_mul] at h
      exact h.trans (hxb k)
    obtain ⟨φ, hφ, hU'⟩ := hU _ (isBounded_insert_range_of_norm_sub_le hpb)
    have hle : ∀ k, φ ‖p k - z‖ ≤ ⟪p k - z, γ⁻¹ • (x k - p k) - (B (x k) - B z)⟫_ℝ := by
      intro k
      have ha : γ⁻¹ • (x k - p k) - B (x k) ∈ A (p k) :=
        hA.inv_smul_sub_sub_mem_forwardBackwardStep hγ (x k)
      have h := hU' (mem_insert_of_mem _ ⟨k, rfl⟩) (mem_insert z _) ha
        (zero_mem_add_singleton_iff.1 hz)
      rwa [show γ⁻¹ • (x k - p k) - B (x k) - -B z = γ⁻¹ • (x k - p k) - (B (x k) - B z) by
        abel] at h
    have hxp : Tendsto (fun k ↦ x k - p k) atTop (𝓝 0) := by
      simpa using hres.neg
    have hp0 : Tendsto (fun k ↦ ‖p k - z‖) atTop (𝓝 0) := by
      refine hφ.tendsto_zero (fun k ↦ norm_nonneg _) hle (tendsto_inner_zero_of_norm_le hpb ?_)
      simpa using (hxp.const_smul γ⁻¹).sub hBx
    refine squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ norm_sub_le_norm_sub_add_norm_sub (x k) (p k) z) ?_
    simpa using hxp.norm.add hp0
  · -- `B` uniformly monotone: `φ ‖x k - z‖ ≤ ⟪x k - z, B (x k) - B z⟫`
    obtain ⟨φ, hφ, hU'⟩ := hU _ (isBounded_insert_range_of_norm_sub_le hxb)
    exact hφ.tendsto_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ hU' (mem_insert_of_mem _ ⟨k, rfl⟩) (mem_insert z _) (mem_singleton _)
        (mem_singleton _))
      (tendsto_inner_zero_of_norm_le hxb hBx)

/-- **Strong convergence of the forward–backward method for uniformly monotone operators**
[BC, Theorem 26.14 (iii)][BC] (the case `ρ k = 1`; there for `L > 0`): for a maximal monotone
`A`, a `1 / L`-cocoercive `B` (`L ≥ 0`), a step `0 < γ < 2 / L` and a zero of `A + B`, if `A` or
`B` is uniformly monotone on bounded sets, then the iterates `x (k + 1) = J_{γ A} (x k - γ B x k)`
converge in norm to the unique zero of `A + B`. -/
theorem IsMaximalMonotone.forwardBackward_tendsto_of_uniformlyMonotone
    {B : H → H} {L : ℝ} (hA : IsMaximalMonotone A) (hL0 : 0 ≤ L)
    (hB : ∀ x y, ‖B x - B y‖ ^ 2 ≤ L * ⟪B x - B y, x - y⟫_ℝ) (hγ : 0 < γ) (hγL : γ * L < 2)
    (hx : ∀ k, x (k + 1) = forwardBackwardStep A B γ (x k))
    {xs : H} (hxs : 0 ∈ A xs + {B xs})
    (hunif : IsUniformlyMonotoneOnBounded A ∨ IsUniformlyMonotoneOnBounded fun x ↦ {B x}) :
    ∃ z, {z' | 0 ∈ A z' + {B z'}} = {z} ∧ Tendsto x atTop (𝓝 z) := by
  refine hA.forwardBackward_relaxed_tendsto_of_uniformlyMonotone hL0 hB hγ hγL (ρ := fun _ ↦ 1)
    (fun _ ↦ ⟨zero_le_one, by linarith⟩) ?_ (fun k ↦ by rw [hx k, one_smul, add_sub_cancel])
    hxs hunif
  simp only [one_mul, sum_const, card_range, nsmul_eq_mul]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)

/-- **Strong convergence of the proximal gradient method for uniformly monotone `∂g` or `f'`**
([BC, Corollary 28.9 (iii)][BC], with `f` and `g` exchanged and `L > 0` there): under the
hypotheses of `ConvexAnalysis.forwardBackward_relaxed_exists_tendsto_toWeakSpace`, if `∂g` or `f'`
is uniformly monotone on bounded sets, then `f + g` has exactly one minimizer `z`, and the iterates
converge to it in norm. [BC] assumes uniform convexity of `g` or `f` on bounded sets, which gives
the hypothesis here by [BC, Example 22.5][BC]; for a global modulus this is
`ConvexAnalysis.UniformConvexFun.isUniformlyMonotoneOnBounded_subdifferential`, for uniform
convexity on balls
`ConvexAnalysis.isUniformlyMonotoneOnBounded_subdifferential_of_forall_closedBall`, and for
strongly convex `f` `ConvexAnalysis.StrongConvexOn.isUniformlyMonotoneOnBounded_gradient`. The proof
applies `ConvexAnalysis.IsMaximalMonotone.forwardBackward_relaxed_tendsto_of_uniformlyMonotone` to
`A = ∂g` and `B = f'`. -/
theorem forwardBackward_relaxed_tendsto_of_uniformlyMonotone {f : H → ℝ} {f' : H → H} {L : ℝ}
    {g : H → EReal} (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L < 2)
    {ρ : ℕ → ℝ} (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) (2 - γ * L / 2))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - γ * L / 2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (proxGradStep f' g γ (x k) - x k)) {xs : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (hunif : IsUniformlyMonotoneOnBounded (subdifferential g) ∨
      IsUniformlyMonotoneOnBounded fun x ↦ {f' x}) :
    ∃ z, {z' | IsMinOn (fun w ↦ (f w : EReal) + g w) univ z'} = {z} ∧ Tendsto x atTop (𝓝 z) := by
  rw [proxGradStep_eq_forwardBackwardStep hg hglsc hgp hγ] at hx
  have hA := hg.isMaximalMonotone_subdifferential hglsc hgp
  obtain ⟨z, hz, hxz⟩ := hA.forwardBackward_relaxed_tendsto_of_uniformlyMonotone hL0
    (norm_sub_sq_le_mul_inner hf hf' hL) hγ hγL hρ hsum hx
    ((zero_mem_subdifferential_add_singleton_iff hf (hf' xs) hg hgp).2 hxs) hunif
  refine ⟨z, ?_, hxz⟩
  rw [← hz]
  ext w
  exact (zero_mem_subdifferential_add_singleton_iff hf (hf' w) hg hgp).symm

/-- **Strong convergence of the Douglas–Rachford method for uniformly monotone operators**
[BC, Theorem 26.11 (vi)][BC] (with `A` and `B` exchanged): under the hypotheses of
`ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`, if `A` or `B` is
uniformly monotone on bounded sets, then `A + B` has exactly one zero `p`, and the shadow sequence
`J_{γ A} x k` and the sequence `J_{γ B} (2 J_{γ A} x k - x k)` converge to `p` in norm. With
`a k = (x k - J_{γ A} x k) / γ ∈ A (J_{γ A} x k)`, `b k ∈ B (J_{γ B} (2 J_{γ A} x k - x k))` and the
dual solution `a`, both cases rest on the bound of [BC, (26.43)–(26.44)][BC]: the modulus of the
distance to `p` is at most `⟪J_{γ A} x k - p, a k + b k⟫ + ⟪J_{γ B} (…) - J_{γ A} x k, b k + a⟫`,
a bounded sequence paired with one that tends to `0`. -/
theorem IsMaximalMonotone.douglasRachford_tendsto_of_uniformlyMonotone
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (douglasRachfordStep A B γ (x k) - x k))
    {xs : H} (hxs : 0 ∈ A xs + B xs)
    (hunif : IsUniformlyMonotoneOnBounded A ∨ IsUniformlyMonotoneOnBounded B) :
    ∃ p, {z | 0 ∈ A z + B z} = {p} ∧
      Tendsto (fun k ↦ resolventMap (fun y ↦ γ • A y) (x k)) atTop (𝓝 p) ∧
      Tendsto (fun k ↦ resolventMap (fun y ↦ γ • B y)
        ((2 : ℝ) • resolventMap (fun y ↦ γ • A y) (x k) - x k)) atTop (𝓝 p) := by
  have hsumU : IsUniformlyMonotoneOnBounded fun x ↦ A x + B x :=
    hunif.elim (fun h ↦ h.add hB.1) (fun h ↦ h.add_left hA.1)
  obtain ⟨z, hz, h0, hxz, -, -, -⟩ :=
    hA.douglasRachford_exists_tendsto_toWeakSpace hB hγ hρ hsum hx hxs
  have hres := hA.douglasRachford_tendsto_sub hB hγ hρ hsum hx hxs
  obtain ⟨haA, haB⟩ := hA.mem_and_neg_mem_of_douglasRachfordStep_eq hB hγ hz
  set JA := resolventMap (fun y ↦ γ • A y) with hJA
  set JB := resolventMap (fun y ↦ γ • B y) with hJB
  set p := JA z with hp_def
  refine ⟨p, (hsumU.subsingleton_setOf_mem 0).eq_singleton_of_mem h0, ?_⟩
  set a := γ⁻¹ • (z - p) with ha_def
  set P := fun k ↦ JA (x k) with hP
  set Q := fun k ↦ JB ((2 : ℝ) • JA (x k) - x k) with hQ
  set ak := fun k ↦ γ⁻¹ • (x k - P k) with hak
  set bk := fun k ↦ γ⁻¹ • ((2 : ℝ) • P k - x k - Q k) with hbk
  have hPa : ∀ k, ak k ∈ A (P k) := fun k ↦
    (mem_smul_set_iff_inv_smul_mem₀ hγ.ne' _ _).1 ((hA.const_smul hγ).sub_resolventMap_mem _)
  have hQb : ∀ k, bk k ∈ B (Q k) := fun k ↦
    (mem_smul_set_iff_inv_smul_mem₀ hγ.ne' _ _).1 ((hB.const_smul hγ).sub_resolventMap_mem _)
  have hD : Tendsto (fun k ↦ Q k - P k) atTop (𝓝 0) := hres
  -- bounds
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto_toWeakSpace hxz)
  obtain ⟨S, hS⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hD)
  have hxb : ∀ k, ‖x k‖ ≤ R := fun k ↦ hR _ ⟨k, rfl⟩
  have hDb : ∀ k, ‖Q k - P k‖ ≤ S := fun k ↦ hS _ ⟨k, rfl⟩
  have hPb : ∀ k, ‖P k - p‖ ≤ R + ‖z‖ := fun k ↦
    ((hA.const_smul hγ).norm_resolventMap_sub_resolventMap_le (x k) z).trans
      ((norm_sub_le _ _).trans (by linarith [hxb k]))
  have hQb' : ∀ k, ‖Q k - p‖ ≤ S + (R + ‖z‖) := fun k ↦ by
    have := norm_sub_le_norm_sub_add_norm_sub (Q k) (P k) p
    linarith [hDb k, hPb k]
  have hbb : ∀ k, ‖bk k + a‖ ≤ γ⁻¹ * (R + ‖z‖ + ‖p‖ + R + S) + ‖a‖ := by
    intro k
    have e : bk k + a = γ⁻¹ • ((P k - x k) - (Q k - P k)) + a := by
      simp only [hbk]
      congr 2
      module
    rw [e]
    have hmain : ‖γ⁻¹ • ((P k - x k) - (Q k - P k))‖ ≤ γ⁻¹ * (R + ‖z‖ + ‖p‖ + R + S) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hγ.le)
      have h1 := norm_sub_le (P k - x k) (Q k - P k)
      have h2 := norm_sub_le (P k) (x k)
      have h3 := norm_le_norm_add_norm_sub' (P k) p
      linarith [hPb k, hxb k, hDb k]
    linarith [norm_add_le (γ⁻¹ • ((P k - x k) - (Q k - P k))) a]
  -- `a k + b k = (J_{γ A} x k - J_{γ B} (…)) / γ → 0`
  have hab : Tendsto (fun k ↦ ak k + bk k) atTop (𝓝 0) := by
    have h := hD.neg.const_smul γ⁻¹
    simp only [neg_zero, smul_zero] at h
    refine h.congr fun k ↦ ?_
    simp only [hak, hbk]
    rw [← smul_add]
    congr 1
    module
  -- the bound of [BC, (26.43)–(26.44)]
  have hRk : Tendsto (fun k ↦ ⟪P k - p, ak k + bk k⟫_ℝ + ⟪Q k - P k, bk k + a⟫_ℝ) atTop
      (𝓝 0) := by
    have h1 := tendsto_inner_zero_of_norm_le hPb hab
    have h2 := tendsto_inner_zero_of_norm_le hbb hD
    simpa [real_inner_comm] using h1.add h2
  have hid : ∀ k, ⟪P k - p, ak k - a⟫_ℝ + ⟪Q k - p, bk k - -a⟫_ℝ =
      ⟪P k - p, ak k + bk k⟫_ℝ + ⟪Q k - P k, bk k + a⟫_ℝ := fun k ↦ by
    simp only [inner_sub_left, inner_sub_right, inner_add_right, inner_neg_right]
    ring
  rcases hunif with hU | hU
  · -- `A` uniformly monotone on bounded sets
    obtain ⟨φ, hφ, hU'⟩ := hU _ (isBounded_insert_range_of_norm_sub_le hPb)
    have hle : ∀ k, φ ‖P k - p‖ ≤
        ⟪P k - p, ak k + bk k⟫_ℝ + ⟪Q k - P k, bk k + a⟫_ℝ := fun k ↦ by
      have h1 := hU' (mem_insert_of_mem _ ⟨k, rfl⟩) (mem_insert p _) (hPa k) haA
      have h2 := hB.1 (hQb k) haB
      linarith [hid k]
    have hP0 := hφ.tendsto_zero (fun k ↦ norm_nonneg _) hle hRk
    have hPp : Tendsto P atTop (𝓝 p) := tendsto_iff_norm_sub_tendsto_zero.2 hP0
    refine ⟨hPp, ?_⟩
    simpa using hD.add hPp
  · -- `B` uniformly monotone on bounded sets
    obtain ⟨φ, hφ, hU'⟩ := hU _ (isBounded_insert_range_of_norm_sub_le hQb')
    have hle : ∀ k, φ ‖Q k - p‖ ≤
        ⟪P k - p, ak k + bk k⟫_ℝ + ⟪Q k - P k, bk k + a⟫_ℝ := fun k ↦ by
      have h1 := hU' (mem_insert_of_mem _ ⟨k, rfl⟩) (mem_insert p _) (hQb k) haB
      have h2 := hA.1 (hPa k) haA
      linarith [hid k]
    have hQ0 := hφ.tendsto_zero (fun k ↦ norm_nonneg _) hle hRk
    have hQp : Tendsto Q atTop (𝓝 p) := tendsto_iff_norm_sub_tendsto_zero.2 hQ0
    refine ⟨?_, hQp⟩
    simpa using hQp.sub hD

/-- **Strong convergence of the Douglas–Rachford method for `f + g` with uniformly monotone `∂f`
or `∂g`** ([BC, Corollary 28.3 (v)][BC], with `f` and `g` exchanged): under the hypotheses of
`ConvexAnalysis.douglasRachford_exists_tendsto_toWeakSpace`, if `∂f` or `∂g` is uniformly monotone
on bounded sets, then `0 ∈ ∂f p + ∂g p` for exactly one `p`, `p` minimizes `f + g`, and the shadow
sequence `prox_{γ f} x k` and `prox_{γ g} (2 prox_{γ f} x k - x k)` converge to `p` in norm. [BC]
assumes uniform convexity of `f` or `g` on bounded sets, which gives the hypothesis here by
[BC, Example 22.5][BC]; for a global modulus this is
`ConvexAnalysis.UniformConvexFun.isUniformlyMonotoneOnBounded_subdifferential`, and for uniform
convexity on balls
`ConvexAnalysis.isUniformlyMonotoneOnBounded_subdifferential_of_forall_closedBall`. -/
theorem douglasRachford_tendsto_of_uniformlyMonotone {f g : H → EReal} (hf : ConvexFun f)
    (hflsc : LowerSemicontinuous f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k ∈ Icc (0 : ℝ) 2)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, ρ k * (2 - ρ k)) atTop atTop)
    (hx : ∀ k, x (k + 1) = x k + ρ k • (prox (fun y ↦ (γ : EReal) * g y)
      ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k) -
        prox (fun y ↦ (γ : EReal) * f y) (x k)))
    {xs : H} (hxs : 0 ∈ subdifferential f xs + subdifferential g xs)
    (hunif : IsUniformlyMonotoneOnBounded (subdifferential f) ∨
      IsUniformlyMonotoneOnBounded (subdifferential g)) :
    ∃ p, {z | 0 ∈ subdifferential f z + subdifferential g z} = {p} ∧
      IsMinOn (fun w ↦ f w + g w) univ p ∧
      Tendsto (fun k ↦ prox (fun y ↦ (γ : EReal) * f y) (x k)) atTop (𝓝 p) ∧
      Tendsto (fun k ↦ prox (fun y ↦ (γ : EReal) * g y)
        ((2 : ℝ) • prox (fun y ↦ (γ : EReal) * f y) (x k) - x k)) atTop (𝓝 p) := by
  obtain ⟨hfp, hgp⟩ := isProper_and_isProper_of_zero_mem_subdifferential_add hxs
  have eA := hf.resolventMap_const_smul_subdifferential hflsc hfp hγ
  have eB := hg.resolventMap_const_smul_subdifferential hglsc hgp hγ
  have hx' : ∀ k, x (k + 1) = x k +
      ρ k • (douglasRachfordStep (subdifferential f) (subdifferential g) γ (x k) - x k) := by
    intro k
    rw [douglasRachfordStep_subdifferential hf hflsc hfp hg hglsc hgp hγ, add_sub_assoc,
      add_sub_cancel_left]
    exact hx k
  obtain ⟨p, hP, h1, h2⟩ :=
    (hf.isMaximalMonotone_subdifferential hflsc hfp).douglasRachford_tendsto_of_uniformlyMonotone
      (hg.isMaximalMonotone_subdifferential hglsc hgp) hγ hρ hsum hx' hxs hunif
  rw [eA] at h1 h2
  rw [eB] at h2
  have hp : p ∈ {z | 0 ∈ subdifferential f z + subdifferential g z} := hP ▸ mem_singleton p
  exact ⟨p, hP, isMinOn_add_of_zero_mem_subdifferential_add hp, h1, h2⟩

end UniformlyMonotone

end ConvexAnalysis
