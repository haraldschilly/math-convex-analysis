/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.FenchelRockafellar
public import ConvexAnalysis.MonotoneSum

/-!
# Primal–dual operators and the Chambolle–Pock method

The primal–dual (Kuhn–Tucker) operator of the composite problem `min f + g ∘ L`, and of the
inclusion `0 ∈ A x + L† B⁻¹ (L x)`, on the Hilbert product `WithLp 2 (H × K)`, and the
**Chambolle–Pock method** (primal–dual hybrid gradient method)
`x (k + 1) = prox_{τ f} (x k - τ L† y k)`, `y (k + 1) = prox_{σ g*} (y k + σ L (2 x (k + 1) - x k))`
for `τ σ ‖L‖² < 1`, as the proximal point method for the primal–dual operator in a metric.

## Main definitions

* `ConvexAnalysis.prodOp A B`: the product operator `(x, y) ↦ A x × B y` on `WithLp 2 (H × K)`.
* `ConvexAnalysis.skewOp L`: the skew operator `(x, y) ↦ (L† y, -L x)`.
* `ConvexAnalysis.primalDualOp A B L`: the primal–dual operator
  `(x, y) ↦ (A x + L† y) × (B y - L x)` ([BC, Problem 26.30][BC], with `B` for [BC]'s `B⁻¹`).
* `ConvexAnalysis.chambollePockMetric L τ σ`: the metric `P (x, y) = (τ⁻¹ x - L† y, σ⁻¹ y - L x)`.

## Main statements

* `ConvexAnalysis.IsMaximalMonotone.prodOp`: the product of maximal monotone operators is
  maximal monotone ([BC, Proposition 20.23][BC]); `ConvexAnalysis.isMaximalMonotone_skewOp`: the
  skew operator is maximal monotone ([BC, Example 20.35][BC]);
  `ConvexAnalysis.IsMaximalMonotone.primalDualOp`: the primal–dual operator is maximal monotone
  ([BC, Proposition 26.32 (iii)][BC]).
* `ConvexAnalysis.zero_mem_primalDualOp_iff`: its zeros are the Kuhn–Tucker points,
  `-L† y ∈ A x` and `L x ∈ B y` ([BC, (26.95)][BC]); for `A = ∂f` and `B = ∂g*`,
  `-L† y ∈ ∂f x` and `y ∈ ∂g (L x)` (`ConvexAnalysis.zero_mem_primalDualOp_subdifferential_iff`).
  Such `x` minimizes `f + g ∘ L`, `y` maximizes the dual function `-f* (-L† y) - g* y`, and the
  values agree (`ConvexAnalysis.isMinOn_add_comp_and_isMaxOn_of_hasSubgradientAt`, the
  Fenchel–Rockafellar duality of `FenchelRockafellar.lean` with `w = -y`).
* `ConvexAnalysis.IsMaximalMonotone.preconditionedProximalPoint_exists_tendsto_toWeakSpace`:
  the **preconditioned proximal point method** `-P (z (k + 1) - z k) ∈ M (z (k + 1))`, for a
  maximal monotone `M` with a zero and a bounded self-adjoint `P` with `c ‖u‖² ≤ ⟪P u, u⟫`,
  `c > 0`, converges weakly to a zero of `M`.
* `ConvexAnalysis.IsMaximalMonotone.chambollePock_exists_tendsto_toWeakSpace`: the
  **Chambolle–Pock method for monotone inclusions**,
  `x (k + 1) = J_{τ A} (x k - τ L† y k)`, `y (k + 1) = J_{σ B} (y k + σ L (2 x (k + 1) - x k))`,
  converges weakly to a Kuhn–Tucker point if `τ σ ‖L‖² < 1` and there is one.
* `ConvexAnalysis.chambollePock_exists_tendsto_toWeakSpace`: the **Chambolle–Pock method** for
  `min f + g ∘ L` (the method of [Chambolle–Pock][ChambollePock2011] with `θ = 1`): the iterates
  converge weakly to a primal solution `x⋆` and a dual solution `y⋆` with zero duality
  gap; in finite dimension in norm (`ConvexAnalysis.chambollePock_exists_tendsto`).

## Implementation notes

The Chambolle–Pock iteration is the preconditioned proximal point method for the primal–dual
operator `M` with the metric `P` of `ConvexAnalysis.chambollePockMetric`
([He–Yuan][HeYuan2012]): its optimality conditions are exactly
`-P (z (k + 1) - z k) ∈ M (z (k + 1))` for `z k = (x k, y k)`. Instead of renorming
`WithLp 2 (H × K)` with `⟪P ·, ·⟫`, the Fejér inequality is proved in the `P`-norm and the weak
limit is identified with Opial's lemma in that norm
(`ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner_apply`). The constant
`c = (1 - τ σ ‖L‖²) / (τ + σ)` is the bound of the smaller eigenvalue of `P` by determinant over
trace. [Chambolle–Pock][ChambollePock2011] prove convergence in finite dimension; the weak
convergence in Hilbert spaces follows the proximal point interpretation of
[He–Yuan][HeYuan2012]. The ergodic `O(1 / N)` rate of the
partial primal–dual gap of [Chambolle–Pock][ChambollePock2011] is not formalized.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Sections 20.2 and 26.8.
* [A. Chambolle, T. Pock, *A first-order primal-dual algorithm for convex problems with
  applications to imaging*][ChambollePock2011], J. Math. Imaging Vision 40 (2011), 120–145.
* [B. He, X. Yuan, *Convergence analysis of primal-dual algorithms for a saddle-point problem:
  from contraction perspective*][HeYuan2012], SIAM J. Imaging Sci. 5 (2012), 119–149.

## Tags

primal–dual method, Chambolle–Pock method, primal–dual hybrid gradient, Kuhn–Tucker point,
saddle point, maximal monotone operator, product operator, skew operator, proximal point method,
variable metric
-/

@[expose] public section

open Set Filter Topology Bornology WithLp
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {A : H → Set H} {B : K → Set K}

section Product

/-- The **product operator** `A × B` on the Hilbert product `WithLp 2 (H × K)`,
`(x, y) ↦ A x × B y` [BC, Proposition 20.23][BC]. -/
def prodOp (A : H → Set H) (B : K → Set K) (z : WithLp 2 (H × K)) : Set (WithLp 2 (H × K)) :=
  {w | w.fst ∈ A z.fst ∧ w.snd ∈ B z.snd}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] in
/-- Membership in the product operator. -/
@[simp]
theorem mem_prodOp {z w : WithLp 2 (H × K)} :
    w ∈ prodOp A B z ↔ w.fst ∈ A z.fst ∧ w.snd ∈ B z.snd :=
  Iff.rfl

/-- The product of monotone operators is monotone. -/
theorem IsMonotoneOp.prodOp (hA : IsMonotoneOp A) (hB : IsMonotoneOp B) :
    IsMonotoneOp (prodOp A B) := by
  rintro z z' w w' ⟨hw1, hw2⟩ ⟨hw1', hw2'⟩
  simp only [prod_inner_apply, ofLp_fst, ofLp_snd, sub_fst, sub_snd]
  exact add_nonneg (hA hw1 hw1') (hB hw2 hw2')

/-- The product of maximal monotone operators is maximal monotone [BC, Proposition 20.23][BC]:
its resolvent is the product of the resolvents. -/
theorem IsMaximalMonotone.prodOp [CompleteSpace H] [CompleteSpace K] (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) : IsMaximalMonotone (prodOp A B) :=
  (hA.1.prodOp hB.1).isMaximalMonotone_of_surjective fun p ↦
    ⟨toLp 2 (resolventMap A p.fst, resolventMap B p.snd), by
      simp only [mem_resolvent, mem_prodOp, sub_fst, sub_snd, toLp_fst, toLp_snd]
      exact ⟨hA.sub_resolventMap_mem _, hB.sub_resolventMap_mem _⟩⟩

end Product

section Skew

variable [CompleteSpace H] [CompleteSpace K]

/-- The **skew operator** `S (x, y) = (L† y, -L x)` of `L : H →L[ℝ] K` on `WithLp 2 (H × K)`
[BC, Proposition 26.32 (ii)][BC]: a bounded linear operator with `S† = -S`. -/
noncomputable def skewOp (L : H →L[ℝ] K) : WithLp 2 (H × K) →L[ℝ] WithLp 2 (H × K) :=
  ((prodContinuousLinearEquiv 2 ℝ H K).symm : H × K →L[ℝ] WithLp 2 (H × K)) ∘L
    (((L†) ∘L sndL 2 ℝ H K).prod (-(L ∘L fstL 2 ℝ H K)))

/-- The skew operator in coordinates: `S (x, y) = (L† y, -L x)`. -/
theorem skewOp_apply (L : H →L[ℝ] K) (z : WithLp 2 (H × K)) :
    skewOp L z = toLp 2 ((L†) z.snd, -L z.fst) :=
  rfl

/-- The skew operator is skew: `⟪z, S z⟫ = 0`. -/
theorem inner_skewOp_self (L : H →L[ℝ] K) (z : WithLp 2 (H × K)) : ⟪z, skewOp L z⟫_ℝ = 0 := by
  simp only [skewOp_apply, prod_inner_apply, ofLp_fst, ofLp_snd,
    ContinuousLinearMap.adjoint_inner_right, inner_neg_right, real_inner_comm z.snd]
  ring

/-- The skew operator is monotone. -/
theorem isMonotoneOp_skewOp (L : H →L[ℝ] K) : IsMonotoneOp fun z ↦ {skewOp L z} :=
  isMonotoneOp_singleton_iff.2 fun z w ↦ by rw [← map_sub, inner_skewOp_self]

/-- The skew operator is maximal monotone [BC, Example 20.35][BC]. -/
theorem isMaximalMonotone_skewOp (L : H →L[ℝ] K) : IsMaximalMonotone fun z ↦ {skewOp L z} :=
  (isMonotoneOp_skewOp L).isMaximalMonotone_of_continuous (skewOp L).continuous

/-- The **primal–dual operator** `M (x, y) = (A x + L† y) × (B y - L x)` of maximal monotone
`A : H → Set H`, `B : K → Set K` and `L : H →L[ℝ] K`, the operator `M + S` of
[BC, Problem 26.30][BC] (with `z = 0`, `r = 0`, and `B` in place of [BC]'s `B⁻¹`). Its zeros are
the **Kuhn–Tucker points** `(x, y)` with `-L† y ∈ A x` and `L x ∈ B y`
(`ConvexAnalysis.zero_mem_primalDualOp_iff`); for `A = ∂f` and `B = ∂g*` they are the primal–dual
solutions of `min f + g ∘ L`. -/
noncomputable def primalDualOp (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K)
    (z : WithLp 2 (H × K)) : Set (WithLp 2 (H × K)) :=
  prodOp A B z + {skewOp L z}

/-- Membership in the primal–dual operator: `w ∈ M (x, y)` iff `w.1 - L† y ∈ A x` and
`w.2 + L x ∈ B y`. -/
theorem mem_primalDualOp_iff {L : H →L[ℝ] K} {z w : WithLp 2 (H × K)} :
    w ∈ primalDualOp A B L z ↔ w.fst - (L†) z.snd ∈ A z.fst ∧ w.snd + L z.fst ∈ B z.snd := by
  rw [primalDualOp, add_singleton, mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [skewOp_apply] using hu
  · intro h
    refine ⟨w - skewOp L z, ?_, sub_add_cancel _ _⟩
    simpa [skewOp_apply] using h

/-- The zeros of the primal–dual operator are the **Kuhn–Tucker points** [BC, (26.95)][BC]:
`0 ∈ M (x, y)` iff `-L† y ∈ A x` and `L x ∈ B y`. -/
theorem zero_mem_primalDualOp_iff {L : H →L[ℝ] K} {z : WithLp 2 (H × K)} :
    0 ∈ primalDualOp A B L z ↔ -((L†) z.snd) ∈ A z.fst ∧ L z.fst ∈ B z.snd := by
  simp [mem_primalDualOp_iff]

/-- The primal–dual operator of maximal monotone operators is maximal monotone
[BC, Proposition 26.32 (iii)][BC]: the product operator is maximal monotone, and the skew
operator is monotone and continuous. -/
theorem IsMaximalMonotone.primalDualOp (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (L : H →L[ℝ] K) : IsMaximalMonotone (primalDualOp A B L) :=
  (hA.prodOp hB).add_continuous (isMonotoneOp_skewOp L) (skewOp L).continuous

end Skew

section Saddle

variable [CompleteSpace H] [CompleteSpace K] {f : H → EReal} {g : K → EReal}

/-- **Kuhn–Tucker points solve the primal and the dual problem** with zero duality gap
([BC, Corollary 19.19, Proposition 19.20 (v)][BC] for proper lower semicontinuous convex `f`,
`g`; [R, Theorem 31.3][R]): if `-L† y ∈ ∂f x` and `y ∈ ∂g (L x)`, then `x` minimizes `f + g ∘ L`,
`y` maximizes the dual function `-f* (-L† y) - g* y` (the dual problem of
[BC, Proposition 19.20 (iii)][BC]), and the two values agree. No convexity is needed. The dual is
the Fenchel–Rockafellar dual `sup_w -f* (L† w) - g* (-w)` of `FenchelRockafellar.lean` with
`w = -y`. -/
theorem isMinOn_add_comp_and_isMaxOn_of_hasSubgradientAt (L : H →L[ℝ] K) {x : H} {y : K}
    (hx : HasSubgradientAt f (-((L†) y)) x) (hy : HasSubgradientAt g y (L x)) :
    IsMinOn (fun u ↦ f u + g (L u)) univ x ∧
      IsMaxOn (fun v ↦ -fenchelConjugate f (-((L†) v)) - fenchelConjugate g v) univ y ∧
      -fenchelConjugate f (-((L†) y)) - fenchelConjugate g y = f x + g (L x) := by
  have hmin : IsMinOn (fun u ↦ f u + g (L u)) univ x :=
    isMinOn_add_of_zero_mem_subdifferential_add (g := g ∘ L)
      ⟨_, hx, _, hy.comp_continuousLinearMap L, neg_add_cancel _⟩
  obtain ⟨a, ha⟩ := hx.exists_coe
  obtain ⟨b, hb⟩ := hy.exists_coe
  have hr : f x + g (L x) = ((a + b : ℝ) : EReal) := by rw [ha, hb, EReal.coe_add]
  have heq := (hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq L (w := -y) hr).1
    ⟨by rwa [map_neg], by rwa [neg_neg]⟩
  rw [map_neg, neg_neg] at heq
  refine ⟨hmin, fun v _ ↦ ?_, heq⟩
  have h := neg_fenchelConjugate_sub_le_add_comp f g L x (-v)
  rw [map_neg, neg_neg] at h
  exact h.trans_eq heq.symm

/-- The Kuhn–Tucker points of `min f + g ∘ L` for a lower semicontinuous convex `g` that never
takes the value `⊥`: `0 ∈ M (x, y)` for `A = ∂f` and `B = ∂g*` iff `-L† y ∈ ∂f x` and
`y ∈ ∂g (L x)` ([BC, Corollary 16.30][BC]). -/
theorem zero_mem_primalDualOp_subdifferential_iff (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgbot : ∀ v, g v ≠ ⊥) (L : H →L[ℝ] K) {x : H} {y : K} :
    0 ∈ primalDualOp (subdifferential f) (subdifferential (fenchelConjugate g)) L
        (toLp 2 (x, y)) ↔
      HasSubgradientAt f (-((L†) y)) x ∧ HasSubgradientAt g y (L x) := by
  rw [zero_mem_primalDualOp_iff]
  simp only [toLp_fst, toLp_snd, mem_subdifferential]
  rw [hg.hasSubgradientAt_fenchelConjugate_iff hglsc hgbot]

end Saddle

section Preconditioned

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : E → Set E}

/-- The expansion `⟪P (u - v), u - v⟫ = ⟪P u, u⟫ - 2 ⟪u, P v⟫ + ⟪P v, v⟫` for a self-adjoint
`P`. -/
private theorem inner_map_sub_sub {P : E →L[ℝ] E} (hPs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    (u v : E) : ⟪P (u - v), u - v⟫_ℝ = ⟪P u, u⟫_ℝ - 2 * ⟪u, P v⟫_ℝ + ⟪P v, v⟫_ℝ := by
  have h1 := hPs u v
  have h2 : ⟪P v, u⟫_ℝ = ⟪u, P v⟫_ℝ := real_inner_comm _ _
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- The **Fejér inequality of the preconditioned proximal point method**: if
`-P (z (k + 1) - z k) ∈ M (z (k + 1))` for a monotone `M` and a self-adjoint `P`, and `0 ∈ M s`,
then `‖z (k + 1) - s‖²_P + ‖z (k + 1) - z k‖²_P ≤ ‖z k - s‖²_P`, with `‖u‖²_P = ⟪P u, u⟫`. -/
theorem IsMonotoneOp.preconditionedProximalPoint_inner_le (hM : IsMonotoneOp M)
    {P : E →L[ℝ] E} (hPs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) {z : ℕ → E}
    (hz : ∀ k, -P (z (k + 1) - z k) ∈ M (z (k + 1))) {s : E} (hs : 0 ∈ M s) (k : ℕ) :
    ⟪P (z (k + 1) - s), z (k + 1) - s⟫_ℝ + ⟪P (z (k + 1) - z k), z (k + 1) - z k⟫_ℝ ≤
      ⟪P (z k - s), z k - s⟫_ℝ := by
  have hmono := hM (hz k) hs
  rw [sub_zero, inner_neg_right] at hmono
  have e : z k - s = (z (k + 1) - s) - (z (k + 1) - z k) := by abel
  rw [e, inner_map_sub_sub hPs (z (k + 1) - s) (z (k + 1) - z k)]
  linarith

/-- The steps of the **preconditioned proximal point method** tend to `0`: if
`-P (z (k + 1) - z k) ∈ M (z (k + 1))` for a monotone `M` with a zero and a self-adjoint `P` with
`c ‖u‖² ≤ ⟪P u, u⟫`, `c > 0`, then `z (k + 1) - z k → 0`. -/
theorem IsMonotoneOp.preconditionedProximalPoint_tendsto_sub (hM : IsMonotoneOp M)
    {P : E →L[ℝ] E} (hPs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) {c : ℝ} (hc : 0 < c)
    (hPc : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪P u, u⟫_ℝ) {z : ℕ → E}
    (hz : ∀ k, -P (z (k + 1) - z k) ∈ M (z (k + 1))) {s : E} (hs : 0 ∈ M s) :
    Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) := by
  have hQ : ∀ u, 0 ≤ ⟪P u, u⟫_ℝ := fun u ↦ (by positivity : 0 ≤ c * ‖u‖ ^ 2).trans (hPc u)
  have hsum : Summable fun k ↦ ⟪P (z (k + 1) - z k), z (k + 1) - z k⟫_ℝ :=
    summable_of_mul_le_sub one_pos (fun k ↦ hQ _) (fun k ↦ hQ (z k - s)) fun k ↦ by
      have := hM.preconditionedProximalPoint_inner_le hPs hz hs k
      linarith
  refine tendsto_zero_of_tendsto_norm_sq ?_
  have h := hsum.tendsto_atTop_zero.div_const c
  rw [zero_div] at h
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) h
  rw [le_div_iff₀ hc, mul_comm]
  exact hPc _

/-- **Convergence of the preconditioned proximal point method** (the proximal point algorithm in
the metric `⟪P ·, ·⟫`; for `P = γ⁻¹ id` it is `ConvexAnalysis.IsMaximalMonotone.
proximalPoint_exists_tendsto_toWeakSpace`): for a maximal monotone `M` with a zero and a bounded
self-adjoint `P` with `c ‖u‖² ≤ ⟪P u, u⟫`, `c > 0`, every sequence with
`-P (z (k + 1) - z k) ∈ M (z (k + 1))`, that is `z (k + 1) = (P + M)⁻¹ (P z k)`, converges weakly to
a zero of `M`. The proof is Fejér monotonicity in the norm `⟪P ·, ·⟫^(1/2)` and Opial's lemma in
that norm (`ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner_apply`); the weak
cluster points are zeros by the weak–strong closedness of the graph of `M`. -/
theorem IsMaximalMonotone.preconditionedProximalPoint_exists_tendsto_toWeakSpace [CompleteSpace E]
    (hM : IsMaximalMonotone M) {P : E →L[ℝ] E} (hPs : ∀ u v, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ) {c : ℝ}
    (hc : 0 < c) (hPc : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪P u, u⟫_ℝ) {z : ℕ → E}
    (hz : ∀ k, -P (z (k + 1) - z k) ∈ M (z (k + 1))) {s : E} (hs : 0 ∈ M s) :
    ∃ s', 0 ∈ M s' ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (z k)) atTop (𝓝 (toWeakSpace ℝ E s')) := by
  set Q : E → ℝ := fun u ↦ ⟪P u, u⟫_ℝ with hQdef
  have hQ : ∀ u, 0 ≤ Q u := fun u ↦ (by positivity : 0 ≤ c * ‖u‖ ^ 2).trans (hPc u)
  have hfej : ∀ s, 0 ∈ M s → ∀ k, Q (z (k + 1) - s) + Q (z (k + 1) - z k) ≤ Q (z k - s) :=
    fun s hs ↦ hM.1.preconditionedProximalPoint_inner_le hPs hz hs
  -- `Q (z k - s)` is antitone and converges for every zero `s`
  have hanti : ∀ s, 0 ∈ M s → Antitone fun k ↦ Q (z k - s) := fun s hs ↦
    antitone_nat_of_succ_le fun k ↦ by
      have := hfej s hs k
      have := hQ (z (k + 1) - z k)
      linarith
  have hconvQ : ∀ s, 0 ∈ M s → ∃ a, Tendsto (fun k ↦ Q (z k - s)) atTop (𝓝 a) := fun s hs ↦
    ⟨_, tendsto_atTop_ciInf (hanti s hs) ⟨0, by rintro _ ⟨k, rfl⟩; exact hQ _⟩⟩
  have hstep := hM.1.preconditionedProximalPoint_tendsto_sub hPs hc hPc hz hs
  -- boundedness
  have hbdd : IsBounded (range z) := by
    refine isBounded_iff_forall_norm_le.2 ⟨‖s‖ + (1 + Q (z 0 - s) / c), ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : c * ‖z k - s‖ ^ 2 ≤ Q (z 0 - s) := (hPc _).trans (hanti s hs (Nat.zero_le k))
    have h2 : ‖z k - s‖ ^ 2 ≤ Q (z 0 - s) / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact h1
    have h3 : ‖z k - s‖ ≤ 1 + ‖z k - s‖ ^ 2 := by nlinarith [norm_nonneg (z k - s)]
    calc ‖z k‖ = ‖s + (z k - s)‖ := by rw [add_sub_cancel]
      _ ≤ ‖s‖ + ‖z k - s‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  refine exists_mem_tendsto_toWeakSpace_of_tendsto_inner_apply (C := {s | 0 ∈ M s}) P
    (fun w hw ↦ ?_) hbdd (fun s hs s' hs' ↦ ?_) (fun w φ hφ hw ↦ ?_)
  · -- `P` is positive definite
    have h := hPc w
    rw [real_inner_comm, hw] at h
    have : ‖w‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  · -- `⟪z k, P (s - s')⟫` converges
    obtain ⟨a, ha⟩ := hconvQ s hs
    obtain ⟨b, hb⟩ := hconvQ s' hs'
    refine ⟨(b - a - Q s' + Q s) / 2, ((((hb.sub ha).sub_const (Q s')).add_const (Q s)).div_const
      2).congr fun k ↦ ?_⟩
    simp only [Q, inner_map_sub_sub hPs, map_sub, inner_sub_right]
    ring
  · -- weak cluster points are zeros
    have hw' : Tendsto (fun k ↦ toWeakSpace ℝ E (z (φ k + 1))) atTop (𝓝 (toWeakSpace ℝ E w)) := by
      have h := hw.add (tendsto_toWeakSpace_of_tendsto (hstep.comp hφ.tendsto_atTop))
      rw [map_zero, add_zero] at h
      exact h.congr fun k ↦ by simp
    have hP0 : Tendsto (fun k ↦ -P (z (φ k + 1) - z (φ k))) atTop (𝓝 0) := by
      have h := ((P.continuous.tendsto 0).comp (hstep.comp hφ.tendsto_atTop)).neg
      rw [map_zero, neg_zero] at h
      exact h
    exact hM.mem_of_tendsto_toWeakSpace hw' hP0 fun k ↦ hz (φ k)

end Preconditioned

section ChambollePock

/-- A sequence in `WithLp 2 (H × K)` that converges weakly has weakly convergent first
components. -/
theorem tendsto_toWeakSpace_fst [CompleteSpace H] {ι : Type*} {l : Filter ι}
    {z : ι → WithLp 2 (H × K)} {s : WithLp 2 (H × K)}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × K)) (z k)) l
      (𝓝 (toWeakSpace ℝ (WithLp 2 (H × K)) s))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (z k).fst) l (𝓝 (toWeakSpace ℝ H s.fst)) :=
  tendsto_toWeakSpace_iff_forall_inner_tendsto.2 fun v ↦ by
    simpa using tendsto_inner_of_tendsto_toWeakSpace h (toLp 2 (v, (0 : K)))

/-- A sequence in `WithLp 2 (H × K)` that converges weakly has weakly convergent second
components. -/
theorem tendsto_toWeakSpace_snd [CompleteSpace K] {ι : Type*} {l : Filter ι}
    {z : ι → WithLp 2 (H × K)} {s : WithLp 2 (H × K)}
    (h : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × K)) (z k)) l
      (𝓝 (toWeakSpace ℝ (WithLp 2 (H × K)) s))) :
    Tendsto (fun k ↦ toWeakSpace ℝ K (z k).snd) l (𝓝 (toWeakSpace ℝ K s.snd)) :=
  tendsto_toWeakSpace_iff_forall_inner_tendsto.2 fun v ↦ by
    simpa using tendsto_inner_of_tendsto_toWeakSpace h (toLp 2 ((0 : H), v))

variable [CompleteSpace H] [CompleteSpace K]

/-- The **metric of the Chambolle–Pock method**,
`P (x, y) = (τ⁻¹ x - L† y, σ⁻¹ y - L x)` on `WithLp 2 (H × K)`. It is self-adjoint
(`ConvexAnalysis.inner_chambollePockMetric_comm`) and positive definite for
`τ σ ‖L‖² < 1` (`ConvexAnalysis.mul_norm_sq_le_inner_chambollePockMetric`), and the
Chambolle–Pock method is the proximal point method for the primal–dual operator in the metric
`⟪P ·, ·⟫` ([HeYuan2012]). -/
noncomputable def chambollePockMetric (L : H →L[ℝ] K) (τ σ : ℝ) :
    WithLp 2 (H × K) →L[ℝ] WithLp 2 (H × K) :=
  ((prodContinuousLinearEquiv 2 ℝ H K).symm : H × K →L[ℝ] WithLp 2 (H × K)) ∘L
    ((τ⁻¹ • fstL 2 ℝ H K - (L†) ∘L sndL 2 ℝ H K).prod
      (σ⁻¹ • sndL 2 ℝ H K - L ∘L fstL 2 ℝ H K))

/-- The metric of the Chambolle–Pock method in coordinates. -/
theorem chambollePockMetric_apply (L : H →L[ℝ] K) (τ σ : ℝ) (z : WithLp 2 (H × K)) :
    chambollePockMetric L τ σ z = toLp 2 (τ⁻¹ • z.fst - (L†) z.snd, σ⁻¹ • z.snd - L z.fst) :=
  rfl

/-- The metric of the Chambolle–Pock method is self-adjoint. -/
theorem inner_chambollePockMetric_comm (L : H →L[ℝ] K) (τ σ : ℝ) (u v : WithLp 2 (H × K)) :
    ⟪chambollePockMetric L τ σ u, v⟫_ℝ = ⟪u, chambollePockMetric L τ σ v⟫_ℝ := by
  simp only [chambollePockMetric_apply, prod_inner_apply, ofLp_fst, ofLp_snd,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm v.fst u.fst, real_inner_comm v.snd u.snd, real_inner_comm (L v.fst) u.snd]
  ring

/-- `λ (α² + β²) ≤ σ α² + τ β² - 2 m α β` with `λ = (τ σ - m²) / (τ + σ)`, the smaller eigenvalue
bound of a positive definite `2 × 2` matrix, for `|m| ... ` with `m² < τ σ`. -/
private theorem mul_add_sq_le_of_sq_lt {τ σ t α β : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hτσ : τ * σ * t ^ 2 < 1) :
    (1 - τ * σ * t ^ 2) / (τ + σ) * (α ^ 2 + β ^ 2) ≤
      τ⁻¹ * α ^ 2 + σ⁻¹ * β ^ 2 - 2 * (t * α * β) := by
  set lam := τ * σ * (1 - τ * σ * t ^ 2) / (τ + σ) with hlam
  have hτσ' : 0 < τ + σ := add_pos hτ hσ
  have hl : lam * (τ + σ) = τ * σ - (τ * σ * t) ^ 2 := by
    rw [hlam, div_mul_cancel₀ _ hτσ'.ne']
    ring
  have hl0 : 0 ≤ lam := div_nonneg (mul_nonneg (mul_pos hτ hσ).le (by linarith)) hτσ'.le
  have h1 : 0 < σ - lam := by nlinarith [sq_nonneg (τ * σ * t)]
  have key : (σ - lam) * (σ * α ^ 2 + τ * β ^ 2 - 2 * (τ * σ * t) * α * β -
      lam * (α ^ 2 + β ^ 2)) = ((σ - lam) * α - τ * σ * t * β) ^ 2 + lam ^ 2 * β ^ 2 := by
    linear_combination (-β ^ 2) * hl
  have h2 : 0 ≤ σ * α ^ 2 + τ * β ^ 2 - 2 * (τ * σ * t) * α * β - lam * (α ^ 2 + β ^ 2) := by
    refine (mul_nonneg_iff_of_pos_left h1).1 ?_
    rw [key]
    positivity
  have e : τ⁻¹ * α ^ 2 + σ⁻¹ * β ^ 2 - 2 * (t * α * β) -
      (1 - τ * σ * t ^ 2) / (τ + σ) * (α ^ 2 + β ^ 2) =
      (σ * α ^ 2 + τ * β ^ 2 - 2 * (τ * σ * t) * α * β - lam * (α ^ 2 + β ^ 2)) / (τ * σ) := by
    rw [hlam]
    field_simp
  have h3 := div_nonneg h2 (mul_pos hτ hσ).le
  rw [← e] at h3
  linarith

/-- The metric of the Chambolle–Pock method is positive definite for `τ σ ‖L‖² < 1`:
`c ‖u‖² ≤ ⟪P u, u⟫` with `c = (1 - τ σ ‖L‖²) / (τ + σ) > 0`. -/
theorem mul_norm_sq_le_inner_chambollePockMetric (L : H →L[ℝ] K) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hτσ : τ * σ * ‖L‖ ^ 2 < 1) (u : WithLp 2 (H × K)) :
    (1 - τ * σ * ‖L‖ ^ 2) / (τ + σ) * ‖u‖ ^ 2 ≤ ⟪chambollePockMetric L τ σ u, u⟫_ℝ := by
  have e : ⟪chambollePockMetric L τ σ u, u⟫_ℝ =
      τ⁻¹ * ‖u.fst‖ ^ 2 + σ⁻¹ * ‖u.snd‖ ^ 2 - 2 * ⟪L u.fst, u.snd⟫_ℝ := by
    simp only [chambollePockMetric_apply, prod_inner_apply, ofLp_fst, ofLp_snd,
      inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm (L u.fst) u.snd]
    ring
  have hL : ⟪L u.fst, u.snd⟫_ℝ ≤ ‖L‖ * ‖u.fst‖ * ‖u.snd‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _))
  rw [e, prod_norm_sq_eq_of_L2]
  have := mul_add_sq_le_of_sq_lt (α := ‖u.fst‖) (β := ‖u.snd‖) hτ hσ hτσ
  linarith

/-- **Convergence of the Chambolle–Pock method for monotone inclusions**: for maximal monotone
`A : H → Set H`, `B : K → Set K`, `L : H →L[ℝ] K` and steps `τ, σ > 0` with `τ σ ‖L‖² < 1`, if
the Kuhn–Tucker problem `-L† y ∈ A x`, `L x ∈ B y` has a solution, then the iteration
`x (k + 1) = J_{τ A} (x k - τ L† y k)`,
`y (k + 1) = J_{σ B} (y k + σ L (2 x (k + 1) - x k))`
converges weakly to a solution `(x⋆, y⋆)`. For `A = ∂f`, `B = ∂g*` this is the method of
[Chambolle–Pock][ChambollePock2011] with `θ = 1`
(`ConvexAnalysis.chambollePock_exists_tendsto_toWeakSpace`); [Chambolle–Pock, Theorem
1][ChambollePock2011] proves convergence in finite dimension. The proof is that of
[He–Yuan][HeYuan2012]: the iteration is the preconditioned proximal point method
`-P (z (k + 1) - z k) ∈ M (z (k + 1))` for the primal–dual operator `M` and the metric `P` of
`ConvexAnalysis.chambollePockMetric`, which is positive definite exactly when `τ σ ‖L‖² < 1`. -/
theorem IsMaximalMonotone.chambollePock_exists_tendsto_toWeakSpace (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (L : H →L[ℝ] K) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hτσ : τ * σ * ‖L‖ ^ 2 < 1) {x : ℕ → H} {y : ℕ → K}
    (hx : ∀ k, x (k + 1) = resolventMap (fun u ↦ τ • A u) (x k - τ • (L†) (y k)))
    (hy : ∀ k, y (k + 1) =
      resolventMap (fun v ↦ σ • B v) (y k + σ • L ((2 : ℝ) • x (k + 1) - x k)))
    {xs : H} {ys : K} (hxs : -((L†) ys) ∈ A xs) (hys : L xs ∈ B ys) :
    ∃ xs ys, -((L†) ys) ∈ A xs ∧ L xs ∈ B ys ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xs)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (y k)) atTop (𝓝 (toWeakSpace ℝ K ys)) := by
  set z : ℕ → WithLp 2 (H × K) := fun k ↦ toLp 2 (x k, y k) with hzdef
  have hz : ∀ k, -chambollePockMetric L τ σ (z (k + 1) - z k) ∈
      ConvexAnalysis.primalDualOp A B L (z (k + 1)) := by
    intro k
    rw [mem_primalDualOp_iff]
    have h1 := (hA.const_smul hτ).sub_resolventMap_mem (x k - τ • (L†) (y k))
    rw [← hx k, mem_smul_set_iff_inv_smul_mem₀ hτ.ne'] at h1
    have h2 := (hB.const_smul hσ).sub_resolventMap_mem (y k + σ • L ((2 : ℝ) • x (k + 1) - x k))
    rw [← hy k, mem_smul_set_iff_inv_smul_mem₀ hσ.ne'] at h2
    simp only [hzdef, chambollePockMetric_apply, neg_fst, neg_snd, sub_fst, sub_snd, toLp_fst,
      toLp_snd]
    constructor
    · convert h1 using 1
      simp only [map_sub, smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
      abel
    · convert h2 using 1
      simp only [map_sub, map_smul]
      match_scalars <;> field_simp
      norm_num
  obtain ⟨s, hs, hzs⟩ :=
    (hA.primalDualOp hB L).preconditionedProximalPoint_exists_tendsto_toWeakSpace
    (inner_chambollePockMetric_comm L τ σ) (div_pos (sub_pos.2 hτσ) (add_pos hτ hσ))
    (mul_norm_sq_le_inner_chambollePockMetric L hτ hσ hτσ) hz (s := toLp 2 (xs, ys))
    (zero_mem_primalDualOp_iff.2 ⟨hxs, hys⟩)
  rw [zero_mem_primalDualOp_iff] at hs
  exact ⟨s.fst, s.snd, hs.1, hs.2, tendsto_toWeakSpace_fst hzs, tendsto_toWeakSpace_snd hzs⟩

end ChambollePock

section ChambollePockMin

variable {f : H → EReal} {g : K → EReal} {x : ℕ → H} {y : ℕ → K}

/-- **Convergence of the Chambolle–Pock method** ([Chambolle–Pock][ChambollePock2011] with
`θ = 1`, there in finite dimension) for `min f + g ∘ L`, with proper lower
semicontinuous convex `f`, `g` and `L : H →L[ℝ] K`: with steps `τ, σ > 0`, `τ σ ‖L‖² < 1`, the
iteration
`x (k + 1) = prox_{τ f} (x k - τ L† y k)`,
`y (k + 1) = prox_{σ g*} (y k + σ L (2 x (k + 1) - x k))`
converges weakly to a Kuhn–Tucker point `(x⋆, y⋆)`, `-L† y⋆ ∈ ∂f x⋆` and `y⋆ ∈ ∂g (L x⋆)`, if
there is one. Then `x⋆` minimizes `f + g ∘ L`, `y⋆` maximizes the dual function
`-f* (-L† y) - g* y`, and the optimal values agree
(`ConvexAnalysis.isMinOn_add_comp_and_isMaxOn_of_hasSubgradientAt`). By
`ConvexAnalysis.isMinOn_add_comp_iff`, a Kuhn–Tucker point exists if `f + g ∘ L` has a minimizer
and `g` is bounded above near a point of `L (dom f)`. -/
theorem chambollePock_exists_tendsto_toWeakSpace [CompleteSpace H] [CompleteSpace K]
    (hf : ConvexFun f) (hflsc : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (L : H →L[ℝ] K) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hτσ : τ * σ * ‖L‖ ^ 2 < 1)
    (hx : ∀ k, x (k + 1) = prox (fun u ↦ (τ : EReal) * f u) (x k - τ • (L†) (y k)))
    (hy : ∀ k, y (k + 1) = prox (fun v ↦ (σ : EReal) * fenchelConjugate g v)
      (y k + σ • L ((2 : ℝ) • x (k + 1) - x k)))
    {xs : H} {ys : K} (hxs : HasSubgradientAt f (-((L†) ys)) xs)
    (hys : HasSubgradientAt g ys (L xs)) :
    ∃ xs ys, HasSubgradientAt f (-((L†) ys)) xs ∧ HasSubgradientAt g ys (L xs) ∧
      IsMinOn (fun u ↦ f u + g (L u)) univ xs ∧
      IsMaxOn (fun v ↦ -fenchelConjugate f (-((L†) v)) - fenchelConjugate g v) univ ys ∧
      -fenchelConjugate f (-((L†) ys)) - fenchelConjugate g ys = f xs + g (L xs) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xs)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (y k)) atTop (𝓝 (toWeakSpace ℝ K ys)) := by
  have hg'p := hgp.isProper_fenchelConjugate hg hglsc
  rw [← hf.resolventMap_const_smul_subdifferential hflsc hfp hτ] at hx
  rw [← (convexFun_fenchelConjugate g).resolventMap_const_smul_subdifferential
    (lowerSemicontinuous_fenchelConjugate g) hg'p hσ] at hy
  obtain ⟨xs', ys', h1, h2, hxw, hyw⟩ :=
    (hf.isMaximalMonotone_subdifferential hflsc hfp).chambollePock_exists_tendsto_toWeakSpace
      ((convexFun_fenchelConjugate g).isMaximalMonotone_subdifferential
        (lowerSemicontinuous_fenchelConjugate g) hg'p) L hτ hσ hτσ hx hy hxs
      hys.hasSubgradientAt_fenchelConjugate
  have h2' : HasSubgradientAt g ys' (L xs') :=
    (hg.hasSubgradientAt_fenchelConjugate_iff hglsc hgp.ne_bot).1 h2
  obtain ⟨hmin, hmax, heq⟩ := isMinOn_add_comp_and_isMaxOn_of_hasSubgradientAt L h1 h2'
  exact ⟨xs', ys', h1, h2', hmin, hmax, heq, hxw, hyw⟩

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

/-- **Convergence of the Chambolle–Pock method for monotone inclusions** in finite dimension
(from `ConvexAnalysis.IsMaximalMonotone.chambollePock_exists_tendsto_toWeakSpace`): the iterates
converge in norm to a Kuhn–Tucker point. -/
theorem IsMaximalMonotone.chambollePock_exists_tendsto {A : H → Set H} {B : K → Set K}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (L : H →L[ℝ] K) {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ * ‖L‖ ^ 2 < 1)
    (hx : ∀ k, x (k + 1) = resolventMap (fun u ↦ τ • A u) (x k - τ • (L†) (y k)))
    (hy : ∀ k, y (k + 1) =
      resolventMap (fun v ↦ σ • B v) (y k + σ • L ((2 : ℝ) • x (k + 1) - x k)))
    {xs : H} {ys : K} (hxs : -((L†) ys) ∈ A xs) (hys : L xs ∈ B ys) :
    ∃ xs ys, -((L†) ys) ∈ A xs ∧ L xs ∈ B ys ∧ Tendsto x atTop (𝓝 xs) ∧
      Tendsto y atTop (𝓝 ys) := by
  obtain ⟨xs', ys', h1, h2, h3, h4⟩ :=
    hA.chambollePock_exists_tendsto_toWeakSpace hB L hτ hσ hτσ hx hy hxs hys
  exact ⟨xs', ys', h1, h2, tendsto_of_tendsto_toWeakSpace h3, tendsto_of_tendsto_toWeakSpace h4⟩

/-- **Convergence of the Chambolle–Pock method** in finite dimension [Chambolle–Pock, Theorem
1][ChambollePock2011]: the iterates converge in norm to a Kuhn–Tucker point `(x⋆, y⋆)`; `x⋆`
minimizes `f + g ∘ L`, `y⋆` maximizes the dual function, and the optimal values agree. -/
theorem chambollePock_exists_tendsto (hf : ConvexFun f) (hflsc : LowerSemicontinuous f)
    (hfp : IsProper f) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (L : H →L[ℝ] K) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ * ‖L‖ ^ 2 < 1)
    (hx : ∀ k, x (k + 1) = prox (fun u ↦ (τ : EReal) * f u) (x k - τ • (L†) (y k)))
    (hy : ∀ k, y (k + 1) = prox (fun v ↦ (σ : EReal) * fenchelConjugate g v)
      (y k + σ • L ((2 : ℝ) • x (k + 1) - x k)))
    {xs : H} {ys : K} (hxs : HasSubgradientAt f (-((L†) ys)) xs)
    (hys : HasSubgradientAt g ys (L xs)) :
    ∃ xs ys, HasSubgradientAt f (-((L†) ys)) xs ∧ HasSubgradientAt g ys (L xs) ∧
      IsMinOn (fun u ↦ f u + g (L u)) univ xs ∧
      IsMaxOn (fun v ↦ -fenchelConjugate f (-((L†) v)) - fenchelConjugate g v) univ ys ∧
      -fenchelConjugate f (-((L†) ys)) - fenchelConjugate g ys = f xs + g (L xs) ∧
      Tendsto x atTop (𝓝 xs) ∧ Tendsto y atTop (𝓝 ys) := by
  obtain ⟨xs', ys', h1, h2, h3, h4, h5, h6, h7⟩ := chambollePock_exists_tendsto_toWeakSpace hf
    hflsc hfp hg hglsc hgp L hτ hσ hτσ hx hy hxs hys
  exact ⟨xs', ys', h1, h2, h3, h4, h5, tendsto_of_tendsto_toWeakSpace h6,
    tendsto_of_tendsto_toWeakSpace h7⟩

end ChambollePockMin

end ConvexAnalysis
