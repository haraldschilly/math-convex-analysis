/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Fejer
public import ConvexAnalysis.IterateConvergence
public import ConvexAnalysis.MonotoneOperator
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The Fitzpatrick function and Minty's theorem

Minty's theorem [BC, Theorem 21.1][BC]: a monotone operator `T : H → Set H` on a real Hilbert space
is maximal monotone iff `id + T` is surjective. The proof goes through the Fitzpatrick function of
`T`. As consequences, the resolvent of a maximal monotone operator is a firmly nonexpansive map
defined on the whole space, and the proximal point algorithm converges weakly to a zero of `T`.

## Main definitions

* `ConvexAnalysis.fitzpatrick T`: the **Fitzpatrick function** of `T : H → Set H`,
  `F_T (x, u) = ⨆ (y, v) ∈ gra T, ⟪x, v⟫ + ⟪y, u⟫ - ⟪y, v⟫`, on the Hilbert product
  `WithLp 2 (H × H)`.

The resolvent as a function, `ConvexAnalysis.resolventMap T`, is defined in
`ConvexAnalysis.MonotoneOperator`.

## Main statements

* `ConvexAnalysis.convexFun_fitzpatrick`, `ConvexAnalysis.lowerSemicontinuous_fitzpatrick`:
  `F_T` is convex and lower semicontinuous, for every `T`.
* `ConvexAnalysis.IsMonotoneOp.fitzpatrick_eq_inner`: `F_T (x, u) = ⟪x, u⟫` on the graph of a
  monotone `T`, and `(u, x) ∈ ∂F_T (x, u)` there
  (`ConvexAnalysis.IsMonotoneOp.hasSubgradientAt_fitzpatrick`).
* `ConvexAnalysis.IsMaximalMonotone.inner_le_fitzpatrick`: `⟪x, u⟫ ≤ F_T (x, u)` everywhere for a
  maximal monotone `T`, with equality exactly on the graph
  (`ConvexAnalysis.IsMaximalMonotone.fitzpatrick_eq_inner_iff`); `F_T` is proper
  (`ConvexAnalysis.IsMaximalMonotone.isProper_fitzpatrick`).
* `ConvexAnalysis.IsMaximalMonotone.resolvent_nonempty`: the hard direction of **Minty's theorem**
  in a real Hilbert space: if `T` is maximal monotone, then `id + T` is surjective, every `x` has a
  `p` with `x - p ∈ T p`. Completeness of `H` is necessary (see the docstring). With the easy
  direction, a monotone `T` is maximal monotone iff `ran (id + T) = H`
  (`ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty`,
  `ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_iff_iUnion_vadd_eq_univ`), and, for any fixed
  `γ > 0`, iff `ran (id + γ T) = H`
  (`ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_const_smul_nonempty`; `γ T`
  is maximal monotone iff `T` is, `ConvexAnalysis.isMaximalMonotone_const_smul_iff` in
  `ConvexAnalysis.MonotoneOperator`).
* `ConvexAnalysis.IsMaximalMonotone.resolvent_eq_singleton`: the resolvent of a maximal monotone `T`
  is single valued and defined everywhere, `J_T x = {resolventMap T x}`. The map `resolventMap T` is
  firmly nonexpansive
  (`ConvexAnalysis.IsMaximalMonotone.norm_resolventMap_sub_resolventMap_sq_le_inner`,
  `ConvexAnalysis.IsMaximalMonotone.isFirmlyNonexpansive_resolventMap`), hence `1`-Lipschitz and
  continuous, and the reflected resolvent `2 J_T - id` is nonexpansive
  (`ConvexAnalysis.IsMaximalMonotone.lipschitzWith_two_smul_resolventMap_sub`); its fixed points are
  the zeros of `T` (also for `γ T`,
  `ConvexAnalysis.IsMaximalMonotone.mem_fixedPoints_resolventMap_const_smul_iff`); the resolvent of
  the inverse is `J_{T⁻¹} = id - J_T` (`ConvexAnalysis.IsMaximalMonotone.resolventMap_inv`); for
  `T = ∂f` it is `prox f` (`ConvexAnalysis.ConvexFun.resolventMap_subdifferential`, in
  `ConvexAnalysis.MonotoneOperator`). The fixed points of the forward–backward map
  `x ↦ J_{γ T} (x - γ B x)` are the zeros of `T + B`
  (`ConvexAnalysis.IsMaximalMonotone.resolventMap_const_smul_sub_smul_eq_self_iff`).
* `ConvexAnalysis.IsMaximalMonotone.prox_fitzpatrick`: the proximal point of `F_T` at `(x, x)` is
  `(J_T x, x - J_T x)`.
* `ConvexAnalysis.IsMaximalMonotone.proximalPoint_exists_tendsto_toWeakSpace`: the **proximal
  point algorithm** with a constant step `γ > 0`, `x (k + 1) = J_{γ T} (x k)`, converges weakly
  to a zero of `T` if there is one; in norm in finite dimension
  (`ConvexAnalysis.IsMaximalMonotone.proximalPoint_exists_tendsto`). Variable steps are not covered.
* `ConvexAnalysis.IsMaximalMonotone.preconditionedProximalPoint_exists_tendsto_toWeakSpace`: the
  **preconditioned proximal point method** `-P (z (k + 1) - z k) ∈ T (z (k + 1))`, for a bounded
  self-adjoint `P` with `c ‖u‖² ≤ ⟪P u, u⟫`, `c > 0`, converges weakly to a zero of `T` (Opial's
  lemma in the metric `⟪P ·, ·⟫`,
  `ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner_map`).

## Implementation notes

The multiple `γ T` of an operator is written `fun y ↦ γ • T y` throughout, also in
`ConvexAnalysis.MonotoneOperator`. The pointwise form `γ • T` is definitionally equal, but `rw`
with the lemmas of the library fails on it; state results with the lambda form.

The Fitzpatrick function lives on `WithLp 2 (H × H)`, the product with the Hilbert norm
`‖(x, u)‖² = ‖x‖² + ‖u‖²` and the inner product `⟪x, y⟫ + ⟪u, v⟫`, so that the results on proximal
points and conjugates in this library apply to it; Mathlib's `H × H` carries the sup norm.

The proof of Minty's theorem uses the Fitzpatrick function, as Simons and Zălinescu do; they apply
Fenchel duality to `F_T + ‖·‖² / 2`. Here the existence of proximal points (`Prox.lean`) replaces
the duality step, which makes the proof a short computation. Let `F = F_T`, `w = (x, x)` and
`(a, b) = prox F w`, so `w - (a, b) ∈ ∂F (a, b)`. On the graph `F (y, v) = ⟪y, v⟫`, and
`F (a, b) ≥ ⟪a, b⟫` by maximality, so the subgradient inequality at the points of the graph gives
`⟪y - (x - b), v - (x - a)⟫ ≥ ‖a + b - x‖²` for every `v ∈ T y`. Hence `x - a ∈ T (x - b)` by
maximality, and the inequality at this point gives `a + b = x`, so `x - a ∈ T a`. Completeness of
`H` enters only through the existence of proximal points on `WithLp 2 (H × H)`, and it is needed
(see `ConvexAnalysis.IsMaximalMonotone.resolvent_nonempty`).

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Chapters 20, 21 and 23.
* [S. Fitzpatrick, *Representing monotone operators by convex functions*][Fitzpatrick1988],
  Workshop/Miniconference on Functional Analysis and Optimization (Canberra, 1988), Proc. Centre
  Math. Anal. Austral. Nat. Univ. 20 (1988), 59–65.
* [S. Simons, C. Zălinescu, *A new proof for Rockafellar's characterization of maximal monotone
  operators*][SimonsZalinescu2004], Proc. Amer. Math. Soc. 132 (2004), 2969–2972.
* [G. J. Minty, *Monotone (nonlinear) operators in Hilbert space*][Minty1962], Duke Math. J. 29
  (1962), 341–346.
* [R. T. Rockafellar, *Monotone operators and the proximal point algorithm*][Rockafellar1976], SIAM
  J. Control Optim. 14 (1976), 877–898.

## Tags

monotone operator, maximal monotone operator, Minty's theorem, Fitzpatrick function, resolvent,
firmly nonexpansive map, proximal point algorithm
-/

@[expose] public section

open Set Filter Topology WithLp Bornology
open scoped InnerProductSpace Pointwise

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → Set H}
  {z : WithLp 2 (H × H)} {x p : H}

section Fitzpatrick

/-- The **Fitzpatrick function** of `T : H → Set H` [BC, Definition 20.51][BC] (there for monotone
`T`), `F_T (x, u) = ⨆ (y, v) ∈ gra T, ⟪x, v⟫ + ⟪y, u⟫ - ⟪y, v⟫`. It lives on the Hilbert product
`WithLp 2 (H × H)`, so that its proximal points and conjugate are defined. -/
noncomputable def fitzpatrick (T : H → Set H) (z : WithLp 2 (H × H)) : EReal :=
  ⨆ (y) (v) (_ : v ∈ T y), ((⟪z.fst, v⟫_ℝ + ⟪y, z.snd⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) : EReal)

/-- Each term of the Fitzpatrick function is the linear function `⟪(v, y), ·⟫` minus a
constant. -/
private theorem fitzpatrick_term_eq (y v : H) :
    (fun z : WithLp 2 (H × H) ↦ ((⟪z.fst, v⟫_ℝ + ⟪y, z.snd⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) : EReal)) =
      fun z ↦ ((⟪toLp 2 (v, y), z⟫_ℝ : ℝ) : EReal) - ((⟪y, v⟫_ℝ : ℝ) : EReal) := by
  ext z
  rw [← EReal.coe_sub, prod_inner_apply, real_inner_comm v]
  rfl

/-- The Fitzpatrick function of any operator is convex [BC, Proposition 20.56][BC]. -/
theorem convexFun_fitzpatrick (T : H → Set H) : ConvexFun (fitzpatrick T) :=
  ConvexFun.iSup fun y ↦ ConvexFun.iSup fun v ↦ ConvexFun.iSup fun _ ↦ by
    rw [fitzpatrick_term_eq]
    exact convexFun_inner_sub _ _

/-- The Fitzpatrick function of any operator is lower semicontinuous [BC, Proposition 20.56][BC]. -/
theorem lowerSemicontinuous_fitzpatrick (T : H → Set H) :
    LowerSemicontinuous (fitzpatrick T) :=
  lowerSemicontinuous_iSup fun y ↦ lowerSemicontinuous_iSup fun v ↦
    lowerSemicontinuous_iSup fun _ ↦ by
      rw [fitzpatrick_term_eq]
      exact (continuous_inner_sub _ _).lowerSemicontinuous

/-- `F_T (x, u) ≤ ⟪x, u⟫` iff `(x, u)` is monotonically related to the graph of `T`. -/
theorem fitzpatrick_le_inner_iff_forall :
    fitzpatrick T z ≤ ((⟪z.fst, z.snd⟫_ℝ : ℝ) : EReal) ↔
      ∀ y v, v ∈ T y → 0 ≤ ⟪z.fst - y, z.snd - v⟫_ℝ := by
  simp only [fitzpatrick, iSup_le_iff, EReal.coe_le_coe_iff]
  refine forall₃_congr fun y v _ ↦ ?_
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- `⟪x, u⟫ ≤ F_T (x, u)` on the graph of any `T`. -/
theorem inner_le_fitzpatrick_of_mem (hz : z.snd ∈ T z.fst) :
    ((⟪z.fst, z.snd⟫_ℝ : ℝ) : EReal) ≤ fitzpatrick T z := by
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le z.fst z.snd (le_iSup_of_le hz le_rfl))
  congr 1
  ring

/-- On the graph of a monotone operator, `F_T (x, u) = ⟪x, u⟫` [BC, Proposition 20.56][BC]. -/
theorem IsMonotoneOp.fitzpatrick_eq_inner (hT : IsMonotoneOp T) (hz : z.snd ∈ T z.fst) :
    fitzpatrick T z = ((⟪z.fst, z.snd⟫_ℝ : ℝ) : EReal) :=
  le_antisymm (fitzpatrick_le_inner_iff_forall.2 fun _ _ hv ↦ hT hz hv)
    (inner_le_fitzpatrick_of_mem hz)

/-- On the graph of a monotone operator, `(u, x)` is a subgradient of `F_T` at `(x, u)`. -/
theorem IsMonotoneOp.hasSubgradientAt_fitzpatrick (hT : IsMonotoneOp T) (hz : z.snd ∈ T z.fst) :
    HasSubgradientAt (fitzpatrick T) (toLp 2 (z.snd, z.fst)) z := by
  rw [hasSubgradientAt_iff_of_eq_coe (hT.fitzpatrick_eq_inner hz)]
  intro w
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le z.fst z.snd (le_iSup_of_le hz le_rfl))
  congr 1
  simp only [prod_inner_apply, ofLp_fst, ofLp_snd, inner_sub_left]
  rw [real_inner_comm z.snd w.fst, real_inner_comm z.fst w.snd, real_inner_comm z.snd z.fst]
  ring

/-- A maximal monotone operator has a nonempty graph. -/
theorem IsMaximalMonotone.exists_mem (hT : IsMaximalMonotone T) : ∃ x u, u ∈ T x := by
  by_contra h
  push Not at h
  exact h 0 0 (hT.2 0 0 fun y v hv ↦ absurd hv (h y v))

/-- For a maximal monotone `T`, `F_T (x, u) ≤ ⟪x, u⟫` iff `u ∈ T x`. -/
theorem IsMaximalMonotone.fitzpatrick_le_inner_iff (hT : IsMaximalMonotone T) :
    fitzpatrick T z ≤ ((⟪z.fst, z.snd⟫_ℝ : ℝ) : EReal) ↔ z.snd ∈ T z.fst :=
  ⟨fun h ↦ hT.2 _ _ (fitzpatrick_le_inner_iff_forall.1 h),
    fun h ↦ (hT.1.fitzpatrick_eq_inner h).le⟩

/-- The Fitzpatrick function of a maximal monotone operator lies above the duality pairing,
`⟪x, u⟫ ≤ F_T (x, u)` for all `x`, `u` [BC, Proposition 20.58][BC]. -/
theorem IsMaximalMonotone.inner_le_fitzpatrick (hT : IsMaximalMonotone T)
    (z : WithLp 2 (H × H)) : ((⟪z.fst, z.snd⟫_ℝ : ℝ) : EReal) ≤ fitzpatrick T z := by
  by_contra h
  rw [not_le] at h
  exact h.not_ge (inner_le_fitzpatrick_of_mem (hT.fitzpatrick_le_inner_iff.1 h.le))

/-- For a maximal monotone `T`, `F_T (x, u) = ⟪x, u⟫` iff `u ∈ T x` [BC, Proposition 20.58][BC]. -/
theorem IsMaximalMonotone.fitzpatrick_eq_inner_iff (hT : IsMaximalMonotone T) :
    fitzpatrick T z = ((⟪z.fst, z.snd⟫_ℝ : ℝ) : EReal) ↔ z.snd ∈ T z.fst :=
  ⟨fun h ↦ hT.fitzpatrick_le_inner_iff.1 h.le, hT.1.fitzpatrick_eq_inner⟩

/-- The Fitzpatrick function of a monotone operator with a nonempty graph is proper. -/
theorem IsMonotoneOp.isProper_fitzpatrick (hT : IsMonotoneOp T) (hne : ∃ x u, u ∈ T x) :
    IsProper (fitzpatrick T) := by
  obtain ⟨x, u, hu⟩ := hne
  refine ⟨fun z ↦ (EReal.bot_lt_coe _).trans_le
    (le_iSup₂_of_le x u (le_iSup_of_le hu le_rfl)), toLp 2 (x, u), ?_⟩
  rw [mem_effectiveDomain, hT.fitzpatrick_eq_inner (z := toLp 2 (x, u)) hu]
  exact EReal.coe_lt_top _

/-- The Fitzpatrick function of a maximal monotone operator is proper
[BC, Proposition 20.56][BC]. -/
theorem IsMaximalMonotone.isProper_fitzpatrick (hT : IsMaximalMonotone T) :
    IsProper (fitzpatrick T) :=
  hT.1.isProper_fitzpatrick hT.exists_mem

/-- The key step of Minty's theorem: if `(x, x) - (a, b) ∈ ∂F_T (a, b)` for a maximal monotone
`T`, then `(a, b)` lies on the graph of `T` and `a + b = x`. -/
private theorem IsMaximalMonotone.mem_of_hasSubgradientAt_fitzpatrick (hT : IsMaximalMonotone T)
    {a b : H}
    (h : HasSubgradientAt (fitzpatrick T) (toLp 2 (x, x) - toLp 2 (a, b)) (toLp 2 (a, b))) :
    b ∈ T a ∧ a + b = x := by
  obtain ⟨r, hr⟩ := h.exists_coe
  have hr' : ⟪a, b⟫_ℝ ≤ r := by
    have := hT.inner_le_fitzpatrick (toLp 2 (a, b))
    rwa [hr, EReal.coe_le_coe_iff] at this
  -- the subgradient inequality at the points of the graph
  have key : ∀ y v, v ∈ T y → ⟪a + b - x, a + b - x⟫_ℝ ≤ ⟪y - (x - b), v - (x - a)⟫_ℝ := by
    intro y v hv
    have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 h (toLp 2 (y, v))
    rw [hT.1.fitzpatrick_eq_inner (z := toLp 2 (y, v)) hv, EReal.coe_le_coe_iff] at h1
    simp only [prod_inner_apply, ofLp_fst, ofLp_snd, sub_fst, sub_snd, toLp_fst, toLp_snd] at h1
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right] at h1 ⊢
    simp only [real_inner_comm] at h1 hr' ⊢
    linarith
  have hmem : x - a ∈ T (x - b) := hT.2 _ _ fun y v hv ↦ by
    rw [← inner_neg_neg, neg_sub, neg_sub]
    exact real_inner_self_nonneg.trans (key y v hv)
  have hab : a + b - x = 0 := by
    have := key _ _ hmem
    rw [sub_self, inner_zero_left] at this
    exact real_inner_self_nonpos.1 this
  have hsum : a + b = x := sub_eq_zero.1 hab
  rw [← hsum, add_sub_cancel_left, add_sub_cancel_right] at hmem
  exact ⟨hmem, hsum⟩

end Fitzpatrick

section Minty

variable [CompleteSpace H]

/-- **Minty's theorem**, the hard direction [BC, Theorem 21.1][BC]: if `T` is maximal monotone on a
real Hilbert space, then `id + T` is surjective: every `x` has a `p` with `x - p ∈ T p`. The point
`p` is the first component of the proximal point of the Fitzpatrick function at `(x, x)`
(`IsMaximalMonotone.prox_fitzpatrick`).

Completeness of `H` is necessary. In the space `c₀₀` of finitely supported real sequences with
the `ℓ²` inner product, let `S` be the right shift, `S*` its adjoint (the left shift) and
`T x = {2 x + S x + S* x}`. Since `⟪S x, x⟫ ≥ -‖x‖²`, `T` is monotone, and as a continuous
single-valued operator it is maximal monotone (`IsMonotoneOp.isMaximalMonotone_of_continuous`).
But the first unit vector `e₁` is not in the range of `id + T`: if `3 x + S x + S* x = e₁` and
`N` is the last index with `x_N ≠ 0`, then coordinate `N + 1` of the left side is `x_N ≠ 0`. -/
theorem IsMaximalMonotone.resolvent_nonempty (hT : IsMaximalMonotone T) (x : H) :
    (ConvexAnalysis.resolvent T x).Nonempty := by
  set z := prox (fitzpatrick T) (toLp 2 (x, x))
  have h : HasSubgradientAt (fitzpatrick T) (toLp 2 (x, x) - toLp 2 (z.fst, z.snd))
      (toLp 2 (z.fst, z.snd)) :=
    (convexFun_fitzpatrick T).hasSubgradientAt_prox (lowerSemicontinuous_fitzpatrick T)
      hT.isProper_fitzpatrick (toLp 2 (x, x))
  obtain ⟨hmem, hsum⟩ := hT.mem_of_hasSubgradientAt_fitzpatrick h
  refine ⟨z.fst, ?_⟩
  rw [mem_resolvent, ← hsum, add_sub_cancel_left]
  exact hmem

/-- **Minty's theorem** [BC, Theorem 21.1][BC]: a monotone operator on a real Hilbert space is
maximal monotone iff `id + T` is surjective. -/
theorem IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty (hT : IsMonotoneOp T) :
    IsMaximalMonotone T ↔ ∀ x, (ConvexAnalysis.resolvent T x).Nonempty :=
  ⟨IsMaximalMonotone.resolvent_nonempty, hT.isMaximalMonotone_of_surjective⟩

/-- **Minty's theorem** [BC, Theorem 21.1][BC] with the range of `id + T`: a monotone operator on a
real Hilbert space is maximal monotone iff `ran (id + T) = ⋃ p, (p + T p)` is the whole space. -/
theorem IsMonotoneOp.isMaximalMonotone_iff_iUnion_vadd_eq_univ (hT : IsMonotoneOp T) :
    IsMaximalMonotone T ↔ ⋃ p, p +ᵥ T p = univ := by
  rw [hT.isMaximalMonotone_iff_forall_resolvent_nonempty, eq_univ_iff_forall]
  refine forall_congr' fun x ↦ ?_
  simp only [mem_iUnion, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rfl

/-- **Minty's theorem** [BC, Theorem 21.1][BC] for `γ T` (with [BC, Proposition 20.22][BC]): for
`γ > 0`, a monotone operator on a real Hilbert space is maximal monotone iff `id + γ T` is
surjective. -/
theorem IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_const_smul_nonempty
    (hT : IsMonotoneOp T) {γ : ℝ} (hγ : 0 < γ) :
    IsMaximalMonotone T ↔ ∀ x, (ConvexAnalysis.resolvent (fun y ↦ γ • T y) x).Nonempty := by
  rw [← isMaximalMonotone_const_smul_iff hγ]
  exact (hT.const_smul hγ.le).isMaximalMonotone_iff_forall_resolvent_nonempty

/-- `x - J_T x ∈ T (J_T x)` for a maximal monotone `T`. -/
theorem IsMaximalMonotone.sub_resolventMap_mem (hT : IsMaximalMonotone T) (x : H) :
    x - resolventMap T x ∈ T (resolventMap T x) :=
  resolventMap_mem_resolvent (hT.resolvent_nonempty x)

/-- For a maximal monotone `T`, `J_T x = p ↔ x - p ∈ T p`. -/
theorem IsMaximalMonotone.resolventMap_eq_iff (hT : IsMaximalMonotone T) :
    resolventMap T x = p ↔ x - p ∈ T p :=
  ⟨fun h ↦ h ▸ hT.sub_resolventMap_mem x, hT.1.resolventMap_eq⟩

/-- The resolvent of a maximal monotone operator is single valued and defined everywhere
[BC, Corollary 23.11][BC]. -/
theorem IsMaximalMonotone.resolvent_eq_singleton (hT : IsMaximalMonotone T) (x : H) :
    ConvexAnalysis.resolvent T x = {resolventMap T x} := by
  ext p
  rw [mem_resolvent, mem_singleton_iff, eq_comm, hT.resolventMap_eq_iff]

/-- The resolvent of a maximal monotone operator is **firmly nonexpansive** on the whole space
[BC, Corollary 23.11][BC]: `‖J_T x - J_T y‖² ≤ ⟪J_T x - J_T y, x - y⟫`. -/
theorem IsMaximalMonotone.norm_resolventMap_sub_resolventMap_sq_le_inner
    (hT : IsMaximalMonotone T) (x y : H) :
    ‖resolventMap T x - resolventMap T y‖ ^ 2 ≤
      ⟪resolventMap T x - resolventMap T y, x - y⟫_ℝ :=
  hT.1.norm_sub_sq_le_inner (hT.sub_resolventMap_mem x) (hT.sub_resolventMap_mem y)

/-- The resolvent of a maximal monotone operator is firmly nonexpansive [BC, Corollary 23.11][BC],
as a map. -/
theorem IsMaximalMonotone.isFirmlyNonexpansive_resolventMap (hT : IsMaximalMonotone T) :
    IsFirmlyNonexpansive (resolventMap T) :=
  hT.norm_resolventMap_sub_resolventMap_sq_le_inner

/-- The resolvent of a maximal monotone operator is nonexpansive [BC, Corollary 23.11][BC]:
`‖J_T x - J_T y‖ ≤ ‖x - y‖`. -/
theorem IsMaximalMonotone.norm_resolventMap_sub_resolventMap_le (hT : IsMaximalMonotone T)
    (x y : H) : ‖resolventMap T x - resolventMap T y‖ ≤ ‖x - y‖ :=
  hT.1.norm_sub_le (hT.sub_resolventMap_mem x) (hT.sub_resolventMap_mem y)

/-- The resolvent of a maximal monotone operator is nonexpansive [BC, Corollary 23.11][BC]. -/
theorem IsMaximalMonotone.lipschitzWith_resolventMap (hT : IsMaximalMonotone T) :
    LipschitzWith 1 (resolventMap T) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact hT.norm_resolventMap_sub_resolventMap_le x y

/-- The resolvent of a maximal monotone operator is continuous. -/
theorem IsMaximalMonotone.continuous_resolventMap (hT : IsMaximalMonotone T) :
    Continuous (resolventMap T) :=
  hT.lipschitzWith_resolventMap.continuous

/-- The **reflected resolvent** `2 J_T - id` of a maximal monotone operator is nonexpansive
[BC, Corollary 23.11][BC]. -/
theorem IsMaximalMonotone.lipschitzWith_two_smul_resolventMap_sub (hT : IsMaximalMonotone T) :
    LipschitzWith 1 fun y ↦ (2 : ℝ) • resolventMap T y - y :=
  hT.isFirmlyNonexpansive_resolventMap.lipschitzWith_two_smul_sub

/-- The resolvent of the inverse `T⁻¹ u = {y | u ∈ T y}` of a maximal monotone `T` is
`J_{T⁻¹} = id - J_T` [BC, Proposition 23.20][BC]. -/
theorem IsMaximalMonotone.resolventMap_inv (hT : IsMaximalMonotone T) (x : H) :
    resolventMap (fun u ↦ {y | u ∈ T y}) x = x - resolventMap T x :=
  hT.1.inv.resolventMap_eq (by rw [sub_sub_cancel]; exact hT.sub_resolventMap_mem x)

/-- The fixed points of the resolvent of a maximal monotone `T` are the zeros of `T`. -/
theorem IsMaximalMonotone.resolventMap_eq_self_iff (hT : IsMaximalMonotone T) :
    resolventMap T x = x ↔ 0 ∈ T x := by
  rw [hT.resolventMap_eq_iff, sub_self]

/-- The fixed points of the **forward–backward map** `x ↦ J_{γ T} (x - γ B x)`, for a maximal
monotone `T`, any `B : H → H` and `γ > 0`, are the zeros of `T + B`: `0 ∈ T x + {B x}`. -/
theorem IsMaximalMonotone.resolventMap_const_smul_sub_smul_eq_self_iff
    (hT : IsMaximalMonotone T) {γ : ℝ} (hγ : 0 < γ) {B : H → H} :
    resolventMap (fun y ↦ γ • T y) (x - γ • B x) = x ↔ 0 ∈ T x + {B x} := by
  rw [(hT.const_smul hγ).resolventMap_eq_iff, sub_sub_cancel_left, ← smul_neg,
    smul_mem_smul_set_iff₀ hγ.ne', add_singleton, mem_image]
  simp [add_eq_zero_iff_eq_neg]

/-- The proximal point of the Fitzpatrick function of a maximal monotone `T` at `(x, x)` is the
point `(J_T x, x - J_T x)` of the graph of `T`. -/
theorem IsMaximalMonotone.prox_fitzpatrick (hT : IsMaximalMonotone T) (x : H) :
    prox (fitzpatrick T) (toLp 2 (x, x)) = toLp 2 (resolventMap T x, x - resolventMap T x) := by
  refine HasSubgradientAt.prox_eq ?_
  rw [← toLp_sub, Prod.mk_sub_mk, sub_sub_cancel]
  exact hT.1.hasSubgradientAt_fitzpatrick (z := toLp 2 (_, _)) (hT.sub_resolventMap_mem x)

end Minty

section ProximalPoint

variable {γ : ℝ} {x : ℕ → H}

/-- The fixed points of the resolvent `J_{γ T}` of a maximal monotone `T`, `γ > 0`, are the zeros
of `T`. -/
theorem IsMaximalMonotone.mem_fixedPoints_resolventMap_const_smul_iff [CompleteSpace H]
    (hT : IsMaximalMonotone T) (hγ : 0 < γ) {z : H} :
    z ∈ Function.fixedPoints (resolventMap fun y ↦ γ • T y) ↔ 0 ∈ T z := by
  rw [Function.mem_fixedPoints, Function.IsFixedPt, (hT.const_smul hγ).resolventMap_eq_self_iff,
    zero_mem_smul_set_iff hγ.ne']

/-- **Convergence of the proximal point algorithm** for a maximal monotone operator
([Rockafellar][Rockafellar1976]) [BC, Theorem 23.41][BC], with a constant step, a special case of
[BC], which allows steps `γ_n` with `∑ γ_n² = ∞`: if `T` has a zero and `γ > 0`, the iterates
`x (k + 1) = J_{γ T} (x k)` converge weakly to a zero of `T`. -/
theorem IsMaximalMonotone.proximalPoint_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hT : IsMaximalMonotone T) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = resolventMap (fun y ↦ γ • T y) (x k)) {xs : H} (hxs : 0 ∈ T xs) :
    ∃ z, 0 ∈ T z ∧ Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  obtain ⟨z, hz, h⟩ :=
    (hT.const_smul hγ).isFirmlyNonexpansive_resolventMap.picard_exists_tendsto_toWeakSpace
    ⟨xs, (hT.mem_fixedPoints_resolventMap_const_smul_iff hγ).2 hxs⟩ hx
  exact ⟨z, (hT.mem_fixedPoints_resolventMap_const_smul_iff hγ).1 hz, h⟩

/-- **Convergence of the proximal point algorithm** in finite dimension (from
[BC, Theorem 23.41][BC]), with a constant step `γ > 0`: the iterates `x (k + 1) = J_{γ T} (x k)`
converge in norm to a zero of `T`. -/
theorem IsMaximalMonotone.proximalPoint_exists_tendsto [FiniteDimensional ℝ H]
    (hT : IsMaximalMonotone T) (hγ : 0 < γ)
    (hx : ∀ k, x (k + 1) = resolventMap (fun y ↦ γ • T y) (x k)) {xs : H} (hxs : 0 ∈ T xs) :
    ∃ z, 0 ∈ T z ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz, h⟩ := (hT.const_smul hγ).isFirmlyNonexpansive_resolventMap.picard_exists_tendsto
    ⟨xs, (hT.mem_fixedPoints_resolventMap_const_smul_iff hγ).2 hxs⟩ hx
  exact ⟨z, (hT.mem_fixedPoints_resolventMap_const_smul_iff hγ).1 hz, h⟩

end ProximalPoint

section Preconditioned

/-- The expansion `⟪P (u - v), u - v⟫ = ⟪P u, u⟫ - 2 ⟪u, P v⟫ + ⟪P v, v⟫` for a self-adjoint
`P`. -/
private theorem inner_map_sub_sub {P : H →L[ℝ] H} (hPs : (P : H →ₗ[ℝ] H).IsSymmetric)
    (u v : H) : ⟪P (u - v), u - v⟫_ℝ = ⟪P u, u⟫_ℝ - 2 * ⟪u, P v⟫_ℝ + ⟪P v, v⟫_ℝ := by
  have h1 := hPs.apply_clm u v
  have h2 : ⟪P v, u⟫_ℝ = ⟪u, P v⟫_ℝ := real_inner_comm _ _
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- The **Fejér inequality of the preconditioned proximal point method**: if
`-P (z (k + 1) - z k) ∈ T (z (k + 1))` for a monotone `T` and a self-adjoint `P`, and `0 ∈ T s`,
then `‖z (k + 1) - s‖²_P + ‖z (k + 1) - z k‖²_P ≤ ‖z k - s‖²_P`, with `‖u‖²_P = ⟪P u, u⟫`. -/
theorem IsMonotoneOp.preconditionedProximalPoint_inner_le (hT : IsMonotoneOp T)
    {P : H →L[ℝ] H} (hPs : (P : H →ₗ[ℝ] H).IsSymmetric) {z : ℕ → H}
    (hz : ∀ k, -P (z (k + 1) - z k) ∈ T (z (k + 1))) {s : H} (hs : 0 ∈ T s) (k : ℕ) :
    ⟪P (z (k + 1) - s), z (k + 1) - s⟫_ℝ + ⟪P (z (k + 1) - z k), z (k + 1) - z k⟫_ℝ ≤
      ⟪P (z k - s), z k - s⟫_ℝ := by
  have hmono := hT (hz k) hs
  rw [sub_zero, inner_neg_right] at hmono
  have e : z k - s = (z (k + 1) - s) - (z (k + 1) - z k) := by abel
  rw [e, inner_map_sub_sub hPs (z (k + 1) - s) (z (k + 1) - z k)]
  linarith

/-- The steps of the **preconditioned proximal point method** tend to `0`: if
`-P (z (k + 1) - z k) ∈ T (z (k + 1))` for a monotone `T` with a zero and a self-adjoint `P` with
`c ‖u‖² ≤ ⟪P u, u⟫`, `c > 0`, then `z (k + 1) - z k → 0`. -/
theorem IsMonotoneOp.preconditionedProximalPoint_tendsto_sub (hT : IsMonotoneOp T)
    {P : H →L[ℝ] H} (hPs : (P : H →ₗ[ℝ] H).IsSymmetric) {c : ℝ} (hc : 0 < c)
    (hPc : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪P u, u⟫_ℝ) {z : ℕ → H}
    (hz : ∀ k, -P (z (k + 1) - z k) ∈ T (z (k + 1))) {s : H} (hs : 0 ∈ T s) :
    Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) := by
  have hQ : ∀ u, 0 ≤ ⟪P u, u⟫_ℝ := fun u ↦ (by positivity : 0 ≤ c * ‖u‖ ^ 2).trans (hPc u)
  have hsum : Summable fun k ↦ ⟪P (z (k + 1) - z k), z (k + 1) - z k⟫_ℝ :=
    summable_of_mul_le_sub one_pos (fun k ↦ hQ _) (fun k ↦ hQ (z k - s)) fun k ↦ by
      have := hT.preconditionedProximalPoint_inner_le hPs hz hs k
      linarith
  refine tendsto_zero_of_tendsto_norm_sq ?_
  have h := hsum.tendsto_atTop_zero.div_const c
  rw [zero_div] at h
  refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) h
  rw [le_div_iff₀ hc, mul_comm]
  exact hPc _

/-- **Convergence of the preconditioned proximal point method**, the proximal point algorithm in
the metric `⟪P ·, ·⟫` (for `P = γ⁻¹ id` it is
`ConvexAnalysis.IsMaximalMonotone.proximalPoint_exists_tendsto_toWeakSpace`): for a maximal
monotone `T` with a zero and a bounded
self-adjoint `P` with `c ‖u‖² ≤ ⟪P u, u⟫`, `c > 0`, every sequence with
`-P (z (k + 1) - z k) ∈ T (z (k + 1))`, that is `z (k + 1) = (P + T)⁻¹ (P z k)`, converges weakly to
a zero of `T`. The proof is Fejér monotonicity in the norm `⟪P ·, ·⟫^(1/2)` and Opial's lemma in
that norm (`ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner_map`); the weak
cluster points are zeros by the weak–strong closedness of the graph of `T`. -/
theorem IsMaximalMonotone.preconditionedProximalPoint_exists_tendsto_toWeakSpace [CompleteSpace H]
    (hT : IsMaximalMonotone T) {P : H →L[ℝ] H} (hPs : (P : H →ₗ[ℝ] H).IsSymmetric) {c : ℝ}
    (hc : 0 < c) (hPc : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪P u, u⟫_ℝ) {z : ℕ → H}
    (hz : ∀ k, -P (z (k + 1) - z k) ∈ T (z (k + 1))) {s : H} (hs : 0 ∈ T s) :
    ∃ s', 0 ∈ T s' ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H s')) := by
  set Q : H → ℝ := fun u ↦ ⟪P u, u⟫_ℝ with hQdef
  have hQ : ∀ u, 0 ≤ Q u := fun u ↦ (by positivity : 0 ≤ c * ‖u‖ ^ 2).trans (hPc u)
  have hfej : ∀ s, 0 ∈ T s → ∀ k, Q (z (k + 1) - s) + Q (z (k + 1) - z k) ≤ Q (z k - s) :=
    fun s hs ↦ hT.1.preconditionedProximalPoint_inner_le hPs hz hs
  -- `Q (z k - s)` is antitone and converges for every zero `s`
  have hanti : ∀ s, 0 ∈ T s → Antitone fun k ↦ Q (z k - s) := fun s hs ↦
    antitone_nat_of_succ_le fun k ↦ by
      have := hfej s hs k
      have := hQ (z (k + 1) - z k)
      linarith
  have hconvQ : ∀ s, 0 ∈ T s → ∃ a, Tendsto (fun k ↦ Q (z k - s)) atTop (𝓝 a) := fun s hs ↦
    ⟨_, tendsto_atTop_ciInf (hanti s hs) ⟨0, by rintro _ ⟨k, rfl⟩; exact hQ _⟩⟩
  have hstep := hT.1.preconditionedProximalPoint_tendsto_sub hPs hc hPc hz hs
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
  refine exists_mem_tendsto_toWeakSpace_of_tendsto_inner_map (C := {s | 0 ∈ T s}) P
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
    have hw' : Tendsto (fun k ↦ toWeakSpace ℝ H (z (φ k + 1))) atTop (𝓝 (toWeakSpace ℝ H w)) := by
      have h := hw.add (tendsto_toWeakSpace_of_tendsto (hstep.comp hφ.tendsto_atTop))
      rw [map_zero, add_zero] at h
      exact h.congr fun k ↦ by simp
    have hP0 : Tendsto (fun k ↦ -P (z (φ k + 1) - z (φ k))) atTop (𝓝 0) := by
      have h := ((P.continuous.tendsto 0).comp (hstep.comp hφ.tendsto_atTop)).neg
      rw [map_zero, neg_zero] at h
      exact h
    exact hT.mem_of_tendsto_toWeakSpace hw' hP0 fun k ↦ hz (φ k)

end Preconditioned

end ConvexAnalysis
