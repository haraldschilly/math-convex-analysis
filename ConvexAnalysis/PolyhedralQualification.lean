/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.ConjugateCalculus
public import ConvexAnalysis.FiniteSum
public import ConvexAnalysis.PolyhedralFunction
public import ConvexAnalysis.PolyhedralSeparation

/-!
# Exact calculus with polyhedral terms

Fenchel–Rockafellar duality with dual attainment, conjugates, and the sum and chain rules for
`f + g ∘ A` without interior points and without lower semicontinuity, under three qualifications:

* (a) `g` is polyhedral, and `dom g` contains a relative interior point of `A (dom f)`;
* (b) `f` and `g` are polyhedral, and `dom g` meets `A (dom f)`;
* (c) `f` and `g` are convex, `K` has finite dimension, and the relative interiors of `dom g` and
  `A (dom f)` meet.

In (a) and (b), `f : H → EReal` and `g : K → EReal` live on arbitrary real Hilbert spaces. The names
end in `_of_isPolyhedralFun`, `_of_isPolyhedralFun_of_isPolyhedralFun` and `_of_intrinsicInterior`.
Optimality conditions under affine constraints and normal cones are in
`ConvexAnalysis.PolyhedralOptimality`.

## Main statements

* `ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior`: **Lagrange
  multipliers for affine constraints**: if a convex `F : E → [-∞, ∞]` on a real vector space is
  bounded below by `p` under finitely many constraints `ℓ k x ≤ β k`, and some relative interior
  point of `dom F` is feasible, then `p ≤ F x + ∑ λ k (ℓ k x - β k)` for some `λ ≥ 0` and all `x`.
  Variants: constraints on `M x` for a linear map `M`
  (`ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior_image`), linear
  equations (`ConvexAnalysis.exists_linearMap_of_le_of_mem_algebraicRelativeInterior_image`), and
  polyhedral `F` with any feasible point of `dom F`
  (`ConvexAnalysis.IsPolyhedralFun.exists_lagrangeMultipliers_of_le`).
* **Strong Fenchel–Rockafellar duality** `-f* (A† w) - g* (-w) = inf_x f x + g (A x)` for some `w`:
  `ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun` and the two
  other forms ([BC, Fact 15.25][BC] and [R, Corollary 31.2.1][R]).
* **Conjugates with attainment**: `f + g ∘ A`
  (`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun`), `g ∘ A`
  (`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_isPolyhedralFun`), `(f + g)* = f* □ g*`
  (`ConvexAnalysis.fenchelConjugate_add_eq_infimalConvolution_of_isPolyhedralFun`), with their other
  forms.
* **Sum and chain rules**: `∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))`
  (`ConvexAnalysis.subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun`), `∂(g ∘ A)`
  (`ConvexAnalysis.subdifferential_comp_continuousLinearMap_of_isPolyhedralFun`),
  `∂(f + g) x = ∂f x + ∂g x` (`ConvexAnalysis.subdifferential_add_of_isPolyhedralFun`,
  `ConvexAnalysis.subdifferential_add_of_intrinsicInterior`), with their other forms, and the
  optimality condition `ConvexAnalysis.isMinOn_add_comp_iff_of_isPolyhedralFun`.
* **Finite sums** in finite dimension, polyhedral and other terms mixed:
  `ConvexAnalysis.exists_fenchelConjugate_sum_eq_sum` [R, Theorem 20.1][R] and
  `ConvexAnalysis.subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior`
  [R, Theorem 23.8][R].
* `ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_mem_intrinsicInterior`: a convex function
  has subgradients on the relative interior of its domain, where it is finite; and
  `ConvexAnalysis.ConvexFun.eq_bot_of_mem_algebraicRelativeInterior`: a convex function with the
  value `⊥` is `⊥` on the relative interior of its domain.

## Implementation notes

All results rest on the multiplier theorem. It separates the polyhedron
`{(y, s) | ∀ k, y k ≤ β k, s ≤ p}` from the set of all `(y, s)` with `y k = ℓ k x`, `F x ≤ s`, by
`ConvexAnalysis.Convex.exists_nonneg_sum_mul_le_of_forall_exists_lt`; this takes place in the space
of the constraint values, so the space of `x` may have any dimension. The qualification makes the
multiplier of the last inequality positive. For (a), the theorem is applied to `f x + s` under the
inequalities of the epigraph of `g` at `(A x, s)`; the multipliers combine the affine pieces of `g`
to an affine minorant. For (b), the same problem is polyhedral, and
`ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_linear` gives the multipliers. For (c), it is
applied to `f x + g z` under the equation `A x = z`. So each qualification needs one theorem of its
own, an affine sandwich (`ConvexAnalysis.exists_affine_sandwich_of_isPolyhedralFun` and its two
companions). The steps from there to duality, conjugates and subdifferentials are shared with the
continuity form and the `sri` form
(`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich`,
`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_exists_dual`,
`ConvexAnalysis.subdifferential_add_comp_eq_of_forall_exists_add`).

The relative interior in (a) is `ConvexAnalysis.algebraicRelativeInterior`, the notion of
[BC, Definition 6.9][BC], which needs no topology; it contains `intrinsicInterior ℝ` and equals it
in finite dimension. Values `⊥` are allowed. If the primal value is `⊥`, weak duality gives the
claims; otherwise `f > ⊥`, and in (c) also `g > ⊥`, by [R, Theorem 7.2][R].

[BC] states Fact 15.25 without proof, with references to [R], for lower semicontinuous functions; it
assumes that `K` has finite dimension, in part (ii) also `H`. None of this is needed. Rockafellar's
proof of [R, Theorem 20.1][R] treats the affine hull of the domain of the nonpolyhedral part; the
proof here differs. [R, Theorem 31.1][R] has, for polyhedral `g`, also a dual condition that gives
primal attainment, with the remark that its closedness assumption is superfluous. That holds for the
polyhedral function, which is closed anyway, but not for the other one: for `f 0 = 1`, `f x = 0` for
`x₁ > 0` and `⊤` else, and `g` the indicator function of `{x₁ = 0}`, the primal value is `1` and the
dual value `0`. This part of the theorem is not treated here.

Mathlib (master, 2026-12-27) has no conjugates or subdifferentials of extended-valued functions. The
open pull request #47864 proposes the Fenchel–Moreau theorem and subdifferentials, without
qualification conditions. ReasBook has [R, Theorems 20.1, 31.1][R] with their polyhedral cases for
proper functions on `Fin n → ℝ`, and TauCeti duality and sum rules with relative interiors, without
a polyhedral case. No code is taken from them.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 7.2, 16.3,
  16.4, 20.1, 23.4, 23.8, 23.9, 31.1 and Corollaries 28.2.2, 31.2.1.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Definition 6.9, Proposition 15.24, Fact 15.25,
  Theorems 15.27, 16.47 and 27.2, Corollaries 15.28, 16.48, 16.50 and 16.53.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorem 3.18.

## Tags

polyhedral function, Fenchel–Rockafellar duality, qualification condition, relative interior, sum
rule, chain rule, conjugate of a sum, infimal convolution, Lagrange multiplier, affine constraints
-/

public section

open Set Filter Topology
open scoped InnerProductSpace InnerProduct Pointwise

namespace ConvexAnalysis

/-! ### Lagrange multipliers for affine constraints -/

section Multipliers

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
  {F : E → EReal} {κ : Type*} [Fintype κ]

/-- If `p ≤ s + q` for all real `s ≥ a`, then `p ≤ a + q` in `EReal`. -/
private theorem coe_le_add_coe_of_forall {a : EReal} {p q : ℝ}
    (h : ∀ s : ℝ, a ≤ s → p ≤ s + q) : (p : EReal) ≤ a + (q : EReal) := by
  induction a with
  | bot =>
    have := h (p - q - 1) bot_le
    linarith
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact h r le_rfl

/-- **Lagrange multipliers for affine constraints without an interior point**, more general than
[R, Corollary 28.2.2][R]: let `F : E → [-∞, ∞]` be convex on a real vector space and let `p` be a
lower bound of `F` under the constraints `ℓ k (M x) ≤ β k`. If a feasible point `y₀` of `M (dom F)`
lies in its relative interior, there are multipliers `λ ≥ 0` with
`p ≤ F x + ∑ λ k (ℓ k (M x) - β k)` for all `x`. The space may have any dimension and `F` need
neither be proper nor lower semicontinuous. With `M = id` this is
`ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior`. -/
theorem exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior_image (hF : ConvexFun F)
    (M : E →ₗ[ℝ] V) (ℓ : κ → V →ₗ[ℝ] ℝ) (β : κ → ℝ) {y₀ : V}
    (hy₀ : y₀ ∈ algebraicRelativeInterior (M '' effectiveDomain F)) (h₀ : ∀ k, ℓ k y₀ ≤ β k)
    {p : ℝ} (hp : ∀ x, (∀ k, ℓ k (M x) ≤ β k) → (p : EReal) ≤ F x) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧
      ∀ x, (p : EReal) ≤ F x + ((∑ k, lam k * (ℓ k (M x) - β k) : ℝ) : EReal) := by
  classical
  set L : E →ₗ[ℝ] κ → ℝ := LinearMap.pi ℓ ∘ₗ M
  have hL : ∀ x k, L x k = ℓ k (M x) := fun _ _ ↦ rfl
  -- the image of the epigraph of `F` in the space of the constraint values
  set D : Set ((κ → ℝ) × ℝ) := {q | ∃ x, L x = q.1 ∧ F x ≤ q.2}
  have hD : Convex ℝ D := by
    have h1 := hF.linear_image (L.prodMap LinearMap.id)
    convert h1 using 1
    ext ⟨y, s⟩
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨(x, s), hx, rfl⟩
    · rintro ⟨⟨x, t⟩, hx, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨x, rfl, hx⟩
  obtain ⟨x₀, hx₀, rfl⟩ := algebraicRelativeInterior_subset hy₀
  have hmem : ∀ x ∈ effectiveDomain F, ∃ s : ℝ, (L x, s) ∈ D := fun x hx ↦
    (mem_effectiveDomain_iff_exists_le.1 hx).imp fun s hs ↦ ⟨x, rfl, hs⟩
  obtain ⟨lam, hlam, hle, ⟨q, hqD, hq⟩⟩ := Convex.exists_nonneg_sum_mul_le_of_forall_exists_lt hD
    ⟨_, (hmem x₀ hx₀).choose_spec⟩
    (fun o : Option κ ↦ o.elim (LinearMap.snd ℝ (κ → ℝ) ℝ)
      fun k ↦ LinearMap.proj k ∘ₗ LinearMap.fst ℝ (κ → ℝ) ℝ) (fun o ↦ o.elim p β) (by
      -- a relative interior point of `D` can be lowered
      rintro ⟨y, s⟩ hq
      by_contra! hall
      have hs : s ≤ p := by simpa using hall none
      have hy : ∀ k, y k ≤ β k := fun k ↦ by simpa using hall (some k)
      obtain ⟨x, hx, hxs⟩ := intrinsicInterior_subset hq
      simp only at hx hxs
      subst hx
      obtain ⟨t, ht, x', hx', hx's⟩ := ((Convex.mem_intrinsicInterior_iff hD).1 hq).2 (L x, p + 1)
        ⟨x, rfl, hxs.trans (by exact_mod_cast hs.trans (by linarith))⟩
      simp only [Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
        smul_eq_mul] at hx' hx's
      have h1 := (hp x' fun k ↦ by rw [← hL, hx']; exact hy k).trans hx's
      rw [EReal.coe_le_coe_iff] at h1
      nlinarith)
  simp only [Fintype.sum_option, Option.elim, LinearMap.snd_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.fst_apply] at hle hq
  set σ := lam none
  -- the hyperplane is not vertical
  have hσ : 0 < σ := by
    refine (hlam none).lt_of_ne fun h0 ↦ ?_
    replace h0 : σ = 0 := h0.symm
    simp only [h0, zero_mul, zero_add] at hle hq
    obtain ⟨x₁, hx₁, hx₁s⟩ := hqD
    have hx₁d : x₁ ∈ effectiveDomain F := mem_effectiveDomain_iff_exists_le.2 ⟨_, hx₁s⟩
    set w : V →ₗ[ℝ] ℝ := -∑ k, lam (some k) • ℓ k
    have hw : ∀ x, w (M x) = -∑ k, lam (some k) * L x k := fun x ↦ by simp [w, hL]
    have hbx₀ : ∑ k, lam (some k) * L x₀ k ≤ ∑ k, lam (some k) * β k :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h₀ k) (hlam _)
    have h1 := Convex.apply_eq_of_mem_algebraicRelativeInterior
      (hF.convex_effectiveDomain.linear_image M) hy₀ w (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨s, hs⟩ := hmem x hx
        have := hle _ hs
        rw [hw, hw]
        linarith) (mem_image_of_mem M hx₁d)
    rw [hw, hw, hx₁] at h1
    linarith
  refine ⟨fun k ↦ lam (some k) / σ, fun k ↦ div_nonneg (hlam _) hσ.le, fun x ↦ ?_⟩
  have key : ∀ s : ℝ, F x ≤ s → p ≤ s + ∑ k, lam (some k) / σ * (ℓ k (M x) - β k) := fun s hs ↦ by
    have h1 := hle (L x, s) ⟨x, rfl, hs⟩
    have h2 : σ * ∑ k, lam (some k) / σ * (ℓ k (M x) - β k) =
        ∑ k, lam (some k) * L x k - ∑ k, lam (some k) * β k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hL]
      field_simp
    refine le_of_mul_le_mul_left ?_ hσ
    rw [mul_add, h2]
    linarith
  exact coe_le_add_coe_of_forall key

/-- **Lagrange multipliers for affine constraints without an interior point**, more general than
[R, Corollary 28.2.2][R] (there `E = ℝⁿ` and `F` is proper with a finite optimal value): let
`F : E → [-∞, ∞]` be convex on a real vector space, and let some point `x₀` of the relative interior
of `dom F` satisfy `ℓ k x₀ ≤ β k` for all `k`, possibly with equality. Then every lower bound `p` of
`F` on the polyhedron `{x | ∀ k, ℓ k x ≤ β k}` has multipliers `λ ≥ 0` with
`p ≤ F x + ∑ λ k (ℓ k x - β k)` for all `x`. The case `dom F = E` is
`ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_linear`. The relative interior is the one of
[BC, Definition 6.9][BC], which contains `intrinsicInterior ℝ (dom F)`
(`ConvexAnalysis.Convex.intrinsicInterior_subset_algebraicRelativeInterior`) and equals it in finite
dimension. -/
theorem exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior (hF : ConvexFun F)
    (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ) {x₀ : E}
    (hx₀ : x₀ ∈ algebraicRelativeInterior (effectiveDomain F)) (h₀ : ∀ k, ℓ k x₀ ≤ β k)
    {p : ℝ} (hp : ∀ x, (∀ k, ℓ k x ≤ β k) → (p : EReal) ≤ F x) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧
      ∀ x, (p : EReal) ≤ F x + ((∑ k, lam k * (ℓ k x - β k) : ℝ) : EReal) :=
  exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior_image hF LinearMap.id ℓ β
    (by simpa using hx₀) h₀ hp

/-- **A multiplier for linear equations**: if `p ≤ F x` whenever `M x = b`, for a convex
`F : E → [-∞, ∞]` and a linear map `M` into a finite-dimensional space, and `b` lies in the relative
interior of `M (dom F)`, then `p ≤ F x + φ (M x - b)` for some linear functional `φ` and all `x`.
This is `ConvexAnalysis.exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior_image` for
the equations `M x = b` in coordinates. -/
theorem exists_linearMap_of_le_of_mem_algebraicRelativeInterior_image [FiniteDimensional ℝ V]
    (hF : ConvexFun F) (M : E →ₗ[ℝ] V) {b : V}
    (hb : b ∈ algebraicRelativeInterior (M '' effectiveDomain F)) {p : ℝ}
    (hp : ∀ x, M x = b → (p : EReal) ≤ F x) :
    ∃ φ : V →ₗ[ℝ] ℝ, ∀ x, (p : EReal) ≤ F x + ((φ (M x - b) : ℝ) : EReal) := by
  set e := Module.finBasis ℝ V
  obtain ⟨lam, -, h⟩ := exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior_image hF
    M (Sum.elim (fun i ↦ e.coord i) fun i ↦ -e.coord i)
    (Sum.elim (fun i ↦ e.coord i b) fun i ↦ -e.coord i b) hb (by rintro (i | i) <;> simp)
    (p := p) fun x hx ↦ hp x (e.ext_elem fun i ↦ le_antisymm (by simpa using hx (.inl i))
      (by simpa using hx (.inr i)))
  refine ⟨∑ i, (lam (.inl i) - lam (.inr i)) • e.coord i, fun x ↦ (h x).trans_eq ?_⟩
  congr 2
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, LinearMap.smul_apply, map_sub,
    smul_eq_mul]
  ring

/-- **Lagrange multipliers for a polyhedral objective**: if `F` is polyhedral and some point of
`dom F` satisfies the constraints `ℓ k x ≤ β k`, then every lower bound `p` of `F` under the
constraints has multipliers `λ ≥ 0` with `p ≤ F x + ∑ λ k (ℓ k x - β k)` for all `x`; no relative
interior point is needed. It is linear programming duality for the epigraph of `F`. -/
theorem IsPolyhedralFun.exists_lagrangeMultipliers_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → EReal} (hF : IsPolyhedralFun F) (ℓ : κ → E →ₗ[ℝ] ℝ) (β : κ → ℝ)
    {x₀ : E} (hx₀ : x₀ ∈ effectiveDomain F) (h₀ : ∀ k, ℓ k x₀ ≤ β k) {p : ℝ}
    (hp : ∀ x, (∀ k, ℓ k x ≤ β k) → (p : EReal) ≤ F x) :
    ∃ lam : κ → ℝ, (∀ k, 0 ≤ lam k) ∧
      ∀ x, (p : EReal) ≤ F x + ((∑ k, lam k * (ℓ k x - β k) : ℝ) : EReal) := by
  obtain ⟨m, n, a, b, c, d, h⟩ := hF
  obtain ⟨s₀, hs₀⟩ := mem_effectiveDomain_iff_exists_le.1 hx₀
  -- minimize `s` over the epigraph of `F` and the constraints
  obtain ⟨lam, hlam, key⟩ := exists_lagrangeMultipliers_of_le_of_linear
    (φ := fun q : E × ℝ ↦ q.2) ((LinearMap.snd ℝ E ℝ).convexOn convex_univ)
    (Sum.elim (fun k ↦ ℓ k ∘ₗ LinearMap.fst ℝ E ℝ)
      (Sum.elim (fun i ↦ (a i : E →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ E ℝ - LinearMap.snd ℝ E ℝ)
        fun j ↦ (c j : E →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ E ℝ))
    (Sum.elim β (Sum.elim b d)) (p := p)
    ⟨(x₀, s₀), by
      have h1 := (h x₀ s₀).1 hs₀
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.sub_apply, LinearMap.snd_apply, ContinuousLinearMap.coe_coe]
      exact ⟨h₀, fun i ↦ by linarith [h1.1 i], h1.2⟩⟩
    (by
      rintro ⟨x, s⟩ hx
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.sub_apply, LinearMap.snd_apply, ContinuousLinearMap.coe_coe] at hx
      exact EReal.coe_le_coe_iff.1 ((hp x hx.1).trans
        ((h x s).2 ⟨fun i ↦ by linarith [hx.2.1 i], hx.2.2⟩)))
  refine ⟨fun k ↦ lam (.inl k), fun k ↦ hlam _, fun x ↦ coe_le_add_coe_of_forall fun s hs ↦ ?_⟩
  have h1 := key (x, s)
  obtain ⟨h2, h3⟩ := (h x s).1 hs
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.sub_apply, LinearMap.snd_apply,
    ContinuousLinearMap.coe_coe] at h1
  have h4 : ∑ i, lam (.inr (.inl i)) * (a i x - s - b i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam _) (by linarith [h2 i])
  have h5 : ∑ j, lam (.inr (.inr j)) * (c j x - d j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam _) (by linarith [h3 j])
  linarith

end Multipliers

/-! ### Affine sandwiches -/

section Sandwich

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Type*} [NormedAddCommGroup K]
  [NormedSpace ℝ K] {f : E → EReal} {g : K → EReal}

/-- The epigraph form of `f + g ∘ A`: the problem `inf f x + s` under the inequalities of the
polyhedral function `g` at `(A x, s)`, whose multipliers give an affine minorant of `g`. -/
private theorem exists_affine_sandwich_of_multipliers (A : E →ₗ[ℝ] K) {x₀ : E}
    (hx₀ : x₀ ∈ effectiveDomain f) {m n : ℕ} {a : Fin (m + 1) → K →L[ℝ] ℝ} {b : Fin (m + 1) → ℝ}
    {c : Fin n → K →L[ℝ] ℝ} {d : Fin n → ℝ}
    (h : ∀ (z : K) (t : ℝ), g z ≤ t ↔ (∀ i, a i z - b i ≤ t) ∧ ∀ j, c j z ≤ d j) {p : ℝ}
    (hmul : ∃ lam : Fin (m + 1) ⊕ Fin n → ℝ, (∀ k, 0 ≤ lam k) ∧ ∀ q : E × ℝ,
      (p : EReal) ≤ (f q.1 + (q.2 : EReal)) + ((∑ k, lam k *
        (Sum.elim (fun i ↦ a i (A q.1) - q.2) (fun j ↦ c j (A q.1)) k - Sum.elim b d k) : ℝ) :
          EReal)) :
    ∃ (w : K →L[ℝ] ℝ) (β : ℝ), (∀ z, ((β + w z : ℝ) : EReal) ≤ g z) ∧
      ∀ x, ((p - β - w (A x) : ℝ) : EReal) ≤ f x := by
  obtain ⟨lam, hlam, key⟩ := hmul
  set S := ∑ i, lam (.inl i)
  set w : K →L[ℝ] ℝ := ∑ i, lam (.inl i) • a i + ∑ j, lam (.inr j) • c j
  set β : ℝ := -∑ i, lam (.inl i) * b i - ∑ j, lam (.inr j) * d j
  have hsum : ∀ x (s : ℝ), ∑ k, lam k * (Sum.elim (fun i ↦ a i (A x) - s) (fun j ↦ c j (A x)) k -
      Sum.elim b d k) = β + w (A x) - S * s := fun x s ↦ by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_sub, Finset.sum_sub_distrib, w,
      β, S, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul]
    ring
  have key' : ∀ x (t s : ℝ), f x ≤ t → p ≤ t + s + (β + w (A x) - S * s) := fun x t s ht ↦ by
    have h1 := (key (x, s)).trans (add_le_add_left (add_le_add_left ht _) _)
    rwa [hsum, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  -- the multipliers of the affine pieces have the sum `1`
  have hS : S = 1 := by
    obtain ⟨t, ht⟩ := mem_effectiveDomain_iff_exists_le.1 hx₀
    by_contra hne
    have h1 := key' x₀ t ((p - 1 - t - β - w (A x₀)) / (1 - S)) ht
    have h2 : (p - 1 - t - β - w (A x₀)) / (1 - S) * (1 - S) = p - 1 - t - β - w (A x₀) :=
      div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hne))
    linarith
  refine ⟨w, β, fun z ↦ EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ ?_, fun x ↦
    EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := (h z t).1 ht.le
    rw [EReal.coe_le_coe_iff]
    have h3 : ∑ i, lam (.inl i) * (a i z - b i) ≤ ∑ i, lam (.inl i) * t :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h1 i) (hlam _)
    have h4 : ∑ j, lam (.inr j) * c j z ≤ ∑ j, lam (.inr j) * d j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h2 j) (hlam _)
    rw [← Finset.sum_mul, show ∑ i, lam (.inl i) = 1 from hS, one_mul] at h3
    simp only [mul_sub, Finset.sum_sub_distrib] at h3
    simp only [w, β, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    linarith
  · have h1 := key' x t 0 ht.le
    rw [EReal.coe_le_coe_iff]
    linarith

/-- **Affine sandwich with a polyhedral term**: let `f` be convex on a real vector space, `g`
polyhedral and `A` linear. If the relative interior of `A (dom f)` meets `dom g`, then for every
real `p ≤ f + g ∘ A` some affine function `β + w` minorizes `g` while `p - β - w ∘ A` minorizes `f`.
It is `ConvexAnalysis.exists_affine_sandwich` of the sum rule with another qualification; `f` need
neither be proper nor lower semicontinuous. -/
theorem exists_affine_sandwich_of_isPolyhedralFun (hf : ConvexFun f) (hg : IsPolyhedralFun g)
    (A : E →ₗ[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty) {p : ℝ}
    (hp : ∀ x, (p : EReal) ≤ f x + g (A x)) :
    ∃ (w : K →L[ℝ] ℝ) (β : ℝ), (∀ z, ((β + w z : ℝ) : EReal) ≤ g z) ∧
      ∀ x, ((p - β - w (A x) : ℝ) : EReal) ≤ f x := by
  obtain ⟨z₀, hz₀, hri⟩ := h
  obtain ⟨m, n, a, b, c, d, hab⟩ := hg
  obtain ⟨x₀, hx₀, -⟩ := algebraicRelativeInterior_subset hri
  obtain ⟨s₀, hs₀⟩ := mem_effectiveDomain_iff_exists_le.1 hz₀
  have hF : ConvexFun fun q : E × ℝ ↦ f q.1 + (q.2 : EReal) :=
    (hf.comp_linearMap (LinearMap.fst ℝ E ℝ)).add_of_bot_lt_right
      (convexFun_coe_iff.2 ((LinearMap.snd ℝ E ℝ).convexOn convex_univ)) fun _ ↦ EReal.bot_lt_coe _
  have hdom : effectiveDomain (fun q : E × ℝ ↦ f q.1 + (q.2 : EReal)) =
      effectiveDomain f ×ˢ univ := by
    ext ⟨x, s⟩
    simp only [mem_effectiveDomain, mem_prod, mem_univ, and_true]
    exact ⟨fun hx ↦ lt_top_iff_ne_top.2 fun ht ↦ by simp [ht] at hx,
      fun hx ↦ EReal.add_lt_top hx.ne (EReal.coe_ne_top _)⟩
  refine exists_affine_sandwich_of_multipliers A hx₀ hab ?_
  obtain ⟨lam, hlam, key⟩ := exists_lagrangeMultipliers_of_le_of_mem_algebraicRelativeInterior_image
    hF (A.prodMap LinearMap.id)
    (Sum.elim (fun i ↦ (a i : K →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ K ℝ - LinearMap.snd ℝ K ℝ)
      fun j ↦ (c j : K →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ K ℝ) (Sum.elim b d) (y₀ := (z₀, s₀)) (p := p)
    (by
      rw [hdom, LinearMap.coe_prodMap, prodMap_image_prod, LinearMap.id_coe, image_id]
      have hC := hf.convex_effectiveDomain.linear_image A
      obtain ⟨h1, h2⟩ := (Convex.mem_algebraicRelativeInterior_iff hC).1 hri
      refine (Convex.mem_algebraicRelativeInterior_iff (hC.prod convex_univ)).2
        ⟨⟨h1, mem_univ _⟩, fun q hq ↦ ?_⟩
      obtain ⟨t, ht, hm⟩ := h2 q.1 hq.1
      exact ⟨t, ht, hm, mem_univ _⟩)
    (by
      obtain ⟨h1, h2⟩ := (hab z₀ s₀).1 hs₀
      rintro (i | j)
      · simp only [Sum.elim_inl, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.sub_apply,
          LinearMap.snd_apply, ContinuousLinearMap.coe_coe]
        linarith [h1 i]
      · exact h2 j)
    (by
      rintro ⟨x, s⟩ hx
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.sub_apply, LinearMap.snd_apply, ContinuousLinearMap.coe_coe,
        LinearMap.prodMap_apply, LinearMap.id_apply] at hx
      exact (hp x).trans (add_le_add le_rfl
        ((hab (A x) s).2 ⟨fun i ↦ by linarith [hx.1 i], hx.2⟩)))
  refine ⟨lam, hlam, fun q ↦ (key q).trans_eq ?_⟩
  congr 3 with k
  rcases k with i | j <;> rfl

/-- **Affine sandwich for two polyhedral functions**: the conclusion of
`ConvexAnalysis.exists_affine_sandwich_of_isPolyhedralFun` holds for polyhedral `f` and `g` as soon
as `A (dom f)` meets `dom g`. -/
theorem exists_affine_sandwich_of_isPolyhedralFun_of_isPolyhedralFun {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) (A : E →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) {p : ℝ}
    (hp : ∀ x, (p : EReal) ≤ f x + g (A x)) :
    ∃ (w : K →L[ℝ] ℝ) (β : ℝ), (∀ z, ((β + w z : ℝ) : EReal) ≤ g z) ∧
      ∀ x, ((p - β - w (A x) : ℝ) : EReal) ≤ f x := by
  obtain ⟨_, hz₀, x₀, hx₀, rfl⟩ := h
  obtain ⟨m, n, a, b, c, d, hab⟩ := hg
  obtain ⟨s₀, hs₀⟩ := mem_effectiveDomain_iff_exists_le.1 hz₀
  have hF : IsPolyhedralFun fun q : E × ℝ ↦ f q.1 + (q.2 : EReal) := by
    simpa using (hf.comp (ContinuousLinearMap.fst ℝ E ℝ)).add
      (isPolyhedralFun_coe_clm_sub (ContinuousLinearMap.snd ℝ E ℝ) 0)
  refine exists_affine_sandwich_of_multipliers (A : E →ₗ[ℝ] K) hx₀ hab ?_
  obtain ⟨lam, hlam, key⟩ := hF.exists_lagrangeMultipliers_of_le
    (Sum.elim (fun i ↦ (a i : K →ₗ[ℝ] ℝ) ∘ₗ (A : E →ₗ[ℝ] K) ∘ₗ LinearMap.fst ℝ E ℝ -
        LinearMap.snd ℝ E ℝ)
      fun j ↦ (c j : K →ₗ[ℝ] ℝ) ∘ₗ (A : E →ₗ[ℝ] K) ∘ₗ LinearMap.fst ℝ E ℝ) (Sum.elim b d)
    (x₀ := (x₀, s₀)) (p := p) (EReal.add_lt_top hx₀.ne (EReal.coe_ne_top _))
    (by
      obtain ⟨h1, h2⟩ := (hab (A x₀) s₀).1 hs₀
      rintro (i | j)
      · simp only [Sum.elim_inl, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.sub_apply,
          LinearMap.snd_apply, ContinuousLinearMap.coe_coe]
        linarith [h1 i]
      · exact h2 j)
    (by
      rintro ⟨x, s⟩ hx
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.sub_apply, LinearMap.snd_apply, ContinuousLinearMap.coe_coe] at hx
      exact (hp x).trans (add_le_add le_rfl
        ((hab (A x) s).2 ⟨fun i ↦ by linarith [hx.1 i], hx.2⟩)))
  refine ⟨lam, hlam, fun q ↦ (key q).trans_eq ?_⟩
  congr 3 with k
  rcases k with i | j <;> rfl

/-- A convex function that takes the value `⊥` is `⊥` on the relative interior of its domain
[R, Theorem 7.2][R]; the relative interior is the one of [BC, Definition 6.9][BC], and the space may
have any dimension. -/
theorem ConvexFun.eq_bot_of_mem_algebraicRelativeInterior (hf : ConvexFun f) {x y : E}
    (hy : f y = ⊥) (hx : x ∈ algebraicRelativeInterior (effectiveDomain f)) : f x = ⊥ := by
  obtain ⟨t, ht, hz⟩ := ((Convex.mem_algebraicRelativeInterior_iff hf.convex_effectiveDomain).1
    hx).2 y (by rw [mem_effectiveDomain, hy]; exact bot_lt_top)
  have h1 := hf.apply_smul_add_smul_eq_bot hy hz (a := t / (1 + t)) (b := 1 / (1 + t))
    (by positivity) (by positivity) (by field_simp; ring)
  convert h1 using 2
  match_scalars <;> field_simp
  ring

/-- **Affine sandwich with relative interiors**: the conclusion of
`ConvexAnalysis.exists_affine_sandwich_of_isPolyhedralFun` holds for convex `f` and `g`, with `g` on
a finite-dimensional space, if the relative interiors of `dom g` and `A (dom f)` meet. It is the
polyhedral case for the function `f x + g z` and the equation `A x = z`; neither `f` nor `g` need
be lower semicontinuous. -/
theorem exists_affine_sandwich_of_intrinsicInterior [FiniteDimensional ℝ K] (hf : ConvexFun f)
    (hg : ConvexFun g) (A : E →ₗ[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) {p : ℝ}
    (hp : ∀ x, (p : EReal) ≤ f x + g (A x)) :
    ∃ (w : K →L[ℝ] ℝ) (β : ℝ), (∀ z, ((β + w z : ℝ) : EReal) ≤ g z) ∧
      ∀ x, ((p - β - w (A x) : ℝ) : EReal) ≤ f x := by
  obtain ⟨z₀, hzg, hzf⟩ := h
  have hbot : ∀ x, ⊥ < f x ∧ ⊥ < g (A x) := fun x ↦
    EReal.bot_lt_add_iff.1 ((EReal.bot_lt_coe p).trans_le (hp x))
  obtain ⟨x₀, hx₀, hx₀z⟩ := intrinsicInterior_subset hzf
  have hgb : ∀ z, ⊥ < g z := fun z ↦ bot_lt_iff_ne_bot.2 fun hz ↦ by
    have h1 := hg.eq_bot_of_mem_algebraicRelativeInterior hz
      (Convex.intrinsicInterior_subset_algebraicRelativeInterior hg.convex_effectiveDomain hzg)
    exact (hbot x₀).2.ne' (hx₀z ▸ h1)
  have hF : ConvexFun fun q : E × K ↦ f q.1 + g q.2 :=
    (hf.comp_linearMap (LinearMap.fst ℝ E K)).add (hg.comp_linearMap (LinearMap.snd ℝ E K))
      fun q ↦ (hbot q.1).1
  have hdom : effectiveDomain (fun q : E × K ↦ f q.1 + g q.2) =
      effectiveDomain f ×ˢ effectiveDomain g := by
    ext ⟨x, z⟩
    simp only [mem_effectiveDomain, mem_prod]
    refine ⟨fun hx ↦ ⟨lt_top_iff_ne_top.2 fun ht ↦ ?_, lt_top_iff_ne_top.2 fun ht ↦ ?_⟩,
      fun hx ↦ EReal.add_lt_top hx.1.ne hx.2.ne⟩
    · simp [ht, EReal.top_add_of_ne_bot (hgb z).ne'] at hx
    · simp [ht, EReal.add_top_of_ne_bot (hbot x).1.ne'] at hx
  -- the equation `A x - z = 0`
  obtain ⟨φ, key⟩ := exists_linearMap_of_le_of_mem_algebraicRelativeInterior_image hF
    (A ∘ₗ LinearMap.fst ℝ E K - LinearMap.snd ℝ E K) (b := 0) (p := p) (by
      have hAf := hf.convex_effectiveDomain.linear_image A
      have himg : (A ∘ₗ LinearMap.fst ℝ E K - LinearMap.snd ℝ E K) ''
          (effectiveDomain f ×ˢ effectiveDomain g) =
            A '' effectiveDomain f - effectiveDomain g := by
        ext z
        constructor
        · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
          exact ⟨A x, mem_image_of_mem A hx, y, hy, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
          exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      rw [hdom, himg]
      refine Convex.intrinsicInterior_subset_algebraicRelativeInterior
        (hAf.sub hg.convex_effectiveDomain) ?_
      rw [Convex.intrinsicInterior_sub hAf hg.convex_effectiveDomain]
      exact ⟨z₀, hzf, z₀, hzg, sub_self _⟩)
    (by
      rintro ⟨x, z⟩ hxz
      rw [LinearMap.sub_apply, sub_eq_zero] at hxz
      have : A x = z := hxz
      exact this ▸ hp x)
  have key' : ∀ x z (s t : ℝ), f x ≤ s → g z ≤ t → p ≤ s + t + (φ (A x) - φ z) :=
    fun x z s t hs ht ↦ by
      have h1 := (key (x, z)).trans (add_le_add_left (add_le_add hs ht) _)
      rwa [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, sub_zero, LinearMap.sub_apply,
        map_sub] at h1
  -- a constant between the two families of bounds
  obtain ⟨β, hβ1, hβ2⟩ := exists_between_of_forall_le
    (s := {r | ∃ x, ∃ s : ℝ, f x ≤ s ∧ p - s - φ (A x) = r})
    (t := {r | ∃ z, ∃ t : ℝ, g z ≤ t ∧ t - φ z = r})
    ((mem_effectiveDomain_iff_exists_le.1 hx₀).imp' (fun s ↦ p - s - φ (A x₀))
      fun s hs ↦ ⟨x₀, s, hs, rfl⟩)
    ((mem_effectiveDomain_iff_exists_le.1 (intrinsicInterior_subset hzg)).imp'
      (fun t ↦ t - φ z₀) fun t ht ↦ ⟨z₀, t, ht, rfl⟩) (by
      rintro _ ⟨x, s, hs, rfl⟩ _ ⟨z, t, ht, rfl⟩
      linarith [key' x z s t hs ht])
  refine ⟨LinearMap.toContinuousLinearMap φ, β,
    fun z ↦ EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ ?_, fun x ↦
    EReal.le_of_forall_lt_iff_le.1 fun s hs ↦ ?_⟩
  · have h1 := hβ2 ⟨z, t, ht.le, rfl⟩
    rw [EReal.coe_le_coe_iff, LinearMap.coe_toContinuousLinearMap']
    linarith
  · have h1 := hβ1 ⟨x, s, hs.le, rfl⟩
    rw [EReal.coe_le_coe_iff, LinearMap.coe_toContinuousLinearMap']
    linarith

end Sandwich

/-! ### Duality and the calculus of `f + g ∘ A` -/

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {f : H → EReal} {g : K → EReal}

omit [CompleteSpace H] in
/-- The functional of an affine sandwich as an inner product. -/
private theorem exists_inner_of_exists_clm [CompleteSpace K] (A : H →L[ℝ] K) {p : ℝ}
    (h : ∃ (w : K →L[ℝ] ℝ) (β : ℝ), (∀ z, ((β + w z : ℝ) : EReal) ≤ g z) ∧
      ∀ x, ((p - β - w (A x) : ℝ) : EReal) ≤ f x) :
    ∃ (w : K) (β : ℝ), (∀ z, ((β + ⟪z, w⟫_ℝ : ℝ) : EReal) ≤ g z) ∧
      ∀ x, ((p - β - ⟪A x, w⟫_ℝ : ℝ) : EReal) ≤ f x := by
  obtain ⟨w, β, h1, h2⟩ := h
  have hw : ∀ z, w z = ⟪z, (InnerProductSpace.toDual ℝ K).symm w⟫_ℝ := fun z ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  exact ⟨_, β, fun z ↦ hw z ▸ h1 z, fun x ↦ hw (A x) ▸ h2 x⟩

omit [CompleteSpace H] in
/-- The range of `A` as `A (dom 0)`, for the rules for `g ∘ A`. -/
private theorem image_effectiveDomain_zero (A : H →L[ℝ] K) :
    A '' effectiveDomain (0 : H → EReal) = range A := by
  rw [show effectiveDomain (0 : H → EReal) = univ from
    eq_univ_of_forall fun _ ↦ EReal.zero_lt_top, image_univ]

/-! #### A polyhedral `g` -/

section Polyhedral

variable [CompleteSpace K]

/-- **Strong Fenchel–Rockafellar duality with a polyhedral term**, more general than
[BC, Fact 15.25 (i)][BC]: for a convex `f`, a polyhedral `g` and a bounded linear map `A` between
real Hilbert spaces, if `dom g` contains a relative interior point of `A (dom f)`, some `w` attains
the primal value in the dual problem: `-f* (A† w) - g* (-w) = inf_x f x + g (A x)`. [BC] assumes
that `K` has finite dimension and that `f` is proper and lower semicontinuous; none of this is
needed. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun (hf : ConvexFun f)
    (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨_, hz, hri⟩ := id h
  obtain ⟨x₀, hx₀, rfl⟩ := algebraicRelativeInterior_subset hri
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich A hx₀ hz fun _ hp ↦
    exists_inner_of_exists_clm A (exists_affine_sandwich_of_isPolyhedralFun hf hg A h hp)

/-- **Conjugate of `f + g ∘ A` with a polyhedral `g`, with attainment**, more general than
[BC, Theorem 15.27 (ii)][BC]: if `dom g` contains a relative interior point of `A (dom f)`, every
`u` has some `w` with `(f + g ∘ A)* u = f* (u - A† w) + g* w`. [BC] assumes that `K` has finite
dimension and that `f` is proper and lower semicontinuous. -/
theorem exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun (hf : ConvexFun f)
    (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty)
    (u : H) : ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨z, hz, hri⟩ := id h
  exact exists_fenchelConjugate_add_comp_eq_add_of_exists_dual A
    (image_nonempty.1 ⟨z, algebraicRelativeInterior_subset hri⟩) ⟨z, hz⟩
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun (hf.add_inner (-u)) hg A
      (by rwa [effectiveDomain_add_inner]))

/-- **Sum rule with a linear map and a polyhedral `g`**, more general than
[BC, Theorem 16.47 (ii)][BC]: if `dom g` contains a relative interior point of `A (dom f)`, then
`∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x`. [BC] assumes that `K` has finite dimension
and that `f` is proper and lower semicontinuous. -/
theorem subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun (hf : ConvexFun f)
    (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty)
    (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) :=
  subdifferential_add_comp_eq_of_forall_exists_add A
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun hf hg A h) x

/-- **Primal optimality condition with a polyhedral `g`**, more general than
[BC, Theorem 27.2 (b)][BC]: if `dom g` contains a relative interior point of `A (dom f)`, then `x`
minimizes `f + g ∘ A` (with a value greater than `⊥`) iff `-A† w ∈ ∂f x` for some `w ∈ ∂g (A x)`.
[BC] assumes that `K` has finite dimension and that `f` is proper and lower semicontinuous. -/
theorem isMinOn_add_comp_iff_of_isPolyhedralFun (hf : ConvexFun f) (hg : IsPolyhedralFun g)
    (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty) {x : H}
    (hx : ⊥ < f x + g (A x)) :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  obtain ⟨_, hz, hri⟩ := id h
  obtain ⟨x₀, hx₀, rfl⟩ := algebraicRelativeInterior_subset hri
  exact isMinOn_add_comp_iff_of_subdifferential_eq A hx₀ hz hx
    (subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun hf hg A h x)

omit [CompleteSpace H] [CompleteSpace K] in
/-- The qualification for `f = 0`: every point of the range of `A` is a relative interior point. -/
private theorem nonempty_inter_algebraicRelativeInterior_zero (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ range A).Nonempty) : (effectiveDomain g ∩
      algebraicRelativeInterior (A '' effectiveDomain (0 : H → EReal))).Nonempty := by
  have e : algebraicRelativeInterior (range A) = range A :=
    algebraicRelativeInterior_submodule (LinearMap.range (A : H →ₗ[ℝ] K))
  rwa [image_effectiveDomain_zero, e]

/-- **Conjugate of a composition with a polyhedral `g`, with attainment**, more general than
[BC, Corollary 15.28 (ii)][BC]: if `dom g` meets the range of `A` and `u` lies in the range of `A†`,
some `w` with `A† w = u` has `g* w = (g ∘ A)* u`. [BC] assumes that `K` has finite dimension. -/
theorem exists_fenchelConjugate_comp_eq_of_isPolyhedralFun (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ range A).Nonempty) {u : H} (hu : u ∈ range (A†)) :
    ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u :=
  exists_fenchelConjugate_comp_eq_of_exists_add A (h.mono inter_subset_left) hu
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun convexFun_zero hg A
      (nonempty_inter_algebraicRelativeInterior_zero A h) u)

/-- **Conjugate of a composition with a polyhedral `g`**, more general than
[BC, Corollary 15.28 (ii)][BC]: `(g ∘ A)* u = ⨅ {g* w | A† w = u}` if `dom g` meets the range of
`A`. The infimum is attained for `u ∈ range A†`
(`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_isPolyhedralFun`) and `⊤` otherwise. [BC]
assumes that `K` has finite dimension. -/
theorem fenchelConjugate_comp_eq_iInf_of_isPolyhedralFun (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ range A).Nonempty) (u : H) :
    fenchelConjugate (g ∘ A) u = ⨅ (w : K) (_ : (A†) w = u), fenchelConjugate g w :=
  fenchelConjugate_comp_eq_iInf_of_exists_add A (h.mono inter_subset_left)
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun convexFun_zero hg A
      (nonempty_inter_algebraicRelativeInterior_zero A h) u)

/-- **Chain rule with a polyhedral `g`**, more general than [BC, Corollary 16.53 (ii)][BC]:
`∂(g ∘ A) x = A† (∂g (A x))` for every `x` if `dom g` meets the range of `A`. [BC] assumes that `K`
has finite dimension; on `ℝⁿ` this is the polyhedral case of [R, Theorem 23.9][R]. -/
theorem subdifferential_comp_continuousLinearMap_of_isPolyhedralFun (hg : IsPolyhedralFun g)
    (A : H →L[ℝ] K) (h : (effectiveDomain g ∩ range A).Nonempty) (x : H) :
    subdifferential (g ∘ A) x = (A†) '' subdifferential g (A x) := by
  have h := subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun convexFun_zero hg A
    (nonempty_inter_algebraicRelativeInterior_zero A h) x
  rwa [zero_add, subdifferential_zero, Set.singleton_zero, zero_add] at h

/-! #### Polyhedral `f` and `g` -/

/-- **Strong Fenchel–Rockafellar duality for two polyhedral functions**, more general than
[BC, Fact 15.25 (ii)][BC]: for polyhedral `f` and `g` and a bounded linear map `A` between real
Hilbert spaces, if `A (dom f)` meets `dom g`, some `w` attains the primal value in the dual problem:
`-f* (A† w) - g* (-w) = inf_x f x + g (A x)`. [BC] assumes that `H` and `K` have finite dimension.
-/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨_, hz, x₀, hx₀, rfl⟩ := id h
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich A hx₀ hz fun _ hp ↦
    exists_inner_of_exists_clm A
      (exists_affine_sandwich_of_isPolyhedralFun_of_isPolyhedralFun hf hg A h hp)

/-- **Conjugate of `f + g ∘ A` for two polyhedral functions, with attainment**, more general than
[BC, Theorem 15.27 (iii)][BC]: if `A (dom f)` meets `dom g`, every `u` has some `w` with
`(f + g ∘ A)* u = f* (u - A† w) + g* w`. [BC] assumes that `H` and `K` have finite dimension. -/
theorem exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_of_isPolyhedralFun
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  have hF : IsPolyhedralFun fun y ↦ f y + ((⟪-u, y⟫_ℝ : ℝ) : EReal) := by
    simpa using hf.add (isPolyhedralFun_coe_clm_sub (innerSL ℝ (-u)) 0)
  exact exists_fenchelConjugate_add_comp_eq_add_of_exists_dual A
    (image_nonempty.1 (h.mono inter_subset_right)) (h.mono inter_subset_left)
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun hF hg A
      (by rwa [effectiveDomain_add_inner]))

/-- **Sum rule with a linear map for two polyhedral functions**, more general than
[BC, Theorem 16.47 (iii)][BC]: if `A (dom f)` meets `dom g`, then
`∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x`. [BC] assumes that `H` and `K` have finite
dimension. -/
theorem subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun_of_isPolyhedralFun
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) :=
  subdifferential_add_comp_eq_of_forall_exists_add A
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_of_isPolyhedralFun hf hg A h) x

/-- **Primal optimality condition for two polyhedral functions**, more general than
[BC, Theorem 27.2 (c)][BC]: if `A (dom f)` meets `dom g`, then `x` minimizes `f + g ∘ A` iff
`-A† w ∈ ∂f x` for some `w ∈ ∂g (A x)`. [BC] assumes that `H` and `K` have finite dimension. -/
theorem isMinOn_add_comp_iff_of_isPolyhedralFun_of_isPolyhedralFun (hf : IsPolyhedralFun f)
    (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) {x : H} :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  obtain ⟨_, hz, x₀, hx₀, rfl⟩ := id h
  exact isMinOn_add_comp_iff_of_subdifferential_eq A hx₀ hz
    (EReal.bot_lt_add_iff.2 ⟨hf.bot_lt x, hg.bot_lt _⟩)
    (subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun_of_isPolyhedralFun hf hg A h x)

end Polyhedral

/-! #### Relative interiors, `K` of finite dimension -/

section IntrinsicInterior

variable [FiniteDimensional ℝ K]

/-- **Strong Fenchel–Rockafellar duality with relative interiors**, more general than
[R, Corollary 31.2.1 (a)][R] and than the condition (x) of [BC, Proposition 15.24][BC] in
[BC, Theorem 15.23][BC]: for convex `f` and `g`, with `g` on a finite-dimensional space, and a
bounded linear map `A`, if the relative interiors of `dom g` and `A (dom f)` meet, some `w` attains
the primal value in the dual problem: `-f* (A† w) - g* (-w) = inf_x f x + g (A x)`. Neither `f` nor
`g` need be lower semicontinuous, and `H` may have infinite dimension; [R] works on `ℝⁿ` with
closed proper functions, [BC] with proper lower semicontinuous ones. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior (hf : ConvexFun f)
    (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨_, hz, hri⟩ := id h
  obtain ⟨x₀, hx₀, rfl⟩ := intrinsicInterior_subset hri
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich A hx₀
    (intrinsicInterior_subset hz) fun _ hp ↦
      exists_inner_of_exists_clm A (exists_affine_sandwich_of_intrinsicInterior hf hg A h hp)

/-- **Conjugate of `f + g ∘ A` with relative interiors, with attainment**, variant of
[BC, Theorem 15.27][BC]: if the relative interiors of `dom g` and `A (dom f)` meet and `K` has
finite dimension, every `u` has some `w` with `(f + g ∘ A)* u = f* (u - A† w) + g* w`, without lower
semicontinuity. -/
theorem exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior (hf : ConvexFun f)
    (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g ∘ A) u =
      fenchelConjugate f (u - (A†) w) + fenchelConjugate g w := by
  obtain ⟨z, hz, hri⟩ := id h
  exact exists_fenchelConjugate_add_comp_eq_add_of_exists_dual A
    (image_nonempty.1 ⟨z, intrinsicInterior_subset hri⟩) ⟨z, intrinsicInterior_subset hz⟩
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior (hf.add_inner (-u)) hg A
      (by rwa [effectiveDomain_add_inner]))

/-- **Sum rule with a linear map and relative interiors**, variant of [BC, Theorem 16.47][BC]: if
the relative interiors of `dom g` and `A (dom f)` meet and `K` has finite dimension, then
`∂(f + g ∘ A) x = ∂f x + A† (∂g (A x))` for every `x`, without lower semicontinuity. -/
theorem subdifferential_add_comp_continuousLinearMap_of_intrinsicInterior (hf : ConvexFun f)
    (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) (x : H) :
    subdifferential (f + g ∘ A) x = subdifferential f x + (A†) '' subdifferential g (A x) :=
  subdifferential_add_comp_eq_of_forall_exists_add A
    (exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior hf hg A h) x

/-- **Primal optimality condition with relative interiors**, variant of [BC, Theorem 27.2][BC]: if
the relative interiors of `dom g` and `A (dom f)` meet and `K` has finite dimension, then `x`
minimizes `f + g ∘ A` (with a value greater than `⊥`) iff `-A† w ∈ ∂f x` for some `w ∈ ∂g (A x)`,
without lower semicontinuity. -/
theorem isMinOn_add_comp_iff_of_intrinsicInterior (hf : ConvexFun f) (hg : ConvexFun g)
    (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) {x : H}
    (hx : ⊥ < f x + g (A x)) :
    IsMinOn (f + g ∘ A) univ x ↔
      ∃ w ∈ subdifferential g (A x), -((A†) w) ∈ subdifferential f x := by
  obtain ⟨_, hz, hri⟩ := id h
  obtain ⟨x₀, hx₀, rfl⟩ := intrinsicInterior_subset hri
  exact isMinOn_add_comp_iff_of_subdifferential_eq A hx₀ (intrinsicInterior_subset hz) hx
    (subdifferential_add_comp_continuousLinearMap_of_intrinsicInterior hf hg A h x)

omit [CompleteSpace H] in
/-- The qualification for `f = 0`: every point of the range of `A` is a relative interior point. -/
private theorem nonempty_inter_intrinsicInterior_zero (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ range A).Nonempty) :
    (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain (0 : H → EReal))).Nonempty := by
  have e : intrinsicInterior ℝ (range A) = range A := by
    have hV := (LinearMap.range (A : H →ₗ[ℝ] K)).convex
    exact (Convex.algebraicRelativeInterior_eq_intrinsicInterior hV).symm.trans
      (algebraicRelativeInterior_submodule _)
  rwa [image_effectiveDomain_zero, e]

/-- **Conjugate of a composition with relative interiors, with attainment**, more general than the
part of [R, Theorem 16.3][R] on `(g ∘ A)*`: for a convex `g` on a finite-dimensional space, if the
range of `A` meets the relative interior of `dom g` and `u` lies in the range of `A†`, some `w` with
`A† w = u` has `g* w = (g ∘ A)* u`. -/
theorem exists_fenchelConjugate_comp_eq_of_intrinsicInterior (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ range A).Nonempty) {u : H}
    (hu : u ∈ range (A†)) :
    ∃ w, (A†) w = u ∧ fenchelConjugate g w = fenchelConjugate (g ∘ A) u :=
  exists_fenchelConjugate_comp_eq_of_exists_add A
    ((h.mono inter_subset_left).mono intrinsicInterior_subset) hu
    (exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior convexFun_zero hg A
      (nonempty_inter_intrinsicInterior_zero A h) u)

/-- **Conjugate of a composition with relative interiors**, more general than the part of
[R, Theorem 16.3][R] on `(g ∘ A)*`: `(g ∘ A)* u = ⨅ {g* w | A† w = u}` for a convex `g` on a
finite-dimensional space, if the range of `A` meets the relative interior of `dom g`. The infimum is
attained for `u ∈ range A†` (`ConvexAnalysis.exists_fenchelConjugate_comp_eq_of_intrinsicInterior`)
and `⊤` otherwise. In [R] the space `H` has finite dimension as well. -/
theorem fenchelConjugate_comp_eq_iInf_of_intrinsicInterior (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ range A).Nonempty) (u : H) :
    fenchelConjugate (g ∘ A) u = ⨅ (w : K) (_ : (A†) w = u), fenchelConjugate g w :=
  fenchelConjugate_comp_eq_iInf_of_exists_add A
    ((h.mono inter_subset_left).mono intrinsicInterior_subset)
    (exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior convexFun_zero hg A
      (nonempty_inter_intrinsicInterior_zero A h) u)

/-- **Chain rule with relative interiors**, more general than [R, Theorem 23.9][R]: for a convex `g`
on a finite-dimensional space, `∂(g ∘ A) x = A† (∂g (A x))` for every `x` if the range of `A` meets
the relative interior of `dom g`. In [R] the space `H` has finite dimension as well and `g` is
proper; the polyhedral case is
`ConvexAnalysis.subdifferential_comp_continuousLinearMap_of_isPolyhedralFun`. -/
theorem subdifferential_comp_continuousLinearMap_of_intrinsicInterior (hg : ConvexFun g)
    (A : H →L[ℝ] K) (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ range A).Nonempty) (x : H) :
    subdifferential (g ∘ A) x = (A†) '' subdifferential g (A x) := by
  have h := subdifferential_add_comp_continuousLinearMap_of_intrinsicInterior convexFun_zero hg A
    (nonempty_inter_intrinsicInterior_zero A h) x
  rwa [zero_add, subdifferential_zero, Set.singleton_zero, zero_add] at h

end IntrinsicInterior

end Calculus

/-! ### Sums of two functions -/

section Sum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}

/-- The formula for the conjugate of `f + g ∘ id` as one for the conjugate of a sum. -/
private theorem exists_fenchelConjugate_add_eq_add_of_id [CompleteSpace H] {u : H}
    (h : ∃ w, fenchelConjugate (f + g ∘ ContinuousLinearMap.id ℝ H) u =
      fenchelConjugate f (u - ((ContinuousLinearMap.id ℝ H)†) w) + fenchelConjugate g w) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨u - w, ?_⟩
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_id', Function.comp_id, sub_sub_cancel] using hw

/-- **From attainment to the Attouch–Brézis formula**: if `dom f` and `dom g` are nonempty and every
`u` has some `w` with `(f + g)* u = f* w + g* (u - w)`, then `(f + g)* = f* □ g*`. -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_forall_exists_add
    (hf : (effectiveDomain f).Nonempty) (hg : (effectiveDomain g).Nonempty)
    (h : ∀ u, ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w)) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) := by
  ext u
  obtain ⟨w, hw⟩ := h u
  exact le_antisymm (fenchelConjugate_add_le_infimalConvolution hf hg u)
    (hw ▸ infimalConvolution_le _ _ u w)

/-- **Conjugate of a sum with a polyhedral term, with attainment**, more general than the case
`m = 2` of [R, Theorem 20.1][R]: for a convex `f` and a polyhedral `g` on a real Hilbert space, if
`dom g` contains a relative interior point of `dom f`, every `u` has some `w` with
`(f + g)* u = f* w + g* (u - w)`. In [R] the space is `ℝⁿ` and `f` is proper. -/
theorem exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun [CompleteSpace H] (hf : ConvexFun f)
    (hg : IsPolyhedralFun g)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ effectiveDomain g).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) :=
  exists_fenchelConjugate_add_eq_add_of_id
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun hf hg _
      (by simpa [inter_comm] using h) u)

/-- **Conjugate of a sum with a polyhedral term**, more general than the case `m = 2` of
[R, Theorem 20.1][R]: `(f + g)* = f* □ g*` for a convex `f` and a polyhedral `g` if `dom g` contains
a relative interior point of `dom f`; the infimal convolution is attained
(`ConvexAnalysis.exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun`). -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_isPolyhedralFun [CompleteSpace H]
    (hf : ConvexFun f) (hg : IsPolyhedralFun g)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ effectiveDomain g).Nonempty) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) :=
  fenchelConjugate_add_eq_infimalConvolution_of_forall_exists_add
    ((h.mono inter_subset_left).mono algebraicRelativeInterior_subset) (h.mono inter_subset_right)
    (exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun hf hg h)

/-- **Sum rule with a polyhedral term**, more general than the case of two functions in
[R, Theorem 23.8][R]: for a convex `f` and a polyhedral `g` on a real Hilbert space, if `dom g`
contains a relative interior point of `dom f`, then `∂(f + g) x = ∂f x + ∂g x` for every `x`. No
point of `dom f` has to be interior to `dom g`. In [R] the space is `ℝⁿ` and `f` is proper. -/
theorem subdifferential_add_of_isPolyhedralFun [CompleteSpace H] (hf : ConvexFun f)
    (hg : IsPolyhedralFun g)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ effectiveDomain g).Nonempty) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  have h' := subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun hf hg
    (ContinuousLinearMap.id ℝ H) (by simpa [inter_comm] using h) x
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', Function.comp_id,
    Set.image_id, id_eq] using h'

/-- **Conjugate of a sum of two polyhedral functions, with attainment**, more general than the case
of two polyhedral functions in [R, Theorem 20.1][R]: if `dom f` meets `dom g`, every `u` has some
`w` with `(f + g)* u = f* w + g* (u - w)`, on every real Hilbert space. -/
theorem exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun_of_isPolyhedralFun [CompleteSpace H]
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : (effectiveDomain f ∩ effectiveDomain g).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) :=
  exists_fenchelConjugate_add_eq_add_of_id
    (exists_fenchelConjugate_add_comp_eq_add_of_isPolyhedralFun_of_isPolyhedralFun hf hg _
      (by simpa [inter_comm] using h) u)

/-- **Conjugate of a sum of two polyhedral functions**, more general than the case of two polyhedral
functions in [R, Theorem 20.1][R]: `(f + g)* = f* □ g*` if `dom f` meets `dom g`, on every real
Hilbert space; the infimal convolution is attained. -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_isPolyhedralFun_of_isPolyhedralFun
    [CompleteSpace H] (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : (effectiveDomain f ∩ effectiveDomain g).Nonempty) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) :=
  fenchelConjugate_add_eq_infimalConvolution_of_forall_exists_add (h.mono inter_subset_left)
    (h.mono inter_subset_right)
    (exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun_of_isPolyhedralFun hf hg h)

/-- **Sum rule for two polyhedral functions**, more general than the case of two polyhedral
functions in [R, Theorem 23.8][R]: `∂(f + g) x = ∂f x + ∂g x` for every `x` if `dom f` meets
`dom g`, on every real Hilbert space. -/
theorem subdifferential_add_of_isPolyhedralFun_of_isPolyhedralFun [CompleteSpace H]
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : (effectiveDomain f ∩ effectiveDomain g).Nonempty) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  have h' := subdifferential_add_comp_continuousLinearMap_of_isPolyhedralFun_of_isPolyhedralFun hf
    hg (ContinuousLinearMap.id ℝ H) (by simpa [inter_comm] using h) x
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', Function.comp_id,
    Set.image_id, id_eq] using h'

/-- **Conjugate of a sum with relative interiors, with attainment**, the case `m = 2` of
[R, Theorem 16.4][R]: for convex `f` and `g` on a finite-dimensional space whose domains have a
common relative interior point, every `u` has some `w` with `(f + g)* u = f* w + g* (u - w)`. No
lower semicontinuity is needed, and unlike in [R] the functions may take the value `⊥`. -/
theorem exists_fenchelConjugate_add_eq_add_of_intrinsicInterior [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hg : ConvexFun g) (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) (u : H) :
    ∃ w, fenchelConjugate (f + g) u = fenchelConjugate f w + fenchelConjugate g (u - w) :=
  exists_fenchelConjugate_add_eq_add_of_id
    (exists_fenchelConjugate_add_comp_eq_add_of_intrinsicInterior hf hg _
      (by simpa [inter_comm] using h) u)

/-- **Conjugate of a sum with relative interiors**, the case `m = 2` of [R, Theorem 16.4][R]:
`(f + g)* = f* □ g*` for convex `f` and `g` on a finite-dimensional space whose domains have a
common relative interior point; the infimal convolution is attained. No lower semicontinuity is
needed. -/
theorem fenchelConjugate_add_eq_infimalConvolution_of_intrinsicInterior [FiniteDimensional ℝ H]
    (hf : ConvexFun f) (hg : ConvexFun g) (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) :=
  fenchelConjugate_add_eq_infimalConvolution_of_forall_exists_add
    ((h.mono inter_subset_left).mono intrinsicInterior_subset)
    ((h.mono inter_subset_right).mono intrinsicInterior_subset)
    (exists_fenchelConjugate_add_eq_add_of_intrinsicInterior hf hg h)

/-- **Sum rule in finite dimension**, more general than [BC, Corollary 16.48 (iv)][BC]: for convex
`f` and `g` on a finite-dimensional space whose domains have a common relative interior point,
`∂(f + g) x = ∂f x + ∂g x` for every `x` (the case of two functions in [R, Theorem 23.8][R]). [BC]
assumes that `f` and `g` are proper and lower semicontinuous. -/
theorem subdifferential_add_of_intrinsicInterior [FiniteDimensional ℝ H] (hf : ConvexFun f)
    (hg : ConvexFun g) (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) (x : H) :
    subdifferential (f + g) x = subdifferential f x + subdifferential g x := by
  have h' := subdifferential_add_comp_continuousLinearMap_of_intrinsicInterior hf hg
    (ContinuousLinearMap.id ℝ H) (by simpa [inter_comm] using h) x
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id', Function.comp_id,
    Set.image_id, id_eq] using h'

/-- **Subgradients on the relative interior of the domain** [Beck, Theorem 3.18][Beck],
[R, Theorem 23.4][R]: in finite dimension a convex `f` with `f x > ⊥` has a subgradient at every
relative interior point `x` of `dom f`; no lower semicontinuity is needed. -/
theorem ConvexFun.nonempty_subdifferential_of_mem_intrinsicInterior [FiniteDimensional ℝ H]
    {x : H} (hf : ConvexFun f) (hx : x ∈ intrinsicInterior ℝ (effectiveDomain f))
    (hbot : ⊥ < f x) : (subdifferential f x).Nonempty := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
    ⟨_, (EReal.coe_toReal (intrinsicInterior_subset hx).ne hbot.ne').symm⟩
  -- a multiplier for the equation `y = x`
  obtain ⟨φ, h⟩ := exists_linearMap_of_le_of_mem_algebraicRelativeInterior_image hf LinearMap.id
    (b := x) (p := r) (by simpa using
      Convex.intrinsicInterior_subset_algebraicRelativeInterior hf.convex_effectiveDomain hx)
    fun y hy ↦ by rw [show y = x from hy, hr]
  set v := (InnerProductSpace.toDual ℝ H).symm (LinearMap.toContinuousLinearMap φ)
  have hv : ∀ y, φ y = ⟪v, y⟫_ℝ := fun y ↦ by simp [v]
  refine ⟨-v, (hasSubgradientAt_iff_of_eq_coe hr).2 fun y ↦ ?_⟩
  have h1 := h y
  rw [LinearMap.id_apply, hv, real_inner_comm] at h1
  induction hy : f y with
  | bot => simp [hy] at h1
  | top => exact le_top
  | coe s =>
    rw [hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [EReal.coe_le_coe_iff, inner_neg_right]
    linarith

end Sum

/-! ### Finite sums -/

section FiniteSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} {s : Finset ι}
  {f : ι → H → EReal}

/-- From the conjugate of `f i + ∑ j ∈ t, f j` for `i ∉ t` to the conjugate of a finite sum. -/
private theorem exists_fenchelConjugate_sum_eq_sum_of_add (hs : s.Nonempty)
    (hadd : ∀ t ⊆ s, t.Nonempty → ∀ i ∈ s, i ∉ t → ∀ u, ∃ w,
      fenchelConjugate (f i + ∑ j ∈ t, f j) u =
        fenchelConjugate (f i) w + fenchelConjugate (∑ j ∈ t, f j) (u - w)) (u : H) :
    ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i) := by
  classical
  suffices h : ∀ t : Finset ι, t.Nonempty → t ⊆ s → ∀ u, ∃ v : ι → H, ∑ i ∈ t, v i = u ∧
      fenchelConjugate (∑ i ∈ t, f i) u = ∑ i ∈ t, fenchelConjugate (f i) (v i) from
    h s hs Subset.rfl u
  intro t ht
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i => exact fun _ u ↦ ⟨fun _ ↦ u, by simp⟩
  | cons i t hi ht ih =>
    intro hts u
    rw [Finset.cons_eq_insert, Finset.insert_subset_iff] at hts
    obtain ⟨w, hw⟩ := hadd t hts.2 ht i hts.1 hi u
    obtain ⟨v, hv, hv'⟩ := ih hts.2 (u - w)
    have hne : ∀ j ∈ t, Function.update v i w j = v j := fun j hj ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    refine ⟨Function.update v i w, ?_, ?_⟩
    · rw [Finset.sum_cons, Function.update_self, Finset.sum_congr rfl hne, hv, add_sub_cancel]
    · rw [Finset.sum_cons, Finset.sum_cons, Function.update_self, hw, hv']
      exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [hne j hj])

/-- **From the conjugate of a finite sum to its subdifferential**: if every `u` is a sum
`∑ i ∈ s, v i` with `(∑ i ∈ s, f i)* u = ∑ i ∈ s, (f i)* (v i)`, then
`∂(∑ i ∈ s, f i) x = ∑ i ∈ s, ∂(f i) x`: at a subgradient the Fenchel–Young inequalities of the
`f i` hold with equality. No convexity is needed. -/
theorem subdifferential_sum_eq_of_forall_exists_sum
    (h : ∀ u, ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i)) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x := by
  refine Subset.antisymm (fun u hu ↦ ?_) (subset_subdifferential_sum s f x)
  obtain ⟨v, rfl, hv⟩ := h u
  have hsum := hasSubgradientAt_iff_add_fenchelConjugate_eq.1 hu
  rw [hv, Finset.sum_apply, ← Finset.sum_add_distrib] at hsum
  -- all terms are real
  have hbot : ∀ i ∈ s, ⊥ < f i x + fenchelConjugate (f i) (v i) :=
    WithBot.bot_lt_sum_iff.1 (hsum ▸ EReal.bot_lt_coe _)
  have htop : ∀ i ∈ s, f i x + fenchelConjugate (f i) (v i) ≠ ⊤ := fun i hi ht ↦ by
    classical
    rw [← Finset.add_sum_erase s _ hi, ht, EReal.top_add_of_ne_bot] at hsum
    · exact EReal.coe_ne_top _ hsum.symm
    · exact (WithBot.bot_lt_sum_iff.2 fun j hj ↦ hbot j (Finset.mem_of_mem_erase hj)).ne'
  have hreal : ∀ i ∈ s, f i x + fenchelConjugate (f i) (v i) =
      ((f i x + fenchelConjugate (f i) (v i)).toReal : EReal) := fun i hi ↦
    (EReal.coe_toReal (htop i hi) (hbot i hi).ne').symm
  have hle : ∀ i ∈ s, ⟪x, v i⟫_ℝ ≤ (f i x + fenchelConjugate (f i) (v i)).toReal := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := EReal.bot_lt_add_iff.1 (hbot i hi)
    have hx : f i x < ⊤ := lt_top_iff_ne_top.2 fun ht ↦
      htop i hi (by rw [ht, EReal.top_add_of_ne_bot h2.ne'])
    have h3 := inner_le_add_fenchelConjugate h1 ⟨x, hx⟩ (v i)
    rwa [hreal i hi, EReal.coe_le_coe_iff] at h3
  rw [Finset.sum_congr rfl hreal, ← EReal.coe_finsetSum, EReal.coe_eq_coe_iff, inner_sum] at hsum
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum.symm
  refine Set.finsetSum_mem_finsetSum _ _ _ fun i hi ↦ ?_
  exact hasSubgradientAt_iff_add_fenchelConjugate_eq.2 ((hreal i hi).trans (by rw [heq i hi]))

/-- **Conjugate of a finite sum of polyhedral functions, with attainment**, the case `k = m` of
[R, Theorem 20.1][R] on a real Hilbert space: if the domains of the polyhedral functions `f i` have
a common point, every `u` is a sum `∑ v i` with `(∑ f i)* u = ∑ (f i)* (v i)`. -/
theorem exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun [CompleteSpace H] (hs : s.Nonempty)
    (hf : ∀ i ∈ s, IsPolyhedralFun (f i)) {x₀ : H} (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i))
    (u : H) : ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i) :=
  exists_fenchelConjugate_sum_eq_sum_of_add hs (fun t ht _ i hi _ ↦
    exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun_of_isPolyhedralFun (hf i hi)
      (by simpa only [Finset.sum_fn] using IsPolyhedralFun.sum fun j hj ↦ hf j (ht hj))
      ⟨x₀, hx₀ i hi, iInter_effectiveDomain_subset_effectiveDomain_sum
        (mem_iInter₂.2 fun j hj ↦ hx₀ j (ht hj))⟩) u

/-- **Sum rule for finitely many polyhedral functions**, the polyhedral case of
[R, Theorem 23.8][R] on a real Hilbert space: `∂(∑ f i) x = ∑ ∂(f i) x` for every `x` if the domains
of the polyhedral functions `f i` have a common point. -/
theorem subdifferential_sum_of_isPolyhedralFun [CompleteSpace H]
    (hf : ∀ i ∈ s, IsPolyhedralFun (f i)) {x₀ : H} (hx₀ : ∀ i ∈ s, x₀ ∈ effectiveDomain (f i))
    (x : H) : subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty, Finset.sum_empty, subdifferential_zero, Set.singleton_zero]
  exact subdifferential_sum_eq_of_forall_exists_sum
    (exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun hs hf hx₀) x

variable [FiniteDimensional ℝ H]

/-- A common relative interior point of the domains is one of the domain of the sum. -/
private theorem mem_intrinsicInterior_effectiveDomain_sum (hf : ∀ i ∈ s, ConvexFun (f i))
    (hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x) {x₀ : H}
    (hx₀ : ∀ i ∈ s, x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i))) :
    x₀ ∈ intrinsicInterior ℝ (effectiveDomain (∑ i ∈ s, f i)) := by
  have e : effectiveDomain (∑ i ∈ s, f i) = ⋂ i : s, effectiveDomain (f i) := by
    rw [effectiveDomain_sum hbot, iInter_subtype]
  have hx : x₀ ∈ ⋂ i : s, intrinsicInterior ℝ (effectiveDomain (f i)) :=
    mem_iInter.2 fun i ↦ hx₀ i i.2
  rwa [e, intrinsicInterior_iInter (fun i : s ↦ (hf i i.2).convex_effectiveDomain) ⟨x₀, hx⟩]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
/-- A sum over `s` of terms chosen by cases, split into the two cases. -/
private theorem sum_ite_eq_filter_not_add_filter {M : Type*} [AddCommMonoid M] (s : Finset ι)
    (p : ι → Prop) [DecidablePred p] (φ : ι → H → M) {v v' : ι → H} :
    ∑ i ∈ s, φ i (if p i then v' i else v i) =
      ∑ i ∈ s with ¬ p i, φ i (v i) + ∑ i ∈ s with p i, φ i (v' i) := by
  rw [← Finset.sum_filter_add_sum_filter_not s p, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_filter.1 hi).2]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_filter.1 hi).2]

/-- The conjugate of a finite sum for functions that never take the value `⊥`; the polyhedral and
the other terms are summed separately. -/
private theorem exists_fenchelConjugate_sum_eq_sum_of_bot_lt (hs : s.Nonempty)
    (hf : ∀ i ∈ s, ConvexFun (f i)) (hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x) {x₀ : H}
    (hx₀ : ∀ i ∈ s, IsPolyhedralFun (f i) ∧ x₀ ∈ effectiveDomain (f i) ∨
      x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i))) (u : H) :
    ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i) := by
  classical
  set P := s.filter fun i ↦ IsPolyhedralFun (f i)
  set N := s.filter fun i ↦ ¬ IsPolyhedralFun (f i)
  have hP : ∀ i ∈ P, i ∈ s ∧ IsPolyhedralFun (f i) := fun i hi ↦ Finset.mem_filter.1 hi
  have hN : ∀ i ∈ N, i ∈ s ∧ ¬ IsPolyhedralFun (f i) := fun i hi ↦ Finset.mem_filter.1 hi
  have hx₀P : ∀ i ∈ P, x₀ ∈ effectiveDomain (f i) := fun i hi ↦
    (hx₀ i (hP i hi).1).elim And.right fun h ↦ intrinsicInterior_subset h
  have hx₀N : ∀ i ∈ N, x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i)) := fun i hi ↦
    (hx₀ i (hN i hi).1).elim (fun h ↦ absurd h.1 (hN i hi).2) id
  have hPsum := fun hne u ↦ exists_fenchelConjugate_sum_eq_sum_of_isPolyhedralFun (s := P) hne
    (fun i hi ↦ (hP i hi).2) hx₀P u
  have hNsum := fun hne u ↦ exists_fenchelConjugate_sum_eq_sum_of_add (s := N) (f := f) hne
    (fun t ht _ i hi _ ↦ exists_fenchelConjugate_add_eq_add_of_intrinsicInterior
      (hf i (hN i hi).1)
      (ConvexFun.sum (fun j hj ↦ hf j (hN j (ht hj)).1) fun j hj ↦ hbot j (hN j (ht hj)).1)
      ⟨x₀, hx₀N i hi, mem_intrinsicInterior_effectiveDomain_sum
        (fun j hj ↦ hf j (hN j (ht hj)).1) (fun j hj ↦ hbot j (hN j (ht hj)).1)
        fun j hj ↦ hx₀N j (ht hj)⟩) u
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · have : N = s := Finset.filter_true_of_mem fun i hi h ↦
      Finset.notMem_empty i (hPe ▸ Finset.mem_filter.2 ⟨hi, h⟩)
    exact this ▸ hNsum (this ▸ hs) u
  rcases N.eq_empty_or_nonempty with hNe | hNne
  · have : P = s := Finset.filter_true_of_mem fun i hi ↦ by
      by_contra h
      exact Finset.notMem_empty i (hNe ▸ Finset.mem_filter.2 ⟨hi, h⟩)
    exact this ▸ hPsum (this ▸ hs) u
  -- one polyhedral function and one with a relative interior point
  have hsplit : ∑ i ∈ s, f i = ∑ i ∈ N, f i + ∑ i ∈ P, f i := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not s _ f).symm
  have hNc : ConvexFun (∑ i ∈ N, f i) :=
    ConvexFun.sum (fun i hi ↦ hf i (hN i hi).1) fun i hi ↦ hbot i (hN i hi).1
  obtain ⟨w, hw⟩ := exists_fenchelConjugate_add_eq_add_of_isPolyhedralFun (g := ∑ i ∈ P, f i) hNc
    (by simpa only [Finset.sum_fn] using IsPolyhedralFun.sum fun i hi ↦ (hP i hi).2)
    ⟨x₀, Convex.intrinsicInterior_subset_algebraicRelativeInterior hNc.convex_effectiveDomain
      (mem_intrinsicInterior_effectiveDomain_sum (fun i hi ↦ hf i (hN i hi).1)
        (fun i hi ↦ hbot i (hN i hi).1) hx₀N),
      iInter_effectiveDomain_subset_effectiveDomain_sum (mem_iInter₂.2 hx₀P)⟩ u
  obtain ⟨v, hv, hv'⟩ := hNsum hNne w
  obtain ⟨v', hv1, hv1'⟩ := hPsum hPne (u - w)
  refine ⟨fun i ↦ if IsPolyhedralFun (f i) then v' i else v i, ?_, ?_⟩
  · rw [sum_ite_eq_filter_not_add_filter s _ (fun _ y ↦ y), hv, hv1, add_sub_cancel]
  · rw [sum_ite_eq_filter_not_add_filter s _ (fun i y ↦ fenchelConjugate (f i) y), hsplit, hw, hv',
      hv1']

/-- **Conjugate of a finite sum with polyhedral terms, with attainment** [R, Theorem 20.1][R]: let
`f i`, `i ∈ s`, be finitely many convex functions on a finite-dimensional space, and let a point
`x₀` lie in the domain of each polyhedral `f i` and in the relative interior of the domain of every
other `f i`. Then every `u` is a sum `∑ v i` with `(∑ f i)* u = ∑ (f i)* (v i)`, so the infimal
convolution of the conjugates is attained. Without polyhedral terms this is the part of
[R, Theorem 16.4][R] on relative interiors. In [R] the `f i` are proper, which is not needed. -/
theorem exists_fenchelConjugate_sum_eq_sum (hs : s.Nonempty) (hf : ∀ i ∈ s, ConvexFun (f i))
    {x₀ : H}
    (hx₀ : ∀ i ∈ s, IsPolyhedralFun (f i) ∧ x₀ ∈ effectiveDomain (f i) ∨
      x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i))) (u : H) :
    ∃ v : ι → H, ∑ i ∈ s, v i = u ∧
      fenchelConjugate (∑ i ∈ s, f i) u = ∑ i ∈ s, fenchelConjugate (f i) (v i) := by
  classical
  by_cases hbot : ∀ i ∈ s, ∀ x, ⊥ < f i x
  · exact exists_fenchelConjugate_sum_eq_sum_of_bot_lt hs hf hbot hx₀ u
  -- a term with the value `⊥` makes both sides `⊤`
  push Not at hbot
  obtain ⟨i, hi, y, hy⟩ := hbot
  rw [le_bot_iff] at hy
  refine ⟨Pi.single i u, by rw [Finset.sum_pi_single', ite_eq_left hi], ?_⟩
  have h1 : (∑ j ∈ s, f j) y = ⊥ := by
    rw [Finset.sum_apply, ← Finset.add_sum_erase s _ hi, hy, EReal.bot_add]
  rw [fenchelConjugate_eq_top_of_eq_bot h1, ← Finset.add_sum_erase s _ hi,
    fenchelConjugate_eq_top_of_eq_bot hy, EReal.top_add_of_ne_bot]
  refine (WithBot.bot_lt_sum_iff.2 fun j hj ↦ bot_lt_fenchelConjugate (x := x₀) ?_ _).ne'
  exact (hx₀ j (Finset.mem_of_mem_erase hj)).elim And.right fun h ↦ intrinsicInterior_subset h

/-- **Sum rule for finitely many functions with polyhedral terms** [R, Theorem 23.8][R]: let `f i`,
`i ∈ s`, be finitely many convex functions on a finite-dimensional space, and let a point `x₀` lie
in the domain of each polyhedral `f i` and in the relative interior of the domain of every other
`f i`. Then `∂(∑ f i) x = ∑ ∂(f i) x` for every `x`. In [R] the `f i` are proper; if one of them
takes the value `⊥`, both sides are empty. -/
theorem subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior
    (hf : ∀ i ∈ s, ConvexFun (f i)) {x₀ : H}
    (hx₀ : ∀ i ∈ s, IsPolyhedralFun (f i) ∧ x₀ ∈ effectiveDomain (f i) ∨
      x₀ ∈ intrinsicInterior ℝ (effectiveDomain (f i))) (x : H) :
    subdifferential (∑ i ∈ s, f i) x = ∑ i ∈ s, subdifferential (f i) x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.sum_empty, Finset.sum_empty, subdifferential_zero, Set.singleton_zero]
  exact subdifferential_sum_eq_of_forall_exists_sum
    (exists_fenchelConjugate_sum_eq_sum hs hf hx₀) x

/-- **Sum rule for finitely many functions in finite dimension**, more general than
[BC, Corollary 16.50 (v)][BC]: for convex `f 0, …, f (m - 1)` on a finite-dimensional space whose
domains have a common relative interior point, `∂(∑ i < m, f i) x = ∑ i < m, ∂(f i) x` for every
`x`. [BC] assumes that the `f i` are proper and lower semicontinuous. -/
theorem subdifferential_sum_range_of_intrinsicInterior {f : ℕ → H → EReal} {m : ℕ}
    (hf : ∀ i < m, ConvexFun (f i))
    (h : (⋂ i < m, intrinsicInterior ℝ (effectiveDomain (f i))).Nonempty) (x : H) :
    subdifferential (∑ i ∈ Finset.range m, f i) x =
      ∑ i ∈ Finset.range m, subdifferential (f i) x := by
  obtain ⟨z, hz⟩ := h
  exact subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior
    (fun i hi ↦ hf i (Finset.mem_range.1 hi))
    (fun i hi ↦ .inr (mem_iInter₂.1 hz i (Finset.mem_range.1 hi))) x

/-- **Sum rule for a finite family in finite dimension**, the part of [R, Theorem 23.8][R] on
relative interiors: for convex functions `f i`, `i` in a finite type, whose domains have a common
relative interior point, `∂(∑ i, f i) x = ∑ i, ∂(f i) x`.
`ConvexAnalysis.subdifferential_sum_range_of_intrinsicInterior` is the form for a sequence, and
`ConvexAnalysis.subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior` allows polyhedral
terms with a weaker condition. -/
theorem subdifferential_sum_univ_of_intrinsicInterior [Fintype ι] (hf : ∀ i, ConvexFun (f i))
    (h : (⋂ i, intrinsicInterior ℝ (effectiveDomain (f i))).Nonempty) (x : H) :
    subdifferential (∑ i, f i) x = ∑ i, subdifferential (f i) x := by
  obtain ⟨z, hz⟩ := h
  exact subdifferential_sum_of_isPolyhedralFun_or_mem_intrinsicInterior (fun i _ ↦ hf i)
    (fun i _ ↦ .inr (mem_iInter.1 hz i)) x

end FiniteSum

end ConvexAnalysis
