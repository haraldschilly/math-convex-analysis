/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.FenchelRockafellar
public import ConvexAnalysis.PolyhedralFunction
public import ConvexAnalysis.PolyhedralSeparation

/-!
# Exact duality with polyhedral terms

Lagrange multipliers for affine constraints, and Fenchel–Rockafellar duality with dual attainment
for `f + g ∘ A`, without interior points and without lower semicontinuity, under four
qualifications:

* (a) `g` is polyhedral, and `dom g` contains a relative interior point of `A (dom f)`;
* (b) `f` and `g` are polyhedral, and `dom g` meets `A (dom f)`;
* (c) `f` and `g` are convex, `K` has finite dimension, and the relative interiors of `dom g` and
  `A (dom f)` meet;
* (d) `f` is polyhedral, `g` is convex, `K` has finite dimension, and `A (dom f)` contains a
  relative interior point of `dom g`.

In (a) and (b), `f : H → EReal` and `g : K → EReal` live on arbitrary real Hilbert spaces. The names
end in `_of_isPolyhedralFun`, `_of_isPolyhedralFun_of_isPolyhedralFun`, `_of_intrinsicInterior` and
`_of_isPolyhedralFun_left`. Conjugates, subdifferentials and finite sums are in
`ConvexAnalysis.PolyhedralCalculus`, optimality conditions under affine constraints and normal cones
in `ConvexAnalysis.PolyhedralOptimality`.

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
  `ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun` and the three
  other forms ([BC, Fact 15.25][BC] and [R, Corollary 31.2.1][R]), and the zero duality gap
  (`ConvexAnalysis.iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun`).
* **Fenchel duality** [R, Theorem 31.1][R], the case `A = id`:
  `ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_of_isPolyhedralFun` and its two
  companions; (d) is (a) with `f` and `g` exchanged here.
* `ConvexAnalysis.ConvexFun.eq_bot_of_mem_algebraicRelativeInterior`: a convex function with the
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
applied to `f x + g z` under the equation `A x = z`, and (d) is (a) for the functions `g z` and
`f x + ι_{A x = z}` of `(x, z)`. So each qualification needs one theorem of its own, an affine
sandwich (`ConvexAnalysis.exists_affine_sandwich_of_isPolyhedralFun` and its three companions). The
steps from there to duality, conjugates and subdifferentials are shared with the continuity form and
the `sri` form
(`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich`,
`ConvexAnalysis.exists_fenchelConjugate_add_comp_eq_add_of_exists_dual`,
`ConvexAnalysis.subdifferential_add_comp_eq_of_forall_exists_add`).

The relative interior in (a) is `ConvexAnalysis.algebraicRelativeInterior`, the notion of
[BC, Definition 6.9][BC], which needs no topology; it contains `intrinsicInterior ℝ` and equals it
in finite dimension. An interior point of the domain is one by
`ConvexAnalysis.interior_subset_algebraicRelativeInterior`, and for real-valued `f` every point is
one (`ConvexAnalysis.algebraicRelativeInterior_effectiveDomain_coe`). Values `⊥` are allowed. If the
primal value is `⊥`, weak duality gives the claims; otherwise `f > ⊥`, and in (c) and (d) also
`g > ⊥`, by [R, Theorem 7.2][R].

[BC] derives Fact 15.25 from [R, Theorem 31.1][R], which it applies on `K` to `g` and the function
`y ↦ inf {f x | A x = y}`. It assumes that `K` has finite dimension, in part (ii) also `H`, and that
`f` is proper and lower semicontinuous, but its argument does not use the lower semicontinuity, and
condition (a) of [R, Theorem 31.1][R] has no such hypothesis either; for `f + g` in finite dimension
see also [R, Theorems 20.1 and 23.8][R]. What goes beyond this argument is that `K`, and in part
(ii) `H`, may have infinite dimension, and that `f` may take the value `⊥` in part (i).

[R, Theorem 31.1][R] has, for polyhedral `g`, also a dual condition (b) that gives primal
attainment, with the remark that its closedness assumption is superfluous. That holds for the
polyhedral function, which is closed anyway, but not for the other one: on `ℝ` let `f 0 = 1`,
`f x = 0` for `x > 0` and `f x = ⊤` for `x < 0`, and let `g` be the indicator function of `{0}`;
then the primal value is `1` and the dual value `0`. The dual conditions are in
`ConvexAnalysis.PolyhedralDualQualification`.

Mathlib (master, 2026-12-27) has no conjugates or subdifferentials of extended-valued functions. The
open pull request #47864 proposes the Fenchel–Moreau theorem and subdifferentials, without
qualification conditions. ReasBook has [R, Theorems 20.1, 31.1][R] with their polyhedral cases for
proper functions on `Fin n → ℝ`, and TauCeti duality and sum rules with relative interiors, without
a polyhedral case. No code is taken from them.

## References

* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Theorems 7.2, 20.1,
  23.8, 31.1 and Corollaries 28.2.2, 31.2.1.
* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Definition 6.9, Theorem 15.23, Proposition 15.24 and
  Fact 15.25.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorem 4.15.

## Tags

polyhedral function, Fenchel–Rockafellar duality, Fenchel duality, qualification condition, relative
interior, Lagrange multiplier, affine constraints, duality gap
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
    (hg : IsPolyhedralFun g) (A : E →ₗ[ℝ] K)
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
  refine exists_affine_sandwich_of_multipliers A hx₀ hab ?_
  obtain ⟨lam, hlam, key⟩ := hF.exists_lagrangeMultipliers_of_le
    (Sum.elim (fun i ↦ (a i : K →ₗ[ℝ] ℝ) ∘ₗ A ∘ₗ LinearMap.fst ℝ E ℝ -
        LinearMap.snd ℝ E ℝ)
      fun j ↦ (c j : K →ₗ[ℝ] ℝ) ∘ₗ A ∘ₗ LinearMap.fst ℝ E ℝ) (Sum.elim b d)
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

/-- **Affine sandwich with a polyhedral `f`**: the conclusion of
`ConvexAnalysis.exists_affine_sandwich_of_isPolyhedralFun` holds for a polyhedral `f` and a convex
`g` on a finite-dimensional space if `A (dom f)` contains a relative interior point of `dom g`. It
is that theorem for the convex function `(x, z) ↦ g z` and the polyhedral function
`f x + ι_{A x = z}`; since the inequalities of a polyhedral function are continuous, `A` is
continuous here. -/
theorem exists_affine_sandwich_of_isPolyhedralFun_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} [FiniteDimensional ℝ K] (hf : IsPolyhedralFun f)
    (hg : ConvexFun g) (A : E →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ A '' effectiveDomain f).Nonempty) {p : ℝ}
    (hp : ∀ x, (p : EReal) ≤ f x + g (A x)) :
    ∃ (w : K →L[ℝ] ℝ) (β : ℝ), (∀ z, ((β + w z : ℝ) : EReal) ≤ g z) ∧
      ∀ x, ((p - β - w (A x) : ℝ) : EReal) ≤ f x := by
  obtain ⟨_, hz₀, x₀, hx₀, rfl⟩ := h
  set e := Module.finBasis ℝ K
  -- the graph of `A` is given by finitely many equations
  set G : Set (E × K) := {q | (∀ j : Empty, (0 : E × K →L[ℝ] ℝ) q ≤ 0) ∧
    ∀ i, (LinearMap.toContinuousLinearMap (e.coord i) ∘L
      (A ∘L ContinuousLinearMap.fst ℝ E K - ContinuousLinearMap.snd ℝ E K)) q = 0}
  have hG : ∀ q : E × K, q ∈ G ↔ A q.1 = q.2 := fun q ↦ by
    have h1 : q ∈ G ↔ ∀ i, e.coord i (A q.1 - q.2) = 0 := by simp [G]
    rw [h1, e.forall_coord_eq_zero_iff, sub_eq_zero]
  have hF : IsPolyhedralFun fun q : E × K ↦ f q.1 + convexIndicator G q :=
    (hf.comp (ContinuousLinearMap.fst ℝ E K)).add (isPolyhedralFun_convexIndicator_of_eq _ _ _ _)
  have hdom : effectiveDomain (fun q : E × K ↦ g q.2) = univ ×ˢ effectiveDomain g := by
    ext q
    simp [mem_effectiveDomain]
  obtain ⟨w, β, h1, h2⟩ := exists_affine_sandwich_of_isPolyhedralFun (p := p)
    (hg.comp_linearMap (LinearMap.snd ℝ E K)) hF LinearMap.id
    ⟨(x₀, A x₀), by simpa [mem_effectiveDomain, (hG (x₀, A x₀)).2 rfl] using hx₀, by
      have hC := hg.convex_effectiveDomain
      obtain ⟨h3, h4⟩ := (Convex.mem_algebraicRelativeInterior_iff hC).1
        (Convex.intrinsicInterior_subset_algebraicRelativeInterior hC hz₀)
      rw [LinearMap.id_coe, image_id]
      refine hdom ▸ (Convex.mem_algebraicRelativeInterior_iff (convex_univ.prod hC)).2
        ⟨⟨mem_univ _, h3⟩, fun q hq ↦ ?_⟩
      obtain ⟨t, ht, hm⟩ := h4 q.2 hq.2
      exact ⟨t, ht, mem_univ _, hm⟩⟩ fun q ↦ by
    by_cases hq : q ∈ G
    · have h3 := hp q.1
      rw [(hG q).1 hq, add_comm] at h3
      simpa [hq] using h3
    · simp only [LinearMap.id_apply, convexIndicator_of_notMem hq,
        EReal.add_top_of_ne_bot (hf.bot_lt q.1).ne']
      by_cases hgq : g q.2 = ⊥
      · -- `g` is `⊥` at the relative interior point `A x₀` as well
        have h3 := hp x₀
        rw [hg.eq_bot_of_mem_algebraicRelativeInterior hgq
          (Convex.intrinsicInterior_subset_algebraicRelativeInterior hg.convex_effectiveDomain hz₀),
          EReal.add_bot] at h3
        exact absurd h3 (EReal.bot_lt_coe p).not_ge
      · exact le_top.trans_eq (EReal.add_top_of_ne_bot hgq).symm
  simp only [LinearMap.id_apply] at h2
  have hw : ∀ x z, w (x, z) = w (x, 0) + w (0, z) := fun x z ↦ by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  -- the functional does not depend on `x`
  have hw0 : ∀ x, w (x, 0) = 0 := fun x ↦ by
    obtain ⟨t, ht⟩ := mem_effectiveDomain_iff_exists_le.1 (intrinsicInterior_subset hz₀)
    by_contra hne
    have h3 := (h2 (((p - β - w (0, A x₀) - t - 1) / w (x, 0)) • x, A x₀)).trans ht
    have h4 : w (((p - β - w (0, A x₀) - t - 1) / w (x, 0)) • x, 0) =
        p - β - w (0, A x₀) - t - 1 := by
      rw [show ((((p - β - w (0, A x₀) - t - 1) / w (x, 0)) • x, 0) : E × K) =
        ((p - β - w (0, A x₀) - t - 1) / w (x, 0)) • (x, 0) by simp, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hne]
    rw [EReal.coe_le_coe_iff, hw, h4] at h3
    linarith
  refine ⟨-(w ∘L ContinuousLinearMap.inr ℝ E K), p - β, fun z ↦ ?_, fun x ↦ ?_⟩
  · have h3 := h2 (0, z)
    simpa [sub_eq_add_neg] using h3
  · have h3 := h1 (x, A x)
    rw [hw, hw0, zero_add, convexIndicator_of_mem ((hG _).2 rfl), add_zero] at h3
    simpa using h3

end Sandwich

/-! ### Fenchel–Rockafellar duality -/

section Duality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {f : H → EReal} {g : K → EReal}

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

variable [CompleteSpace H]

section Polyhedral

variable [CompleteSpace K]

/-- **Strong Fenchel–Rockafellar duality with a polyhedral term**, more general than
[BC, Fact 15.25 (i)][BC]: for a convex `f`, a polyhedral `g` and a bounded linear map `A` between
real Hilbert spaces, if `dom g` contains a relative interior point of `A (dom f)`, some `w` attains
the primal value in the dual problem: `-f* (A† w) - g* (-w) = inf_x f x + g (A x)`. [BC] assumes
that `K` has finite dimension and that `f` is proper and lower semicontinuous; none of this is
needed. On `ℝⁿ` it is the addition on polyhedral functions to condition (a) of
[R, Corollary 31.2.1][R], which is stated there with its proof omitted. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun (hf : ConvexFun f)
    (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨_, hz, hri⟩ := id h
  obtain ⟨x₀, hx₀, rfl⟩ := algebraicRelativeInterior_subset hri
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich A hx₀ hz fun _ hp ↦
    exists_inner_of_exists_clm A (exists_affine_sandwich_of_isPolyhedralFun hf hg A h hp)

/-- **Zero duality gap with a polyhedral term**: the dual value equals the primal value,
`sup_w -f* (A† w) - g* (-w) = inf_x f x + g (A x)`, under the hypotheses of
`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun`. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun
    (hf : ConvexFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ algebraicRelativeInterior (A '' effectiveDomain f)).Nonempty) :
    ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) :=
  iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists A
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun
      hf hg A h)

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

/-- **Zero duality gap for two polyhedral functions**: the dual value equals the primal value,
`sup_w -f* (A† w) - g* (-w) = inf_x f x + g (A x)`, under the hypotheses of
`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun`. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun
    (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g) (A : H →L[ℝ] K)
    (h : (effectiveDomain g ∩ A '' effectiveDomain f).Nonempty) :
    ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) :=
  iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists A
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun
      hf hg A h)

end Polyhedral

section IntrinsicInterior

variable [FiniteDimensional ℝ K]

/-- **Strong Fenchel–Rockafellar duality with relative interiors**, more general than
[R, Corollary 31.2.1 (a)][R] and than [BC, Theorem 15.23][BC] under the condition (viii) of
[BC, Proposition 15.24][BC]: for convex `f` and `g`, with `g` on a finite-dimensional space, and a
bounded linear map `A`, if the relative interiors of `dom g` and `A (dom f)` meet, some `w` attains
the primal value in the dual problem: `-f* (A† w) - g* (-w) = inf_x f x + g (A x)`. Neither `f` nor
`g` need be proper or lower semicontinuous, which both books assume; [R] works on `ℝⁿ`, while `H`
may have infinite dimension here and in [BC]. -/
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

/-- **Zero duality gap with relative interiors**: the dual value equals the primal value,
`sup_w -f* (A† w) - g* (-w) = inf_x f x + g (A x)`, under the hypotheses of
`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior`. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior
    (hf : ConvexFun f) (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩
      intrinsicInterior ℝ (A '' effectiveDomain f)).Nonempty) :
    ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) :=
  iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists A
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior
      hf hg A h)

/-- **Strong Fenchel–Rockafellar duality with a polyhedral `f`**: for a polyhedral `f`, a convex `g`
on a finite-dimensional space and a bounded linear map `A`, if `A (dom f)` contains a relative
interior point of `dom g`, some `w` attains the primal value in the dual problem:
`-f* (A† w) - g* (-w) = inf_x f x + g (A x)`. On `ℝⁿ` it is the other half of the addition on
polyhedral functions to condition (a) of [R, Corollary 31.2.1][R], which is stated there with its
proof omitted. It does not follow from
`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun`, since `f` and
`g` cannot be exchanged in `f + g ∘ A`. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_left
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ A '' effectiveDomain f).Nonempty) :
    ∃ w : K, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) := by
  obtain ⟨_, hz, x₀, hx₀, rfl⟩ := id h
  exact exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists_sandwich A hx₀
    (intrinsicInterior_subset hz) fun _ hp ↦
      exists_inner_of_exists_clm A (exists_affine_sandwich_of_isPolyhedralFun_left hf hg A h hp)

/-- **Zero duality gap with a polyhedral `f`**: the dual value equals the primal value,
`sup_w -f* (A† w) - g* (-w) = inf_x f x + g (A x)`, under the hypotheses of
`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_left`. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_left
    (hf : IsPolyhedralFun f) (hg : ConvexFun g) (A : H →L[ℝ] K)
    (h : (intrinsicInterior ℝ (effectiveDomain g) ∩ A '' effectiveDomain f).Nonempty) :
    ⨆ w, -fenchelConjugate f ((A†) w) - fenchelConjugate g (-w) = ⨅ x, f x + g (A x) :=
  iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_exists A
    (exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_left
      hf hg A h)

end IntrinsicInterior

/-! #### Fenchel duality, the case `A = id` -/

section Fenchel

variable {f g : K → EReal}

/-- **Fenchel duality with a polyhedral term**, part of [R, Theorem 31.1][R] (condition (a) with one
polyhedral function): for a convex `f` and a polyhedral `g` on a real Hilbert space, if `dom g`
contains a relative interior point of `dom f`, some `w` attains `-f* w - g* (-w) = inf_x f x + g x`.
In [R] the space is `ℝⁿ` and `f` is proper; the difference of a convex and a concave function there
is a sum here. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_of_isPolyhedralFun
    [CompleteSpace K] (hf : ConvexFun f) (hg : IsPolyhedralFun g)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ effectiveDomain g).Nonempty) :
    ∃ w : K, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
    exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun
      hf hg (ContinuousLinearMap.id ℝ K) (by simpa [inter_comm] using h)

/-- **Fenchel duality with a polyhedral term**, zero gap:
`sup_w -f* w - g* (-w) = inf_x f x + g x`, under the hypotheses of
`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_of_isPolyhedralFun`. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_of_isPolyhedralFun
    [CompleteSpace K] (hf : ConvexFun f) (hg : IsPolyhedralFun g)
    (h : (algebraicRelativeInterior (effectiveDomain f) ∩ effectiveDomain g).Nonempty) :
    ⨆ w, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
    iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun
      hf hg (ContinuousLinearMap.id ℝ K) (by simpa [inter_comm] using h)

/-- **Fenchel duality for two polyhedral functions**, part of [R, Theorem 31.1][R] (condition (a)
with two polyhedral functions), here on every real Hilbert space: if `dom f` meets `dom g`, some `w`
attains `-f* w - g* (-w) = inf_x f x + g x`. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_of_isPolyhedralFun_of_isPolyhedralFun
    [CompleteSpace K] (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : (effectiveDomain f ∩ effectiveDomain g).Nonempty) :
    ∃ w : K, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
    exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun
      hf hg (ContinuousLinearMap.id ℝ K) (by simpa [inter_comm] using h)

/-- **Fenchel duality for two polyhedral functions**, zero gap:
`sup_w -f* w - g* (-w) = inf_x f x + g x`, under the hypotheses of
`exists_neg_fenchelConjugate_sub_eq_iInf_add_of_isPolyhedralFun_of_isPolyhedralFun`. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_of_isPolyhedralFun_of_isPolyhedralFun
    [CompleteSpace K] (hf : IsPolyhedralFun f) (hg : IsPolyhedralFun g)
    (h : (effectiveDomain f ∩ effectiveDomain g).Nonempty) :
    ⨆ w, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
    iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun_of_isPolyhedralFun
      hf hg (ContinuousLinearMap.id ℝ K) (by simpa [inter_comm] using h)

/-- **Fenchel duality with relative interiors** [Beck, Theorem 4.15][Beck], part of
[R, Theorem 31.1][R] (condition (a)): for convex `f` and `g` on a finite-dimensional space whose
domains have a common relative interior point, some `w` attains
`-f* w - g* (-w) = inf_x f x + g x`. In both books `f` and `g` are proper. -/
theorem exists_neg_fenchelConjugate_sub_eq_iInf_add_of_intrinsicInterior
    [FiniteDimensional ℝ K] (hf : ConvexFun f) (hg : ConvexFun g)
    (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) :
    ∃ w : K, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
    exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior
      hf hg (ContinuousLinearMap.id ℝ K) (by simpa [inter_comm] using h)

/-- **Fenchel duality with relative interiors**, zero gap:
`sup_w -f* w - g* (-w) = inf_x f x + g x`, under the hypotheses of
`ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_of_intrinsicInterior`. -/
theorem iSup_neg_fenchelConjugate_sub_eq_iInf_add_of_intrinsicInterior
    [FiniteDimensional ℝ K] (hf : ConvexFun f) (hg : ConvexFun g)
    (h : (intrinsicInterior ℝ (effectiveDomain f) ∩
      intrinsicInterior ℝ (effectiveDomain g)).Nonempty) :
    ⨆ w, -fenchelConjugate f w - fenchelConjugate g (-w) = ⨅ x, f x + g x := by
  simpa only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] using
    iSup_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_intrinsicInterior
      hf hg (ContinuousLinearMap.id ℝ K) (by simpa [inter_comm] using h)

end Fenchel

end Duality

end ConvexAnalysis
