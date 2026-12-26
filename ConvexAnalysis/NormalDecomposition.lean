/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.FenchelMoreau
public import ConvexAnalysis.Prox

/-!
# Normal decompositions and invariant functions

Functions of a matrix that depend on its eigenvalues or singular values only are treated here in an
abstract form: `γ : V → E` assigns to a point `X` of a real inner product space `V` (a matrix) its
representative `γ X` in a smaller space `E` (the ordered eigenvalues), and a function on `V` is
`X ↦ f (γ X)`, where `f` is invariant under a set `G` of orthogonal maps of `E` (the permutations).
Conjugates, subgradients, proximal points and convexity of `f ∘ γ` are read off from those of `f`.
`SpectralFunction.lean` applies this to eigenvalues of symmetric matrices, and
`SingularValueFunction.lean` to singular values, so each result has one proof.

## Main definitions

* `ConvexAnalysis.IsNormalDecomposition γ 𝒟 G K`: the properties of `γ` that the results need. The
  maps `D ∈ 𝒟` are linear isometries `E → V` (`v ↦ U diag(v) Uᵀ` for orthogonal `U`), and `K` is the
  set of ordered vectors.

## Main statements

* `ConvexAnalysis.fenchelConjugate_apply_linearIsometryEquiv`: the conjugate of a function
  invariant under an orthogonal map is invariant under it.

For a normal decomposition:

* `ConvexAnalysis.IsNormalDecomposition.inner_le_inner`: the **trace inequality**
  `⟪X, Y⟫ ≤ ⟪γ X, γ Y⟫`, and `ConvexAnalysis.IsNormalDecomposition.inner_eq_iff`: equality holds iff
  one `D ∈ 𝒟` decomposes both `X` and `Y`.
* `ConvexAnalysis.IsNormalDecomposition.norm_sub_le`: `γ` is nonexpansive.
* `ConvexAnalysis.IsNormalDecomposition.fenchelConjugate_comp`: `(f ∘ γ)* = f* ∘ γ`.
* `ConvexAnalysis.IsNormalDecomposition.convexFun_comp_iff`,
  `ConvexAnalysis.IsNormalDecomposition.lowerSemicontinuous_comp_iff`,
  `ConvexAnalysis.IsNormalDecomposition.isProper_comp_iff`: `f ∘ γ` is convex, lower semicontinuous
  or proper iff `f` is.
* `ConvexAnalysis.IsNormalDecomposition.hasSubgradientAt_comp_iff`: the subgradients of `f ∘ γ`.
* `ConvexAnalysis.IsNormalDecomposition.isProxAt_comp_iff_exists`,
  `ConvexAnalysis.IsNormalDecomposition.isProxAt_comp_iff`: all proximal points of `f ∘ γ`, also for
  nonconvex `f`; `ConvexAnalysis.IsNormalDecomposition.isProxAt_comp_apply_iff`: those for a given
  `D ∈ 𝒟`; and `ConvexAnalysis.IsNormalDecomposition.prox_comp_apply`: the proximal operator
  for convex `f`.
* `ConvexAnalysis.IsNormalDecomposition.exists_seminorm`: `Φ ∘ γ` is a seminorm if `Φ` is an
  invariant seminorm.

## Implementation notes

**Sources.** The abstract setting is due to Lewis, who calls it a normal decomposition system
[Lewis1996b]; there `γ` maps into the space itself and a group acts on it. The form with two spaces
is close to the metric reductions of
[DrusvyatskiyPaquette2018, Appendix A][DrusvyatskiyPaquette2018], where the formulas for proximal
points and subgradients are proved for nonconvex `f`. The conditions of `IsNormalDecomposition` are
chosen so that they are short to check for matrices: the trace inequality is asked for ordered
vectors only, and that `γ (D x)` is `x` in order is derived.

**Convexity.** [Beck, Theorems 7.17, 7.28][Beck] derive convexity from the biconjugate and so for
proper closed functions. `convexFun_comp_iff` needs neither: the vector `D† X` is a convex
combination of the vectors `g⁻¹ (γ X)`, `g ∈ G` (`adjoint_apply_mem_convexHull`, for matrices a
theorem of Schur), so `f (D† X) ≤ f (γ X)`. This is Davis' theorem [Davis1957] for spectral
functions; here `G` is finite.

**Equality.** `inner_eq_iff` decomposes `X + Y` and shows that the same `D` decomposes `X` and `Y`;
no simultaneous diagonalization of commuting matrices is used.

**Mathlib** has no results of this kind (searched on 2026-12-26, also in open pull requests).

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 7.
* [C. Davis, *All convex invariant functions of hermitian matrices*][Davis1957], Arch. Math. 8
  (1957).
* [D. Drusvyatskiy, C. Paquette, *Variational analysis of spectral functions
  simplified*][DrusvyatskiyPaquette2018], J. Convex Anal. 25 (2018), arXiv:1506.05170.
* [A. S. Lewis, *Group invariance and convex matrix analysis*][Lewis1996b], SIAM J. Matrix Anal.
  Appl. 17 (1996).

## Tags

spectral function, invariant function, normal decomposition system, trace inequality, convex
conjugate, proximal operator
-/

@[expose] public section

open Set
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- **The conjugate of an invariant function is invariant** [Beck, Theorem 7.9][Beck]
[R, Corollary 12.3.1][R]: if `f (g x) = f x` for an orthogonal map `g`, then `f* (g u) = f* u`. So
the conjugate has every symmetry of `f`; here in every real inner product space, and `f` need not be
proper. -/
theorem fenchelConjugate_apply_linearIsometryEquiv {f : E → EReal} {g : E ≃ₗᵢ[ℝ] E}
    (hf : ∀ x, f (g x) = f x) (u : E) : fenchelConjugate f (g u) = fenchelConjugate f u := by
  have h := congrFun (fenchelConjugate_comp_linearIsometryEquiv g f) u
  rw [show f ∘ g = f from funext hf] at h
  exact h.symm

/-- `IsNormalDecomposition γ 𝒟 G K`: each `X : V` is `D (γ X)` for a linear isometry `D ∈ 𝒟`, where
`γ X` lies in the set `K` of ordered vectors; the trace inequality `⟪D a, D' b⟫ ≤ ⟪a, b⟫` holds for
ordered `a`, `b`; and a vector `x` can be ordered by some `g ∈ G` without leaving the images of `𝒟`.
A variant of the normal decomposition systems of [Lewis1996b]. -/
structure IsNormalDecomposition (γ : V → E) (𝒟 : Set (E →ₗᵢ[ℝ] V)) (G : Set (E ≃ₗᵢ[ℝ] E))
    (K : Set E) : Prop where
  /-- The representative lies in `K`. -/
  mem : ∀ X, γ X ∈ K
  /-- Every point is the image of its representative. -/
  exists_apply_eq : ∀ X, ∃ D ∈ 𝒟, D (γ X) = X
  /-- The angle inequality. -/
  inner_le : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, ∀ a ∈ K, ∀ b ∈ K, ⟪D a, D' b⟫_ℝ ≤ ⟪a, b⟫_ℝ
  /-- Every vector is moved into `K` by an element of `G`. -/
  exists_symm : ∀ D ∈ 𝒟, ∀ x, ∃ g ∈ G, g x ∈ K ∧ ∃ D' ∈ 𝒟, D x = D' (g x)

namespace IsNormalDecomposition

variable {γ : V → E} {𝒟 : Set (E →ₗᵢ[ℝ] V)} {G : Set (E ≃ₗᵢ[ℝ] E)} {K : Set E} {f : E → EReal}
  {D : E →ₗᵢ[ℝ] V} {X Y : V} {x y : E}

section Basic

/-- **The trace inequality** `⟪X, Y⟫ ≤ ⟪γ X, γ Y⟫`. -/
theorem inner_le_inner (h : IsNormalDecomposition γ 𝒟 G K) (X Y : V) :
    ⟪X, Y⟫_ℝ ≤ ⟪γ X, γ Y⟫_ℝ := by
  obtain ⟨D, hD, hX⟩ := h.exists_apply_eq X
  obtain ⟨D', hD', hY⟩ := h.exists_apply_eq Y
  have := h.inner_le D hD D' hD' _ (h.mem X) _ (h.mem Y)
  rwa [hX, hY] at this

/-- The representative has the norm of the point. -/
theorem norm_apply (h : IsNormalDecomposition γ 𝒟 G K) (X : V) : ‖γ X‖ = ‖X‖ := by
  obtain ⟨D, -, hX⟩ := h.exists_apply_eq X
  rw [← D.norm_map, hX]

/-- The representative is a nonexpansive function of the point. -/
theorem norm_sub_le (h : IsNormalDecomposition γ 𝒟 G K) (X Y : V) :
    ‖γ X - γ Y‖ ≤ ‖X - Y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_sub_sq_real, h.norm_apply, h.norm_apply]
  linarith [h.inner_le_inner X Y]

/-- The representative is a `1`-Lipschitz function of the point. -/
theorem lipschitzWith (h : IsNormalDecomposition γ 𝒟 G K) : LipschitzWith 1 γ :=
  LipschitzWith.of_dist_le_mul fun X Y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact h.norm_sub_le X Y

/-- An ordered vector is its own representative: `γ (D x) = x` for `x ∈ K` and every `D ∈ 𝒟`. -/
theorem apply_of_mem (h : IsNormalDecomposition γ 𝒟 G K) (hD : D ∈ 𝒟) (hx : x ∈ K) :
    γ (D x) = x := by
  obtain ⟨D', hD', hX⟩ := h.exists_apply_eq (D x)
  have h1 := h.inner_le D' hD' D hD _ (h.mem (D x)) _ hx
  rw [hX, real_inner_self_eq_norm_sq, D.norm_map] at h1
  have h2 := norm_sub_sq_real (γ (D x)) x
  rw [h.norm_apply, D.norm_map] at h2
  have h3 : ‖γ (D x) - x‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h3 (sq_nonneg _))))

/-- The representative of `D x` is `x` up to an element of `G`. -/
theorem exists_apply_eq_symm (h : IsNormalDecomposition γ 𝒟 G K) (hD : D ∈ 𝒟) (x : E) :
    ∃ g ∈ G, γ (D x) = g x := by
  obtain ⟨g, hg, hgx, D', hD', e⟩ := h.exists_symm D hD x
  exact ⟨g, hg, by rw [e, h.apply_of_mem hD' hgx]⟩

/-- For `G`-invariant `f`, the value `f (γ (D x))` is `f x`. -/
theorem comp_apply (h : IsNormalDecomposition γ 𝒟 G K) (hf : ∀ g ∈ G, ∀ x, f (g x) = f x)
    (hD : D ∈ 𝒟) (x : E) : f (γ (D x)) = f x := by
  obtain ⟨g, hg, e⟩ := h.exists_apply_eq_symm hD x
  rw [e, hf g hg]

/-- **Equality in the trace inequality**: `⟪X, Y⟫ = ⟪γ X, γ Y⟫` iff one `D ∈ 𝒟` decomposes both
points, `X = D (γ X)` and `Y = D (γ Y)`. -/
theorem inner_eq_iff (h : IsNormalDecomposition γ 𝒟 G K) :
    ⟪X, Y⟫_ℝ = ⟪γ X, γ Y⟫_ℝ ↔ ∃ D ∈ 𝒟, D (γ X) = X ∧ D (γ Y) = Y := by
  constructor
  · intro e
    obtain ⟨D, hD, hZ⟩ := h.exists_apply_eq (X + Y)
    -- `γ (X + Y) = γ X + γ Y`, since both have the same norm
    have hsum : γ (X + Y) = γ X + γ Y := by
      have h1 := h.inner_le_inner (X + Y) X
      have h2 := h.inner_le_inner (X + Y) Y
      have h3 : ‖γ (X + Y)‖ ^ 2 = ‖γ X + γ Y‖ ^ 2 := by
        rw [h.norm_apply, norm_add_sq_real, norm_add_sq_real, h.norm_apply, h.norm_apply, e]
      have h4 := norm_sub_sq_real (γ (X + Y)) (γ X + γ Y)
      rw [inner_add_right] at h4
      have h5 : ‖X + Y‖ ^ 2 = ⟪X + Y, X⟫_ℝ + ⟪X + Y, Y⟫_ℝ := by
        rw [← inner_add_right, real_inner_self_eq_norm_sq]
      have h6 : ‖γ (X + Y)‖ = ‖X + Y‖ := h.norm_apply _
      have h7 : ‖γ (X + Y) - (γ X + γ Y)‖ ^ 2 ≤ 0 := by
        rw [h4, ← h3, h6]
        linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm h7 (sq_nonneg _))))
    -- for `W = X, Y`: `⟪W, D (γ W)⟫ = ‖W‖²`, so `D (γ W) = W`
    have key : ∀ W, ⟪W, D (γ W)⟫_ℝ = ‖W‖ ^ 2 → D (γ W) = W := by
      intro W hW
      have h1 := norm_sub_sq_real W (D (γ W))
      rw [hW, D.norm_map, h.norm_apply] at h1
      have h2 : ‖W - D (γ W)‖ ^ 2 = 0 := by linarith
      exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))).symm
    have hb : ∀ W Z, ⟪W, D (γ Z)⟫_ℝ ≤ ⟪γ W, γ Z⟫_ℝ := fun W Z ↦ by
      have := h.inner_le_inner W (D (γ Z))
      rwa [h.apply_of_mem hD (h.mem Z)] at this
    have hs : D (γ X) + D (γ Y) = X + Y := by rw [← map_add, ← hsum, hZ]
    have hX : ⟪X, D (γ X)⟫_ℝ + ⟪X, D (γ Y)⟫_ℝ = ‖X‖ ^ 2 + ⟪X, Y⟫_ℝ := by
      rw [← inner_add_right, hs, inner_add_right, real_inner_self_eq_norm_sq]
    have hY : ⟪Y, D (γ X)⟫_ℝ + ⟪Y, D (γ Y)⟫_ℝ = ⟪Y, X⟫_ℝ + ‖Y‖ ^ 2 := by
      rw [← inner_add_right, hs, inner_add_right, real_inner_self_eq_norm_sq]
    have b1 := hb X X
    have b2 := hb X Y
    have b3 := hb Y X
    have b4 := hb Y Y
    rw [real_inner_self_eq_norm_sq, h.norm_apply] at b1 b4
    rw [real_inner_comm (γ X) (γ Y)] at b3
    have c := real_inner_comm X Y
    exact ⟨D, hD, key X (by linarith), key Y (by linarith)⟩
  · rintro ⟨D, -, hX, hY⟩
    rw [← D.inner_map_map, hX, hY]

end Basic

section Convexity

variable [CompleteSpace E] [CompleteSpace V]

/-- For every `D ∈ 𝒟` the vector `D† X` is a convex combination of the vectors `g⁻¹ (γ X)`, `g ∈ G`.
For symmetric matrices this is Schur's theorem on the diagonal entries. -/
theorem adjoint_apply_mem_convexHull (h : IsNormalDecomposition γ 𝒟 G K) (hG : G.Finite)
    (hD : D ∈ 𝒟) (X : V) :
    (D.toContinuousLinearMap†) X ∈ convexHull ℝ ((fun g : E ≃ₗᵢ[ℝ] E ↦ g.symm (γ X)) '' G) := by
  have hfin : ((fun g : E ≃ₗᵢ[ℝ] E ↦ g.symm (γ X)) '' G).Finite := hG.image _
  rw [mem_iff_forall_inner_le_supportFunction (convex_convexHull ℝ _) (hfin.isClosed_convexHull ℝ)]
  intro z
  obtain ⟨g, hg, e⟩ := h.exists_apply_eq_symm hD z
  have hm := subset_convexHull ℝ _ (mem_image_of_mem (fun g : E ≃ₗᵢ[ℝ] E ↦ g.symm (γ X)) hg)
  refine le_trans ?_ (inner_le_supportFunction hm z)
  rw [ContinuousLinearMap.adjoint_inner_left, EReal.coe_le_coe_iff]
  refine (h.inner_le_inner X (D z)).trans_eq ?_
  rw [e, ← g.inner_map_map (g.symm (γ X)) z, g.apply_symm_apply]

/-- For convex `G`-invariant `f` and every `D ∈ 𝒟`: `f (D† X) ≤ f (γ X)`. -/
theorem apply_adjoint_le (h : IsNormalDecomposition γ 𝒟 G K) (hG : G.Finite)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) (hc : ConvexFun f) (hD : D ∈ 𝒟) (X : V) :
    f ((D.toContinuousLinearMap†) X) ≤ f (γ X) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ ?_
  have hsub : (fun g : E ≃ₗᵢ[ℝ] E ↦ g.symm (γ X)) '' G ⊆ {x | f x ≤ (t : EReal)} := by
    rintro _ ⟨g, hg, rfl⟩
    change f (g.symm (γ X)) ≤ t
    rw [← hf g hg, g.apply_symm_apply]
    exact ht.le
  exact convexHull_min hsub (hc.convex_setOf_le_coe t) (h.adjoint_apply_mem_convexHull hG hD X)

/-- If `D` decomposes `X`, then `D† X = γ X`. -/
theorem adjoint_apply_self (hX : D (γ X) = X) : (D.toContinuousLinearMap†) X = γ X := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  nth_rw 1 [← hX]
  exact D.inner_map_map _ _

/-- **`f ∘ γ` is convex iff `f` is**, for `G`-invariant `f` and finite `G`; `f` need not be proper
or lower semicontinuous. -/
theorem convexFun_comp_iff (h : IsNormalDecomposition γ 𝒟 G K) (hG : G.Finite)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) : ConvexFun (fun X ↦ f (γ X)) ↔ ConvexFun f := by
  constructor
  · intro hF
    obtain ⟨D, hD, -⟩ := h.exists_apply_eq 0
    have := hF.comp_linearMap D.toLinearMap
    convert this using 1
    funext x
    exact (h.comp_apply hf hD x).symm
  · rintro hc ⟨X, t⟩ hX ⟨Y, s⟩ hY a b ha hb hab
    obtain ⟨D, hD, hZ⟩ := h.exists_apply_eq (a • X + b • Y)
    have hX' : f ((D.toContinuousLinearMap†) X) ≤ t := (h.apply_adjoint_le hG hf hc hD X).trans hX
    have hY' : f ((D.toContinuousLinearMap†) Y) ≤ s := (h.apply_adjoint_le hG hf hc hD Y).trans hY
    have := hc.apply_smul_add_smul_le hX' hY' ha hb hab
    rw [← map_smul, ← map_smul, ← map_add, adjoint_apply_self hZ] at this
    simpa [mem_epigraph] using this

end Convexity

/-- **`f ∘ γ` is lower semicontinuous iff `f` is**, for `G`-invariant `f`. -/
theorem lowerSemicontinuous_comp_iff (h : IsNormalDecomposition γ 𝒟 G K)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) :
    LowerSemicontinuous (fun X ↦ f (γ X)) ↔ LowerSemicontinuous f := by
  refine ⟨fun hF ↦ ?_, fun hl ↦ hl.comp h.lipschitzWith.continuous⟩
  obtain ⟨D, hD, -⟩ := h.exists_apply_eq 0
  have := hF.comp D.continuous
  convert this using 1
  funext x
  exact (h.comp_apply hf hD x).symm

/-- `f ∘ γ` is proper iff `f` is, for `G`-invariant `f`. -/
theorem isProper_comp_iff (h : IsNormalDecomposition γ 𝒟 G K)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) : IsProper (fun X ↦ f (γ X)) ↔ IsProper f := by
  obtain ⟨D, hD, -⟩ := h.exists_apply_eq 0
  constructor
  · rintro ⟨h1, X, hX⟩
    exact ⟨fun x ↦ by simpa only [h.comp_apply hf hD] using h1 (D x), γ X, hX⟩
  · rintro ⟨h1, x, hx⟩
    refine ⟨fun X ↦ h1 _, D x, ?_⟩
    simpa only [mem_effectiveDomain, h.comp_apply hf hD] using hx

/-- **The conjugate formula** `(f ∘ γ)* = f* ∘ γ`, for every `G`-invariant `f`. -/
theorem fenchelConjugate_comp (h : IsNormalDecomposition γ 𝒟 G K)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) :
    fenchelConjugate (fun X ↦ f (γ X)) = fun Y ↦ fenchelConjugate f (γ Y) := by
  funext Y
  refine le_antisymm (iSup_le fun X ↦ ?_) (iSup_le fun x ↦ ?_)
  · refine le_trans ?_ (inner_sub_le_fenchelConjugate f (γ X) (γ Y))
    exact EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (h.inner_le_inner X Y)) le_rfl
  · obtain ⟨D, hD, hY⟩ := h.exists_apply_eq Y
    have := inner_sub_le_fenchelConjugate (fun X ↦ f (γ X)) (D x) Y
    rw [h.comp_apply hf hD] at this
    nth_rw 1 [← hY] at this
    rwa [D.inner_map_map] at this

/-- **Subgradients at decomposed points**: `D u ∈ ∂(f ∘ γ) (D x)` iff `u ∈ ∂f x`, for every `D ∈ 𝒟`;
`x` and `u` need not be ordered. -/
theorem hasSubgradientAt_comp_apply_iff (h : IsNormalDecomposition γ 𝒟 G K)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) (hD : D ∈ 𝒟) {u : E} :
    HasSubgradientAt (fun X ↦ f (γ X)) (D u) (D x) ↔ HasSubgradientAt f u x := by
  constructor
  · intro H
    have e := h.comp_apply hf hD x
    refine ⟨by simpa [mem_effectiveDomain, e] using H.1, by simpa [e] using H.2, fun y ↦ ?_⟩
    have := H.3 (D y)
    rwa [← map_sub, D.inner_map_map, h.comp_apply hf hD, h.comp_apply hf hD] at this
  · intro H
    obtain ⟨r, hr⟩ := H.exists_coe
    rw [hasSubgradientAt_iff_of_eq_coe (r := r) (by rw [h.comp_apply hf hD, hr])]
    intro Z
    obtain ⟨g, hg, e⟩ := h.exists_apply_eq_symm hD u
    have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 H (g.symm (γ Z))
    rw [← hf g hg, g.apply_symm_apply] at h1
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h1
    have h2 := h.inner_le_inner Z (D u)
    rw [e, ← g.apply_symm_apply (γ Z), g.inner_map_map] at h2
    rw [inner_sub_left, inner_sub_left, D.inner_map_map]
    linarith

/-- **The subgradients of `f ∘ γ`**: `Y ∈ ∂(f ∘ γ) X` iff `γ Y ∈ ∂f (γ X)` and equality holds in the
trace inequality, that is, `X` and `Y` have a common decomposition (`inner_eq_iff`). -/
theorem hasSubgradientAt_comp_iff (h : IsNormalDecomposition γ 𝒟 G K)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) :
    HasSubgradientAt (fun X ↦ f (γ X)) Y X ↔
      HasSubgradientAt f (γ Y) (γ X) ∧ ⟪X, Y⟫_ℝ = ⟪γ X, γ Y⟫_ℝ := by
  constructor
  · intro H
    obtain ⟨r, hr⟩ := H.exists_coe
    rw [hasSubgradientAt_iff_of_eq_coe (f := fun X ↦ f (γ X)) hr] at H
    obtain ⟨D, hD, hY⟩ := h.exists_apply_eq Y
    have key : ∀ z, ((r + (⟪z, γ Y⟫_ℝ - ⟪X, Y⟫_ℝ) : ℝ) : EReal) ≤ f z := fun z ↦ by
      have h1 := H (D z)
      rw [h.comp_apply hf hD, inner_sub_left] at h1
      nth_rw 1 [← hY] at h1
      rwa [D.inner_map_map] at h1
    have hge : ⟪γ X, γ Y⟫_ℝ ≤ ⟪X, Y⟫_ℝ := by
      have h1 := key (γ X)
      rw [hr, EReal.coe_le_coe_iff] at h1
      linarith
    have heq := le_antisymm (h.inner_le_inner X Y) hge
    refine ⟨(hasSubgradientAt_iff_of_eq_coe hr).2 fun z ↦ ?_, heq⟩
    rw [inner_sub_left, ← heq]
    exact key z
  · rintro ⟨H, e⟩
    obtain ⟨r, hr⟩ := H.exists_coe
    rw [hasSubgradientAt_iff_of_eq_coe hr] at H
    refine (hasSubgradientAt_iff_of_eq_coe (f := fun X ↦ f (γ X)) hr).2 fun Z ↦ ?_
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (H (γ Z))
    rw [inner_sub_left, inner_sub_left, e]
    linarith [h.inner_le_inner Z Y]

/-- **Proximal points at decomposed points**: `D p` is a proximal point of `f ∘ γ` at `D x` iff `p`
is one of `f` at `x`, for every `D ∈ 𝒟`; `f` need not be convex and `x` need not be ordered. -/
theorem isProxAt_comp_apply_iff (h : IsNormalDecomposition γ 𝒟 G K)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) (hD : D ∈ 𝒟) {p : E} :
    IsProxAt (fun X ↦ f (γ X)) (D p) (D x) ↔ IsProxAt f p x := by
  constructor
  · intro H y
    have := H (D y)
    beta_reduce at this
    rwa [h.comp_apply hf hD, h.comp_apply hf hD, ← map_sub, ← map_sub, D.norm_map,
      D.norm_map] at this
  · intro H Z
    obtain ⟨g, hg, e⟩ := h.exists_apply_eq_symm hD x
    have h1 := H (g.symm (γ Z))
    rw [← hf g hg (g.symm (γ Z)), g.apply_symm_apply] at h1
    beta_reduce
    rw [h.comp_apply hf hD, ← map_sub, D.norm_map]
    refine h1.trans (add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _)
    have h2 : ‖g.symm (γ Z) - x‖ ≤ ‖Z - D x‖ := by
      rw [← g.norm_map, map_sub, g.apply_symm_apply, ← e]
      exact h.norm_sub_le Z (D x)
    gcongr

/-- **All proximal points of `f ∘ γ`**, also for nonconvex `f`: a point `P` with a finite value is
proximal at `X` iff `γ P` is proximal for `f` at `γ X` and equality holds in the trace inequality.
-/
theorem isProxAt_comp_iff (h : IsNormalDecomposition γ 𝒟 G K)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) {P : V} {r : ℝ} (hr : f (γ P) = r) :
    IsProxAt (fun X ↦ f (γ X)) P X ↔ IsProxAt f (γ P) (γ X) ∧ ⟪P, X⟫_ℝ = ⟪γ P, γ X⟫_ℝ := by
  have e : ∀ Z, ‖Z - X‖ ^ 2 = ‖γ Z - γ X‖ ^ 2 + 2 * (⟪γ Z, γ X⟫_ℝ - ⟪Z, X⟫_ℝ) := fun Z ↦ by
    rw [norm_sub_sq_real, norm_sub_sq_real, h.norm_apply, h.norm_apply]
    ring
  constructor
  · intro H
    obtain ⟨D, hD, hX⟩ := h.exists_apply_eq X
    have key : ∀ z, f (γ P) + ((‖P - X‖ ^ 2 / 2 : ℝ) : EReal) ≤
        f z + ((‖z - γ X‖ ^ 2 / 2 : ℝ) : EReal) := fun z ↦ by
      have h1 := H (D z)
      beta_reduce at h1
      nth_rw 2 [← hX] at h1
      rwa [h.comp_apply hf hD, ← map_sub, D.norm_map] at h1
    have h1 := key (γ P)
    rw [hr, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have h2 := e P
    have h3 := h.inner_le_inner P X
    refine ⟨fun z ↦ ?_, by linarith⟩
    rw [show ‖γ P - γ X‖ ^ 2 = ‖P - X‖ ^ 2 by linarith]
    exact key z
  · rintro ⟨H, hi⟩ Z
    refine le_trans ?_ ((H (γ Z)).trans (add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _))
    · rw [e P, hi, sub_self, mul_zero, add_zero]
    · linarith [e Z, h.inner_le_inner Z X]

/-- **All proximal points of `f ∘ γ`** for proper `f`, also for nonconvex `f`: `P` is a proximal
point at `X` iff `X = D x` and `P = D p` for some `D ∈ 𝒟`, where `p` is a proximal point of `f` at
`x`. For eigenvalues this is [DrusvyatskiyPaquette2018, Theorem 4.1][DrusvyatskiyPaquette2018]. The
map `D` depends on `P`: if `X` has several decompositions, a given one need not serve all `P`. -/
theorem isProxAt_comp_iff_exists (h : IsNormalDecomposition γ 𝒟 G K)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) (hp : IsProper f) {P : V} :
    IsProxAt (fun X ↦ f (γ X)) P X ↔
      ∃ D ∈ 𝒟, ∃ p x, X = D x ∧ P = D p ∧ IsProxAt f p x := by
  constructor
  · intro H
    have hp' := (h.isProper_comp_iff hf).2 hp
    have hr : f (γ P) = ((f (γ P)).toReal : EReal) :=
      (EReal.coe_toReal (H.lt_top hp'.nonempty_effectiveDomain).ne (hp.ne_bot _)).symm
    obtain ⟨h1, h2⟩ := (h.isProxAt_comp_iff hf hr).1 H
    obtain ⟨D, hD, hP, hX⟩ := h.inner_eq_iff.1 h2
    exact ⟨D, hD, _, _, hX.symm, hP.symm, h1⟩
  · rintro ⟨D, hD, p, x, rfl, rfl, H⟩
    exact (h.isProxAt_comp_apply_iff hf hD).2 H

/-- **The proximal operator of `f ∘ γ`** for proper convex `f`: `prox_{f ∘ γ} (D x) = D (prox_f x)`
for every `D ∈ 𝒟`. Neither lower semicontinuity nor completeness is needed: without a proximal
point both sides are `D x`. -/
theorem prox_comp_apply (h : IsNormalDecomposition γ 𝒟 G K)
    (hf : ∀ g ∈ G, ∀ x, f (g x) = f x) (hc : ConvexFun f) (hp : IsProper f) (hD : D ∈ 𝒟) (x : E) :
    prox (fun X ↦ f (γ X)) (D x) = D (prox f x) := by
  by_cases hex : ∃ p, IsProxAt f p x
  · refine HasSubgradientAt.prox_eq ?_
    rw [← map_sub, h.hasSubgradientAt_comp_apply_iff hf hD]
    exact (isProxAt_prox_of_exists hex).hasSubgradientAt hc hp
  · rw [prox_of_not_exists hex, prox_of_not_exists]
    rintro ⟨P, hP⟩
    refine hex ?_
    obtain ⟨D', hD', p, y, hy, -, hpy⟩ := (h.isProxAt_comp_iff_exists hf hp).1 hP
    -- `x` and `y` have the same representative, so they differ by elements of `G`
    obtain ⟨g, hg, e⟩ := h.exists_apply_eq_symm hD x
    obtain ⟨g', hg', e'⟩ := h.exists_apply_eq_symm hD' y
    have key : g x = g' y := by rw [← e, ← e', hy]
    have hx : x = g.symm (g' y) := by rw [← key, g.symm_apply_apply]
    refine ⟨g.symm (g' p), fun z ↦ ?_⟩
    have h1 := hpy (g'.symm (g z))
    have e1 : f (g.symm (g' p)) = f p := by
      rw [← hf g hg (g.symm (g' p)), g.apply_symm_apply, hf g' hg']
    have e2 : f (g'.symm (g z)) = f z := by
      rw [← hf g' hg' (g'.symm (g z)), g'.apply_symm_apply, hf g hg]
    have e3 : ‖g.symm (g' p) - x‖ = ‖p - y‖ := by
      rw [hx, ← map_sub, ← map_sub, g.symm.norm_map, g'.norm_map]
    have e4 : ‖g'.symm (g z) - y‖ = ‖z - x‖ := by
      rw [← g'.norm_map, map_sub, g'.apply_symm_apply, ← key, ← map_sub, g.norm_map]
    rwa [e1, e3, ← e2, ← e4]

/-- If `Φ` is a `G`-invariant seminorm, then `X ↦ Φ (γ X)` is a seminorm. -/
theorem exists_seminorm (h : IsNormalDecomposition γ 𝒟 G K) (hG : G.Finite) [CompleteSpace E]
    [CompleteSpace V] (Φ : Seminorm ℝ E) (hΦ : ∀ g ∈ G, ∀ x, Φ (g x) = Φ x) :
    ∃ Ψ : Seminorm ℝ V, ∀ X, Ψ X = Φ (γ X) := by
  have hf : ∀ g ∈ G, ∀ x, ((Φ (g x) : ℝ) : EReal) = Φ x := fun g hg x ↦ by rw [hΦ g hg]
  have hc : ConvexFun fun x ↦ ((Φ x : ℝ) : EReal) := convexFun_coe_iff.2 Φ.convexOn
  refine ⟨Seminorm.of (fun X ↦ Φ (γ X)) (fun X Y ↦ ?_) fun a X ↦ ?_, fun X ↦ rfl⟩
  · obtain ⟨D, hD, hZ⟩ := h.exists_apply_eq (X + Y)
    have hX := h.apply_adjoint_le hG hf hc hD X
    have hY := h.apply_adjoint_le hG hf hc hD Y
    rw [EReal.coe_le_coe_iff] at hX hY
    rw [← adjoint_apply_self hZ, map_add]
    exact (map_add_le_add Φ _ _).trans (add_le_add hX hY)
  · obtain ⟨D, hD, hX⟩ := h.exists_apply_eq X
    obtain ⟨g, hg, e⟩ := h.exists_apply_eq_symm hD (a • γ X)
    rw [map_smul, hX] at e
    rw [e, hΦ g hg, map_smul_eq_mul]

end IsNormalDecomposition

end ConvexAnalysis
