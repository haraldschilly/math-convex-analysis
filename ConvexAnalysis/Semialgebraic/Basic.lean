/-
Copyright (c) 2026 Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten. All rights reserved.
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten, Harald Schilly, Claude Opus 5.6

Adapted from the project oka (https://github.com/chrisflav/oka, Apache License 2.0),
commit 60e2b6115f79362c3e0f96899499808f451c494d, file
`Oka/Geometry/RealAlgebraic/Semialgebraic/Basic.lean`.
Changes: sets in any real vector space, with polynomials in linear functionals, instead of subsets
of `ι → ℝ` with `MvPolynomial`; the definition by signs, the Boolean operations and the use of the
Cohen–Hörmander theorem follow the source, the projection theorem, the preimages and the comparison
with the usual definition are proved anew in this setting.
-/
module

public import ConvexAnalysis.Semialgebraic.ParametricSignDiagram
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Finiteness.Cofinite
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Semialgebraic sets and the Tarski–Seidenberg theorem

A subset `S` of a real vector space `V` is *semialgebraic* if finitely many polynomial functions on
`V` decide by their signs whether a point is in `S`. Polynomial functions are polynomials in linear
functionals, so the notion needs no coordinates: it is the same definition for `ℝ`, for `ι → ℝ`, for
`EuclideanSpace ℝ ι`, for matrices and for products of such spaces. In `ι → ℝ` with `ι` finite it is
the usual one: a finite union of sets given by one polynomial equation and finitely many strict
polynomial inequalities.

Semialgebraic sets are closed under Boolean operations and under preimages of linear and polynomial
maps. By the **Tarski–Seidenberg theorem** they are also closed under projections, hence under
linear images in finite-dimensional spaces.

## Main definitions

* `ConvexAnalysis.polyFun V`: the algebra of polynomial functions `V → ℝ`.
* `ConvexAnalysis.IsSemialgebraic S`: the set `S` in a real vector space is semialgebraic.

## Main statements

* `ConvexAnalysis.IsSemialgebraic.image_fst`: the **Tarski–Seidenberg theorem**, the projection of a
  semialgebraic subset of `V × W` to `V` is semialgebraic;
  `ConvexAnalysis.IsSemialgebraic.image_linearMap` for linear maps into a finite-dimensional space.
* `ConvexAnalysis.IsSemialgebraic.prod`: products of semialgebraic sets. (`Functions.lean` has
  closure and interior.)
* `ConvexAnalysis.isSemialgebraic_pi_iff`, `ConvexAnalysis.isSemialgebraic_pi_iff_exists_biUnion`:
  subsets of `ι → ℝ`, `ι` finite, described by `MvPolynomial ι ℝ`, by signs and in the usual form;
  `ConvexAnalysis.isSemialgebraic_real_iff`: subsets of `ℝ` described by `Polynomial ℝ`.
* `ConvexAnalysis.isSemialgebraic_euclideanSpace_iff`: subsets of `EuclideanSpace ℝ ι` as subsets of
  `ι → ℝ`; `ConvexAnalysis.isSemialgebraic_preimage_linearEquiv_iff` for any linear coordinates.
* `ConvexAnalysis.IsSemialgebraic.exists_cofg_forall_add_mem_iff`: a semialgebraic set is invariant
  under translations by a subspace of finite codimension;
  `ConvexAnalysis.isSemialgebraic_singleton_iff`: points are semialgebraic only in finite dimension.
* `ConvexAnalysis.not_isSemialgebraic_range_intCast`: the integers are not a semialgebraic subset
  of `ℝ`.

## Implementation notes

The definition by signs, from the project oka (see the file header), makes the Boolean operations
immediate. There the ambient space is `ι → ℝ`, and subsets of the line and maps get definitions of
their own. Here linear functionals take the place of coordinates, and one definition covers all
cases. `Definable.lean` builds on this: a quantifier over a vector space is a projection from a
product, so one rule serves for real numbers, vectors and matrices.

The elimination of one real variable is the theorem of Cohen and Hörmander
(`ConvexAnalysis.SignDiagram.exists_signMatch_of_signsAgree`), applied to polynomials in one
variable over the ring of polynomials in linear functionals on `V`.

The space `V` may have infinite dimension, but the notion is then narrow and purely algebraic. Only
finitely many linear functionals occur in the description of a semialgebraic set, so it is a union
of cosets of a subspace of finite codimension: points and balls are not semialgebraic. The
functionals need not be continuous. In `ι → ℝ` with `ι` infinite there are linear functionals that
are not linear combinations of coordinates, so more sets are semialgebraic than `MvPolynomial ι ℝ`
describes. The same invariance reduces a projection along any space to one along a
finite-dimensional space, so that `ConvexAnalysis.IsSemialgebraic.image_fst` needs no hypothesis on
the dimension.

**Mathlib** has first-order logic, real closed fields and Sturm's theorem, but no semialgebraic
sets and no Tarski–Seidenberg theorem, and no open pull request has them (searched for
"semialgebraic", "Tarski Seidenberg", "quantifier elimination", "o-minimal", "real closed field";
the pull requests 41112–41116 are about criteria for quantifier elimination and dense linear
orders).
PaperLib (`google-deepmind/formal-papers`) and TauCeti (`TauCetiProject/TauCeti`) have semialgebraic
sets as well; nothing is adapted from them.

## References

* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][BochnakCosteRoy1998], Springer, 1998,
  Chapter 2.
* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 2.2.

## Tags

semialgebraic set, Tarski–Seidenberg theorem, quantifier elimination, polynomial inequality
-/

@[expose] public section

open Module Set

namespace ConvexAnalysis

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-! ### Polynomial functions on a vector space -/

variable (V) in
/-- The *polynomial functions* on a real vector space: the algebra of functions generated by the
linear functionals. -/
def polyFun : Subalgebra ℝ (V → ℝ) :=
  Algebra.adjoin ℝ (range fun l : Dual ℝ V ↦ (l : V → ℝ))

/-- Linear functionals are polynomial functions. -/
theorem linear_mem_polyFun (l : Dual ℝ V) : (fun v ↦ l v) ∈ polyFun V :=
  Algebra.subset_adjoin ⟨l, rfl⟩

/-- Constants are polynomial functions. -/
theorem const_mem_polyFun (c : ℝ) : (fun _ : V ↦ c) ∈ polyFun V :=
  (polyFun V).algebraMap_mem c

/-- A map `g : V → W` is polynomial if `l ∘ g` is a polynomial function for every linear functional
`l` on `W`. Then `p ∘ g` is one for every polynomial function `p` on `W`. -/
theorem comp_mem_polyFun {g : V → W} (hg : ∀ l : Dual ℝ W, (fun v ↦ l (g v)) ∈ polyFun V)
    {p : W → ℝ} (hp : p ∈ polyFun W) : (fun v ↦ p (g v)) ∈ polyFun V := by
  induction hp using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨l, rfl⟩ := h; exact hg l
  | algebraMap r => exact const_mem_polyFun r
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂

/-- A polynomial in linear functionals is a polynomial function. -/
theorem eval_mem_polyFun {σ : Type*} (l : σ → Dual ℝ V) (q : MvPolynomial σ ℝ) :
    (fun v ↦ MvPolynomial.eval (fun i ↦ l i v) q) ∈ polyFun V := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using const_mem_polyFun a
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact mul_mem hp (linear_mem_polyFun (l i))

/-- The polynomial functions on `ι → ℝ` are the evaluations of multivariate polynomials. -/
theorem mem_polyFun_pi_iff {ι : Type*} [Finite ι] {p : (ι → ℝ) → ℝ} :
    p ∈ polyFun (ι → ℝ) ↔ ∃ q : MvPolynomial ι ℝ, ∀ x, p x = MvPolynomial.eval x q := by
  cases nonempty_fintype ι
  classical
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨l, rfl⟩ := h
      refine ⟨∑ i, MvPolynomial.X i * MvPolynomial.C (l fun j ↦ if i = j then 1 else 0),
        fun x ↦ ?_⟩
      simpa using LinearMap.pi_apply_eq_sum_univ l x
    | algebraMap r => exact ⟨MvPolynomial.C r, fun x ↦ by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨q₁, h₁⟩ := h₁
      obtain ⟨q₂, h₂⟩ := h₂
      exact ⟨q₁ + q₂, fun x ↦ by simp [h₁, h₂]⟩
    | mul _ _ _ _ h₁ h₂ =>
      obtain ⟨q₁, h₁⟩ := h₁
      obtain ⟨q₂, h₂⟩ := h₂
      exact ⟨q₁ * q₂, fun x ↦ by simp [h₁, h₂]⟩
  · rintro ⟨q, hq⟩
    rw [show p = fun x ↦ MvPolynomial.eval x q from funext hq]
    exact eval_mem_polyFun (fun i ↦ LinearMap.proj i) q

/-- The polynomial functions on `ℝ` are the evaluations of polynomials in one variable. -/
theorem mem_polyFun_real_iff {p : ℝ → ℝ} :
    p ∈ polyFun ℝ ↔ ∃ q : Polynomial ℝ, ∀ x, p x = q.eval x := by
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨l, rfl⟩ := h
      refine ⟨Polynomial.X * Polynomial.C (l 1), fun x ↦ ?_⟩
      rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, ← smul_eq_mul, ← map_smul,
        smul_eq_mul, mul_one]
    | algebraMap r => exact ⟨Polynomial.C r, fun x ↦ by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨q₁, h₁⟩ := h₁
      obtain ⟨q₂, h₂⟩ := h₂
      exact ⟨q₁ + q₂, fun x ↦ by simp [h₁, h₂]⟩
    | mul _ _ _ _ h₁ h₂ =>
      obtain ⟨q₁, h₁⟩ := h₁
      obtain ⟨q₂, h₂⟩ := h₂
      exact ⟨q₁ * q₂, fun x ↦ by simp [h₁, h₂]⟩
  · rintro ⟨q, hq⟩
    rw [show p = fun x ↦ q.eval x from funext hq]
    induction q using Polynomial.induction_on' generalizing p with
    | add q₁ q₂ h₁ h₂ =>
      simp only [Polynomial.eval_add]
      exact add_mem (h₁ (fun _ ↦ rfl)) (h₂ (fun _ ↦ rfl))
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      exact mul_mem (const_mem_polyFun a) (pow_mem (linear_mem_polyFun LinearMap.id) n)

/-! ### Semialgebraic sets -/

/-- A set `S` in a real vector space is *semialgebraic* if the signs of finitely many polynomial
functions decide membership in `S`. In `ι → ℝ` with `ι` finite, and so in every finite-dimensional
space with linear coordinates, this is the usual notion
(`ConvexAnalysis.isSemialgebraic_pi_iff_exists_biUnion`). In a space of infinite dimension such a
set is invariant under a subspace of finite codimension
(`ConvexAnalysis.IsSemialgebraic.exists_cofg_forall_add_mem_iff`), so bounded nonempty sets are not
semialgebraic there. -/
def IsSemialgebraic (S : Set V) : Prop :=
  ∃ F : Set (V → ℝ), F.Finite ∧ F ⊆ polyFun V ∧
    ∀ x y, (∀ p ∈ F, SignType.sign (p x) = SignType.sign (p y)) → x ∈ S → y ∈ S

namespace IsSemialgebraic

variable {S T : Set V}

/-- The complement of a semialgebraic set is semialgebraic. -/
protected theorem compl (h : IsSemialgebraic S) : IsSemialgebraic Sᶜ := by
  obtain ⟨F, hF, hp, h⟩ := h
  exact ⟨F, hF, hp, fun x y hxy hx hy ↦ hx (h y x (fun p hp ↦ (hxy p hp).symm) hy)⟩

/-- The intersection of two semialgebraic sets is semialgebraic. -/
protected theorem inter (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    IsSemialgebraic (S ∩ T) := by
  obtain ⟨F, hF, hFp, h⟩ := hS
  obtain ⟨G, hG, hGp, h'⟩ := hT
  exact ⟨F ∪ G, hF.union hG, union_subset hFp hGp, fun x y hxy hx ↦
    ⟨h x y (fun p hp ↦ hxy p (.inl hp)) hx.1, h' x y (fun p hp ↦ hxy p (.inr hp)) hx.2⟩⟩

/-- The union of two semialgebraic sets is semialgebraic. -/
protected theorem union (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    IsSemialgebraic (S ∪ T) := by
  simpa [compl_inter] using (hS.compl.inter hT.compl).compl

/-- The difference of two semialgebraic sets is semialgebraic. -/
protected theorem diff (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    IsSemialgebraic (S \ T) :=
  hS.inter hT.compl

/-- The whole space is semialgebraic. -/
protected theorem univ : IsSemialgebraic (univ : Set V) :=
  ⟨∅, finite_empty, empty_subset _, fun _ _ _ _ ↦ mem_univ _⟩

/-- The empty set is semialgebraic. -/
protected theorem empty : IsSemialgebraic (∅ : Set V) := by
  simpa using (IsSemialgebraic.univ (V := V)).compl

/-- An intersection of finitely many semialgebraic sets is semialgebraic. -/
protected theorem iInter {α : Sort*} [Finite α] {S : α → Set V} (h : ∀ a, IsSemialgebraic (S a)) :
    IsSemialgebraic (⋂ a, S a) := by
  choose F hF hp h using h
  refine ⟨⋃ a, F a, finite_iUnion hF, iUnion_subset hp, fun x y hxy hx ↦ mem_iInter.2 fun a ↦
    h a x y (fun p hp ↦ hxy p (mem_iUnion_of_mem a hp)) (mem_iInter.1 hx a)⟩

/-- A union of finitely many semialgebraic sets is semialgebraic. -/
protected theorem iUnion {α : Sort*} [Finite α] {S : α → Set V} (h : ∀ a, IsSemialgebraic (S a)) :
    IsSemialgebraic (⋃ a, S a) := by
  simpa [compl_iInter] using (IsSemialgebraic.iInter fun a ↦ (h a).compl).compl

/-- The set where a polynomial function is positive is semialgebraic. -/
theorem ofPred_pos_of_mem_polyFun {p : V → ℝ} (hp : p ∈ polyFun V) :
    IsSemialgebraic {x | 0 < p x} := by
  refine ⟨{p}, finite_singleton p, singleton_subset_iff.2 hp, fun x y hxy hx ↦ ?_⟩
  have := hxy p rfl
  rw [sign_pos hx] at this
  exact sign_eq_one_iff.1 this.symm

/-- The zero set of a polynomial function is semialgebraic. -/
theorem ofPred_eq_zero_of_mem_polyFun {p : V → ℝ} (hp : p ∈ polyFun V) :
    IsSemialgebraic {x | p x = 0} := by
  refine ⟨{p}, finite_singleton p, singleton_subset_iff.2 hp, fun x y hxy hx ↦ ?_⟩
  have := hxy p rfl
  rw [show p x = 0 from hx, sign_zero] at this
  exact sign_eq_zero_iff.1 this.symm

/-- The preimage of a semialgebraic set under a polynomial map is semialgebraic. -/
theorem preimage_of_mem_polyFun {T : Set W} (hT : IsSemialgebraic T) {g : V → W}
    (hg : ∀ l : Dual ℝ W, (fun v ↦ l (g v)) ∈ polyFun V) : IsSemialgebraic (g ⁻¹' T) := by
  obtain ⟨F, hF, hp, h⟩ := hT
  refine ⟨(fun p v ↦ p (g v)) '' F, hF.image _, ?_, fun x y hxy hx ↦
    h _ _ (fun p hp ↦ hxy _ (mem_image_of_mem _ hp)) hx⟩
  rintro _ ⟨p, hpF, rfl⟩
  exact comp_mem_polyFun hg (hp hpF)

/-- The preimage of a semialgebraic set under a linear map is semialgebraic. -/
theorem preimage_linearMap {T : Set W} (hT : IsSemialgebraic T) (A : V →ₗ[ℝ] W) :
    IsSemialgebraic (A ⁻¹' T) :=
  hT.preimage_of_mem_polyFun fun l ↦ linear_mem_polyFun (l ∘ₗ A)

/-- The product of two semialgebraic sets is semialgebraic. -/
protected theorem prod (hS : IsSemialgebraic S) {T : Set W} (hT : IsSemialgebraic T) :
    IsSemialgebraic (S ×ˢ T) :=
  (hS.preimage_linearMap (LinearMap.fst ℝ V W)).inter (hT.preimage_linearMap (LinearMap.snd ℝ V W))

end IsSemialgebraic

/-- Linear coordinates do not change which sets are semialgebraic. -/
theorem isSemialgebraic_preimage_linearEquiv_iff (e : V ≃ₗ[ℝ] W) {T : Set W} :
    IsSemialgebraic (e ⁻¹' T) ↔ IsSemialgebraic T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage_linearMap e.toLinearMap⟩
  refine (congrArg _ (ext fun w ↦ ?_)).mp (h.preimage_linearMap e.symm.toLinearMap)
  simp

/-- A subset of `EuclideanSpace ℝ ι` is semialgebraic if and only if it is so in the coordinates
`ι → ℝ`. -/
theorem isSemialgebraic_euclideanSpace_iff {ι : Type*} {S : Set (EuclideanSpace ℝ ι)} :
    IsSemialgebraic S ↔ IsSemialgebraic {x : ι → ℝ | WithLp.toLp 2 x ∈ S} :=
  (isSemialgebraic_preimage_linearEquiv_iff (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm).symm

/-! ### Invariance under a subspace of finite codimension -/

/-- A polynomial function is invariant under translations by a subspace of finite codimension. -/
theorem exists_cofg_forall_add_eq_of_mem_polyFun {p : V → ℝ} (hp : p ∈ polyFun V) :
    ∃ N : Submodule ℝ V, N.CoFG ∧ ∀ x, ∀ n ∈ N, p (x + n) = p x := by
  induction hp using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact ⟨LinearMap.ker l, .ker l, fun x n hn ↦ by simp [LinearMap.mem_ker.1 hn]⟩
  | algebraMap r => exact ⟨⊤, .top, fun _ _ _ ↦ rfl⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨N₁, hN₁, h₁⟩ := h₁
    obtain ⟨N₂, hN₂, h₂⟩ := h₂
    exact ⟨N₁ ⊓ N₂, hN₁.inf hN₂, fun x n hn ↦ by simp [h₁ x n hn.1, h₂ x n hn.2]⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨N₁, hN₁, h₁⟩ := h₁
    obtain ⟨N₂, hN₂, h₂⟩ := h₂
    exact ⟨N₁ ⊓ N₂, hN₁.inf hN₂, fun x n hn ↦ by simp [h₁ x n hn.1, h₂ x n hn.2]⟩

/-- **A semialgebraic set is invariant under a subspace of finite codimension**: finitely many
linear functionals decide membership. This says something only if `V` has infinite dimension. -/
theorem IsSemialgebraic.exists_cofg_forall_add_mem_iff {S : Set V} (hS : IsSemialgebraic S) :
    ∃ N : Submodule ℝ V, N.CoFG ∧ ∀ x, ∀ n ∈ N, x + n ∈ S ↔ x ∈ S := by
  obtain ⟨F, hF, hp, h⟩ := hS
  choose! N hN hinv using fun p (hpF : p ∈ F) ↦ exists_cofg_forall_add_eq_of_mem_polyFun (hp hpF)
  refine ⟨sInf (N '' F), .sInf_of_finite (hF.image N) (forall_mem_image.2 hN), fun x n hn ↦ ?_⟩
  have hsign (p : V → ℝ) (hpF : p ∈ F) : p (x + n) = p x :=
    hinv p hpF x n (Submodule.mem_sInf.1 hn _ (mem_image_of_mem N hpF))
  exact ⟨h _ _ fun p hpF ↦ by rw [hsign p hpF], h _ _ fun p hpF ↦ by rw [hsign p hpF]⟩

/-! ### The Tarski–Seidenberg theorem -/

/-- A polynomial function on `V × ℝ` is a polynomial in the second variable, whose coefficients are
polynomials in linear functionals on `V`. -/
theorem exists_eval_map_of_mem_polyFun_prod {p : V × ℝ → ℝ} (hp : p ∈ polyFun (V × ℝ)) :
    ∃ P : Polynomial (MvPolynomial (Dual ℝ V) ℝ), ∀ v t,
      p (v, t) = (P.map (MvPolynomial.eval fun l ↦ l v)).eval t := by
  induction hp using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    refine ⟨Polynomial.C (MvPolynomial.X (l ∘ₗ LinearMap.inl ℝ V ℝ)) +
      Polynomial.X * Polynomial.C (MvPolynomial.C (l (0, 1))), fun v t ↦ ?_⟩
    have h : l (v, t) = l (v, 0) + t * l (0, 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      simp
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, LinearMap.comp_apply, LinearMap.inl_apply] using h
  | algebraMap r => exact ⟨Polynomial.C (MvPolynomial.C r), fun v t ↦ by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨P₁, h₁⟩ := h₁
    obtain ⟨P₂, h₂⟩ := h₂
    exact ⟨P₁ + P₂, fun v t ↦ by simp [h₁, h₂]⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨P₁, h₁⟩ := h₁
    obtain ⟨P₂, h₂⟩ := h₂
    exact ⟨P₁ * P₂, fun v t ↦ by simp [h₁, h₂]⟩

namespace IsSemialgebraic

/-- Elimination of one real variable. -/
private theorem exists_real {S : Set (V × ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic {v | ∃ t, (v, t) ∈ S} := by
  obtain ⟨F, hF, hp, h⟩ := hS
  choose! P hP using fun p (hpF : p ∈ F) ↦ exists_eval_map_of_mem_polyFun_prod (hp hpF)
  obtain ⟨Q, hQ⟩ := SignDiagram.exists_signMatch_of_signsAgree (hF.toFinset.val.map P)
  refine ⟨(fun q v ↦ MvPolynomial.eval (fun l : Dual ℝ V ↦ l v) q) '' Q,
    Q.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact eval_mem_polyFun (fun l ↦ l) q
  · rintro v v' hvv' ⟨t, ht⟩
    obtain ⟨φ, hφ⟩ := hQ (MvPolynomial.eval fun l ↦ l v) (MvPolynomial.eval fun l ↦ l v')
      fun q hq ↦ hvv' _ (mem_image_of_mem _ hq)
    refine ⟨φ t, h _ _ (fun p hpF ↦ ?_) ht⟩
    rw [hP p hpF, hP p hpF]
    exact (hφ _ (Multiset.mem_map_of_mem _ (hF.mem_toFinset.2 hpF)) t).symm

/-- Elimination of finitely many real variables. -/
private theorem exists_fin {n : ℕ} {S : Set (V × (Fin n → ℝ))} (hS : IsSemialgebraic S) :
    IsSemialgebraic {v | ∃ y, (v, y) ∈ S} := by
  induction n with
  | zero =>
    have := hS.preimage_linearMap (LinearMap.inl ℝ V (Fin 0 → ℝ))
    refine (congrArg _ (ext fun v ↦ ?_)).mp this
    exact ⟨fun hv ↦ ⟨0, hv⟩, fun ⟨y, hy⟩ ↦ by rwa [Subsingleton.elim y 0] at hy⟩
  | succ n ih =>
    let A : (V × (Fin n → ℝ)) × ℝ →ₗ[ℝ] V × (Fin (n + 1) → ℝ) :=
      (LinearMap.fst ℝ V _ ∘ₗ LinearMap.fst ℝ _ ℝ).prod
        ((LinearMap.snd ℝ _ ℝ).vecCons (LinearMap.snd ℝ V _ ∘ₗ LinearMap.fst ℝ _ ℝ))
    have := ih (hS.preimage_linearMap A).exists_real
    refine (congrArg _ (ext fun v ↦ ?_)).mp this
    constructor
    · rintro ⟨y, t, hy⟩
      exact ⟨_, hy⟩
    · rintro ⟨y, hy⟩
      refine ⟨Matrix.vecTail y, Matrix.vecHead y, ?_⟩
      change (v, Matrix.vecCons (Matrix.vecHead y) (Matrix.vecTail y)) ∈ S
      rwa [Matrix.cons_head_tail]

/-- Elimination of a vector in a finite-dimensional space. -/
private theorem exists_of_finiteDimensional [FiniteDimensional ℝ W] {S : Set (V × W)}
    (hS : IsSemialgebraic S) : IsSemialgebraic {v | ∃ w, (v, w) ∈ S} := by
  let e := (finBasis ℝ W).equivFun
  have := (hS.preimage_linearMap
    ((LinearMap.id (R := ℝ) (M := V)).prodMap e.symm.toLinearMap)).exists_fin
  refine (congrArg _ (ext fun v ↦ ?_)).mp this
  exact (e.symm.surjective.exists (p := fun w ↦ (v, w) ∈ S)).symm

/-- **The Tarski–Seidenberg theorem** (more general than
[ABS, Theorem 2.2][AttouchBolteSvaiter2013], which is for `ℝⁿ⁺¹ → ℝⁿ`): the projection of a
semialgebraic subset of `V × W` to `V` is semialgebraic. The spaces may have infinite dimension. -/
theorem image_fst {S : Set (V × W)} (hS : IsSemialgebraic S) :
    IsSemialgebraic (Prod.fst '' S) := by
  -- only the class of `w` in a finite-dimensional quotient matters; `s` picks a representative
  obtain ⟨N, hN, h⟩ := hS.exists_cofg_forall_add_mem_iff
  let L : W →ₗ[ℝ] (V × W) ⧸ N := N.mkQ ∘ₗ LinearMap.inr ℝ V W
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have := (hS.preimage_linearMap
    ((LinearMap.id (R := ℝ) (M := V)).prodMap s)).exists_of_finiteDimensional
  refine (congrArg _ (ext fun v ↦ ?_)).mp this
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, hy, rfl⟩
  · rintro ⟨⟨v, w⟩, hw, rfl⟩
    refine ⟨L.rangeRestrict w, ?_⟩
    have hL : L (s (L.rangeRestrict w)) = L w :=
      congrArg Subtype.val (LinearMap.congr_fun hs (L.rangeRestrict w))
    have hn : ((0 : V), s (L.rangeRestrict w) - w) ∈ N := by
      have : L (s (L.rangeRestrict w) - w) = 0 := by rw [map_sub, hL, sub_self]
      exact (Submodule.Quotient.mk_eq_zero N).1 this
    simpa using (h (v, w) _ hn).2 hw

/-- The projection of a semialgebraic subset of `V × W` to the second factor is semialgebraic. -/
theorem image_snd {S : Set (V × W)} (hS : IsSemialgebraic S) :
    IsSemialgebraic (Prod.snd '' S) := by
  have := (hS.preimage_linearMap (LinearEquiv.prodComm ℝ W V).toLinearMap).image_fst
  refine (congrArg _ (ext fun w ↦ ?_)).mp this
  simp

/-- In a finite-dimensional space the points are semialgebraic sets. -/
protected theorem singleton [FiniteDimensional ℝ V] (v : V) :
    IsSemialgebraic ({v} : Set V) := by
  have := IsSemialgebraic.iInter fun i ↦ ofPred_eq_zero_of_mem_polyFun
    (sub_mem (linear_mem_polyFun ((finBasis ℝ V).coord i))
      (const_mem_polyFun ((finBasis ℝ V).coord i v)))
  refine (congrArg _ (ext fun x ↦ ?_)).mp this
  simp only [mem_iInter, mem_ofPred_eq, Pi.sub_apply, sub_eq_zero, mem_singleton_iff,
    Basis.coord_apply]
  exact ⟨fun h ↦ (finBasis ℝ V).ext_elem h, fun h i ↦ by rw [h]⟩

/-- Finite sets in a finite-dimensional space are semialgebraic. -/
theorem _root_.ConvexAnalysis.Set.Finite.isSemialgebraic [FiniteDimensional ℝ V] {S : Set V}
    (hS : S.Finite) : IsSemialgebraic S := by
  have := hS.to_subtype
  simpa using IsSemialgebraic.iUnion fun x : S ↦ IsSemialgebraic.singleton (x : V)

/-- The image of a semialgebraic set under a linear map into a finite-dimensional space is
semialgebraic. (A line in a space of infinite dimension is not semialgebraic.) -/
theorem image_linearMap [FiniteDimensional ℝ W] {S : Set V}
    (hS : IsSemialgebraic S) (A : V →ₗ[ℝ] W) : IsSemialgebraic (A '' S) := by
  have h := ((hS.preimage_linearMap (LinearMap.fst ℝ V W)).inter
    ((IsSemialgebraic.singleton (0 : W)).preimage_linearMap
      (A ∘ₗ LinearMap.fst ℝ V W - LinearMap.snd ℝ V W))).image_snd
  refine (congrArg _ (ext fun w ↦ ?_)).mp h
  simp [sub_eq_zero]

end IsSemialgebraic

/-- **Points are semialgebraic only in finite dimension.** -/
theorem isSemialgebraic_singleton_iff {v : V} :
    IsSemialgebraic ({v} : Set V) ↔ FiniteDimensional ℝ V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ .singleton v⟩
  obtain ⟨N, hN, h⟩ := h.exists_cofg_forall_add_mem_iff
  have : N = ⊥ := (Submodule.eq_bot_iff N).2 fun n hn ↦ by simpa using (h v n hn).2 rfl
  exact (Module.Finite.iff_cofg_bot ℝ V).1 (this ▸ hN)

/-! ### Comparison with the usual definition in `ι → ℝ` and in `ℝ` -/

/-- A subset of `ℝ` is semialgebraic if and only if the signs of finitely many polynomials in one
variable decide membership. -/
theorem isSemialgebraic_real_iff {S : Set ℝ} :
    IsSemialgebraic S ↔ ∃ F : Finset (Polynomial ℝ), ∀ x y : ℝ,
      (∀ q ∈ F, SignType.sign (q.eval x) = SignType.sign (q.eval y)) → x ∈ S → y ∈ S := by
  classical
  constructor
  · rintro ⟨F, hF, hp, h⟩
    choose! q hq using fun p (hpF : p ∈ F) ↦ mem_polyFun_real_iff.1 (hp hpF)
    refine ⟨hF.toFinset.image q, fun x y hxy hx ↦ h x y (fun p hpF ↦ ?_) hx⟩
    rw [hq p hpF, hq p hpF]
    exact hxy _ (Finset.mem_image_of_mem _ (hF.mem_toFinset.2 hpF))
  · rintro ⟨F, h⟩
    refine ⟨(fun q x ↦ Polynomial.eval x q) '' F, F.finite_toSet.image _, ?_, fun x y hxy hx ↦
      h x y (fun q hq ↦ hxy _ (mem_image_of_mem _ hq)) hx⟩
    rintro _ ⟨q, -, rfl⟩
    exact mem_polyFun_real_iff.2 ⟨q, fun _ ↦ rfl⟩

/-- A subset of `ι → ℝ` is semialgebraic if and only if the signs of finitely many multivariate
polynomials decide membership. -/
theorem isSemialgebraic_pi_iff {ι : Type*} [Finite ι] {S : Set (ι → ℝ)} :
    IsSemialgebraic S ↔ ∃ F : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
      (∀ q ∈ F, SignType.sign (MvPolynomial.eval x q) = SignType.sign (MvPolynomial.eval y q)) →
        x ∈ S → y ∈ S := by
  classical
  constructor
  · rintro ⟨F, hF, hp, h⟩
    choose! q hq using fun p (hpF : p ∈ F) ↦ mem_polyFun_pi_iff.1 (hp hpF)
    refine ⟨hF.toFinset.image q, fun x y hxy hx ↦ h x y (fun p hpF ↦ ?_) hx⟩
    rw [hq p hpF, hq p hpF]
    exact hxy _ (Finset.mem_image_of_mem _ (hF.mem_toFinset.2 hpF))
  · rintro ⟨F, h⟩
    refine ⟨(fun q x ↦ MvPolynomial.eval x q) '' F, F.finite_toSet.image _, ?_, fun x y hxy hx ↦
      h x y (fun q hq ↦ hxy _ (mem_image_of_mem _ hq)) hx⟩
    rintro _ ⟨q, -, rfl⟩
    exact mem_polyFun_pi_iff.2 ⟨q, fun _ ↦ rfl⟩

/-- **The usual definition** (variant of [ABS, Definition 2.1][AttouchBolteSvaiter2013]): a subset
of `ι → ℝ`, `ι` finite, is semialgebraic if and only if it is a finite union of sets, each given by
one polynomial equation `P x = 0` and finitely many strict inequalities `0 < q x`. (The source
allows several equations; the sum of their squares makes them one.) -/
theorem isSemialgebraic_pi_iff_exists_biUnion {ι : Type*} [Finite ι] {S : Set (ι → ℝ)} :
    IsSemialgebraic S ↔
      ∃ T : Finset (MvPolynomial ι ℝ × Finset (MvPolynomial ι ℝ)),
        S = ⋃ c ∈ T, {x | MvPolynomial.eval x c.1 = 0 ∧ ∀ q ∈ c.2, 0 < MvPolynomial.eval x q} := by
  classical
  constructor
  · rw [isSemialgebraic_pi_iff]
    rintro ⟨F, h⟩
    -- the sign vector of a point, and the cell of all points with a given sign vector
    let s : (ι → ℝ) → F → SignType := fun x q ↦ SignType.sign (MvPolynomial.eval x q.1)
    let c : (F → SignType) → MvPolynomial ι ℝ × Finset (MvPolynomial ι ℝ) := fun τ ↦
      (∑ q with τ q = 0, q.1 ^ 2,
        ((Finset.univ.filter fun q ↦ τ q = 1).image fun q ↦ q.1) ∪
          (Finset.univ.filter fun q ↦ τ q = -1).image fun q ↦ -q.1)
    have hc : ∀ τ x, (MvPolynomial.eval x (c τ).1 = 0 ∧
        ∀ q ∈ (c τ).2, 0 < MvPolynomial.eval x q) ↔ s x = τ := by
      intro τ x
      have h0 : MvPolynomial.eval x (c τ).1 = 0 ↔
          ∀ q : F, τ q = 0 → MvPolynomial.eval x q.1 = 0 := by
        simp only [c, map_sum, map_pow]
        rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
        simp
      have h1 : (∀ q ∈ (c τ).2, 0 < MvPolynomial.eval x q) ↔
          (∀ q : F, τ q = 1 → 0 < MvPolynomial.eval x q.1) ∧
            ∀ q : F, τ q = -1 → MvPolynomial.eval x q.1 < 0 := by
        simp only [c, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro H
          exact ⟨fun q hq ↦ H _ (.inl ⟨q, hq, rfl⟩),
            fun q hq ↦ by simpa using H _ (.inr ⟨q, hq, rfl⟩)⟩
        · rintro ⟨H₁, H₂⟩ _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
          · exact H₁ q hq
          · simpa using H₂ q hq
      rw [h0, h1]
      constructor
      · rintro ⟨H₀, H₁, H₂⟩
        funext q
        rcases hq : τ q with _ | _ | _
        · exact sign_eq_zero_iff.2 (H₀ q hq)
        · exact sign_eq_neg_one_iff.2 (H₂ q hq)
        · exact sign_eq_one_iff.2 (H₁ q hq)
      · rintro rfl
        exact ⟨fun q ↦ sign_eq_zero_iff.1, fun q ↦ sign_eq_one_iff.1,
          fun q ↦ sign_eq_neg_one_iff.1⟩
    refine ⟨(toFinite (s '' S)).toFinset.image c, ext fun x ↦ ?_⟩
    simp only [Finset.mem_image, Finite.mem_toFinset, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hx
      exact ⟨_, ⟨s x, mem_image_of_mem _ hx, rfl⟩, (hc _ x).2 rfl⟩
    · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hx⟩
      have := (hc _ x).1 hx
      exact h y x (fun q hq ↦ (congrFun this ⟨q, hq⟩).symm) hy
  · rintro ⟨T, rfl⟩
    have hp (q : MvPolynomial ι ℝ) : (fun x ↦ MvPolynomial.eval x q) ∈ polyFun (ι → ℝ) :=
      mem_polyFun_pi_iff.2 ⟨q, fun _ ↦ rfl⟩
    have := IsSemialgebraic.iUnion fun c : T ↦
      (IsSemialgebraic.ofPred_eq_zero_of_mem_polyFun (hp c.1.1)).inter
        (IsSemialgebraic.iInter fun q : c.1.2 ↦ IsSemialgebraic.ofPred_pos_of_mem_polyFun (hp q.1))
    refine (congrArg _ (ext fun x ↦ ?_)).mp this
    simp

/-! ### A set that is not semialgebraic -/

/-- **The integers are not a semialgebraic subset of `ℝ`**: beyond the roots of finitely many
polynomials all signs are constant. -/
theorem not_isSemialgebraic_range_intCast :
    ¬ IsSemialgebraic (range ((↑) : ℤ → ℝ)) := by
  rw [isSemialgebraic_real_iff]
  rintro ⟨F, h⟩
  have hfin : (⋃ q ∈ F, {x | q ≠ 0 ∧ q.IsRoot x}).Finite := by
    refine F.finite_toSet.biUnion fun q _ ↦ ?_
    by_cases h0 : q = 0
    · simp [h0]
    · exact (Polynomial.finite_setOfPred_isRoot h0).subset fun x hx ↦ hx.2
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨n, hn⟩ := exists_int_gt M
  have hmem : (n : ℝ) + 1 / 2 ∈ range ((↑) : ℤ → ℝ) := by
    refine h n _ (fun q hq ↦ ?_) ⟨n, rfl⟩
    by_cases h0 : q = 0
    · simp [h0]
    refine Polynomial.sign_eval_eq_of_forall_ne_zero fun x hx hroot ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    exact absurd (hM (mem_biUnion hq ⟨h0, hroot⟩)) (not_le.2 (hn.trans_le hx.1))
  obtain ⟨m, hm⟩ := hmem
  have h2 : (2 * m : ℝ) = 2 * n + 1 := by rw [hm]; ring
  have : 2 * m = 2 * n + 1 := by exact_mod_cast h2
  omega

end ConvexAnalysis
