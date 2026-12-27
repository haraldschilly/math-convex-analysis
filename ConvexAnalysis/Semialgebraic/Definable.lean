/-
Copyright (c) 2026 Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten. All rights reserved.
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten, Harald Schilly, Claude Opus 5.6

Adapted from the project oka (https://github.com/chrisflav/oka, Apache License 2.0),
commit 60e2b6115f79362c3e0f96899499808f451c494d, file
`Oka/Geometry/RealAlgebraic/Semialgebraic/Definable.lean`.
Changes: the rules for connectives and quantifiers and the idea of the tactic `semialg` follow the
source; quantifiers over any vector space instead of `ℝ` and `κ → ℝ`; atomic formulas
between semialgebraic functions, proved by `fun_prop`, instead of polynomial functions with a
tactic of their own; everything on semialgebraic functions is new.
-/
module

public import ConvexAnalysis.Semialgebraic.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Semialgebraic functions and first-order descriptions of semialgebraic sets

A map `f : V → W` between real vector spaces is *semialgebraic* if its graph is a semialgebraic
subset of `V × W`. By the Tarski–Seidenberg theorem every set `{x | φ x}` is semialgebraic whose
description `φ` is built from inequalities and equations between semialgebraic functions and from
membership in semialgebraic sets by `∧`, `∨`, `¬`, `→`, `↔` and by quantifiers over vector spaces
and finite types. The tactic `semialg` proves this by following the
formula, and `fun_prop` proves that the functions in it are semialgebraic.

## Main definitions

* `ConvexAnalysis.IsSemialgebraicFun f`: the map `f : V → W` has a semialgebraic graph.

## Main statements

* Rules for sets `{x | φ x}`: `ConvexAnalysis.IsSemialgebraic.ofPred_and` and the like for the
  connectives, `ConvexAnalysis.IsSemialgebraic.ofPred_exists`,
  `ConvexAnalysis.IsSemialgebraic.ofPred_forall` for quantifiers over a vector space,
  `ConvexAnalysis.IsSemialgebraic.ofPred_lt` and the like for atomic formulas.
* `ConvexAnalysis.IsSemialgebraicFun.comp`: compositions of semialgebraic maps are semialgebraic;
  `ConvexAnalysis.IsSemialgebraic.preimage`, `ConvexAnalysis.IsSemialgebraic.image`: preimages and
  images of semialgebraic sets under them.
* Semialgebraic functions: linear and polynomial maps, sums, products, powers, functions defined by
  cases. `Functions.lean` has quotients, roots, norms, matrix operations, infima and suprema.
* `ConvexAnalysis.IsSemialgebraicFun.finiteDimensional`: a semialgebraic map has values in a
  finite-dimensional space.

## Implementation notes

`semialg` applies one rule after the other. A quantifier over `y : W` replaces the space `V` by
`V × W`, so the variables are nested pairs, and `fun_prop` sees through the projections. It unfolds
membership in intervals, balls, products, images, ranges and finite sets, Boolean operations of
sets, `∃!`, and `≤` between families. It leaves the atomic formulas it cannot prove as goals; if not
even the first step is possible, it fails with a hint.

To use that a set, a relation or a function is semialgebraic, have the fact in the local context, as
`IsSemialgebraic S`, `IsSemialgebraic {p | P p.1 p.2}`, `IsSemialgebraic {p | p.2 ∈ C p.1}` or
`IsSemialgebraicFun f`. Such facts also apply to other arguments than those of the hypothesis, for
example to `P y x`. `fun_prop` also uses lemmas with its attribute.

What `semialg` does not support:
* **Relations with three or more arguments.** Write them as `(x, y, z) ∈ S` with a set `S`.
* **Closure, interior, and other sets with a theorem of their own.** Put the fact into the context
  first: `have := hS.closure`.
* **Natural numbers**: quantifiers over `ℕ`, inequalities in `ℕ` such as `card ≤ s` (cast them to
  `ℝ`), and exponents that depend on the point.
* **Constrained infima** `⨅ y ∈ C, f x y` and `⨅ y : C, f x y`. Write `sInf (f x '' C)`; the first
  form is another number in `ℝ` in general, as an infimum over the empty set is `0`.
* **Propositions defined by `if … then … else …`.** Terms defined in this way are supported.
* Finite suprema `Finset.sup'`, real exponents `x ^ (1 / 2 : ℝ)` (write `√x`).

`Extended.lean` adds inequalities and equations between functions with values in `EReal`.

The project oka has the rules for connectives and quantifiers in coordinates `ι → ℝ`, with a tactic
of the same name, atomic formulas between polynomials, and semialgebraic functions `ℝ → ℝ` only.
Mathlib has no semialgebraic functions, see `Basic.lean`.

## References

* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 2.2.
* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][BochnakCosteRoy1998], Springer, 1998,
  Chapter 2.

## Tags

semialgebraic function, first-order formula, quantifier elimination, Tarski–Seidenberg theorem
-/

@[expose] public section

open Module Set

namespace ConvexAnalysis

variable {V W E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup E] [Module ℝ E]

/-- A map between real vector spaces is *semialgebraic* if its graph is a semialgebraic set
(part of [ABS, Definition 2.1][AttouchBolteSvaiter2013], for maps with values in a vector space).
The source also has functions with values in `ℝ ∪ {+∞}`, for which this library has
`ConvexAnalysis.IsSemialgebraicEReal`, and set-valued maps. The space of values has finite dimension
(`ConvexAnalysis.IsSemialgebraicFun.finiteDimensional`). -/
@[fun_prop]
def IsSemialgebraicFun (f : V → W) : Prop :=
  IsSemialgebraic {p : V × W | f p.1 = p.2}

/-- A semialgebraic map has values in a finite-dimensional space, because its graph over one point
is a point. So the rules below need no hypothesis on the dimension of a space of values. -/
theorem IsSemialgebraicFun.finiteDimensional {f : V → W} (hf : IsSemialgebraicFun f) :
    FiniteDimensional ℝ W := by
  have h := hf.preimage_linearMap (LinearMap.inr ℝ V W)
  rw [show LinearMap.inr ℝ V W ⁻¹' {p | f p.1 = p.2} = {f 0} from ext fun w ↦ eq_comm] at h
  exact isSemialgebraic_singleton_iff.1 h

/-! ### Connectives and quantifiers -/

namespace IsSemialgebraic

variable {P Q : V → Prop}

/-- Conjunctions. -/
theorem ofPred_and (hP : IsSemialgebraic {x | P x}) (hQ : IsSemialgebraic {x | Q x}) :
    IsSemialgebraic {x | P x ∧ Q x} :=
  hP.inter hQ

/-- Disjunctions. -/
theorem ofPred_or (hP : IsSemialgebraic {x | P x}) (hQ : IsSemialgebraic {x | Q x}) :
    IsSemialgebraic {x | P x ∨ Q x} :=
  hP.union hQ

/-- Negations. -/
theorem ofPred_not (hP : IsSemialgebraic {x | P x}) : IsSemialgebraic {x | ¬ P x} :=
  hP.compl

/-- Implications. -/
theorem ofPred_imp (hP : IsSemialgebraic {x | P x}) (hQ : IsSemialgebraic {x | Q x}) :
    IsSemialgebraic {x | P x → Q x} := by
  simpa only [imp_iff_not_or] using hP.ofPred_not.ofPred_or hQ

/-- Equivalences. -/
theorem ofPred_iff (hP : IsSemialgebraic {x | P x}) (hQ : IsSemialgebraic {x | Q x}) :
    IsSemialgebraic {x | P x ↔ Q x} := by
  simpa only [iff_iff_implies_and_implies] using (hP.ofPred_imp hQ).ofPred_and (hQ.ofPred_imp hP)

/-- Formulas that do not depend on the point. -/
theorem ofPred_const (p : Prop) : IsSemialgebraic {_x : V | p} := by
  by_cases hp : p
  · simpa [hp] using IsSemialgebraic.univ (V := V)
  · simpa [hp] using IsSemialgebraic.empty (V := V)

/-- **Existential quantifiers** over a vector space: the Tarski–Seidenberg theorem. -/
theorem ofPred_exists {P : V → W → Prop}
    (h : IsSemialgebraic {p : V × W | P p.1 p.2}) : IsSemialgebraic {x | ∃ y, P x y} := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp h.image_fst
  simp

/-- **Universal quantifiers** over a vector space. -/
theorem ofPred_forall {P : V → W → Prop}
    (h : IsSemialgebraic {p : V × W | P p.1 p.2}) : IsSemialgebraic {x | ∀ y, P x y} := by
  simpa only [not_exists, not_not] using
    (ofPred_exists (P := fun x y ↦ ¬ P x y) h.ofPred_not).ofPred_not

/-- Universal quantifiers over a finite type. -/
theorem ofPred_forall_finite {α : Sort*} [Finite α] {P : V → α → Prop}
    (h : ∀ a, IsSemialgebraic {x | P x a}) : IsSemialgebraic {x | ∀ a, P x a} := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp (IsSemialgebraic.iInter h)
  simp

/-- Existential quantifiers over a finite type. -/
theorem ofPred_exists_finite {α : Sort*} [Finite α] {P : V → α → Prop}
    (h : ∀ a, IsSemialgebraic {x | P x a}) : IsSemialgebraic {x | ∃ a, P x a} := by
  simpa only [not_forall, not_not] using
    (ofPred_forall_finite (P := fun x a ↦ ¬ P x a) fun a ↦ (h a).ofPred_not).ofPred_not

/-- Universal quantifiers over the elements of a finite set. -/
theorem ofPred_forall_mem_finset {α : Type*} (s : Finset α) {P : V → α → Prop}
    (h : ∀ a ∈ s, IsSemialgebraic {x | P x a}) : IsSemialgebraic {x | ∀ a ∈ s, P x a} := by
  simpa only [Subtype.forall] using
    ofPred_forall_finite (P := fun x (a : s) ↦ P x a) fun a ↦ h a a.2

/-- Existential quantifiers over the elements of a finite set. -/
theorem ofPred_exists_mem_finset {α : Type*} (s : Finset α) {P : V → α → Prop}
    (h : ∀ a ∈ s, IsSemialgebraic {x | P x a}) : IsSemialgebraic {x | ∃ a ∈ s, P x a} := by
  simpa only [Subtype.exists, exists_prop] using
    ofPred_exists_finite (P := fun x (a : s) ↦ P x a) fun a ↦ h a a.2

/-- The set where two polynomial maps into a finite-dimensional space agree is semialgebraic. -/
theorem ofPred_eq_of_mem_polyFun [FiniteDimensional ℝ W] {f g : V → W}
    (hf : ∀ l : Dual ℝ W, (fun v ↦ l (f v)) ∈ polyFun V)
    (hg : ∀ l : Dual ℝ W, (fun v ↦ l (g v)) ∈ polyFun V) : IsSemialgebraic {x | f x = g x} := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp
    ((IsSemialgebraic.singleton (0 : W)).preimage_of_mem_polyFun (g := fun x ↦ f x - g x)
      fun l ↦ ?_)
  · simp [sub_eq_zero]
  · simp only [map_sub]
    exact sub_mem (hf l) (hg l)

end IsSemialgebraic

/-! ### Semialgebraic maps -/

/-- Polynomial maps into a finite-dimensional space are semialgebraic. -/
theorem isSemialgebraicFun_of_mem_polyFun [FiniteDimensional ℝ W] {f : V → W}
    (hf : ∀ l : Dual ℝ W, (fun v ↦ l (f v)) ∈ polyFun V) : IsSemialgebraicFun f :=
  IsSemialgebraic.ofPred_eq_of_mem_polyFun (V := V × W)
    (fun l ↦ comp_mem_polyFun (g := Prod.fst)
      (fun l' ↦ linear_mem_polyFun (l' ∘ₗ LinearMap.fst ℝ V W)) (hf l))
    fun l ↦ linear_mem_polyFun (l ∘ₗ LinearMap.snd ℝ V W)

/-- Polynomial functions are semialgebraic. -/
theorem isSemialgebraicFun_of_mem_polyFun_real {f : V → ℝ} (hf : f ∈ polyFun V) :
    IsSemialgebraicFun f :=
  isSemialgebraicFun_of_mem_polyFun fun l ↦ by
    have : (fun v ↦ l (f v)) = fun v ↦ f v * l 1 := by
      funext v
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [this]
    exact mul_mem hf (const_mem_polyFun _)

/-- Linear maps into a finite-dimensional space are semialgebraic. -/
theorem _root_.ConvexAnalysis.LinearMap.isSemialgebraicFun [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] W) : IsSemialgebraicFun A :=
  isSemialgebraicFun_of_mem_polyFun fun l ↦ linear_mem_polyFun (l ∘ₗ A)

/-- The evaluation of a multivariate polynomial is semialgebraic. -/
@[fun_prop]
theorem isSemialgebraicFun_eval {ι : Type*} (q : MvPolynomial ι ℝ) :
    IsSemialgebraicFun fun x : ι → ℝ ↦ MvPolynomial.eval x q :=
  isSemialgebraicFun_of_mem_polyFun_real (eval_mem_polyFun (fun i ↦ LinearMap.proj i) q)

/-- The evaluation of a polynomial in one variable is semialgebraic. -/
@[fun_prop]
theorem isSemialgebraicFun_polynomial_eval (q : Polynomial ℝ) :
    IsSemialgebraicFun fun x : ℝ ↦ q.eval x :=
  isSemialgebraicFun_of_mem_polyFun_real (mem_polyFun_real_iff.2 ⟨q, fun _ ↦ rfl⟩)

/-- The identity is semialgebraic. -/
@[fun_prop]
theorem isSemialgebraicFun_id [FiniteDimensional ℝ V] : IsSemialgebraicFun fun v : V ↦ v :=
  LinearMap.isSemialgebraicFun LinearMap.id

/-- Constant maps are semialgebraic. -/
@[fun_prop]
theorem isSemialgebraicFun_const [FiniteDimensional ℝ W] (w : W) :
    IsSemialgebraicFun fun _ : V ↦ w :=
  isSemialgebraicFun_of_mem_polyFun fun l ↦ const_mem_polyFun (l w)

namespace IsSemialgebraic

/-- The preimage of a semialgebraic set under a semialgebraic map is semialgebraic. -/
theorem preimage {T : Set W} (hT : IsSemialgebraic T) {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraic (f ⁻¹' T) := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp
    (ofPred_exists (P := fun x y ↦ f x = y ∧ y ∈ T)
      (hf.inter (hT.preimage_linearMap (LinearMap.snd ℝ V W))))
  simp

/-- The image of a semialgebraic set under a semialgebraic map is semialgebraic. -/
theorem image {S : Set V} (hS : IsSemialgebraic S) {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraic (f '' S) := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp
    ((hS.preimage_linearMap (LinearMap.fst ℝ V W)).inter hf).image_snd
  simp

/-- Membership of a semialgebraic function in a semialgebraic set. -/
theorem ofPred_mem {T : Set W} (hT : IsSemialgebraic T) {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraic {x | f x ∈ T} :=
  hT.preimage hf

/-- Membership of a semialgebraic function in a finite set. -/
theorem ofPred_mem_finset (s : Finset W) {f : V → W} (hf : IsSemialgebraicFun f) :
    IsSemialgebraic {x | f x ∈ s} :=
  have := hf.finiteDimensional
  (Set.Finite.isSemialgebraic s.finite_toSet).preimage hf

end IsSemialgebraic

namespace IsSemialgebraicFun

/-- The composition of semialgebraic maps is semialgebraic. -/
@[fun_prop]
theorem comp {g : W → E} {f : V → W}
    (hg : IsSemialgebraicFun g) (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ g (f v) := by
  have h1 : IsSemialgebraic {p : (V × E) × W | f p.1.1 = p.2} :=
    hf.preimage_linearMap ((LinearMap.fst ℝ V E).prodMap (LinearMap.id (R := ℝ) (M := W)))
  have h2 : IsSemialgebraic {p : (V × E) × W | g p.2 = p.1.2} :=
    hg.preimage_linearMap ((LinearMap.snd ℝ (V × E) W).prod
      (LinearMap.snd ℝ V E ∘ₗ LinearMap.fst ℝ (V × E) W))
  refine (congrArg _ (ext fun x ↦ ?_)).mp (IsSemialgebraic.ofPred_exists
    (P := fun p w ↦ f p.1 = w ∧ g w = p.2) (h1.ofPred_and h2))
  simp

/-- A linear map applied to a semialgebraic map. -/
@[fun_prop]
theorem linearMap_comp [FiniteDimensional ℝ E] (A : W →ₗ[ℝ] E) {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ A (f v) :=
  (LinearMap.isSemialgebraicFun A).comp hf

/-- A linear equivalence applied to a semialgebraic map. -/
@[fun_prop]
theorem linearEquiv_comp (A : W ≃ₗ[ℝ] E) {f : V → W} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ A (f v) :=
  have := hf.finiteDimensional
  have := A.finiteDimensional
  hf.linearMap_comp A.toLinearMap

/-- A continuous linear map applied to a semialgebraic map. -/
@[fun_prop]
theorem continuousLinearMap_comp [TopologicalSpace W] [TopologicalSpace E] [FiniteDimensional ℝ E]
    (A : W →L[ℝ] E) {f : V → W} (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ A (f v) :=
  hf.linearMap_comp A.toLinearMap

/-- A continuous linear equivalence applied to a semialgebraic map. -/
@[fun_prop]
theorem continuousLinearEquiv_comp [TopologicalSpace W] [TopologicalSpace E] (A : W ≃L[ℝ] E)
    {f : V → W} (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ A (f v) :=
  hf.linearEquiv_comp A.toLinearEquiv

/-- A semialgebraic map after a linear map, between spaces of any dimension. -/
theorem comp_linearMap {f : V → W} (hf : IsSemialgebraicFun f) (A : E →ₗ[ℝ] V) :
    IsSemialgebraicFun fun v ↦ f (A v) :=
  hf.preimage_linearMap (A.prodMap (LinearMap.id (R := ℝ) (M := W)))

/-- Pairs of semialgebraic maps are semialgebraic. -/
@[fun_prop]
theorem prodMk {f : V → W} {g : V → E} (hf : IsSemialgebraicFun f)
    (hg : IsSemialgebraicFun g) : IsSemialgebraicFun fun v ↦ (f v, g v) := by
  have h1 : IsSemialgebraic {p : V × W × E | f p.1 = p.2.1} :=
    hf.preimage_linearMap ((LinearMap.id (R := ℝ) (M := V)).prodMap (LinearMap.fst ℝ W E))
  have h2 : IsSemialgebraic {p : V × W × E | g p.1 = p.2.2} :=
    hg.preimage_linearMap ((LinearMap.id (R := ℝ) (M := V)).prodMap (LinearMap.snd ℝ W E))
  refine (congrArg _ (ext fun x ↦ ?_)).mp (h1.ofPred_and h2)
  simp [Prod.ext_iff]

/-- The first component of a semialgebraic map. -/
@[fun_prop]
theorem fst {f : V → W × E} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ (f v).1 :=
  have := hf.finiteDimensional
  have : FiniteDimensional ℝ W := .of_surjective (LinearMap.fst ℝ W E) Prod.fst_surjective
  hf.linearMap_comp (LinearMap.fst ℝ W E)

/-- The second component of a semialgebraic map. -/
@[fun_prop]
theorem snd {f : V → W × E} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ (f v).2 :=
  have := hf.finiteDimensional
  have : FiniteDimensional ℝ E := .of_surjective (LinearMap.snd ℝ W E) Prod.snd_surjective
  hf.linearMap_comp (LinearMap.snd ℝ W E)

/-- The first projection is semialgebraic if its values are in a finite-dimensional space. -/
@[fun_prop]
theorem _root_.ConvexAnalysis.isSemialgebraicFun_fst [FiniteDimensional ℝ V] :
    IsSemialgebraicFun fun p : V × W ↦ p.1 :=
  LinearMap.isSemialgebraicFun (LinearMap.fst ℝ V W)

/-- The second projection is semialgebraic if its values are in a finite-dimensional space. -/
@[fun_prop]
theorem _root_.ConvexAnalysis.isSemialgebraicFun_snd [FiniteDimensional ℝ W] :
    IsSemialgebraicFun fun p : V × W ↦ p.2 :=
  LinearMap.isSemialgebraicFun (LinearMap.snd ℝ V W)

variable {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]

omit [Finite ι] in
/-- Coordinates of a family are semialgebraic. -/
@[fun_prop]
theorem _root_.ConvexAnalysis.isSemialgebraicFun_apply [∀ i, FiniteDimensional ℝ (X i)] (i : ι) :
    IsSemialgebraicFun fun x : ∀ i, X i ↦ x i :=
  LinearMap.isSemialgebraicFun (LinearMap.proj (R := ℝ) (φ := X) i)

/-- A map into a finite product is semialgebraic if its components are. -/
@[fun_prop]
theorem _root_.ConvexAnalysis.isSemialgebraicFun_pi {f : V → ∀ i, X i}
    (hf : ∀ i, IsSemialgebraicFun fun v ↦ f v i) : IsSemialgebraicFun f := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp (IsSemialgebraic.ofPred_forall_finite fun i ↦
    (hf i).preimage_linearMap ((LinearMap.id (R := ℝ) (M := V)).prodMap (LinearMap.proj i)))
  simp [funext_iff]

/-- A vector `![a, b, …]` with semialgebraic entries is semialgebraic. -/
@[fun_prop]
theorem vecCons {n : ℕ} {f : V → W} {g : V → Fin n → W} (hf : IsSemialgebraicFun f)
    (hg : IsSemialgebraicFun g) : IsSemialgebraicFun fun v ↦ Matrix.vecCons (f v) (g v) :=
  have := hf.finiteDimensional
  isSemialgebraicFun_pi fun i ↦ i.cases hf fun j ↦ (isSemialgebraicFun_apply j).comp hg

/-- The entries of a semialgebraic matrix function are semialgebraic. -/
theorem matrix_elem {m n : Type*} [Finite m] [Finite n] {f : V → Matrix m n ℝ}
    (hf : IsSemialgebraicFun f) (i : m) (j : n) : IsSemialgebraicFun fun v ↦ f v i j :=
  hf.linearMap_comp (Matrix.entryLinearMap ℝ ℝ i j)

/-- The coordinates of a semialgebraic map into `EuclideanSpace ℝ ι`, `WithLp 2 (H × K)` or a
similar space, as a map into the underlying space. -/
@[fun_prop]
theorem ofLp {p : ENNReal} {f : V → WithLp p W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ WithLp.ofLp (f v) :=
  hf.linearEquiv_comp (WithLp.linearEquiv p ℝ W)

/-- A semialgebraic map into `W` as a map into `WithLp p W`, for example `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem toLp {p : ENNReal} {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ WithLp.toLp p (f v) :=
  hf.linearEquiv_comp (WithLp.linearEquiv p ℝ W).symm

/-- The first component of a semialgebraic map into `WithLp p (W × E)`. -/
@[fun_prop]
theorem withLp_fst {p : ENNReal} {f : V → WithLp p (W × E)} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ (f v).fst :=
  hf.ofLp.fst

/-- The second component of a semialgebraic map into `WithLp p (W × E)`. -/
@[fun_prop]
theorem withLp_snd {p : ENNReal} {f : V → WithLp p (W × E)} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ (f v).snd :=
  hf.ofLp.snd

end IsSemialgebraicFun

/-! ### Algebraic operations -/

/-- A bilinear map `V → W → E` is semialgebraic if `V` and `E` are finite-dimensional. -/
theorem _root_.ConvexAnalysis.LinearMap.isSemialgebraicFun₂ [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ E] (B : V →ₗ[ℝ] W →ₗ[ℝ] E) :
    IsSemialgebraicFun fun p : V × W ↦ B p.1 p.2 := by
  refine isSemialgebraicFun_of_mem_polyFun fun l ↦ ?_
  let b := finBasis ℝ V
  have : (fun p : V × W ↦ l (B p.1 p.2)) =
      ∑ i, (fun p : V × W ↦ b.coord i p.1) * fun p : V × W ↦ l (B (b i) p.2) := by
    funext p
    conv_lhs => rw [← b.sum_repr p.1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.mul_apply, Basis.coord_apply]
  rw [this]
  exact sum_mem fun i _ ↦ mul_mem (linear_mem_polyFun (b.coord i ∘ₗ LinearMap.fst ℝ V W))
    (linear_mem_polyFun (l ∘ₗ B (b i) ∘ₗ LinearMap.snd ℝ V W))

namespace IsSemialgebraicFun

section Module

variable {f g : V → W}

/-- Sums of semialgebraic maps are semialgebraic. -/
@[fun_prop]
theorem add (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ f v + g v :=
  have := hf.finiteDimensional
  (hf.prodMk hg).linearMap_comp (LinearMap.fst ℝ W W + LinearMap.snd ℝ W W)

/-- Negatives of semialgebraic maps are semialgebraic. -/
@[fun_prop]
theorem neg (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ -f v :=
  hf.linearEquiv_comp (LinearEquiv.neg ℝ)

/-- Differences of semialgebraic maps are semialgebraic. -/
@[fun_prop]
theorem sub (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ f v - g v :=
  have := hf.finiteDimensional
  (hf.prodMk hg).linearMap_comp (LinearMap.fst ℝ W W - LinearMap.snd ℝ W W)

/-- Products of a semialgebraic function and a semialgebraic map are semialgebraic. -/
@[fun_prop]
theorem smul {c : V → ℝ} (hc : IsSemialgebraicFun c) (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ c v • f v :=
  have := hf.finiteDimensional
  (LinearMap.isSemialgebraicFun₂ (LinearMap.lsmul ℝ W)).comp (hc.prodMk hf)

/-- Finite sums of semialgebraic maps are semialgebraic. -/
@[fun_prop]
theorem finset_sum [FiniteDimensional ℝ W] {α : Type*} (s : Finset α) {f : α → V → W}
    (hf : ∀ a ∈ s, IsSemialgebraicFun (f a)) : IsSemialgebraicFun fun v ↦ ∑ a ∈ s, f a v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemialgebraicFun_const (V := V) (0 : W)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- A map defined by cases is semialgebraic if the condition and both maps are. (`fun_prop` needs a
discharger for the condition: `fun_prop (disch := semialg)`, or `semialg`.) -/
@[fun_prop]
theorem ite {P : V → Prop} [DecidablePred P] (hP : IsSemialgebraic {v | P v})
    (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ if P v then f v else g v := by
  have hP' : IsSemialgebraic {p : V × W | P p.1} :=
    hP.preimage_linearMap (LinearMap.fst ℝ V W)
  refine (congrArg _ (ext fun p ↦ ?_)).mp
    ((hP'.ofPred_and hf).ofPred_or (hP'.ofPred_not.ofPred_and hg))
  by_cases h : P p.1 <;> simp [h]

end Module

variable {f g : V → ℝ}

/-- Products of semialgebraic functions are semialgebraic. -/
@[fun_prop]
theorem mul (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ f v * g v :=
  hf.smul hg

/-- Powers of semialgebraic functions are semialgebraic. -/
@[fun_prop]
theorem pow (hf : IsSemialgebraicFun f) (n : ℕ) : IsSemialgebraicFun fun v ↦ f v ^ n := by
  induction n with
  | zero => simpa using isSemialgebraicFun_const (V := V) (1 : ℝ)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Finite products of semialgebraic functions are semialgebraic. -/
@[fun_prop]
theorem finset_prod {α : Type*} (s : Finset α) {f : α → V → ℝ}
    (hf : ∀ a ∈ s, IsSemialgebraicFun (f a)) : IsSemialgebraicFun fun v ↦ ∏ a ∈ s, f a v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemialgebraicFun_const (V := V) (1 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

end IsSemialgebraicFun

/-! ### Atomic formulas -/

namespace IsSemialgebraic

/-- Equations between semialgebraic maps. -/
theorem ofPred_eq {f g : V → W} (hf : IsSemialgebraicFun f)
    (hg : IsSemialgebraicFun g) : IsSemialgebraic {x | f x = g x} := by
  have := hf.finiteDimensional
  refine (congrArg _ (ext fun x ↦ ?_)).mp
    ((IsSemialgebraic.singleton (0 : W)).preimage (hf.sub hg))
  simp [sub_eq_zero]

variable {f g : V → ℝ}

/-- Strict inequalities between semialgebraic functions. -/
theorem ofPred_lt (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraic {x | f x < g x} := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp ((ofPred_pos_of_mem_polyFun
    (linear_mem_polyFun (V := ℝ) LinearMap.id)).preimage (hg.sub hf))
  simp

/-- Inequalities between semialgebraic functions. -/
theorem ofPred_le (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraic {x | f x ≤ g x} := by
  simpa only [not_lt] using (ofPred_lt hg hf).ofPred_not

end IsSemialgebraic

namespace IsSemialgebraic

/-- A set as the set of its points, so that `semialg` can unfold what membership means. -/
theorem of_ofPred_mem {S : Set V} (h : IsSemialgebraic {x | x ∈ S}) : IsSemialgebraic S :=
  h

/-- A semialgebraic predicate of a semialgebraic map. -/
theorem ofPred_pred {R : W → Prop} (hR : IsSemialgebraic {y | R y}) {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraic {x | R (f x)} :=
  hR.preimage hf

/-- A semialgebraic relation between two semialgebraic maps. -/
theorem ofPred_rel {R : W → E → Prop} (hR : IsSemialgebraic {p : W × E | R p.1 p.2}) {f : V → W}
    {g : V → E} (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraic {x | R (f x) (g x)} :=
  hR.preimage (hf.prodMk hg)

/-- Membership in a set that depends on a parameter, both given by semialgebraic maps. -/
theorem ofPred_mem_family {C : W → Set E} (hC : IsSemialgebraic {p : W × E | p.2 ∈ C p.1})
    {f : V → W} {g : V → E} (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraic {x | g x ∈ C (f x)} :=
  hC.preimage (hf.prodMk hg)

end IsSemialgebraic

/-- `semialg` proves that a set `{x | φ x}` in a real vector space is semialgebraic by following the
formula `φ`: connectives, quantifiers over vector spaces, finite types and finite sets, equations
and inequalities between semialgebraic functions, membership in intervals, balls, finite sets and
sets that are semialgebraic by a hypothesis. It also proves `IsSemialgebraicFun f`, by `fun_prop`
with `semialg` for the conditions of functions defined by cases and for the sets in an infimum. It
leaves the parts of a formula that it cannot prove as goals, and fails with a hint if no rule
applies. What it does not support is listed in the implementation notes of `Definable.lean`. -/
syntax (name := semialg) "semialg" : tactic

/-- One step of the tactic `semialg`. -/
syntax (name := semialgStep) "semialg_step" : tactic

macro_rules
  | `(tactic| semialg_step) => `(tactic| first
    | with_reducible assumption
    | with_reducible intro _
    | with_reducible exact IsSemialgebraic.ofPred_const _
    | with_reducible apply IsSemialgebraic.ofPred_and
    | with_reducible apply IsSemialgebraic.ofPred_or
    | with_reducible apply IsSemialgebraic.ofPred_not
    | (with_reducible apply IsSemialgebraic.ofPred_forall_mem_finset; intro _ _)
    | (with_reducible apply IsSemialgebraic.ofPred_exists_mem_finset; intro _ _)
    | (with_reducible apply IsSemialgebraic.ofPred_forall_finite; intro)
    | (with_reducible apply IsSemialgebraic.ofPred_exists_finite; intro)
    | with_reducible apply IsSemialgebraic.ofPred_imp
    | with_reducible apply IsSemialgebraic.ofPred_iff
    | with_reducible apply IsSemialgebraic.ofPred_exists
    | with_reducible apply IsSemialgebraic.ofPred_forall
    | ((with_reducible refine IsSemialgebraic.ofPred_lt ?_ ?_) <;> fun_prop (disch := semialg))
    | ((with_reducible refine IsSemialgebraic.ofPred_le ?_ ?_) <;> fun_prop (disch := semialg))
    | ((with_reducible refine IsSemialgebraic.ofPred_eq ?_ ?_) <;> fun_prop (disch := semialg))
    | ((with_reducible refine IsSemialgebraic.ofPred_mem (by assumption) ?_)
        <;> fun_prop (disch := semialg))
    | ((with_reducible refine IsSemialgebraic.ofPred_mem_finset _ ?_)
        <;> fun_prop (disch := semialg))
    | ((with_reducible refine IsSemialgebraic.ofPred_mem_family (by assumption) ?_ ?_)
        <;> fun_prop (disch := semialg))
    | ((with_reducible refine IsSemialgebraic.ofPred_rel (by assumption) ?_ ?_)
        <;> fun_prop (disch := semialg))
    | ((with_reducible refine IsSemialgebraic.ofPred_pred (by assumption) ?_)
        <;> fun_prop (disch := semialg))
    | simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_sdiff, mem_univ,
        mem_empty_iff_false, mem_insert_iff, mem_singleton_iff, mem_prod, mem_iInter, mem_iUnion,
        mem_image, mem_range, mem_preimage, mem_Icc, mem_Ico, mem_Ioc, mem_Ioo, mem_Ici, mem_Ioi,
        mem_Iic, mem_Iio, Metric.mem_ball, Metric.mem_closedBall, mem_sphere_iff_norm,
        Finset.mem_coe, ExistsUnique, Pi.le_def, Prod.le_def]
    | (with_reducible refine IsSemialgebraic.of_ofPred_mem ?_
       simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_sdiff, mem_univ,
        mem_empty_iff_false, mem_insert_iff, mem_singleton_iff, mem_prod, mem_iInter, mem_iUnion,
        mem_image, mem_range, mem_preimage, mem_Icc, mem_Ico, mem_Ioc, mem_Ioo, mem_Ici, mem_Ioi,
        mem_Iic, mem_Iio, Metric.mem_ball, Metric.mem_closedBall, mem_sphere_iff_norm,
        Finset.mem_coe])
    | fun_prop (disch := semialg))

macro_rules
  | `(tactic| semialg) => `(tactic| first
    | (semialg_step <;> repeat' semialg_step)
    | fail "semialg: no rule applies to this goal. It must have the form\n  \
        IsSemialgebraic {x | φ x} with a first-order formula φ, or IsSemialgebraicFun f.\n\
        Facts about sets, relations and functions that occur in it (for example\n  \
        IsSemialgebraic S, IsSemialgebraic (closure S), IsSemialgebraicFun f) must be in the \
        context.")

end ConvexAnalysis
