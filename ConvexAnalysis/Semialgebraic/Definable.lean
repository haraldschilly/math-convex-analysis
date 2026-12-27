/-
Copyright (c) 2026 Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten. All rights reserved.
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuichiro Hoshi, Junnosuke Koizumi, Christian Merten, Harald Schilly, Claude Opus 5.6

Adapted from the project oka (https://github.com/chrisflav/oka, Apache License 2.0),
commit 60e2b6115f79362c3e0f96899499808f451c494d, file
`Oka/Geometry/RealAlgebraic/Semialgebraic/Definable.lean`.
Changes: the rules for connectives and quantifiers and the idea of the tactic `semialg` follow the
source; quantifiers over any finite-dimensional space instead of `ℝ` and `κ → ℝ`; atomic formulas
between semialgebraic functions, proved by `fun_prop`, instead of polynomial functions with a
tactic of their own; everything on semialgebraic functions is new.
-/
module

public import ConvexAnalysis.Semialgebraic.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Real.Sqrt

/-!
# Semialgebraic functions and first-order descriptions of semialgebraic sets

A map `f : V → W` between real vector spaces is *semialgebraic* if its graph is a semialgebraic
subset of `V × W`. By the Tarski–Seidenberg theorem every set `{x | φ x}` is semialgebraic whose
description `φ` is built from inequalities and equations between semialgebraic functions and from
membership in semialgebraic sets by `∧`, `∨`, `¬`, `→`, `↔` and by quantifiers over
finite-dimensional spaces and finite types. The tactic `semialg` proves this by following the
formula, and `fun_prop` proves that the functions in it are semialgebraic.

## Main definitions

* `ConvexAnalysis.IsSemialgebraicFun f`: the map `f : V → W` has a semialgebraic graph.

## Main statements

* Rules for sets `{x | φ x}`: `ConvexAnalysis.IsSemialgebraic.ofPred_and` and the like for the
  connectives, `ConvexAnalysis.IsSemialgebraic.ofPred_exists`,
  `ConvexAnalysis.IsSemialgebraic.ofPred_forall` for quantifiers over a finite-dimensional space,
  `ConvexAnalysis.IsSemialgebraic.ofPred_lt` and the like for atomic formulas.
* `ConvexAnalysis.IsSemialgebraicFun.comp`: compositions of semialgebraic maps are semialgebraic;
  `ConvexAnalysis.IsSemialgebraic.preimage`, `ConvexAnalysis.IsSemialgebraic.image`: preimages and
  images of semialgebraic sets under them.
* Semialgebraic functions: linear and polynomial maps, sums, products, quotients, absolute values,
  maxima and minima, square roots, inner products and norms, functions defined by cases.
* `ConvexAnalysis.IsSemialgebraicFun.sInf`, `ConvexAnalysis.IsSemialgebraicFun.iInf`: the infimum
  over a parameter in a finite-dimensional space is a semialgebraic function;
  `ConvexAnalysis.IsSemialgebraic.isSemialgebraicFun_infDist`: the distance to a semialgebraic set.

## Implementation notes

`semialg` applies one rule after the other. A quantifier over `y : W` replaces the space `V` by
`V × W`, so the variables are nested pairs, and `fun_prop` sees through the projections. It leaves
the atomic formulas it cannot prove as goals. To use that a set `S` or a function `f` is
semialgebraic, have the fact in the local context; `fun_prop` also uses lemmas with its attribute.
Sets like `{(x, y) | ‖x - y‖ < 1}` have to be written as `{p | ‖p.1 - p.2‖ < 1}`.

Values must be in a finite-dimensional space, since a map with values in a space of infinite
dimension has a graph described by infinitely many equations. An infimum in `ℝ` that does not exist
is `0` by convention; the theorems on infima hold with this convention.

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

/-- A map between real vector spaces is *semialgebraic* if its graph is a semialgebraic set. -/
@[fun_prop]
def IsSemialgebraicFun (f : V → W) : Prop :=
  IsSemialgebraic {p : V × W | f p.1 = p.2}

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

/-- **Existential quantifiers** over a finite-dimensional space: the Tarski–Seidenberg theorem. -/
theorem ofPred_exists [FiniteDimensional ℝ W] {P : V → W → Prop}
    (h : IsSemialgebraic {p : V × W | P p.1 p.2}) : IsSemialgebraic {x | ∃ y, P x y} := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp h.image_fst
  simp

/-- **Universal quantifiers** over a finite-dimensional space. -/
theorem ofPred_forall [FiniteDimensional ℝ W] {P : V → W → Prop}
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
  isSemialgebraicFun_of_mem_polyFun fun l ↦ comp_mem_polyFun
    (p := fun t ↦ l t) (g := f)
    (fun l' ↦ by
      have : (fun v ↦ l' (f v)) = fun v ↦ f v * l' 1 := by
        funext v
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      rw [this]
      exact mul_mem hf (const_mem_polyFun _)) (linear_mem_polyFun l)

/-- Linear maps into a finite-dimensional space are semialgebraic. -/
theorem _root_.ConvexAnalysis.LinearMap.isSemialgebraicFun [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] W) : IsSemialgebraicFun A :=
  isSemialgebraicFun_of_mem_polyFun fun l ↦ linear_mem_polyFun (l ∘ₗ A)

/-- The evaluation of a multivariate polynomial is semialgebraic. -/
@[fun_prop]
theorem isSemialgebraicFun_eval {ι : Type*} (q : MvPolynomial ι ℝ) :
    IsSemialgebraicFun fun x : ι → ℝ ↦ MvPolynomial.eval x q :=
  isSemialgebraicFun_of_mem_polyFun_real (eval_mem_polyFun (fun i ↦ LinearMap.proj i) q)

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
theorem preimage [FiniteDimensional ℝ W] {T : Set W} (hT : IsSemialgebraic T) {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraic (f ⁻¹' T) := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp
    (ofPred_exists (P := fun x y ↦ f x = y ∧ y ∈ T)
      (hf.inter (hT.preimage_linearMap (LinearMap.snd ℝ V W))))
  simp

/-- The image of a semialgebraic set under a semialgebraic map is semialgebraic. -/
theorem image [FiniteDimensional ℝ V] {S : Set V} (hS : IsSemialgebraic S) {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraic (f '' S) := by
  refine (congrArg _ (ext fun x ↦ ?_)).mp
    ((hS.preimage_linearMap (LinearMap.fst ℝ V W)).inter hf).image_snd
  simp

/-- Membership of a semialgebraic function in a semialgebraic set. -/
theorem ofPred_mem [FiniteDimensional ℝ W] {T : Set W} (hT : IsSemialgebraic T) {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraic {x | f x ∈ T} :=
  hT.preimage hf

end IsSemialgebraic

namespace IsSemialgebraicFun

/-- The composition of semialgebraic maps is semialgebraic. -/
@[fun_prop]
theorem comp [FiniteDimensional ℝ W] {g : W → E} {f : V → W}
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
theorem linearMap_comp [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] (A : W →ₗ[ℝ] E)
    {f : V → W} (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ A (f v) :=
  (LinearMap.isSemialgebraicFun A).comp hf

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
theorem fst [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] {f : V → W × E}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ (f v).1 :=
  hf.linearMap_comp (LinearMap.fst ℝ W E)

/-- The second component of a semialgebraic map. -/
@[fun_prop]
theorem snd [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] {f : V → W × E}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ (f v).2 :=
  hf.linearMap_comp (LinearMap.snd ℝ W E)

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

/-- The entries of a semialgebraic matrix function are semialgebraic. -/
theorem matrix_elem {m n : Type*} [Finite m] [Finite n] {f : V → Matrix m n ℝ}
    (hf : IsSemialgebraicFun f) (i : m) (j : n) : IsSemialgebraicFun fun v ↦ f v i j :=
  hf.linearMap_comp (Matrix.entryLinearMap ℝ ℝ i j)

/-- The coordinates of a semialgebraic map into `EuclideanSpace ℝ ι`, `WithLp 2 (H × K)` or a
similar space, as a map into the underlying space. -/
@[fun_prop]
theorem ofLp {p : ENNReal} [FiniteDimensional ℝ W] {f : V → WithLp p W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ WithLp.ofLp (f v) :=
  hf.linearMap_comp (WithLp.linearEquiv p ℝ W).toLinearMap

/-- A semialgebraic map into `W` as a map into `WithLp p W`, for example `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem toLp {p : ENNReal} [FiniteDimensional ℝ W] {f : V → W}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ WithLp.toLp p (f v) :=
  hf.linearMap_comp (WithLp.linearEquiv p ℝ W).symm.toLinearMap

/-- The first component of a semialgebraic map into `WithLp p (W × E)`. -/
@[fun_prop]
theorem withLp_fst {p : ENNReal} [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    {f : V → WithLp p (W × E)} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ (f v).fst :=
  hf.ofLp.fst

/-- The second component of a semialgebraic map into `WithLp p (W × E)`. -/
@[fun_prop]
theorem withLp_snd {p : ENNReal} [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    {f : V → WithLp p (W × E)} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ (f v).snd :=
  hf.ofLp.snd

end IsSemialgebraicFun

/-! ### Algebraic operations -/

/-- A bilinear map between finite-dimensional spaces is semialgebraic. -/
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

variable [FiniteDimensional ℝ W] {f g : V → W}

/-- Sums of semialgebraic maps are semialgebraic. -/
@[fun_prop]
theorem add (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ f v + g v :=
  (hf.prodMk hg).linearMap_comp (LinearMap.fst ℝ W W + LinearMap.snd ℝ W W)

/-- Negatives of semialgebraic maps are semialgebraic. -/
@[fun_prop]
theorem neg (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ -f v :=
  hf.linearMap_comp (-LinearMap.id)

/-- Differences of semialgebraic maps are semialgebraic. -/
@[fun_prop]
theorem sub (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ f v - g v :=
  (hf.prodMk hg).linearMap_comp (LinearMap.fst ℝ W W - LinearMap.snd ℝ W W)

/-- Products of a semialgebraic function and a semialgebraic map are semialgebraic. -/
@[fun_prop]
theorem smul {c : V → ℝ} (hc : IsSemialgebraicFun c) (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ c v • f v :=
  (LinearMap.isSemialgebraicFun₂ (LinearMap.lsmul ℝ W)).comp (hc.prodMk hf)

/-- Finite sums of semialgebraic maps are semialgebraic. -/
@[fun_prop]
theorem finset_sum {α : Type*} (s : Finset α) {f : α → V → W}
    (hf : ∀ a ∈ s, IsSemialgebraicFun (f a)) : IsSemialgebraicFun fun v ↦ ∑ a ∈ s, f a v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemialgebraicFun_const (V := V) (0 : W)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

omit [FiniteDimensional ℝ W] in
/-- A map defined by cases is semialgebraic if the condition and both maps are. -/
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

/-- Equations between semialgebraic maps into a finite-dimensional space. -/
theorem ofPred_eq [FiniteDimensional ℝ W] {f g : V → W} (hf : IsSemialgebraicFun f)
    (hg : IsSemialgebraicFun g) : IsSemialgebraic {x | f x = g x} := by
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

/-- One step of the tactic `semialg`. -/
macro (name := semialgStep) "semialg_step" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible exact IsSemialgebraic.ofPred_const _
  | with_reducible apply IsSemialgebraic.ofPred_and
  | with_reducible apply IsSemialgebraic.ofPred_or
  | with_reducible apply IsSemialgebraic.ofPred_not
  | (with_reducible apply IsSemialgebraic.ofPred_forall_finite; intro)
  | (with_reducible apply IsSemialgebraic.ofPred_exists_finite; intro)
  | with_reducible apply IsSemialgebraic.ofPred_imp
  | with_reducible apply IsSemialgebraic.ofPred_iff
  | with_reducible apply IsSemialgebraic.ofPred_exists
  | with_reducible apply IsSemialgebraic.ofPred_forall
  | ((with_reducible refine IsSemialgebraic.ofPred_lt ?_ ?_) <;> fun_prop)
  | ((with_reducible refine IsSemialgebraic.ofPred_le ?_ ?_) <;> fun_prop)
  | ((with_reducible refine IsSemialgebraic.ofPred_eq ?_ ?_) <;> fun_prop)
  | ((with_reducible refine IsSemialgebraic.ofPred_mem (by assumption) ?_); fun_prop))

/-- `semialg` proves that a set `{x | φ x}` in a real vector space is semialgebraic by following the
formula `φ`: connectives, quantifiers over finite-dimensional spaces and finite types, inequalities
and equations between semialgebraic functions (proved by `fun_prop`), membership in sets that are
semialgebraic by a hypothesis. It leaves the parts that it cannot prove as goals, and fails if no
rule applies. -/
macro (name := semialg) "semialg" : tactic => `(tactic| semialg_step <;> repeat' semialg_step)

/-! ### Further functions -/

namespace IsSemialgebraicFun

variable {f g : V → ℝ}

/-- The reciprocal of a semialgebraic function is semialgebraic. -/
@[fun_prop]
protected theorem inv (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ (f v)⁻¹ := by
  refine IsSemialgebraicFun.comp (g := fun t : ℝ ↦ t⁻¹) ?_ hf
  have : IsSemialgebraic {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0 ∨ p.1 * p.2 = 1} := by semialg
  refine (congrArg _ (ext fun p ↦ ?_)).mp this
  simp only [mem_ofPred_eq]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · simp [h1, h2]
    · exact inv_eq_of_mul_eq_one_right h
  · intro h
    by_cases h1 : p.1 = 0
    · exact .inl ⟨h1, by rw [← h, h1, inv_zero]⟩
    · exact .inr (by rw [← h, mul_inv_cancel₀ h1])

/-- Quotients of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem div (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ f v / g v := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

/-- Maxima of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem max (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ max (f v) (g v) := by
  classical
  simpa only [max_def] using ite (IsSemialgebraic.ofPred_le hf hg) hg hf

/-- Minima of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem min (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ min (f v) (g v) := by
  classical
  simpa only [min_def] using ite (IsSemialgebraic.ofPred_le hf hg) hf hg

/-- Absolute values of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem abs (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ |f v| :=
  hf.max hf.neg

/-- Square roots of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem sqrt (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ √(f v) := by
  refine IsSemialgebraicFun.comp (g := fun t : ℝ ↦ √t) ?_ hf
  have : IsSemialgebraic {p : ℝ × ℝ | p.2 * p.2 = p.1 ∧ 0 ≤ p.2 ∨ p.1 < 0 ∧ p.2 = 0} := by
    semialg
  refine (congrArg _ (ext fun p ↦ ?_)).mp this
  exact Real.sqrt_eq_cases.symm

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Inner products of semialgebraic maps are semialgebraic. -/
@[fun_prop]
protected theorem inner {f g : V → H} (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ inner ℝ (f v) (g v) := by
  have := (LinearMap.isSemialgebraicFun₂ (innerₗ H)).comp (hf.prodMk hg)
  simpa using this

/-- Norms of semialgebraic maps into an inner product space are semialgebraic. -/
@[fun_prop]
protected theorem norm {f : V → H} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ ‖f v‖ := by
  simpa only [norm_eq_sqrt_real_inner] using (hf.inner hf).sqrt

/-- Distances between semialgebraic maps into an inner product space are semialgebraic. -/
@[fun_prop]
protected theorem dist {f g : V → H} (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ dist (f v) (g v) := by
  simpa only [dist_eq_norm] using (hf.sub hg).norm

end InnerProductSpace

/-! ### Infima over a parameter -/

/-- **The infimum of a semialgebraic family of sets of real numbers** is a semialgebraic function of
the parameter. Where the set is empty or not bounded below, `sInf` is `0` by convention. -/
protected theorem sInf {S : V → Set ℝ} (hS : IsSemialgebraic {p : V × ℝ | p.2 ∈ S p.1}) :
    IsSemialgebraicFun fun v ↦ sInf (S v) := by
  have hglb : IsSemialgebraic {p : V × ℝ | IsGLB (S p.1) p.2} := by
    have h1 : IsSemialgebraic {p : (V × ℝ) × ℝ | p.2 ∈ S p.1.1} :=
      hS.preimage_linearMap ((LinearMap.fst ℝ V ℝ ∘ₗ LinearMap.fst ℝ (V × ℝ) ℝ).prod
        (LinearMap.snd ℝ (V × ℝ) ℝ))
    have h2 : IsSemialgebraic {p : ((V × ℝ) × ℝ) × ℝ | p.2 ∈ S p.1.1.1} :=
      hS.preimage_linearMap ((LinearMap.fst ℝ V ℝ ∘ₗ LinearMap.fst ℝ (V × ℝ) ℝ ∘ₗ
        LinearMap.fst ℝ ((V × ℝ) × ℝ) ℝ).prod (LinearMap.snd ℝ ((V × ℝ) × ℝ) ℝ))
    have r1 : IsSemialgebraicFun fun p : (V × ℝ) × ℝ ↦ p.1.2 :=
      LinearMap.isSemialgebraicFun (LinearMap.snd ℝ V ℝ ∘ₗ LinearMap.fst ℝ (V × ℝ) ℝ)
    have r2 : IsSemialgebraicFun fun p : (V × ℝ) × ℝ ↦ p.2 :=
      LinearMap.isSemialgebraicFun (LinearMap.snd ℝ (V × ℝ) ℝ)
    have r3 : IsSemialgebraicFun fun p : ((V × ℝ) × ℝ) × ℝ ↦ p.1.2 :=
      LinearMap.isSemialgebraicFun (LinearMap.snd ℝ (V × ℝ) ℝ ∘ₗ
        LinearMap.fst ℝ ((V × ℝ) × ℝ) ℝ)
    have r4 : IsSemialgebraicFun fun p : ((V × ℝ) × ℝ) × ℝ ↦ p.2 :=
      LinearMap.isSemialgebraicFun (LinearMap.snd ℝ ((V × ℝ) × ℝ) ℝ)
    have : IsSemialgebraic {p : V × ℝ | (∀ t, t ∈ S p.1 → p.2 ≤ t) ∧
        ∀ s, (∀ t, t ∈ S p.1 → s ≤ t) → s ≤ p.2} := by
      semialg
    exact this
  have hnot : IsSemialgebraic {p : V × ℝ | ∃ t, IsGLB (S p.1) t} :=
    IsSemialgebraic.ofPred_exists (hglb.preimage_linearMap
      ((LinearMap.fst ℝ V ℝ ∘ₗ LinearMap.fst ℝ (V × ℝ) ℝ).prod (LinearMap.snd ℝ (V × ℝ) ℝ)))
  have hzero : IsSemialgebraic {p : V × ℝ | p.2 = 0} :=
    IsSemialgebraic.ofPred_eq_zero_of_mem_polyFun (linear_mem_polyFun (LinearMap.snd ℝ V ℝ))
  refine (congrArg _ (ext fun p ↦ ?_)).mp
    (hglb.ofPred_or (hnot.ofPred_not.ofPred_and hzero))
  simp only [mem_ofPred_eq]
  by_cases h : ∃ t, IsGLB (S p.1) t
  · obtain ⟨t, ht⟩ := h
    have hne : (S p.1).Nonempty := by
      by_contra hempty
      have h0 := not_nonempty_iff_eq_empty.1 hempty
      rw [h0, isGLB_empty_iff] at ht
      exact not_isTop t ht
    have hiff : IsGLB (S p.1) p.2 ↔ sInf (S p.1) = p.2 :=
      ⟨fun h ↦ (Real.isGLB_sInf hne ht.bddBelow).unique h,
        fun h ↦ h ▸ Real.isGLB_sInf hne ht.bddBelow⟩
    rw [hiff]
    exact ⟨fun h ↦ h.elim id fun h ↦ absurd ⟨t, ht⟩ h.1, .inl⟩
  · have h0 : sInf (S p.1) = 0 := by
      rcases (S p.1).eq_empty_or_nonempty with he | hne
      · rw [he, Real.sInf_empty]
      · exact Real.sInf_of_not_bddBelow fun hb ↦ h ⟨_, Real.isGLB_sInf hne hb⟩
    rw [h0]
    exact ⟨fun h' ↦ h'.elim (fun h' ↦ absurd ⟨_, h'⟩ h) fun h' ↦ h'.2.symm,
      fun h' ↦ .inr ⟨h, h'.symm⟩⟩

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- **The infimum over a parameter** in a finite-dimensional space: if `(v, w) ↦ f v w` is
semialgebraic, so is `v ↦ ⨅ w, f v w`. Where `f v` is not bounded below, the value is `0` by
convention. -/
@[fun_prop]
protected theorem iInf {f : V → W → ℝ} (hf : IsSemialgebraicFun fun p : V × W ↦ f p.1 p.2) :
    IsSemialgebraicFun fun v ↦ ⨅ w, f v w := by
  refine IsSemialgebraicFun.sInf (S := fun v ↦ range (f v)) ?_
  have : IsSemialgebraicFun fun q : (V × ℝ) × W ↦ f q.1.1 q.2 :=
    hf.comp (f := fun q : (V × ℝ) × W ↦ (q.1.1, q.2)) (by fun_prop)
  have : IsSemialgebraic {p : V × ℝ | ∃ w, f p.1 w = p.2} := by semialg
  exact this

/-- The supremum over a parameter in a finite-dimensional space. Where `f v` is not bounded above,
the value is `0` by convention. -/
@[fun_prop]
protected theorem iSup {f : V → W → ℝ} (hf : IsSemialgebraicFun fun p : V × W ↦ f p.1 p.2) :
    IsSemialgebraicFun fun v ↦ ⨆ w, f v w := by
  have h (v : V) : ⨆ w, f v w = -⨅ w, -f v w := by
    rw [_root_.iInf, Real.sInf_def, neg_neg, _root_.iSup]
    congr 1
    ext t
    simp
  simpa only [h] using (IsSemialgebraicFun.iInf (f := fun v w ↦ -f v w) hf.neg).neg

/-- The infimum over a parameter with constraints: if `f` and the set of pairs `(v, w)` with
`w ∈ C v` are semialgebraic, so is `v ↦ inf {f v w | w ∈ C v}`. Where this set is empty or not
bounded below, the value is `0` by convention. -/
protected theorem sInf_image {f : V → W → ℝ} (hf : IsSemialgebraicFun fun p : V × W ↦ f p.1 p.2)
    {C : V → Set W} (hC : IsSemialgebraic {p : V × W | p.2 ∈ C p.1}) :
    IsSemialgebraicFun fun v ↦ sInf (f v '' C v) := by
  refine IsSemialgebraicFun.sInf (S := fun v ↦ f v '' C v) ?_
  have h1 : IsSemialgebraicFun fun q : (V × ℝ) × W ↦ f q.1.1 q.2 :=
    hf.comp (f := fun q : (V × ℝ) × W ↦ (q.1.1, q.2)) (by fun_prop)
  have h2 : IsSemialgebraic {q : (V × ℝ) × W | q.2 ∈ C q.1.1} :=
    hC.preimage (f := fun q : (V × ℝ) × W ↦ (q.1.1, q.2)) (by fun_prop)
  have : IsSemialgebraic {p : V × ℝ | ∃ w, w ∈ C p.1 ∧ f p.1 w = p.2} := by semialg
  exact this

end IsSemialgebraicFun

/-- **The distance to a semialgebraic set** in a finite-dimensional inner product space is a
semialgebraic function (variant of [ABS, Lemma 2.3][AttouchBolteSvaiter2013], which is on the square
of the distance). For the empty set it is `0` by convention. -/
theorem IsSemialgebraic.isSemialgebraicFun_infDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {S : Set H} (hS : IsSemialgebraic S) :
    IsSemialgebraicFun fun x ↦ Metric.infDist x S := by
  have := IsSemialgebraicFun.sInf_image (f := fun x y : H ↦ dist x y) (C := fun _ ↦ S)
    (by fun_prop) (hS.preimage_linearMap (LinearMap.snd ℝ H H))
  simpa only [Metric.infDist_eq_iInf, sInf_image'] using this

end ConvexAnalysis
