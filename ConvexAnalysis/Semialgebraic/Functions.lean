/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.6
-/
module

public import ConvexAnalysis.Semialgebraic.Definable
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Semialgebraic functions: norms, matrices, infima over a parameter

Rules for the functions of optimization, all by first-order descriptions of their graphs
(`Definable.lean`): quotients, maxima, square roots, matrix operations, norms, and the infimum and
the supremum over a parameter. The attribute `fun_prop` makes them available to `fun_prop` and to
the tactic `semialg`. Closure and interior of a semialgebraic set are semialgebraic.

## Main definitions

* `ConvexAnalysis.SemialgebraicNorm G`: the class of normed spaces with a semialgebraic norm, with
  instances for finite-dimensional inner product spaces, supremum norms and the Frobenius norm.

## Main statements

* `ConvexAnalysis.IsSemialgebraicFun.div`, `ConvexAnalysis.IsSemialgebraicFun.max`,
  `ConvexAnalysis.IsSemialgebraicFun.abs`, `ConvexAnalysis.IsSemialgebraicFun.sqrt`,
  `ConvexAnalysis.IsSemialgebraicFun.posPart`, `ConvexAnalysis.IsSemialgebraicFun.zpow`.
* `ConvexAnalysis.IsSemialgebraicFun.mulVec`, `ConvexAnalysis.IsSemialgebraicFun.matrix_mul`,
  `ConvexAnalysis.IsSemialgebraicFun.det`, `ConvexAnalysis.IsSemialgebraicFun.matrix_of`: matrix
  operations, and the matrix with given entries.
* `ConvexAnalysis.IsSemialgebraicFun.card_filter`,
  `ConvexAnalysis.IsSemialgebraicFun.card_filter_ne_zero`: the number of indices with a
  semialgebraic property, and the number of nonzero entries.
* `ConvexAnalysis.IsSemialgebraicFun.inner`, `ConvexAnalysis.IsSemialgebraicFun.norm`: inner product
  and norm.
* `ConvexAnalysis.IsSemialgebraicFun.sInf`, `ConvexAnalysis.IsSemialgebraicFun.iInf`,
  `ConvexAnalysis.IsSemialgebraicFun.sInf_image`: **the infimum over a parameter** is
  semialgebraic; the same for suprema.
* `ConvexAnalysis.IsSemialgebraic.isSemialgebraicFun_infDist`: the distance to a semialgebraic set.
* `ConvexAnalysis.IsSemialgebraic.closure`, `ConvexAnalysis.IsSemialgebraic.interior`.

## Implementation notes

An infimum in `ℝ` that does not exist is `0` by convention; the theorems on infima and suprema hold
with this convention. The rules for `sInf`, `sSup`, `Metric.infDist` and `if … then … else` have a
hypothesis on a set, which `fun_prop` proves only with a discharger, `fun_prop (disch := semialg)`;
`semialg` calls it in this way.

The project oka, which `Definable.lean` adapts in part, has semialgebraic functions `ℝ → ℝ` only;
nothing in this file is taken from it. Mathlib has no semialgebraic functions, see `Basic.lean`.

## References

* [H. Attouch, J. Bolte, B. F. Svaiter, *Convergence of descent methods for semi-algebraic and tame
  problems: proximal algorithms, forward–backward splitting, and regularized Gauss–Seidel
  methods*][AttouchBolteSvaiter2013], Math. Program. 137 (2013), 91–129, Section 2.2.

## Tags

semialgebraic function, matrix, norm, value function, distance function
-/

@[expose] public section

open Module Set
open scoped Pointwise

namespace ConvexAnalysis

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-! ### Quotients, maxima, roots -/

namespace IsSemialgebraicFun

section Real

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

/-- Positive parts of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem posPart (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ (f v)⁺ :=
  hf.max (isSemialgebraicFun_const 0)

/-- Negative parts of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem negPart (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ (f v)⁻ :=
  hf.neg.max (isSemialgebraicFun_const 0)

/-- Integer powers of semialgebraic functions are semialgebraic. -/
@[fun_prop]
protected theorem zpow (hf : IsSemialgebraicFun f) (n : ℤ) :
    IsSemialgebraicFun fun v ↦ f v ^ n := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hf.pow (n + 1)).inv

end Real

/-- Natural multiples of semialgebraic maps are semialgebraic. -/
@[fun_prop]
protected theorem nsmul {f : V → W} (hf : IsSemialgebraicFun f) (n : ℕ) :
    IsSemialgebraicFun fun v ↦ n • f v := by
  simpa only [Nat.cast_smul_eq_nsmul] using (isSemialgebraicFun_const (V := V) (n : ℝ)).smul hf

/-! ### Counting -/

/-- The number of the elements of a finite set with a semialgebraic property is a semialgebraic
function. The case of the nonzero entries of a vector is
`ConvexAnalysis.IsSemialgebraicFun.card_filter_ne_zero`, which `fun_prop` uses without a
discharger. -/
@[fun_prop]
protected theorem card_filter {α : Type*} (s : Finset α) {P : V → α → Prop}
    [∀ v, DecidablePred (P v)] (hP : ∀ a ∈ s, IsSemialgebraic {v | P v a}) :
    IsSemialgebraicFun fun v ↦ ((s.filter fun a ↦ P v a).card : ℝ) := by
  simp only [Finset.natCast_card_filter]
  exact finset_sum _ fun a ha ↦
    .ite (hP a ha) (isSemialgebraicFun_const _) (isSemialgebraicFun_const _)

/-- The number of the nonzero values of finitely many semialgebraic functions is semialgebraic: the
counting norm of vectors and of matrices. -/
@[fun_prop]
theorem card_filter_ne_zero {α : Type*} (s : Finset α) {f : V → α → ℝ}
    (hf : ∀ a ∈ s, IsSemialgebraicFun fun v ↦ f v a) :
    IsSemialgebraicFun fun v ↦ ((s.filter fun a ↦ f v a ≠ 0).card : ℝ) :=
  .card_filter s fun a ha ↦
    (IsSemialgebraic.ofPred_eq (hf a ha) (isSemialgebraicFun_const _)).ofPred_not

/-! ### Matrices -/

section Matrix

variable {l m n : Type*}

/-- Dot products of semialgebraic vectors are semialgebraic. -/
@[fun_prop]
protected theorem dotProduct [Fintype n] {f g : V → n → ℝ} (hf : IsSemialgebraicFun f)
    (hg : IsSemialgebraicFun g) : IsSemialgebraicFun fun v ↦ f v ⬝ᵥ g v := by
  simp only [dotProduct]
  fun_prop

/-- A matrix-valued map is semialgebraic if its entries are. -/
theorem matrix_of_elem [Finite m] [Finite n] {f : V → Matrix m n ℝ}
    (hf : ∀ i j, IsSemialgebraicFun fun v ↦ f v i j) : IsSemialgebraicFun f :=
  isSemialgebraicFun_pi (X := fun _ : m ↦ n → ℝ) fun i ↦ isSemialgebraicFun_pi (hf i)

/-- `Matrix.of` of a semialgebraic family of entries is semialgebraic. So a condition on matrices
can be used for vectors `x : EuclideanSpace ℝ (m × n)`, with the matrix
`Matrix.of fun i j ↦ x (i, j)`. -/
@[fun_prop]
protected theorem matrix_of [Finite m] [Finite n] {f : V → m → n → ℝ}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ Matrix.of (f v) :=
  hf

/-- Matrix-vector products are semialgebraic. -/
@[fun_prop]
protected theorem mulVec [Finite m] [Fintype n] {f : V → Matrix m n ℝ} {g : V → n → ℝ}
    (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ (f v).mulVec (g v) :=
  isSemialgebraicFun_pi fun i ↦ IsSemialgebraicFun.dotProduct
    (isSemialgebraicFun_pi fun j ↦ hf.matrix_elem i j) hg

/-- Vector-matrix products are semialgebraic. -/
@[fun_prop]
protected theorem vecMul [Fintype m] [Finite n] {f : V → Matrix m n ℝ} {g : V → m → ℝ}
    (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ Matrix.vecMul (g v) (f v) :=
  isSemialgebraicFun_pi fun j ↦ hg.dotProduct
    (isSemialgebraicFun_pi fun i ↦ hf.matrix_elem i j)

/-- Products of semialgebraic matrix functions are semialgebraic. -/
@[fun_prop]
protected theorem matrix_mul [Finite l] [Fintype m] [Finite n] {f : V → Matrix l m ℝ}
    {g : V → Matrix m n ℝ} (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ f v * g v :=
  matrix_of_elem fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact finset_sum _ fun k _ ↦ (hf.matrix_elem i k).mul (hg.matrix_elem k j)

/-- Transposes of semialgebraic matrix functions are semialgebraic. -/
@[fun_prop]
protected theorem transpose [Finite m] [Finite n] {f : V → Matrix m n ℝ}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ (f v).transpose :=
  matrix_of_elem fun i j ↦ hf.matrix_elem j i

/-- Traces of semialgebraic matrix functions are semialgebraic. -/
@[fun_prop]
protected theorem trace [Fintype n] {f : V → Matrix n n ℝ} (hf : IsSemialgebraicFun f) :
    IsSemialgebraicFun fun v ↦ (f v).trace :=
  finset_sum _ fun i _ ↦ hf.matrix_elem i i

/-- Determinants of semialgebraic matrix functions are semialgebraic. -/
@[fun_prop]
protected theorem det [Fintype n] [DecidableEq n] {f : V → Matrix n n ℝ}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ (f v).det := by
  simp only [Matrix.det_apply']
  exact finset_sum _ fun σ _ ↦ (isSemialgebraicFun_const _).mul
    (finset_prod _ fun i _ ↦ hf.matrix_elem _ _)

end Matrix

/-! ### Inner products -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner products of semialgebraic maps (so with values in a finite-dimensional
space) are semialgebraic. -/
@[fun_prop]
protected theorem inner {f g : V → H} (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ inner ℝ (f v) (g v) := by
  have := hf.finiteDimensional
  have := (LinearMap.isSemialgebraicFun₂ (innerₗ H)).comp (hf.prodMk hg)
  simpa using this

end InnerProductSpace

/-- An isometric linear map applied to a semialgebraic map. -/
@[fun_prop]
theorem linearIsometry_comp {G K : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (A : G →ₗᵢ[ℝ] K) {f : V → G}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ A (f v) :=
  hf.linearMap_comp A.toLinearMap

/-- An isometric linear equivalence applied to a semialgebraic map. -/
@[fun_prop]
theorem linearIsometryEquiv_comp {G K : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (A : G ≃ₗᵢ[ℝ] K) {f : V → G}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ A (f v) :=
  hf.linearEquiv_comp A.toLinearEquiv

end IsSemialgebraicFun

/-! ### Infima over a parameter -/

namespace IsSemialgebraicFun

/-- **The infimum of a semialgebraic family of sets of real numbers** is a semialgebraic function of
the parameter. Where the set is empty or not bounded below, `sInf` is `0` by convention. (`fun_prop`
needs a discharger for the set, as in `semialg`.) -/
@[fun_prop]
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

/-- The supremum of a semialgebraic family of sets of real numbers is a semialgebraic function of
the parameter. Where the set is empty or not bounded above, `sSup` is `0` by convention. -/
@[fun_prop]
protected theorem sSup {S : V → Set ℝ} (hS : IsSemialgebraic {p : V × ℝ | p.2 ∈ S p.1}) :
    IsSemialgebraicFun fun v ↦ sSup (S v) := by
  have h : IsSemialgebraic {p : V × ℝ | p.2 ∈ -S p.1} :=
    hS.preimage_linearMap ((LinearMap.id (R := ℝ) (M := V)).prodMap (-LinearMap.id))
  simpa only [Real.sInf_def, neg_neg] using (IsSemialgebraicFun.sInf (S := fun v ↦ -S v) h).neg

/-- **The infimum over a parameter** in a vector space: if `(v, w) ↦ f v w` is
semialgebraic, so is `v ↦ ⨅ w, f v w`. Where `f v` is not bounded below, the value is `0` by
convention. -/
@[fun_prop]
protected theorem iInf {f : V → W → ℝ} (hf : IsSemialgebraicFun fun p : V × W ↦ f p.1 p.2) :
    IsSemialgebraicFun fun v ↦ ⨅ w, f v w := by
  refine IsSemialgebraicFun.sInf (S := fun v ↦ range (f v)) ?_
  -- the graph of `f` with its variables in the order `((v, t), w)`
  have : IsSemialgebraic {q : (V × ℝ) × W | f q.1.1 q.2 = q.1.2} :=
    hf.preimage_linearMap (((LinearMap.fst ℝ V ℝ).prodMap (LinearMap.id (R := ℝ) (M := W))).prod
      (LinearMap.snd ℝ V ℝ ∘ₗ LinearMap.fst ℝ (V × ℝ) W))
  exact this.ofPred_exists (P := fun (p : V × ℝ) w ↦ f p.1 w = p.2)

/-- The supremum over a parameter in a vector space. Where `f v` is not bounded above,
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
  have h1 : IsSemialgebraic {q : (V × ℝ) × W | f q.1.1 q.2 = q.1.2} :=
    hf.preimage_linearMap (((LinearMap.fst ℝ V ℝ).prodMap (LinearMap.id (R := ℝ) (M := W))).prod
      (LinearMap.snd ℝ V ℝ ∘ₗ LinearMap.fst ℝ (V × ℝ) W))
  have h2 : IsSemialgebraic {q : (V × ℝ) × W | q.2 ∈ C q.1.1} :=
    hC.preimage_linearMap ((LinearMap.fst ℝ V ℝ).prodMap (LinearMap.id (R := ℝ) (M := W)))
  exact (h2.ofPred_and h1).ofPred_exists (P := fun (p : V × ℝ) w ↦ w ∈ C p.1 ∧ f p.1 w = p.2)

/-- The supremum over a parameter with constraints, `v ↦ sup {f v w | w ∈ C v}`. Where this set is
empty or not bounded above, the value is `0` by convention. -/
protected theorem sSup_image {f : V → W → ℝ} (hf : IsSemialgebraicFun fun p : V × W ↦ f p.1 p.2)
    {C : V → Set W} (hC : IsSemialgebraic {p : V × W | p.2 ∈ C p.1}) :
    IsSemialgebraicFun fun v ↦ sSup (f v '' C v) := by
  have h (v : V) : sSup (f v '' C v) = -sInf ((fun w ↦ -f v w) '' C v) := by
    rw [Real.sInf_def, neg_neg, ← image_neg_eq_neg, image_image]
    simp only [neg_neg]
  simpa only [h] using (IsSemialgebraicFun.sInf_image (f := fun v w ↦ -f v w) hf.neg hC).neg

end IsSemialgebraicFun

/-! ### Norms -/

/-- The norm of the space `G` is a semialgebraic function. This holds in inner product spaces of
finite dimension, for supremum norms and for the Frobenius norm. It is a class so that `fun_prop`
and `semialg` find the fact; declare an instance for a further norm. -/
class SemialgebraicNorm (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] : Prop where
  /-- The norm is a semialgebraic function. -/
  isSemialgebraicFun_norm : IsSemialgebraicFun fun x : G ↦ ‖x‖

section Norm

variable {G K : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K]
  [NormedSpace ℝ K]

/-- Norms of semialgebraic maps are semialgebraic, for the norms of `SemialgebraicNorm`. -/
@[fun_prop]
protected theorem IsSemialgebraicFun.norm [SemialgebraicNorm G] {f : V → G}
    (hf : IsSemialgebraicFun f) : IsSemialgebraicFun fun v ↦ ‖f v‖ :=
  SemialgebraicNorm.isSemialgebraicFun_norm.comp hf

/-- Distances between semialgebraic maps are semialgebraic, for the norms of `SemialgebraicNorm`. -/
@[fun_prop]
protected theorem IsSemialgebraicFun.dist [SemialgebraicNorm G] {f g : V → G}
    (hf : IsSemialgebraicFun f) (hg : IsSemialgebraicFun g) :
    IsSemialgebraicFun fun v ↦ dist (f v) (g v) := by
  simpa only [dist_eq_norm] using (hf.sub hg).norm

/-- The norm of an inner product space of finite dimension is semialgebraic. (In infinite dimension
it is not.) -/
instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    SemialgebraicNorm H where
  isSemialgebraicFun_norm := by
    simp only [norm_eq_sqrt_real_inner]
    fun_prop

/-- The norm of a product, the maximum of the two norms, is semialgebraic if both are. -/
instance [SemialgebraicNorm G] [SemialgebraicNorm K] : SemialgebraicNorm (G × K) where
  isSemialgebraicFun_norm :=
    ((SemialgebraicNorm.isSemialgebraicFun_norm (G := G)).comp_linearMap (LinearMap.fst ℝ G K)).max
      ((SemialgebraicNorm.isSemialgebraicFun_norm (G := K)).comp_linearMap (LinearMap.snd ℝ G K))

/-- The supremum norm of a family is semialgebraic if the norms of the members are. -/
instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace ℝ (X i)] [∀ i, SemialgebraicNorm (X i)] :
    SemialgebraicNorm (∀ i, X i) where
  isSemialgebraicFun_norm := by
    have h (x : ∀ i, X i) : ‖x‖ = sInf {r | 0 ≤ r ∧ ∀ i, ‖x i‖ ≤ r} := by
      have hl : IsLeast {r | 0 ≤ r ∧ ∀ i, ‖x i‖ ≤ r} ‖x‖ :=
        ⟨⟨norm_nonneg _, norm_le_pi_norm _⟩, fun r hr ↦ (pi_norm_le_iff_of_nonneg hr.1).2 hr.2⟩
      exact hl.csInf_eq.symm
    simp only [h]
    refine .sInf (IsSemialgebraic.ofPred_and ?_ (.ofPred_forall_finite fun i ↦ ?_))
    · exact .ofPred_le (isSemialgebraicFun_const 0) isSemialgebraicFun_snd
    · exact .ofPred_le ((SemialgebraicNorm.isSemialgebraicFun_norm (G := X i)).comp_linearMap
        (LinearMap.proj i ∘ₗ LinearMap.fst ℝ (∀ i, X i) ℝ)) isSemialgebraicFun_snd

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm is semialgebraic. -/
instance {m n : Type*} [Fintype m] [Fintype n] : SemialgebraicNorm (Matrix m n ℝ) where
  isSemialgebraicFun_norm := by
    have h (X : Matrix m n ℝ) : ‖X‖ = √(∑ i, ∑ j, X i j ^ 2) := by
      simp [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    simp only [h]
    fun_prop

end Norm

/-! ### Distance, closure and interior -/

section InfDist

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [SemialgebraicNorm G] {S : Set G}

/-- **The distance to a semialgebraic set** in a finite-dimensional space, for the norms of
`SemialgebraicNorm`, is a semialgebraic function (variant of
[ABS, Lemma 2.3][AttouchBolteSvaiter2013], which is on the square of the Euclidean distance). For
the empty set it is `0` by convention. -/
theorem IsSemialgebraic.isSemialgebraicFun_infDist [FiniteDimensional ℝ G]
    (hS : IsSemialgebraic S) : IsSemialgebraicFun fun x ↦ Metric.infDist x S := by
  have := IsSemialgebraicFun.sInf_image (f := fun x y : G ↦ dist x y) (C := fun _ ↦ S)
    (by fun_prop) (hS.preimage_linearMap (LinearMap.snd ℝ G G))
  simpa only [Metric.infDist_eq_iInf, sInf_image'] using this

/-- The distance of a semialgebraic map to a semialgebraic set. (`fun_prop` needs a discharger for
the set, as in `semialg`.) -/
@[fun_prop]
theorem IsSemialgebraicFun.infDist {f : V → G} (hf : IsSemialgebraicFun f)
    (hS : IsSemialgebraic S) : IsSemialgebraicFun fun v ↦ Metric.infDist (f v) S :=
  have := hf.finiteDimensional
  hS.isSemialgebraicFun_infDist.comp hf

end InfDist

namespace IsSemialgebraic

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [FiniteDimensional ℝ V] {S : Set V}

/-- **The closure of a semialgebraic set is semialgebraic**, in a finite-dimensional space with its
usual topology. -/
protected theorem closure (hS : IsSemialgebraic S) : IsSemialgebraic (closure S) := by
  let e := toEuclidean (E := V)
  have hT : IsSemialgebraic (e.symm ⁻¹' S) := hS.preimage_linearMap e.symm.toLinearMap
  have h : IsSemialgebraic {x | ∀ ε > 0, ∃ y ∈ e.symm ⁻¹' S, dist x y < ε} := by semialg
  have h' : closure S = e ⁻¹' closure (e.symm ⁻¹' S) := by
    rw [e.preimage_closure, ← preimage_comp]
    simp
  rw [h']
  refine IsSemialgebraic.preimage_linearMap ?_ e.toLinearMap
  exact (congrArg _ (ext fun x ↦ Metric.mem_closure_iff)).mpr h

/-- The interior of a semialgebraic set is semialgebraic. -/
protected theorem interior (hS : IsSemialgebraic S) : IsSemialgebraic (interior S) := by
  rw [interior_eq_compl_closure_compl]
  exact hS.compl.closure.compl

/-- The frontier of a semialgebraic set is semialgebraic. -/
protected theorem frontier (hS : IsSemialgebraic S) : IsSemialgebraic (frontier S) :=
  hS.closure.diff hS.interior

end IsSemialgebraic

end ConvexAnalysis
