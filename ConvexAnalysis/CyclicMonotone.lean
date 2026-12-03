/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.MonotoneOperator
public import ConvexAnalysis.ProxCalculus
public import ConvexAnalysis.Gradient
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# Cyclically monotone operators and Rockafellar's theorem

An operator `T : H → Set H` is cyclically monotone if `∑ i, ⟪x (i + 1) - x i, u i⟫ ≤ 0` for every
finite cycle of points `u i ∈ T (x i)`. Subdifferentials are cyclically monotone, and
Rockafellar's theorem says that these are all: a cyclically monotone operator is contained in the
subdifferential of a proper lower semicontinuous convex function, constructed as a supremum of sums
along chains, and the maximally cyclically monotone operators are exactly these subdifferentials.
The function is unique up to a constant. On `ℝ` every monotone operator is cyclically monotone; in
the plane the rotation by `π / 2` is maximally monotone but not `3`-cyclically monotone.

## Main definitions

* `ConvexAnalysis.IsNCyclicallyMonotone n T`, `ConvexAnalysis.IsCyclicallyMonotone T`,
  `ConvexAnalysis.IsMaximalCyclicallyMonotone T`: `n`-cyclic, cyclic and maximal cyclic
  monotonicity [BC, Definition 22.13][BC].
* `ConvexAnalysis.rockafellarChainSum x u y`: the chain sum
  `⟪y - x n, u n⟫ + ∑ i < n, ⟪x (i + 1) - x i, u i⟫` along a chain `x 0, …, x n`.
* `ConvexAnalysis.rockafellarFunction T x₀ u₀`: **Rockafellar's antiderivative**, the supremum of
  the chain sums over the chains from the base point `(x₀, u₀)` in the graph of `T`
  [BC, (22.15)][BC].
* `ConvexAnalysis.IsParamonotone T`: paramonotone operators [BC, Definition 22.1 (i)][BC].

## Main statements

* `ConvexAnalysis.isNCyclicallyMonotone_two_iff`: `2`-cyclic monotonicity is monotonicity;
  `ConvexAnalysis.IsNCyclicallyMonotone.of_le`: `n`-cyclic implies `m`-cyclic for `m ≤ n`
  [BC, Section 22.2][BC].
* `ConvexAnalysis.isCyclicallyMonotone_subdifferential`: `∂f` is cyclically monotone, for every
  `f` [BC, Proposition 22.14][BC]; it is also paramonotone
  (`ConvexAnalysis.isParamonotone_subdifferential`, [BC, Example 22.4 (i)][BC]), and so is every
  maximally monotone `3`-cyclically monotone operator
  (`ConvexAnalysis.IsMaximalMonotone.isParamonotone`, [BC, Proposition 22.17][BC]).
* `ConvexAnalysis.IsCyclicallyMonotone.hasSubgradientAt_rockafellarFunction`: for cyclically
  monotone `T`, `T ⊆ ∂f` for Rockafellar's antiderivative `f`, which is proper, lower
  semicontinuous and convex with `f x₀ = 0`; hence **Rockafellar's theorem**
  `ConvexAnalysis.isCyclicallyMonotone_iff_exists_subset_subdifferential` [R, Theorem 24.8][R] and
  `ConvexAnalysis.isMaximalCyclicallyMonotone_iff_exists_eq_subdifferential`
  [BC, Theorem 22.18][BC], [R, Theorem 24.9][R]: `T` is maximally cyclically monotone iff
  `T = ∂f` for a proper lower semicontinuous convex `f`.
* `ConvexAnalysis.IsMaximalMonotone.exists_eq_subdifferential`: a maximally monotone, cyclically
  monotone operator is a subdifferential.
* `ConvexAnalysis.ConvexFun.exists_eq_add_const_of_subdifferential_subset`: **uniqueness**: if
  `∂f ⊆ ∂g` for proper lower semicontinuous convex `f`, `g`, then `f = g + c`
  [BC, Proposition 22.19][BC], [R, Theorem 24.9][R]; so Rockafellar's antiderivative of `∂f`
  is `f - f x₀` (`ConvexAnalysis.ConvexFun.rockafellarFunction_subdifferential`).
* `ConvexAnalysis.isCyclicallyMonotone_iff_isMonotoneOp_real`: on `ℝ`, monotone operators are
  cyclically monotone [BC, Theorem 22.22][BC], so maximally monotone operators on `ℝ` are
  subdifferentials (`ConvexAnalysis.IsMaximalMonotone.exists_eq_subdifferential_real`,
  [BC, Corollary 22.23][BC]).
* `ConvexAnalysis.isCyclicallyMonotone_linearMap_iff_isPositive`,
  `ConvexAnalysis.isCyclicallyMonotone_iff_isPositive`: a (continuous) linear operator is
  cyclically monotone iff it is positive (symmetric with `⟪A x, x⟫ ≥ 0`) [R, Section 24][R].
* `ConvexAnalysis.isMaximalMonotone_rightAngleRotation`,
  `ConvexAnalysis.not_isNCyclicallyMonotone_three_rightAngleRotation`: the rotation by `π / 2` in
  an oriented plane is maximally monotone but not `3`-cyclically monotone [BC, Example 22.15][BC],
  and not paramonotone (`ConvexAnalysis.not_isParamonotone_rightAngleRotation`).

## Implementation notes

The cycle `x : Fin n → H` is closed by Mathlib's `finRotate n`, which maps `i` to `i + 1` and the
last index to `0`. `IsNCyclicallyMonotone n T` is defined for every `n`; for `n ≤ 1` it holds for
every operator, so `ConvexAnalysis.IsCyclicallyMonotone` agrees with [BC]'s definition for `n ≥ 2`
(`ConvexAnalysis.isCyclicallyMonotone_iff_forall_two_le`). Rockafellar's antiderivative takes the
chains `x : Fin (n + 1) → H` with `(x 0, u 0) = (x₀, u₀)`; it is `⊥` if `u₀ ∉ T x₀`.

The construction of the antiderivative needs no completeness, so
`ConvexAnalysis.IsCyclicallyMonotone.exists_subset_subdifferential`,
`ConvexAnalysis.IsMaximalCyclicallyMonotone.exists_eq_subdifferential` and
`ConvexAnalysis.IsMaximalMonotone.exists_eq_subdifferential` hold in every real inner product
space. The converse direction of Rockafellar's theorem uses that `∂f` is maximally monotone
([BC, Theorem 21.2][BC]), and the uniqueness that proximal points exist; both assume a Hilbert
space. Completeness cannot be dropped there: on the finitely supported sequences with the `ℓ²`
norm, the continuous linear functional `φ x = ∑ n, x n / (n + 1)` is not of the form `⟪·, u⟫`, so
`∂φ = ∂(2 φ) = ∅` although `φ - 2 φ` is not constant, and `∂φ` is not maximally cyclically
monotone. [BC] proves the uniqueness through the Moreau envelope of the conjugate; here the Moreau
envelopes of `f` and `g` themselves are compared. If `∂f ⊆ ∂g`, then `prox_{γg} = prox_{γf}`,
since `prox_{γf} x` exists for every `x` and its optimality condition for `f` is one for `g`; so
the gradients `(x - prox_{γf} x) / γ` of the envelopes agree, the envelopes differ by a constant
that does not depend on `γ`, and they converge to `f` and `g` as `γ ↓ 0`
([BC, Proposition 12.33 (ii)][BC]). The one-dimensional theorem is proved by removing the
lexicographic maximum from a cycle, not by [BC]'s order argument. The linear case follows [R]'s
hint: the antiderivative of a continuous `A` is differentiable with gradient `A x`, and the
symmetry of its second derivative (Mathlib's `second_derivative_symmetric`) is the symmetry of
`A`; a linear map without continuity is compressed to the plane spanned by two vectors first.

Not formalized: the rotation by `θ` is `n`-cyclically monotone iff `θ ≤ π / n`
[BC, Remark 22.16][BC], and the Fitzpatrick functions of order `n` [BC, Exercises 22.9–22.14][BC].

Mathlib has no cyclically monotone or maximally monotone operators, and no open pull request on
them (searched 2026-12-03 for "cyclically monotone", "cyclic monotone", "cyclical
monotonicity", "Rockafellar", "subdifferential monotone", "maximal monotone", "monotone
operator"). optlib has none; ReasBook proves [R, Theorems 24.8 and 24.9][R] (with the
uniqueness for `∂f = ∂g`) on `Fin n → ℝ` with the dot product, and the one-dimensional equivalence
for `Fin 1 → ℝ`, by [R]'s proofs. The proofs here are written anew.

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Sections 22.1–22.4.
* [R. T. Rockafellar, *Convex Analysis*][R], Princeton University Press, 1970, Section 24.
* [R. T. Rockafellar, *Characterization of the subdifferentials of convex
  functions*][Rockafellar1966], Pacific J. Math. 17 (1966), 497–510.

## Tags

cyclically monotone operator, maximally cyclically monotone operator, Rockafellar's theorem,
subdifferential, antiderivative, paramonotone operator, rotation
-/

@[expose] public section

open Set Filter Topology Module
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T S : H → Set H}
  {f g : H → EReal} {n m : ℕ} {x₀ u₀ : H}

/-- A set-valued operator `T` is **`n`-cyclically monotone** if
`∑ i, ⟪x (i + 1) - x i, u i⟫ ≤ 0` for all points `u i ∈ T (x i)`, `i : Fin n`, with the indices
taken cyclically (`finRotate n i = i + 1 mod n`) [BC, Definition 22.13][BC]. [BC] defines it for
`n ≥ 2`; for `n = 0` and `n = 1` the condition holds for every operator
(`ConvexAnalysis.isNCyclicallyMonotone_zero`, `ConvexAnalysis.isNCyclicallyMonotone_one`). -/
def IsNCyclicallyMonotone (n : ℕ) (T : H → Set H) : Prop :=
  ∀ ⦃x u : Fin n → H⦄, (∀ i, u i ∈ T (x i)) → ∑ i, ⟪x (finRotate n i) - x i, u i⟫_ℝ ≤ 0

/-- A set-valued operator is **cyclically monotone** if it is `n`-cyclically monotone for every
`n` [BC, Definition 22.13][BC], [R, Section 24][R]. -/
def IsCyclicallyMonotone (T : H → Set H) : Prop :=
  ∀ n, IsNCyclicallyMonotone n T

/-- A cyclically monotone operator is **maximally cyclically monotone** if no cyclically monotone
operator has a strictly larger graph [BC, Definition 22.13][BC]. -/
def IsMaximalCyclicallyMonotone (T : H → Set H) : Prop :=
  IsCyclicallyMonotone T ∧ ∀ S, IsCyclicallyMonotone S → (∀ x, T x ⊆ S x) → ∀ x, S x ⊆ T x

/-! ### Basic properties -/

/-- Every operator is `0`-cyclically monotone: the sum is empty. -/
@[simp]
theorem isNCyclicallyMonotone_zero (T : H → Set H) : IsNCyclicallyMonotone 0 T :=
  fun _ _ _ ↦ by simp

/-- Every operator is `1`-cyclically monotone: the sum is `⟪x 0 - x 0, u 0⟫ = 0`. -/
@[simp]
theorem isNCyclicallyMonotone_one (T : H → Set H) : IsNCyclicallyMonotone 1 T :=
  fun _ _ _ ↦ by simp

/-- The sum along a chain `x 0, …, x n` with vectors `u i` (in the applications `u i ∈ T (x i)`),
continued to `y`: `∑ i < n, ⟪x (i + 1) - x i, u i⟫ + ⟪y - x n, u n⟫`. -/
def rockafellarChainSum (x u : Fin (n + 1) → H) (y : H) : ℝ :=
  ∑ i : Fin n, ⟪x i.succ - x i.castSucc, u i.castSucc⟫_ℝ + ⟪y - x (Fin.last n), u (Fin.last n)⟫_ℝ

/-- Appending a point `(z, w)` to a chain: the chain sum at `y` is the chain sum at `z` plus
`⟪y - z, w⟫`. -/
theorem rockafellarChainSum_snoc (x u : Fin (n + 1) → H) (z w y : H) :
    rockafellarChainSum (Fin.snoc x z : Fin (n + 2) → H) (Fin.snoc u w) y =
      rockafellarChainSum x u z + ⟪y - z, w⟫_ℝ := by
  simp only [rockafellarChainSum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.succ_castSucc, Fin.succ_last]

/-- Removing the last point of a chain. -/
theorem rockafellarChainSum_eq_init (x u : Fin (n + 2) → H) (y : H) :
    rockafellarChainSum x u y = rockafellarChainSum (Fin.init x) (Fin.init u) (x (Fin.last _)) +
      ⟪y - x (Fin.last _), u (Fin.last _)⟫_ℝ := by
  have h := rockafellarChainSum_snoc (Fin.init x) (Fin.init u) (x (Fin.last _)) (u (Fin.last _)) y
  rwa [Fin.snoc_init_self, Fin.snoc_init_self] at h

/-- Chain sums at two points differ by the last term. -/
theorem rockafellarChainSum_sub_rockafellarChainSum (x u : Fin (n + 1) → H) (y z : H) :
    rockafellarChainSum x u y - rockafellarChainSum x u z = ⟪y - z, u (Fin.last n)⟫_ℝ := by
  simp only [rockafellarChainSum, inner_sub_left]
  ring

/-- The cyclic sum of a family indexed by `Fin (n + 1)` is the chain sum continued to the first
point: the chain `∑ i < n, ⟪x (i + 1) - x i, u i⟫` and the closing term `⟪x 0 - x n, u n⟫`. -/
theorem sum_inner_finRotate_eq_rockafellarChainSum (x u : Fin (n + 1) → H) :
    ∑ i, ⟪x (finRotate (n + 1) i) - x i, u i⟫_ℝ = rockafellarChainSum x u (x 0) := by
  rw [rockafellarChainSum, Fin.sum_univ_castSucc, finRotate_last]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 3
  exact Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]; simp)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private theorem snoc_zero' (x : Fin (n + 1) → H) (z : H) :
    (Fin.snoc x z : Fin (n + 2) → H) 0 = x 0 := by
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

/-- Subsets of `n`-cyclically monotone operators are `n`-cyclically monotone. -/
theorem IsNCyclicallyMonotone.mono (hS : IsNCyclicallyMonotone n S) (h : ∀ x, T x ⊆ S x) :
    IsNCyclicallyMonotone n T :=
  fun _ _ hu ↦ hS fun i ↦ h _ (hu i)

/-- Subsets of cyclically monotone operators are cyclically monotone. -/
theorem IsCyclicallyMonotone.mono (hS : IsCyclicallyMonotone S) (h : ∀ x, T x ⊆ S x) :
    IsCyclicallyMonotone T :=
  fun n ↦ (hS n).mono h

/-- An `(n + 1)`-cyclically monotone operator is `n`-cyclically monotone: repeat the last point. -/
theorem IsNCyclicallyMonotone.of_succ (hT : IsNCyclicallyMonotone (n + 1) T) :
    IsNCyclicallyMonotone n T := by
  rcases n with _ | n
  · exact isNCyclicallyMonotone_zero T
  intro x u hu
  have h := @hT (Fin.snoc x (x (Fin.last n))) (Fin.snoc u (u (Fin.last n))) fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using hu (Fin.last n)
    · simpa using hu j
  rw [sum_inner_finRotate_eq_rockafellarChainSum, rockafellarChainSum_snoc, snoc_zero'] at h
  rw [sum_inner_finRotate_eq_rockafellarChainSum]
  simpa [rockafellarChainSum] using h

/-- `n`-cyclic monotonicity implies `m`-cyclic monotonicity for `m ≤ n`
[BC, Section 22.2][BC]. -/
theorem IsNCyclicallyMonotone.of_le (hT : IsNCyclicallyMonotone n T) (hmn : m ≤ n) :
    IsNCyclicallyMonotone m T := by
  induction n, hmn using Nat.le_induction with
  | base => exact hT
  | succ k _ ih => exact ih hT.of_succ

/-- `2`-cyclic monotonicity is monotonicity [BC, Section 22.2][BC]. -/
theorem isNCyclicallyMonotone_two_iff : IsNCyclicallyMonotone 2 T ↔ IsMonotoneOp T := by
  have h1 : finRotate 2 0 = 1 := rfl
  have h2 : finRotate 2 1 = 0 := rfl
  constructor
  · intro hT x y u v hu hv
    have h := @hT ![x, y] ![u, v] fun i ↦ by fin_cases i <;> simpa
    simp only [Fin.sum_univ_two, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← neg_sub x y, inner_neg_left] at h
    rw [inner_sub_right]
    linarith
  · intro hT x u hu
    have h := hT (hu 0) (hu 1)
    simp only [Fin.sum_univ_two, h1, h2]
    rw [← neg_sub (x 0) (x 1), inner_neg_left]
    rw [inner_sub_right] at h
    linarith

/-- An `n`-cyclically monotone operator with `n ≥ 2` is monotone. -/
theorem IsNCyclicallyMonotone.isMonotoneOp (hT : IsNCyclicallyMonotone n T) (hn : 2 ≤ n) :
    IsMonotoneOp T :=
  isNCyclicallyMonotone_two_iff.1 (hT.of_le hn)

/-- A cyclically monotone operator is monotone. -/
theorem IsCyclicallyMonotone.isMonotoneOp (hT : IsCyclicallyMonotone T) : IsMonotoneOp T :=
  (hT 2).isMonotoneOp le_rfl

/-- Cyclic monotonicity as in [BC, Definition 22.13][BC]: `n`-cyclic monotonicity for `n ≥ 2`. -/
theorem isCyclicallyMonotone_iff_forall_two_le :
    IsCyclicallyMonotone T ↔ ∀ n, 2 ≤ n → IsNCyclicallyMonotone n T := by
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  rcases n with _ | _ | n
  · exact isNCyclicallyMonotone_zero T
  · exact isNCyclicallyMonotone_one T
  · exact h _ (by lia)

/-- `IsMaximalCyclicallyMonotone` is Mathlib's `Maximal` for `IsCyclicallyMonotone`, in the
pointwise order on `H → Set H`, that is, inclusion of graphs. -/
theorem isMaximalCyclicallyMonotone_iff_maximal :
    IsMaximalCyclicallyMonotone T ↔ Maximal IsCyclicallyMonotone T :=
  Iff.rfl

/-- **The subdifferential is cyclically monotone** [BC, Proposition 22.14][BC],
[R, Section 24][R]: summing the subgradient inequalities around a cycle gives `0`. [BC] and [R]
state it for proper (convex) functions; only the subgradient inequality is used, so `f` is
arbitrary. -/
theorem isCyclicallyMonotone_subdifferential (f : H → EReal) :
    IsCyclicallyMonotone (subdifferential f) := by
  intro n x u hu
  have hle : ∀ i, (f (x i)).toReal + ⟪x (finRotate n i) - x i, u i⟫_ℝ ≤
      (f (x (finRotate n i))).toReal := fun i ↦ by
    obtain ⟨r, hr⟩ := (hu i).exists_coe
    have h := (hasSubgradientAt_iff_of_eq_coe hr).1 (hu i) (x (finRotate n i))
    obtain ⟨s, hs⟩ := (hu (finRotate n i)).exists_coe
    rw [hs, EReal.coe_le_coe_iff] at h
    rw [hr, hs, EReal.toReal_coe, EReal.toReal_coe]
    exact h
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
  rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate n) fun i ↦ (f (x i)).toReal] at hsum
  linarith

/-- A set-valued operator is **paramonotone** if it is monotone and `⟪x - y, u - v⟫ = 0` for
`u ∈ T x`, `v ∈ T y` implies `v ∈ T x` and `u ∈ T y` [BC, Definition 22.1 (i)][BC]. -/
def IsParamonotone (T : H → Set H) : Prop :=
  IsMonotoneOp T ∧ ∀ ⦃x y u v⦄, u ∈ T x → v ∈ T y → ⟪x - y, u - v⟫_ℝ = 0 → v ∈ T x ∧ u ∈ T y

/-- The subdifferential of any function is paramonotone [BC, Example 22.4 (i)][BC] ([BC] states
it for proper convex `f`). -/
theorem isParamonotone_subdifferential (f : H → EReal) : IsParamonotone (subdifferential f) := by
  -- one half: `v ∈ ∂f x`
  have key : ∀ ⦃x y u v⦄, HasSubgradientAt f u x → HasSubgradientAt f v y →
      ⟪x - y, u - v⟫_ℝ = 0 → HasSubgradientAt f v x := by
    intro x y u v hu hv h0
    obtain ⟨r, hr⟩ := hu.exists_coe
    obtain ⟨s, hs⟩ := hv.exists_coe
    have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 hu y
    rw [hs, EReal.coe_le_coe_iff] at h1
    refine (hasSubgradientAt_iff_of_eq_coe hr).2 fun z ↦ ?_
    refine le_trans ?_ ((hasSubgradientAt_iff_of_eq_coe hs).1 hv z)
    rw [EReal.coe_le_coe_iff]
    have e1 : ⟪z - x, v⟫_ℝ = ⟪z - y, v⟫_ℝ + ⟪y - x, v⟫_ℝ := by
      rw [← inner_add_left, sub_add_sub_cancel]
    have e2 : ⟪y - x, u⟫_ℝ = ⟪y - x, v⟫_ℝ := by
      rw [← neg_sub x y, inner_neg_left, inner_neg_left, neg_inj, ← sub_eq_zero, ← inner_sub_right,
        h0]
    linarith
  refine ⟨isMonotoneOp_subdifferential f, fun x y u v hu hv h0 ↦ ⟨key hu hv h0, key hv hu ?_⟩⟩
  rw [← neg_sub x y, ← neg_sub u v, inner_neg_neg, h0]

/-- A maximally monotone `3`-cyclically monotone operator is paramonotone
[BC, Proposition 22.17][BC]. -/
theorem IsMaximalMonotone.isParamonotone (hT : IsMaximalMonotone T)
    (h3 : IsNCyclicallyMonotone 3 T) : IsParamonotone T := by
  have h0 : finRotate 3 0 = 1 := rfl
  have h1 : finRotate 3 1 = 2 := rfl
  have h2 : finRotate 3 2 = 0 := rfl
  -- one half: `v ∈ T x`, by maximality and the cycle `(x, u), (y, v), (z, w)`
  have key : ∀ ⦃x y u v⦄, u ∈ T x → v ∈ T y → ⟪x - y, u - v⟫_ℝ = 0 → v ∈ T x := by
    intro x y u v hu hv hxy
    refine hT.2 x v fun z w hw ↦ ?_
    have hc := @h3 ![x, y, z] ![u, v, w] fun i ↦ by fin_cases i <;> simpa
    simp only [Fin.sum_univ_three, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
    have e1 : ⟪y - x, u⟫_ℝ = ⟪y - x, v⟫_ℝ := by
      rw [← neg_sub x y, inner_neg_left, inner_neg_left, neg_inj, ← sub_eq_zero, ← inner_sub_right,
        hxy]
    have e2 : ⟪y - x, v⟫_ℝ + ⟪z - y, v⟫_ℝ = -⟪x - z, v⟫_ℝ := by
      rw [← inner_add_left, ← inner_neg_left, neg_sub, add_comm, sub_add_sub_cancel]
    have e3 : ⟪x - z, v - w⟫_ℝ = ⟪x - z, v⟫_ℝ - ⟪x - z, w⟫_ℝ := inner_sub_right _ _ _
    linarith
  refine ⟨hT.1, fun x y u v hu hv hxy ↦ ⟨key hu hv hxy, key hv hu ?_⟩⟩
  rw [← neg_sub x y, ← neg_sub u v, inner_neg_neg, hxy]

/-! ### Rockafellar's antiderivative -/

/-- **Rockafellar's antiderivative** of `T` from the base point `(x₀, u₀)`
[BC, (22.15)][BC], [R, proof of Theorem 24.8][R]: the supremum of the chain sums
`⟪y - x n, u n⟫ + ∑ i < n, ⟪x (i + 1) - x i, u i⟫` over all chains `(x 0, u 0) = (x₀, u₀)`,
`u i ∈ T (x i)`. It is `⊥` if `u₀ ∉ T x₀`. [BC] takes chains of length `n ≥ 1`; the chain of
length `0` gives the same value as the chain `(x₀, u₀), (x₀, u₀)`. -/
noncomputable def rockafellarFunction (T : H → Set H) (x₀ u₀ : H) (y : H) : EReal :=
  ⨆ (n : ℕ) (x : Fin (n + 1) → H) (u : Fin (n + 1) → H)
    (_ : x 0 = x₀ ∧ u 0 = u₀ ∧ ∀ i, u i ∈ T (x i)), (rockafellarChainSum x u y : EReal)

/-- A chain sum is at most the value of the antiderivative. -/
theorem rockafellarChainSum_le_rockafellarFunction {x u : Fin (n + 1) → H} (hx : x 0 = x₀)
    (hu : u 0 = u₀) (hT : ∀ i, u i ∈ T (x i)) (y : H) :
    (rockafellarChainSum x u y : EReal) ≤ rockafellarFunction T x₀ u₀ y :=
  le_iSup_of_le n <| le_iSup_of_le x <| le_iSup_of_le u <| le_iSup_of_le ⟨hx, hu, hT⟩ le_rfl

/-- The affine minorant `⟪y - x₀, u₀⟫` of the antiderivative (the chain of length `0`). -/
theorem inner_le_rockafellarFunction (h₀ : u₀ ∈ T x₀) (y : H) :
    ((⟪y - x₀, u₀⟫_ℝ : ℝ) : EReal) ≤ rockafellarFunction T x₀ u₀ y := by
  have h := rockafellarChainSum_le_rockafellarFunction (n := 0) (x := fun _ ↦ x₀)
    (u := fun _ ↦ u₀) rfl rfl (fun _ ↦ h₀) (T := T) y
  simpa [rockafellarChainSum] using h

/-- Rockafellar's antiderivative is convex: a supremum of affine functions. -/
theorem convexFun_rockafellarFunction (T : H → Set H) (x₀ u₀ : H) :
    ConvexFun (rockafellarFunction T x₀ u₀) := by
  refine ConvexFun.iSup fun n ↦ ConvexFun.iSup fun x ↦ ConvexFun.iSup fun u ↦
    ConvexFun.iSup fun _ ↦ ?_
  rw [convexFun_coe_iff]
  refine ⟨convex_univ, fun y _ z _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [rockafellarChainSum, smul_eq_mul]
  have : a • y + b • z - x (Fin.last n) = a • (y - x (Fin.last n)) + b • (z - x (Fin.last n)) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linear_combination (-∑ i : Fin n, ⟪x i.succ - x i.castSucc, u i.castSucc⟫_ℝ) * hab

/-- Rockafellar's antiderivative is lower semicontinuous: a supremum of continuous functions. -/
theorem lowerSemicontinuous_rockafellarFunction (T : H → Set H) (x₀ u₀ : H) :
    LowerSemicontinuous (rockafellarFunction T x₀ u₀) := by
  refine lowerSemicontinuous_iSup fun n ↦ lowerSemicontinuous_iSup fun x ↦
    lowerSemicontinuous_iSup fun u ↦ lowerSemicontinuous_iSup fun _ ↦ ?_
  refine Continuous.lowerSemicontinuous (continuous_coe_real_ereal.comp ?_)
  unfold rockafellarChainSum
  fun_prop

/-- For a cyclically monotone `T` with `u₀ ∈ T x₀`, the antiderivative vanishes at `x₀`: the
chain sums at `x₀` are cyclic sums [BC, proof of Theorem 22.18][BC]. -/
theorem IsCyclicallyMonotone.rockafellarFunction_self (hT : IsCyclicallyMonotone T)
    (h₀ : u₀ ∈ T x₀) : rockafellarFunction T x₀ u₀ x₀ = 0 := by
  refine le_antisymm (iSup_le fun n ↦ iSup_le fun x ↦ iSup_le fun u ↦ iSup_le fun h ↦ ?_) ?_
  · have hc := hT (n + 1) h.2.2
    rw [sum_inner_finRotate_eq_rockafellarChainSum, h.1] at hc
    exact EReal.coe_nonpos.2 hc
  · simpa using inner_le_rockafellarFunction (T := T) h₀ x₀

/-- For a cyclically monotone `T` with `u₀ ∈ T x₀`, the antiderivative is proper. -/
theorem IsCyclicallyMonotone.isProper_rockafellarFunction (hT : IsCyclicallyMonotone T)
    (h₀ : u₀ ∈ T x₀) : IsProper (rockafellarFunction T x₀ u₀) :=
  ⟨fun y ↦ (EReal.bot_lt_coe _).trans_le (inner_le_rockafellarFunction h₀ y),
    x₀, by simp [mem_effectiveDomain, hT.rockafellarFunction_self h₀]⟩

/-- **Rockafellar's theorem**, the main step [BC, Theorem 22.18][BC], [R, Theorem 24.8][R]: for a
cyclically monotone `T` with `u₀ ∈ T x₀`, every `u ∈ T x` is a subgradient of the antiderivative at
`x`. -/
theorem IsCyclicallyMonotone.hasSubgradientAt_rockafellarFunction (hT : IsCyclicallyMonotone T)
    (h₀ : u₀ ∈ T x₀) {x u : H} (hu : u ∈ T x) :
    HasSubgradientAt (rockafellarFunction T x₀ u₀) u x := by
  set F := rockafellarFunction T x₀ u₀
  -- every chain sum at `x`, continued by `(x, u)`, is a chain sum at `y`
  have key : ∀ y, F x + ((⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ F y := by
    intro y
    have hb : ((⟪y - x, u⟫_ℝ : ℝ) : EReal) ≠ ⊥ ∨ F y ≠ ⊥ := .inl (EReal.coe_ne_bot _)
    have ht : ((⟪y - x, u⟫_ℝ : ℝ) : EReal) ≠ ⊤ ∨ F y ≠ ⊤ := .inl (EReal.coe_ne_top _)
    refine (EReal.le_sub_iff_add_le hb ht).1 ?_
    refine iSup_le fun n ↦ iSup_le fun c ↦ iSup_le fun d ↦ iSup_le fun h ↦ ?_
    refine (EReal.le_sub_iff_add_le hb ht).2 ?_
    rw [← EReal.coe_add, ← rockafellarChainSum_snoc]
    refine rockafellarChainSum_le_rockafellarFunction ?_ ?_ (fun i ↦ ?_) y
    · simpa [← Fin.castSucc_zero] using h.1
    · simpa [← Fin.castSucc_zero] using h.2.1
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hu
      · simpa using h.2.2 j
  have hx₀ := key x₀
  rw [show F x₀ = 0 from hT.rockafellarFunction_self h₀] at hx₀
  refine ⟨?_, (hT.isProper_rockafellarFunction h₀).bot_lt x, key⟩
  rw [mem_effectiveDomain, lt_top_iff_ne_top]
  intro htop
  rw [htop, EReal.top_add_coe, top_le_iff] at hx₀
  exact EReal.zero_ne_top hx₀

/-! ### Rockafellar's theorem -/

/-- **Rockafellar's theorem**, [R, Theorem 24.8][R] in every real inner product space ([R] states
it on `ℝⁿ`): a cyclically monotone
operator is contained in the subdifferential of a proper lower semicontinuous convex function,
Rockafellar's antiderivative `ConvexAnalysis.rockafellarFunction` if its graph is nonempty. No
completeness is needed. -/
theorem IsCyclicallyMonotone.exists_subset_subdifferential (hT : IsCyclicallyMonotone T) :
    ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
      ∀ x, T x ⊆ subdifferential f x := by
  by_cases hne : ∃ x, (T x).Nonempty
  · obtain ⟨x₀, u₀, h₀⟩ := hne
    exact ⟨_, convexFun_rockafellarFunction T x₀ u₀,
      lowerSemicontinuous_rockafellarFunction T x₀ u₀, hT.isProper_rockafellarFunction h₀,
      fun x u hu ↦ hT.hasSubgradientAt_rockafellarFunction h₀ hu⟩
  · push Not at hne
    refine ⟨fun _ ↦ 0, convexFun_zero, lowerSemicontinuous_const,
      ⟨fun _ ↦ EReal.bot_lt_zero, 0, EReal.zero_lt_top⟩, fun x ↦ ?_⟩
    simp [hne x]

/-- [R, Theorem 24.8][R] in every real inner product space ([R] states it on `ℝⁿ`): an operator
is cyclically monotone iff it is contained in the subdifferential of a proper lower
semicontinuous convex function. -/
theorem isCyclicallyMonotone_iff_exists_subset_subdifferential :
    IsCyclicallyMonotone T ↔ ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧
      IsProper f ∧ ∀ x, T x ⊆ subdifferential f x :=
  ⟨IsCyclicallyMonotone.exists_subset_subdifferential, fun ⟨f, _, _, _, h⟩ ↦
    (isCyclicallyMonotone_subdifferential f).mono h⟩

/-- **Rockafellar's theorem**, one direction [BC, Theorem 22.18][BC], [R, Theorem 24.9][R]: a
maximally cyclically monotone operator is the subdifferential of a proper lower semicontinuous
convex function. No completeness is needed. -/
theorem IsMaximalCyclicallyMonotone.exists_eq_subdifferential
    (hT : IsMaximalCyclicallyMonotone T) :
    ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
      T = subdifferential f := by
  obtain ⟨f, hf, hl, hp, hsub⟩ := hT.1.exists_subset_subdifferential
  exact ⟨f, hf, hl, hp, funext fun x ↦
    (hsub x).antisymm (hT.2 _ (isCyclicallyMonotone_subdifferential f) hsub x)⟩

/-- A maximally monotone operator that is cyclically monotone is maximally cyclically monotone
[BC, Section 22.2][BC]. -/
theorem IsMaximalMonotone.isMaximalCyclicallyMonotone (hT : IsMaximalMonotone T)
    (hc : IsCyclicallyMonotone T) : IsMaximalCyclicallyMonotone T :=
  ⟨hc, fun _ hS hTS ↦ (isMaximalMonotone_iff_maximal.1 hT).2 hS.isMonotoneOp hTS⟩

/-- A maximally monotone, cyclically monotone operator is the subdifferential of a proper lower
semicontinuous convex function [BC, Section 22.2 and Theorem 22.18][BC]. No completeness is
needed. -/
theorem IsMaximalMonotone.exists_eq_subdifferential (hT : IsMaximalMonotone T)
    (hc : IsCyclicallyMonotone T) :
    ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
      T = subdifferential f :=
  (hT.isMaximalCyclicallyMonotone hc).exists_eq_subdifferential

/-! ### Operators on `ℝ` -/

/-- Cyclic sums do not change when the indices are rotated. -/
theorem sum_inner_finRotate_comp_perm (x u : Fin n → H) (e : Equiv.Perm (Fin n))
    (he : ∀ i, e (finRotate n i) = finRotate n (e i)) :
    ∑ i, ⟪x (e (finRotate n i)) - x (e i), u (e i)⟫_ℝ = ∑ i, ⟪x (finRotate n i) - x i, u i⟫_ℝ := by
  simp_rw [he]
  exact Equiv.sum_comp e fun i ↦ ⟪x (finRotate n i) - x i, u i⟫_ℝ

open Fin.NatCast in
private theorem finRotate_pow_apply (k : ℕ) (i : Fin (n + 1)) :
    (finRotate (n + 1) ^ k) i = i + (k : Fin (n + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

/-- **Monotone operators on `ℝ` are cyclically monotone** [BC, Theorem 22.22][BC],
[R, Section 24][R]. The proof is by induction on the length of the cycle: a cycle is rotated so
that its last point `(x n, u n)` is the lexicographic maximum, and dropping it does not decrease
the cyclic sum (the change is `(x 0 - x n) (u n - u (n - 1)) ≤ 0`). It differs from [BC]'s proof,
which translates the minimal point to the origin. [BC] assumes `gra A ≠ ∅`; the statement here
does not need it. -/
theorem isCyclicallyMonotone_iff_isMonotoneOp_real {T : ℝ → Set ℝ} :
    IsCyclicallyMonotone T ↔ IsMonotoneOp T := by
  refine ⟨IsCyclicallyMonotone.isMonotoneOp, fun hT n ↦ ?_⟩
  induction n with
  | zero => exact isNCyclicallyMonotone_zero T
  | succ n ih =>
    rcases n with _ | n
    · exact isNCyclicallyMonotone_one T
    intro x u hu
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i ↦ toLex (x i, u i))
      Finset.univ_nonempty
    set r := finRotate (n + 2)
    set e := r ^ ((m - Fin.last (n + 1) : Fin (n + 2)) : ℕ)
    have he : e (Fin.last (n + 1)) = m := by
      open Fin.NatCast in
      simp only [e, r, finRotate_pow_apply, Fin.cast_val_eq_self, add_sub_cancel]
    have hcomm : ∀ i, e (r i) = r (e i) := fun i ↦ by
      have h := congrArg (fun σ : Equiv.Perm (Fin (n + 2)) ↦ σ i) (Commute.self_pow r
        ((m - Fin.last (n + 1) : Fin (n + 2)) : ℕ)).eq
      simpa only [Equiv.Perm.mul_apply] using h.symm
    rw [← sum_inner_finRotate_comp_perm x u e hcomm]
    set x' := fun i ↦ x (e i)
    set u' := fun i ↦ u (e i)
    change ∑ i, ⟪x' (r i) - x' i, u' i⟫_ℝ ≤ 0
    have hih := @ih (Fin.init x') (Fin.init u') fun i ↦ hu (e i.castSucc)
    rw [sum_inner_finRotate_eq_rockafellarChainSum] at hih ⊢
    have hd := rockafellarChainSum_sub_rockafellarChainSum (Fin.init x') (Fin.init u')
      (Fin.init x' 0)
      (x' (Fin.last _))
    rw [rockafellarChainSum_eq_init]
    -- the last point is the lexicographic maximum
    have hlast : ∀ i, toLex (x' i, u' i) ≤ toLex (x' (Fin.last _), u' (Fin.last _)) := fun i ↦ by
      simp only [x', u', he]
      exact hm _ (Finset.mem_univ _)
    have h0 := hlast 0
    have h1 := hlast (Fin.last n).castSucc
    have hmono := hT (hu (e (Fin.last _))) (hu (e (Fin.last n).castSucc))
    simp only [Prod.Lex.toLex_le_toLex] at h0 h1
    simp only [Fin.init, Fin.castSucc_zero] at hd hih ⊢
    change 0 ≤ ⟪x' (Fin.last _) - x' (Fin.last n).castSucc,
      u' (Fin.last _) - u' (Fin.last n).castSucc⟫_ℝ at hmono
    simp only [RCLike.inner_apply, conj_trivial] at hd hmono ⊢
    rcases h0 with h0 | ⟨h0, -⟩ <;> rcases h1 with h1 | ⟨h1, h1'⟩ <;> nlinarith

/-- A maximally monotone operator on `ℝ` is the subdifferential of a proper lower semicontinuous
convex function [BC, Corollary 22.23][BC]. -/
theorem IsMaximalMonotone.exists_eq_subdifferential_real {T : ℝ → Set ℝ}
    (hT : IsMaximalMonotone T) :
    ∃ f : ℝ → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧ IsProper f ∧
      T = subdifferential f :=
  hT.exists_eq_subdifferential (isCyclicallyMonotone_iff_isMonotoneOp_real.2 hT.1)

/-! ### Linear operators -/

/-- A cyclically monotone continuous linear operator is symmetric with `⟪A x, x⟫ ≥ 0`: its
antiderivative is differentiable with gradient `A x`, and its second derivative `A` is
symmetric (Mathlib's `second_derivative_symmetric`). -/
private theorem isPositive_of_isCyclicallyMonotone (A : H →L[ℝ] H)
    (hA : IsCyclicallyMonotone fun x ↦ {A x}) : A.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  obtain ⟨f, -, -, -, hsub⟩ := hA.exists_subset_subdifferential
  have hs : ∀ x, HasSubgradientAt f (A x) x := fun x ↦ hsub x rfl
  set F := fun x ↦ (f x).toReal
  have hF : ∀ x, f x = F x := fun x ↦
    (EReal.coe_toReal (hs x).mem_effectiveDomain.ne (hs x).bot_lt.ne').symm
  have hle : ∀ x y, F x + ⟪y - x, A x⟫_ℝ ≤ F y := fun x y ↦ by
    have := (hs x).le y
    rwa [hF, hF, ← EReal.coe_add, EReal.coe_le_coe_iff] at this
  -- `F` is differentiable with derivative `⟪A x, ·⟫`
  have hderiv : ∀ x, HasFDerivAt F (((innerSL ℝ).comp A) x) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : H ↦ ‖h‖ ^ 2) ?_
      (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound ‖A‖ (Eventually.of_forall fun h ↦ ?_)
    have h1 := hle x (x + h)
    have h2 := hle (x + h) x
    rw [add_sub_cancel_left] at h1
    rw [sub_add_cancel_left, inner_neg_left, map_add, inner_add_right] at h2
    have h3 : |⟪h, A h⟫_ℝ| ≤ ‖A‖ * ‖h‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [A.le_opNorm h, norm_nonneg h]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
      Real.norm_eq_abs, norm_pow]
    rw [abs_norm, real_inner_comm h (A x), abs_le]
    constructor <;> nlinarith [abs_le.1 h3, norm_nonneg A]
  refine ⟨fun v w ↦ ?_, fun x ↦ ?_⟩
  · have h := second_derivative_symmetric (x := 0) hderiv ((innerSL ℝ).comp A).hasFDerivAt v w
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply] at h
    rw [ContinuousLinearMap.coe_coe, h, real_inner_comm]
  · have h := isMonotoneOp_singleton_iff.1 hA.isMonotoneOp x 0
    simpa [real_inner_comm] using h
/-- **A linear operator is cyclically monotone iff it is positive** (symmetric with
`⟪A x, x⟫ ≥ 0`), [R, Section 24][R] (the remark after Theorem 24.9, for matrices). Then `A` is the
gradient of `x ↦ ⟪A x, x⟫ / 2`. A merely monotone `A` need not be symmetric
(`ConvexAnalysis.not_isNCyclicallyMonotone_three_rightAngleRotation`). No continuity is assumed:
for `⇒`, the compression of `A` to the plane spanned by `v`, `w` is continuous and cyclically
monotone, and its antiderivative is differentiable with gradient `A x`, whose second derivative
is symmetric. -/
theorem isCyclicallyMonotone_linearMap_iff_isPositive (A : H →ₗ[ℝ] H) :
    IsCyclicallyMonotone (fun x ↦ {A x}) ↔ A.IsPositive := by
  rw [LinearMap.isPositive_iff]
  constructor
  · intro hA
    refine ⟨fun v w ↦ ?_, fun x ↦ ?_⟩
    · -- the compression of `A` to `V = span {v, w}`
      set V := Submodule.span ℝ ({v, w} : Set H)
      have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (toFinite _)
      have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
      set B : V →L[ℝ] V :=
        (V.orthogonalProjectionOnto.toLinearMap ∘ₗ A ∘ₗ V.subtype).toContinuousLinearMap
      have hB : IsCyclicallyMonotone fun x ↦ {B x} := by
        intro n x u hu
        have h := hA n (x := fun i ↦ (x i : H)) (u := fun i ↦ A (x i)) fun i ↦ rfl
        simp only [mem_singleton_iff] at hu
        simp_rw [hu]
        convert h using 2 with i
        simp [B]
      have hs := (isPositive_of_isCyclicallyMonotone B hB).isSymmetric
        ⟨v, Submodule.subset_span (by simp)⟩ ⟨w, Submodule.subset_span (by simp)⟩
      simpa [B] using hs
    · have h := isMonotoneOp_singleton_iff.1 hA.isMonotoneOp x 0
      simpa [real_inner_comm] using h
  · rintro ⟨hsymm, hpos⟩
    refine (isCyclicallyMonotone_subdifferential fun y ↦ ((⟪A y, y⟫_ℝ / 2 : ℝ) : EReal)).mono
      fun x u hu ↦ ?_
    rw [mem_singleton_iff] at hu
    subst hu
    rw [mem_subdifferential, hasSubgradientAt_coe_iff]
    intro y
    have h1 := hpos (y - x)
    have h2 : ⟪A y, x⟫_ℝ = ⟪A x, y⟫_ℝ := by
      rw [hsymm, real_inner_comm]
    simp only [map_sub, inner_sub_left, inner_sub_right] at h1 ⊢
    have e1 : ⟪y, A x⟫_ℝ = ⟪A x, y⟫_ℝ := real_inner_comm _ _
    have e2 : ⟪x, A x⟫_ℝ = ⟪A x, x⟫_ℝ := real_inner_comm _ _
    linarith

/-- A continuous linear operator is cyclically monotone iff it is positive [R, Section 24][R]
(`ConvexAnalysis.isCyclicallyMonotone_linearMap_iff_isPositive`). -/
theorem isCyclicallyMonotone_iff_isPositive (A : H →L[ℝ] H) :
    IsCyclicallyMonotone (fun x ↦ {A x}) ↔ A.IsPositive :=
  (isCyclicallyMonotone_linearMap_iff_isPositive (A : H →ₗ[ℝ] H)).trans
    (ContinuousLinearMap.isPositive_toLinearMap_iff A)

/-! ### The rotation by `π / 2` -/

section Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2))

/-- The rotation by `π / 2` in an oriented plane is maximally monotone [BC, Example 22.15][BC]:
`⟪x, J x⟫ = 0`. -/
theorem isMaximalMonotone_rightAngleRotation :
    IsMaximalMonotone fun x ↦ {o.rightAngleRotation x} :=
  IsMonotoneOp.isMaximalMonotone_of_continuous
    (isMonotoneOp_singleton_iff.2 fun x y ↦ by
      rw [← map_sub, real_inner_comm, o.inner_rightAngleRotation_self])
    o.rightAngleRotation.continuous

/-- The rotation by `π / 2` in an oriented plane is not `3`-cyclically monotone
[BC, Example 22.15][BC]: the cycle `x, J x, -x` gives the sum `2 ‖x‖² > 0`. So a maximally
monotone operator need not be cyclically monotone, nor a subdifferential. -/
theorem not_isNCyclicallyMonotone_three_rightAngleRotation :
    ¬ IsNCyclicallyMonotone 3 fun x ↦ {o.rightAngleRotation x} := by
  intro h
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = 2)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hc := @h ![x, o.rightAngleRotation x, -x]
    ![o.rightAngleRotation x, o.rightAngleRotation (o.rightAngleRotation x),
      o.rightAngleRotation (-x)] fun i ↦ by fin_cases i <;> simp
  have h0 : finRotate 3 0 = 1 := rfl
  have h1 : finRotate 3 1 = 2 := rfl
  have h2 : finRotate 3 2 = 0 := rfl
  have e : ⟪x, o.rightAngleRotation x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact o.inner_rightAngleRotation_self x
  simp only [Fin.sum_univ_three, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
  simp only [o.rightAngleRotation_rightAngleRotation, map_neg, inner_sub_left, inner_neg_left,
    inner_neg_right, o.inner_rightAngleRotation_self, LinearIsometryEquiv.inner_map_map, e,
    real_inner_self_eq_norm_sq] at hc
  have : 0 < ‖x‖ := norm_pos_iff.2 hx
  nlinarith

/-- The rotation by `π / 2` in an oriented plane is not paramonotone, although it is maximally
monotone: so the `3`-cyclic monotonicity in `ConvexAnalysis.IsMaximalMonotone.isParamonotone`
([BC, Proposition 22.17][BC]) cannot be dropped. -/
theorem not_isParamonotone_rightAngleRotation :
    ¬ IsParamonotone fun x ↦ {o.rightAngleRotation x} := by
  intro h
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = 2)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h0 := (h.2 (x := x) (y := 0) rfl rfl (by
    rw [sub_zero, map_zero, sub_zero, real_inner_comm, o.inner_rightAngleRotation_self])).1
  rw [map_zero, mem_singleton_iff, eq_comm, LinearIsometryEquiv.map_eq_zero_iff] at h0
  exact hx h0

end Rotation

section Complete

variable [CompleteSpace H]

/-- The subdifferential of a proper lower semicontinuous convex function on a Hilbert space is
maximally cyclically monotone [BC, Theorem 22.18][BC]: it is maximally monotone
(`ConvexAnalysis.ConvexFun.isMaximalMonotone_subdifferential`) and cyclically monotone. -/
theorem ConvexFun.isMaximalCyclicallyMonotone_subdifferential (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) (hp : IsProper f) :
    IsMaximalCyclicallyMonotone (subdifferential f) :=
  (hf.isMaximalMonotone_subdifferential hl hp).isMaximalCyclicallyMonotone
    (isCyclicallyMonotone_subdifferential f)

/-- **Rockafellar's cyclic monotonicity theorem** [BC, Theorem 22.18][BC], [R, Theorem 24.9][R]
(from [Rockafellar1966]): an operator on a Hilbert space is maximally cyclically monotone iff it
is the subdifferential of a proper lower semicontinuous convex function. -/
theorem isMaximalCyclicallyMonotone_iff_exists_eq_subdifferential :
    IsMaximalCyclicallyMonotone T ↔ ∃ f : H → EReal, ConvexFun f ∧ LowerSemicontinuous f ∧
      IsProper f ∧ T = subdifferential f :=
  ⟨IsMaximalCyclicallyMonotone.exists_eq_subdifferential, fun ⟨_, hf, hl, hp, h⟩ ↦
    h ▸ hf.isMaximalCyclicallyMonotone_subdifferential hl hp⟩

/-- **Uniqueness of the antiderivative** [BC, Proposition 22.19][BC], [R, Theorem 24.9][R]: if
`∂f ⊆ ∂g` for proper lower semicontinuous convex functions `f`, `g` on a Hilbert space, then
`f = g + c` for a real constant `c`. [BC] assumes `∂f = ∂g`; [R]'s proof of Theorem 24.9 uses the
inclusion (on `ℝⁿ`). The proof compares the Moreau envelopes: `prox_{γg} = prox_{γf}`, since
`prox_{γf} x` exists and its optimality condition for `f` is one for `g`, so the envelopes have the
same gradient, differ by a constant, and converge to `f` and `g` as `γ ↓ 0`. Completeness cannot
be dropped (see the implementation notes of this file). -/
theorem ConvexFun.exists_eq_add_const_of_subdifferential_subset (hf : ConvexFun f)
    (hfl : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hgl : LowerSemicontinuous g) (hgp : IsProper g)
    (h : ∀ x, subdifferential f x ⊆ subdifferential g x) : ∃ c : ℝ, ∀ x, f x = g x + c := by
  -- the proximity operators agree
  have hprox : ∀ γ : ℝ, 0 < γ → ∀ x, prox (fun y ↦ (γ : EReal) * g y) x =
      prox (fun y ↦ (γ : EReal) * f y) x := fun γ hγ x ↦
    (hg.prox_const_mul_eq_iff hgl hgp hγ).2 (h _ ((hf.prox_const_mul_eq_iff hfl hfp hγ).1 rfl))
  -- a point `p` with a subgradient `v`
  set p := prox f 0
  have hv : HasSubgradientAt f (0 - p) p := hf.hasSubgradientAt_prox hfl hfp 0
  set c := (f p).toReal - (g p).toReal
  -- `e_γ f = e_γ g + c` for every `γ > 0`
  have henv : ∀ γ : ℝ, 0 < γ → ∀ x, moreauEnvelope γ f x = moreauEnvelope γ g x + c := by
    intro γ hγ x
    set D := fun y ↦ (moreauEnvelope γ f y).toReal - (moreauEnvelope γ g y).toReal
    have hD : ∀ y, HasFDerivAt D (0 : H →L[ℝ] ℝ) y := fun y ↦ by
      have h1 := HasGradientAt.sub (hf.hasGradientAt_moreauEnvelope hfl hfp hγ y)
        (hg.hasGradientAt_moreauEnvelope hgl hgp hγ y)
      rw [hprox γ hγ y, sub_self, hasGradientAt_iff_hasFDerivAt, map_zero] at h1
      exact h1
    have hconst := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun y ↦ (hD y).differentiableAt)
      (fun y ↦ (hD y).fderiv) x (p + γ • (0 - p))
    have hpz : prox (fun y ↦ (γ : EReal) * f y) (p + γ • (0 - p)) = p := by
      refine (hf.prox_const_mul_eq_iff hfl hfp hγ).2 ?_
      rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
    have hDz : D (p + γ • (0 - p)) = c := by
      simp only [D, hf.toReal_moreauEnvelope hfl hfp hγ, hg.toReal_moreauEnvelope hgl hgp hγ,
        hprox γ hγ, hpz, c]
      ring
    rw [hf.moreauEnvelope_eq_coe hfl hfp hγ x, hg.moreauEnvelope_eq_coe hgl hgp hγ x,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have : D x = c := hconst.trans hDz
    simp only [D] at this
    linarith
  refine ⟨c, fun x ↦ tendsto_nhds_unique
    (hf.tendsto_moreauEnvelope_nhdsGT_zero hfl (fun y ↦ (hfp.bot_lt y).ne') x) ?_⟩
  refine (tendsto_add_coe (hg.tendsto_moreauEnvelope_nhdsGT_zero hgl (fun y ↦ (hgp.bot_lt y).ne')
    x) tendsto_const_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact (henv γ hγ x).symm

/-- **Uniqueness of the antiderivative** [BC, Proposition 22.19][BC]: proper lower semicontinuous
convex functions on a Hilbert space with the same subdifferential differ by a constant. -/
theorem ConvexFun.exists_eq_add_const_of_subdifferential_eq (hf : ConvexFun f)
    (hfl : LowerSemicontinuous f) (hfp : IsProper f) (hg : ConvexFun g)
    (hgl : LowerSemicontinuous g) (hgp : IsProper g) (h : subdifferential f = subdifferential g) :
    ∃ c : ℝ, ∀ x, f x = g x + c :=
  hf.exists_eq_add_const_of_subdifferential_subset hfl hfp hg hgl hgp fun x ↦ (congrFun h x).le

/-- Rockafellar's antiderivative of `∂f` recovers `f`: for a proper lower semicontinuous convex `f`
on a Hilbert space and `u₀ ∈ ∂f x₀`, `rockafellarFunction (∂f) x₀ u₀ = f - f x₀`. -/
theorem ConvexFun.rockafellarFunction_subdifferential (hf : ConvexFun f)
    (hl : LowerSemicontinuous f) (hp : IsProper f) (h₀ : HasSubgradientAt f u₀ x₀) :
    rockafellarFunction (subdifferential f) x₀ u₀ = fun y ↦ f y - f x₀ := by
  have hT := isCyclicallyMonotone_subdifferential f
  obtain ⟨c, hc⟩ := hf.exists_eq_add_const_of_subdifferential_subset hl hp
    (convexFun_rockafellarFunction _ x₀ u₀) (lowerSemicontinuous_rockafellarFunction _ x₀ u₀)
    (hT.isProper_rockafellarFunction h₀) fun x u hu ↦ hT.hasSubgradientAt_rockafellarFunction h₀ hu
  have hx₀ := hc x₀
  rw [hT.rockafellarFunction_self h₀, zero_add] at hx₀
  funext y
  rw [hc y, hx₀, EReal.add_sub_cancel_right]

end Complete

end ConvexAnalysis
