/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.Inclusion.Core.ToSet

/-!
# Ball arithmetic

Ball arithmetic (midpoint–radius arithmetic) encloses an unknown element `x` of a normed ring `R`
in a ball `⟨c, r⟩`, a center `c : R` and a radius `r ≥ 0` that stand for `closedBall c r`.
The operations on balls have the **inclusion property**: if `x ∈ B₁` and `y ∈ B₂`, then
`x + y ∈ B₁ + B₂`, `x * y ∈ B₁ * B₂`, and so on. Hence evaluating an expression in balls
gives a ball that contains the value of the expression at every point of the input balls. This
is the arithmetic of Arb [Johansson, *Arb*][Johansson2017] and of van der Hoeven's
[*Ball arithmetic*][vanderHoeven2010]; on `ℝ` it is Rump's midpoint–radius interval arithmetic
[Rump, *Fast and parallel interval arithmetic*][Rump1999]. The theorems that turn enclosures into
existence proofs are in `ConvexAnalysis.RadiiPolynomial`.

## Main definitions

* `ConvexAnalysis.Ball R`: a ball, a center and a radius in `ℝ≥0`.
* `ConvexAnalysis.Ball.toSet B`: the set `closedBall B.center B.radius` that `B` stands for. It is
  the `Inclusion.ToSet` instance of Mathlib's `inclusion` tactic, which gives `x ∈ B`.
* The ball order `B ≤ B'`: `‖B.center - B'.center‖ + B.radius ≤ B'.radius`, a preorder, and a
  partial order in normed groups.
* The operations `B₁ + B₂`, `-B`, `B₁ - B₂`, `a • B`, `B₁ * B₂` with radius
  `‖c₁‖ r₂ + ‖c₂‖ r₁ + r₁ r₂`, `B ^ n` with radius `(‖c‖ + r) ^ n - ‖c‖ ^ n`, and `B⁻¹` with
  center `c⁻¹` and radius `‖c⁻¹‖² r / (1 - ‖c⁻¹‖ r)` (the radius is `0`, and `B⁻¹` no enclosure,
  if `‖c⁻¹‖ r ≥ 1`).
* `ConvexAnalysis.Ball.horner X A n`: Horner's scheme `A 0 + (A 1 + ⋯ * X) * X` in balls.
* `ConvexAnalysis.Ball.enlarge B ε`: the ball with the radius enlarged by `ε`.
* `ConvexAnalysis.Ball.ofIcc a b`: the ball `[a, b]` in `ℝ`;
  `ConvexAnalysis.Ball.toInterval`, `ConvexAnalysis.Ball.ofInterval`: the maps between balls in `ℝ`
  and Mathlib's `NonemptyInterval ℝ`, and `ConvexAnalysis.Ball.orderIsoInterval`, the order
  isomorphism they form.

## Main statements

* The **inclusion property**: `ConvexAnalysis.Ball.add_mem_add`, `neg_mem_neg`, `sub_mem_sub`,
  `smul_mem_smul`, `mul_mem_mul`, `pow_mem_pow`, `inverse_mem_inv` (in a complete normed ring:
  if `‖c⁻¹‖ r < 1`, every element of `B` is a unit, `isUnit_of_mem`, and its inverse lies in
  `B⁻¹`), `inv_mem_inv` (normed division rings), `sum_mem_horner` and `eval_mem_horner`
  (polynomials).
* **Inclusion isotonicity** in the ball order: `ConvexAnalysis.Ball.add_mono`, `neg_mono`,
  `sub_mono`, `smul_mono`, `mul_mono`, `pow_mono`, `inv_mono`, `horner_mono`. With
  `toSet_mono`, a ball computed from bigger input balls, or rounded outwards, still encloses the
  exact values.
* `ConvexAnalysis.Ball.le_iff_toSet_subset`: in a nontrivial real normed space the ball order is
  inclusion of the sets.
* `ConvexAnalysis.Ball.toSet_add`: in a real normed space, ball addition is exact, it is the
  Minkowski sum of the two sets.
* `ConvexAnalysis.Ball.toSet_eq_Icc`, `ConvexAnalysis.Ball.coe_toInterval`: in `ℝ`, a ball is the
  interval `[c - r, c + r]`; `ConvexAnalysis.Ball.orderIsoInterval`: balls in `ℝ` with the ball
  order are intervals with inclusion, and ball addition and negation are the interval operations
  (`ConvexAnalysis.Ball.toInterval_add`, `ConvexAnalysis.Ball.toInterval_neg`).
* `ConvexAnalysis.Ball.radius_mul_le_of_forall_mul_mem_Icc`: **Rump's overestimation bound**: in
  `ℝ`, the radius of the ball product is at most `3 / 2` times the radius of the interval
  product, the smallest interval containing all products.

## Implementation notes

* A ball is a structure with a radius in `ℝ≥0`, so that every ball denotes a nonempty set, as in
  Arb, where radii are unsigned. With negative radii (empty balls) the ball order would no longer
  agree with inclusion of sets.
* The order on balls is the one of [van der Hoeven][vanderHoeven2010]: `B ≤ B'` if
  `‖c - c'‖ + r ≤ r'`. It implies `B.toSet ⊆ B'.toSet` (`toSet_mono`) in every seminormed group,
  and is equivalent to it in nontrivial real normed spaces (`le_iff_toSet_subset`). Isotonicity is
  stated for this order: in a general normed ring set inclusion carries too little information
  (in the trivial ring all balls are equal as sets).
* **Rounding** is modelled abstractly: an implementation with floating-point centers and radii
  computes, instead of the exact result `B` of an operation, a ball `B'` with `B ≤ B'`, that is a
  center `c'` with `‖c - c'‖ ≤ δ` and a radius `r' ≥ r + δ` rounded upwards (`le_mk`). Every such
  `B'` encloses all values (`mem_of_le`), and by isotonicity so does every later operation on it.
  `enlarge` is the special case of an enlarged radius. No floating-point format is formalized.
* The operations are instances (`Add`, `Neg`, `Sub`, `SMul`, `Mul`, `Pow`, `Inv`), but balls form
  no ring: `B * (B₁ + B₂)` and `B * B₁ + B * B₂` have the same center, and the radius of the
  first is smaller in general (subdistributivity). `B ^ n` has its own radius formula; in `ℝ`
  it agrees with the radius of the repeated product `B * ⋯ * B`. The inverse uses
  `Ring.inverse`, which is `0` at non-units; the inclusion theorems assume that the center is a
  unit.
* The power uses `‖(c + h) ^ n - c ^ n‖ ≤ (‖c‖ + ‖h‖) ^ n - ‖c‖ ^ n`, valid in every normed ring,
  commutative or not, and without `‖1‖ = 1`. Horner's scheme multiplies by `X` on the right, so
  that it evaluates `∑ aᵢ xⁱ` also in noncommutative rings, as `Polynomial.eval` does.
* **Relation to Mathlib's `inclusion` tactic.** The tactic (Mathlib PR #42850, by David Ledvinka)
  proves goals by evaluating them in a type `Iα` of enclosures with a class
  `Inclusion.ToSet Iα α`, `toSet : Iα → Set α`; its PR names ball arithmetic as one intended
  instance. Here `Ball R` is such an `Iα` for `α = R`, with `toSet B = closedBall c r`, and it has
  the tactic's `Refine` and `Coarsen` instances (intersection and union enclosures). The tactic
  computes in the kernel, so its enclosure types have computable endpoints (`Interval Dyadic` for
  `ℝ`); `Ball ℝ` has real centers and is the mathematical model, which an extension with
  dyadic centers and radii would map into `ℝ`. No inclusion extension for balls is registered
  here; the examples in `ConvexAnalysis.ComputerAssistedProofs` use the existing interval
  extension `dyadic_interval` to check the numerical conditions of the radii polynomial theorem.
* On 2026-11-30 Mathlib had no ball arithmetic and no open pull request for it; searches for
  "ball arithmetic", "midpoint radius", "radii polynomial", "rigorous numerics" and "validated
  numerics" found only the `inclusion` tactic (#42850, merged) and its extensions (#45638 and
  #46487 merged, by now also #46628, #46311 and #45432; #45720 open).

## References

* [J. van der Hoeven, *Ball arithmetic*][vanderHoeven2010], in: A. Beckmann, C. Gaßner,
  B. Löwe (eds.), *Logical Approaches to Barriers in Computing and Complexity*, Preprint-Reihe
  Mathematik 6, Universität Greifswald, 2010, 179–208 (HAL preprint hal-00432152, 2009).
* [S. M. Rump, *Fast and parallel interval arithmetic*][Rump1999], BIT 39 (1999), 534–554.
* [S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*][Rump2010],
  Acta Numerica 19 (2010), 287–449.
* [F. Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval
  arithmetic*][Johansson2017], IEEE Trans. Comput. 66 (2017), 1281–1292.

## Tags

ball arithmetic, midpoint–radius arithmetic, interval arithmetic, inclusion property, inclusion
isotonicity, rigorous numerics, validated numerics
-/

@[expose] public section

open Metric Set
open scoped NNReal Pointwise

namespace ConvexAnalysis

/-- A **ball** in `R`: a center `c` and a radius `r ≥ 0`, standing for the closed ball
`closedBall c r` (`ConvexAnalysis.Ball.toSet`). -/
@[ext]
structure Ball (R : Type*) where
  /-- The center (midpoint) of the ball. -/
  center : R
  /-- The radius of the ball. -/
  radius : ℝ≥0

/-- Two balls are equal if their centers and their radii are equal. -/
add_decl_doc Ball.ext

/-- Two balls are equal iff their centers and their radii are equal. -/
add_decl_doc Ball.ext_iff

namespace Ball

variable {R : Type*}

section Seminormed

variable [SeminormedAddCommGroup R] {B B' B₁ B₂ B₁' B₂' : Ball R} {x y : R}

/-- The set that a ball stands for, `closedBall B.center B.radius`. -/
def toSet (B : Ball R) : Set R := closedBall B.center B.radius

/-- Balls are enclosures in the sense of Mathlib's `inclusion` tactic. This instance gives the
membership `x ∈ B`, which means `x ∈ B.toSet`. -/
instance : Inclusion.ToSet (Ball R) R := ⟨toSet⟩

/-- Membership in a ball is membership in its set. -/
theorem mem_iff_mem_toSet : x ∈ B ↔ x ∈ B.toSet := Iff.rfl

/-- `x ∈ B` iff `‖x - c‖ ≤ r`. -/
@[simp]
theorem mem_iff : x ∈ B ↔ ‖x - B.center‖ ≤ B.radius := mem_closedBall_iff_norm

/-- The center lies in the ball. -/
theorem center_mem (B : Ball R) : B.center ∈ B := by simp

/-- The **ball order** of van der Hoeven: `B ≤ B'` if `‖B.center - B'.center‖ + B.radius ≤
B'.radius`. It implies `B.toSet ⊆ B'.toSet` (`ConvexAnalysis.Ball.toSet_mono`). -/
instance : Preorder (Ball R) where
  le B B' := ‖B.center - B'.center‖ + B.radius ≤ B'.radius
  le_refl B := by simp
  le_trans B₁ B₂ B₃ h₁₂ h₂₃ := by
    change ‖B₁.center - B₂.center‖ + B₁.radius ≤ B₂.radius at h₁₂
    change ‖B₂.center - B₃.center‖ + B₂.radius ≤ B₃.radius at h₂₃
    linarith [norm_sub_le_norm_sub_add_norm_sub B₁.center B₂.center B₃.center]

/-- The definition of the ball order. -/
theorem le_def : B ≤ B' ↔ ‖B.center - B'.center‖ + B.radius ≤ B'.radius := Iff.rfl

/-- A ball with the same center and a bigger radius is bigger. -/
theorem le_of_center_eq (hc : B.center = B'.center) (hr : B.radius ≤ B'.radius) : B ≤ B' := by
  simpa [le_def, hc] using hr

/-- The ball order implies inclusion of the sets. -/
theorem toSet_mono (h : B ≤ B') : B.toSet ⊆ B'.toSet :=
  closedBall_subset_closedBall' (by rw [dist_eq_norm, add_comm]; exact h)

/-- A bigger ball contains every element of a smaller one. -/
theorem mem_of_le (hx : x ∈ B) (h : B ≤ B') : x ∈ B' := toSet_mono h hx

/-- **Rounding**: replacing the center `c` by `c'` with `‖c - c'‖ ≤ δ` and the radius `r` by
`r' ≥ r + δ` gives a bigger ball. This is how a floating-point implementation of an operation
returns an enclosure of the exact result. -/
theorem le_mk {c c' : R} {r r' : ℝ≥0} {δ : ℝ} (hc : ‖c - c'‖ ≤ δ) (hr : r + δ ≤ r') :
    (⟨c, r⟩ : Ball R) ≤ ⟨c', r'⟩ := by
  rw [le_def]
  dsimp only
  linarith

/-- The ball `B` with its radius enlarged by `ε`. -/
def enlarge (B : Ball R) (ε : ℝ≥0) : Ball R := ⟨B.center, B.radius + ε⟩

/-- Enlarging the radius keeps a valid enclosure. -/
theorem le_enlarge (B : Ball R) (ε : ℝ≥0) : B ≤ B.enlarge ε :=
  le_of_center_eq rfl le_self_add

/-- The ball `⟨c, 0⟩` that stands for the point `c` (in a normed group). -/
def point (c : R) : Ball R := ⟨c, 0⟩

/-- `c` lies in the point ball `⟨c, 0⟩`. -/
theorem mem_point (c : R) : c ∈ point c := (point c).center_mem

/-! ### Addition, negation, subtraction -/

/-- The ball sum: center `c₁ + c₂` and radius `r₁ + r₂`. -/
instance : Add (Ball R) := ⟨fun B₁ B₂ ↦ ⟨B₁.center + B₂.center, B₁.radius + B₂.radius⟩⟩

/-- The center of a ball sum. -/
@[simp] theorem center_add : (B₁ + B₂).center = B₁.center + B₂.center := rfl
/-- The radius of a ball sum. -/
@[simp] theorem radius_add : (B₁ + B₂).radius = B₁.radius + B₂.radius := rfl

/-- **Inclusion property** of ball addition. -/
theorem add_mem_add (hx : x ∈ B₁) (hy : y ∈ B₂) : x + y ∈ B₁ + B₂ := by
  rw [mem_iff] at *
  rw [center_add, radius_add, NNReal.coe_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

/-- **Inclusion isotonicity** of ball addition. -/
theorem add_mono (h₁ : B₁ ≤ B₁') (h₂ : B₂ ≤ B₂') : B₁ + B₂ ≤ B₁' + B₂' := by
  rw [le_def] at *
  rw [center_add, center_add, radius_add, radius_add, NNReal.coe_add, NNReal.coe_add,
    add_sub_add_comm]
  linarith [norm_add_le (B₁.center - B₁'.center) (B₂.center - B₂'.center)]

/-- The ball negation: center `-c` and radius `r`. -/
instance : Neg (Ball R) := ⟨fun B ↦ ⟨-B.center, B.radius⟩⟩

/-- The center of a ball negation. -/
@[simp] theorem center_neg : (-B).center = -B.center := rfl
/-- The radius of a ball negation. -/
@[simp] theorem radius_neg : (-B).radius = B.radius := rfl

/-- **Inclusion property** of ball negation. -/
theorem neg_mem_neg (hx : x ∈ B) : -x ∈ -B := by
  rw [mem_iff] at *
  rwa [center_neg, radius_neg, ← neg_sub', norm_neg]

/-- **Inclusion isotonicity** of ball negation. -/
theorem neg_mono (h : B ≤ B') : -B ≤ -B' := by
  rw [le_def] at *
  rwa [center_neg, center_neg, radius_neg, radius_neg, ← neg_sub', norm_neg]

/-- The ball difference: center `c₁ - c₂` and radius `r₁ + r₂`. -/
instance : Sub (Ball R) := ⟨fun B₁ B₂ ↦ ⟨B₁.center - B₂.center, B₁.radius + B₂.radius⟩⟩

/-- The center of a ball difference. -/
@[simp] theorem center_sub : (B₁ - B₂).center = B₁.center - B₂.center := rfl
/-- The radius of a ball difference. -/
@[simp] theorem radius_sub : (B₁ - B₂).radius = B₁.radius + B₂.radius := rfl

/-- Ball subtraction is the sum with the negation. -/
protected theorem sub_eq_add_neg (B₁ B₂ : Ball R) : B₁ - B₂ = B₁ + -B₂ := by
  ext
  · exact _root_.sub_eq_add_neg _ _
  · rfl

/-- **Inclusion property** of ball subtraction. -/
theorem sub_mem_sub (hx : x ∈ B₁) (hy : y ∈ B₂) : x - y ∈ B₁ - B₂ := by
  rw [Ball.sub_eq_add_neg, _root_.sub_eq_add_neg]
  exact add_mem_add hx (neg_mem_neg hy)

/-- **Inclusion isotonicity** of ball subtraction. -/
theorem sub_mono (h₁ : B₁ ≤ B₁') (h₂ : B₂ ≤ B₂') : B₁ - B₂ ≤ B₁' - B₂' := by
  rw [Ball.sub_eq_add_neg, Ball.sub_eq_add_neg]
  exact add_mono h₁ (neg_mono h₂)

/-! ### Scalar multiples -/

section SMul

variable {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 R]

/-- The scalar multiple: center `a • c` and radius `‖a‖ r`. -/
instance : SMul 𝕜 (Ball R) := ⟨fun a B ↦ ⟨a • B.center, ‖a‖₊ * B.radius⟩⟩

/-- The center of a scalar multiple. -/
@[simp] theorem center_smul (a : 𝕜) : (a • B).center = a • B.center := rfl
/-- The radius of a scalar multiple. -/
@[simp] theorem radius_smul (a : 𝕜) : (a • B).radius = ‖a‖₊ * B.radius := rfl

variable [IsBoundedSMul 𝕜 R]

/-- **Inclusion property** of scalar multiples. -/
theorem smul_mem_smul (a : 𝕜) (hx : x ∈ B) : a • x ∈ a • B := by
  rw [mem_iff] at *
  rw [center_smul, radius_smul, NNReal.coe_mul, coe_nnNorm, ← smul_sub]
  exact (norm_smul_le a _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg a))

/-- **Inclusion isotonicity** of scalar multiples. -/
theorem smul_mono (a : 𝕜) (h : B ≤ B') : a • B ≤ a • B' := by
  rw [le_def] at *
  rw [center_smul, center_smul, radius_smul, radius_smul, NNReal.coe_mul, NNReal.coe_mul,
    coe_nnNorm, ← smul_sub]
  calc ‖a • (B.center - B'.center)‖ + ‖a‖ * B.radius
      ≤ ‖a‖ * ‖B.center - B'.center‖ + ‖a‖ * B.radius := by
        gcongr
        exact norm_smul_le a _
    _ = ‖a‖ * (‖B.center - B'.center‖ + B.radius) := by ring
    _ ≤ ‖a‖ * B'.radius := mul_le_mul_of_nonneg_left h (norm_nonneg a)

end SMul

end Seminormed

/-- In a normed group the ball order is a **partial order**: `B ≤ B'` and `B' ≤ B` give
`2 ‖c - c'‖ ≤ 0`, so the centers and then the radii agree. -/
instance {R : Type*} [NormedAddCommGroup R] : PartialOrder (Ball R) where
  __ := (inferInstance : Preorder (Ball R))
  le_antisymm B B' h h' := by
    rw [le_def] at h h'
    rw [norm_sub_rev] at h'
    have hc : ‖B.center - B'.center‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    have hr : (B.radius : ℝ) = B'.radius := by linarith
    exact Ball.ext (sub_eq_zero.1 (norm_eq_zero.1 hc)) (NNReal.coe_injective hr)

/-! ### The ball order and inclusion of sets -/

section RealNormed

variable [NormedAddCommGroup R] [NormedSpace ℝ R] {B B₁ B₂ : Ball R}

/-- In a nontrivial real normed space, the **ball order is inclusion of the sets**: if
`closedBall c r ⊆ closedBall c' r'` with `r ≥ 0`, the point `c + r u`, for the unit vector `u` in
the direction `c - c'`, gives `‖c - c'‖ + r ≤ r'`. -/
theorem le_iff_toSet_subset [Nontrivial R] {B' : Ball R} : B ≤ B' ↔ B.toSet ⊆ B'.toSet := by
  refine ⟨toSet_mono, fun h ↦ ?_⟩
  set d := B.center - B'.center
  obtain ⟨u, hu⟩ : ∃ u : R, ‖u‖ = 1 ∧ d = ‖d‖ • u := by
    rcases eq_or_ne d 0 with hd | hd
    · obtain ⟨u, hu⟩ := exists_norm_eq R zero_le_one
      exact ⟨u, hu, by simp [hd]⟩
    · refine ⟨‖d‖⁻¹ • d, by simp [norm_smul, hd], ?_⟩
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hd), one_smul]
  have hmem : B.center + (B.radius : ℝ) • u ∈ B.toSet := by
    rw [toSet, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hu.1, mul_one]
    simp
  have h' := h hmem
  rw [toSet, mem_closedBall_iff_norm] at h'
  have heq : B.center + (B.radius : ℝ) • u - B'.center = (‖d‖ + B.radius) • u := by
    rw [add_smul, ← hu.2]
    simp only [d]
    abel
  rw [heq, norm_smul, hu.1, mul_one, Real.norm_of_nonneg (by positivity)] at h'
  exact h'

/-- In a real normed space, **ball addition is exact**: the set of `B₁ + B₂` is the Minkowski sum
of the sets of `B₁` and `B₂`. -/
theorem toSet_add (B₁ B₂ : Ball R) : (B₁ + B₂).toSet = B₁.toSet + B₂.toSet := by
  refine Subset.antisymm (fun z hz ↦ ?_) ?_
  · set w := z - (B₁.center + B₂.center)
    have hw : ‖w‖ ≤ B₁.radius + B₂.radius := by
      rw [toSet, mem_closedBall_iff_norm] at hz
      simpa using hz
    set s : ℝ := B₁.radius + B₂.radius
    set t : ℝ := if s = 0 then 1 else B₁.radius / s
    have ht0 : 0 ≤ t := by
      simp only [t]
      split_ifs <;> positivity
    have ht1 : t ≤ 1 := by
      simp only [t]
      split_ifs with hs
      · exact le_rfl
      · exact div_le_one_of_le₀ (le_add_of_nonneg_right B₂.radius.2) (by positivity)
    have hts : t * s = B₁.radius ∨ s = 0 := by
      simp only [t]
      split_ifs with hs
      · exact Or.inr hs
      · exact Or.inl (div_mul_cancel₀ _ hs)
    have hs0 : 0 ≤ s := by positivity
    refine ⟨B₁.center + t • w, ?_, B₂.center + (1 - t) • w, ?_, ?_⟩
    · rw [toSet, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht0]
      rcases hts with h | h
      · rw [← h]
        exact mul_le_mul_of_nonneg_left hw ht0
      · have : ‖w‖ = 0 := le_antisymm (h ▸ hw) (norm_nonneg w)
        simp [this]
    · rw [toSet, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 ht1)]
      rcases hts with h | h
      · calc (1 - t) * ‖w‖ ≤ (1 - t) * s := mul_le_mul_of_nonneg_left hw (sub_nonneg.2 ht1)
          _ = B₂.radius := by rw [sub_mul, one_mul, h]; simp [s]
      · have : ‖w‖ = 0 := le_antisymm (h ▸ hw) (norm_nonneg w)
        simp [this]
    · simp only [w]
      rw [add_add_add_comm, ← add_smul, add_sub_cancel, one_smul, add_sub_cancel]
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact add_mem_add hx hy

end RealNormed

/-! ### Multiplication and powers -/

section Mul

variable [NonUnitalSeminormedRing R] {B B₁ B₂ B₁' B₂' : Ball R} {x y : R}

/-- The ball product: center `c₁ c₂` and radius `‖c₁‖ r₂ + ‖c₂‖ r₁ + r₁ r₂`. -/
instance : Mul (Ball R) :=
  ⟨fun B₁ B₂ ↦ ⟨B₁.center * B₂.center,
    ‖B₁.center‖₊ * B₂.radius + ‖B₂.center‖₊ * B₁.radius + B₁.radius * B₂.radius⟩⟩

/-- The center of a ball product. -/
@[simp] theorem center_mul : (B₁ * B₂).center = B₁.center * B₂.center := rfl
/-- The radius of a ball product. -/
@[simp] theorem radius_mul : (B₁ * B₂).radius =
    ‖B₁.center‖₊ * B₂.radius + ‖B₂.center‖₊ * B₁.radius + B₁.radius * B₂.radius := rfl

/-- The radius of a ball product, in `ℝ`. -/
theorem coe_radius_mul : ((B₁ * B₂).radius : ℝ) =
    ‖B₁.center‖ * B₂.radius + ‖B₂.center‖ * B₁.radius + B₁.radius * B₂.radius := by
  simp

/-- `x y - c₁ c₂ = c₁ (y - c₂) + (x - c₁) c₂ + (x - c₁) (y - c₂)`, in any ring. -/
private theorem norm_mul_sub_mul_le (x y c₁ c₂ : R) :
    ‖x * y - c₁ * c₂‖ ≤ ‖c₁‖ * ‖y - c₂‖ + ‖x - c₁‖ * ‖c₂‖ + ‖x - c₁‖ * ‖y - c₂‖ := by
  have : x * y - c₁ * c₂ = c₁ * (y - c₂) + (x - c₁) * c₂ + (x - c₁) * (y - c₂) := by
    noncomm_ring
  rw [this]
  refine (norm_add₃_le).trans ?_
  gcongr <;> exact norm_mul_le _ _

/-- **Inclusion property** of the ball product. -/
theorem mul_mem_mul (hx : x ∈ B₁) (hy : y ∈ B₂) : x * y ∈ B₁ * B₂ := by
  rw [mem_iff] at *
  rw [center_mul, coe_radius_mul]
  refine (norm_mul_sub_mul_le x y _ _).trans ?_
  have h₁ := norm_nonneg (x - B₁.center)
  have h₂ := norm_nonneg (y - B₂.center)
  calc ‖B₁.center‖ * ‖y - B₂.center‖ + ‖x - B₁.center‖ * ‖B₂.center‖ +
        ‖x - B₁.center‖ * ‖y - B₂.center‖
      ≤ ‖B₁.center‖ * B₂.radius + B₁.radius * ‖B₂.center‖ + B₁.radius * B₂.radius := by
        gcongr
    _ = _ := by ring

/-- **Inclusion isotonicity** of the ball product. -/
theorem mul_mono (h₁ : B₁ ≤ B₁') (h₂ : B₂ ≤ B₂') : B₁ * B₂ ≤ B₁' * B₂' := by
  rw [le_def] at *
  rw [center_mul, center_mul, coe_radius_mul, coe_radius_mul]
  set d₁ := ‖B₁.center - B₁'.center‖
  set d₂ := ‖B₂.center - B₂'.center‖
  have hc₁ : ‖B₁.center‖ ≤ ‖B₁'.center‖ + d₁ := norm_le_insert' _ _
  have hc₂ : ‖B₂.center‖ ≤ ‖B₂'.center‖ + d₂ := norm_le_insert' _ _
  have hd := norm_mul_sub_mul_le B₁.center B₂.center B₁'.center B₂'.center
  have := B₁.radius.2
  have := B₂.radius.2
  have := B₁'.radius.2
  have := B₂'.radius.2
  have hd₁ : 0 ≤ d₁ := norm_nonneg _
  have hd₂ : 0 ≤ d₂ := norm_nonneg _
  have ha₁ := norm_nonneg B₁'.center
  have ha₂ := norm_nonneg B₂'.center
  calc ‖B₁.center * B₂.center - B₁'.center * B₂'.center‖ +
        (‖B₁.center‖ * B₂.radius + ‖B₂.center‖ * B₁.radius + B₁.radius * B₂.radius)
      ≤ (‖B₁'.center‖ * d₂ + d₁ * ‖B₂'.center‖ + d₁ * d₂) +
        ((‖B₁'.center‖ + d₁) * B₂.radius + (‖B₂'.center‖ + d₂) * B₁.radius +
          B₁.radius * B₂.radius) := by
        gcongr
    _ = ‖B₁'.center‖ * (d₂ + B₂.radius) + ‖B₂'.center‖ * (d₁ + B₁.radius) +
          (d₁ + B₁.radius) * (d₂ + B₂.radius) := by ring
    _ ≤ ‖B₁'.center‖ * B₂'.radius + ‖B₂'.center‖ * B₁'.radius + B₁'.radius * B₂'.radius := by
        gcongr

end Mul

section Pow

variable [SeminormedRing R] {B B' : Ball R} {x c : R} {r : ℝ}

/-- The **power bound** in a normed ring: `‖x ^ n - c ^ n‖ ≤ (‖c‖ + r) ^ n - ‖c‖ ^ n` for
`‖x - c‖ ≤ r`. It needs neither commutativity nor `‖1‖ = 1`. -/
theorem norm_pow_sub_pow_le (hx : ‖x - c‖ ≤ r) (n : ℕ) :
    ‖x ^ n - c ^ n‖ ≤ (‖c‖ + r) ^ n - ‖c‖ ^ n := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have hxn : ‖x‖ ≤ ‖c‖ + r := (norm_le_insert' x c).trans (by linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hx
    have hcn : ‖c ^ n‖ ≤ ‖c‖ ^ n := norm_pow_le' c hn
    have hsplit : x ^ (n + 1) - c ^ (n + 1) = (x ^ n - c ^ n) * x + c ^ n * (x - c) := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    have hmono : ‖c‖ ^ n ≤ (‖c‖ + r) ^ n := pow_le_pow_left₀ (norm_nonneg c) (by linarith) n
    rw [hsplit]
    calc ‖(x ^ n - c ^ n) * x + c ^ n * (x - c)‖
        ≤ ‖x ^ n - c ^ n‖ * ‖x‖ + ‖c ^ n‖ * ‖x - c‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ((‖c‖ + r) ^ n - ‖c‖ ^ n) * (‖c‖ + r) + ‖c‖ ^ n * r :=
          add_le_add (mul_le_mul ih hxn (norm_nonneg _) (by linarith))
            (mul_le_mul hcn hx (norm_nonneg _) (by positivity))
      _ = (‖c‖ + r) ^ (n + 1) - ‖c‖ ^ (n + 1) := by ring

/-- The ball power: center `c ^ n` and radius `(‖c‖ + r) ^ n - ‖c‖ ^ n`. -/
instance : Pow (Ball R) ℕ := ⟨fun B n ↦ ⟨B.center ^ n, (‖B.center‖₊ + B.radius) ^ n -
  ‖B.center‖₊ ^ n⟩⟩

/-- The center of a ball power. -/
@[simp] theorem center_pow (n : ℕ) : (B ^ n).center = B.center ^ n := rfl
/-- The radius of a ball power. -/
@[simp] theorem radius_pow (n : ℕ) :
    (B ^ n).radius = (‖B.center‖₊ + B.radius) ^ n - ‖B.center‖₊ ^ n := rfl

/-- The radius of a ball power, in `ℝ`. -/
theorem coe_radius_pow (n : ℕ) :
    ((B ^ n).radius : ℝ) = (‖B.center‖ + B.radius) ^ n - ‖B.center‖ ^ n := by
  rw [radius_pow, NNReal.coe_sub (pow_le_pow_left₀ (by positivity) le_self_add n)]
  simp

/-- **Inclusion property** of the ball power. -/
theorem pow_mem_pow (hx : x ∈ B) (n : ℕ) : x ^ n ∈ B ^ n := by
  rw [mem_iff] at *
  rw [center_pow, coe_radius_pow]
  exact norm_pow_sub_pow_le hx n

/-- `t ↦ (t + r) ^ n - t ^ n` is monotone on `[0, ∞)` for `r ≥ 0`. -/
private theorem add_pow_sub_pow_mono {s t r : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 ≤ r)
    (n : ℕ) : (s + r) ^ n - s ^ n ≤ (t + r) ^ n - t ^ n := by
  rw [← geom_sum₂_mul, ← geom_sum₂_mul, add_sub_cancel_left, add_sub_cancel_left]
  gcongr with i hi
  exact pow_nonneg (by linarith) _

/-- **Inclusion isotonicity** of the ball power. -/
theorem pow_mono (h : B ≤ B') (n : ℕ) : B ^ n ≤ B' ^ n := by
  rw [le_def] at *
  rw [center_pow, center_pow, coe_radius_pow, coe_radius_pow]
  set d := ‖B.center - B'.center‖
  set a := ‖B'.center‖
  have ha : 0 ≤ a := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hr := B.radius.2
  have hc : ‖B.center‖ ≤ a + d := norm_le_insert' _ _
  have h1 : ‖B.center ^ n - B'.center ^ n‖ ≤ (a + d) ^ n - a ^ n :=
    norm_pow_sub_pow_le le_rfl n
  have h2 := add_pow_sub_pow_mono (norm_nonneg B.center) hc B.radius.2 n
  have h3 : (a + (d + B.radius)) ^ n ≤ (a + B'.radius) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  calc ‖B.center ^ n - B'.center ^ n‖ + ((‖B.center‖ + B.radius) ^ n - ‖B.center‖ ^ n)
      ≤ ((a + d) ^ n - a ^ n) + ((a + d + B.radius) ^ n - (a + d) ^ n) := add_le_add h1 h2
    _ = (a + (d + B.radius)) ^ n - a ^ n := by ring
    _ ≤ (a + B'.radius) ^ n - a ^ n := by linarith

/-! ### Polynomials: Horner's scheme -/

/-- **Horner's scheme** in ball arithmetic: `horner X A n = A 0 + (A 1 + (⋯ + A n * X) ⋯ * X) * X`
evaluates the polynomial with ball coefficients `A 0, …, A n` at the ball `X`. The multiplication
by `X` is on the right, as in `∑ aᵢ xⁱ`. -/
def horner (X : Ball R) : (ℕ → Ball R) → ℕ → Ball R
  | A, 0 => A 0
  | A, n + 1 => A 0 + horner X (fun i ↦ A (i + 1)) n * X

/-- Horner's scheme for a constant. -/
@[simp] theorem horner_zero (X : Ball R) (A : ℕ → Ball R) : horner X A 0 = A 0 := rfl

/-- One step of Horner's scheme. -/
theorem horner_succ (X : Ball R) (A : ℕ → Ball R) (n : ℕ) :
    horner X A (n + 1) = A 0 + horner X (fun i ↦ A (i + 1)) n * X := rfl

/-- **Inclusion property** of Horner's scheme: if `aᵢ ∈ A i` for `i ≤ n` and `x ∈ X`, then
`∑_{i ≤ n} aᵢ xⁱ ∈ horner X A n`. -/
theorem sum_mem_horner {X : Ball R} (hx : x ∈ X) {a : ℕ → R} {A : ℕ → Ball R} {n : ℕ}
    (ha : ∀ i ≤ n, a i ∈ A i) : ∑ i ∈ Finset.range (n + 1), a i * x ^ i ∈ horner X A n := by
  induction n generalizing a A with
  | zero => simpa using ha 0 le_rfl
  | succ n ih =>
    have hsum : ∑ i ∈ Finset.range (n + 1 + 1), a i * x ^ i =
        a 0 + (∑ i ∈ Finset.range (n + 1), a (i + 1) * x ^ i) * x := by
      rw [Finset.sum_range_succ', Finset.sum_mul, add_comm]
      simp [pow_succ, mul_assoc]
    rw [hsum, horner_succ]
    exact add_mem_add (ha 0 (Nat.zero_le _))
      (mul_mem_mul (ih fun i hi ↦ ha (i + 1) (by omega)) hx)

/-- **Inclusion isotonicity** of Horner's scheme. -/
theorem horner_mono {X X' : Ball R} (hX : X ≤ X') {A A' : ℕ → Ball R} {n : ℕ}
    (hA : ∀ i ≤ n, A i ≤ A' i) : horner X A n ≤ horner X' A' n := by
  induction n generalizing A A' with
  | zero => exact hA 0 le_rfl
  | succ n ih =>
    exact add_mono (hA 0 (Nat.zero_le _)) (mul_mono (ih fun i hi ↦ hA (i + 1) (by omega)) hX)

/-- **Polynomial evaluation in balls**: `p.eval x` lies in the ball computed by Horner's scheme
from the exact coefficients of `p`, for every `x ∈ X`. -/
theorem eval_mem_horner (p : Polynomial R) {X : Ball R} (hx : x ∈ X) :
    p.eval x ∈ horner X (fun i ↦ point (p.coeff i)) p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem_horner hx fun i _ ↦ mem_point _

end Pow

/-! ### Inverse -/

section Inv

variable [NormedRing R] {B : Ball R} {x : R}

/-- The ball inverse: center `c⁻¹` (`Ring.inverse c`) and radius
`‖c⁻¹‖² r / (1 - ‖c⁻¹‖ r)`. It is an enclosure of the inverses if `c` is a unit and
`‖c⁻¹‖ r < 1` (`ConvexAnalysis.Ball.inverse_mem_inv`). If `‖c⁻¹‖ r ≥ 1`, the truncated subtraction
of `ℝ≥0` gives the denominator `0` and the radius `0`: then `B⁻¹` is the point `c⁻¹` and no
enclosure (the ball may contain `0`). -/
noncomputable instance : Inv (Ball R) := ⟨fun B ↦ ⟨Ring.inverse B.center,
  ‖Ring.inverse B.center‖₊ ^ 2 * B.radius / (1 - ‖Ring.inverse B.center‖₊ * B.radius)⟩⟩

/-- The center of a ball inverse. -/
@[simp] theorem center_inv : B⁻¹.center = Ring.inverse B.center := rfl

/-- The radius of a ball inverse, in `ℝ`, when `‖c⁻¹‖ r < 1`. -/
theorem coe_radius_inv (hB : ‖Ring.inverse B.center‖ * B.radius < 1) :
    (B⁻¹.radius : ℝ) =
      ‖Ring.inverse B.center‖ ^ 2 * B.radius / (1 - ‖Ring.inverse B.center‖ * B.radius) := by
  have h : ‖Ring.inverse B.center‖₊ * B.radius ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    simpa using hB.le
  change ((‖Ring.inverse B.center‖₊ ^ 2 * B.radius / (1 - ‖Ring.inverse B.center‖₊ * B.radius) :
    ℝ≥0) : ℝ) = _
  rw [NNReal.coe_div, NNReal.coe_sub h]
  simp

variable [HasSummableGeomSeries R]

/-- If the center `c` of `B` is a unit and `‖c⁻¹‖ r < 1`, every element of `B` is a unit. -/
theorem isUnit_of_mem (hc : IsUnit B.center) (hB : ‖Ring.inverse B.center‖ * B.radius < 1)
    (hx : x ∈ B) : IsUnit x := by
  obtain ⟨u, hu⟩ := hc
  rw [mem_iff] at hx
  have ht : ‖-(Ring.inverse B.center * (x - B.center))‖ < 1 := by
    rw [norm_neg]
    calc _ ≤ ‖Ring.inverse B.center‖ * ‖x - B.center‖ := norm_mul_le _ _
      _ ≤ ‖Ring.inverse B.center‖ * B.radius := by gcongr
      _ < 1 := hB
  have hx' : x = B.center * (1 - -(Ring.inverse B.center * (x - B.center))) := by
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, ← hu, Ring.mul_inverse_cancel _ u.isUnit,
      one_mul, add_sub_cancel]
  rw [hx']
  exact (hu ▸ u.isUnit).mul (Units.oneSub _ ht).isUnit

/-- **Inclusion property** of the ball inverse in a complete normed ring: if the center `c` is a
unit and `‖c⁻¹‖ r < 1`, then the inverse of every element of `B` lies in `B⁻¹`, the ball around
`c⁻¹` of radius `‖c⁻¹‖² r / (1 - ‖c⁻¹‖ r)`. The proof uses `x⁻¹ - c⁻¹ = x⁻¹ (c - x) c⁻¹`. -/
theorem inverse_mem_inv (hc : IsUnit B.center) (hB : ‖Ring.inverse B.center‖ * B.radius < 1)
    (hx : x ∈ B) : Ring.inverse x ∈ B⁻¹ := by
  have hxu := isUnit_of_mem hc hB hx
  rw [mem_iff] at *
  rw [center_inv, coe_radius_inv hB]
  set s := ‖Ring.inverse B.center‖
  set D := ‖Ring.inverse x - Ring.inverse B.center‖
  have hid : Ring.inverse x - Ring.inverse B.center =
      Ring.inverse x * (B.center - x) * Ring.inverse B.center := by
    rw [mul_sub, sub_mul, Ring.inverse_mul_cancel _ hxu, one_mul, mul_assoc,
      Ring.mul_inverse_cancel _ hc, mul_one]
  have h1 : D ≤ (s + D) * B.radius * s := by
    calc D = ‖Ring.inverse x * (B.center - x) * Ring.inverse B.center‖ := by rw [← hid]
      _ ≤ ‖Ring.inverse x‖ * ‖B.center - x‖ * s := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ (s + D) * B.radius * s := by
          gcongr
          · calc ‖Ring.inverse x‖ = ‖Ring.inverse B.center +
                  (Ring.inverse x - Ring.inverse B.center)‖ := by rw [add_sub_cancel]
              _ ≤ s + D := norm_add_le _ _
          · rwa [norm_sub_rev]
  have hpos : 0 < 1 - s * B.radius := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith

/-- **Inclusion isotonicity** of the ball inverse: if `B ≤ B'` and `B'` satisfies the hypotheses
of `ConvexAnalysis.Ball.inverse_mem_inv`, then so does `B`, and `B⁻¹ ≤ B'⁻¹`. With
`s = ‖c'⁻¹‖`, `d = ‖c - c'‖`, the proof bounds `‖c⁻¹ - c'⁻¹‖` by `s² d / (1 - s d)` and `‖c⁻¹‖` by
`s / (1 - s d)`, and uses `s² d / (1 - s d) + s² r / ((1 - s d) (1 - s d - s r)) =
s² (d + r) / (1 - s (d + r))`. -/
theorem inv_mono {B' : Ball R} (h : B ≤ B') (hc : IsUnit B'.center)
    (hB : ‖Ring.inverse B'.center‖ * B'.radius < 1) :
    IsUnit B.center ∧ ‖Ring.inverse B.center‖ * B.radius < 1 ∧ B⁻¹ ≤ B'⁻¹ := by
  rw [le_def] at h
  set s := ‖Ring.inverse B'.center‖ with hs_def
  set d := ‖B.center - B'.center‖ with hd_def
  set r : ℝ := ↑B.radius with hr_def
  set r' : ℝ := ↑B'.radius with hr'_def
  have hs : 0 ≤ s := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hr : 0 ≤ r := B.radius.2
  have hsd : s * d + s * r ≤ s * r' := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hs
  have hsr : 0 ≤ s * r := mul_nonneg hs hr
  -- the center of `B` lies in the ball `⟨c', d⟩`
  set B'' : Ball R := ⟨B'.center, ‖B.center - B'.center‖₊⟩
  have hB'' : ‖Ring.inverse B''.center‖ * B''.radius < 1 := by
    change s * d < 1
    linarith
  have hmem : B.center ∈ B'' := by
    rw [mem_iff]
    exact le_of_eq (by simp [B''])
  have hcu : IsUnit B.center := isUnit_of_mem (B := B'') hc hB'' hmem
  have hD := inverse_mem_inv (B := B'') hc hB'' hmem
  rw [mem_iff, center_inv, coe_radius_inv hB''] at hD
  change ‖Ring.inverse B.center - Ring.inverse B'.center‖ ≤ s ^ 2 * d / (1 - s * d) at hD
  set D := ‖Ring.inverse B.center - Ring.inverse B'.center‖
  set t := ‖Ring.inverse B.center‖
  have he : 0 < 1 - s * d := by linarith
  have hf : 0 < 1 - s * d - s * r := by linarith
  have ht : t ≤ s / (1 - s * d) := by
    have h1 : t ≤ s + D := by
      calc t = ‖Ring.inverse B'.center + (Ring.inverse B.center - Ring.inverse B'.center)‖ := by
            rw [add_sub_cancel]
        _ ≤ s + D := norm_add_le _ _
    have h2 : s + s ^ 2 * d / (1 - s * d) = s / (1 - s * d) := by
      field_simp
      ring
    linarith
  have ht0 : 0 ≤ t := norm_nonneg _
  have hTr : s / (1 - s * d) * r < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one he]
    linarith
  have htr : t * r < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht hr) hTr
  refine ⟨hcu, htr, ?_⟩
  rw [le_def, center_inv, center_inv, coe_radius_inv htr, coe_radius_inv hB]
  change D + t ^ 2 * r / (1 - t * r) ≤ s ^ 2 * r' / (1 - s * r')
  calc D + t ^ 2 * r / (1 - t * r)
      ≤ s ^ 2 * d / (1 - s * d) + (s / (1 - s * d)) ^ 2 * r / (1 - s / (1 - s * d) * r) := by
        refine add_le_add hD (div_le_div₀ (by positivity) ?_ (by linarith) ?_)
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 ht 2) hr
        · linarith [mul_le_mul_of_nonneg_right ht hr]
    _ = s ^ 2 * (d + r) / (1 - s * (d + r)) := by
        have hne : 1 - s * (d + r) ≠ 0 := by nlinarith
        rw [div_add_div _ _ he.ne' (by linarith), div_eq_div_iff (by positivity) hne]
        field_simp
        ring
    _ ≤ s ^ 2 * r' / (1 - s * r') := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h (sq_nonneg s)) ?_ ?_
        · linarith
        · nlinarith

/-- **Inclusion property** of the ball inverse in a normed division ring: if `c ≠ 0` and
`‖c⁻¹‖ r < 1`, then `x⁻¹ ∈ B⁻¹` for every `x ∈ B`, and `x ≠ 0`. -/
theorem inv_mem_inv {K : Type*} [NormedDivisionRing K] [HasSummableGeomSeries K] {B : Ball K}
    {x : K} (hc : B.center ≠ 0) (hB : ‖B.center⁻¹‖ * B.radius < 1) (hx : x ∈ B) :
    x ≠ 0 ∧ x⁻¹ ∈ B⁻¹ := by
  rw [← Ring.inverse_eq_inv'] at hB ⊢
  exact ⟨(isUnit_of_mem hc.isUnit hB hx).ne_zero, inverse_mem_inv hc.isUnit hB hx⟩

end Inv

/-! ### Balls and intervals in `ℝ` -/

section Real

/-- In `ℝ`, the ball `⟨c, r⟩` is the interval `[c - r, c + r]`. -/
theorem toSet_eq_Icc (B : Ball ℝ) :
    B.toSet = Icc (B.center - B.radius) (B.center + B.radius) :=
  Real.closedBall_eq_Icc

/-- In `ℝ`, `x ∈ B` iff `c - r ≤ x ≤ c + r`. -/
theorem mem_iff_mem_Icc {B : Ball ℝ} {x : ℝ} :
    x ∈ B ↔ x ∈ Icc (B.center - B.radius) (B.center + B.radius) := by
  rw [mem_iff_mem_toSet, toSet_eq_Icc]

/-- The ball `⟨(a + b) / 2, (b - a) / 2⟩` with the midpoint and the radius of `[a, b]`. -/
noncomputable def ofIcc (a b : ℝ) : Ball ℝ := ⟨(a + b) / 2, ((b - a) / 2).toNNReal⟩

/-- The ball of an interval `[a, b]` with `a ≤ b` is the interval. -/
theorem toSet_ofIcc {a b : ℝ} (hab : a ≤ b) : (ofIcc a b).toSet = Icc a b := by
  rw [toSet_eq_Icc, ofIcc, Real.coe_toNNReal _ (by linarith)]
  congr 1 <;> ring

/-- The interval `[c - r, c + r]` of a ball `⟨c, r⟩` in `ℝ`. -/
noncomputable def toInterval (B : Ball ℝ) : NonemptyInterval ℝ :=
  ⟨(B.center - B.radius, B.center + B.radius), by
    dsimp only
    linarith [NNReal.coe_nonneg B.radius]⟩

/-- The ball `⟨(a + b) / 2, (b - a) / 2⟩` of an interval `[a, b]`. -/
noncomputable def ofInterval (X : NonemptyInterval ℝ) : Ball ℝ := ofIcc X.fst X.snd

/-- The interval of a ball has the points of the ball. -/
theorem coe_toInterval (B : Ball ℝ) : (B.toInterval : Set ℝ) = B.toSet :=
  (toSet_eq_Icc B).symm

/-- The ball of an interval has the points of the interval. -/
theorem toSet_ofInterval (X : NonemptyInterval ℝ) : (ofInterval X).toSet = X :=
  toSet_ofIcc X.fst_le_snd

/-- Turning an interval into a ball and back gives the interval. -/
@[simp] theorem toInterval_ofInterval (X : NonemptyInterval ℝ) : (ofInterval X).toInterval = X :=
  SetLike.coe_injective (by rw [coe_toInterval, toSet_ofInterval])

/-- Turning a ball into an interval and back gives the ball. -/
@[simp] theorem ofInterval_toInterval (B : Ball ℝ) : ofInterval B.toInterval = B := by
  ext
  · simp only [ofInterval, ofIcc, toInterval]
    ring
  · simp only [ofInterval, ofIcc, toInterval, add_sub_sub_cancel, ← two_mul,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.toNNReal_coe]

/-- **Balls and intervals in `ℝ` are the same**: `ConvexAnalysis.Ball.toInterval` is an order
isomorphism from balls with van der Hoeven's order onto intervals ordered by inclusion. -/
noncomputable def orderIsoInterval : Ball ℝ ≃o NonemptyInterval ℝ where
  toFun := toInterval
  invFun := ofInterval
  left_inv := ofInterval_toInterval
  right_inv := toInterval_ofInterval
  map_rel_iff' {B B'} := by
    rw [Equiv.coe_fn_mk, ← NonemptyInterval.coe_subset_coe, coe_toInterval, coe_toInterval,
      le_iff_toSet_subset]

/-- The length of the interval of a ball is twice the radius. -/
theorem length_toInterval (B : Ball ℝ) : B.toInterval.length = 2 * B.radius := by
  simp only [NonemptyInterval.length, toInterval]
  ring

/-- Ball addition in `ℝ` is interval addition. -/
theorem toInterval_add (B₁ B₂ : Ball ℝ) : (B₁ + B₂).toInterval = B₁.toInterval + B₂.toInterval :=
  NonemptyInterval.ext (Prod.ext (by simp [toInterval]; ring) (by simp [toInterval]; ring))

/-- Ball negation in `ℝ` is interval negation. -/
theorem toInterval_neg (B : Ball ℝ) : (-B).toInterval = -B.toInterval :=
  NonemptyInterval.ext (Prod.ext (by simp [toInterval]; ring) (by simp [toInterval]; ring))

/-- **Rump's overestimation bound**: in `ℝ`, if `[l, u]` contains every product `x y` with
`x ∈ B₁` and `y ∈ B₂`, then the radius of the ball product `B₁ * B₂` is at most `3 / 2` times the
radius `(u - l) / 2` of `[l, u]` [Rump, *Fast and parallel interval arithmetic*][Rump1999]. For the
interval product, the smallest such interval, this bounds the overestimation of midpoint–radius
multiplication; ball products contain the interval product by `mul_mem_mul`. -/
theorem radius_mul_le_of_forall_mul_mem_Icc (B₁ B₂ : Ball ℝ) {l u : ℝ}
    (h : ∀ x ∈ B₁, ∀ y ∈ B₂, x * y ∈ Icc l u) : ((B₁ * B₂).radius : ℝ) ≤ 3 / 4 * (u - l) := by
  rw [coe_radius_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  set a := B₁.center
  set b := B₂.center
  set α : ℝ := ↑B₁.radius
  set β : ℝ := ↑B₂.radius
  have hα : 0 ≤ α := B₁.radius.2
  have hβ : 0 ≤ β := B₂.radius.2
  -- signs `σ, τ ∈ {1, -1}` with `a = σ |a|` and `b = τ |b|`
  obtain ⟨σ, hσ, haσ⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ a = σ * |a| := by
    rcases le_total 0 a with ha | ha
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg ha, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos ha]; ring⟩
  obtain ⟨τ, hτ, hbτ⟩ : ∃ τ : ℝ, τ * τ = 1 ∧ b = τ * |b| := by
    rcases le_total 0 b with hb | hb
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg hb, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos hb]; ring⟩
  have hσa : |σ| = 1 := by
    have : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  have hτa : |τ| = 1 := by
    have : |τ| * |τ| = 1 := by rw [← abs_mul, hτ, abs_one]
    nlinarith [abs_nonneg τ]
  set A := |a|
  set Bb := |b|
  have hA : 0 ≤ A := abs_nonneg a
  have hB : 0 ≤ Bb := abs_nonneg b
  -- the endpoints `σ (A ± α) ∈ B₁` and `τ (Bb ± β) ∈ B₂`
  have hx : ∀ s : ℝ, |s| ≤ 1 → σ * (A + s * α) ∈ B₁ := fun s hs ↦ by
    rw [mem_iff, Real.norm_eq_abs, show σ * (A + s * α) - a = σ * s * α by rw [haσ]; ring,
      abs_mul, abs_mul, hσa, one_mul, abs_of_nonneg hα]
    exact mul_le_of_le_one_left hα hs
  have hy : ∀ s : ℝ, |s| ≤ 1 → τ * (Bb + s * β) ∈ B₂ := fun s hs ↦ by
    rw [mem_iff, Real.norm_eq_abs, show τ * (Bb + s * β) - b = τ * s * β by rw [hbτ]; ring,
      abs_mul, abs_mul, hτa, one_mul, abs_of_nonneg hβ]
    exact mul_le_of_le_one_left hβ hs
  -- differences of two products are at most `u - l`
  have hdiff : ∀ s₁ s₂ t₁ t₂ : ℝ, |s₁| ≤ 1 → |s₂| ≤ 1 → |t₁| ≤ 1 → |t₂| ≤ 1 →
      (A + s₁ * α) * (Bb + t₁ * β) - (A + s₂ * α) * (Bb + t₂ * β) ≤ u - l := by
    intro s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂
    have h₁ := h _ (hx s₁ hs₁) _ (hy t₁ ht₁)
    have h₂ := h _ (hx s₂ hs₂) _ (hy t₂ ht₂)
    have hst : σ * (A + s₁ * α) * (τ * (Bb + t₁ * β)) - σ * (A + s₂ * α) * (τ * (Bb + t₂ * β)) =
        σ * τ * ((A + s₁ * α) * (Bb + t₁ * β) - (A + s₂ * α) * (Bb + t₂ * β)) := by ring
    have habs : |σ * (A + s₁ * α) * (τ * (Bb + t₁ * β)) -
        σ * (A + s₂ * α) * (τ * (Bb + t₂ * β))| ≤ u - l := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    rw [hst, abs_mul, abs_mul, hσa, hτa, one_mul, one_mul] at habs
    exact (le_abs_self _).trans habs
  have one : |(1 : ℝ)| ≤ 1 := by norm_num
  have mone : |(-1 : ℝ)| ≤ 1 := by norm_num
  have h14 := hdiff 1 (-1) 1 (-1) one mone one mone
  have h12 := hdiff 1 1 1 (-1) one one one mone
  have h13 := hdiff 1 (-1) 1 1 one mone one one
  rcases le_total α A with h1 | h1 <;> rcases le_total β Bb with h2 | h2 <;>
    rcases le_total (α * Bb) (A * β) with h3 | h3 <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hβ, mul_nonneg (sub_nonneg.2 h2) hα,
      mul_nonneg hα hβ, mul_nonneg hA hβ, mul_nonneg hα hB]

end Real

/-! ### The `inclusion` tactic's interface -/

section Inclusion

variable [SeminormedAddCommGroup R]

/-- Any of two enclosures of `x` is an enclosure of `x`; the one with the smaller radius is
kept. This is the `Refine` operation of Mathlib's `inclusion` tactic. -/
noncomputable instance : Inclusion.Refine (Ball R) R where
  refine B₁ B₂ := if B₁.radius ≤ B₂.radius then B₁ else B₂
  mem_refine h₁ h₂ := by
    split_ifs
    · exact h₁
    · exact h₂

/-- The ball around the center of `B₁` that contains `B₁` and `B₂`, the `Coarsen` operation of
Mathlib's `inclusion` tactic. -/
noncomputable instance : Inclusion.Coarsen (Ball R) R where
  coarsen B₁ B₂ := ⟨B₁.center, max B₁.radius (‖B₂.center - B₁.center‖₊ + B₂.radius)⟩
  mem_coarsen_left hx := mem_of_le hx (le_of_center_eq rfl (le_max_left _ _))
  mem_coarsen_right {x B₁ B₂} hx := mem_of_le hx (by
    rw [le_def]
    dsimp only
    rw [NNReal.coe_max]
    exact le_max_of_le_right (by simp))

end Inclusion

end Ball

end ConvexAnalysis
