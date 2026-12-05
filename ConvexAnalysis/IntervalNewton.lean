/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Box
public import ConvexAnalysis.Brouwer
public import ConvexAnalysis.KakutaniFanGlicksberg
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Interval Newton methods and the Krawczyk test

Interval methods of global optimization prove that a box `X = Icc a b` in `ι → ℝ` contains exactly
one zero of a continuous map `f : (ι → ℝ) → ι → ℝ`, or none. They work with a set `𝒜` of matrices
that encloses the slopes of `f` on `X`: for all `x, y ∈ X`, some `A ∈ 𝒜` satisfies
`f x - f y = A *ᵥ (x - y)`. In practice `𝒜` is an interval matrix, computed by interval arithmetic
from bounds on the Jacobian of `f` over `X`. This file proves, for the exact ranges of the
operators, the inclusion and exclusion properties of the Krawczyk operator of
[Krawczyk][Krawczyk1969] and of the interval Newton operator of [Moore][Moore1966], the Krawczyk
existence test of [Moore][Moore1977], the strict Krawczyk test (existence and uniqueness), and the
interval Newton existence and uniqueness tests, in the forms of
[Neumaier, Theorems 5.1.7, 5.1.8 and 5.4.2][Neumaier1990] and
[Moore–Kearfott–Cloud, Theorems 8.1–8.4][MooreKearfottCloud2009]. Krawczyk's paper has the
operator, the inclusion of zeros, a convergence criterion and a one-dimensional exclusion test, but
no existence test. A test computed with an interval enclosure of an operator (a superset) follows
by transitivity of `⊆`.

## Main definitions

* `ConvexAnalysis.matrixIcc A₁ A₂`: the interval matrix of all `A` with `A₁ ≤ A ≤ A₂` entrywise.
* `ConvexAnalysis.IsSlopeEnclosure 𝒜 f s`: `𝒜` encloses the slopes of `f` on `s`, between all
  pairs of points; Neumaier's *Lipschitz set* [Neumaier, Section 5.1][Neumaier1990], (6) there,
  without his requirement that `𝒜` be closed, convex and bounded.
* `ConvexAnalysis.IsSlopeEnclosureAt 𝒜 f x₀ s`: `𝒜` encloses the slopes of `f` at `x₀` on `s`,
  between `x₀` and the points of `s`; Neumaier's *slope set* at `x₀`
  [Neumaier, Section 5.4][Neumaier1990], (3) there, again without closedness, convexity and
  boundedness.
* `ConvexAnalysis.krawczyk f 𝒜 Y x₀ s`: the range of the **Krawczyk operator**,
  `{x₀ - Y *ᵥ f x₀ + (1 - Y * A) *ᵥ (x - x₀) | A ∈ 𝒜, x ∈ s}`; the operator (25) of
  [Krawczyk, Section 10][Krawczyk1969], (13) of [Neumaier, Section 5.1][Neumaier1990] and (8.13)
  of [Moore–Kearfott–Cloud][MooreKearfottCloud2009], as an exact range.
* `ConvexAnalysis.intervalNewton f 𝒜 x₀`: the **interval Newton operator**, the solution set
  `{x₀ - v | A *ᵥ v = f x₀ for some A ∈ 𝒜}`. Neumaier's Newton operator
  `N(x̃, x) = x̃ - A^H F(x̃)` [Neumaier, Section 5.1][Neumaier1990], (11) there, uses the hull of
  this set, which contains it, so the tests with the exact set are stronger.

## Main statements

* `ConvexAnalysis.isSlopeEnclosure_matrixIcc_of_hasFDerivWithinAt`: entrywise bounds on the
  Jacobian over a convex set give a slope enclosure by an interval matrix (the mean value
  theorem in each row; [Neumaier, Corollary 5.1.5][Neumaier1990] for continuously differentiable
  `f`); `ConvexAnalysis.isSlopeEnclosure_of_hasFDerivWithinAt`: so does any compact convex set of
  matrices containing the Jacobians (separation and the mean value theorem;
  [Neumaier, Proposition 5.1.4][Neumaier1990] for the closed convex hull of the Jacobians of a
  continuously differentiable `f`).
* `ConvexAnalysis.IsSlopeEnclosure.continuousOn`: a map with a compact slope enclosure is
  continuous.
* `ConvexAnalysis.exists_isFixedPt_of_krawczyk_subset`,
  `ConvexAnalysis.exists_eq_zero_of_krawczyk_subset`: the **Krawczyk existence test**
  [Moore][Moore1977], [Moore–Kearfott–Cloud, Theorem 8.2][MooreKearfottCloud2009]. If `K ⊆ X`,
  then `x ↦ x - Y *ᵥ f x` has a fixed point in `X`, and `f` has a zero in `X` if `Y` is
  invertible.
* `ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_subset_interior`: the **strict Krawczyk
  test** [Neumaier, Theorem 5.1.8 (iii)][Neumaier1990],
  [Moore–Kearfott–Cloud, Theorem 8.3][MooreKearfottCloud2009]. If `K ⊆ interior X`, then `f` has
  exactly one zero in `X`, and `Y` and every `A ∈ 𝒜` are invertible
  (`ConvexAnalysis.isUnit_of_krawczyk_subset_interior`,
  `ConvexAnalysis.isUnit_of_mem_of_krawczyk_subset_interior`; compare
  [Neumaier, Proposition 5.1.10][Neumaier1990]).
* `ConvexAnalysis.mem_intervalNewton_of_eq_zero`, `ConvexAnalysis.mem_krawczyk_of_eq_zero`: every
  zero of `f` in `X` lies in `N(X)` and in `K(X)`; hence the **exclusion tests**
  `ConvexAnalysis.ne_zero_of_intervalNewton_inter_eq_empty` and
  `ConvexAnalysis.ne_zero_of_krawczyk_inter_eq_empty`
  ([Neumaier, Theorems 5.1.7 (i), (ii) and 5.1.8 (i), (ii)][Neumaier1990]), and the
  **interval Newton iteration** `X (k + 1) ⊇ N(X k) ∩ X k` keeps every zero
  (`ConvexAnalysis.mem_of_intervalNewton_inter_subset`).
* `ConvexAnalysis.existsUnique_eq_zero_of_intervalNewton_subset`: the **interval Newton existence
  test** [Neumaier, Theorems 5.1.7 (iii) and 5.4.2 (iii)][Neumaier1990]. If `𝒜` is compact,
  convex and consists of invertible matrices, and `N(X) ⊆ X`, then `f` has exactly one zero in
  `X`.
* `ConvexAnalysis.intervalNewton_diam_succ_le`, `ConvexAnalysis.intervalNewton_diam_le_pow`,
  `ConvexAnalysis.intervalNewton_tendsto_diam`: **quadratic convergence** of the idealized interval
  Newton iteration, with `X (k + 1)` the exact set `N(X k) ∩ X k` or its interval hull. If the
  inverses of the members of `𝒜 k` are bounded by `β` and the members of `𝒜 k` differ by at most
  `L · diam (X k)` (for example, `L = 2 L'` if they lie within `L' · diam (X k)` of `f'(x*)`, for
  a Lipschitz Jacobian), then `diam (X (k + 1)) ≤ 2 β L diam (X k) ^ 2`, hence
  `diam (X k) ≤ q ^ (2 ^ k - 1) diam (X 0)` with `q = 2 β L diam (X 0)`, and the diameters tend
  to `0` once `q < 1`. Neumaier's quadratic convergence results,
  [Neumaier, Theorems 5.2.14 and 5.2.15][Neumaier1990], are for related iterations (a Newton step
  at a point, and the Krawczyk iteration with a varying Lipschitz matrix).
* `ConvexAnalysis.diam_Icc_sInf_sSup` (in `ConvexAnalysis.Box`): the interval hull
  `Icc (sInf s) (sSup s)` of a bounded set `s` (the smallest box containing it) has the diameter of
  `s`, in the sup norm.
* `ConvexAnalysis.not_isLocalMin_of_intervalNewton_inter_eq_empty`,
  `ConvexAnalysis.exists_eq_zero_and_isLocalMin_eq_of_krawczyk_subset_interior`: global
  optimization. Applied to the gradient `g` of `φ`, the exclusion test discards boxes without a
  local minimizer of `φ`, and the strict Krawczyk test proves that a box contains exactly one
  stationary point, which is then the only candidate for a local minimizer in the box.

## Implementation notes

The interval matrix is any set `𝒜 : Set (Matrix ι ι ℝ)`, and the operators are the exact sets,
not their interval hulls. This is the most general form of the tests: in practice `K(X)` and
`N(X)` are replaced by interval enclosures, which are supersets. Mathlib's `NonemptyInterval`
would fix boxes as the only shape; `Matrix` has no entrywise order in Mathlib, so interval
matrices are `ConvexAnalysis.matrixIcc`. The base point is written `x₀` (`x̃` in the literature,
usually the midpoint of `X`, the best choice for the Krawczyk operator by
[Neumaier, Theorem 5.1.9][Neumaier1990]); it need not be the midpoint, and for the existence tests
not even in `X`, since only the slopes at `x₀` are used. Neumaier assumes `x̃ ∈ interior X` for
the uniqueness tests; here `x₀ ∈ X` suffices.

* Krawczyk: for `x ∈ X` and a slope `A` at `x₀`,
  `x - Y *ᵥ f x = x₀ - Y *ᵥ f x₀ + (1 - Y * A) *ᵥ (x - x₀) ∈ K`, so `K ⊆ X` makes
  `x ↦ x - Y *ᵥ f x` a self-map of `X`, and Brouwer's theorem for boxes
  (`ConvexAnalysis.exists_isFixedPt_Icc`) applies. If `K ⊆ interior X`, comparing two points of
  `K` with the same `A` gives `|((1 - Y * A) *ᵥ u) i| < w i` for all `u` with `|u j| ≤ w j`, where
  `w = b - a`; then `(1 - Y * A) *ᵥ v = v` forces `v = 0` (look at a coordinate where
  `|v j| / w j` is largest), so `Y * A` is invertible.
* Interval Newton: Kakutani's fixed point theorem
  (`ConvexAnalysis.exists_mem_self_of_isClosed_graph_of_locallyConvexSpace`) applies to the
  correspondence `(x, A) ↦ {x₀ - A⁻¹ *ᵥ f x₀} × {B ∈ 𝒜 | f x - f x₀ = B *ᵥ (x - x₀)}` on
  `X × 𝒜`; at a fixed point `(x, A)`, `f x = f x₀ + A *ᵥ (x - x₀) = 0`. The values are convex
  because `𝒜` is. Neumaier's Lipschitz and slope sets are convex by definition.
  Convexity cannot be dropped when only the slopes at `x₀` are enclosed: in
  dimension one, `f x = c + |x|` with `0 < c < 1` has the slopes `±1` at `x₀ = 0`, so
  `𝒜 = {-1, 1}` is a compact set of invertible matrices enclosing them, and
  `N = {-c, c} ⊆ [-1, 1]`, but `f` has no zero.
* The tests and the convergence theorem use only the slopes at the base point
  (`ConvexAnalysis.IsSlopeEnclosureAt`); the uniqueness statements need the slopes between all
  pairs of points (`ConvexAnalysis.IsSlopeEnclosure`), which give the former at every point
  (`ConvexAnalysis.IsSlopeEnclosure.isSlopeEnclosureAt`).
* Convergence: for `z ∈ N(X)` and a zero `x*`, `A *ᵥ (z - x*) = (A - B) *ᵥ (x₀ - x*)` with
  `A, B ∈ 𝒜` (`ConvexAnalysis.norm_sub_le_of_mem_intervalNewton`). The next box is abstracted
  as any `X (k + 1)` that contains `N(X k) ∩ X k` and has at most its diameter; the interval
  hull of `N(X k) ∩ X k` has both properties for the sup norm of `ι → ℝ`
  (`Bornology.IsBounded.subset_Icc_sInf_sSup`, `ConvexAnalysis.diam_Icc_sInf_sSup`), in which
  `diam (Icc a b) = ‖b - a‖` is the width of the box (`ConvexAnalysis.diam_Icc_eq_norm_sub`).
  The theorem covers this idealized method; boxes computed by interval arithmetic that
  overestimate `N(X k)` do not satisfy the diameter hypothesis.
* Gradients: `g x i` is the `i`-th partial derivative of `φ` at `x`, as a derivative of
  `t ↦ φ (Function.update x i t)`; at a local minimizer all of them vanish.

Mathlib has no Krawczyk operator, interval Newton method or interval matrices. Its `inclusion`
tactic (`Mathlib/Tactic/Inclusion`) is an interval arithmetic engine for proving numerical
bounds, unrelated to these tests. No Mathlib pull request mentions Krawczyk or interval Newton
methods (searched on 2026-11-30).

## References

* [R. E. Moore, *Interval Analysis*][Moore1966], Prentice-Hall, 1966.
* [R. Krawczyk, *Newton-Algorithmen zur Bestimmung von Nullstellen mit
  Fehlerschranken*][Krawczyk1969], Computing 4 (1969), 187–201.
* [R. E. Moore, *A test for existence of solutions to nonlinear systems*][Moore1977], SIAM J. Numer.
  Anal. 14 (1977), 611–615.
* [A. Neumaier, *Interval Methods for Systems of Equations*][Neumaier1990], Cambridge University
  Press, 1990, Chapter 5. Neumaier credits Theorem 5.1.7 (i), (ii) to Moore (1966), 5.1.7 (iii) to
  Nickel (1971), 5.1.8 (i), (ii) to Krawczyk (1969) and 5.1.8 (iii) to Kahan (1968) and Moore
  (1977).
* [R. E. Moore, R. B. Kearfott, M. J. Cloud, *Introduction to Interval
  Analysis*][MooreKearfottCloud2009], SIAM, 2009, Chapter 8.
* [E. Hansen, G. W. Walster, *Global Optimization Using Interval Analysis*][HansenWalster2004], 2nd
  ed., Marcel Dekker, 2004.
* [S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*][Rump2010],
  Acta Numerica 19 (2010), 287–449.

## Tags

interval Newton method, Krawczyk operator, interval analysis, verified computation, existence
test, exclusion test, global optimization
-/

public section

open Set Function Filter Topology Matrix

namespace ConvexAnalysis

/-! ### Interval matrices -/

section MatrixIcc

variable {m n : Type*}

/-- The **interval matrix** `[A₁, A₂]`: the matrices `A` with `A₁ i j ≤ A i j ≤ A₂ i j` for all
entries. `Matrix` has no entrywise order in Mathlib, so this is not `Set.Icc A₁ A₂`. -/
def matrixIcc (A₁ A₂ : Matrix m n ℝ) : Set (Matrix m n ℝ) :=
  {A | ∀ i j, A i j ∈ Icc (A₁ i j) (A₂ i j)}

/-- Membership in the interval matrix `[A₁, A₂]`. -/
theorem mem_matrixIcc {A₁ A₂ A : Matrix m n ℝ} :
    A ∈ matrixIcc A₁ A₂ ↔ ∀ i j, A i j ∈ Icc (A₁ i j) (A₂ i j) :=
  Iff.rfl

/-- Interval matrices are convex. -/
theorem convex_matrixIcc (A₁ A₂ : Matrix m n ℝ) : Convex ℝ (matrixIcc A₁ A₂) := by
  intro A hA B hB θ η hθ hη hθη i j
  simpa using convex_Icc (A₁ i j) (A₂ i j) (hA i j) (hB i j) hθ hη hθη

/-- Interval matrices are compact (Tychonoff; `m` and `n` need not be finite). -/
theorem isCompact_matrixIcc (A₁ A₂ : Matrix m n ℝ) :
    IsCompact (matrixIcc A₁ A₂) := by
  have : matrixIcc A₁ A₂ = Set.pi univ fun i ↦ Set.pi univ fun j ↦ Icc (A₁ i j) (A₂ i j) := by
    ext A
    exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i (mem_univ i) j (mem_univ j)⟩
  rw [this]
  exact isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ isCompact_Icc

end MatrixIcc

/-! ### Slope enclosures -/

section Slope

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ι → ℝ} {𝒜 ℬ : Set (Matrix ι ι ℝ)}
  {s t : Set (ι → ℝ)}

/-- A set `𝒜` of matrices **encloses the slopes** of `f` on `s` if for all `x, y ∈ s` some
`A ∈ 𝒜` satisfies `f x - f y = A *ᵥ (x - y)`. This is (6) of [Neumaier, Section 5.1][Neumaier1990],
where such an `𝒜` is called a *Lipschitz set* if it is also closed, convex and bounded. For
differentiable `f` on a convex set, an interval matrix containing the Jacobians is one
(`ConvexAnalysis.isSlopeEnclosure_matrixIcc_of_hasFDerivWithinAt`). -/
def IsSlopeEnclosure (𝒜 : Set (Matrix ι ι ℝ)) (f : (ι → ℝ) → ι → ℝ) (s : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∃ A ∈ 𝒜, f x - f y = A *ᵥ (x - y)

/-- An enclosure of the slopes stays one for a larger set of matrices and a smaller set. -/
theorem IsSlopeEnclosure.mono (h : IsSlopeEnclosure 𝒜 f s) (h𝒜 : 𝒜 ⊆ ℬ) (hts : t ⊆ s) :
    IsSlopeEnclosure ℬ f t := fun x hx y hy ↦
  let ⟨A, hA, hxy⟩ := h x (hts hx) y (hts hy)
  ⟨A, h𝒜 hA, hxy⟩

/-- A set `𝒜` of matrices **encloses the slopes of `f` at `x₀`** on `s` if for every `x ∈ s` some
`A ∈ 𝒜` satisfies `f x - f x₀ = A *ᵥ (x - x₀)`. This is all that the exclusion tests, the
Krawczyk and interval Newton existence tests and the convergence of the interval Newton method
use; uniqueness needs the slopes between all pairs of points (`ConvexAnalysis.IsSlopeEnclosure`).
The point `x₀` need not lie in `s`. A closed, convex and bounded such `𝒜` is a *slope set* at `x₀`
in the sense of (3) in [Neumaier, Section 5.4][Neumaier1990]. -/
def IsSlopeEnclosureAt (𝒜 : Set (Matrix ι ι ℝ)) (f : (ι → ℝ) → ι → ℝ) (x₀ : ι → ℝ)
    (s : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ s, ∃ A ∈ 𝒜, f x - f x₀ = A *ᵥ (x - x₀)

/-- Unfolding `ConvexAnalysis.IsSlopeEnclosureAt`. -/
theorem isSlopeEnclosureAt_iff {x₀ : ι → ℝ} :
    IsSlopeEnclosureAt 𝒜 f x₀ s ↔ ∀ x ∈ s, ∃ A ∈ 𝒜, f x - f x₀ = A *ᵥ (x - x₀) :=
  Iff.rfl

/-- An enclosure of the slopes at `x₀` stays one for a larger set of matrices and a smaller
set. -/
theorem IsSlopeEnclosureAt.mono {x₀ : ι → ℝ} (h : IsSlopeEnclosureAt 𝒜 f x₀ s) (h𝒜 : 𝒜 ⊆ ℬ)
    (hts : t ⊆ s) : IsSlopeEnclosureAt ℬ f x₀ t := fun x hx ↦
  let ⟨A, hA, hx'⟩ := h x (hts hx)
  ⟨A, h𝒜 hA, hx'⟩

/-- An enclosure of the slopes on `s` encloses the slopes at every `x₀ ∈ s`. -/
theorem IsSlopeEnclosure.isSlopeEnclosureAt {x₀ : ι → ℝ} (h : IsSlopeEnclosure 𝒜 f s)
    (hx₀ : x₀ ∈ s) : IsSlopeEnclosureAt 𝒜 f x₀ s := fun x hx ↦ h x hx x₀ hx₀

/-- `𝒜` encloses the slopes of `f` on `s` iff it encloses the slopes at every point of `s`. -/
theorem isSlopeEnclosure_iff_forall_isSlopeEnclosureAt :
    IsSlopeEnclosure 𝒜 f s ↔ ∀ x₀ ∈ s, IsSlopeEnclosureAt 𝒜 f x₀ s :=
  ⟨fun h _ hx₀ ↦ h.isSlopeEnclosureAt hx₀, fun h x hx y hy ↦ h y hy x hx⟩

/-- The slope at `x₀` in the reverse direction: `f x₀ - f x = A *ᵥ (x₀ - x)`. -/
theorem IsSlopeEnclosureAt.exists_sub_eq {x₀ x : ι → ℝ} (h : IsSlopeEnclosureAt 𝒜 f x₀ s)
    (hx : x ∈ s) : ∃ A ∈ 𝒜, f x₀ - f x = A *ᵥ (x₀ - x) := by
  obtain ⟨A, hA, hx'⟩ := h x hx
  refine ⟨A, hA, ?_⟩
  rw [← neg_sub x x₀, mulVec_neg, ← hx', neg_sub]

/-- If `𝒜` encloses the slopes of `f` on `s` and consists of invertible matrices, then `f` is
injective on `s`; in particular `f` has at most one zero in `s`. -/
theorem IsSlopeEnclosure.injOn [DecidableEq ι] (h : IsSlopeEnclosure 𝒜 f s)
    (hunit : ∀ A ∈ 𝒜, IsUnit A) : InjOn f s := by
  intro x hx y hy hxy
  obtain ⟨A, hA, h⟩ := h x hx y hy
  rw [hxy, sub_self, eq_comm, ← mulVec_zero A] at h
  exact sub_eq_zero.1 (mulVec_injective_iff_isUnit.2 (hunit A hA) h)

/-- **A map with a compact slope enclosure is continuous**: if a compact set `𝒜` of matrices (for
example an interval matrix) encloses the slopes of `f` on `s`, then `f` is continuous on `s`, since
`f y - f x = A *ᵥ (y - x)` with `A` in a bounded set. -/
theorem IsSlopeEnclosure.continuousOn (h : IsSlopeEnclosure 𝒜 f s) (h𝒜 : IsCompact 𝒜) :
    ContinuousOn f s := by
  intro x hx
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  intro U hU
  have hv : ∀ᶠ v in 𝓝 (0 : ι → ℝ), ∀ A ∈ 𝒜, A *ᵥ v ∈ U :=
    h𝒜.eventually_forall_of_forall_eventually fun A _ ↦ by
      have hc : ContinuousAt (fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ p.2 *ᵥ p.1) (0, A) :=
        (Continuous.matrix_mulVec continuous_snd continuous_fst).continuousAt
      exact hc.preimage_mem_nhds (by simpa using hU)
  have hlim : Tendsto (fun y ↦ y - x) (𝓝[s] x) (𝓝 0) := by
    have h0 : Tendsto (fun y ↦ y - x) (𝓝 x) (𝓝 (x - x)) :=
      (continuous_id.sub continuous_const).tendsto x
    rw [sub_self] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  rw [Filter.mem_map]
  filter_upwards [hlim.eventually hv, self_mem_nhdsWithin] with y hy hys
  obtain ⟨A, hA, hxy⟩ := h y hys x hx
  rw [mem_preimage, hxy]
  exact hy A hA

/-- **Slope enclosure from Jacobian bounds**: if `f` has the derivative `f' x` within a convex
set `s` at every `x ∈ s`, and the Jacobian matrices of `f' x` lie in the interval matrix
`[A₁, A₂]` for all `x ∈ s`, then `[A₁, A₂]` encloses the slopes of `f` on `s`. The mean value
theorem is applied to each component of `f` separately, so each row of the slope matrix is a row
of the Jacobian at a different point of the segment; this is why interval matrices, which allow
rows from different matrices, are the natural enclosures. [Neumaier, Corollary 5.1.5][Neumaier1990]
states this for continuously differentiable `f`; here `f` need only have a derivative within
`s`. -/
theorem isSlopeEnclosure_matrixIcc_of_hasFDerivWithinAt [DecidableEq ι]
    {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) {A₁ A₂ : Matrix ι ι ℝ}
    (hA : ∀ x ∈ s, LinearMap.toMatrix' (f' x : (ι → ℝ) →ₗ[ℝ] ι → ℝ) ∈ matrixIcc A₁ A₂) :
    IsSlopeEnclosure (matrixIcc A₁ A₂) f s := by
  intro x hx y hy
  set γ : ℝ → ι → ℝ := fun t ↦ y + t • (x - y)
  have hγs : MapsTo γ (Icc 0 1) s := fun t ht ↦ hs.add_smul_sub_mem hy hx ht
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f (γ t)) (f' (γ t) (x - y)) (Icc 0 1) t := by
    intro t ht
    have : HasDerivAt γ (x - y) t := by
      have h := ((hasDerivAt_id t).smul_const (x - y)).const_add y
      rw [one_smul] at h
      exact h
    exact (hf (γ t) (hγs ht)).comp_hasDerivWithinAt t this.hasDerivWithinAt hγs
  -- the mean value theorem in each row
  have hrow : ∀ i, ∃ c ∈ Ioo (0 : ℝ) 1, f' (γ c) (x - y) i = f x i - f y i := by
    intro i
    have hγi : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ f (γ t) i) (f' (γ t) (x - y) i) (Icc 0 1) t :=
      fun t ht ↦ hasDerivWithinAt_pi.1 (hγ t ht) i
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun t ↦ f (γ t) i)
      (fun t ↦ f' (γ t) (x - y) i) zero_lt_one (fun t ht ↦ (hγi t ht).continuousWithinAt)
      fun t ht ↦ (hγi t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    refine ⟨c, hc, ?_⟩
    rw [hc']
    simp [γ]
  choose c hc hc' using hrow
  refine ⟨Matrix.of fun i j ↦ LinearMap.toMatrix' (f' (γ (c i)) : (ι → ℝ) →ₗ[ℝ] ι → ℝ) i j,
    fun i j ↦ hA _ (hγs (Ioo_subset_Icc_self (hc i))) i j, funext fun i ↦ ?_⟩
  have h := congrFun (LinearMap.toMatrix'_mulVec (f' (γ (c i)) : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (x - y)) i
  rw [ContinuousLinearMap.coe_coe, hc' i] at h
  rw [Pi.sub_apply, ← h]
  rfl

/-- **Slope enclosure from a compact convex set of Jacobians**: if `f` has the derivative `f' x`
within a convex set `s` at every `x ∈ s`, and the Jacobian matrices of `f' x` lie in a compact
convex set `𝒜` for all `x ∈ s`, then `𝒜` encloses the slopes of `f` on `s`. If some slope
`f x - f y` were not in the compact convex set `{A *ᵥ (x - y) | A ∈ 𝒜}`, a linear functional `ℓ`
would separate it, contradicting the mean value theorem for `t ↦ ℓ (f (y + t (x - y)))`. For
interval matrices, `ConvexAnalysis.isSlopeEnclosure_matrixIcc_of_hasFDerivWithinAt` needs
neither compactness nor convexity. [Neumaier, Proposition 5.1.4][Neumaier1990] proves this for the
closed convex hull of the Jacobians of a continuously differentiable `f`; here any compact convex
superset works and no continuity of the derivative is needed. -/
theorem isSlopeEnclosure_of_hasFDerivWithinAt [DecidableEq ι]
    {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (h𝒜 : IsCompact 𝒜) (h𝒜c : Convex ℝ 𝒜)
    (hA : ∀ x ∈ s, LinearMap.toMatrix' (f' x : (ι → ℝ) →ₗ[ℝ] ι → ℝ) ∈ 𝒜) :
    IsSlopeEnclosure 𝒜 f s := by
  intro x hx y hy
  set K := (fun A : Matrix ι ι ℝ ↦ A *ᵥ (x - y)) '' 𝒜
  have hKc : IsCompact K := h𝒜.image (by fun_prop)
  have hKconv : Convex ℝ K :=
    h𝒜c.is_linear_image ⟨fun A B ↦ add_mulVec A B (x - y), fun c A ↦ smul_mulVec c A (x - y)⟩
  by_contra hne
  have hnot : f x - f y ∉ K := by
    rintro ⟨A, hA', h⟩
    exact hne ⟨A, hA', h.symm⟩
  obtain ⟨ℓ, u, hℓ1, hℓ2⟩ := geometric_hahn_banach_point_closed hKconv hKc.isClosed hnot
  -- the mean value theorem for `t ↦ ℓ (f (y + t (x - y)))`
  set γ : ℝ → ι → ℝ := fun t ↦ y + t • (x - y)
  have hγs : MapsTo γ (Icc 0 1) s := fun t ht ↦ hs.add_smul_sub_mem hy hx ht
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ ℓ (f (γ t))) (ℓ (f' (γ t) (x - y))) (Icc 0 1) t := by
    intro t ht
    have : HasDerivAt γ (x - y) t := by
      have h := ((hasDerivAt_id t).smul_const (x - y)).const_add y
      rw [one_smul] at h
      exact h
    exact ℓ.hasFDerivAt.comp_hasDerivWithinAt t
      ((hf (γ t) (hγs ht)).comp_hasDerivWithinAt t this.hasDerivWithinAt hγs)
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun t ↦ ℓ (f (γ t)))
    (fun t ↦ ℓ (f' (γ t) (x - y))) zero_lt_one (fun t ht ↦ (hγ t ht).continuousWithinAt)
    fun t ht ↦ (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hJ := hℓ2 _ ⟨_, hA _ (hγs (Ioo_subset_Icc_self hc)), rfl⟩
  simp only [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe] at hJ
  rw [hc'] at hJ
  simp only [γ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hJ
  rw [map_sub] at hℓ1
  linarith

end Slope

/-! ### The Krawczyk operator -/

section Krawczyk

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ}
  {𝒜 : Set (Matrix ι ι ℝ)} {Y A : Matrix ι ι ℝ} {x₀ x : ι → ℝ} {s : Set (ι → ℝ)} {a b : ι → ℝ}

/-- The range of the **Krawczyk operator**
`K(s) = {x₀ - Y *ᵥ f x₀ + (1 - Y * A) *ᵥ (x - x₀) | A ∈ 𝒜, x ∈ s}`, for a matrix `Y` (usually
an approximate inverse of the midpoint of `𝒜`) and a point `x₀` (usually the midpoint of the
box `s`). Interval arithmetic computes a box containing it. This is the exact range of the
operator (25) of [Krawczyk, Section 10][Krawczyk1969], of (13) in
[Neumaier, Section 5.1][Neumaier1990] and of (8.13) in
[Moore–Kearfott–Cloud][MooreKearfottCloud2009], for any set of matrices `𝒜` and any `x₀`. -/
def krawczyk (f : (ι → ℝ) → ι → ℝ) (𝒜 : Set (Matrix ι ι ℝ)) (Y : Matrix ι ι ℝ) (x₀ : ι → ℝ)
    (s : Set (ι → ℝ)) : Set (ι → ℝ) :=
  image2 (fun A x ↦ x₀ - Y *ᵥ f x₀ + (1 - Y * A) *ᵥ (x - x₀)) 𝒜 s

/-- Membership in the range of the Krawczyk operator. -/
theorem mem_krawczyk {z : ι → ℝ} :
    z ∈ krawczyk f 𝒜 Y x₀ s ↔ ∃ A ∈ 𝒜, ∃ x ∈ s, x₀ - Y *ᵥ f x₀ + (1 - Y * A) *ᵥ (x - x₀) = z :=
  mem_image2

/-- The Krawczyk operator is monotone in the interval matrix and in the box. -/
theorem krawczyk_mono {ℬ : Set (Matrix ι ι ℝ)} {t : Set (ι → ℝ)} (h𝒜 : 𝒜 ⊆ ℬ) (hst : s ⊆ t) :
    krawczyk f 𝒜 Y x₀ s ⊆ krawczyk f ℬ Y x₀ t :=
  image2_subset h𝒜 hst

/-- If `A ∈ 𝒜` is a slope of `f` between `x ∈ s` and `x₀`, then the Krawczyk operator contains
the image `x - Y *ᵥ f x` of `x` under the simplified Newton map. -/
theorem sub_mulVec_mem_krawczyk (hA : A ∈ 𝒜) (hx : x ∈ s) (h : f x - f x₀ = A *ᵥ (x - x₀)) :
    x - Y *ᵥ f x ∈ krawczyk f 𝒜 Y x₀ s := by
  refine mem_krawczyk.2 ⟨A, hA, x, hx, ?_⟩
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← h, mulVec_sub]
  abel

/-- Every zero of `f` in `s` lies in the Krawczyk operator, if `𝒜` encloses the slopes of `f` at
`x₀` on `s` ([Krawczyk, Section 10][Krawczyk1969]; [Neumaier, Theorem 5.1.8 (i)][Neumaier1990],
and [Neumaier, Corollary 5.4.3 (i)][Neumaier1990] for slope matrices). Here `𝒜` is any set of
matrices and `x₀` need not lie in `s`. -/
theorem mem_krawczyk_of_eq_zero (h𝒜 : IsSlopeEnclosureAt 𝒜 f x₀ s)
    (hx : x ∈ s) (hfx : f x = 0) : x ∈ krawczyk f 𝒜 Y x₀ s := by
  obtain ⟨A, hA, h⟩ := h𝒜 x hx
  simpa [hfx] using sub_mulVec_mem_krawczyk (Y := Y) hA hx h

/-- The **Krawczyk exclusion test** [Neumaier, Theorem 5.1.8 (ii)][Neumaier1990],
[Neumaier, Corollary 5.4.3 (ii)][Neumaier1990]: if `K(s) ∩ s = ∅`, then `f` has no zero in `s`.
In dimension one it is part of [Krawczyk][Krawczyk1969]. -/
theorem ne_zero_of_krawczyk_inter_eq_empty (h𝒜 : IsSlopeEnclosureAt 𝒜 f x₀ s)
    (hK : krawczyk f 𝒜 Y x₀ s ∩ s = ∅) (hx : x ∈ s) : f x ≠ 0 := fun hfx ↦ by
  have h : x ∈ krawczyk f 𝒜 Y x₀ s ∩ s := ⟨mem_krawczyk_of_eq_zero h𝒜 hx hfx, hx⟩
  rw [hK] at h
  exact h

/-- The **Krawczyk existence test**, fixed point form: if `𝒜` encloses the slopes of `f` at `x₀`
on the box `X = Icc a b` and `K(X) ⊆ X`, then the simplified Newton map `x ↦ x - Y *ᵥ f x` has a
fixed point in `X`. By Brouwer's theorem, since the map sends `X` into `K(X)`. -/
theorem exists_isFixedPt_of_krawczyk_subset (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h𝒜 : IsSlopeEnclosureAt 𝒜 f x₀ (Icc a b))
    (hK : krawczyk f 𝒜 Y x₀ (Icc a b) ⊆ Icc a b) :
    ∃ x ∈ Icc a b, IsFixedPt (fun x ↦ x - Y *ᵥ f x) x := by
  refine exists_isFixedPt_Icc hab (continuousOn_id.sub
    ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hf)) fun x hx ↦ hK ?_
  obtain ⟨A, hA, h⟩ := h𝒜 x hx
  exact sub_mulVec_mem_krawczyk hA hx h

/-- The **Krawczyk existence test** ([Moore][Moore1977],
[Moore–Kearfott–Cloud, Theorem 8.2][MooreKearfottCloud2009]): if `𝒜` encloses the slopes of `f` at
`x₀` on the box `X = Icc a b`, `Y` is invertible and `K(X) ⊆ X`, then `f` has a zero in `X`.
Moore–Kearfott–Cloud take the interval Jacobian for `𝒜` and `x₀ ∈ X`; here `𝒜` is any set of
matrices enclosing the slopes at `x₀`, and `x₀` is arbitrary. [Neumaier][Neumaier1990] states only
the strict form (`ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_subset_interior`). -/
theorem exists_eq_zero_of_krawczyk_subset (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h𝒜 : IsSlopeEnclosureAt 𝒜 f x₀ (Icc a b)) (hY : IsUnit Y)
    (hK : krawczyk f 𝒜 Y x₀ (Icc a b) ⊆ Icc a b) : ∃ x ∈ Icc a b, f x = 0 := by
  obtain ⟨x, hx, hfix⟩ := exists_isFixedPt_of_krawczyk_subset hab hf h𝒜 hK
  refine ⟨x, hx, mulVec_injective_iff_isUnit.2 hY ?_⟩
  rw [mulVec_zero]
  exact sub_eq_self.1 hfix.eq

omit [DecidableEq ι] in
/-- A homogeneous map `ψ` (for example a linear map) that sends the box `|u j| ≤ w j` into the
open box `|v i| < w i` has no fixed point other than `0`: a fixed point `v ≠ 0`, scaled so that
the largest ratio `|v j| / w j` is `1`, would satisfy `|v k| < |v k|` at a coordinate `k` where the
ratio is largest. -/
theorem eq_zero_of_isFixedPt_of_forall_abs_lt {ψ : (ι → ℝ) → ι → ℝ} {w v : ι → ℝ} (hw : 0 ≤ w)
    (hψ : ∀ (t : ℝ) u, ψ (t • u) = t • ψ u)
    (h : ∀ u : ι → ℝ, (∀ j, |u j| ≤ w j) → ∀ i, |ψ u i| < w i) (hv : IsFixedPt ψ v) : v = 0 := by
  by_contra hne
  have h0 : ψ 0 = 0 := by simpa using hψ 0 0
  have hwpos : ∀ i, 0 < w i := fun i ↦ by
    simpa [h0] using h 0 (fun j ↦ by simpa using hw j) i
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h0
    exact hne (funext h0)
  have : Nonempty ι := ⟨j₀⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun j ↦ |v j| / w j
  set r := |v k| / w k
  have hr : 0 < r := lt_of_lt_of_le (div_pos (abs_pos.2 hj₀) (hwpos j₀)) (hk j₀)
  have hvk : |v k| ≠ 0 := fun h0 ↦ by simp [r, h0] at hr
  have hu : ∀ j, |(r⁻¹ • v) j| ≤ w j := by
    intro j
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr]
    exact (div_le_iff₀ (hwpos j)).1 (hk j)
  have hlt := h _ hu k
  rw [hψ, hv.eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr, inv_div,
    div_mul_cancel₀ _ hvk] at hlt
  exact lt_irrefl _ hlt

/-- A matrix `M` that maps the box `|u j| ≤ w j` strictly into the open box `|v i| < w i` has no
fixed vector other than `0`, so `1 - M` is invertible. -/
private theorem isUnit_one_sub_of_forall_abs_mulVec_lt {M : Matrix ι ι ℝ} {w : ι → ℝ}
    (hw : 0 ≤ w) (h : ∀ u : ι → ℝ, (∀ j, |u j| ≤ w j) → ∀ i, |(M *ᵥ u) i| < w i) :
    IsUnit (1 - M) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  refine sub_eq_zero.1 (eq_zero_of_isFixedPt_of_forall_abs_lt (ψ := (M *ᵥ ·)) hw
    (fun t u ↦ mulVec_smul M t u) h ?_)
  have h0 : (1 - M) *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, hv, sub_self]
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at h0
  exact h0.symm

omit [Fintype ι] [DecidableEq ι] in
/-- Every vector `u` with `|u j| ≤ b j - a j` for all `j` is the difference `x - x'` of two
points of the box `Icc a b`. -/
theorem exists_mem_Icc_sub_eq (hab : a ≤ b) {u : ι → ℝ} (hu : ∀ j, |u j| ≤ (b - a) j) :
    ∃ x ∈ Icc a b, ∃ x' ∈ Icc a b, x - x' = u := by
  refine ⟨fun j ↦ a j + max (u j) 0, ⟨fun j ↦ le_add_of_nonneg_right (le_max_right _ _),
    fun j ↦ ?_⟩, fun j ↦ a j + max (-u j) 0, ⟨fun j ↦ le_add_of_nonneg_right (le_max_right _ _),
    fun j ↦ ?_⟩, funext fun j ↦ ?_⟩
  · have := max_le ((le_abs_self (u j)).trans (hu j)) (sub_nonneg.2 (hab j))
    simp only [Pi.sub_apply] at this
    linarith
  · have := max_le ((neg_le_abs (u j)).trans (hu j)) (sub_nonneg.2 (hab j))
    simp only [Pi.sub_apply] at this
    linarith
  · simp only [Pi.sub_apply, add_sub_add_left_eq_sub, max_zero_sub_max_neg_zero_eq_self]

/-- If `K(X) ⊆ interior X`, then `|((1 - Y * A) *ᵥ u) i| < w i` for every `A ∈ 𝒜` and every `u`
with `|u j| ≤ w j`, where `w = b - a` is the vector of side lengths of the box. -/
private theorem abs_mulVec_lt_of_krawczyk_subset_interior (hab : a ≤ b)
    (hK : krawczyk f 𝒜 Y x₀ (Icc a b) ⊆ interior (Icc a b)) (hA : A ∈ 𝒜) (u : ι → ℝ)
    (hu : ∀ j, |u j| ≤ (b - a) j) (i : ι) : |((1 - Y * A) *ᵥ u) i| < (b - a) i := by
  set M := 1 - Y * A
  obtain ⟨x, hx, x', hx', hxx'⟩ := exists_mem_Icc_sub_eq hab hu
  have h1 := hK (mem_krawczyk.2 ⟨A, hA, x, hx, rfl⟩)
  have h2 := hK (mem_krawczyk.2 ⟨A, hA, x', hx', rfl⟩)
  rw [interior_Icc_pi, mem_univ_pi] at h1 h2
  have h1i := h1 i
  have h2i := h2 i
  have hMu : (M *ᵥ u) i =
      (x₀ - Y *ᵥ f x₀ + M *ᵥ (x - x₀)) i - (x₀ - Y *ᵥ f x₀ + M *ᵥ (x' - x₀)) i := by
    rw [← Pi.sub_apply, add_sub_add_left_eq_sub, ← mulVec_sub, sub_sub_sub_cancel_right, hxx']
  rw [hMu, abs_sub_lt_iff, Pi.sub_apply]
  constructor <;> linarith [h1i.1, h1i.2, h2i.1, h2i.2]

/-- If `K(X) ⊆ interior X`, then `Y * A` is invertible for every `A ∈ 𝒜`. For an interval matrix
`𝒜`, [Neumaier, Proposition 5.1.10][Neumaier1990] gives the stronger conclusion that the spectral
radius of `|Y 𝒜 - 1|` is less than one, and [Neumaier, Theorem 5.1.8 (iii)][Neumaier1990] that `𝒜`
is strongly regular. -/
theorem isUnit_mul_of_krawczyk_subset_interior (hab : a ≤ b)
    (hK : krawczyk f 𝒜 Y x₀ (Icc a b) ⊆ interior (Icc a b)) (hA : A ∈ 𝒜) : IsUnit (Y * A) := by
  simpa using isUnit_one_sub_of_forall_abs_mulVec_lt (sub_nonneg.2 hab)
    (abs_mulVec_lt_of_krawczyk_subset_interior hab hK hA)

/-- If `K(X) ⊆ interior X` and `𝒜` is nonempty, then `Y` is invertible. -/
theorem isUnit_of_krawczyk_subset_interior (hab : a ≤ b)
    (hK : krawczyk f 𝒜 Y x₀ (Icc a b) ⊆ interior (Icc a b)) (hA : A ∈ 𝒜) : IsUnit Y :=
  isUnit_of_mul_isUnit_left (isUnit_mul_of_krawczyk_subset_interior hab hK hA)

/-- If `K(X) ⊆ interior X`, then every `A ∈ 𝒜` is invertible. -/
theorem isUnit_of_mem_of_krawczyk_subset_interior (hab : a ≤ b)
    (hK : krawczyk f 𝒜 Y x₀ (Icc a b) ⊆ interior (Icc a b)) (hA : A ∈ 𝒜) : IsUnit A :=
  isUnit_of_mul_isUnit_right (isUnit_mul_of_krawczyk_subset_interior hab hK hA)

/-- The **strict Krawczyk test** [Neumaier, Theorem 5.1.8 (iii)][Neumaier1990] (credited there to
Kahan (1968) and [Moore][Moore1977]; see also
[Moore–Kearfott–Cloud, Theorem 8.3][MooreKearfottCloud2009] and [Rump's survey][Rump2010]): if
`𝒜` encloses the slopes of the continuous map `f` on the box `X = Icc a b`, `x₀ ∈ X`, and
`K(X) ⊆ interior X`, then `f` has exactly one zero in `X`. No invertibility of `Y` or of the
members of `𝒜` is assumed: it follows. Neumaier assumes a Lipschitz matrix and
`x₀ ∈ interior X`, Moore–Kearfott–Cloud a cube with `x₀` its midpoint. -/
theorem existsUnique_eq_zero_of_krawczyk_subset_interior (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h𝒜 : IsSlopeEnclosure 𝒜 f (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hK : krawczyk f 𝒜 Y x₀ (Icc a b) ⊆ interior (Icc a b)) :
    ∃! x, x ∈ Icc a b ∧ f x = 0 := by
  have hslope := h𝒜.isSlopeEnclosureAt hx₀
  obtain ⟨A, hA, -⟩ := hslope a ⟨le_rfl, hab⟩
  obtain ⟨x, hx, hfx⟩ := exists_eq_zero_of_krawczyk_subset hab hf hslope
    (isUnit_of_krawczyk_subset_interior hab hK hA) (hK.trans interior_subset)
  exact ⟨x, ⟨hx, hfx⟩, fun y hy ↦ h𝒜.injOn
    (fun B hB ↦ isUnit_of_mem_of_krawczyk_subset_interior hab hK hB) hy.1 hx
    (hy.2.trans hfx.symm)⟩

end Krawczyk

/-! ### The interval Newton operator -/

section IntervalNewton

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ι → ℝ} {𝒜 : Set (Matrix ι ι ℝ)}
  {x₀ x : ι → ℝ} {s : Set (ι → ℝ)} {a b : ι → ℝ}

/-- The **interval Newton operator** `N = {x₀ - v | A *ᵥ v = f x₀ for some A ∈ 𝒜}`: the
solution set of the interval linear system `𝒜 v ∋ f x₀`, subtracted from `x₀`. Interval Gaussian
elimination computes a box containing it, and the interval Gauss–Seidel step a box containing
its intersection with the current box [Neumaier, Sections 4.3 and 4.5][Neumaier1990]. Neumaier's
Newton operator `N(x̃, x) = x̃ - A^H F(x̃)`, (11) in [Neumaier, Section 5.1][Neumaier1990], is the
interval hull of this set. -/
def intervalNewton (f : (ι → ℝ) → ι → ℝ) (𝒜 : Set (Matrix ι ι ℝ)) (x₀ : ι → ℝ) :
    Set (ι → ℝ) :=
  {z | ∃ A ∈ 𝒜, A *ᵥ (x₀ - z) = f x₀}

/-- Membership in the interval Newton operator: `z ∈ N(X)` iff `A *ᵥ (x₀ - z) = f x₀` for
some `A ∈ 𝒜`. -/
theorem mem_intervalNewton {z : ι → ℝ} :
    z ∈ intervalNewton f 𝒜 x₀ ↔ ∃ A ∈ 𝒜, A *ᵥ (x₀ - z) = f x₀ :=
  Iff.rfl

/-- The interval Newton operator is monotone in the interval matrix. -/
theorem intervalNewton_mono {ℬ : Set (Matrix ι ι ℝ)} (h𝒜 : 𝒜 ⊆ ℬ) :
    intervalNewton f 𝒜 x₀ ⊆ intervalNewton f ℬ x₀ := fun _ ⟨A, hA, h⟩ ↦ ⟨A, h𝒜 hA, h⟩

/-- Every zero of `f` in `s` lies in the interval Newton operator, if `𝒜` encloses the slopes of
`f` at `x₀` on `s` ([Neumaier, Theorems 5.1.7 (i) and 5.4.2 (i)][Neumaier1990],
[Moore–Kearfott–Cloud, Theorem 8.1][MooreKearfottCloud2009] in dimension one). Here `𝒜` is any
set of matrices. -/
theorem mem_intervalNewton_of_eq_zero (h𝒜 : IsSlopeEnclosureAt 𝒜 f x₀ s)
    (hx : x ∈ s) (hfx : f x = 0) : x ∈ intervalNewton f 𝒜 x₀ := by
  obtain ⟨A, hA, h⟩ := h𝒜 x hx
  refine ⟨A, hA, ?_⟩
  rw [← neg_sub x x₀, mulVec_neg, ← h, hfx, zero_sub, neg_neg]

/-- The **interval Newton exclusion test**
[Neumaier, Theorems 5.1.7 (ii) and 5.4.2 (ii)][Neumaier1990]: if `N ∩ s = ∅`, then `f` has no
zero in `s`. -/
theorem ne_zero_of_intervalNewton_inter_eq_empty
    (h𝒜 : IsSlopeEnclosureAt 𝒜 f x₀ s)
    (hN : intervalNewton f 𝒜 x₀ ∩ s = ∅) (hx : x ∈ s) : f x ≠ 0 := fun hfx ↦ by
  have h : x ∈ intervalNewton f 𝒜 x₀ ∩ s := ⟨mem_intervalNewton_of_eq_zero h𝒜 hx hfx, hx⟩
  rw [hN] at h
  exact h

/-- The **interval Newton iteration** keeps every zero: if `𝒜 k` encloses the slopes of `f` at
`x₀ k` on `X k`, and each `X (k + 1)` contains `N(X k) ∩ X k` (for example, is equal to it, is
the intersection of `X k` with a box enclosing `N(X k)`, or is the result of an interval
Gauss–Seidel step), then every zero of `f` in `X 0` lies in every `X k`. In particular, if some
`X k` is empty, `f` has no zero in `X 0`. Compare the iteration (1) of
[Neumaier, Section 5.2][Neumaier1990] and, in dimension one,
[Moore–Kearfott–Cloud, Theorem 8.1][MooreKearfottCloud2009]. -/
theorem mem_of_intervalNewton_inter_subset {X : ℕ → Set (ι → ℝ)} {x₀ : ℕ → ι → ℝ}
    {𝒜 : ℕ → Set (Matrix ι ι ℝ)}
    (h𝒜 : ∀ k, IsSlopeEnclosureAt (𝒜 k) f (x₀ k) (X k))
    (hX : ∀ k, intervalNewton f (𝒜 k) (x₀ k) ∩ X k ⊆ X (k + 1)) (hx : x ∈ X 0) (hfx : f x = 0)
    (k : ℕ) : x ∈ X k := by
  induction k with
  | zero => exact hx
  | succ k ih => exact hX k ⟨mem_intervalNewton_of_eq_zero (h𝒜 k) ih hfx, ih⟩

/-- The **interval Newton existence test**, Kakutani form: let `𝒜` be a compact convex set of
invertible matrices (for example an interval matrix `ConvexAnalysis.matrixIcc A₁ A₂` without
singular members) that encloses the slopes of the continuous map `f` at `x₀` on the box
`X = Icc a b`. If `N ⊆ X`, then `f` has a zero in `X`. Convexity of `𝒜` is needed (see the
implementation notes). [Neumaier, Theorem 5.4.2 (iii)][Neumaier1990] assumes `N ⊆ interior X` and
`x₀ ∈ X`; here `N ⊆ X` suffices and `x₀` is arbitrary. -/
theorem exists_eq_zero_of_intervalNewton_subset [DecidableEq ι] (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h𝒜 : IsCompact 𝒜) (h𝒜c : Convex ℝ 𝒜)
    (hunit : ∀ A ∈ 𝒜, IsUnit A) (hslope : IsSlopeEnclosureAt 𝒜 f x₀ (Icc a b))
    (hN : intervalNewton f 𝒜 x₀ ⊆ Icc a b) : ∃ x ∈ Icc a b, f x = 0 := by
  have : LocallyConvexSpace ℝ (Matrix ι ι ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (ι → ι → ℝ))
  set K : Set ((ι → ℝ) × Matrix ι ι ℝ) := Icc a b ×ˢ 𝒜
  set Φ : (ι → ℝ) × Matrix ι ι ℝ → Set ((ι → ℝ) × Matrix ι ι ℝ) := fun p ↦
    {q | p.2 *ᵥ (x₀ - q.1) = f x₀ ∧ q.2 ∈ 𝒜 ∧ f p.1 - f x₀ = q.2 *ᵥ (p.1 - x₀)}
  obtain ⟨A₀, hA₀, -⟩ := hslope a ⟨le_rfl, hab⟩
  -- the graph of `Φ` over `K` is closed
  have hgraph : IsClosed {pq : ((ι → ℝ) × Matrix ι ι ℝ) × ((ι → ℝ) × Matrix ι ι ℝ) |
      pq.1 ∈ K ∧ pq.2 ∈ Φ pq.1} := by
    set S : Set (((ι → ℝ) × Matrix ι ι ℝ) × ((ι → ℝ) × Matrix ι ι ℝ)) :=
      {pq | pq.1.1 ∈ Icc a b ∧ pq.1.2 ∈ 𝒜 ∧ pq.2.2 ∈ 𝒜}
    have hS : IsClosed S :=
      (isClosed_Icc.preimage (by fun_prop)).inter ((h𝒜.isClosed.preimage (by fun_prop)).inter
        (h𝒜.isClosed.preimage (by fun_prop)))
    have hF : ContinuousOn (fun pq : ((ι → ℝ) × Matrix ι ι ℝ) × ((ι → ℝ) × Matrix ι ι ℝ) ↦
        (pq.1.2 *ᵥ (x₀ - pq.2.1) - f x₀, f pq.1.1 - f x₀ - pq.2.2 *ᵥ (pq.1.1 - x₀))) S :=
      (Continuous.continuousOn (by fun_prop)).prodMk
        (((hf.comp (by fun_prop : Continuous fun pq : ((ι → ℝ) × Matrix ι ι ℝ) ×
          ((ι → ℝ) × Matrix ι ι ℝ) ↦ pq.1.1).continuousOn fun pq (hpq : pq ∈ S) ↦ hpq.1).sub
            continuousOn_const).sub (Continuous.continuousOn (by fun_prop)))
    convert hF.preimage_isClosed_of_isClosed hS (isClosed_singleton (x := 0)) using 1
    ext ⟨⟨x, A⟩, z, B⟩
    simp only [K, Φ, S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
      mem_prod, Prod.mk_eq_zero, sub_eq_zero]
    tauto
  obtain ⟨p, hpK, hp⟩ := exists_mem_self_of_isClosed_graph_of_locallyConvexSpace (K := K)
    (Φ := Φ) (isCompact_Icc.prod h𝒜) ((convex_Icc a b).prod h𝒜c) ⟨(a, A₀), ⟨le_rfl, hab⟩, hA₀⟩
    (fun p hp q hq ↦ ⟨hN ⟨p.2, hp.2, hq.1⟩, hq.2.1⟩)
    (fun p hp ↦ by
      obtain ⟨A, hA, h⟩ := hslope p.1 hp.1
      refine ⟨(x₀ - p.2⁻¹ *ᵥ f x₀, A), ?_, hA, h⟩
      rw [sub_sub_cancel, mulVec_mulVec,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hunit _ hp.2)), one_mulVec])
    (fun p hp q₁ hq₁ q₂ hq₂ θ η hθ hη hθη ↦ by
      refine ⟨?_, h𝒜c hq₁.2.1 hq₂.2.1 hθ hη hθη, ?_⟩
      · have h : x₀ - (θ • q₁ + η • q₂).1 = θ • (x₀ - q₁.1) + η • (x₀ - q₂.1) := by
          rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
          linear_combination (norm := module) -hθη • x₀
        rw [h, mulVec_add, mulVec_smul, mulVec_smul, hq₁.1, hq₂.1, ← add_smul, hθη, one_smul]
      · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, add_mulVec, smul_mulVec, smul_mulVec,
          ← hq₁.2.2, ← hq₂.2.2, ← add_smul, hθη, one_smul])
    hgraph
  have h := hp.2.2
  rw [← neg_sub x₀ p.1, mulVec_neg, hp.1] at h
  exact ⟨p.1, hpK.1, by simpa using h⟩

/-- The **interval Newton existence and uniqueness test**
[Neumaier, Theorem 5.1.7 (iii)][Neumaier1990] (credited there to Nickel (1971)): let
`𝒜` be a compact convex set of invertible matrices (for example an interval matrix without
singular members) that encloses the slopes of `f` on the box `X = Icc a b`, and `x₀ ∈ X`. If
`N ⊆ X`, then `f` has exactly one zero in `X`. The continuity of `f` follows from the slope
enclosure (`ConvexAnalysis.IsSlopeEnclosure.continuousOn`). Neumaier assumes
`x₀ ∈ interior X`, and [Moore–Kearfott–Cloud, Theorem 8.4][MooreKearfottCloud2009] assumes
`N ⊆ interior X`; here `x₀ ∈ X` and `N ⊆ X` suffice. -/
theorem existsUnique_eq_zero_of_intervalNewton_subset [DecidableEq ι] (hab : a ≤ b)
    (h𝒜 : IsCompact 𝒜) (h𝒜c : Convex ℝ 𝒜)
    (hunit : ∀ A ∈ 𝒜, IsUnit A) (hs : IsSlopeEnclosure 𝒜 f (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hN : intervalNewton f 𝒜 x₀ ⊆ Icc a b) : ∃! x, x ∈ Icc a b ∧ f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := exists_eq_zero_of_intervalNewton_subset hab (hs.continuousOn h𝒜) h𝒜
    h𝒜c hunit (hs.isSlopeEnclosureAt hx₀) hN
  exact ⟨x, ⟨hx, hfx⟩, fun y hy ↦ hs.injOn hunit hy.1 hx (hy.2.trans hfx.symm)⟩

/-! ### Quadratic convergence -/

/-- One step of the interval Newton method contracts towards a zero `x` of `f`: if the members of
`𝒜` have inverses bounded by `β`, `𝒜` has diameter at most `δ` (as operators), and some `B ∈ 𝒜`
is a slope of `f` between `x₀` and `x`, then every `z ∈ N` satisfies
`‖z - x‖ ≤ β δ ‖x₀ - x‖`. -/
theorem norm_sub_le_of_mem_intervalNewton {β δ : ℝ} (hβ0 : 0 ≤ β) (hfx : f x = 0)
    (hslope : ∃ B ∈ 𝒜, f x₀ - f x = B *ᵥ (x₀ - x))
    (hβ : ∀ A ∈ 𝒜, ∀ v, ‖v‖ ≤ β * ‖A *ᵥ v‖)
    (hδ : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∀ v, ‖(A - B) *ᵥ v‖ ≤ δ * ‖v‖) {z : ι → ℝ}
    (hz : z ∈ intervalNewton f 𝒜 x₀) : ‖z - x‖ ≤ β * δ * ‖x₀ - x‖ := by
  obtain ⟨A, hA, hAz⟩ := hz
  obtain ⟨B, hB, hBx⟩ := hslope
  have h : A *ᵥ (z - x) = (A - B) *ᵥ (x₀ - x) := by
    rw [sub_mulVec, ← hBx, hfx, sub_zero, ← hAz, ← mulVec_sub, sub_sub_sub_cancel_left]
  calc ‖z - x‖ ≤ β * ‖A *ᵥ (z - x)‖ := hβ A hA _
    _ = β * ‖(A - B) *ᵥ (x₀ - x)‖ := by rw [h]
    _ ≤ β * (δ * ‖x₀ - x‖) := mul_le_mul_of_nonneg_left (hδ A hA B hB _) hβ0
    _ = β * δ * ‖x₀ - x‖ := (mul_assoc _ _ _).symm

/-- **Quadratic convergence of the interval Newton method**, one step. Let `X k` be bounded sets
(boxes, in practice) with points `x₀ k ∈ X k` and enclosures `𝒜 k` of the slopes of `f` at
`x₀ k` on `X k`, such that `X (k + 1)` contains `N(X k) ∩ X k` and has at most its diameter. The
interval hull `Icc (sInf S) (sSup S)` of `S = N(X k) ∩ X k` has both properties
(`Bornology.IsBounded.subset_Icc_sInf_sSup`, `ConvexAnalysis.diam_Icc_sInf_sSup`). Let the
inverses of the members of `𝒜 k` be bounded by `β`, and the members of `𝒜 k` differ by at most
`L · diam (X k)` (as operators). If `f` has a zero in `X 0`, then
`diam (X (k + 1)) ≤ 2 β L diam (X k) ^ 2`. If `𝒜 k` lies within `L' · diam (X k)` of a fixed
matrix `J` (for example the Jacobian at a zero, when the Jacobian is Lipschitz), this holds with
`L = 2 L'`. Neumaier has no such statement for the Newton operator with a fixed set of matrices;
his quadratic convergence results [Neumaier, Theorems 5.2.14 and 5.2.15][Neumaier1990] are for
related iterations.

This is the idealized method, with the exact solution set `N(X k)` or its interval hull. A
computed enclosure of `N(X k)` by interval arithmetic may be wider, and then the diameter
hypothesis `hdiam` fails; such enclosures need an additional bound on their overestimation. -/
theorem intervalNewton_diam_succ_le {X : ℕ → Set (ι → ℝ)} {x₀ : ℕ → ι → ℝ}
    {𝒜 : ℕ → Set (Matrix ι ι ℝ)} {β L : ℝ} (hβ0 : 0 ≤ β) (hL0 : 0 ≤ L)
    (hx : x ∈ X 0) (hfx : f x = 0) (hx₀ : ∀ k, x₀ k ∈ X k)
    (hbdd : ∀ k, Bornology.IsBounded (X k)) (h𝒜 : ∀ k, IsSlopeEnclosureAt (𝒜 k) f (x₀ k) (X k))
    (hN : ∀ k, intervalNewton f (𝒜 k) (x₀ k) ∩ X k ⊆ X (k + 1))
    (hdiam : ∀ k, Metric.diam (X (k + 1)) ≤ Metric.diam (intervalNewton f (𝒜 k) (x₀ k) ∩ X k))
    (hβ : ∀ k, ∀ A ∈ 𝒜 k, ∀ v, ‖v‖ ≤ β * ‖A *ᵥ v‖)
    (hδ : ∀ k, ∀ A ∈ 𝒜 k, ∀ B ∈ 𝒜 k, ∀ v, ‖(A - B) *ᵥ v‖ ≤ L * Metric.diam (X k) * ‖v‖)
    (k : ℕ) : Metric.diam (X (k + 1)) ≤ 2 * β * L * Metric.diam (X k) ^ 2 := by
  have hxk : x ∈ X k := mem_of_intervalNewton_inter_subset h𝒜 hN hx hfx k
  set d := Metric.diam (X k)
  have hd : ‖x₀ k - x‖ ≤ d := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (hbdd k) (hx₀ k) hxk
  have hz : ∀ z ∈ intervalNewton f (𝒜 k) (x₀ k) ∩ X k, ‖z - x‖ ≤ β * L * d ^ 2 := by
    intro z hz
    calc ‖z - x‖ ≤ β * (L * d) * ‖x₀ k - x‖ :=
          norm_sub_le_of_mem_intervalNewton hβ0 hfx ((h𝒜 k).exists_sub_eq hxk) (hβ k) (hδ k)
            hz.1
      _ ≤ β * (L * d) * d := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = β * L * d ^ 2 := by ring
  refine (hdiam k).trans (Metric.diam_le_of_forall_dist_le (by positivity) fun z hz₁ z' hz₂ ↦ ?_)
  calc dist z z' ≤ dist z x + dist z' x := dist_triangle_right z z' x
    _ = ‖z - x‖ + ‖z' - x‖ := by rw [dist_eq_norm, dist_eq_norm]
    _ ≤ β * L * d ^ 2 + β * L * d ^ 2 := add_le_add (hz z hz₁) (hz z' hz₂)
    _ = 2 * β * L * d ^ 2 := by ring

/-- **Quadratic convergence of the interval Newton method**, the explicit rate: under the
hypotheses of `ConvexAnalysis.intervalNewton_diam_succ_le`, with `q = 2 β L diam (X 0)`,
`diam (X k) ≤ q ^ (2 ^ k - 1) * diam (X 0)` for every `k`. This is the recursion
`diam (X (k + 1)) ≤ 2 β L diam (X k) ^ 2`, solved; it is useful when `q < 1`
(`ConvexAnalysis.intervalNewton_tendsto_diam`). -/
theorem intervalNewton_diam_le_pow {X : ℕ → Set (ι → ℝ)} {x₀ : ℕ → ι → ℝ}
    {𝒜 : ℕ → Set (Matrix ι ι ℝ)} {β L : ℝ} (hβ0 : 0 ≤ β) (hL0 : 0 ≤ L)
    (hx : x ∈ X 0) (hfx : f x = 0) (hx₀ : ∀ k, x₀ k ∈ X k)
    (hbdd : ∀ k, Bornology.IsBounded (X k)) (h𝒜 : ∀ k, IsSlopeEnclosureAt (𝒜 k) f (x₀ k) (X k))
    (hN : ∀ k, intervalNewton f (𝒜 k) (x₀ k) ∩ X k ⊆ X (k + 1))
    (hdiam : ∀ k, Metric.diam (X (k + 1)) ≤ Metric.diam (intervalNewton f (𝒜 k) (x₀ k) ∩ X k))
    (hβ : ∀ k, ∀ A ∈ 𝒜 k, ∀ v, ‖v‖ ≤ β * ‖A *ᵥ v‖)
    (hδ : ∀ k, ∀ A ∈ 𝒜 k, ∀ B ∈ 𝒜 k, ∀ v, ‖(A - B) *ᵥ v‖ ≤ L * Metric.diam (X k) * ‖v‖)
    (k : ℕ) :
    Metric.diam (X k) ≤ (2 * β * L * Metric.diam (X 0)) ^ (2 ^ k - 1) * Metric.diam (X 0) := by
  have hrec := intervalNewton_diam_succ_le hβ0 hL0 hx hfx hx₀ hbdd h𝒜 hN hdiam hβ hδ
  set c := 2 * β * L
  set d₀ := Metric.diam (X 0)
  have hc : 0 ≤ c := by positivity
  induction k with
  | zero => simp [d₀]
  | succ k ih =>
    have h2 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have := Nat.one_le_two_pow (n := k)
      rw [pow_succ]
      omega
    calc Metric.diam (X (k + 1)) ≤ c * Metric.diam (X k) ^ 2 := hrec k
      _ ≤ c * ((c * d₀) ^ (2 ^ k - 1) * d₀) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.diam_nonneg ih 2) hc
      _ = (c * d₀) ^ (2 ^ (k + 1) - 1) * d₀ := by rw [h2]; ring

/-- **Quadratic convergence of the interval Newton method**: under the hypotheses of
`ConvexAnalysis.intervalNewton_diam_succ_le`, if `2 β L diam (X 0) < 1`, then the diameters
of the boxes `X k` tend to `0`, by the quadratic rate of
`ConvexAnalysis.intervalNewton_diam_le_pow`. As there, this is the idealized method with the
exact solution sets or their interval hulls. -/
theorem intervalNewton_tendsto_diam {X : ℕ → Set (ι → ℝ)} {x₀ : ℕ → ι → ℝ}
    {𝒜 : ℕ → Set (Matrix ι ι ℝ)} {β L : ℝ} (hβ0 : 0 ≤ β) (hL0 : 0 ≤ L)
    (hx : x ∈ X 0) (hfx : f x = 0) (hx₀ : ∀ k, x₀ k ∈ X k)
    (hbdd : ∀ k, Bornology.IsBounded (X k)) (h𝒜 : ∀ k, IsSlopeEnclosureAt (𝒜 k) f (x₀ k) (X k))
    (hN : ∀ k, intervalNewton f (𝒜 k) (x₀ k) ∩ X k ⊆ X (k + 1))
    (hdiam : ∀ k, Metric.diam (X (k + 1)) ≤ Metric.diam (intervalNewton f (𝒜 k) (x₀ k) ∩ X k))
    (hβ : ∀ k, ∀ A ∈ 𝒜 k, ∀ v, ‖v‖ ≤ β * ‖A *ᵥ v‖)
    (hδ : ∀ k, ∀ A ∈ 𝒜 k, ∀ B ∈ 𝒜 k, ∀ v, ‖(A - B) *ᵥ v‖ ≤ L * Metric.diam (X k) * ‖v‖)
    (hsmall : 2 * β * L * Metric.diam (X 0) < 1) :
    Tendsto (fun k ↦ Metric.diam (X k)) atTop (𝓝 0) := by
  have hq0 : 0 ≤ 2 * β * L * Metric.diam (X 0) := by positivity
  have hlim : Tendsto (fun k : ℕ ↦ (2 * β * L * Metric.diam (X 0)) ^ (2 ^ k - 1) *
      Metric.diam (X 0)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ ↦ 2 ^ k - 1) atTop atTop :=
      (tendsto_sub_atTop_nat 1).comp (tendsto_pow_atTop_atTop_of_one_lt (α := ℕ) one_lt_two)
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hsmall).comp h2).mul_const
      (Metric.diam (X 0))
  exact squeeze_zero (fun k ↦ Metric.diam_nonneg)
    (intervalNewton_diam_le_pow hβ0 hL0 hx hfx hx₀ hbdd h𝒜 hN hdiam hβ hδ) hlim

end IntervalNewton

/-! ### Global optimization: stationary points in a box -/

section Optimization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : (ι → ℝ) → ℝ} {g : (ι → ℝ) → ι → ℝ}
  {𝒜 : Set (Matrix ι ι ℝ)} {Y : Matrix ι ι ℝ} {x₀ x : ι → ℝ} {s : Set (ι → ℝ)} {a b : ι → ℝ}

omit [Fintype ι] in
/-- At a local minimizer, every partial derivative vanishes. -/
private theorem eq_zero_of_isLocalMin_of_hasDerivAt
    (hg : ∀ i, HasDerivAt (fun t ↦ φ (update x i t)) (g x i) (x i)) (hmin : IsLocalMin φ x) :
    g x = 0 := funext fun i ↦ by
  have h : IsLocalMin φ (update x i (x i)) := by rwa [update_eq_self]
  exact (h.comp_continuous (continuous_const.update i continuous_id).continuousAt
    ).hasDerivAt_eq_zero (hg i)

/-- The **interval Newton exclusion test for minimizers**: let `g x i` be the `i`-th partial
derivative of `φ` at `x ∈ s`, and `𝒜` enclose the slopes of `g` at `x₀` on `s` (for example an
interval matrix containing the Hessians of `φ`). If `N ∩ s = ∅` for `g`, then no point of `s` is
a local minimizer of `φ`. In interval branch and bound, boxes in the interior of the search
region are discarded this way. -/
theorem not_isLocalMin_of_intervalNewton_inter_eq_empty
    (hg : ∀ x ∈ s, ∀ i, HasDerivAt (fun t ↦ φ (update x i t)) (g x i) (x i))
    (h𝒜 : IsSlopeEnclosureAt 𝒜 g x₀ s)
    (hN : intervalNewton g 𝒜 x₀ ∩ s = ∅) (hx : x ∈ s) : ¬IsLocalMin φ x := fun hmin ↦
  ne_zero_of_intervalNewton_inter_eq_empty h𝒜 hN hx
    (eq_zero_of_isLocalMin_of_hasDerivAt (hg x hx) hmin)

/-- The **strict Krawczyk test for stationary points**: let `g x i` be the `i`-th partial
derivative of `φ` at `x ∈ X = Icc a b`, `g` continuous on `X`, and `𝒜` enclose the slopes of `g`
on `X`, `x₀ ∈ X`. If `K(X) ⊆ interior X` for `g`, then `X` contains exactly one stationary point
`x` of `φ` (a zero of `g`), and every local minimizer of `φ` in `X` is `x`. -/
theorem exists_eq_zero_and_isLocalMin_eq_of_krawczyk_subset_interior (hab : a ≤ b)
    (hgc : ContinuousOn g (Icc a b))
    (hg : ∀ x ∈ Icc a b, ∀ i, HasDerivAt (fun t ↦ φ (update x i t)) (g x i) (x i))
    (h𝒜 : IsSlopeEnclosure 𝒜 g (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hK : krawczyk g 𝒜 Y x₀ (Icc a b) ⊆ interior (Icc a b)) :
    ∃ x ∈ Icc a b, g x = 0 ∧ (∀ y ∈ Icc a b, g y = 0 → y = x) ∧
      ∀ y ∈ Icc a b, IsLocalMin φ y → y = x := by
  obtain ⟨x, ⟨hx, hgx⟩, huniq⟩ :=
    existsUnique_eq_zero_of_krawczyk_subset_interior hab hgc h𝒜 hx₀ hK
  exact ⟨x, hx, hgx, fun y hy hgy ↦ huniq y ⟨hy, hgy⟩, fun y hy hmin ↦
    huniq y ⟨hy, eq_zero_of_isLocalMin_of_hasDerivAt (hg y hy) hmin⟩⟩

end Optimization

end ConvexAnalysis
