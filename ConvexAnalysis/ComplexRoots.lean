/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.RadiiPolynomial
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.List.GetD

/-!
# Complex roots of polynomials in discs, checked by the kernel

A polynomial `f` with Gaussian rational coefficients has exactly one root in the closed disc
`Metric.closedBall z₀ r ⊆ ℂ` if the radii polynomial theorem for `f : ℂ → ℂ`
(`ConvexAnalysis.exists_eq_zero_of_radii_polynomial_lipschitz_of_le_deriv`) applies with bounds
that are computed exactly from the coefficients of `f`. The test
`ConvexAnalysis.GaussRat.rootDiscTest p z₀ a r R` computes them in exact rational arithmetic, and
`decide +kernel` evaluates it; nothing is rounded, so there is no precision to choose.

For the center `z₀`, an approximate inverse `a` of `f'(z₀)` (both Gaussian rationals) and radii
`0 ≤ r ≤ R`, the test computes the Taylor coefficients `b₀ = f(z₀)`, `b₁ = f'(z₀)`, `b₂`, … of `f`
at `z₀` and the bounds
* `‖a f(z₀)‖ ≤ Y`, checked as `‖a b₀‖² ≤ Y²`, with `Y = r - Z₀ r - Z₂ / 2 r²`;
* `Z₀ ≥ ‖1 - a f'(z₀)‖`;
* `Z₂ = normBound a · ∑_{j ≥ 2} j ‖b_j‖ R^{j-2} ≥ ‖a (f'(z) - f'(z₀))‖ / ‖z - z₀‖` on the disc of
  radius `R`, with `normBound a ≥ ‖a‖` (and the same bound for each `‖b_j‖`), from
  `f'(z₀ + h) - f'(z₀) = h ∑_{j ≥ 2} j b_j h^{j-2}`;
and checks `Y ≥ 0` (that is, the radii polynomial `Z₂ / 2 r² - (1 - Z₀) r + ‖a f(z₀)‖ ≤ 0`) and
`Z₀ + Z₂ R < 1`. Then `f` has a root in the disc of radius `r`, the only root in the disc of
radius `R`, and the root is simple.

## Main definitions

* `ConvexAnalysis.CoeffList.taylor r l`: the coefficient list of the Taylor expansion
  `f(X + r)` of the polynomial with coefficient list `l` (constant term first, as Mathlib's
  `Polynomial.ofCoeffList`).
* `ConvexAnalysis.GaussRat`: the Gaussian rationals `ℚ(i)`, as Mathlib's quadratic algebra
  `QuadraticAlgebra ℚ (-1) 0`, and `ConvexAnalysis.GaussRat.toComplex` its embedding into `ℂ`.
* `ConvexAnalysis.GaussRat.normBound w`: an upper bound of `‖w‖` in `ℚ`, without square roots.
* `ConvexAnalysis.GaussRat.toPoly p`: the complex polynomial with coefficient list `p`.
* `ConvexAnalysis.GaussRat.rootDiscTest p z₀ a r R`: the radii polynomial test for a root of
  `toPoly p` near `z₀`, with existence radius `r` and uniqueness radius `R`.
* `ConvexAnalysis.GaussRat.rootsTest p c a r`: the test for all roots, one in each of `n`
  disjoint discs, for a polynomial of degree at most `n`.
* `ConvexAnalysis.CoeffList.trim l`: the coefficient list without its trailing zeros.

## Main statements

* `ConvexAnalysis.CoeffList.ofCoeffList_taylor`: `CoeffList.taylor` computes Mathlib's
  `Polynomial.taylor`.
* `ConvexAnalysis.GaussRat.exists_eval_eq_zero_of_rootDiscTest`: if the test succeeds, the
  polynomial has a simple root in `closedBall z₀ r`, and no other root in `closedBall z₀ R`;
  `ConvexAnalysis.GaussRat.existsUnique_eval_eq_zero_of_rootDiscTest` is the form
  `∃! z ∈ closedBall z₀ r, f z = 0`.
* `ConvexAnalysis.GaussRat.exists_roots_eq_of_rootsTest`: if the test for all roots succeeds,
  the roots of the polynomial, counted with multiplicity, are `n` distinct points, one in each
  disc, and the derivative does not vanish at any of them; so every root is simple and every
  disc contains exactly one root.
* `ConvexAnalysis.GaussRat.exists_eval_eq_zero_of_rootDiscTest_of_toPoly_eq`,
  `ConvexAnalysis.GaussRat.exists_roots_eq_of_rootsTest_of_toPoly_eq`: the same for a polynomial
  `P : ℂ[X]` with `toPoly p = P`, so that the conclusions are stated with the user's `P`.

## Implementation notes

* **Discs, not rectangles.** A root of `f : ℂ → ℂ` can also be found by a Krawczyk or
  Hansen–Sengupta test for the real system of the real and imaginary parts of `f` on a rectangle
  (`ConvexAnalysis.RatArithExpr.existsUnique_eq_zero_complex_of_hasUniqueZero`). The disc is the
  ball of the radii polynomial theorem over `𝕜 = ℂ`, with the modulus as norm: `ℂ` is a
  one-dimensional space over itself, so the approximate inverse is a number and every bound is
  the modulus of a complex number. The theorem gives a uniqueness radius `R`, often many orders of
  magnitude larger than the existence radius `r`, and simple roots. Complex discs as an
  arithmetic go back to Sunaga ([Sunaga][Sunaga1958], credited in [Rump, Section 5.1][Rump2010])
  and their use as enclosures of polynomial zeros to circular arithmetic
  ([Gargantini, Henrici][GargantiniHenrici1971], also credited in [Rump, Section 5.1][Rump2010]).
  [Rump, Section 13.4][Rump2010], on simple and multiple eigenvalues, remarks that his
  Theorem 13.3 and Algorithm 13.4 imply a verification algorithm for simple roots of
  polynomials.
* **Not done: clusters and multiple roots.** A test for `k` roots of an analytic function in a
  disc (Neumaier's criterion of 1988 and the method of Rump and Oishi of 2009, presented in
  [Rump, Section 13.3][Rump2010]) would cover clusters and multiple roots, where the radii
  polynomial test fails since `f'` vanishes or is small near the roots.
* **Moduli without square roots.** The defect bound `Y` is checked exactly, by comparing squares,
  `‖a b₀‖² ≤ Y²` with `Y ≥ 0`. All other moduli enter only as upper bounds:
  `ConvexAnalysis.GaussRat.normBound w` is one Newton step `(M + ‖w‖² / M) / 2` for `√(‖w‖²)`
  from `M = max |re w| |im w|`, an upper bound by the inequality of arithmetic and geometric means,
  at most about `6 %` above `‖w‖`. These bounds multiply `r` and `r²` in the radii polynomial and
  `R` in `Z₀ + Z₂ R < 1`, so the loss is small.
* **Exact arithmetic.** The test computes in `ℚ`, which the kernel evaluates with `Nat`
  arithmetic on GMP numbers; the Taylor shift by repeated multiplication with `X + z₀` costs
  `O(n²)` multiplications of Gaussian rationals for degree `n`. The numbers grow with the degree
  (a center with sixteen decimal digits gives numerators of about `16 n` digits), which is cheap
  for small degrees: the kernel checks a cubic in about `0.03` seconds and all roots of a quintic
  in about `0.3` seconds.
* **Coefficient lists.** Polynomials are lists of coefficients with the constant term first, as
  Mathlib's `Polynomial.ofCoeffList`, so the correctness of the Taylor shift follows from
  Mathlib's lemmas on `ofCoeffList`; Gaussian rationals are Mathlib's `QuadraticAlgebra ℚ (-1) 0`,
  a commutative ring with an algebra map to `ℂ` (`QuadraticAlgebra.lift`), so `Polynomial.map`
  carries the identity to `ℂ`.
* **All roots.** `ConvexAnalysis.GaussRat.rootsTest` checks a disc for each of `n` roots, that the
  discs are disjoint (`(r i + r j)² < ‖c i - c j‖²`) and that the coefficient list has length at
  most `n + 1` after its trailing zeros are removed (`ConvexAnalysis.CoeffList.trim`, as
  `Mathlib.Tactic.RealRootCount.trim`; `ConvexAnalysis.CoeffList.ofCoeffList_trim`), so a list
  such as `[-1, 0, 1, 0]` is accepted with `n = 2`. The `n` distinct roots found are then all
  roots, since a nonzero polynomial of degree at most `n` has at most `n` roots counted with
  multiplicity (`Polynomial.card_roots'`).

## References

* [J. B. van den Berg, J.-P. Lessard, *Rigorous numerics in dynamics*][vandenBergLessard2015],
  Notices Amer. Math. Soc. 62 (2015), 1057–1061.
* [S. Day, J.-P. Lessard, K. Mischaikow, *Validated continuation for equilibria of
  PDEs*][DLM2007], SIAM J. Numer. Anal. 45 (2007), 1398–1424.
* [S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*][Rump2010],
  Acta Numerica 19 (2010), 287–449, Sections 5.1, 13.3 and 13.4.
* [T. Sunaga, *Theory of an interval algebra and its application to numerical
  analysis*][Sunaga1958], RAAG Memoirs 2 (1958), 29–46; reprinted in Japan J. Ind. Appl. Math. 26
  (2009), 125–143.
* [I. Gargantini, P. Henrici, *Circular arithmetic and the determination of polynomial
  zeros*][GargantiniHenrici1971], Numer. Math. 18 (1971), 305–320.

## Tags

complex root, polynomial, disc, root isolation, radii polynomial, computer-assisted proof,
Gaussian rationals, Taylor shift, `decide +kernel`
-/

@[expose] public section

open Set Metric Function Polynomial

namespace ConvexAnalysis

/-! ### Coefficient lists -/

namespace CoeffList

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- The sum of two coefficient lists (constant term first), of the length of the longer one. -/
def add (p q : List R) : List R := List.zipWithAll (fun a b ↦ a.getD 0 + b.getD 0) p q

/-- `CoeffList.add` adds the polynomials. -/
@[simp] theorem ofCoeffList_add (p q : List R) :
    ofCoeffList (add p q) = ofCoeffList p + ofCoeffList q :=
  ofCoeffList_zipWithAll_add p q

/-- A coefficient list of length at most `n + 1` gives a polynomial of degree at most `n`. -/
theorem natDegree_ofCoeffList_le {l : List R} {n : ℕ} (h : l.length ≤ n + 1) :
    (ofCoeffList l).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_ofCoeffList, List.getD_eq_default _ _ (h.trans hi)]

/-- The coefficient list without its trailing zeros (as `Mathlib.Tactic.RealRootCount.trim`
for lists of rationals); `CoeffList.ofCoeffList_trim` shows that the polynomial is the same. -/
def trim [DecidableEq R] : List R → List R
  | [] => []
  | c :: l => if (trim l).isEmpty ∧ c = 0 then [] else c :: trim l

/-- Trailing zeros do not change the polynomial. -/
@[simp] theorem ofCoeffList_trim [DecidableEq R] (l : List R) :
    ofCoeffList (trim l) = ofCoeffList l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [trim]
    split_ifs with h
    · rw [ofCoeffList_cons, ← ih, List.isEmpty_iff.1 h.1, h.2]
      simp
    · rw [ofCoeffList_cons, ofCoeffList_cons, ih]

end Semiring

variable [CommSemiring R]

/-- The **Taylor shift** of a coefficient list: the coefficients of `f(X + r)` for the polynomial
`f` with coefficients `l`, by Horner's scheme `f = c + X g ↦ c + (X + r) g(X + r)`. -/
def taylor (r : R) : List R → List R
  | [] => []
  | c :: l =>
    let s := taylor r l
    add [c] (add (0 :: s) (s.map (r * ·)))

/-- `CoeffList.taylor` computes Mathlib's `Polynomial.taylor`. -/
@[simp] theorem ofCoeffList_taylor (r : R) (l : List R) :
    ofCoeffList (taylor r l) = Polynomial.taylor r (ofCoeffList l) := by
  induction l with
  | nil => simp [taylor]
  | cons c l ih =>
    simp only [taylor, ofCoeffList_add, ofCoeffList_map_mul, ih, ofCoeffList_cons,
      ofCoeffList_nil, mul_zero, add_zero, map_zero, map_add, Polynomial.taylor_C, taylor_mul,
      taylor_X]
    ring

end CoeffList

/-! ### Gaussian rationals -/

/-- The **Gaussian rationals** `ℚ(i)`, as Mathlib's quadratic algebra `ℚ[ω]` with `ω² = -1`.
An element is written `⟨x, y⟩` for `x + y i`; integers can be written as numerals. -/
abbrev GaussRat : Type := QuadraticAlgebra ℚ (-1) 0

namespace GaussRat

/-- The embedding `x + y ω ↦ x + y i` of the Gaussian rationals into `ℂ`. -/
noncomputable def toComplex : GaussRat →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by simp⟩

/-- `toComplex w = re w + im w · i`. -/
theorem toComplex_apply (w : GaussRat) :
    toComplex w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := by
  simp [toComplex, Rat.smul_def, mul_comm]

/-- `toComplex ⟨x, y⟩ = x + y i`. -/
@[simp] theorem toComplex_mk (x y : ℚ) :
    toComplex ⟨x, y⟩ = (x : ℂ) + (y : ℂ) * Complex.I :=
  toComplex_apply _

/-- Numerals are mapped to numerals (a form of `map_ofNat` that `simp` finds for numerals in
`GaussRat`). -/
@[simp] theorem toComplex_ofNat (n : ℕ) [n.AtLeastTwo] :
    toComplex (no_index (OfNat.ofNat n)) = OfNat.ofNat n :=
  map_ofNat toComplex n

/-- The real part of `toComplex w` is `re w`. -/
@[simp] theorem re_toComplex (w : GaussRat) : (toComplex w).re = w.re := by
  simp [toComplex_apply]

/-- The imaginary part of `toComplex w` is `im w`. -/
@[simp] theorem im_toComplex (w : GaussRat) : (toComplex w).im = w.im := by
  simp [toComplex_apply]

/-- The squared modulus is Mathlib's norm of the quadratic algebra, `x² + y²`. -/
theorem sq_norm_toComplex (w : GaussRat) :
    ‖toComplex w‖ ^ 2 = (QuadraticAlgebra.norm w : ℚ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp

/-- The modulus of `toComplex w` is the square root of Mathlib's norm `x² + y²` of `w`. -/
theorem norm_toComplex (w : GaussRat) :
    ‖toComplex w‖ = √((QuadraticAlgebra.norm w : ℚ) : ℝ) := by
  rw [← sq_norm_toComplex, Real.sqrt_sq (norm_nonneg _)]

/-- An upper bound of the modulus `‖x + y i‖ = √(x² + y²)` in `ℚ`: one Newton step
`(M + (x² + y²) / M) / 2` for the square root from `M = max |x| |y|`, at most about `6 %` above the
modulus (`ConvexAnalysis.GaussRat.norm_toComplex_le_normBound`). -/
def normBound (w : GaussRat) : ℚ :=
  if max |w.re| |w.im| = 0 then 0
  else (max |w.re| |w.im| + QuadraticAlgebra.norm w / max |w.re| |w.im|) / 2

/-- One Newton step for `√q` from any `M > 0` is an upper bound of `√q`. -/
private theorem sqrt_le_add_div {q M : ℝ} (hq : 0 ≤ q) (hM : 0 < M) :
    √q ≤ (M + q / M) / 2 := by
  rw [show (M + q / M) / 2 = (M ^ 2 + q) / (2 * M) by field_simp, le_div_iff₀ (by positivity)]
  linarith [two_mul_le_add_sq M √q, Real.sq_sqrt hq]

/-- `ConvexAnalysis.GaussRat.normBound w` bounds the modulus of `w`. -/
theorem norm_toComplex_le_normBound (w : GaussRat) : ‖toComplex w‖ ≤ normBound w := by
  have hq : (0 : ℝ) ≤ (QuadraticAlgebra.norm w : ℚ) := by
    rw [← sq_norm_toComplex]
    positivity
  rw [norm_toComplex, normBound]
  split_ifs with h
  · have h1 : w.re = 0 :=
      abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans h.le) (abs_nonneg _))
    have h2 : w.im = 0 :=
      abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans h.le) (abs_nonneg _))
    simp [QuadraticAlgebra.norm_def, h1, h2]
  · have hM : (0 : ℝ) < (max |w.re| |w.im| : ℚ) := by
      exact_mod_cast lt_of_le_of_ne (le_max_of_le_left (abs_nonneg _)) (Ne.symm h)
    push_cast at hM ⊢
    exact sqrt_le_add_div (by exact_mod_cast hq) hM

/-- `ConvexAnalysis.GaussRat.normBound w ≥ 0`. -/
theorem normBound_nonneg (w : GaussRat) : 0 ≤ normBound w := by
  exact_mod_cast (norm_nonneg _).trans (norm_toComplex_le_normBound w)

/-! ### Polynomials with Gaussian rational coefficients -/

/-- The complex polynomial with the coefficient list `p` (constant term first). -/
noncomputable def toPoly (p : List GaussRat) : ℂ[X] := (ofCoeffList p).map toComplex.toRingHom

/-- The empty coefficient list is the zero polynomial. -/
@[simp] theorem toPoly_nil : toPoly [] = 0 := by simp [toPoly]

/-- `toPoly (c :: p) = c + X · toPoly p`. -/
theorem toPoly_cons (c : GaussRat) (p : List GaussRat) :
    toPoly (c :: p) = C (toComplex c) + X * toPoly p := by
  simp [toPoly, ofCoeffList_cons]

/-- The empty coefficient list evaluates to `0`. -/
@[simp] theorem eval_toPoly_nil (z : ℂ) : (toPoly []).eval z = 0 := by simp

/-- Horner's scheme, the form in which `simp` evaluates `ConvexAnalysis.GaussRat.toPoly`. -/
@[simp] theorem eval_toPoly_cons (c : GaussRat) (p : List GaussRat) (z : ℂ) :
    (toPoly (c :: p)).eval z = toComplex c + z * (toPoly p).eval z := by
  simp [toPoly_cons]

/-- The Taylor shift computed in `GaussRat` is the Taylor expansion of the complex polynomial. -/
theorem toPoly_taylor (z₀ : GaussRat) (p : List GaussRat) :
    toPoly (CoeffList.taylor z₀ p) = Polynomial.taylor (toComplex z₀) (toPoly p) := by
  simp [toPoly, Polynomial.taylor_apply, Polynomial.map_comp]

/-- The bound `∑ⱼ (j + k) ‖qⱼ‖ R^j` (with `ConvexAnalysis.GaussRat.normBound` for `‖qⱼ‖`) of
`k Q(h) + h Q'(h)` for `‖h‖ ≤ R`, where `Q` has the coefficient list `q`
(`ConvexAnalysis.GaussRat.norm_eval_le_derivBound`). For the Taylor coefficients
`q = [b₂, b₃, …]` of `f` at `z₀` and `k = 2` it bounds `(f'(z₀ + h) - f'(z₀)) / h`. -/
def derivBound (R : ℚ) : ℕ → List GaussRat → ℚ
  | _, [] => 0
  | k, c :: q => k * normBound c + R * derivBound R (k + 1) q

/-- For `‖h‖ ≤ R`, `‖k Q(h) + h Q'(h)‖ ≤ derivBound R k q`, where `Q = toPoly q`. -/
theorem norm_eval_le_derivBound {R : ℚ} {h : ℂ} (hR : ‖h‖ ≤ R) (q : List GaussRat) (k : ℕ) :
    ‖k * (toPoly q).eval h + h * (toPoly q).derivative.eval h‖ ≤ derivBound R k q := by
  induction q generalizing k with
  | nil => simp [derivBound]
  | cons c q ih =>
    have heq : (k : ℂ) * (toPoly (c :: q)).eval h + h * (toPoly (c :: q)).derivative.eval h =
        k * toComplex c + h * (((k + 1 : ℕ) : ℂ) * (toPoly q).eval h +
          h * (toPoly q).derivative.eval h) := by
      simp only [toPoly_cons, eval_add, eval_C, eval_mul, eval_X, derivative_add, derivative_C,
        derivative_mul, derivative_X, one_mul, zero_add, Nat.cast_add, Nat.cast_one]
      ring
    rw [heq, derivBound]
    push_cast
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_toComplex_le_normBound c) (Nat.cast_nonneg _)
    · rw [norm_mul]
      have := ih (k + 1)
      push_cast at this
      exact mul_le_mul hR this (norm_nonneg _) ((norm_nonneg _).trans hR)

/-! ### The disc test -/

/-- The **radii polynomial test for a root in a disc**: for the polynomial with coefficient list
`p`, a center `z₀`, an approximate inverse `a` of `f'(z₀)` and radii `r ≤ R`, compute the Taylor
coefficients `b₀ = f(z₀)`, `b₁ = f'(z₀)`, `b₂`, … at `z₀`, the bounds
`Z₀ = normBound (1 - a b₁) ≥ ‖1 - a f'(z₀)‖` and
`Z₂ = normBound a · ∑_{j ≥ 2} j ‖b_j‖ R^{j-2}` of the Lipschitz constant of `a f'` at `z₀` on the
disc of radius `R`, and check, in exact rational arithmetic, `0 ≤ r ≤ R`,
`‖a b₀‖ ≤ r - Z₀ r - Z₂ / 2 r²` (by squares) and `Z₀ + Z₂ R < 1`. Soundness:
`ConvexAnalysis.GaussRat.exists_eval_eq_zero_of_rootDiscTest`. -/
def rootDiscTest (p : List GaussRat) (z₀ a : GaussRat) (r R : ℚ) : Bool :=
  match CoeffList.taylor z₀ p with
  | b₀ :: b₁ :: q =>
    let Z₀ := normBound (1 - a * b₁)
    let Z₂ := normBound a * derivBound R 2 q
    let c := r - Z₀ * r - Z₂ / 2 * (r * r)
    decide (0 ≤ r ∧ r ≤ R ∧ 0 ≤ c ∧ QuadraticAlgebra.norm (a * b₀) ≤ c * c ∧ Z₀ + Z₂ * R < 1)
  | _ => false

/-- **A simple root in a disc, by the radii polynomial theorem**: if
`ConvexAnalysis.GaussRat.rootDiscTest p z₀ a r R` succeeds, then the polynomial `f = toPoly p` has
a root `z` with `‖z - z₀‖ ≤ r`, the root is simple (`f'(z) ≠ 0`), and it is the only root with
`‖z - z₀‖ ≤ R`. The theorem behind it is
`ConvexAnalysis.exists_eq_zero_of_radii_polynomial_lipschitz_of_le_deriv` on `ℂ`. -/
theorem exists_eval_eq_zero_of_rootDiscTest {p : List GaussRat} {z₀ a : GaussRat} {r R : ℚ}
    (h : rootDiscTest p z₀ a r R = true) :
    ∃ z ∈ closedBall (toComplex z₀) r, (toPoly p).eval z = 0 ∧
      (toPoly p).derivative.eval z ≠ 0 ∧
      ∀ y ∈ closedBall (toComplex z₀) R, (toPoly p).eval y = 0 → y = z := by
  unfold rootDiscTest at h
  have ht := toPoly_taylor z₀ p
  split at h
  · rename_i b₀ b₁ q hb
    simp only [decide_eq_true_eq] at h
    obtain ⟨hr0, hrR, hc, hY, hZ⟩ := h
    set f := toPoly p
    set Z₀ := normBound (1 - a * b₁)
    set Z₂ := normBound a * derivBound R 2 q
    have hR0 : (0 : ℝ) ≤ R := by exact_mod_cast hr0.trans hrR
    rw [hb, toPoly_cons, toPoly_cons] at ht
    -- `f` and `f'` near `z₀`, from the Taylor coefficients
    have hev : ∀ h : ℂ, f.eval (h + toComplex z₀) =
        toComplex b₀ + h * (toComplex b₁ + h * (toPoly q).eval h) := fun h ↦ by
      rw [← taylor_eval, ← ht]
      simp
    have hder : ∀ h : ℂ, f.derivative.eval (h + toComplex z₀) =
        toComplex b₁ + h * (2 * (toPoly q).eval h + h * (toPoly q).derivative.eval h) :=
      fun h ↦ by
        rw [← taylor_eval, taylor_derivative, ← ht]
        simp only [derivative_add, derivative_C, derivative_mul, derivative_X, eval_add, eval_mul,
          eval_C, eval_X, one_mul, zero_add]
        ring
    have hf0 : f.eval (toComplex z₀) = toComplex b₀ := by simpa using hev 0
    have hf'0 : f.derivative.eval (toComplex z₀) = toComplex b₁ := by simpa using hder 0
    -- the bounds of the radii polynomial theorem
    have hZ₂ : ∀ x ∈ closedBall (toComplex z₀) R,
        ‖toComplex a * (f.derivative.eval x - f.derivative.eval (toComplex z₀))‖ ≤
          (Z₂ : ℝ) * ‖x - toComplex z₀‖ := fun x hx ↦ by
      have hxR : ‖x - toComplex z₀‖ ≤ (R : ℝ) := mem_closedBall_iff_norm.1 hx
      have h2 := norm_eval_le_derivBound hxR q 2
      rw [hf'0, show x = (x - toComplex z₀) + toComplex z₀ by ring, hder, add_sub_cancel_right,
        add_sub_cancel_left, norm_mul, norm_mul]
      simp only [Z₂, Rat.cast_mul]
      push_cast at h2
      calc ‖toComplex a‖ * (‖x - toComplex z₀‖ * ‖2 * (toPoly q).eval (x - toComplex z₀) +
            (x - toComplex z₀) * (toPoly q).derivative.eval (x - toComplex z₀)‖)
          ≤ normBound a * (‖x - toComplex z₀‖ * derivBound R 2 q) := by
            gcongr
            · exact_mod_cast normBound_nonneg a
            · exact norm_toComplex_le_normBound a
        _ = _ := by ring
    have hZ₂0 : (0 : ℝ) ≤ Z₂ := by
      have := (norm_nonneg _).trans (norm_eval_le_derivBound (h := 0) (by simpa using hR0) q 2)
      simp only [Z₂, Rat.cast_mul]
      exact mul_nonneg (by exact_mod_cast normBound_nonneg a) this
    have hZ₀ : ‖1 - toComplex a * f.derivative.eval (toComplex z₀)‖ ≤ (Z₀ : ℝ) := by
      rw [hf'0, ← map_mul, ← map_one toComplex, ← map_sub]
      exact norm_toComplex_le_normBound _
    have hY : ‖toComplex a * f.eval (toComplex z₀)‖ ≤
        ((r - Z₀ * r - Z₂ / 2 * (r * r) : ℚ) : ℝ) := by
      rw [hf0, ← map_mul]
      refine le_of_sq_le_sq ?_ (by exact_mod_cast hc)
      rw [sq_norm_toComplex, sq]
      exact_mod_cast hY
    have hr : ((r - Z₀ * r - Z₂ / 2 * (r * r) : ℚ) : ℝ) + Z₀ * r + Z₂ / 2 * (r : ℝ) ^ 2 ≤ r := by
      push_cast
      linarith
    have hZR : (Z₀ : ℝ) + Z₂ * R < 1 := by exact_mod_cast hZ
    obtain ⟨z, hz, hfz, huniq⟩ := exists_eq_zero_of_radii_polynomial_lipschitz_of_le_deriv
      (fun x _ ↦ (f.hasDerivAt x).hasDerivWithinAt) hY hZ₀ hZ₂ hZ₂0 (by exact_mod_cast hr0)
      (by exact_mod_cast hrR) hr hZR
    refine ⟨z, hz, hfz, fun h0 ↦ ?_, huniq⟩
    -- `‖1 - a f'(z)‖ ≤ Z₀ + Z₂ R < 1`, so `f'(z) ≠ 0`
    have hzR : z ∈ closedBall (toComplex z₀) R :=
      closedBall_subset_closedBall (by exact_mod_cast hrR) hz
    have h1 := hZ₂ z hzR
    rw [h0, zero_sub, mul_neg, norm_neg] at h1
    have h2 : (Z₂ : ℝ) * ‖z - toComplex z₀‖ ≤ Z₂ * R :=
      mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hzR) hZ₂0
    have h3 : (1 : ℝ) ≤ ‖1 - toComplex a * f.derivative.eval (toComplex z₀)‖ +
        ‖toComplex a * f.derivative.eval (toComplex z₀)‖ := by
      simpa using norm_add_le (1 - toComplex a * f.derivative.eval (toComplex z₀))
        (toComplex a * f.derivative.eval (toComplex z₀))
    linarith
  · simp at h

/-- `ConvexAnalysis.GaussRat.exists_eval_eq_zero_of_rootDiscTest` for a polynomial `P` given by
the user, with a proof of `toPoly p = P` (by `simp [GaussRat.toPoly_cons]` and `ring`, say), so
that the conclusion is stated with `P` and `simp` can evaluate it. -/
theorem exists_eval_eq_zero_of_rootDiscTest_of_toPoly_eq {p : List GaussRat} {z₀ a : GaussRat}
    {r R : ℚ} {P : ℂ[X]} (hP : toPoly p = P) (h : rootDiscTest p z₀ a r R = true) :
    ∃ z ∈ closedBall (toComplex z₀) r, P.eval z = 0 ∧ P.derivative.eval z ≠ 0 ∧
      ∀ y ∈ closedBall (toComplex z₀) R, P.eval y = 0 → y = z :=
  hP ▸ exists_eval_eq_zero_of_rootDiscTest h

/-- **A unique root in a disc**: if `ConvexAnalysis.GaussRat.rootDiscTest p z₀ a r R` succeeds,
then `toPoly p` has exactly one root in `closedBall z₀ r`. -/
theorem existsUnique_eval_eq_zero_of_rootDiscTest {p : List GaussRat} {z₀ a : GaussRat}
    {r R : ℚ} (h : rootDiscTest p z₀ a r R = true) :
    ∃! z, z ∈ closedBall (toComplex z₀) r ∧ (toPoly p).eval z = 0 := by
  obtain ⟨z, hz, hfz, -, hu⟩ := exists_eval_eq_zero_of_rootDiscTest h
  have hrR : (r : ℝ) ≤ R := by
    unfold rootDiscTest at h
    split at h
    · simp only [decide_eq_true_eq] at h
      exact_mod_cast h.2.1
    · simp at h
  exact ⟨z, ⟨hz, hfz⟩, fun y hy ↦ hu y (closedBall_subset_closedBall hrR hy.1) hy.2⟩

/-! ### All roots -/

/-- The **test for all roots**: the polynomial with coefficient list `p` has degree at most `n`
(`p` has length at most `n + 1` after its trailing zeros are removed by
`ConvexAnalysis.CoeffList.trim`), `n > 0`, the disc test `ConvexAnalysis.GaussRat.rootDiscTest`
succeeds for each center `c i` with the approximate inverse `a i` and the radius `r i` (as
existence and uniqueness radius), and the discs are disjoint, `(r i + r j)² < ‖c i - c j‖²` for
`i < j`.
Soundness: `ConvexAnalysis.GaussRat.exists_roots_eq_of_rootsTest`. -/
def rootsTest {n : ℕ} (p : List GaussRat) (c a : Fin n → GaussRat) (r : Fin n → ℚ) : Bool :=
  decide (0 < n ∧ (CoeffList.trim p).length ≤ n + 1 ∧
    (∀ i, rootDiscTest p (c i) (a i) (r i) (r i) = true) ∧
    ∀ i j : Fin n, i < j → (r i + r j) * (r i + r j) < QuadraticAlgebra.norm (c i - c j))

/- Trailing zero coefficients are removed before the degree is checked: `z² - 1` with the
coefficient list `[-1, 0, 1, 0]` has its two roots `±1` in discs of radius `1/10`. -/
example : CoeffList.trim ([1, 0, 2, 0, 0] : List ℚ) = [1, 0, 2] := by decide
example :
    rootsTest (n := 2) [-1, 0, 1, 0] ![1, -1] ![⟨1/2, 0⟩, ⟨-1/2, 0⟩] (fun _ ↦ 1/10) = true := by
  decide +kernel

/-- **All roots of a polynomial, each in its own disc**: if
`ConvexAnalysis.GaussRat.rootsTest p c a r` succeeds, then the roots of `toPoly p`, counted with
multiplicity, are `n` distinct points `x i` with `‖x i - c i‖ ≤ r i`, and each is simple
(`f'(x i) ≠ 0`). So `toPoly p` has exactly `n` roots, all simple, one in each disc. -/
theorem exists_roots_eq_of_rootsTest {n : ℕ} {p : List GaussRat} {c a : Fin n → GaussRat}
    {r : Fin n → ℚ} (h : rootsTest p c a r = true) :
    ∃ x : Fin n → ℂ, Injective x ∧ (∀ i, x i ∈ closedBall (toComplex (c i)) (r i)) ∧
      (∀ i, (toPoly p).derivative.eval (x i) ≠ 0) ∧
      (toPoly p).roots = Finset.univ.val.map x ∧
      ∀ z, (toPoly p).eval z = 0 ↔ ∃ i, x i = z := by
  simp only [rootsTest, decide_eq_true_eq] at h
  obtain ⟨hn, hlen, hdisc, hdisj⟩ := h
  choose x hx hfx hf'x hu using fun i ↦ exists_eval_eq_zero_of_rootDiscTest (hdisc i)
  -- the discs are disjoint, so the roots are distinct
  have key : ∀ i j, i < j → x i ≠ x j := fun i j hlt heq ↦ by
    have h1 : ‖toComplex (c i - c j)‖ ≤ r i + r j := by
      rw [map_sub]
      calc ‖toComplex (c i) - toComplex (c j)‖
          ≤ ‖toComplex (c i) - x i‖ + ‖x j - toComplex (c j)‖ := by
            rw [heq]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ r i + r j := by
            rw [norm_sub_rev]
            exact add_le_add (mem_closedBall_iff_norm.1 (hx i))
              (mem_closedBall_iff_norm.1 (hx j))
    have h2 : ‖toComplex (c i - c j)‖ ^ 2 ≤ ((r i : ℝ) + r j) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : ((r i : ℝ) + r j) ^ 2 < ((QuadraticAlgebra.norm (c i - c j) : ℚ) : ℝ) := by
      rw [sq]
      exact_mod_cast hdisj i j hlt
    rw [sq_norm_toComplex] at h2
    linarith
  have hinj : Injective x := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hlt hij
    · exact key j i hlt hij.symm
  -- `n` distinct roots of a nonzero polynomial of degree at most `n` are all its roots
  have hp : toPoly p ≠ 0 := fun h0 ↦ hf'x ⟨0, hn⟩ (by simp [h0])
  have hroots : (toPoly p).roots = Finset.univ.val.map x := by
    set Z := Finset.univ.map ⟨x, hinj⟩
    have hZ : Z.val = Finset.univ.val.map x := Finset.map_val _ _
    have hle : Z.val ≤ (toPoly p).roots := by
      rw [Multiset.le_iff_subset Z.nodup]
      intro z hz
      rw [hZ, Multiset.mem_map] at hz
      obtain ⟨i, -, rfl⟩ := hz
      exact (mem_roots hp).2 (hfx i)
    rw [← hZ]
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    calc Multiset.card (toPoly p).roots ≤ (toPoly p).natDegree := card_roots' _
      _ ≤ n := natDegree_map_le.trans
          (CoeffList.ofCoeffList_trim p ▸ CoeffList.natDegree_ofCoeffList_le hlen)
      _ = Multiset.card Z.val := by simp [Z]
  refine ⟨x, hinj, hx, hf'x, hroots, fun z ↦ ?_⟩
  rw [← IsRoot.def, ← mem_roots hp, hroots]
  simp

/-- `ConvexAnalysis.GaussRat.exists_roots_eq_of_rootsTest` for a polynomial `P` given by the user,
with a proof of `toPoly p = P` (by `simp [GaussRat.toPoly_cons]` and `ring`, say), so that the
conclusion is stated with `P` and `simp` can evaluate it. -/
theorem exists_roots_eq_of_rootsTest_of_toPoly_eq {n : ℕ} {p : List GaussRat}
    {c a : Fin n → GaussRat} {r : Fin n → ℚ} {P : ℂ[X]} (hP : toPoly p = P)
    (h : rootsTest p c a r = true) :
    ∃ x : Fin n → ℂ, Injective x ∧ (∀ i, x i ∈ closedBall (toComplex (c i)) (r i)) ∧
      (∀ i, P.derivative.eval (x i) ≠ 0) ∧ P.roots = Finset.univ.val.map x ∧
      ∀ z, P.eval z = 0 ↔ ∃ i, x i = z :=
  hP ▸ exists_roots_eq_of_rootsTest h

end GaussRat

end ConvexAnalysis
