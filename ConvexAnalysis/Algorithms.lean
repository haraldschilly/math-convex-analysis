/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Gradient
public import ConvexAnalysis.Prox
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# First-order methods

Rates of convergence in the function values for the basic first-order methods of convex
optimization on a real Hilbert space `H`: gradient descent, the proximal gradient method (ISTA),
the proximal point method, FISTA and the subgradient method. The smooth part is a convex
`f : H → ℝ` with an `L`-Lipschitz gradient, the nonsmooth part a proper lower semicontinuous
convex `g : H → EReal`.

## Main definitions

* `ConvexAnalysis.proxGradStep f' g γ x`: the proximal gradient (forward–backward) step
  `prox_{γ g} (x - γ f' x)` with step size `γ`.

## Main statements

For a convex `f : H → ℝ` with an `L`-Lipschitz gradient `f'` (`L`-smooth) and a step
`0 < γ ≤ 1 / L` (written `γ L ≤ 1`):

* `ConvexAnalysis.descent_lemma`: `f y ≤ f x + ⟪f' x, y - x⟫ + L / 2 ‖y - x‖²`.
* `ConvexAnalysis.proxGradStep_le`: the fundamental inequality of the proximal gradient step
  `x⁺ = prox_{γ g} (x - γ f' x)`: `F x⁺ ≤ F y + (‖x - y‖² - ‖x⁺ - y‖²) / (2 γ)` for `F = f + g` and
  every `y` in the domain of `g`. `ConvexAnalysis.proxGradStep_le_linearization` is the form without
  convexity of `f`; it gives sufficient decrease (`ConvexAnalysis.proxGradStep_le_self`). Fejér
  monotonicity (`ConvexAnalysis.proxGradStep_norm_sub_le`) and, for `μ`-strongly convex `f`, the
  one-step contraction `‖x⁺ - x⋆‖² ≤ (1 - γ μ) ‖x - x⋆‖²`
  (`ConvexAnalysis.proxGradStep_norm_sub_sq_le_of_strongConvexOn`) follow; iterated, the iterates
  converge linearly, `‖x N - x⋆‖² ≤ (1 - γ μ)ᴺ ‖x 0 - x⋆‖²`
  (`ConvexAnalysis.ista_norm_sub_sq_le_of_strongConvexOn`).
* `ConvexAnalysis.ista_rate`: the **proximal gradient method** (ISTA) satisfies
  `F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 γ (N + 1))`, for `γ = 1 / L` the bound
  `L ‖x 0 - y‖² / (2 (N + 1))`; `ConvexAnalysis.ista_rate_coe` for real-valued `g`.
* `ConvexAnalysis.gradientDescent_rate`: **gradient descent** with step `γ`,
  `f (x (N + 1)) - f y ≤ ‖x 0 - y‖² / (2 γ (N + 1))` (the case `g = 0`; the proximal gradient
  step with `g = 0` is the gradient step, `ConvexAnalysis.proxGradStep_zero`).
* `ConvexAnalysis.proximalPoint_rate`: the **proximal point method** with step `γ`,
  `g (x (N + 1)) - g y ≤ ‖x 0 - y‖² / (2 γ (N + 1))` (the case `f = 0`, `L = 0`).
* `ConvexAnalysis.fista_rate`: **FISTA** with step `1 / L`,
  `F (x (N + 1)) - F x⋆ ≤ L ‖x 0 - x⋆‖² / (2 t N²)` for momentum weights with
  `t (k + 1)² - t (k + 1) ≤ t k²`, from the decrease of a Lyapunov function
  (`ConvexAnalysis.fista_lyapunov_succ_le`, `ConvexAnalysis.fista_lyapunov_le`). This is `O(1 / k²)`
  for the Beck–Teboulle weights (`ConvexAnalysis.fista_rate_beckTeboulle`) and for
  `t k = (k + a) / a`, `a ≥ 2`, that is the momentum `k / (k + a + 1)`
  (`ConvexAnalysis.fista_rate_of_linear`; `ConvexAnalysis.fista_rate_of_linear_two` for `a = 2`).
* `ConvexAnalysis.fista_rate_of_sq_sub_eq`: **FISTA against any comparison point**: if
  `t (k + 1)² - t (k + 1) = t k²`, then `F (x (N + 1)) - F z ≤ L ‖x 0 - z‖² / (2 t N²)` for every
  `z` in the domain of `g`, with no minimizer (`ConvexAnalysis.fista_lyapunov_succ_le_of_sq_sub_eq`,
  `ConvexAnalysis.fista_lyapunov_le_of_sq_sub_eq`); for the Beck–Teboulle weights, which are at
  least `1` (`ConvexAnalysis.one_le_beckTeboulle`),
  `F (x (N + 1)) - F z ≤ 2 L ‖x 0 - z‖² / (N + 2)²`
  (`ConvexAnalysis.fista_rate_beckTeboulle_of_mem_dom`).
* `ConvexAnalysis.acceleratedGradient_rate`: the **accelerated gradient method**, FISTA with
  `g = 0`, `f (x (N + 1)) - f z ≤ 2 L ‖x 0 - z‖² / (N + 2)²` for every `z`.
* `ConvexAnalysis.subgradientMethod_le` and its corollaries: the **subgradient method**
  `x (k + 1) = x k - t k • u k` with `u k ∈ ∂f (x k)`, `‖u k‖ ≤ G`: the best iterate satisfies
  `f (x k) - f y ≤ (‖x 0 - y‖² + G² ∑ t k²) / (2 ∑ t k)`; constant and diminishing step sizes.

In the rates for ISTA, gradient descent, the proximal point method and the subgradient method the
comparison point `y` is arbitrary; for a minimizer they are the usual rates for `F - min F`. FISTA
with weights `t (k + 1)² - t (k + 1) ≤ t k²`, Fejér monotonicity and the linear rate need a
minimizer `x⋆`, given as `IsMinOn (fun w ↦ (f w : EReal) + g w) univ x⋆`; FISTA with
`t (k + 1)² - t (k + 1) = t k²` does not. The rates compare finite values: they take `g y = s`
and give `g (x (N + 1)) = r`, both real.

Gradient descent with steps in `(0, 2 / L)`, which needs cocoercivity (Baillon–Haddad), is in
`Cocoercive.lean`; convergence of the iterates (weak in Hilbert space, in norm in finite
dimension) is in `IterateConvergence.lean`.

## Implementation notes

The step is parameterized by its size `γ`, like the gradient step `x - γ f' x` and the proximal
point step `prox_{γ g} x` here and in [BC, Chapter 28][BC]. The results for ISTA, gradient descent
and the proximal point method hold for every `0 < γ ≤ 1 / L`, also for `L = 0`; FISTA is stated
with the step `1 / L`, that is `proxGradStep f' g L⁻¹`, as in [Beck, Theorem 10.34][Beck] and
[BM]. In names, ISTA (`ista_`) is the proximal gradient method with a step `0 < γ ≤ 1 / L`; the
same iteration with steps up to `2 / L`, which needs cocoercivity, is called forward–backward
(`forwardBackward_`, in `Cocoercive.lean` and `IterateConvergence.lean`).

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Lemma 2.64, Theorems 18.15 and 28.1.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Lemmas 5.7 and 8.24,
  Theorem 8.25, Chapter 10 (Theorems 10.16, 10.21, 10.23, 10.28, 10.29 and 10.34). Beck works in
  finite-dimensional Euclidean spaces, the library in Hilbert spaces.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Lemma 1.2.3.
* [H. H. Bauschke, W. M. Moursi, *Understanding FISTA's weak convergence: A step-by-step
  introduction to the 2025 milestone*][BM], arXiv:2601.15398 (2026).
* [A. Beck, M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*][BeckTeboulle2009], SIAM J. Imaging Sci. 2 (2009), 183–202.
* [O. Güler, *On the convergence of the proximal point algorithm for convex
  minimization*][Guler1991], SIAM J. Control Optim. 29 (1991), 403–419.

## Tags

first-order methods, gradient descent, proximal gradient method, ISTA, FISTA, proximal point
method, subgradient method, descent lemma, rate of convergence
-/

@[expose] public section

open Set Filter Topology Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `a` decreases and `a k ≤ c k - c (k + 1)` with `c ≥ 0`, then `(N + 1) a N ≤ c 0`. -/
private theorem telescope_bound {a c : ℕ → ℝ} (ha : ∀ k, a (k + 1) ≤ a k)
    (hac : ∀ k, a k ≤ c k - c (k + 1)) (hc : ∀ k, 0 ≤ c k) (N : ℕ) :
    (N + 1) * a N ≤ c 0 := by
  have hsum : ∀ M, ∑ k ∈ range M, a k ≤ c 0 - c M := fun M ↦
    (sum_le_sum fun k _ ↦ hac k).trans_eq (sum_range_sub' c M)
  have hanti : Antitone a := antitone_nat_of_succ_le ha
  have h1 : ∑ k ∈ range (N + 1), a N ≤ ∑ k ∈ range (N + 1), a k :=
    sum_le_sum fun k hk ↦ hanti (Nat.lt_succ_iff.1 (mem_range.1 hk))
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  push_cast at h1
  linarith [hsum (N + 1), hc (N + 1)]

section Smooth

variable [CompleteSpace H] {f : H → ℝ} {f' : H → H} {L : ℝ}

/-- **Descent lemma** [Beck, Lemma 5.7][Beck], [BC, Lemma 2.64][BC], (1.2.11) in
[Nesterov, Lemma 1.2.3][Nesterov]: for `f` with an `L`-Lipschitz
gradient `f'`, `f y ≤ f x + ⟪f' x, y - x⟫ + L / 2 ‖y - x‖²`. No convexity is needed; for convex `f`
this is one of the equivalent conditions of [BC, Theorem 18.15][BC]. -/
theorem descent_lemma (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (x y : H) :
    f y ≤ f x + ⟪f' x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x
  set φ : ℝ → ℝ := fun t ↦ f (x + t • d) - t * ⟪f' x, d⟫_ℝ - L / 2 * t ^ 2 * ‖d‖ ^ 2
  have hφ' : ∀ t, HasDerivAt φ (⟪f' (x + t • d), d⟫_ℝ - ⟪f' x, d⟫_ℝ - L * t * ‖d‖ ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have h2 := (hf' (x + t • d)).hasFDerivAt.comp_hasDerivAt t h1
    rw [InnerProductSpace.toDual_apply_apply] at h2
    have h3 : HasDerivAt (fun t : ℝ ↦ t * ⟪f' x, d⟫_ℝ) ⟪f' x, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪f' x, d⟫_ℝ
    have h4 : HasDerivAt (fun t : ℝ ↦ L / 2 * t ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      convert this using 1
      push_cast
      ring
    exact (h2.sub h3).sub h4
  have hanti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hφ' t).continuousAt.continuousWithinAt) (fun t _ ↦ (hφ' t).hasDerivWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1 := real_inner_le_norm (f' (x + t • d) - f' x) d
    have h2 := hL (x + t • d) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at h2
    rw [← inner_sub_left]
    nlinarith [norm_nonneg d, norm_nonneg (f' (x + t • d) - f' x)]
  have h := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, zero_mul, sub_zero, one_smul, one_mul, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  rw [show x + d = y by simp [d]] at h
  linarith

/-- The **proximal gradient step** (forward–backward step) with step size `γ`,
`x⁺ = prox_{γ g} (x - γ f' x)` [BC, Chapter 28][BC], [Beck, Chapter 10][Beck]. -/
noncomputable def proxGradStep (f' : H → H) (g : H → EReal) (γ : ℝ) (x : H) : H :=
  prox (fun y ↦ (γ : EReal) * g y) (x - γ • f' x)

omit [CompleteSpace H] in
/-- The proximal gradient step with `g = 0` is the gradient step `x - γ f' x`. -/
theorem proxGradStep_zero (f' : H → H) (γ : ℝ) (x : H) :
    proxGradStep f' 0 γ x = x - γ • f' x := by
  have h0 : (fun w ↦ (γ : EReal) * (0 : H → EReal) w) = 0 := by
    funext w
    simp
  rw [proxGradStep, h0]
  refine HasSubgradientAt.prox_eq ?_
  rw [sub_self, ← mem_subdifferential, subdifferential_zero]
  exact mem_singleton _

variable {g : H → EReal} {γ : ℝ}

/-- The proximal gradient step lies in the domain of `g`: `g x⁺` is finite. -/
theorem exists_coe_proxGradStep (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) (f' : H → H) (x : H) :
    ∃ r : ℝ, g (proxGradStep f' g γ x) = r :=
  ((hg.prox_const_mul_eq_iff hglsc hgp hγ).1 rfl).exists_coe

/-- **Fundamental inequality of the proximal gradient step** [Beck, Theorem 10.16][Beck] (with the
roles of `x` and `y` exchanged, and `L = 1 / γ`), with no convexity of `f`: for `f` with an
`L`-Lipschitz gradient `f'`, a proper lower semicontinuous convex `g`, a step `0 < γ ≤ 1 / L` and
every `y` with `g y = s` finite, the step `x⁺` has `g x⁺ = r` finite and
`f x⁺ + r ≤ f x + ⟪f' x, y - x⟫ + s + (‖x - y‖² - ‖x⁺ - y‖²) / (2 γ)`. -/
theorem proxGradStep_le_linearization (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 1) (x : H)
    {y : H} {s : ℝ} (hy : g y = s) :
    ∃ r : ℝ, g (proxGradStep f' g γ x) = r ∧
      f (proxGradStep f' g γ x) + r ≤ f x + ⟪f' x, y - x⟫_ℝ + s +
        (‖x - y‖ ^ 2 - ‖proxGradStep f' g γ x - y‖ ^ 2) / (2 * γ) := by
  set p := proxGradStep f' g γ x
  -- the prox optimality condition: `(x - γ f' x - p) / γ ∈ ∂g p`
  have hsub : HasSubgradientAt g (γ⁻¹ • (x - γ • f' x - p)) p :=
    (hg.prox_const_mul_eq_iff hglsc hgp hγ).1 rfl
  obtain ⟨r, hr⟩ := hsub.exists_coe
  refine ⟨r, hr, ?_⟩
  have h1 := (hasSubgradientAt_iff_of_eq_coe hr).1 hsub y
  rw [hy, EReal.coe_le_coe_iff] at h1
  have h2 := descent_lemma hf' hL x p
  -- expand the inner products
  have e1 : ⟪y - p, γ⁻¹ • (x - γ • f' x - p)⟫_ℝ =
      γ⁻¹ * ⟪y - p, x - p⟫_ℝ - ⟪y - p, f' x⟫_ℝ := by
    rw [real_inner_smul_right, show x - γ • f' x - p = (x - p) - γ • f' x by abel,
      inner_sub_right, real_inner_smul_right, mul_sub, ← mul_assoc, inv_mul_cancel₀ hγ.ne',
      one_mul]
  have e2 : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * ⟪x - p, p - y⟫_ℝ + ‖p - y‖ ^ 2 := by
    rw [show x - y = (x - p) + (p - y) by abel, norm_add_sq_real]
  have e3 : ⟪y - p, x - p⟫_ℝ = -⟪x - p, p - y⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have e4 : ⟪f' x, p - x⟫_ℝ + ⟪y - p, f' x⟫_ℝ = ⟪y - x, f' x⟫_ℝ := by
    rw [← real_inner_comm (f' x) (p - x), ← inner_add_left]
    congr 1
    abel
  have e5 : ⟪f' x, y - x⟫_ℝ = ⟪y - x, f' x⟫_ℝ := real_inner_comm _ _
  rw [norm_sub_rev p x] at h2
  rw [e1] at h1
  -- multiply by `γ`, and use `γ L ≤ 1`
  have h1' := mul_le_mul_of_nonneg_left h1 hγ.le
  rw [mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at h1'
  have h2' := mul_le_mul_of_nonneg_left h2 hγ.le
  have h3 : γ * (L / 2 * ‖x - p‖ ^ 2) ≤ ‖x - p‖ ^ 2 / 2 := by
    nlinarith [sq_nonneg ‖x - p‖]
  rw [add_div' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

/-- **Fundamental inequality of the proximal gradient step**: for convex `f` with an `L`-Lipschitz
gradient `f'`, a proper lower semicontinuous convex `g`, a step `0 < γ ≤ 1 / L` and every `y` with
`g y = s` finite, the step `x⁺` has `g x⁺ = r` finite and
`f x⁺ + r ≤ f y + s + (‖x - y‖² - ‖x⁺ - y‖²) / (2 γ)`. This is [Beck, Theorem 10.16][Beck] with
the linearization error dropped by convexity, as in the proof of [Beck, Theorem 10.21][Beck]. -/
theorem proxGradStep_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 1) (x : H)
    {y : H} {s : ℝ} (hy : g y = s) :
    ∃ r : ℝ, g (proxGradStep f' g γ x) = r ∧
      f (proxGradStep f' g γ x) + r ≤
        f y + s + (‖x - y‖ ^ 2 - ‖proxGradStep f' g γ x - y‖ ^ 2) / (2 * γ) := by
  obtain ⟨r, hr, h⟩ := proxGradStep_le_linearization hf' hL hg hglsc hgp hγ hγL x hy
  refine ⟨r, hr, ?_⟩
  have h3 := (hasSubgradientAt_coe_iff.1 (hasSubgradientAt_coe_of_hasGradientAt hf (hf' x))) y
  rw [real_inner_comm] at h3
  linarith

/-- **Sufficient decrease** of the proximal gradient step with a step `0 < γ ≤ 1 / L`:
`F x⁺ ≤ F x - ‖x⁺ - x‖² / (2 γ)` for `F = f + g`, with no convexity of `f`
[Beck, Corollary 10.18][Beck]. -/
theorem proxGradStep_le_self (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 1) {x : H}
    {s : ℝ} (hx : g x = s) :
    ∃ r : ℝ, g (proxGradStep f' g γ x) = r ∧
      f (proxGradStep f' g γ x) + r ≤ f x + s - ‖proxGradStep f' g γ x - x‖ ^ 2 / (2 * γ) := by
  obtain ⟨r, hr, h⟩ := proxGradStep_le_linearization hf' hL hg hglsc hgp hγ hγL x hx
  refine ⟨r, hr, ?_⟩
  simp only [sub_self, inner_zero_right, add_zero, norm_zero] at h
  have e : (0 ^ 2 - ‖proxGradStep f' g γ x - x‖ ^ 2) / (2 * γ) =
      -(‖proxGradStep f' g γ x - x‖ ^ 2 / (2 * γ)) := by ring
  linarith

/-- The gradient inequality of a `μ`-strongly convex `f`:
`f x + ⟪f' x, y - x⟫ + μ / 2 ‖y - x‖² ≤ f y`. -/
theorem le_of_strongConvexOn {μ : ℝ} (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (x y : H) :
    f x + ⟪f' x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hc := strongConvexOn_iff_convex.1 hf
  have hq : ∀ z, HasGradientAt (fun w : H ↦ μ / (2 : ℝ) * ‖w‖ ^ 2) (μ • z) z := by
    intro z
    have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (μ / 2)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h using 1
    ext w
    simp [innerSL_apply_apply]
    ring
  have hd : HasGradientAt (fun w ↦ f w - μ / (2 : ℝ) * ‖w‖ ^ 2) (f' x - μ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact (hf' x).hasFDerivAt.sub (hq x).hasFDerivAt
  have hg := hasSubgradientAt_coe_of_hasGradientAt hc hd
  have := (hasSubgradientAt_coe_iff.1 hg) y
  rw [inner_sub_right, real_inner_smul_right] at this
  have e : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real]
  rw [inner_sub_left y x x, real_inner_self_eq_norm_sq, real_inner_comm (f' x) (y - x)] at this
  rw [e]
  linarith

/-- **Contraction of the proximal gradient step** for a `μ`-strongly convex `f`
[Beck, Theorem 10.29 (a)][Beck] (one step, there with `γ = 1 / L`): for a step `0 < γ ≤ 1 / L`
and a minimizer `x⋆` of `F = f + g`, `‖x⁺ - x⋆‖² ≤ (1 - γ μ) ‖x - x⋆‖²`. -/
theorem proxGradStep_norm_sub_sq_le_of_strongConvexOn {μ : ℝ} (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hγL : γ * L ≤ 1) (x : H) {xs : H} (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ‖proxGradStep f' g γ x - xs‖ ^ 2 ≤ (1 - γ * μ) * ‖x - xs‖ ^ 2 := by
  obtain ⟨s, hs, hmin⟩ := hgp.isMinOn_coe_add_iff.1 hxs
  obtain ⟨r, hr, h⟩ := proxGradStep_le_linearization hf' hL hg hglsc hgp hγ hγL x hs
  have h1 := le_of_strongConvexOn hf hf' x xs
  have h2 := hmin _ _ hr
  rw [norm_sub_rev xs x] at h1
  -- `μ / 2 ‖x - x⋆‖² ≤ (‖x - x⋆‖² - ‖x⁺ - x⋆‖²) / (2 γ)`
  have h3 : μ / 2 * ‖x - xs‖ ^ 2 ≤
      (‖x - xs‖ ^ 2 - ‖proxGradStep f' g γ x - xs‖ ^ 2) / (2 * γ) := by
    linarith
  rw [le_div_iff₀ (by positivity)] at h3
  nlinarith

/-- **Fejér monotonicity** of the proximal gradient step with a step `0 < γ ≤ 1 / L`, with respect
to a minimizer `x⋆` of `F = f + g`: `‖x⁺ - x⋆‖ ≤ ‖x - x⋆‖`, the case `μ = 0` of the contraction
[Beck, Theorem 10.23][Beck]. By the Baillon–Haddad theorem, the iterates are Fejér monotone also
for steps `γ ≤ 2 / L` (`ConvexAnalysis.forwardBackward_norm_sub_le`). -/
theorem proxGradStep_norm_sub_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 1) (x : H)
    {xs : H} (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) :
    ‖proxGradStep f' g γ x - xs‖ ≤ ‖x - xs‖ := by
  have h := proxGradStep_norm_sub_sq_le_of_strongConvexOn (strongConvexOn_zero.2 hf) hf' hL
    hg hglsc hgp hγ hγL x hxs
  rw [mul_zero, sub_zero, one_mul] at h
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h

/-- **Linear convergence of the proximal gradient method** for a `μ`-strongly convex `f`
[Beck, Theorem 10.29 (a)][Beck] (there with `γ = 1 / L`): for a step `0 < γ ≤ 1 / L`,
`x (k + 1) = prox_{γ g} (x k - γ f' (x k))` and a minimizer `x⋆` of `F = f + g`,
`‖x N - x⋆‖² ≤ (1 - γ μ)ᴺ ‖x 0 - x⋆‖²`. -/
theorem ista_norm_sub_sq_le_of_strongConvexOn {μ : ℝ} (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ)
    (hγL : γ * L ≤ 1) {x : ℕ → H} (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {xs : H}
    (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ‖x N - xs‖ ^ 2 ≤ (1 - γ * μ) ^ N * ‖x 0 - xs‖ ^ 2 := by
  set q := 1 - γ * μ
  have hstep : ∀ k, ‖x (k + 1) - xs‖ ^ 2 ≤ q * ‖x k - xs‖ ^ 2 := fun k ↦ by
    rw [hx k]
    exact proxGradStep_norm_sub_sq_le_of_strongConvexOn hf hf' hL hg hglsc hgp hγ hγL _ hxs
  rcases le_or_gt 0 q with hq | hq
  · induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ q N, mul_comm (q ^ N) q, mul_assoc]
      exact (hstep N).trans (mul_le_mul_of_nonneg_left ih hq)
  · -- `q < 0` forces `x 0 = x⋆`, and then all iterates are `x⋆`
    have h0 : ‖x 0 - xs‖ ^ 2 = 0 := by
      nlinarith [hstep 0, sq_nonneg ‖x 1 - xs‖, sq_nonneg ‖x 0 - xs‖]
    have hN : ‖x N - xs‖ ^ 2 = 0 := by
      induction N with
      | zero => exact h0
      | succ N ih => nlinarith [hstep N, sq_nonneg ‖x (N + 1) - xs‖]
    rw [hN, h0, mul_zero]

/-- **Rate of the proximal gradient method** (ISTA) [Beck, Theorem 10.21][Beck] (there with the
step `1 / L̄`, `L̄ ≥ L`): for a step `0 < γ ≤ 1 / L`, the iteration
`x (k + 1) = prox_{γ g} (x k - γ f' (x k))` and any `y` with `g y = s` finite,
`f (x (N + 1)) + g (x (N + 1)) - (f y + s) ≤ ‖x 0 - y‖² / (2 γ (N + 1))`. Beck states it for a
minimizer `y`; here `y` is any point of the domain of `g`. -/
theorem ista_rate (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) (hγL : γ * L ≤ 1) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = proxGradStep f' g γ (x k)) {y : H} {s : ℝ} (hy : g y = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f y + s) ≤ ‖x 0 - y‖ ^ 2 / (2 * γ * (N + 1)) := by
  have hstep := fun k ↦ proxGradStep_le hf hf' hL hg hglsc hgp hγ hγL (x k) hy
  choose r hr hle using hstep
  -- `r k` is the value of `g` at `x (k + 1)`
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  set a : ℕ → ℝ := fun k ↦ f (x (k + 1)) + r k - (f y + s)
  set c : ℕ → ℝ := fun k ↦ ‖x k - y‖ ^ 2 / (2 * γ)
  have hac : ∀ k, a k ≤ c k - c (k + 1) := by
    intro k
    have := hle k
    rw [← hx k] at this
    simp only [a, c]
    rw [← sub_div]
    linarith
  have ha : ∀ k, a (k + 1) ≤ a k := by
    intro k
    obtain ⟨r', hr', hle'⟩ := proxGradStep_le_self hf' hL hg hglsc hgp hγ hγL (hrk k)
    rw [← hx (k + 1)] at hr' hle'
    rw [EReal.coe_injective (hr'.symm.trans (hrk (k + 1)))] at hle'
    simp only [a]
    have : 0 ≤ ‖x (k + 1 + 1) - x (k + 1)‖ ^ 2 / (2 * γ) := by positivity
    linarith
  have hc : ∀ k, 0 ≤ c k := fun k ↦ by positivity
  have h := telescope_bound ha hac hc N
  refine ⟨r N, hrk N, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  simp only [a, c] at h
  have e : ‖x 0 - y‖ ^ 2 / (2 * γ) * (2 * γ) = ‖x 0 - y‖ ^ 2 := div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- ISTA for a real-valued convex `g` (such as `λ ‖·‖₁`), with no `EReal` in the statement: for a
step `0 < γ ≤ 1 / L`,
`f (x (N + 1)) + g (x (N + 1)) - (f y + g y) ≤ ‖x 0 - y‖² / (2 γ (N + 1))`. -/
theorem ista_rate_coe (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {g : H → ℝ} (hg : ConvexOn ℝ univ g)
    (hglsc : LowerSemicontinuous g) (hγ : 0 < γ) (hγL : γ * L ≤ 1) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = proxGradStep f' (fun z ↦ (g z : EReal)) γ (x k)) (y : H) (N : ℕ) :
    f (x (N + 1)) + g (x (N + 1)) - (f y + g y) ≤ ‖x 0 - y‖ ^ 2 / (2 * γ * (N + 1)) := by
  obtain ⟨r, hr, h⟩ := ista_rate hf hf' hL (convexFun_coe_iff.2 hg)
    (continuous_coe_real_ereal.comp_lowerSemicontinuous hglsc EReal.coe_strictMono.monotone)
    ⟨fun _ ↦ EReal.bot_lt_coe _, y, EReal.coe_lt_top _⟩ hγ hγL hx (y := y) rfl N
  rw [EReal.coe_eq_coe_iff.1 hr]
  exact h

/-- **Rate of gradient descent** with a step `0 < γ ≤ 1 / L`, [Beck, Theorem 10.21][Beck] with
`g = 0`: for convex `f` with an `L`-Lipschitz gradient and `x (k + 1) = x k - γ f' (x k)`,
`f (x (N + 1)) - f y ≤ ‖x 0 - y‖² / (2 γ (N + 1))` for every `y`. -/
theorem gradientDescent_rate (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L ≤ 1) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = x k - γ • f' (x k)) (y : H) (N : ℕ) :
    f (x (N + 1)) - f y ≤ ‖x 0 - y‖ ^ 2 / (2 * γ * (N + 1)) := by
  obtain ⟨r, hr, h⟩ := ista_rate hf hf' hL convexFun_zero lowerSemicontinuous_const
    ⟨fun _ ↦ EReal.bot_lt_zero, 0, EReal.zero_lt_top⟩ hγ hγL
    (fun k ↦ (hx k).trans (proxGradStep_zero f' γ _).symm) (y := y) (s := 0) (by simp) N
  have hr0 : r = 0 := by simpa using hr.symm
  rw [hr0] at h
  linarith

/-- **Rate of the proximal point method** [Güler][Guler1991], [Beck, Theorem 10.28 (a)][Beck] (the
method is [BC, Theorem 28.1][BC], which has no rate): for a proper lower semicontinuous convex `g`,
a step `γ > 0` and
`x (k + 1) = prox_{γ g} (x k)`, `g (x (N + 1)) - g y ≤ ‖x 0 - y‖² / (2 γ (N + 1))` for every `y`
with `g y = s` finite. This is ISTA with `f = 0`, whose gradient is `0`-Lipschitz. -/
theorem proximalPoint_rate (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g)
    (hγ : 0 < γ) {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = prox (fun w ↦ (γ : EReal) * g w) (x k)) {y : H} {s : ℝ}
    (hy : g y = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧ r - s ≤ ‖x 0 - y‖ ^ 2 / (2 * γ * (N + 1)) := by
  obtain ⟨r, hr, h⟩ := ista_rate (f := fun _ ↦ (0 : ℝ)) (f' := fun _ ↦ 0) (L := 0) (x := x)
    (convexOn_const 0 convex_univ) (fun z ↦ hasGradientAt_const z (0 : ℝ)) (fun _ _ ↦ by simp)
    hg hglsc hgp hγ (by simp) (fun k ↦ by rw [hx k]; simp [proxGradStep]) hy N
  exact ⟨r, hr, by linarith⟩

/-- The fundamental inequality for the step `1 / L`, the form used for FISTA. -/
private theorem proxGradStep_inv_le (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (x : H) {y : H}
    {s : ℝ} (hy : g y = s) :
    ∃ r : ℝ, g (proxGradStep f' g L⁻¹ x) = r ∧
      f (proxGradStep f' g L⁻¹ x) + r ≤
        f y + s + L / 2 * (‖x - y‖ ^ 2 - ‖proxGradStep f' g L⁻¹ x - y‖ ^ 2) := by
  obtain ⟨r, hr, h⟩ := proxGradStep_le hf hf' hL hg hglsc hgp (inv_pos.2 hL0)
    (inv_mul_cancel₀ hL0.ne').le x hy
  refine ⟨r, hr, h.trans_eq ?_⟩
  field_simp

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A minimizer `z` of `f + g` with `g z = s` finite has `f z + s ≤ f w + r` whenever `g w = r`. -/
private theorem add_le_add_of_isMinOn {z : H}
    (h : IsMinOn (fun w ↦ (f w : EReal) + g w) univ z) {s : ℝ} (hs : g z = s) {w : H} {r : ℝ}
    (hw : g w = r) : f z + s ≤ f w + r := by
  have h1 := isMinOn_iff.1 h w (mem_univ w)
  rwa [hs, hw, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1

/-- The step of the Lyapunov argument for FISTA, for any comparison point `xs` with `g xs = s`
finite: the energy decreases as soon as `(t (k + 1)² - t (k + 1)) v ≤ t k² v` for the gap
`v = F (x (k + 1)) - F xs`. A minimizer gives `v ≥ 0`, equal weights give equality. -/
private theorem fista_lyapunov_succ_le_aux (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H}
    {t : ℕ → ℝ} (ht1 : ∀ k, 1 ≤ t k) (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s) (k : ℕ)
    (hv : (t (k + 1) ^ 2 - t (k + 1)) * (f (x (k + 1)) + r k - (f xs + s)) ≤
      t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s))) :
    t (k + 1) ^ 2 * (f (x (k + 2)) + r (k + 1) - (f xs + s)) +
        L / 2 * ‖t (k + 1) • x (k + 2) - (t (k + 1) - 1) • x (k + 1) - xs‖ ^ 2 ≤
      t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 := by
  have hx' : x (k + 2) = proxGradStep f' g L⁻¹ (y (k + 1)) := hx (k + 1)
  have hr' : g (x (k + 2)) = r (k + 1) := hr (k + 1)
  set T := t (k + 1)
  have hT : 0 < T := lt_of_lt_of_le one_pos (ht1 (k + 1))
  set θ := T⁻¹
  have hθ0 : 0 ≤ θ := inv_nonneg.2 hT.le
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (ht1 (k + 1))
  have hTθ : T * θ = 1 := mul_inv_cancel₀ hT.ne'
  set z := (1 - θ) • x (k + 1) + θ • xs
  -- `F z ≤ (1 - θ) F (x (k + 1)) + θ F x⋆`
  have hgz := hg.apply_smul_add_smul_le (hr k).le hs.le (sub_nonneg.2 hθ1) hθ0
    (sub_add_cancel 1 θ)
  obtain ⟨sz, hsz⟩ : ∃ sz : ℝ, g z = sz :=
    ⟨_, (EReal.coe_toReal (hgz.trans_lt (EReal.coe_lt_top _)).ne (hgp.ne_bot z)).symm⟩
  rw [hsz, EReal.coe_le_coe_iff] at hgz
  have hfz := hf.2 (mem_univ (x (k + 1))) (mem_univ xs) (sub_nonneg.2 hθ1) hθ0
    (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at hfz
  -- the fundamental inequality of the step from `y (k + 1)`, compared with `z`
  obtain ⟨r', hr'', hle⟩ := proxGradStep_inv_le hf hf' hL0 hL hg hglsc hgp (y (k + 1)) hsz
  rw [← hx'] at hr'' hle
  rw [EReal.coe_injective (hr''.symm.trans hr')] at hle
  -- `T (y (k + 1) - z)` and `T (x (k + 2) - z)` are the vectors of the two energies
  have hTc : T * ((t k - 1) / T) = t k - 1 := mul_div_cancel₀ _ hT.ne'
  have hA : T ^ 2 * ‖y (k + 1) - z‖ ^ 2 = ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 := by
    have e : T • (y (k + 1) - z) = t k • x (k + 1) - (t k - 1) • x k - xs := by
      rw [hy k]
      linear_combination (norm := module) hTc • (x (k + 1) - x k) + hTθ • (x (k + 1) - xs)
    rw [← e, norm_smul, Real.norm_of_nonneg hT.le, mul_pow]
  have hB : T ^ 2 * ‖x (k + 2) - z‖ ^ 2 = ‖T • x (k + 2) - (T - 1) • x (k + 1) - xs‖ ^ 2 := by
    have e : T • (x (k + 2) - z) = T • x (k + 2) - (T - 1) • x (k + 1) - xs := by
      linear_combination (norm := module) hTθ • (x (k + 1) - xs)
    rw [← e, norm_smul, Real.norm_of_nonneg hT.le, mul_pow]
  have hT2θ : T ^ 2 * θ = T := by rw [sq, mul_assoc, hTθ, mul_one]
  have m1 := mul_le_mul_of_nonneg_left hle (sq_nonneg T)
  have m3 := hv
  have hcomb : f z + sz ≤ (1 - θ) * (f (x (k + 1)) + r k) + θ * (f xs + s) := by linarith
  have m2 := mul_le_mul_of_nonneg_left hcomb (sq_nonneg T)
  have e3 : T ^ 2 * ((1 - θ) * (f (x (k + 1)) + r k) + θ * (f xs + s)) =
      (T ^ 2 - T) * (f (x (k + 1)) + r k) + T * (f xs + s) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, hT2θ]
  have e4 : T ^ 2 * (f z + sz + L / 2 * (‖y (k + 1) - z‖ ^ 2 - ‖x (k + 2) - z‖ ^ 2)) =
      T ^ 2 * (f z + sz) + L / 2 * (‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 -
        ‖T • x (k + 2) - (T - 1) • x (k + 1) - xs‖ ^ 2) := by
    rw [← hA, ← hB]
    ring
  linarith

/-- **The Lyapunov function of FISTA decreases** (implicit in [Beck–Teboulle][BeckTeboulle2009];
[BM, Fact 2.2][BM]): for the iteration of `fista_rate` with momentum weights `t k ≥ 1`,
`t (k + 1)² - t (k + 1) ≤ t k²`, a minimizer `x⋆` of `F = f + g` and `r k = g (x (k + 1))`, the
energy `t k² (F (x (k + 1)) - F x⋆) + L / 2 ‖t k x (k + 1) - (t k - 1) x k - x⋆‖²` decreases. -/
theorem fista_lyapunov_succ_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H} {t : ℕ → ℝ}
    (ht1 : ∀ k, 1 ≤ t k) (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    t (k + 1) ^ 2 * (f (x (k + 2)) + r (k + 1) - (f xs + s)) +
        L / 2 * ‖t (k + 1) • x (k + 2) - (t (k + 1) - 1) • x (k + 1) - xs‖ ^ 2 ≤
      t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 :=
  fista_lyapunov_succ_le_aux hf hf' hL0 hL hg hglsc hgp ht1 hx hy hr hs k
    (mul_le_mul_of_nonneg_right (htt k) (by linarith [add_le_add_of_isMinOn hmin hs (hr k)]))

/-- **The Lyapunov function of FISTA decreases, for any comparison point**: if the momentum
weights satisfy `t k ≥ 1` and `t (k + 1)² - t (k + 1) = t k²` (the Beck–Teboulle weights,
`beckTeboulle_sq_sub`), then for every `z` with `g z = s` finite the energy
`t k² (F (x (k + 1)) - F z) + L / 2 ‖t k x (k + 1) - (t k - 1) x k - z‖²` decreases. Unlike
`fista_lyapunov_succ_le`, `z` need not minimize `F = f + g`: the minimizer is used there only for
the sign of `F (x (k + 1)) - F z`, which equality makes unnecessary. -/
theorem fista_lyapunov_succ_le_of_sq_sub_eq (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H}
    {t : ℕ → ℝ} (ht1 : ∀ k, 1 ≤ t k) (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) = t k ^ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {z : H} {s : ℝ} (hs : g z = s) (k : ℕ) :
    t (k + 1) ^ 2 * (f (x (k + 2)) + r (k + 1) - (f z + s)) +
        L / 2 * ‖t (k + 1) • x (k + 2) - (t (k + 1) - 1) • x (k + 1) - z‖ ^ 2 ≤
      t k ^ 2 * (f (x (k + 1)) + r k - (f z + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - z‖ ^ 2 :=
  fista_lyapunov_succ_le_aux hf hf' hL0 hL hg hglsc hgp ht1 hx hy hr hs k (by rw [htt k])

/-- The induction behind `fista_lyapunov_le`, from the decrease of the energy. -/
private theorem fista_lyapunov_le_aux (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H}
    {t : ℕ → ℝ} (ht0 : t 0 = 1) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s)
    (hstep : ∀ k, t (k + 1) ^ 2 * (f (x (k + 2)) + r (k + 1) - (f xs + s)) +
        L / 2 * ‖t (k + 1) • x (k + 2) - (t (k + 1) - 1) • x (k + 1) - xs‖ ^ 2 ≤
      t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2) (k : ℕ) :
    t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 ≤ L / 2 * ‖x 0 - xs‖ ^ 2 := by
  induction k with
  | zero =>
    obtain ⟨r', hr', h⟩ := proxGradStep_inv_le hf hf' hL0 hL hg hglsc hgp (y 0) hs
    rw [← hx 0] at hr' h
    rw [EReal.coe_injective (hr'.symm.trans (hr 0)), hy0] at h
    simp only [ht0, one_pow, one_mul, one_smul, sub_self, zero_smul, sub_zero]
    linarith
  | succ k ih => exact (hstep k).trans ih

/-- The Lyapunov function of FISTA is at most `L / 2 ‖x 0 - x⋆‖²` if `t 0 = 1` and
`y 0 = x 0` [BM, Fact 2.2][BM]. -/
theorem fista_lyapunov_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H} {t : ℕ → ℝ}
    (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k) (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2)
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 ≤ L / 2 * ‖x 0 - xs‖ ^ 2 :=
  fista_lyapunov_le_aux hf hf' hL0 hL hg hglsc hgp ht0 hy0 hx hr hs
    (fista_lyapunov_succ_le hf hf' hL0 hL hg hglsc hgp ht1 htt hx hy hr hs hmin) k

/-- The Lyapunov function of FISTA is at most `L / 2 ‖x 0 - z‖²` for every `z` with `g z = s`
finite, if `t 0 = 1`, `t k ≥ 1`, `t (k + 1)² - t (k + 1) = t k²` and `y 0 = x 0`; `z` need not
minimize `F = f + g` (`fista_lyapunov_succ_le_of_sq_sub_eq`). -/
theorem fista_lyapunov_le_of_sq_sub_eq (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H}
    {t : ℕ → ℝ} (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) = t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {z : H} {s : ℝ} (hs : g z = s) (k : ℕ) :
    t k ^ 2 * (f (x (k + 1)) + r k - (f z + s)) +
        L / 2 * ‖t k • x (k + 1) - (t k - 1) • x k - z‖ ^ 2 ≤ L / 2 * ‖x 0 - z‖ ^ 2 :=
  fista_lyapunov_le_aux hf hf' hL0 hL hg hglsc hgp ht0 hy0 hx hr hs
    (fista_lyapunov_succ_le_of_sq_sub_eq hf hf' hL0 hL hg hglsc hgp ht1 htt hx hy hr hs) k

/-- **Rate of FISTA** ([Beck–Teboulle][BeckTeboulle2009]); the bound is in the proof of
[Beck, Theorem 10.34][Beck], and [Beck, Remark 10.35][Beck] allows the weights below when also
`t k ≥ (k + 2) / 2`, which is not needed here. With momentum
weights `t 0 = 1`, `t k ≥ 1`, `t (k + 1)² - t (k + 1) ≤ t k²`, the iteration `y 0 = x 0`,
`x (k + 1) = prox_{g / L} (y k - f' (y k) / L)`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)` satisfies
`F (x (N + 1)) - F x⋆ ≤ L ‖x 0 - x⋆‖² / (2 t N²)` for a minimizer `x⋆` of `F = f + g`. The Lyapunov
function `fista_lyapunov_le` is at most `L / 2 ‖x 0 - x⋆‖²`. -/
theorem fista_rate (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y : ℕ → H} {t : ℕ → ℝ} (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ L * ‖x 0 - xs‖ ^ 2 / (2 * t N ^ 2) := by
  choose r hr using fun k ↦ exists_coe_proxGradStep hg hglsc hgp (inv_pos.2 hL0) f' (y k)
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  have hE := fista_lyapunov_le hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hrk hs hmin N
  refine ⟨r N, hrk N, ?_⟩
  have htN : 0 < t N := lt_of_lt_of_le one_pos (ht1 N)
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_nonneg hL0.le (sq_nonneg ‖t N • x (N + 1) - (t N - 1) • x N - xs‖)]

/-- **Rate of FISTA against any comparison point**: with momentum weights `t 0 = 1`, `t k ≥ 1`
and `t (k + 1)² - t (k + 1) = t k²` (the Beck–Teboulle weights), the iteration of `fista_rate`
satisfies `F (x (N + 1)) - F z ≤ L ‖x 0 - z‖² / (2 t N²)` for every `z` with `g z = s` finite,
`F = f + g`. `fista_rate` needs only `t (k + 1)² - t (k + 1) ≤ t k²`, but a minimizer `z`; the
proof of [Beck, Theorem 10.34][Beck] compares with a minimizer as well. -/
theorem fista_rate_of_sq_sub_eq (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H} {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht1 : ∀ k, 1 ≤ t k) (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) = t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : H}
    {s : ℝ} (hs : g z = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f z + s) ≤ L * ‖x 0 - z‖ ^ 2 / (2 * t N ^ 2) := by
  choose r hr using fun k ↦ exists_coe_proxGradStep hg hglsc hgp (inv_pos.2 hL0) f' (y k)
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  have hE := fista_lyapunov_le_of_sq_sub_eq hf hf' hL0 hL hg hglsc hgp ht0 ht1 htt hy0 hx hy hrk
    hs N
  refine ⟨r N, hrk N, ?_⟩
  have htN : 0 < t N := lt_of_lt_of_le one_pos (ht1 N)
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_nonneg hL0.le (sq_nonneg ‖t N • x (N + 1) - (t N - 1) • x N - z‖)]

/-- The **Beck–Teboulle momentum** `t 0 = 1`, `t (k + 1) = (1 + √(1 + 4 t k²)) / 2` satisfies
`t (k + 1)² - t (k + 1) = t k²`. -/
theorem beckTeboulle_sq_sub {t : ℕ → ℝ} (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (k : ℕ) : t (k + 1) ^ 2 - t (k + 1) = t k ^ 2 := by
  have hsq : (√(1 + 4 * t k ^ 2)) ^ 2 = 1 + 4 * t k ^ 2 := Real.sq_sqrt (by positivity)
  rw [ht k]
  nlinarith

/-- The Beck–Teboulle momentum grows linearly: `(k + 2) / 2 ≤ t k`. -/
theorem le_beckTeboulle {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (k : ℕ) : ((k : ℝ) + 2) / 2 ≤ t k := by
  induction k with
  | zero => simp [ht0]
  | succ k ih =>
    rw [ht k]
    have h1 : 2 * t k ≤ √(1 + 4 * t k ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    push_cast
    linarith

/-- The Beck–Teboulle weights are at least `1`. -/
theorem one_le_beckTeboulle {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (k : ℕ) : 1 ≤ t k := by
  have := le_beckTeboulle ht0 ht k
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  linarith

/-- With the Beck–Teboulle weights, `L c² / (2 t N²) ≤ 2 L c² / (N + 2)²`. -/
private theorem div_beckTeboulle_le {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hL0 : 0 < L) (c : ℝ) (N : ℕ) :
    L * c ^ 2 / (2 * t N ^ 2) ≤ 2 * L * c ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  have hN := le_beckTeboulle ht0 ht N
  have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have : ((N : ℝ) + 2) ^ 2 ≤ 4 * t N ^ 2 := by nlinarith
  nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_left this (mul_nonneg hL0.le (sq_nonneg c))]

/-- **FISTA with the Beck–Teboulle momentum** [Beck, Theorem 10.34][Beck], with
[Beck, Lemma 10.33][Beck] for the growth of the weights:
`F (x (N + 1)) - F x⋆ ≤ 2 L ‖x 0 - x⋆‖² / (N + 2)²`, the `O(1 / k²)` rate. -/
theorem fista_rate_beckTeboulle (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H} {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ 2 * L * ‖x 0 - xs‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨r, hr, h⟩ := fista_rate hf hf' hL0 hL hg hglsc hgp ht0 (one_le_beckTeboulle ht0 ht)
    (fun k ↦ (beckTeboulle_sq_sub ht k).le) hy0 hx hy hs hmin N
  exact ⟨r, hr, h.trans (div_beckTeboulle_le ht0 ht hL0 _ N)⟩

/-- **FISTA with the Beck–Teboulle momentum, against any comparison point**:
`F (x (N + 1)) - F z ≤ 2 L ‖x 0 - z‖² / (N + 2)²` for every `z` with `g z = s` finite,
`F = f + g`. This is the bound of [Beck, Theorem 10.34][Beck] (stated there for a minimizer `z`
of `F`, which `fista_rate_beckTeboulle` assumes) without the minimizer: `F` need not attain its
infimum. -/
theorem fista_rate_beckTeboulle_of_mem_dom (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H}
    {t : ℕ → ℝ} (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : H}
    {s : ℝ} (hs : g z = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f z + s) ≤ 2 * L * ‖x 0 - z‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨r, hr, h⟩ := fista_rate_of_sq_sub_eq hf hf' hL0 hL hg hglsc hgp ht0
    (one_le_beckTeboulle ht0 ht) (beckTeboulle_sq_sub ht) hy0 hx hy hs N
  exact ⟨r, hr, h.trans (div_beckTeboulle_le ht0 ht hL0 _ N)⟩

/-- **Rate of the accelerated gradient method**, FISTA with `g = 0` and the Beck–Teboulle
momentum ([Beck, Theorem 10.34][Beck] with `g = 0`, there for a minimizer `z`): for convex `f`
with an `L`-Lipschitz gradient, `y 0 = x 0`, `x (k + 1) = y k - f' (y k) / L` and
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) (x (k + 1) - x k)`,
`f (x (N + 1)) - f z ≤ 2 L ‖x 0 - z‖² / (N + 2)²` for every `z`. -/
theorem acceleratedGradient_rate (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {x y : ℕ → H} {t : ℕ → ℝ}
    (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) (z : H)
    (N : ℕ) : f (x (N + 1)) - f z ≤ 2 * L * ‖x 0 - z‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨r, hr, h⟩ := fista_rate_beckTeboulle_of_mem_dom hf hf' hL0 hL convexFun_zero
    lowerSemicontinuous_const ⟨fun _ ↦ EReal.bot_lt_zero, 0, EReal.zero_lt_top⟩ ht0 ht hy0
    (fun k ↦ (hx k).trans (proxGradStep_zero f' L⁻¹ (y k)).symm) hy (z := z) (s := 0) (by simp) N
  have hr0 : r = 0 := by simpa using hr.symm
  rw [hr0] at h
  linarith

/-- The momentum weights `t k = (k + a) / a` with `a ≥ 2` satisfy the hypotheses of `fista_rate`
and of the convergence theorem `fista_exists_tendsto_toWeakSpace`: `t 0 = 1`, `t k ≥ 1`,
`t (k + 1)² - t (k + 1) ≤ t k²` and `t k → ∞`; and `(t k - 1) / t (k + 1) = k / (k + a + 1)`. -/
theorem fista_momentum_of_linear {a : ℝ} (ha : 2 ≤ a) :
    (fun k : ℕ ↦ ((k : ℝ) + a) / a) 0 = 1 ∧ (∀ k : ℕ, 1 ≤ ((k : ℝ) + a) / a) ∧
      (∀ k : ℕ, ((((k + 1 : ℕ) : ℝ) + a) / a) ^ 2 - (((k + 1 : ℕ) : ℝ) + a) / a ≤
        (((k : ℝ) + a) / a) ^ 2) ∧
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) / a) atTop atTop ∧
      ∀ k : ℕ, (((k : ℝ) + a) / a - 1) / ((((k + 1 : ℕ) : ℝ) + a) / a) = (k : ℝ) / (k + a + 1) := by
  have ha0 : 0 < a := by linarith
  refine ⟨by simp [ha0.ne'], fun k ↦ ?_, fun k ↦ ?_,
    (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop).atTop_div_const ha0,
    fun k ↦ ?_⟩
  · rw [le_div_iff₀ ha0]
    linarith [k.cast_nonneg (α := ℝ)]
  · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have key : ((k : ℝ) + 1 + a) ^ 2 - a * ((k : ℝ) + 1 + a) ≤ ((k : ℝ) + a) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ha) (by linarith : (0 : ℝ) ≤ k + a)]
    have e : (((k : ℝ) + 1 + a) / a) ^ 2 - ((k : ℝ) + 1 + a) / a =
        (((k : ℝ) + 1 + a) ^ 2 - a * ((k : ℝ) + 1 + a)) / a ^ 2 := by
      field_simp
    push_cast
    rw [e, div_pow]
    gcongr
  · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h1 : (k : ℝ) + 1 + a ≠ 0 := by linarith
    have h2 : (k : ℝ) + a + 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring

/-- **FISTA with `t k = (k + a) / a`**, `a ≥ 2`, that is with momentum `k / (k + a + 1)`:
`F (x (N + 1)) - F x⋆ ≤ a² L ‖x 0 - x⋆‖² / (2 (N + a)²)`, the `O(1 / k²)` rate. For `a > 2` the
weights are below `(k + 2) / 2`, so [Beck, Remark 10.35][Beck] does not cover them. -/
theorem fista_rate_of_linear (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H} {a : ℝ} (ha : 2 ≤ a)
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((k : ℝ) / (k + a + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ a ^ 2 * L * ‖x 0 - xs‖ ^ 2 / (2 * ((N : ℝ) + a) ^ 2) := by
  obtain ⟨ht0, ht1, htt, -, hmom⟩ := fista_momentum_of_linear ha
  obtain ⟨r, hr, h⟩ := fista_rate (t := fun k ↦ ((k : ℝ) + a) / a) hf hf' hL0 hL hg hglsc hgp
    ht0 ht1 htt hy0 hx (fun k ↦ by rw [hy k, hmom k]) hs hmin N
  refine ⟨r, hr, h.trans (le_of_eq ?_)⟩
  have ha0 : 0 < a := by linarith
  have hNa : 0 < (N : ℝ) + a := by positivity
  field_simp

/-- **FISTA with `t k = (k + 2) / 2`**, that is with momentum `k / (k + 3)`:
`F (x (N + 1)) - F x⋆ ≤ 2 L ‖x 0 - x⋆‖² / (N + 2)²`, the case `a = 2` of
`fista_rate_of_linear` ([Beck, Remark 10.35][Beck]). -/
theorem fista_rate_of_linear_two (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H}
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((k : ℝ) / (k + 3)) • (x (k + 1) - x k)) {xs : H} {s : ℝ}
    (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ 2 * L * ‖x 0 - xs‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨r, hr, h⟩ := fista_rate_of_linear hf hf' hL0 hL hg hglsc hgp le_rfl hy0 hx
    (fun k ↦ by rw [hy k]; norm_num [add_assoc]) hs hmin N
  refine ⟨r, hr, h.trans (le_of_eq ?_)⟩
  field_simp

end Smooth

section Subgradient

variable {f : H → ℝ} {x u : ℕ → H} {t : ℕ → ℝ} {G : ℝ}

/-- **Subgradient method** [Beck, Lemma 8.24][Beck] (there with a constraint set and a
minimizer `y`): for `x (k + 1) = x k - t k • u k` with
`u k ∈ ∂f (x k)`, `‖u k‖ ≤ G` and `t k ≥ 0`,
`2 ∑_{k < N} t k (f (x k) - f y) ≤ ‖x 0 - y‖² + G² ∑_{k < N} t k²` for every `y`. -/
theorem subgradientMethod_le (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (N : ℕ) :
    2 * ∑ k ∈ range N, t k * (f (x k) - f y) ≤ ‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2 := by
  have hstep : ∀ k, ‖x (k + 1) - y‖ ^ 2 ≤
      ‖x k - y‖ ^ 2 - 2 * (t k * (f (x k) - f y)) + G ^ 2 * t k ^ 2 := by
    intro k
    have h1 := (hasSubgradientAt_coe_iff.1 (hu k)) y
    have hG2 : ‖u k‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG k) 2
    rw [hx k, show x k - t k • u k - y = (x k - y) - t k • u k by abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg (ht k), mul_pow]
    have e : ⟪y - x k, u k⟫_ℝ = -⟪x k - y, u k⟫_ℝ := by rw [← neg_sub, inner_neg_left]
    rw [e] at h1
    have := mul_le_mul_of_nonneg_left (show f (x k) - f y ≤ ⟪x k - y, u k⟫_ℝ by linarith) (ht k)
    nlinarith [mul_le_mul_of_nonneg_left hG2 (sq_nonneg (t k))]
  have key : 2 * ∑ k ∈ range N, t k * (f (x k) - f y) - G ^ 2 * ∑ k ∈ range N, t k ^ 2 ≤
      ‖x 0 - y‖ ^ 2 - ‖x N - y‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact (sum_le_sum fun k _ ↦ by linarith [hstep k]).trans_eq
      (sum_range_sub' (fun k ↦ ‖x k - y‖ ^ 2) N)
  linarith [sq_nonneg ‖x N - y‖]

/-- The best iterate of the subgradient method: some `k < N` has
`f (x k) - f y ≤ (‖x 0 - y‖² + G² ∑ t k²) / (2 ∑ t k)`. -/
theorem exists_subgradientMethod_le (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    {N : ℕ} (htN : 0 < ∑ k ∈ range N, t k) :
    ∃ k < N, f (x k) - f y ≤
      (‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2) / (2 * ∑ k ∈ range N, t k) := by
  have hN : (range N).Nonempty := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at htN
    · exact ⟨0, mem_range.2 h⟩
  obtain ⟨k, hk, hmin⟩ := (range N).exists_min_image (fun k ↦ f (x k)) hN
  refine ⟨k, mem_range.1 hk, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h1 := subgradientMethod_le hu hx ht hG y N
  have h2 : (f (x k) - f y) * ∑ j ∈ range N, t j ≤ ∑ j ∈ range N, t j * (f (x j) - f y) := by
    rw [mul_sum]
    exact sum_le_sum fun j hj ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hmin j hj]) (ht j)
  linarith

/-- The subgradient method with a **constant step** `τ > 0`: some `k < N`, `N > 0`, has
`f (x k) - f y ≤ ‖x 0 - y‖² / (2 τ N) + G² τ / 2`. -/
theorem exists_subgradientMethod_le_of_const
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k)) {τ : ℝ} (hτ : 0 < τ)
    (hx : ∀ k, x (k + 1) = x k - τ • u k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H) {N : ℕ} (hN : 0 < N) :
    ∃ k < N, f (x k) - f y ≤ ‖x 0 - y‖ ^ 2 / (2 * τ * N) + G ^ 2 * τ / 2 := by
  have htN : 0 < ∑ k ∈ range N, (fun _ ↦ τ) k := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    positivity
  obtain ⟨k, hk, h⟩ := exists_subgradientMethod_le (t := fun _ ↦ τ) hu hx (fun _ ↦ hτ.le) hG y htN
  refine ⟨k, hk, h.trans (le_of_eq ?_)⟩
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- The subgradient method with **diminishing steps**: if `∑ t k = ∞` and `∑ t k² < ∞`, then for
every `y` and `ε > 0` some iterate has `f (x k) - f y < ε`. For a minimizer `y` this says that the
best value converges to the minimum; compare [Beck, Theorem 8.25][Beck], which needs only
`∑_{k < N} t k² / ∑_{k < N} t k → 0`. -/
theorem exists_subgradientMethod_lt_of_diminishing
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    {C : ℝ} (hsq : ∀ N, ∑ k ∈ range N, t k ^ 2 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, f (x k) - f y < ε := by
  set B := ‖x 0 - y‖ ^ 2 + G ^ 2 * C
  obtain ⟨N, hN⟩ := (hsum.eventually (eventually_gt_atTop (B / ε + 1))).exists
  have hB : 0 ≤ B := by
    have := hsq 0
    simp at this
    positivity
  have htN : 0 < ∑ k ∈ range N, t k := lt_of_le_of_lt (by positivity) hN
  obtain ⟨k, -, hk⟩ := exists_subgradientMethod_le hu hx ht hG y htN
  refine ⟨k, hk.trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have h1 : ‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2 ≤ B := by
    have := mul_le_mul_of_nonneg_left (hsq N) (sq_nonneg G)
    simp only [B]
    linarith
  have h2 : B < ε * (2 * ∑ k ∈ range N, t k) := by
    have : B / ε < ∑ k ∈ range N, t k := by linarith
    rw [div_lt_iff₀ hε] at this
    nlinarith
  linarith

end Subgradient

end ConvexAnalysis
