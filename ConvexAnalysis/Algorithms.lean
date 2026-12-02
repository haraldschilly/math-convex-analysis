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

* `ConvexAnalysis.descent_lemma`: `f y ≤ f x + ⟪f' x, y - x⟫ + L / 2 ‖y - x‖²`; for a step
  `γ ≤ 1 / L` it gives the sufficient decrease condition
  `f y ≤ f x + ⟪f' x, y - x⟫ + ‖y - x‖² / (2 γ)` (`ConvexAnalysis.descent_lemma_of_mul_le_one`).
* `ConvexAnalysis.proxGradStep_le`: the fundamental inequality of the proximal gradient step
  `x⁺ = prox_{γ g} (x - γ f' x)`: `F x⁺ ≤ F y + (‖x - y‖² - ‖x⁺ - y‖²) / (2 γ)` for `F = f + g` and
  every `y` in the domain of `g`. `ConvexAnalysis.proxGradStep_le_linearization` is the form without
  convexity of `f`; it gives sufficient decrease (`ConvexAnalysis.proxGradStep_le_self`). Both
  hold for every step `γ > 0` at which the step satisfies the sufficient decrease condition, with
  no Lipschitz constant (`ConvexAnalysis.proxGradStep_le_of_descent`,
  `ConvexAnalysis.proxGradStep_le_linearization_of_descent`), the form that backtracking needs.
  Fejér monotonicity (`ConvexAnalysis.proxGradStep_norm_sub_le`) and, for `μ`-strongly convex
  `f`, the one-step contraction `‖x⁺ - x⋆‖² ≤ (1 - γ μ) ‖x - x⋆‖²`
  (`ConvexAnalysis.proxGradStep_norm_sub_sq_le_of_strongConvexOn`) follow; iterated, the iterates
  converge linearly, `‖x N - x⋆‖² ≤ (1 - γ μ)ᴺ ‖x 0 - x⋆‖²`
  (`ConvexAnalysis.ista_norm_sub_sq_le_of_strongConvexOn`).
* `ConvexAnalysis.ista_rate`: the **proximal gradient method** (ISTA) satisfies
  `F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 γ (N + 1))`, for `γ = 1 / L` the bound
  `L ‖x 0 - y‖² / (2 (N + 1))`; `ConvexAnalysis.ista_rate_coe` for real-valued `g`. With variable
  steps `γ k` that satisfy the sufficient decrease condition,
  `F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 ∑_{k ≤ N} γ k)` (`ConvexAnalysis.ista_rate_of_descent`).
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
  These are the case `γ k = 1 / L` of **FISTA with variable steps** `γ k` that satisfy the
  sufficient decrease condition, with weights `γ (k + 1) (t (k + 1)² - t (k + 1)) ≤ γ k t k²`:
  `F (x (N + 1)) - F x⋆ ≤ ‖x 0 - x⋆‖² / (2 γ N t N²)` (`ConvexAnalysis.fista_rate_of_descent`,
  from `ConvexAnalysis.fista_lyapunov_succ_le_of_descent`). Backtracking, weights in `(0, 1]`,
  Nesterov's second method and the three-sequence form are in `AcceleratedVariants.lean`.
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
  `f (x k) - f y ≤ (‖x 0 - y‖² + G² ∑ t k²) / (2 ∑ t k)`; constant steps; convergence of the best
  value under `∑ t k = ∞` and `∑_{k < N} t k² / ∑_{k < N} t k → 0`
  (`ConvexAnalysis.subgradientMethod_tendsto_inf'_of_tendsto_div`,
  `ConvexAnalysis.exists_subgradientMethod_lt_of_tendsto_div`, and with Beck's hypotheses
  `ConvexAnalysis.exists_subgradientMethod_lt_of_tendsto_div_of_pos`; [Beck, Theorem 8.25][Beck]
  for `C = H`), in particular for `t k → 0`
  (`ConvexAnalysis.subgradientMethod_tendsto_inf'_of_tendsto_zero`) and for square-summable steps;
  normalized steps of length `h k = t k ‖u k‖` (while `u k ≠ 0`), with the bound
  `G (‖x 0 - y‖² + ∑ h k²) / (2 ∑ h k)`
  (`ConvexAnalysis.exists_subgradientMethod_le_of_mul_norm_eq`, a variant of
  [Nesterov, Theorem 3.2.2][Nesterov] with a bound `G` on the subgradients along the iterates in
  place of the Lipschitz constant on a ball around a minimizer), the fixed length `h k = s` with
  `G ‖x 0 - y‖² / (2 N s) + G s / 2`
  (`ConvexAnalysis.exists_subgradientMethod_le_of_mul_norm_eq_const`), and `h k → 0`, `∑ h k = ∞`.
* Tools for the stochastic methods of `StochasticGradient.lean`: quadratic growth
  `|f x| ≤ |f 0| + ‖f' 0‖ ‖x‖ + L / 2 ‖x‖²` of a function with an `L`-Lipschitz gradient
  (`ConvexAnalysis.abs_le_of_lipschitz_gradient`), the Polyak–Łojasiewicz inequality of a strongly
  convex function (`ConvexAnalysis.two_mul_mul_sub_le_norm_sq_of_strongConvexOn`), and the best of
  `N` weighted values (`ConvexAnalysis.exists_le_div_of_two_mul_sum_mul_le`).
* `ConvexAnalysis.lipschitzWith_iff_norm_le`: a continuous convex `f : H → ℝ` is `K`-Lipschitz
  iff its subgradients are bounded by `K` ([Beck, Theorem 3.61][Beck]), with the form on open sets
  `ConvexAnalysis.lipschitzOnWith_iff_norm_le`; so `G` in the subgradient method is the Lipschitz
  constant. One subgradient of norm at most `K` at each point suffices for the Lipschitz bound
  (`ConvexAnalysis.lipschitzOnWith_of_norm_le`).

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
[BM], and with variable steps under the sufficient decrease condition; the energy of the
variable-step form, `2 γ k t k² (F (x (k + 1)) - F x⋆) + ‖t k x (k + 1) - (t k - 1) x k - x⋆‖²`, is
`2 / L` times the one of the fixed step, so each Lyapunov inequality is proved once. In names,
ISTA (`ista_`) is the proximal gradient method with a step `0 < γ ≤ 1 / L`; the same iteration
with steps up to `2 / L`, which needs cocoercivity, is called forward–backward (`forwardBackward_`,
in `Cocoercive.lean` and `IterateConvergence.lean`).

The subgradient method takes the subgradients `u k` and steps `t k` as data; normalized steps
are the hypothesis `t k ‖u k‖ = h k` for `u k ≠ 0`; at `u k = 0`, where Nesterov's scheme would
divide by `0`, a minimizer has been reached and the bounds hold there. optlib's
`Optlib/Algorithm/SubgradientMethod.lean` (diminishing steps, fixed distance, Lipschitz iff
bounded subgradients) is covered in Hilbert spaces; no proof was adapted from it. Mathlib has
no subgradients and no subgradient method, and no open Mathlib PR proposes them beyond the
subgradients of #45868 and #39168 (searched for subgradient method, subgradient, subdifferential,
Lipschitz gradient).

## References

* [H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*][BC], 2nd ed., Springer, 2017, Lemma 2.64, Theorems 8.38, 18.15 and 28.1.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Theorem 3.61, Lemmas 5.7 and
  8.24, Theorem 8.25, Chapter 10 (Theorems 10.16, 10.21, 10.23, 10.28, 10.29 and 10.34). Beck works
  in finite-dimensional Euclidean spaces, the library in Hilbert spaces.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Lemma 1.2.3 and Theorem 3.2.2.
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

/-- Quadratic growth of a function with an `L`-Lipschitz gradient, from the descent lemma for `f`
and `-f`: `|f x| ≤ |f 0| + ‖f' 0‖ ‖x‖ + L / 2 ‖x‖²`. -/
theorem abs_le_of_lipschitz_gradient (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (x : H) :
    |f x| ≤ |f 0| + ‖f' 0‖ * ‖x‖ + L / 2 * ‖x‖ ^ 2 := by
  have hneg : ∀ y, HasGradientAt (fun z ↦ -f z) (-f' y) y := fun y ↦ by
    have := (hf' y).hasFDerivAt.neg
    rwa [← map_neg] at this
  have h1 := descent_lemma hf' hL 0 x
  have h2 := descent_lemma (L := L) hneg (fun y z ↦ by rw [← neg_sub', norm_neg]; exact hL y z)
    0 x
  have i1 := abs_real_inner_le_norm (f' 0) x
  rw [sub_zero] at h1 h2
  rw [inner_neg_left] at h2
  rw [abs_le] at i1 ⊢
  constructor
  · linarith [neg_abs_le (f 0), i1.2]
  · linarith [le_abs_self (f 0), i1.2]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A gradient with a Lipschitz bound `L ≥ 0` is continuous. -/
theorem continuous_of_lipschitz_gradient (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) : Continuous f' :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hL x y).continuous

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

omit [CompleteSpace H] [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- The minimizers of `f + 0` (the composite problem with `g = 0`) are the minimizers of `f`. -/
theorem isMinOn_coe_add_zero_iff {z : H} :
    IsMinOn (fun w ↦ (f w : EReal) + (0 : H → EReal) w) univ z ↔ IsMinOn f univ z := by
  simp only [isMinOn_iff, Pi.zero_apply, add_zero, EReal.coe_le_coe_iff]

variable {g : H → EReal} {γ : ℝ}

/-- The proximal gradient step lies in the domain of `g`: `g x⁺` is finite. -/
theorem exists_coe_proxGradStep (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) (f' : H → H) (x : H) :
    ∃ r : ℝ, g (proxGradStep f' g γ x) = r :=
  ((hg.prox_const_mul_eq_iff hglsc hgp hγ).1 rfl).exists_coe

/-- The descent lemma for a step `0 < γ ≤ 1 / L`:
`f y ≤ f x + ⟪f' x, y - x⟫ + ‖y - x‖² / (2 γ)`. This is the sufficient decrease condition
[Beck, (10.20)][Beck] that a backtracking procedure checks, so a step `γ ≤ 1 / L` is always
accepted ([Beck, Remark 10.17][Beck], there for `γ = 1 / L`). -/
theorem descent_lemma_of_mul_le_one (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hγ : 0 < γ) (hγL : γ * L ≤ 1) (x y : H) :
    f y ≤ f x + ⟪f' x, y - x⟫_ℝ + ‖y - x‖ ^ 2 / (2 * γ) := by
  have h := descent_lemma hf' hL x y
  have h1 : L / 2 * ‖y - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 / (2 * γ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖y - x‖]
  linarith

/-- **Fundamental inequality of the proximal gradient step under the sufficient decrease
condition** [Beck, Theorem 10.16][Beck] (with the roles of `x` and `y` exchanged, and
`L = 1 / γ`), with no convexity or smoothness of `f`: for a proper lower semicontinuous convex
`g`, a step `γ > 0` such that the step `x⁺` satisfies
`f x⁺ ≤ f x + ⟪f' x, x⁺ - x⟫ + ‖x⁺ - x‖² / (2 γ)` (Beck's condition (10.20), which a backtracking
procedure checks), and every `y` with `g y = s` finite, `g x⁺ = r` is finite and
`f x⁺ + r ≤ f x + ⟪f' x, y - x⟫ + s + (‖x - y‖² - ‖x⁺ - y‖²) / (2 γ)`. Here `f'` is any map; it is
the gradient of `f` in the applications. -/
theorem proxGradStep_le_linearization_of_descent (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hγ : 0 < γ) (x : H)
    (hdesc : f (proxGradStep f' g γ x) ≤ f x + ⟪f' x, proxGradStep f' g γ x - x⟫_ℝ +
      ‖proxGradStep f' g γ x - x‖ ^ 2 / (2 * γ))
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
  have h2 := hdesc
  rw [norm_sub_rev p x] at h2
  rw [e1] at h1
  -- multiply by `γ`
  have h1' := mul_le_mul_of_nonneg_left h1 hγ.le
  rw [mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at h1'
  have h2' := mul_le_mul_of_nonneg_left h2 hγ.le
  have h3 : γ * (‖x - p‖ ^ 2 / (2 * γ)) = ‖x - p‖ ^ 2 / 2 := by
    field_simp
  rw [add_div' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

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
        (‖x - y‖ ^ 2 - ‖proxGradStep f' g γ x - y‖ ^ 2) / (2 * γ) :=
  proxGradStep_le_linearization_of_descent hg hglsc hgp hγ x
    (descent_lemma_of_mul_le_one hf' hL hγ hγL x _) hy

/-- **Fundamental inequality of the proximal gradient step under the sufficient decrease
condition**, for convex `f`: if the step `x⁺` with step size `γ > 0` satisfies
`f x⁺ ≤ f x + ⟪f' x, x⁺ - x⟫ + ‖x⁺ - x‖² / (2 γ)` [Beck, (10.20)][Beck], then for every `y` with
`g y = s` finite, `g x⁺ = r` is finite and `f x⁺ + r ≤ f y + s + (‖x - y‖² - ‖x⁺ - y‖²) / (2 γ)`.
This is [Beck, Theorem 10.16][Beck] with the linearization error dropped by convexity, as in the
proof of [Beck, Theorem 10.21][Beck]; no Lipschitz constant is needed. -/
theorem proxGradStep_le_of_descent (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) (hγ : 0 < γ) (x : H)
    (hdesc : f (proxGradStep f' g γ x) ≤ f x + ⟪f' x, proxGradStep f' g γ x - x⟫_ℝ +
      ‖proxGradStep f' g γ x - x‖ ^ 2 / (2 * γ))
    {y : H} {s : ℝ} (hy : g y = s) :
    ∃ r : ℝ, g (proxGradStep f' g γ x) = r ∧
      f (proxGradStep f' g γ x) + r ≤
        f y + s + (‖x - y‖ ^ 2 - ‖proxGradStep f' g γ x - y‖ ^ 2) / (2 * γ) := by
  obtain ⟨r, hr, h⟩ := proxGradStep_le_linearization_of_descent hg hglsc hgp hγ x hdesc hy
  refine ⟨r, hr, ?_⟩
  have h3 := (hasSubgradientAt_coe_iff.1 (hasSubgradientAt_coe_of_hasGradientAt hf (hf' x))) y
  rw [real_inner_comm] at h3
  linarith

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
        f y + s + (‖x - y‖ ^ 2 - ‖proxGradStep f' g γ x - y‖ ^ 2) / (2 * γ) :=
  proxGradStep_le_of_descent hf hf' hg hglsc hgp hγ x
    (descent_lemma_of_mul_le_one hf' hL hγ hγL x _) hy

/-- **Sufficient decrease** of the proximal gradient step with a step `0 < γ ≤ 1 / L`:
`F x⁺ ≤ F x - ‖x⁺ - x‖² / (2 γ)` for `F = f + g`, with no convexity of `f`
[Beck, Corollary 10.18][Beck]. It is a corollary of
`ConvexAnalysis.proxGradStep_le_sub_norm_sq` in `Cocoercive.lean`, which holds for every step
`γ > 0` with the constant `1 / γ - L / 2 ≥ 1 / (2 γ)`. -/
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
`f x + ⟪f' x, y - x⟫ + μ / 2 ‖y - x‖² ≤ f y`, the case `s = univ` of
`ConvexAnalysis.StrongConvexOn.add_hasGradientWithinAt_add_le`. -/
theorem le_of_strongConvexOn {μ : ℝ} (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (x y : H) :
    f x + ⟪f' x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  StrongConvexOn.add_hasGradientWithinAt_add_le hf (mem_univ x) (mem_univ y)
    (hasGradientWithinAt_univ.2 (hf' x))

/-- **Strong convexity gives the Polyak–Łojasiewicz inequality** (for example
[BottouCurtisNocedal2018], (4.12) of arXiv version 3): for a `c`-strongly convex `f` with gradient
`f'`, `c ≥ 0`, `2 c (f x - f y) ≤ ‖f' x‖²` for all `x, y`, in particular
`2 c (f x - f x⋆) ≤ ‖f' x‖²`. -/
theorem two_mul_mul_sub_le_norm_sq_of_strongConvexOn {c : ℝ} (hf : StrongConvexOn univ c f)
    (hc : 0 ≤ c) (hf' : ∀ x, HasGradientAt f (f' x) x) (x y : H) :
    2 * c * (f x - f y) ≤ ‖f' x‖ ^ 2 := by
  have h := le_of_strongConvexOn hf hf' x y
  have h2 : 0 ≤ ‖f' x + c • (y - x)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc, mul_pow] at h2
  nlinarith [mul_le_mul_of_nonneg_left h hc]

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

/-- **Rate of the proximal gradient method with variable steps** under the sufficient decrease
condition [Beck, Theorem 10.21][Beck] (there with constant steps or the backtracking procedure
B2): for steps `γ k > 0`, the iteration `x (k + 1) = prox_{γ k g} (x k - γ k f' (x k))` such that
every step satisfies `f (x (k + 1)) ≤ f (x k) + ⟪f' (x k), x (k + 1) - x k⟫ + ‖x (k + 1) - x k‖² /
(2 γ k)` [Beck, (10.23)][Beck], and any `y` with `g y = s` finite,
`f (x (N + 1)) + g (x (N + 1)) - (f y + s) ≤ ‖x 0 - y‖² / (2 ∑_{k ≤ N} γ k)`. No Lipschitz
constant is needed; steps found by backtracking are bounded below
(`ConvexAnalysis.ista_rate_backtrack` in `AcceleratedVariants.lean`). -/
theorem ista_rate_of_descent (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {γ : ℕ → ℝ}
    (hγ : ∀ k, 0 < γ k) {x : ℕ → H} (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (x k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (x k) + ⟪f' (x k), x (k + 1) - x k⟫_ℝ +
      ‖x (k + 1) - x k‖ ^ 2 / (2 * γ k))
    {y : H} {s : ℝ} (hy : g y = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f y + s) ≤ ‖x 0 - y‖ ^ 2 / (2 * ∑ k ∈ range (N + 1), γ k) := by
  have hd : ∀ k, f (proxGradStep f' g (γ k) (x k)) ≤ f (x k) +
      ⟪f' (x k), proxGradStep f' g (γ k) (x k) - x k⟫_ℝ +
        ‖proxGradStep f' g (γ k) (x k) - x k‖ ^ 2 / (2 * γ k) := fun k ↦ by
    rw [← hx k]
    exact hdesc k
  choose r hr hle using fun k ↦
    proxGradStep_le_of_descent hf hf' hg hglsc hgp (hγ k) (x k) (hd k) hy
  -- `r k` is the value of `g` at `x (k + 1)`
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  set a : ℕ → ℝ := fun k ↦ f (x (k + 1)) + r k - (f y + s)
  have hac : ∀ k, 2 * γ k * a k ≤ ‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2 := by
    intro k
    have h := hle k
    rw [← hx k] at h
    have h' : a k ≤ (‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2) / (2 * γ k) := by
      simp only [a]
      linarith
    rw [le_div_iff₀ (by linarith [hγ k])] at h'
    linarith
  -- the values decrease
  have ha : Antitone a := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    obtain ⟨r', hr', h⟩ := proxGradStep_le_linearization_of_descent hg hglsc hgp (hγ (k + 1))
      (x (k + 1)) (hd (k + 1)) (hrk k)
    rw [← hx (k + 1)] at hr' h
    rw [EReal.coe_injective (hr'.symm.trans (hrk (k + 1)))] at h
    simp only [sub_self, inner_zero_right, add_zero, norm_zero] at h
    have h0 : (0 ^ 2 - ‖x (k + 1 + 1) - x (k + 1)‖ ^ 2) / (2 * γ (k + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x (k + 1 + 1) - x (k + 1)‖])
        (by linarith [hγ (k + 1)])
    simp only [a]
    linarith
  have hsum : ∑ k ∈ range (N + 1), 2 * γ k * a k ≤ ‖x 0 - y‖ ^ 2 :=
    (sum_le_sum fun k _ ↦ hac k).trans
      ((sum_range_sub' (fun k ↦ ‖x k - y‖ ^ 2) (N + 1)).trans_le
        (by linarith [sq_nonneg ‖x (N + 1) - y‖]))
  have hN : ∑ k ∈ range (N + 1), 2 * γ k * a N ≤ ∑ k ∈ range (N + 1), 2 * γ k * a k :=
    sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (ha (Nat.lt_succ_iff.1 (mem_range.1 hk)))
      (by linarith [hγ k])
  have hpos : 0 < ∑ k ∈ range (N + 1), γ k := sum_pos (fun k _ ↦ hγ k) nonempty_range_add_one
  refine ⟨r N, hrk N, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rw [← sum_mul, ← mul_sum] at hN
  simp only [a] at hN
  linarith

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
  obtain ⟨r, hr, h⟩ := ista_rate_of_descent (γ := fun _ ↦ γ) hf hf' hg hglsc hgp (fun _ ↦ hγ) hx
    (fun k ↦ descent_lemma_of_mul_le_one hf' hL hγ hγL _ _) hy N
  refine ⟨r, hr, h.trans_eq ?_⟩
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring_nf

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

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A minimizer `z` of `f + g` with `g z = s` finite has `f z + s ≤ f w + r` whenever `g w = r`. -/
private theorem add_le_add_of_isMinOn {z : H}
    (h : IsMinOn (fun w ↦ (f w : EReal) + g w) univ z) {s : ℝ} (hs : g z = s) {w : H} {r : ℝ}
    (hw : g w = r) : f z + s ≤ f w + r := by
  have h1 := isMinOn_iff.1 h w (mem_univ w)
  rwa [hs, hw, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1

/-- The step of the Lyapunov argument for FISTA with variable steps `γ k` that satisfy the
sufficient decrease condition, for any comparison point `xs` with `g xs = s` finite: the energy
`2 γ k t k² (F (x (k + 1)) - F xs) + ‖t k x (k + 1) - (t k - 1) x k - xs‖²` decreases as soon as
`γ (k + 1) (t (k + 1)² - t (k + 1)) v ≤ γ k t k² v` for the gap `v = F (x (k + 1)) - F xs`. A
minimizer gives `v ≥ 0`, equality of the weights makes the sign of `v` irrelevant. -/
private theorem fista_lyapunov_succ_le_aux (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y : ℕ → H} {γ t : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (ht1 : ∀ k, 1 ≤ t k)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s) (k : ℕ)
    (hv : γ (k + 1) * (t (k + 1) ^ 2 - t (k + 1)) * (f (x (k + 1)) + r k - (f xs + s)) ≤
      γ k * t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s))) :
    2 * γ (k + 1) * t (k + 1) ^ 2 * (f (x (k + 2)) + r (k + 1) - (f xs + s)) +
        ‖t (k + 1) • x (k + 2) - (t (k + 1) - 1) • x (k + 1) - xs‖ ^ 2 ≤
      2 * γ k * t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 := by
  have hx' : x (k + 2) = proxGradStep f' g (γ (k + 1)) (y (k + 1)) := hx (k + 1)
  have hr' : g (x (k + 2)) = r (k + 1) := hr (k + 1)
  set T := t (k + 1)
  set G := γ (k + 1)
  have hG : 0 < G := hγ (k + 1)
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
  have hd : f (proxGradStep f' g G (y (k + 1))) ≤ f (y (k + 1)) +
      ⟪f' (y (k + 1)), proxGradStep f' g G (y (k + 1)) - y (k + 1)⟫_ℝ +
        ‖proxGradStep f' g G (y (k + 1)) - y (k + 1)‖ ^ 2 / (2 * G) := by
    rw [← hx']
    exact hdesc (k + 1)
  obtain ⟨r', hr'', hle⟩ := proxGradStep_le_of_descent hf hf' hg hglsc hgp hG (y (k + 1)) hd hsz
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
  have m1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * G * T ^ 2)
  have hcomb : f z + sz ≤ (1 - θ) * (f (x (k + 1)) + r k) + θ * (f xs + s) := by linarith
  have m2 := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 * G * T ^ 2)
  have e3 : 2 * G * T ^ 2 * ((1 - θ) * (f (x (k + 1)) + r k) + θ * (f xs + s)) =
      2 * G * ((T ^ 2 - T) * (f (x (k + 1)) + r k) + T * (f xs + s)) := by
    linear_combination (2 * G * ((f xs + s) - (f (x (k + 1)) + r k))) * hT2θ
  have e4 : 2 * G * T ^ 2 *
      (f z + sz + (‖y (k + 1) - z‖ ^ 2 - ‖x (k + 2) - z‖ ^ 2) / (2 * G)) =
      2 * G * T ^ 2 * (f z + sz) + (‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 -
        ‖T • x (k + 2) - (T - 1) • x (k + 1) - xs‖ ^ 2) := by
    rw [← hA, ← hB]
    field_simp
  linarith

/-- `2 / L` times an inequality, scaled back by `L / 2`. -/
private theorem fista_scale (hL0 : 0 < L) {T a b c : ℝ} (h : 2 * L⁻¹ * T * a + b ≤ c) :
    T * a + L / 2 * b ≤ L / 2 * c := by
  have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ L / 2)
  have e : L / 2 * (2 * L⁻¹ * T * a) = T * a := by field_simp
  rw [mul_add, e] at h'
  exact h'

/-- The step of the Lyapunov argument scaled by `L / 2`, for the step `1 / L`. -/
private theorem fista_scale_succ (hL0 : 0 < L) {T a b T' c d : ℝ}
    (h : 2 * L⁻¹ * T * a + b ≤ 2 * L⁻¹ * T' * c + d) :
    T * a + L / 2 * b ≤ T' * c + L / 2 * d := by
  have h' := fista_scale hL0 h
  have e : L / 2 * (2 * L⁻¹ * T' * c + d) = T' * c + L / 2 * d := by field_simp
  rwa [e] at h'

/-- The step `1 / L` satisfies the sufficient decrease condition. -/
private theorem fista_descent_inv (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {x y : ℕ → H} (k : ℕ) :
    f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * (fun _ ↦ L⁻¹) k) :=
  descent_lemma_of_mul_le_one hf' hL (inv_pos.2 hL0) (inv_mul_cancel₀ hL0.ne').le _ _

/-- **The Lyapunov function of FISTA with variable steps decreases** (the proof of
[Beck, Theorem 10.34][Beck], there with backtracking): for steps `γ k > 0` that satisfy the
sufficient decrease condition `f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫ +
‖x (k + 1) - y k‖² / (2 γ k)` [Beck, (10.39)][Beck], momentum weights `t k ≥ 1` with
`γ (k + 1) (t (k + 1)² - t (k + 1)) ≤ γ k t k²`, a minimizer `x⋆` of `F = f + g` and
`r k = g (x (k + 1))`, the energy
`2 γ k t k² (F (x (k + 1)) - F x⋆) + ‖t k x (k + 1) - (t k - 1) x k - x⋆‖²` decreases. -/
theorem fista_lyapunov_succ_le_of_descent (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y : ℕ → H} {γ t : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, γ (k + 1) * (t (k + 1) ^ 2 - t (k + 1)) ≤ γ k * t k ^ 2)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    2 * γ (k + 1) * t (k + 1) ^ 2 * (f (x (k + 2)) + r (k + 1) - (f xs + s)) +
        ‖t (k + 1) • x (k + 2) - (t (k + 1) - 1) • x (k + 1) - xs‖ ^ 2 ≤
      2 * γ k * t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 :=
  fista_lyapunov_succ_le_aux hf hf' hg hglsc hgp hγ ht1 hx hdesc hy hr hs k
    (mul_le_mul_of_nonneg_right (htt k) (by linarith [add_le_add_of_isMinOn hmin hs (hr k)]))

/-- **The Lyapunov function of FISTA decreases** (implicit in [Beck–Teboulle][BeckTeboulle2009];
[BM, Fact 2.2][BM]): for the iteration of `fista_rate` with momentum weights `t k ≥ 1`,
`t (k + 1)² - t (k + 1) ≤ t k²`, a minimizer `x⋆` of `F = f + g` and `r k = g (x (k + 1))`, the
energy `t k² (F (x (k + 1)) - F x⋆) + L / 2 ‖t k x (k + 1) - (t k - 1) x k - x⋆‖²` decreases. It
is the case `γ k = 1 / L` of `fista_lyapunov_succ_le_of_descent`, scaled by `L / 2`. -/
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
  fista_scale_succ hL0 (fista_lyapunov_succ_le_of_descent (γ := fun _ ↦ L⁻¹) hf hf' hg hglsc hgp
    (fun _ ↦ inv_pos.2 hL0) ht1 (fun k ↦ mul_le_mul_of_nonneg_left (htt k) (inv_pos.2 hL0).le)
    hx (fista_descent_inv hf' hL0 hL) hy hr hs hmin k)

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
  fista_scale_succ hL0 (fista_lyapunov_succ_le_aux (γ := fun _ ↦ L⁻¹) hf hf' hg hglsc hgp
    (fun _ ↦ inv_pos.2 hL0) ht1 hx (fista_descent_inv hf' hL0 hL) hy hr hs k
    (by rw [mul_assoc, mul_assoc, htt k]))

/-- The induction behind `fista_lyapunov_le_of_descent`, from the decrease of the energy. -/
private theorem fista_lyapunov_le_aux (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y : ℕ → H} {γ t : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (ht0 : t 0 = 1)
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s)
    (hstep : ∀ k, 2 * γ (k + 1) * t (k + 1) ^ 2 * (f (x (k + 2)) + r (k + 1) - (f xs + s)) +
        ‖t (k + 1) • x (k + 2) - (t (k + 1) - 1) • x (k + 1) - xs‖ ^ 2 ≤
      2 * γ k * t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2) (k : ℕ) :
    2 * γ k * t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 ≤ ‖x 0 - xs‖ ^ 2 := by
  induction k with
  | zero =>
    have hd : f (proxGradStep f' g (γ 0) (y 0)) ≤ f (y 0) +
        ⟪f' (y 0), proxGradStep f' g (γ 0) (y 0) - y 0⟫_ℝ +
          ‖proxGradStep f' g (γ 0) (y 0) - y 0‖ ^ 2 / (2 * γ 0) := by
      rw [← hx 0]
      exact hdesc 0
    obtain ⟨r', hr', h⟩ := proxGradStep_le_of_descent hf hf' hg hglsc hgp (hγ 0) (y 0) hd hs
    rw [← hx 0] at hr' h
    rw [EReal.coe_injective (hr'.symm.trans (hr 0)), hy0] at h
    simp only [ht0, one_pow, mul_one, one_smul, sub_self, zero_smul, sub_zero]
    have h' : f (x 1) + r 0 - (f xs + s) ≤ (‖x 0 - xs‖ ^ 2 - ‖x 1 - xs‖ ^ 2) / (2 * γ 0) := by
      simp only [zero_add] at h
      linarith
    rw [le_div_iff₀ (by linarith [hγ 0])] at h'
    linarith
  | succ k ih => exact (hstep k).trans ih

/-- The Lyapunov function of FISTA with variable steps is at most `‖x 0 - x⋆‖²` if `t 0 = 1` and
`y 0 = x 0` (the proof of [Beck, Theorem 10.34][Beck]). -/
theorem fista_lyapunov_le_of_descent (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y : ℕ → H} {γ t : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (ht0 : t 0 = 1)
    (ht1 : ∀ k, 1 ≤ t k) (htt : ∀ k, γ (k + 1) * (t (k + 1) ^ 2 - t (k + 1)) ≤ γ k * t k ^ 2)
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    {r : ℕ → ℝ} (hr : ∀ k, g (x (k + 1)) = r k) {xs : H} {s : ℝ} (hs : g xs = s)
    (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (k : ℕ) :
    2 * γ k * t k ^ 2 * (f (x (k + 1)) + r k - (f xs + s)) +
        ‖t k • x (k + 1) - (t k - 1) • x k - xs‖ ^ 2 ≤ ‖x 0 - xs‖ ^ 2 :=
  fista_lyapunov_le_aux hf hf' hg hglsc hgp hγ ht0 hy0 hx hdesc hr hs
    (fista_lyapunov_succ_le_of_descent hf hf' hg hglsc hgp hγ ht1 htt hx hdesc hy hr hs hmin) k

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
  fista_scale hL0 (fista_lyapunov_le_of_descent (γ := fun _ ↦ L⁻¹) hf hf' hg hglsc hgp
    (fun _ ↦ inv_pos.2 hL0) ht0 ht1 (fun k ↦ mul_le_mul_of_nonneg_left (htt k) (inv_pos.2 hL0).le)
    hy0 hx (fista_descent_inv hf' hL0 hL) hy hr hs hmin k)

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
  fista_scale hL0 (fista_lyapunov_le_aux (γ := fun _ ↦ L⁻¹) hf hf' hg hglsc hgp
    (fun _ ↦ inv_pos.2 hL0) ht0 hy0 hx (fista_descent_inv hf' hL0 hL) hr hs
    (fun k ↦ fista_lyapunov_succ_le_aux hf hf' hg hglsc hgp (fun _ ↦ inv_pos.2 hL0) ht1 hx
      (fista_descent_inv hf' hL0 hL) hy hr hs k (by rw [mul_assoc, mul_assoc, htt k])) k)

/-- **Rate of FISTA with variable steps** ([Beck, Theorem 10.34][Beck], there with backtracking
and the Beck–Teboulle weights): for steps `γ k > 0` that satisfy the sufficient decrease
condition `f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫ + ‖x (k + 1) - y k‖² / (2 γ k)`
[Beck, (10.39)][Beck] (no Lipschitz constant is assumed; steps `γ k ≤ 1 / L` satisfy it by
`descent_lemma_of_mul_le_one`), momentum weights `t 0 = 1`, `t k ≥ 1`,
`γ (k + 1) (t (k + 1)² - t (k + 1)) ≤ γ k t k²`, the iteration `y 0 = x 0`,
`x (k + 1) = prox_{γ k g} (y k - γ k f' (y k))`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)` satisfies
`F (x (N + 1)) - F x⋆ ≤ ‖x 0 - x⋆‖² / (2 γ N t N²)` for a minimizer `x⋆` of `F = f + g`. Beck
assumes nonincreasing steps and `t (k + 1)² - t (k + 1) ≤ t k²` (his `L k` nondecreasing), which
imply the condition on `γ` and `t`; with `θ k = 1 / t k` it is the condition
`(1 - θ (k + 1)) γ (k + 1) / θ (k + 1)² ≤ γ k / θ k²` of [Tseng2008, (15)][Tseng2008] for variable
steps (`ConvexAnalysis.fista_rate_of_weights`). -/
theorem fista_rate_of_descent (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y : ℕ → H}
    {γ t : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, γ (k + 1) * (t (k + 1) ^ 2 - t (k + 1)) ≤ γ k * t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ ‖x 0 - xs‖ ^ 2 / (2 * γ N * t N ^ 2) := by
  choose r hr using fun k ↦ exists_coe_proxGradStep hg hglsc hgp (hγ k) f' (y k)
  have hrk : ∀ k, g (x (k + 1)) = r k := fun k ↦ (hx k).symm ▸ hr k
  have hE := fista_lyapunov_le_of_descent hf hf' hg hglsc hgp hγ ht0 ht1 htt hy0 hx hdesc hy hrk
    hs hmin N
  refine ⟨r N, hrk N, ?_⟩
  have htN : 0 < t N := lt_of_lt_of_le one_pos (ht1 N)
  have hγN := hγ N
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖t N • x (N + 1) - (t N - 1) • x N - xs‖]

/-- **Rate of FISTA** ([Beck–Teboulle][BeckTeboulle2009]); the bound is in the proof of
[Beck, Theorem 10.34][Beck], and [Beck, Remark 10.35][Beck] allows the weights below when also
`t k ≥ (k + 2) / 2`, which is not needed here. With momentum
weights `t 0 = 1`, `t k ≥ 1`, `t (k + 1)² - t (k + 1) ≤ t k²`, the iteration `y 0 = x 0`,
`x (k + 1) = prox_{g / L} (y k - f' (y k) / L)`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)` satisfies
`F (x (N + 1)) - F x⋆ ≤ L ‖x 0 - x⋆‖² / (2 t N²)` for a minimizer `x⋆` of `F = f + g`. The Lyapunov
function `fista_lyapunov_le` is at most `L / 2 ‖x 0 - x⋆‖²`. This is the case `γ k = 1 / L` of
`fista_rate_of_descent`. -/
theorem fista_rate (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y : ℕ → H} {t : ℕ → ℝ} (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {xs : H}
    {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ L * ‖x 0 - xs‖ ^ 2 / (2 * t N ^ 2) := by
  obtain ⟨r, hr, h⟩ := fista_rate_of_descent (γ := fun _ ↦ L⁻¹) hf hf' hg hglsc hgp
    (fun _ ↦ inv_pos.2 hL0) ht0 ht1 (fun k ↦ mul_le_mul_of_nonneg_left (htt k) (inv_pos.2 hL0).le)
    hy0 hx (fista_descent_inv hf' hL0 hL) hy hs hmin N
  refine ⟨r, hr, h.trans_eq ?_⟩
  field_simp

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

/-- The subgradient inequality in the form `f x - f y ≤ ⟪u, x - y⟫` for `u ∈ ∂f x`. -/
theorem sub_le_inner_of_hasSubgradientAt {u x : H}
    (hu : HasSubgradientAt (fun y ↦ (f y : EReal)) u x) (y : H) :
    f x - f y ≤ ⟪u, x - y⟫_ℝ := by
  have h := hasSubgradientAt_coe_iff.1 hu y
  rw [real_inner_comm, ← neg_sub x y, inner_neg_right] at h
  linarith

/-- The best of `N` weighted values: if `t k ≥ 0`, `∑_{k < N} t k > 0` and
`2 ∑_{k < N} t k e k ≤ R`, then some `k < N` has `e k ≤ R / (2 ∑_{k < N} t k)`. -/
theorem exists_le_div_of_two_mul_sum_mul_le {e : ℕ → ℝ} {R : ℝ} {N : ℕ} (ht : ∀ k, 0 ≤ t k)
    (hN : 0 < ∑ k ∈ range N, t k) (h : 2 * ∑ k ∈ range N, t k * e k ≤ R) :
    ∃ k < N, e k ≤ R / (2 * ∑ k ∈ range N, t k) := by
  have hNe : (range N).Nonempty := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hN
    · exact ⟨0, mem_range.2 h⟩
  obtain ⟨k, hk, hmin⟩ := (range N).exists_min_image e hNe
  refine ⟨k, mem_range.1 hk, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h2 : e k * ∑ j ∈ range N, t j ≤ ∑ j ∈ range N, t j * e j := by
    rw [mul_sum]
    exact sum_le_sum fun j hj ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hmin j hj) (ht j)
  linarith

/-- The **basic inequality of the subgradient method** with the subgradient norms: for
`x (k + 1) = x k - t k • u k` with `u k ∈ ∂f (x k)` and `t k ≥ 0`,
`2 ∑_{k < N} t k (f (x k) - f y) ≤ ‖x 0 - y‖² + ∑_{k < N} t k² ‖u k‖²` for every `y`
([Beck, Lemma 8.24][Beck] before bounding `‖u k‖`). -/
theorem subgradientMethod_le_of_norm
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (y : H) (N : ℕ) :
    2 * ∑ k ∈ range N, t k * (f (x k) - f y) ≤
      ‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, t k ^ 2 * ‖u k‖ ^ 2 := by
  have hstep : ∀ k, ‖x (k + 1) - y‖ ^ 2 ≤
      ‖x k - y‖ ^ 2 - 2 * (t k * (f (x k) - f y)) + t k ^ 2 * ‖u k‖ ^ 2 := by
    intro k
    have h1 := (hasSubgradientAt_coe_iff.1 (hu k)) y
    rw [hx k, show x k - t k • u k - y = (x k - y) - t k • u k by abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg (ht k), mul_pow]
    have e : ⟪y - x k, u k⟫_ℝ = -⟪x k - y, u k⟫_ℝ := by rw [← neg_sub, inner_neg_left]
    rw [e] at h1
    have := mul_le_mul_of_nonneg_left (show f (x k) - f y ≤ ⟪x k - y, u k⟫_ℝ by linarith) (ht k)
    linarith
  have key : 2 * ∑ k ∈ range N, t k * (f (x k) - f y) - ∑ k ∈ range N, t k ^ 2 * ‖u k‖ ^ 2 ≤
      ‖x 0 - y‖ ^ 2 - ‖x N - y‖ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact (sum_le_sum fun k _ ↦ by linarith [hstep k]).trans_eq
      (sum_range_sub' (fun k ↦ ‖x k - y‖ ^ 2) N)
  linarith [sq_nonneg ‖x N - y‖]

/-- **Subgradient method** [Beck, Lemma 8.24][Beck] (there with a constraint set and a
minimizer `y`): for `x (k + 1) = x k - t k • u k` with
`u k ∈ ∂f (x k)`, `‖u k‖ ≤ G` and `t k ≥ 0`,
`2 ∑_{k < N} t k (f (x k) - f y) ≤ ‖x 0 - y‖² + G² ∑_{k < N} t k²` for every `y`. -/
theorem subgradientMethod_le (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (N : ℕ) :
    2 * ∑ k ∈ range N, t k * (f (x k) - f y) ≤ ‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2 := by
  refine (subgradientMethod_le_of_norm hu hx ht y N).trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  exact sum_le_sum fun k _ ↦ by
    rw [mul_comm (G ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG k) 2) (sq_nonneg _)

/-- The best iterate of the subgradient method: some `k < N` has
`f (x k) - f y ≤ (‖x 0 - y‖² + G² ∑ t k²) / (2 ∑ t k)`. -/
theorem exists_subgradientMethod_le (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    {N : ℕ} (htN : 0 < ∑ k ∈ range N, t k) :
    ∃ k < N, f (x k) - f y ≤
      (‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2) / (2 * ∑ k ∈ range N, t k) :=
  exists_le_div_of_two_mul_sum_mul_le (e := fun k ↦ f (x k) - f y) ht htN
    (subgradientMethod_le hu hx ht hG y N)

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

/-- **Square-summed steps over summed steps**: for steps `t k ≥ 0` with `t k → 0` and
`∑ t k = ∞`, `∑_{k < N} t k² / ∑_{k < N} t k → 0`, the condition (8.28) of
[Beck, Theorem 8.25][Beck]. -/
theorem tendsto_sum_sq_div_sum_of_tendsto_zero (ht : ∀ k, 0 ≤ t k)
    (h0 : Tendsto t atTop (𝓝 0)) (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop) :
    Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 h0 (ε / 2) (half_pos hε)
  set C := ∑ k ∈ range K, t k ^ 2
  -- `t k² ≤ (ε / 2) t k` from `K` on, so `∑_{k < N} t k² ≤ C + (ε / 2) ∑_{k < N} t k`
  have hbound : ∀ N, ∑ k ∈ range N, t k ^ 2 ≤ C + ε / 2 * ∑ k ∈ range N, t k := by
    intro N
    have h1 : ∀ k ∈ range N, t k ^ 2 ≤ (if k < K then t k ^ 2 else 0) + ε / 2 * t k := by
      intro k _
      split_ifs with hk
      · nlinarith [ht k]
      · have h := hK k (not_lt.1 hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht k)] at h
        nlinarith [ht k]
    calc ∑ k ∈ range N, t k ^ 2
        ≤ ∑ k ∈ range N, ((if k < K then t k ^ 2 else 0) + ε / 2 * t k) := sum_le_sum h1
      _ = ∑ k ∈ range N, (if k < K then t k ^ 2 else 0) + ε / 2 * ∑ k ∈ range N, t k := by
        rw [sum_add_distrib, mul_sum]
      _ ≤ C + ε / 2 * ∑ k ∈ range N, t k := by
        gcongr
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
            exact hk.2)
          fun _ _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hsum (2 * C / ε + 1))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hS := hN₀ N hN
  have hSpos : 0 < ∑ k ∈ range N, t k := by
    have : 0 ≤ 2 * C / ε := by positivity
    linarith
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) hSpos.le), div_lt_iff₀ hSpos]
  have h1 : 2 * C / ε < ∑ k ∈ range N, t k := by linarith
  rw [div_lt_iff₀ hε] at h1
  linarith [hbound N]

/-- Steps `t k ≥ 0`, not all `0`, with `∑_{k < N} t k² / ∑_{k < N} t k → 0` (the condition
(8.28) of [Beck, Theorem 8.25][Beck]) satisfy `∑ t k = ∞`, as [Beck] remarks in the proof. -/
theorem tendsto_sum_atTop_of_tendsto_sum_sq_div (ht : ∀ k, 0 ≤ t k) (htk : ∃ k, 0 < t k)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop := by
  obtain ⟨j, hj⟩ := htk
  have hmono : Monotone fun N ↦ ∑ k ∈ range N, t k := fun a b hab ↦
    sum_le_sum_of_subset_of_nonneg (range_mono hab) fun k _ _ ↦ ht k
  have hsingle : ∀ N, j < N → t j ≤ ∑ k ∈ range N, t k := fun N hN ↦
    single_le_sum (fun k _ ↦ ht k) (mem_range.2 hN)
  refine tendsto_atTop_atTop_of_monotone' hmono ?_
  rintro ⟨B, hB⟩
  have hBpos : 0 < B := hj.trans_le ((hsingle (j + 1) (by omega)).trans (hB ⟨j + 1, rfl⟩))
  obtain ⟨N, hN, hNj⟩ := ((hdiv.eventually (gt_mem_nhds (show (0 : ℝ) < t j ^ 2 / B by
    positivity))).and (eventually_gt_atTop j)).exists
  have hS : 0 < ∑ k ∈ range N, t k := hj.trans_le (hsingle N hNj)
  have hsq : t j ^ 2 ≤ ∑ k ∈ range N, t k ^ 2 :=
    single_le_sum (f := fun k ↦ t k ^ 2) (fun k _ ↦ sq_nonneg _) (mem_range.2 hNj)
  have := div_le_div₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) hsq hS (hB ⟨N, rfl⟩)
  linarith

/-- **Convergence of the subgradient method** [Beck, Theorem 8.25][Beck], the unconstrained case
(`C = H`): if `∑ t k = ∞` and `∑_{k < N} t k² / ∑_{k < N} t k → 0`, then for every `y` and
`ε > 0` some iterate has `f (x k) - f y < ε`; for a minimizer `y` the best value converges to the
minimum (`ConvexAnalysis.subgradientMethod_tendsto_inf'_of_tendsto_div`). [Beck] assumes
positive steps, which give `∑ t k = ∞`
(`ConvexAnalysis.exists_subgradientMethod_lt_of_tendsto_div_of_pos`); here steps may vanish. -/
theorem exists_subgradientMethod_lt_of_tendsto_div
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε := by
  have h1 : Tendsto (fun N ↦ ‖x 0 - y‖ ^ 2 / (2 * ∑ k ∈ range N, t k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsum.const_mul_atTop two_pos)
  have h2 : Tendsto (fun N ↦ G ^ 2 / 2 * ((∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k))
      atTop (𝓝 0) := by
    simpa using hdiv.const_mul (G ^ 2 / 2)
  obtain ⟨N, hN1, hN2, hN3⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
    ((h2.eventually (gt_mem_nhds (half_pos hε))).and (hsum.eventually_gt_atTop 0))).exists
  obtain ⟨k, -, hk⟩ := exists_subgradientMethod_le hu hx ht hG y hN3
  refine ⟨k, hk.trans_lt ?_⟩
  have e : (‖x 0 - y‖ ^ 2 + G ^ 2 * ∑ k ∈ range N, t k ^ 2) / (2 * ∑ k ∈ range N, t k) =
      ‖x 0 - y‖ ^ 2 / (2 * ∑ k ∈ range N, t k) +
        G ^ 2 / 2 * ((∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) := by
    field_simp
  rw [e]
  linarith

/-- **Convergence of the subgradient method** under the hypotheses of
[Beck, Theorem 8.25][Beck], the unconstrained case (`C = H`): steps `t k ≥ 0`, not all `0` (Beck:
all positive), with `∑_{k < N} t k² / ∑_{k < N} t k → 0`; then for every `y` and `ε > 0` some
iterate has `f (x k) - f y < ε`. -/
theorem exists_subgradientMethod_lt_of_tendsto_div_of_pos
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (htk : ∃ k, 0 < t k)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε :=
  exists_subgradientMethod_lt_of_tendsto_div hu hx ht hG y
    (tendsto_sum_atTop_of_tendsto_sum_sq_div ht htk hdiv) hdiv hε

/-- **The best value of the subgradient method converges to the minimum**
[Beck, Theorem 8.25][Beck], the unconstrained case (`C = H`): if `∑ t k = ∞` and
`∑_{k < N} t k² / ∑_{k < N} t k → 0`, then for a minimizer `y` of `f`,
`min_{k ≤ N} f (x k) → f y`. -/
theorem subgradientMethod_tendsto_inf'_of_tendsto_div
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) {y : H}
    (hy : IsMinOn f univ y) (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    (hdiv : Tendsto (fun N ↦ (∑ k ∈ range N, t k ^ 2) / ∑ k ∈ range N, t k) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (range (N + 1)).inf' nonempty_range_add_one fun k ↦ f (x k)) atTop
      (𝓝 (f y)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun N ↦
    ha.trans_le ((le_inf'_iff _ _).2 fun k _ ↦ isMinOn_univ_iff.1 hy (x k)), fun b hb ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_subgradientMethod_lt_of_tendsto_div hu hx ht hG y hsum hdiv
    (sub_pos.2 hb)
  filter_upwards [eventually_ge_atTop k] with N hN
  exact (inf'_le _ (mem_range.2 (Nat.lt_succ_of_le hN))).trans_lt (by linarith)

/-- The subgradient method with **steps `t k → 0` and `∑ t k = ∞`** [Beck, Theorem 8.25][Beck],
the unconstrained case (`C = H`), whose condition (8.28) these steps satisfy
(`ConvexAnalysis.tendsto_sum_sq_div_sum_of_tendsto_zero`): for every `y` and `ε > 0` some
iterate has `f (x k) - f y < ε`. -/
theorem exists_subgradientMethod_lt_of_tendsto_zero
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (h0 : Tendsto t atTop (𝓝 0)) (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε :=
  exists_subgradientMethod_lt_of_tendsto_div hu hx ht hG y hsum
    (tendsto_sum_sq_div_sum_of_tendsto_zero ht h0 hsum) hε

/-- **The best value of the subgradient method converges to the minimum** for steps `t k → 0`,
`∑ t k = ∞` [Beck, Theorem 8.25][Beck], the unconstrained case (`C = H`): for a minimizer `y` of
`f`, `min_{k ≤ N} f (x k) → f y`. -/
theorem subgradientMethod_tendsto_inf'_of_tendsto_zero
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) {y : H}
    (hy : IsMinOn f univ y) (h0 : Tendsto t atTop (𝓝 0))
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop) :
    Tendsto (fun N ↦ (range (N + 1)).inf' nonempty_range_add_one fun k ↦ f (x k)) atTop
      (𝓝 (f y)) :=
  subgradientMethod_tendsto_inf'_of_tendsto_div hu hx ht hG hy hsum
    (tendsto_sum_sq_div_sum_of_tendsto_zero ht h0 hsum)

/-- The subgradient method with **diminishing steps**: if `∑ t k = ∞` and `∑ t k² < ∞`, then for
every `y` and `ε > 0` some iterate has `f (x k) - f y < ε`. For a minimizer `y` this says that the
best value converges to the minimum. Square-summable steps tend to `0`, so this is a case of
`ConvexAnalysis.exists_subgradientMethod_lt_of_tendsto_zero`. -/
theorem exists_subgradientMethod_lt_of_diminishing
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, t k) atTop atTop)
    {C : ℝ} (hsq : ∀ N, ∑ k ∈ range N, t k ^ 2 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, f (x k) - f y < ε := by
  have h2 : Tendsto (fun k ↦ t k ^ 2) atTop (𝓝 0) :=
    (summable_of_sum_range_le (fun k ↦ sq_nonneg (t k)) hsq).tendsto_atTop_zero
  have e : (fun k ↦ √(t k ^ 2)) = t := funext fun k ↦ Real.sqrt_sq (ht k)
  have h0 : Tendsto t atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    rwa [Real.sqrt_zero, Function.comp_def, e] at this
  exact exists_subgradientMethod_lt_of_tendsto_zero hu hx ht hG y h0 hsum hε

/-- The subgradient method with **normalized steps**, a variant of
[Nesterov, Theorem 3.2.2][Nesterov]: for `x (k + 1) = x k - t k • u k` with `u k ∈ ∂f (x k)`,
`‖u k‖ ≤ G`, `t k ≥ 0` and step lengths `h k` with `t k ‖u k‖ = h k` whenever `u k ≠ 0`, some
`k < N` has `f (x k) - f y ≤ G (‖x 0 - y‖² + ∑_{k < N} h k²) / (2 ∑_{k < N} h k)`, for every `y`
and `N` with `∑_{k < N} h k > 0`. If `u k = 0`, then `x k` is a minimizer and the bound holds at
`k`. [Nesterov] takes `t k = h k / ‖u k‖`, a constraint set and, for `G`, the Lipschitz constant
of `f` on a ball `B(x⋆, R)` around a minimizer with `R ≥ ‖x 0 - x⋆‖`; here `G` bounds the
subgradients along the iterates. -/
theorem exists_subgradientMethod_le_of_mul_norm_eq
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) {h : ℕ → ℝ}
    (hh : ∀ k, u k ≠ 0 → t k * ‖u k‖ = h k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H) {N : ℕ}
    (hN : 0 < ∑ k ∈ range N, h k) :
    ∃ k < N, f (x k) - f y ≤
      G * (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) / (2 * ∑ k ∈ range N, h k) := by
  have hNe : (range N).Nonempty := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hN
    · exact ⟨0, mem_range.2 h⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hR : 0 ≤ G * (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) / (2 * ∑ k ∈ range N, h k) := by
    positivity
  -- a vanishing subgradient before `N` gives a minimizer
  by_cases h0 : ∃ k < N, u k = 0
  · obtain ⟨k, hk, hk0⟩ := h0
    refine ⟨k, hk, le_trans ?_ hR⟩
    have := hasSubgradientAt_coe_iff.1 (hu k) y
    rw [hk0, inner_zero_right, add_zero] at this
    linarith
  push Not at h0
  obtain ⟨k, hk, hmin⟩ := (range N).exists_min_image (fun k ↦ f (x k)) hNe
  refine ⟨k, mem_range.1 hk, ?_⟩
  have hh' : ∀ j ∈ range N, t j * ‖u j‖ = h j := fun j hj ↦ hh j (h0 j (mem_range.1 hj))
  have h1 := subgradientMethod_le_of_norm hu hx ht y N
  have e : ∑ j ∈ range N, t j ^ 2 * ‖u j‖ ^ 2 = ∑ j ∈ range N, h j ^ 2 :=
    sum_congr rfl fun j hj ↦ by rw [← hh' j hj, mul_pow]
  rw [e] at h1
  rcases le_or_gt (f (x k) - f y) 0 with hm | hm
  · exact hm.trans hR
  rw [le_div_iff₀ (by positivity)]
  -- `h j m ≤ G t j (f (x j) - f y)` with `m = f (x k) - f y > 0`
  have h2 : (f (x k) - f y) * ∑ j ∈ range N, h j ≤ G * ∑ j ∈ range N, t j * (f (x j) - f y) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hj1 : h j ≤ t j * G := hh' j hj ▸ mul_le_mul_of_nonneg_left (hG j) (ht j)
    have hj2 : f (x k) - f y ≤ f (x j) - f y := by linarith [hmin j hj]
    calc (f (x k) - f y) * h j ≤ (f (x k) - f y) * (t j * G) :=
          mul_le_mul_of_nonneg_left hj1 hm.le
      _ ≤ G * (t j * (f (x j) - f y)) := by
          nlinarith [mul_nonneg (ht j) hG0, mul_le_mul_of_nonneg_left hj2 (mul_nonneg (ht j) hG0)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hG0]

/-- The subgradient method with **steps of fixed length** `t k ‖u k‖ = s > 0` whenever
`u k ≠ 0` (so `‖x (k + 1) - x k‖ = s` until a minimizer is reached; the case `h k = s` of the
variant `ConvexAnalysis.exists_subgradientMethod_le_of_mul_norm_eq` of
[Nesterov, Theorem 3.2.2][Nesterov]): some `k < N`, `N > 0`, has
`f (x k) - f y ≤ G ‖x 0 - y‖² / (2 N s) + G s / 2`. -/
theorem exists_subgradientMethod_le_of_mul_norm_eq_const
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) {s : ℝ} (hs : 0 < s)
    (hts : ∀ k, u k ≠ 0 → t k * ‖u k‖ = s) (hG : ∀ k, ‖u k‖ ≤ G) (y : H) {N : ℕ} (hN : 0 < N) :
    ∃ k < N, f (x k) - f y ≤ G * ‖x 0 - y‖ ^ 2 / (2 * N * s) + G * s / 2 := by
  have hNs : 0 < ∑ k ∈ range N, (fun _ ↦ s) k := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    positivity
  obtain ⟨k, hk, h⟩ := exists_subgradientMethod_le_of_mul_norm_eq (h := fun _ ↦ s) hu hx ht hts hG
    y hNs
  refine ⟨k, hk, h.trans (le_of_eq ?_)⟩
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- The subgradient method with **normalized steps** `t k ‖u k‖ = h k` (whenever `u k ≠ 0`),
`h k → 0` and `∑ h k = ∞`, the step lengths (3.2.14) of [Nesterov, Theorem 3.2.2][Nesterov] in the
variant `ConvexAnalysis.exists_subgradientMethod_le_of_mul_norm_eq`: for every `y` and `ε > 0`
some iterate has `f (x k) - f y < ε`. -/
theorem exists_subgradientMethod_lt_of_mul_norm_eq_of_tendsto_zero
    (hu : ∀ k, HasSubgradientAt (fun y ↦ (f y : EReal)) (u k) (x k))
    (hx : ∀ k, x (k + 1) = x k - t k • u k) (ht : ∀ k, 0 ≤ t k) {h : ℕ → ℝ}
    (hh0 : ∀ k, 0 ≤ h k) (hh : ∀ k, u k ≠ 0 → t k * ‖u k‖ = h k) (hG : ∀ k, ‖u k‖ ≤ G) (y : H)
    (h0 : Tendsto h atTop (𝓝 0)) (hsum : Tendsto (fun N ↦ ∑ k ∈ range N, h k) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∃ k, f (x k) - f y < ε := by
  have hdiv := tendsto_sum_sq_div_sum_of_tendsto_zero hh0 h0 hsum
  have h1 : Tendsto (fun N ↦ G * ‖x 0 - y‖ ^ 2 / (2 * ∑ k ∈ range N, h k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsum.const_mul_atTop two_pos)
  have h2 : Tendsto (fun N ↦ G / 2 * ((∑ k ∈ range N, h k ^ 2) / ∑ k ∈ range N, h k))
      atTop (𝓝 0) := by
    simpa using hdiv.const_mul (G / 2)
  obtain ⟨N, hN1, hN2, hN3⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
    ((h2.eventually (gt_mem_nhds (half_pos hε))).and (hsum.eventually_gt_atTop 0))).exists
  obtain ⟨k, -, hk⟩ := exists_subgradientMethod_le_of_mul_norm_eq hu hx ht hh hG y hN3
  refine ⟨k, hk.trans_lt ?_⟩
  have e : G * (‖x 0 - y‖ ^ 2 + ∑ k ∈ range N, h k ^ 2) / (2 * ∑ k ∈ range N, h k) =
      G * ‖x 0 - y‖ ^ 2 / (2 * ∑ k ∈ range N, h k) +
        G / 2 * ((∑ k ∈ range N, h k ^ 2) / ∑ k ∈ range N, h k) := by
    field_simp
  rw [e]
  linarith

section Lipschitz

open scoped NNReal

/-- **Lipschitz functions have bounded subgradients** [Beck, Theorem 3.61][Beck] (b), (i) ⇒ (ii):
if `f` is `K`-Lipschitz on a neighbourhood `U` of `x`, every subgradient of `f` at `x` has norm at
most `K`. No convexity is needed. -/
theorem LipschitzOnWith.norm_le_of_hasSubgradientAt {K : ℝ≥0} {U : Set H} {x₀ u₀ : H}
    (hU : U ∈ 𝓝 x₀) (hf : LipschitzOnWith K f U)
    (hu : HasSubgradientAt (fun y ↦ (f y : EReal)) u₀ x₀) : ‖u₀‖ ≤ K := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hM : ∀ y ∈ Metric.ball x₀ δ, (f y : EReal) ≤ ((f x₀ + K * δ : ℝ) : EReal) := by
    intro y hy
    rw [EReal.coe_le_coe_iff]
    have h1 := hf.dist_le_mul y (hball hy) x₀ (hball (Metric.mem_ball_self hδ))
    rw [Real.dist_eq] at h1
    have h2 : K * dist y x₀ ≤ K * δ :=
      mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hy).le K.2
    linarith [le_abs_self (f y - f x₀)]
  have h := norm_le_of_mem_subdifferential hδ hM hu
  rwa [EReal.toReal_coe, add_sub_cancel_left, mul_div_assoc, div_self hδ.ne', mul_one] at h

/-- **Bounded subgradients give a Lipschitz function** [Beck, Theorem 3.61][Beck] (a): if `f` has
a subgradient of norm at most `K` at every point of `U`, then `f` is `K`-Lipschitz on `U`. No
convexity of `f` and no convexity or openness of `U` is needed, and other subgradients may be
larger (`max 0 (2 x)` on `(-∞, 0]` is constant, with `∂f 0 = [0, 2]`). -/
theorem lipschitzOnWith_of_norm_le {K : ℝ≥0} {U : Set H}
    (hK : ∀ z ∈ U, ∃ v, HasSubgradientAt (fun y ↦ (f y : EReal)) v z ∧ ‖v‖ ≤ K) :
    LipschitzOnWith K f U := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  obtain ⟨v, hv, hvK⟩ := hK a ha
  obtain ⟨w, hw, hwK⟩ := hK b hb
  have h1 := hasSubgradientAt_coe_iff.1 hv b
  have h2 := hasSubgradientAt_coe_iff.1 hw a
  have h3 := real_inner_le_norm (a - b) v
  have h4 := real_inner_le_norm (b - a) w
  have h5 := mul_le_mul_of_nonneg_left hvK (norm_nonneg (a - b))
  have h6 := mul_le_mul_of_nonneg_left hwK (norm_nonneg (b - a))
  have e1 : ⟪b - a, v⟫_ℝ = -⟪a - b, v⟫_ℝ := by rw [← inner_neg_left, neg_sub]
  have e2 : ⟪a - b, w⟫_ℝ = -⟪b - a, w⟫_ℝ := by rw [← inner_neg_left, neg_sub]
  rw [norm_sub_rev b a] at h4 h6
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  constructor <;> linarith

/-- **Lipschitz continuity and bounded subgradients** [Beck, Theorem 3.61][Beck] (b): a convex
`f : H → ℝ` continuous on an open set `U` is `K`-Lipschitz on `U` iff all its subgradients at
points of `U` have norm at most `K`. [Beck] states it for a proper convex
`f : E → (-∞, ∞]` on a finite-dimensional space and `U ⊆ int dom f`; here `f` is real valued and
`H` any real inner product space, where continuity gives the subgradients. A convex `f : H → ℝ`
continuous at one point is continuous everywhere ([BC, Theorem 8.38][BC]), so for `U ≠ ∅` the
hypothesis `hc` amounts to continuity of `f`. -/
theorem lipschitzOnWith_iff_norm_le [CompleteSpace H] (hf : ConvexOn ℝ univ f) {U : Set H}
    (hU : IsOpen U) (hc : ContinuousOn f U) {K : ℝ≥0} :
    LipschitzOnWith K f U ↔
      ∀ z ∈ U, ∀ v, HasSubgradientAt (fun y ↦ (f y : EReal)) v z → ‖v‖ ≤ K := by
  refine ⟨fun hL z hz v hv ↦ LipschitzOnWith.norm_le_of_hasSubgradientAt (hU.mem_nhds hz) hL hv,
    fun hK ↦ lipschitzOnWith_of_norm_le fun z hz ↦ ?_⟩
  obtain ⟨v, hv⟩ := (convexFun_coe_iff.2 hf).nonempty_subdifferential_of_continuousAt
    (continuous_coe_real_ereal.continuousAt.comp (hc.continuousAt (hU.mem_nhds hz)))
    (by simp [effectiveDomain]) (EReal.bot_lt_coe _)
  exact ⟨v, hv, hK z hz v hv⟩

/-- **Lipschitz continuity and bounded subgradients**, global form: a continuous convex
`f : H → ℝ` is `K`-Lipschitz iff all its subgradients have norm at most `K`
([Beck, Theorem 3.61][Beck] with `X = E`, there for proper convex `f : E → (-∞, ∞]` with
`dom f = E` in finite dimension; here in any real inner product space). So the bound
`‖u k‖ ≤ G` of the subgradient method holds with `G = K` for a `K`-Lipschitz `f`. -/
theorem lipschitzWith_iff_norm_le [CompleteSpace H] (hf : ConvexOn ℝ univ f) (hc : Continuous f)
    {K : ℝ≥0} :
    LipschitzWith K f ↔ ∀ z v, HasSubgradientAt (fun y ↦ (f y : EReal)) v z → ‖v‖ ≤ K := by
  rw [← lipschitzOnWith_univ, lipschitzOnWith_iff_norm_le hf isOpen_univ hc.continuousOn]
  simp

end Lipschitz

end Subgradient

end ConvexAnalysis
