/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Algorithms
public import ConvexAnalysis.Smoothing

/-!
# The complexity of the smoothing technique

The smoothing technique solves the nonsmooth problem `min H` with `H = f + h + g`, `h` convex
and nonsmooth, `f` convex with an `L_f`-Lipschitz gradient and `g` proper, lower semicontinuous
and convex: FISTA with the Beck–Teboulle weights is applied to the smoothed problem
`min f + h_μ + g` (S-FISTA, [Beck, Section 10.8.4][Beck]). If `h_μ` is a `μ⁻¹`-smooth
approximation of `h` with parameters `(α, β)` ([Beck, Definition 10.43][Beck]), that is convex
and differentiable with an `α / μ`-Lipschitz gradient and `h_μ ≤ h ≤ h_μ + β μ`, then `N + 1`
steps with step `1 / L̃`, `L̃ ≥ α / μ + L_f`, give
`H (x (N + 1)) - H z ≤ β μ + 2 L̃ ‖x 0 - z‖² / (N + 2)²`, and the choice
`μ = √(2 α / β) R / (N + 2)` gives `2 √(2 α β) R / (N + 2) + 2 L_f R² / (N + 2)²`. So `O(1 / ε)`
steps reach accuracy `ε`, against `O(1 / ε²)` for the subgradient method.

The instances are Nesterov's smoothing of the max-type function
`h x = sup_{u ∈ Q} (⟪A x, u⟫ - φ u)` of `Smoothing.lean` with a `σ`-strongly convex
prox-function `0 ≤ d ≤ D` on `Q` (`α = ‖A‖² / σ`, `β = D`), the Moreau envelope of an
`ℓ`-Lipschitz convex `h` (`α = 1`, `β = ℓ² / 2`) and the Huber function, the smoothing of the
norm (`α = 1`, `β = 1 / 2`).

## Main statements

* `ConvexAnalysis.sfista_rate_of_smoothApprox`: the bound
  `H (x (N + 1)) - H z ≤ β μ + 2 L̃ ‖x 0 - z‖² / (N + 2)²` for any `μ⁻¹`-smooth approximation
  `h_μ` of `h` with parameters `(α, β)`, step `1 / L̃` with `L̃ ≥ α / μ + L_f`, and every
  comparison point `z` in the domain of `g`.
* `ConvexAnalysis.sfista_complexity_of_smoothApprox`: the **`O(1 / ε)` complexity of S-FISTA**:
  with `μ = √(2 α / β) R / (N + 2)`, `L̃ = α / μ + L_f` and `‖x 0 - z‖ ≤ R`,
  `H (x (M + 1)) - H z ≤ 2 √(2 α β) R / (N + 2) + 2 L_f R² / (N + 2)²` for every `M ≥ N`.
* `ConvexAnalysis.sfista_rate` and `ConvexAnalysis.sfista_complexity`: the same for **Nesterov's
  smoothing**, with `μ = √2 ‖A‖ R / ((N + 2) √(σ D))` and the bound
  `2 √2 ‖A‖ R √(D / σ) / (N + 2) + 2 L_f R² / (N + 2)²`;
  `ConvexAnalysis.sfista_complexity_nonsmooth` is the case `f = 0`, the problem `min h + g`.
* `ConvexAnalysis.sfista_complexity_moreauEnvelope`: S-FISTA with the **Moreau envelope** of an
  `ℓ`-Lipschitz convex `h`, `μ = 2 R / (ℓ (N + 2))`:
  `H (x (M + 1)) - H z ≤ 2 ℓ R / (N + 2) + 2 L_f R² / (N + 2)²`.
* `ConvexAnalysis.sfista_complexity_huber`: S-FISTA with the **Huber function** for `h = ‖·‖`,
  `μ = 2 R / (N + 2)`: `H (x (M + 1)) - H z ≤ 2 R / (N + 2) + 2 L_f R² / (N + 2)²`.

## Implementation notes

The library states the Euclidean (Hilbert space) case of the smoothing, as `Smoothing.lean` does.
The comparison point `z` is arbitrary (`ConvexAnalysis.fista_rate_beckTeboulle_of_mem_dom`), so
neither a minimizer of `H` or of the smoothed problem nor bounded level sets are assumed; for a
minimizer `z` the bounds are bounds on `H (x (N + 1)) - min H`. For Nesterov's smoothing,
boundedness of `Q` is not assumed separately: it follows from `0 ≤ d ≤ D` on `Q` and the
`σ`-strong convexity of `d`, `diam Q ≤ √(8 D / σ)` (`ConvexAnalysis.diam_le_of_strongConvexOn`).
Beck's smooth approximations are not a structure here: the conditions of
[Beck, Definition 10.43][Beck] (convexity, the gradient and its Lipschitz constant `α / μ`, and
`h_μ ≤ h ≤ h_μ + β μ`) are hypotheses of `ConvexAnalysis.sfista_rate_of_smoothApprox`.

The results differ from the sources in setting and constants:
* [Beck, Theorem 10.57][Beck] assumes bounded level sets of `H` (Assumption 10.56(D)), from which
  its proof obtains a minimizer `x⋆_μ` of the smoothed problem, and a nonempty optimal set of `H`
  (Assumption 10.56(E)); it states the result as an iteration count for accuracy `ε`, with `μ`
  depending on `ε`. In its proof the bound `2 (L_f + α / μ) ‖x 0 - x⋆_μ‖² / (k + 1)² + β μ` on
  `H (x k) - min H` ((10.67)–(10.69)) is `ConvexAnalysis.sfista_rate_of_smoothApprox` with
  `k = N + 1`, but with the minimizer `x⋆_μ` of the smoothed problem in place of `z`; our `μ` is
  Beck's (10.71) with `K = N + 2` and `Λ = R²`, and as in Beck the bound holds for all `k ≥ K`.
* [Nesterov, Theorem 6.1.3][Nesterov] uses the method of similar triangles (6.1.19) on a bounded
  `Q₁` with a prox-function `d₁ ≤ D₁` on `Q₁`, and bounds the primal-dual gap after `N` steps by
  `4 ‖A‖ √(D₁ D₂) / √(N (N + 1)) + 4 M D₁ / (N (N + 1))` (`σ = 1`, `M = L_f`). With
  `d₁ = ½ ‖· - x 0‖²` and `D₁ = R² / 2` this is
  `2 √2 ‖A‖ R √D₂ / √(N (N + 1)) + 2 M R² / (N (N + 1))`. After `k = N + 1` steps
  `ConvexAnalysis.sfista_complexity` bounds the primal gap by
  `2 √2 ‖A‖ R √(D / σ) / (k + 1) + 2 L_f R² / (k + 1)²`, which for `σ = 1` is at most Nesterov's
  expression at `N = k`; it needs `R ≥ ‖x 0 - z‖` only, not a bounded feasible set, but gives no
  dual solution.

## References

* [Yu. Nesterov, *Smooth minimization of non-smooth functions*][Nesterov2005], Math. Program. 103
  (2005), 127–152.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 6.1.4, Theorem 6.1.3.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Section 10.8.4,
  Definition 10.43, Theorems 10.51 and 10.57, Examples 10.53 and 10.59.

## Tags

smoothing, Nesterov smoothing, S-FISTA, FISTA, complexity, nonsmooth optimization, Moreau
envelope, Huber function
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {A : E →L[ℝ] V} {Q : Set V} {φ d : V → ℝ} {σ μ D : ℝ}
  {f : E → ℝ} {f' : E → E} {Lf L : ℝ} {g : E → EReal}

/-! ### S-FISTA for any smooth approximation -/

/-- **S-FISTA against any comparison point**, for any smooth approximation (the bound before the
choice of `μ` in the proof of [Beck, Theorem 10.57][Beck]): let `h_μ` be convex, with gradient
`h_μ'` that is `α / μ`-Lipschitz, and `h_μ ≤ h ≤ h_μ + β μ`, that is a `μ⁻¹`-smooth
approximation of `h` with parameters `(α, β)` ([Beck, Definition 10.43][Beck]; no sign
conditions on `α`, `β`, `μ` are needed here). Let `f` be convex with an `L_f`-Lipschitz gradient
`f'` and `g` proper, lower semicontinuous and convex. FISTA with the Beck–Teboulle weights and
step `1 / L̃`, `L̃ ≥ α / μ + L_f`, applied to `(f + h_μ) + g`, satisfies
`H (x (N + 1)) - H z ≤ β μ + 2 L̃ ‖x 0 - z‖² / (N + 2)²` for `H = f + h + g` and every `z` with
`g z` finite. No minimizer and no bounded level sets are needed. -/
theorem sfista_rate_of_smoothApprox {h hμ : E → ℝ} {hμ' : E → E} {α β : ℝ}
    (hhμ : ConvexOn ℝ univ hμ) (hhμ' : ∀ x, HasGradientAt hμ (hμ' x) x)
    (hLhμ : ∀ x y, ‖hμ' x - hμ' y‖ ≤ α / μ * ‖x - y‖) (hhμh : ∀ x, hμ x ≤ h x)
    (hhhμ : ∀ x, h x ≤ hμ x + β * μ) (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hLf : ∀ x y, ‖f' x - f' y‖ ≤ Lf * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hL0 : 0 < L)
    (hL : α / μ + Lf ≤ L) {x y : ℕ → E} {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep (fun w ↦ f' w + hμ' w) g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    {s : ℝ} (hs : g z = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + h (x (N + 1)) + r - (f z + h z + s) ≤
        β * μ + 2 * L * ‖x 0 - z‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  -- the smoothed smooth part `f + h_μ` is convex with an `L`-Lipschitz gradient
  have hF : ConvexOn ℝ univ (fun w ↦ f w + hμ w) := hf.add hhμ
  have hF' : ∀ w, HasGradientAt (fun w ↦ f w + hμ w) (f' w + hμ' w) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hf' w).hasFDerivAt.add (hhμ' w).hasFDerivAt
  have hFL : ∀ v w, ‖(f' v + hμ' v) - (f' w + hμ' w)‖ ≤ L * ‖v - w‖ := by
    intro v w
    have h1 := hLf v w
    have h2 := hLhμ v w
    have h3 := norm_add_le (f' v - f' w) (hμ' v - hμ' w)
    rw [show f' v - f' w + (hμ' v - hμ' w) = (f' v + hμ' v) - (f' w + hμ' w) by abel] at h3
    have h4 := mul_le_mul_of_nonneg_right hL (norm_nonneg (v - w))
    nlinarith
  obtain ⟨r, hr, hle⟩ := fista_rate_beckTeboulle_of_mem_dom hF hF' hL0 hFL hg hglsc hgp ht0 ht hy0
    hx hy hs N
  refine ⟨r, hr, ?_⟩
  -- `h ≤ h_μ + β μ` at `x (N + 1)` and `h_μ ≤ h` at `z`
  have h1 := hhhμ (x (N + 1))
  have h2 := hhμh z
  linarith

/-- **The `O(1 / ε)` complexity of S-FISTA** ([Beck, Theorem 10.57][Beck], with `μ` chosen for a
number of steps instead of an accuracy): in the setting of
`ConvexAnalysis.sfista_rate_of_smoothApprox`, with `α, β, R > 0`, `L_f ≥ 0`, `‖x 0 - z‖ ≤ R`,
the smoothing parameter `μ = √(2 α / β) R / (N + 2)`, which minimizes
`β μ + 2 α R² / (μ (N + 2)²)`, and the step `1 / L̃` with `L̃ = α / μ + L_f`:
`H (x (M + 1)) - H z ≤ 2 √(2 α β) R / (N + 2) + 2 L_f R² / (N + 2)²` for every `M ≥ N`. -/
theorem sfista_complexity_of_smoothApprox {h hμ : E → ℝ} {hμ' : E → E} {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hhμ : ConvexOn ℝ univ hμ) (hhμ' : ∀ x, HasGradientAt hμ (hμ' x) x)
    (hLhμ : ∀ x y, ‖hμ' x - hμ' y‖ ≤ α / μ * ‖x - y‖) (hhμh : ∀ x, hμ x ≤ h x)
    (hhhμ : ∀ x, h x ≤ hμ x + β * μ) (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hLf0 : 0 ≤ Lf)
    (hLf : ∀ x y, ‖f' x - f' y‖ ≤ Lf * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {N : ℕ} {R : ℝ} (hR0 : 0 < R)
    (hμ : μ = √(2 * α / β) * R / ((N : ℝ) + 2)) (hL : L = α / μ + Lf) {x y : ℕ → E}
    {t : ℕ → ℝ} (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2)
    (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = proxGradStep (fun w ↦ f' w + hμ' w) g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    (hR : ‖x 0 - z‖ ≤ R) {s : ℝ} (hs : g z = s) {M : ℕ} (hM : N ≤ M) :
    ∃ r : ℝ, g (x (M + 1)) = r ∧
      f (x (M + 1)) + h (x (M + 1)) + r - (f z + h z + s) ≤
        2 * √(2 * α * β) * R / ((N : ℝ) + 2) + 2 * Lf * R ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  have hK : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨r, hr, hle⟩ := sfista_rate_of_smoothApprox hhμ hhμ' hLhμ hhμh hhhμ hf hf' hLf hg hglsc
    hgp hL0 hL.ge ht0 ht hy0 hx hy hs M
  refine ⟨r, hr, hle.trans ?_⟩
  -- `‖x 0 - z‖ ≤ R` and `M ≥ N`
  have hR2 : ‖x 0 - z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  have hMN : (N : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : 2 * L * ‖x 0 - z‖ ^ 2 / ((M : ℝ) + 2) ^ 2 ≤ 2 * L * R ^ 2 / ((N : ℝ) + 2) ^ 2 := by
    gcongr
  refine (add_le_add le_rfl h1).trans (le_of_eq ?_)
  -- the arithmetic of the choice of `μ`, with `α = a²`, `β = b²`, `c = √2`
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ α = a ^ 2 :=
    ⟨√α, Real.sqrt_pos.2 hα, (Real.sq_sqrt hα.le).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ β = b ^ 2 :=
    ⟨√β, Real.sqrt_pos.2 hβ, (Real.sq_sqrt hβ.le).symm⟩
  have h2 : √(2 * a ^ 2 / b ^ 2) = √2 * (a / b) := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num), ← div_pow, Real.sqrt_sq (by positivity)]
  have h3 : √(2 * a ^ 2 * b ^ 2) = √2 * (a * b) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num), ← mul_pow, Real.sqrt_sq (by positivity)]
  have hc : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < √2 := by positivity
  rw [h2] at hμ
  rw [h3, hL, hμ]
  field_simp
  linear_combination (-(b * a * ((N : ℝ) + 2))) * hc

/-! ### Nesterov's smoothing -/

/-- Nesterov's smoothing `h_μ` of the max-type function `h = nesterovSmoothing A Q φ d 0` is a
`μ⁻¹`-smooth approximation of `h` with parameters `(‖A‖² / σ, D)`: the conditions of
[Beck, Definition 10.43][Beck], from `Smoothing.lean`. -/
private theorem nesterovSmoothing_smoothApprox (hQ : IsClosed Q) (hQne : Q.Nonempty)
    (hφ : ConvexOn ℝ Q φ) (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hd0 : ∀ u ∈ Q, 0 ≤ d u)
    (hdD : ∀ u ∈ Q, d u ≤ D) (hμ : 0 < μ) :
    ConvexOn ℝ univ (nesterovSmoothing A Q φ d μ) ∧
      (∀ x, HasGradientAt (nesterovSmoothing A Q φ d μ)
        (gradient (nesterovSmoothing A Q φ d μ) x) x) ∧
      (∀ x y, ‖gradient (nesterovSmoothing A Q φ d μ) x -
        gradient (nesterovSmoothing A Q φ d μ) y‖ ≤ ‖A‖ ^ 2 / σ / μ * ‖x - y‖) ∧
      (∀ x, nesterovSmoothing A Q φ d μ x ≤ nesterovSmoothing A Q φ d 0 x) ∧
      ∀ x, nesterovSmoothing A Q φ d 0 x ≤ nesterovSmoothing A Q φ d μ x + D * μ := by
  have e : ‖A‖ ^ 2 / σ / μ = ‖A‖ ^ 2 / (μ * σ) := by rw [div_div, mul_comm σ μ]
  refine ⟨convexOn_nesterovSmoothing hQ hQne hφ hφlsc hd hdlsc hσ hμ, fun x ↦ ?_, fun x y ↦ ?_,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_nesterovSmoothing (A := A) hQ hQne hφ hφlsc hd hdlsc
      hσ hμ x
    rw [gradient_nesterovSmoothing hφ hd hσ hμ hp hmax]
    exact hasGradientAt_nesterovSmoothing hφ hd hσ hμ hp hmax
  · rw [e]
    exact norm_gradient_nesterovSmoothing_sub_le hQ hQne hφ hφlsc hd hdlsc hσ hμ x y
  · rw [nesterovSmoothing_zero]
    exact (nesterovSmoothing_le_and_le_add hQ hQne hφ hφlsc hd hdlsc hσ hμ hd0 hdD x).1
  · rw [nesterovSmoothing_zero, mul_comm D μ]
    exact (nesterovSmoothing_le_and_le_add hQ hQne hφ hφlsc hd hdlsc hσ hμ hd0 hdD x).2

/-- **S-FISTA with Nesterov's smoothing, against any comparison point** (the bound before the
choice of `μ` in the proof of [Beck, Theorem 10.57][Beck], and (6.1.32) in the proof of
[Nesterov, Theorem 6.1.3][Nesterov] for a different method). Let
`h = nesterovSmoothing A Q φ d 0` be the max-type function and `h_μ` its smoothing with a
`σ`-strongly convex prox-function `0 ≤ d ≤ D` on `Q`, a `μ⁻¹`-smooth approximation with
parameters `(‖A‖² / σ, D)`; let `f` be convex with an `L_f`-Lipschitz gradient `f'` and `g`
proper, lower semicontinuous and convex. FISTA with the Beck–Teboulle weights and step `1 / L̃`,
`L̃ ≥ ‖A‖² / (μ σ) + L_f`, applied to `(f + h_μ) + g`, satisfies
`H (x (N + 1)) - H z ≤ μ D + 2 L̃ ‖x 0 - z‖² / (N + 2)²` for `H = f + h + g` and every `z` with
`g z` finite. No minimizer and no bounded level sets are needed, and boundedness of `Q` is not
assumed separately: it follows from `0 ≤ d ≤ D` and the strong convexity of `d`
(`ConvexAnalysis.diam_le_of_strongConvexOn`). This is the case
`α = ‖A‖² / σ`, `β = D` of `ConvexAnalysis.sfista_rate_of_smoothApprox`. -/
theorem sfista_rate (hQ : IsClosed Q) (hQne : Q.Nonempty) (hφ : ConvexOn ℝ Q φ)
    (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hd0 : ∀ u ∈ Q, 0 ≤ d u)
    (hdD : ∀ u ∈ Q, d u ≤ D) (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hLf : ∀ x y, ‖f' x - f' y‖ ≤ Lf * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hμ : 0 < μ) (hL0 : 0 < L)
    (hL : ‖A‖ ^ 2 / (μ * σ) + Lf ≤ L) {x y : ℕ → E} {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) =
      proxGradStep (fun w ↦ f' w + gradient (nesterovSmoothing A Q φ d μ) w) g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    {s : ℝ} (hs : g z = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + nesterovSmoothing A Q φ d 0 (x (N + 1)) + r -
          (f z + nesterovSmoothing A Q φ d 0 z + s) ≤
        μ * D + 2 * L * ‖x 0 - z‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := nesterovSmoothing_smoothApprox (A := A) hQ hQne hφ hφlsc hd
    hdlsc hσ hd0 hdD hμ
  obtain ⟨r, hr, hle⟩ := sfista_rate_of_smoothApprox h1 h2 h3 h4 h5 hf hf' hLf hg hglsc hgp hL0
    (by rwa [div_div, mul_comm σ μ]) ht0 ht hy0 hx hy hs N
  exact ⟨r, hr, by rwa [mul_comm D μ] at hle⟩

/-- **The `O(1 / ε)` complexity of the smoothing technique** (S-FISTA with Nesterov's smoothing;
compare [Beck, Theorem 10.57][Beck] and [Nesterov, Theorem 6.1.3][Nesterov], whose settings and
constants are compared in the module docstring). In the setting of `ConvexAnalysis.sfista_rate`,
with `‖A‖, D, R > 0`, `L_f ≥ 0`, `‖x 0 - z‖ ≤ R`, the smoothing parameter
`μ = √2 ‖A‖ R / ((N + 2) √(σ D))`, which minimizes `μ D + 2 ‖A‖² R² / (μ σ (N + 2)²)`, and the
step `1 / L̃` with `L̃ = ‖A‖² / (μ σ) + L_f`:
`H (x (M + 1)) - H z ≤ 2 √2 ‖A‖ R √(D / σ) / (N + 2) + 2 L_f R² / (N + 2)²` for every `M ≥ N`.
So for `L_f = 0`, `N + 2 ≥ 2 √2 ‖A‖ R √(D / σ) / ε` steps give accuracy `ε`. This is the case
`α = ‖A‖² / σ`, `β = D` of `ConvexAnalysis.sfista_complexity_of_smoothApprox`. -/
theorem sfista_complexity (hQ : IsClosed Q) (hQne : Q.Nonempty) (hφ : ConvexOn ℝ Q φ)
    (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hd0 : ∀ u ∈ Q, 0 ≤ d u)
    (hdD : ∀ u ∈ Q, d u ≤ D) (hD : 0 < D) (hA : 0 < ‖A‖) (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hLf0 : 0 ≤ Lf)
    (hLf : ∀ x y, ‖f' x - f' y‖ ≤ Lf * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {N : ℕ} {R : ℝ} (hR0 : 0 < R)
    (hμ : μ = √2 * ‖A‖ * R / (((N : ℝ) + 2) * √(σ * D))) (hL : L = ‖A‖ ^ 2 / (μ * σ) + Lf)
    {x y : ℕ → E} {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) =
      proxGradStep (fun w ↦ f' w + gradient (nesterovSmoothing A Q φ d μ) w) g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    (hR : ‖x 0 - z‖ ≤ R) {s : ℝ} (hs : g z = s) {M : ℕ} (hM : N ≤ M) :
    ∃ r : ℝ, g (x (M + 1)) = r ∧
      f (x (M + 1)) + nesterovSmoothing A Q φ d 0 (x (M + 1)) + r -
          (f z + nesterovSmoothing A Q φ d 0 z + s) ≤
        2 * √2 * ‖A‖ * R * √(D / σ) / ((N : ℝ) + 2) + 2 * Lf * R ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  obtain ⟨h1, h2, h3, h4, h5⟩ := nesterovSmoothing_smoothApprox (A := A) hQ hQne hφ hφlsc hd
    hdlsc hσ hd0 hdD hμ0
  have e1 : √(2 * (‖A‖ ^ 2 / σ) / D) = √2 * ‖A‖ / √(σ * D) := by
    rw [show 2 * (‖A‖ ^ 2 / σ) / D = 2 * ‖A‖ ^ 2 / (σ * D) by ring,
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * ‖A‖ ^ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (‖A‖ ^ 2), Real.sqrt_sq (norm_nonneg _)]
  have e2 : √(2 * (‖A‖ ^ 2 / σ) * D) = √2 * ‖A‖ * √(D / σ) := by
    rw [show 2 * (‖A‖ ^ 2 / σ) * D = 2 * ‖A‖ ^ 2 * (D / σ) by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * ‖A‖ ^ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (‖A‖ ^ 2), Real.sqrt_sq (norm_nonneg _)]
  have hσD : 0 < √(σ * D) := by positivity
  obtain ⟨r, hr, hle⟩ := sfista_complexity_of_smoothApprox (by positivity) hD h1 h2 h3 h4 h5 hf
    hf' hLf0 hLf hg hglsc hgp hR0 (by rw [e1, hμ]; field_simp) (by rw [hL, div_div, mul_comm σ μ])
    ht0 ht hy0 hx hy hR hs hM
  refine ⟨r, hr, hle.trans_eq ?_⟩
  rw [e2]
  ring

/-- **The `O(1 / ε)` complexity of the smoothing technique** for the nonsmooth problem
`min h + g`, the case `f = 0` of `ConvexAnalysis.sfista_complexity` (compare
[Beck, Example 10.59][Beck], with the Moreau envelope as smoothing, and the case `M = 0` of
[Nesterov, Theorem 6.1.3][Nesterov], (6.1.33)): FISTA with the Beck–Teboulle weights on
`h_μ + g`, `μ = √2 ‖A‖ R / ((N + 2) √(σ D))` and step `1 / L̃`, `L̃ = ‖A‖² / (μ σ)`, gives
`H (x (M + 1)) - H z ≤ 2 √2 ‖A‖ R √(D / σ) / (N + 2)` for every `M ≥ N` and every `z` in the
domain of `g` with `‖x 0 - z‖ ≤ R`, where `H = h + g`. -/
theorem sfista_complexity_nonsmooth (hQ : IsClosed Q) (hQne : Q.Nonempty) (hφ : ConvexOn ℝ Q φ)
    (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hd0 : ∀ u ∈ Q, 0 ≤ d u)
    (hdD : ∀ u ∈ Q, d u ≤ D) (hD : 0 < D) (hA : 0 < ‖A‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {N : ℕ} {R : ℝ} (hR0 : 0 < R)
    (hμ : μ = √2 * ‖A‖ * R / (((N : ℝ) + 2) * √(σ * D))) (hL : L = ‖A‖ ^ 2 / (μ * σ))
    {x y : ℕ → E} {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep (gradient (nesterovSmoothing A Q φ d μ)) g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    (hR : ‖x 0 - z‖ ≤ R) {s : ℝ} (hs : g z = s) {M : ℕ} (hM : N ≤ M) :
    ∃ r : ℝ, g (x (M + 1)) = r ∧
      nesterovSmoothing A Q φ d 0 (x (M + 1)) + r - (nesterovSmoothing A Q φ d 0 z + s) ≤
        2 * √2 * ‖A‖ * R * √(D / σ) / ((N : ℝ) + 2) := by
  obtain ⟨r, hr, h⟩ := sfista_complexity (f := fun _ ↦ 0) (f' := fun _ ↦ 0) (Lf := 0) (L := L)
    hQ hQne hφ hφlsc hd hdlsc hσ hd0 hdD hD hA (convexOn_const 0 convex_univ)
    (fun w ↦ hasGradientAt_const w (0 : ℝ)) le_rfl (fun _ _ ↦ by simp) hg hglsc hgp hR0 hμ
    (by rw [hL, add_zero]) ht0 ht hy0 (fun k ↦ by rw [hx k]; simp only [zero_add]) hy hR hs hM
  refine ⟨r, hr, ?_⟩
  simpa using h

/-! ### The Moreau envelope and the Huber function -/

/-- **S-FISTA with the Moreau envelope** (compare [Beck, Example 10.59][Beck], there for `f = 0`,
`g` the indicator of a closed convex set and `μ` chosen for an accuracy `ε`): for a convex `h`
with `|h x - h y| ≤ ℓ ‖x - y‖`, `ℓ > 0`, the envelope `e_μ h` is a `μ⁻¹`-smooth approximation
of `h` with parameters `(1, ℓ² / 2)` ([Beck, Theorem 10.51][Beck],
`ConvexAnalysis.toReal_moreauEnvelope_le_and_le_add`). With `μ = 2 R / (ℓ (N + 2))` and the step
`1 / L̃`, `L̃ = 1 / μ + L_f`, FISTA with the Beck–Teboulle weights on `f + e_μ h + g` gives
`H (x (M + 1)) - H z ≤ 2 ℓ R / (N + 2) + 2 L_f R² / (N + 2)²` for `H = f + h + g`, every
`M ≥ N` and every `z` in the domain of `g` with `‖x 0 - z‖ ≤ R`. -/
theorem sfista_complexity_moreauEnvelope {h : E → ℝ} {ℓ : ℝ} (hh : ConvexOn ℝ univ h)
    (hhℓ : ∀ x y, |h x - h y| ≤ ℓ * ‖x - y‖) (hℓ : 0 < ℓ) (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hLf0 : 0 ≤ Lf)
    (hLf : ∀ x y, ‖f' x - f' y‖ ≤ Lf * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {N : ℕ} {R : ℝ} (hR0 : 0 < R)
    (hμ : μ = 2 * R / (ℓ * ((N : ℝ) + 2))) (hL : L = 1 / μ + Lf) {x y : ℕ → E} {t : ℕ → ℝ}
    (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep (fun w ↦ f' w +
      gradient (fun v ↦ (moreauEnvelope μ (fun u ↦ (h u : EReal)) v).toReal) w) g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    (hR : ‖x 0 - z‖ ≤ R) {s : ℝ} (hs : g z = s) {M : ℕ} (hM : N ≤ M) :
    ∃ r : ℝ, g (x (M + 1)) = r ∧
      f (x (M + 1)) + h (x (M + 1)) + r - (f z + h z + s) ≤
        2 * ℓ * R / ((N : ℝ) + 2) + 2 * Lf * R ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hF : ConvexFun fun u ↦ (h u : EReal) := convexFun_coe_iff.2 hh
  have hcont : Continuous h := (LipschitzWith.of_dist_le' fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hhℓ x y).continuous
  have hFlsc : LowerSemicontinuous fun u ↦ (h u : EReal) :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hFp : IsProper fun u ↦ (h u : EReal) := ⟨fun _ ↦ EReal.bot_lt_coe _, 0, EReal.coe_lt_top _⟩
  have hLip := hF.lipschitzWith_gradient_moreauEnvelope hFlsc hFp hμ0
  have e1 : √(2 * 1 / (ℓ ^ 2 / 2)) = 2 / ℓ := by
    rw [show 2 * 1 / (ℓ ^ 2 / 2) = (2 / ℓ) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]
  have e2 : √(2 * 1 * (ℓ ^ 2 / 2)) = ℓ := by
    rw [show 2 * 1 * (ℓ ^ 2 / 2) = ℓ ^ 2 by ring, Real.sqrt_sq hℓ.le]
  obtain ⟨r, hr, hle⟩ := sfista_complexity_of_smoothApprox (h := h) (α := 1) (β := ℓ ^ 2 / 2)
    one_pos (by positivity) (hF.convexOn_moreauEnvelope hFlsc hFp hμ0)
    (fun w ↦ (hF.hasGradientAt_moreauEnvelope hFlsc hFp hμ0 w).differentiableAt.hasGradientAt)
    (fun v w ↦ by
      have h1 := hLip.dist_le_mul v w
      rw [dist_eq_norm, dist_eq_norm] at h1
      rw [one_div]
      exact h1)
    (fun w ↦ (toReal_moreauEnvelope_le_and_le_add hhℓ hμ0 w).1)
    (fun w ↦ by linarith [(toReal_moreauEnvelope_le_and_le_add hhℓ hμ0 w).2])
    hf hf' hLf0 hLf hg hglsc hgp hR0 (by rw [e1, hμ]; field_simp) hL ht0 ht hy0 hx hy hR hs hM
  refine ⟨r, hr, hle.trans_eq ?_⟩
  rw [e2]

/-- **S-FISTA with the Huber function**, for `h = ‖·‖`: `H_μ` is a `μ⁻¹`-smooth approximation of
the norm with parameters `(1, 1 / 2)` ([Beck, Example 10.53][Beck]; `ConvexAnalysis.convexOn_huber`,
`ConvexAnalysis.hasGradientAt_huber`, `ConvexAnalysis.norm_gradient_huber_sub_le`,
`ConvexAnalysis.huber_le_norm`, `ConvexAnalysis.norm_le_huber_add`). With `μ = 2 R / (N + 2)`
and the step `1 / L̃`, `L̃ = 1 / μ + L_f`, FISTA with the Beck–Teboulle weights on
`f + H_μ + g` gives `H (x (M + 1)) - H z ≤ 2 R / (N + 2) + 2 L_f R² / (N + 2)²` for
`H = f + ‖·‖ + g`, every `M ≥ N` and every `z` in the domain of `g` with `‖x 0 - z‖ ≤ R`. -/
theorem sfista_complexity_huber (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hLf0 : 0 ≤ Lf) (hLf : ∀ x y, ‖f' x - f' y‖ ≤ Lf * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {N : ℕ} {R : ℝ} (hR0 : 0 < R)
    (hμ : μ = 2 * R / ((N : ℝ) + 2)) (hL : L = 1 / μ + Lf) {x y : ℕ → E} {t : ℕ → ℝ}
    (ht0 : t 0 = 1) (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep (fun w ↦ f' w + gradient (huber μ) w) g L⁻¹ (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    (hR : ‖x 0 - z‖ ≤ R) {s : ℝ} (hs : g z = s) {M : ℕ} (hM : N ≤ M) :
    ∃ r : ℝ, g (x (M + 1)) = r ∧
      f (x (M + 1)) + ‖x (M + 1)‖ + r - (f z + ‖z‖ + s) ≤
        2 * R / ((N : ℝ) + 2) + 2 * Lf * R ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have e1 : √(2 * 1 / (1 / 2)) = 2 := by
    rw [show (2 : ℝ) * 1 / (1 / 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e2 : √(2 * 1 * (1 / 2)) = 1 := by norm_num
  obtain ⟨r, hr, hle⟩ := sfista_complexity_of_smoothApprox (h := fun w ↦ ‖w‖) (α := 1)
    (β := 1 / 2) one_pos (by norm_num) (convexOn_huber hμ0)
    (fun w ↦ (hasGradientAt_huber hμ0 w).differentiableAt.hasGradientAt)
    (fun v w ↦ by simpa [one_div] using norm_gradient_huber_sub_le hμ0 v w)
    (huber_le_norm hμ0) (fun w ↦ by linarith [norm_le_huber_add hμ0 w])
    hf hf' hLf0 hLf hg hglsc hgp hR0 (by rw [e1, hμ]) hL ht0 ht hy0 hx hy hR hs hM
  refine ⟨r, hr, hle.trans_eq ?_⟩
  rw [e2, mul_one]

end ConvexAnalysis
