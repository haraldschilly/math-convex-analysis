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

Nesterov's smoothing technique solves the nonsmooth problem `min H` with
`H = f + h + g`, `h x = sup_{u ∈ Q} (⟪A x, u⟫ - φ u)` the max-type function of `Smoothing.lean`,
`f` convex with an `L_f`-Lipschitz gradient and `g` proper, lower semicontinuous and convex: FISTA
with the Beck–Teboulle weights is applied to the smoothed problem `min f + h_μ + g`, whose smooth
part `f + h_μ` has an `(‖A‖² / (μ σ) + L_f)`-Lipschitz gradient (S-FISTA,
[Beck, Section 10.8.4][Beck]).
Since `h_μ ≤ h ≤ h_μ + μ D`, `N + 1` steps give
`H (x (N + 1)) - H z ≤ μ D + 2 L̃ ‖x 0 - z‖² / (N + 2)²`, and the choice
`μ = √2 ‖A‖ R / ((N + 2) √(σ D))` gives `2 √2 ‖A‖ R √(D / σ) / (N + 2) + 2 L_f R² / (N + 2)²`.
So `O(1 / ε)` steps reach accuracy `ε`, against `O(1 / ε²)` for the subgradient method.

## Main statements

* `ConvexAnalysis.sfista_rate`: the bound `H (x (N + 1)) - H z ≤ μ D + 2 L̃ ‖x 0 - z‖² / (N + 2)²`
  for every smoothing parameter `μ > 0`, step `1 / L̃` with `L̃ ≥ ‖A‖² / (μ σ) + L_f`, and every
  comparison point `z` in the domain of `g`.
* `ConvexAnalysis.sfista_complexity`: the **`O(1 / ε)` complexity of the smoothing technique**:
  with `μ = √2 ‖A‖ R / ((N + 2) √(σ D))`, `L̃ = ‖A‖² / (μ σ) + L_f` and `‖x 0 - z‖ ≤ R`,
  `H (x (N + 1)) - H z ≤ 2 √2 ‖A‖ R √(D / σ) / (N + 2) + 2 L_f R² / (N + 2)²`;
  `ConvexAnalysis.sfista_complexity_zero` is the case `f = 0`.

## Implementation notes

The library states the Euclidean (Hilbert space) case of the smoothing, as `Smoothing.lean` does.
The comparison point `z` is arbitrary (`fista_rate_beckTeboulle_of_mem_dom`), so neither a
minimizer of `H` or of the smoothed problem nor bounded level sets are assumed, and `Q` need not be
bounded; for a minimizer `z` the bounds are bounds on `H (x (N + 1)) - min H`.

The results differ from the sources in setting and constants:
* [Beck, Theorem 10.57][Beck] assumes that `H` has bounded level sets and that the smoothed
  problem has a minimizer `x⋆_μ`, and states the result as an iteration count for accuracy `ε`,
  with `μ` depending on `ε`; its smoothing is any `(α, β)`-smooth approximation
  ([Beck, Definition 10.43][Beck]), here `α = ‖A‖² / σ` and `β = D`. In its proof the bound
  `2 (L_f + α / μ) ‖x 0 - x⋆_μ‖² / (k + 1)² + β μ` on `H (x k) - min H` ((10.67)–(10.69)) is
  `sfista_rate` with `k = N + 1`, but with the minimizer `x⋆_μ` of the smoothed problem in place
  of `z`; our `μ` is Beck's (10.71) with `K = N + 2` and `Λ = R²`.
* [Nesterov, Theorem 6.1.3][Nesterov] uses the method of similar triangles (6.1.19) on a bounded
  `Q₁` with a prox-function `d₁ ≤ D₁` on `Q₁`, and bounds the primal-dual gap after `N` steps by
  `4 ‖A‖ √(D₁ D₂) / √(N (N + 1)) + 4 M D₁ / (N (N + 1))` (`σ = 1`, `M = L_f`). With
  `d₁ = ½ ‖· - x 0‖²` and `D₁ = R² / 2` this is
  `2 √2 ‖A‖ R √D₂ / √(N (N + 1)) + 2 M R² / (N (N + 1))`. After `k = N + 1` steps
  `sfista_complexity` bounds the primal gap by
  `2 √2 ‖A‖ R √(D / σ) / (k + 1) + 2 L_f R² / (k + 1)²`, which for `σ = 1` is at most Nesterov's
  expression at `N = k`; it needs `R ≥ ‖x 0 - z‖` only, not a bounded feasible set, but gives no
  dual solution.

## References

* [Yu. Nesterov, *Smooth minimization of non-smooth functions*][Nesterov2005], Math. Program. 103
  (2005), 127–152.
* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 6.1.4, Theorem 6.1.3.
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Section 10.8.4,
  Theorem 10.57.

## Tags

smoothing, Nesterov smoothing, S-FISTA, FISTA, complexity, nonsmooth optimization
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ConvexAnalysis

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {A : E →L[ℝ] V} {Q : Set V} {φ d : V → ℝ} {σ μ D : ℝ}
  {f : E → ℝ} {f' : E → E} {Lf L : ℝ} {g : E → EReal}

/-- **S-FISTA against any comparison point** ([Beck, Section 10.8.4][Beck]; the bound before the
choice of `μ` in the proof of [Beck, Theorem 10.57][Beck], and (6.1.32) in the proof of
[Nesterov, Theorem 6.1.3][Nesterov] for a different method). Let `h = nesterovSmoothing A Q φ d 0`
be the max-type function, `h_μ` its smoothing with a `σ`-strongly convex prox-function
`0 ≤ d ≤ D` on `Q`, `f` convex with an `L_f`-Lipschitz gradient `f'` and `g` proper, lower
semicontinuous and convex. FISTA with the Beck–Teboulle weights and step `1 / L̃`,
`L̃ ≥ ‖A‖² / (μ σ) + L_f`, applied to `(f + h_μ) + g`, satisfies
`H (x (N + 1)) - H z ≤ μ D + 2 L̃ ‖x 0 - z‖² / (N + 2)²` for `H = f + h + g` and every `z` with
`g z` finite. No minimizer and no bounded level sets are needed, and `Q` need not be bounded. -/
theorem sfista_rate (hQ : IsClosed Q) (hQne : Q.Nonempty) (hφ : ConvexOn ℝ Q φ)
    (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hd0 : ∀ u ∈ Q, 0 ≤ d u)
    (hdD : ∀ u ∈ Q, d u ≤ D) (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hLf : ∀ x y, ‖f' x - f' y‖ ≤ Lf * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) (hμ : 0 < μ) (hL0 : 0 < L)
    (hL : ‖A‖ ^ 2 / (μ * σ) + Lf ≤ L) {x y : ℕ → E} {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) =
      proxGradStep (fun w ↦ f' w + gradient (nesterovSmoothing A Q φ d μ) w) g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    {s : ℝ} (hs : g z = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + nesterovSmoothing A Q φ d 0 (x (N + 1)) + r -
          (f z + nesterovSmoothing A Q φ d 0 z + s) ≤
        μ * D + 2 * L * ‖x 0 - z‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  set h := nesterovSmoothing A Q φ d μ
  -- the smoothed smooth part `f + h_μ` is convex with an `L`-Lipschitz gradient
  have hgrad : ∀ w, HasGradientAt h (gradient h w) w := fun w ↦ by
    obtain ⟨p, hp, hmax⟩ := exists_isMaxOn_nesterovSmoothing (A := A) hQ hQne hφ hφlsc hd hdlsc
      hσ hμ w
    have h1 := hasGradientAt_nesterovSmoothing hφ hd hσ hμ hp hmax
    rwa [h1.gradient]
  have hF : ConvexOn ℝ univ (fun w ↦ f w + h w) :=
    hf.add (convexOn_nesterovSmoothing hQ hQne hφ hφlsc hd hdlsc hσ hμ)
  have hF' : ∀ w, HasGradientAt (fun w ↦ f w + h w) (f' w + gradient h w) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hf' w).hasFDerivAt.add (hgrad w).hasFDerivAt
  have hFL : ∀ v w, ‖(f' v + gradient h v) - (f' w + gradient h w)‖ ≤ L * ‖v - w‖ := by
    intro v w
    have h1 := hLf v w
    have h2 := norm_gradient_nesterovSmoothing_sub_le (A := A) hQ hQne hφ hφlsc hd hdlsc hσ hμ v w
    have h3 := norm_add_le (f' v - f' w) (gradient h v - gradient h w)
    rw [show f' v - f' w + (gradient h v - gradient h w) =
      (f' v + gradient h v) - (f' w + gradient h w) by abel] at h3
    have h4 := mul_le_mul_of_nonneg_right hL (norm_nonneg (v - w))
    nlinarith
  obtain ⟨r, hr, hle⟩ := fista_rate_beckTeboulle_of_mem_dom hF hF' hL0 hFL hg hglsc hgp ht0 ht hy0
    hx hy hs N
  refine ⟨r, hr, ?_⟩
  -- `h ≤ h_μ + μ D` at `x (N + 1)` and `h_μ ≤ h` at `z`
  have h1 := (nesterovSmoothing_le_and_le_add (A := A) hQ hQne hφ hφlsc hd hdlsc hσ hμ hd0 hdD
    (x (N + 1))).2
  have h2 := (nesterovSmoothing_le_and_le_add (A := A) hQ hQne hφ hφlsc hd hdlsc hσ hμ hd0 hdD
    z).1
  rw [nesterovSmoothing_zero, nesterovSmoothing_zero]
  linarith

/-- **The `O(1 / ε)` complexity of the smoothing technique** (S-FISTA; compare
[Beck, Theorem 10.57][Beck] and [Nesterov, Theorem 6.1.3][Nesterov], whose settings and constants
are compared in the module docstring). In the setting of `sfista_rate`, with `‖A‖, D, R > 0`,
`L_f ≥ 0`, `‖x 0 - z‖ ≤ R`, the smoothing parameter `μ = √2 ‖A‖ R / ((N + 2) √(σ D))`, which
minimizes `μ D + 2 ‖A‖² R² / (μ σ (N + 2)²)`, and the step `1 / L̃` with
`L̃ = ‖A‖² / (μ σ) + L_f`:
`H (x (N + 1)) - H z ≤ 2 √2 ‖A‖ R √(D / σ) / (N + 2) + 2 L_f R² / (N + 2)²`.
So for `L_f = 0`, `N + 2 ≥ 2 √2 ‖A‖ R √(D / σ) / ε` steps give accuracy `ε`. -/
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
      proxGradStep (fun w ↦ f' w + gradient (nesterovSmoothing A Q φ d μ) w) g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    (hR : ‖x 0 - z‖ ≤ R) {s : ℝ} (hs : g z = s) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + nesterovSmoothing A Q φ d 0 (x (N + 1)) + r -
          (f z + nesterovSmoothing A Q φ d 0 z + s) ≤
        2 * √2 * ‖A‖ * R * √(D / σ) / ((N : ℝ) + 2) + 2 * Lf * R ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  have hK : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨r, hr, hle⟩ := sfista_rate hQ hQne hφ hφlsc hd hdlsc hσ hd0 hdD hf hf' hLf hg hglsc hgp
    hμ0 hL0 hL.ge ht0 ht hy0 hx hy hs N
  refine ⟨r, hr, hle.trans ?_⟩
  -- `‖x 0 - z‖ ≤ R`
  have hR2 : ‖x 0 - z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  have h1 : 2 * L * ‖x 0 - z‖ ^ 2 / ((N : ℝ) + 2) ^ 2 ≤ 2 * L * R ^ 2 / ((N : ℝ) + 2) ^ 2 := by
    gcongr
  refine (add_le_add le_rfl h1).trans (le_of_eq ?_)
  -- the arithmetic of the choice of `μ`, with `σ = a²`, `D = b²`, `c = √2`
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ σ = a ^ 2 :=
    ⟨√σ, Real.sqrt_pos.2 hσ, (Real.sq_sqrt hσ.le).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ D = b ^ 2 :=
    ⟨√D, Real.sqrt_pos.2 hD, (Real.sq_sqrt hD.le).symm⟩
  have hab : √(a ^ 2 * b ^ 2) = a * b := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have hba : √(b ^ 2 / a ^ 2) = b / a := by
    rw [← div_pow, Real.sqrt_sq (by positivity)]
  have hc : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc0 : 0 < √2 := by positivity
  rw [hab] at hμ
  rw [hba, hL, hμ]
  field_simp
  linear_combination (-(‖A‖ * ((N : ℝ) + 2) * b)) * hc

/-- **The `O(1 / ε)` complexity of the smoothing technique** for `min h + g`, the case `f = 0` of
`sfista_complexity` (compare [Beck, Example 10.59][Beck], with the Moreau envelope as smoothing,
and the case `M = 0` of [Nesterov, Theorem 6.1.3][Nesterov], (6.1.33)): FISTA with the
Beck–Teboulle weights on `h_μ + g`, `μ = √2 ‖A‖ R / ((N + 2) √(σ D))` and step `1 / L̃`,
`L̃ = ‖A‖² / (μ σ)`, gives `H (x (N + 1)) - H z ≤ 2 √2 ‖A‖ R √(D / σ) / (N + 2)` for every `z` in
the domain of `g` with `‖x 0 - z‖ ≤ R`, where `H = h + g`. -/
theorem sfista_complexity_zero (hQ : IsClosed Q) (hQne : Q.Nonempty) (hφ : ConvexOn ℝ Q φ)
    (hφlsc : LowerSemicontinuousOn φ Q) (hd : StrongConvexOn Q σ d)
    (hdlsc : LowerSemicontinuousOn d Q) (hσ : 0 < σ) (hd0 : ∀ u ∈ Q, 0 ≤ d u)
    (hdD : ∀ u ∈ Q, d u ≤ D) (hD : 0 < D) (hA : 0 < ‖A‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {N : ℕ} {R : ℝ} (hR0 : 0 < R)
    (hμ : μ = √2 * ‖A‖ * R / (((N : ℝ) + 2) * √(σ * D))) (hL : L = ‖A‖ ^ 2 / (μ * σ))
    {x y : ℕ → E} {t : ℕ → ℝ} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep (gradient (nesterovSmoothing A Q φ d μ)) g L (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) {z : E}
    (hR : ‖x 0 - z‖ ≤ R) {s : ℝ} (hs : g z = s) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      nesterovSmoothing A Q φ d 0 (x (N + 1)) + r - (nesterovSmoothing A Q φ d 0 z + s) ≤
        2 * √2 * ‖A‖ * R * √(D / σ) / ((N : ℝ) + 2) := by
  obtain ⟨r, hr, h⟩ := sfista_complexity (f := fun _ ↦ 0) (f' := fun _ ↦ 0) (Lf := 0) (L := L)
    hQ hQne hφ hφlsc hd hdlsc hσ hd0 hdD hD hA (convexOn_const 0 convex_univ)
    (fun w ↦ hasGradientAt_const w (0 : ℝ)) le_rfl (fun _ _ ↦ by simp) hg hglsc hgp hR0 hμ
    (by rw [hL, add_zero]) ht0 ht hy0 (fun k ↦ by rw [hx k]; simp only [zero_add]) hy hR hs
  refine ⟨r, hr, ?_⟩
  simpa using h

end ConvexAnalysis
