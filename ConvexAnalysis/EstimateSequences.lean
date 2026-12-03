/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Cocoercive
public import Mathlib.Analysis.Convex.Mul

/-!
# Estimating sequences and Nesterov's optimal methods

Nesterov's estimating sequences ([Nesterov, Section 2.2.1][Nesterov]) are functions `φ k` with
`φ k ≤ (1 - λ k) f + λ k φ 0` and `λ k → 0`; a method whose iterates satisfy
`f (x k) ≤ min φ k` then has `f (x k) - f z ≤ λ k (φ 0 z - f z)` for every `z`. For a
`μ`-strongly convex `f`, the recursion `φ (k + 1) = (1 - α k) φ k + α k ℓ k` with the
strongly convex lower models `ℓ k z = f (y k) + ⟪f' (y k), z - y k⟫ + μ / 2 ‖z - y k‖²` gives
such sequences, and from a quadratic `φ 0` they stay quadratics
`φ k z = φ k* + γ k / 2 ‖z - v k‖²`. Nesterov's general scheme of optimal methods (2.2.7)
chooses `α k`, `y k` and `x (k + 1)` so that `f (x k) ≤ φ k*`. For `γ 0 = μ > 0` it becomes the
**constant step scheme III** (2.2.22), the accelerated gradient method with constant momentum
`β = (1 - √(μ / L)) / (1 + √(μ / L))`, which converges at the rate `(1 - √(μ / L))ᵏ`; together
with the lower bound of `StronglyConvexLowerBound.lean` this rate is optimal.

## Main definitions

* `ConvexAnalysis.IsEstimatingSequence f φ l`: `φ`, `l` are estimating sequences of `f`
  ([Nesterov, Definition 2.2.1][Nesterov]).
* `ConvexAnalysis.estimateSeq f f' μ α y φ₀`: the recursion (2.2.4) of
  [Nesterov, Lemma 2.2.2][Nesterov].
* `ConvexAnalysis.IsOptimalMethodRun f f' L μ γ α x y v`: a run of Nesterov's general scheme of
  optimal methods (2.2.7), with the step `(c)` as the inequality
  `f (x (k + 1)) ≤ f (y k) - ‖f' (y k)‖² / (2 L)`.

## Main statements

* `ConvexAnalysis.sub_le_of_le_estimate`: [Nesterov, Lemma 2.2.1][Nesterov], for every `z`, not
  only a minimizer; `ConvexAnalysis.IsEstimatingSequence.tendsto` is its convergence statement.
* `ConvexAnalysis.estimateSeq_le`, `ConvexAnalysis.isEstimatingSequence_estimateSeq`:
  [Nesterov, Lemma 2.2.2][Nesterov], for `α k ∈ [0, 1]`, any `φ₀` and any `μ`.
* `ConvexAnalysis.estimateSeq_eq`: the canonical form [Nesterov, Lemma 2.2.3][Nesterov], from the
  one-step identity `ConvexAnalysis.estimate_step_eq`.
* `ConvexAnalysis.IsOptimalMethodRun.sub_le`: **the rate of the general scheme**
  [Nesterov, Theorem 2.2.1][Nesterov], `f (x k) - f z ≤ λ k (f (x 0) - f z + γ 0 / 2 ‖x 0 - z‖²)`
  with `λ k = ∏_{i < k} (1 - α i)`, for every `z`; it follows from the invariant
  `f (x k) + γ k / 2 ‖z - v k‖² ≤ φ k z` (`ConvexAnalysis.IsOptimalMethodRun.le_estimateSeq`).
* `ConvexAnalysis.IsOptimalMethodRun.prod_le_pow` and
  `ConvexAnalysis.IsOptimalMethodRun.prod_le_four_mul_div`: the bounds
  `λ k ≤ (1 - √(μ / L))ᵏ` for `γ 0 ≥ μ` and `λ k ≤ 4 L / (2 √L + k √(γ 0))²` for every `γ 0 > 0`
  (the form of [Nesterov, Lemma 2.2.4][Nesterov] in the first edition; see the implementation
  notes).
* `ConvexAnalysis.IsOptimalMethodRun.sub_le_of_isMinOn`,
  `ConvexAnalysis.IsOptimalMethodRun.sub_le_div_sq`: with an `L`-Lipschitz gradient and a
  minimizer, `f (x k) - f* ≤ λ k (L + γ 0) / 2 ‖x 0 - x*‖²`, and for `γ 0 = 3 L + μ` the bound
  `2 (4 L + μ) ‖x 0 - x*‖² / (3 (k + 1)²)` of [Nesterov, Theorem 2.2.2][Nesterov] ((2.2.13);
  for `μ = 0` (2.2.18)).
* `ConvexAnalysis.isOptimalMethodRun_of_constantStep`,
  `ConvexAnalysis.constantStep_sub_le`, `ConvexAnalysis.constantStep_sub_le_of_isMinOn`:
  **the constant step scheme III** (2.2.22) `x (k + 1) = y k - f' (y k) / L`,
  `y (k + 1) = x (k + 1) + β (x (k + 1) - x k)` for a `μ`-strongly convex `f` with an
  `L`-Lipschitz gradient, `0 < μ ≤ L`, is a run of the general scheme with `γ k = μ` and
  `α k = √(μ / L)`, so `f (x k) - f z ≤ (1 - √(μ / L))ᵏ (f (x 0) - f z + μ / 2 ‖x 0 - z‖²)` and
  `f (x k) - f* ≤ (1 - √(μ / L))ᵏ (L + μ) / 2 ‖x 0 - x*‖²`, which sharpens (2.2.23)
  (`e^{-k √(μ / L)}` there).

## Implementation notes

* Setting: a real inner product space `H` (complete where the descent lemma is used), `f : H → ℝ`
  with a gradient `f'` given by `HasGradientAt`, `μ`-strong convexity as Mathlib's
  `StrongConvexOn univ μ f`. Nesterov works in `ℝⁿ` with `f ∈ S^{1,1}_{μ,L}`.
* Hypotheses weaker than Nesterov's, all visible in his proofs: Lemma 2.2.2 needs no convexity of
  `φ 0` and no Lipschitz gradient, and allows `α k ∈ [0, 1]`; Theorem 2.2.1 needs no Lipschitz
  gradient either, only the inequality of step `(c)` (Nesterov remarks that any `x (k + 1)` with
  this inequality will do), and holds for every `z` in place of a minimizer `x*`.
* The runs are predicates on given sequences, as elsewhere in the library. The scheme's
  equations are multiplied out (`(γ k + α k μ) y k = α k γ k v k + γ (k + 1) x k` and
  `γ (k + 1) v (k + 1) = …`), so no division appears; `0 < γ k` for all `k` follows from
  `0 < γ 0` and `0 < L` (`ConvexAnalysis.IsOptimalMethodRun.γ_pos`).
* Lemma 2.2.4. The second edition bounds `λ k` for `γ 0 ∈ (μ, 3 L + μ]` by
  `4 μ / ((γ 0 - μ) (e^{(k + 1) √q / 2} - e^{-(k + 1) √q / 2})²) ≤ 4 L / ((γ 0 - μ) (k + 1)²)`,
  `q = μ / L`. Formalized here is the first edition's form
  `λ k ≤ min ((1 - √q)ᵏ, 4 L / (2 √L + k √(γ 0))²)` (the first part for `γ 0 ≥ μ`, the second for
  every `γ 0 > 0`), whose proof is shorter; its second part implies the second bound of the
  second edition for `γ 0 ≤ 4 L + μ`, and gives Theorem 2.2.2's bound (2.2.13) in its
  `O(1 / k²)` form. The hyperbolic form (the first bound of (2.2.9) and (2.2.13)), with the
  complexity estimate (2.2.17), is not formalized.
* In the discussion of optimality after Theorem 2.2.2, the displayed inequality
  `f (x k) - f* ≤ 10 μ R² / (3 (e^{(k + 1) √q} - 1))` does not follow from (2.2.13): with
  `E = e^{(k + 1) √q}` the right-hand side of (2.2.13) is `2 (4 + q) μ R² E / (3 (E - 1)²)`,
  which is smaller only when `E ≥ 5 / (1 - q)`. For `k = 0` the inequality is false:
  `f x = L / 2 ‖x‖²` on `ℝ` with `μ = L / 100` and `x 0 = R` has
  `f (x 0) - f* = L R² / 2 > 10 μ R² / (3 (e^{1/10} - 1))`
  (`ConvexAnalysis.not_sub_le_ten_mul_div_of_quadratic`). The iteration bound (2.2.17) drawn
  from it still follows from (2.2.13) for `q ≤ 8 / 23` (under (2.2.14) the iteration numbers
  give `E ≥ 23 / 3 ≥ 5 / (1 - q)`); it is not formalized.
* Mathlib has no estimating sequences and no accelerated methods (searched on 2026-12-03 for
  Nesterov, accelerated gradient, estimate sequence, estimating sequence, fast gradient,
  momentum, heavy ball, strongly convex: no pull request on these topics). optlib's Nesterov
  files (`NesterovSmooth`, `NesterovAccelerationFirst`, `NesterovAccelerationSecond`) treat the
  convex case `μ = 0` only (covered by `FistaConvergence.lean` and `AcceleratedVariants.lean`).
  ReasBook (tag `v4.30.0`) formalizes Section 2.2.1 of the first edition (its Definition 2.21,
  Lemmas 2.7–2.10, Theorems 2.19–2.21, Algorithms 2.2–2.4) with the hyperbolic bound; nothing is
  adapted from it.

## References

* [Yu. Nesterov, *Lectures on Convex Optimization*][Nesterov], 2nd ed., Springer, 2018,
  Section 2.2.1.

## Tags

estimating sequence, estimate sequence, Nesterov, accelerated gradient method, fast gradient
method, optimal method, constant step scheme, momentum, strongly convex, linear convergence
-/

@[expose] public section

open Set Filter Topology Finset
open scoped RealInnerProductSpace

namespace ConvexAnalysis

/-! ### Estimating sequences -/

section EstimatingSequence

variable {E : Type*} {f : E → ℝ}

/-- **Estimating sequences** [Nesterov, Definition 2.2.1][Nesterov]: functions `φ k : E → ℝ` and
numbers `l k ≥ 0` (Nesterov's `λ k`) with `l k → 0` and `φ k x ≤ (1 - l k) f x + l k φ 0 x` for all
`k` and `x`. -/
def IsEstimatingSequence (f : E → ℝ) (φ : ℕ → E → ℝ) (l : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ l k) ∧ Tendsto l atTop (𝓝 0) ∧ ∀ k x, φ k x ≤ (1 - l k) * f x + l k * φ 0 x

/-- [Nesterov, Lemma 2.2.1][Nesterov]: if `φ ≤ (1 - l) f + l φ₀` and `f y ≤ φ z` for every `z`
(that is, `f y ≤ inf φ`), then `f y - f z ≤ l (φ₀ z - f z)` for every `z`. Nesterov takes `z`
a minimizer `x*`. -/
theorem sub_le_of_le_estimate {φ φ₀ : E → ℝ} {l : ℝ} (hφ : ∀ x, φ x ≤ (1 - l) * f x + l * φ₀ x)
    {y : E} (hy : ∀ z, f y ≤ φ z) (z : E) : f y - f z ≤ l * (φ₀ z - f z) := by
  linarith [hy z, hφ z]

/-- [Nesterov, Lemma 2.2.1][Nesterov], convergence: if `φ`, `l` are estimating sequences of `f`,
`f (x k) ≤ inf φ k` for all `k` and `z` minimizes `f`, then `f (x k) → f z`. -/
theorem IsEstimatingSequence.tendsto {φ : ℕ → E → ℝ} {l : ℕ → ℝ}
    (h : IsEstimatingSequence f φ l) {x : ℕ → E} (hx : ∀ k z, f (x k) ≤ φ k z) {z : E}
    (hz : IsMinOn f univ z) : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f z)) := by
  have hup : Tendsto (fun k ↦ f z + l k * (φ 0 z - f z)) atTop (𝓝 (f z)) := by
    simpa using tendsto_const_nhds.add (h.2.1.mul_const (φ 0 z - f z))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k ↦ hz trivial)
    fun k ↦ ?_
  have := sub_le_of_le_estimate (h.2.2 k) (hx k) z
  simp only
  linarith

end EstimatingSequence

/-! ### Products `∏ (1 - α i)` -/

section Prod

variable {α : ℕ → ℝ}

/-- `∏_{i < k} (1 - α i) ≥ 0` for `α i ∈ [0, 1]`. -/
theorem prod_one_sub_nonneg (hα : ∀ k, α k ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ ∏ i ∈ range k, (1 - α i) :=
  prod_nonneg fun i _ ↦ sub_nonneg.2 (hα i).2

/-- For `α k ∈ [0, 1]` with `∑ α k = ∞`, `∏_{i < k} (1 - α i) → 0`, from
`∏_{i < k} (1 - α i) ≤ exp (-∑_{i < k} α i)`. -/
theorem tendsto_prod_one_sub (hα : ∀ k, α k ∈ Icc (0 : ℝ) 1) (hs : ¬ Summable α) :
    Tendsto (fun k ↦ ∏ i ∈ range k, (1 - α i)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun k ↦ ∑ i ∈ range k, α i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hα k).1).1 hs
  have hexp : Tendsto (fun k ↦ Real.exp (-∑ i ∈ range k, α i)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (prod_one_sub_nonneg hα) fun k ↦ ?_
  rw [← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ ↦ sub_nonneg.2 (hα i).2) fun i _ ↦ Real.one_sub_le_exp_neg _

end Prod

/-! ### Nesterov's recursion -/

section Recursion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {f' : H → H} {μ : ℝ} {α : ℕ → ℝ} {y : ℕ → H} {φ₀ : H → ℝ}

/-- The estimating sequence of [Nesterov, Lemma 2.2.2][Nesterov], (2.2.4):
`φ 0 = φ₀` and `φ (k + 1) z = (1 - α k) φ k z + α k (f (y k) + ⟪f' (y k), z - y k⟫ +
μ / 2 ‖z - y k‖²)`. -/
noncomputable def estimateSeq (f : H → ℝ) (f' : H → H) (μ : ℝ) (α : ℕ → ℝ) (y : ℕ → H)
    (φ₀ : H → ℝ) : ℕ → H → ℝ
  | 0 => φ₀
  | k + 1 => fun z ↦ (1 - α k) * estimateSeq f f' μ α y φ₀ k z +
      α k * (f (y k) + ⟪f' (y k), z - y k⟫ + μ / 2 * ‖z - y k‖ ^ 2)

/-- The recursion (2.2.4) starts at `φ₀`. -/
@[simp]
theorem estimateSeq_zero : estimateSeq f f' μ α y φ₀ 0 = φ₀ := rfl

/-- The step of the recursion (2.2.4):
`φ (k + 1) = (1 - α k) φ k + α k (f (y k) + ⟪f' (y k), z - y k⟫ + μ / 2 ‖z - y k‖²)`. -/
theorem estimateSeq_succ (k : ℕ) (z : H) :
    estimateSeq f f' μ α y φ₀ (k + 1) z = (1 - α k) * estimateSeq f f' μ α y φ₀ k z +
      α k * (f (y k) + ⟪f' (y k), z - y k⟫ + μ / 2 * ‖z - y k‖ ^ 2) := rfl

section Gradient

variable [CompleteSpace H]

/-- [Nesterov, Lemma 2.2.2][Nesterov], the inequality (2.2.2): for a `μ`-strongly convex `f` with
gradient `f'` and `α k ∈ [0, 1]`,
`φ k z ≤ (1 - λ k) f z + λ k φ₀ z` with `λ k = ∏_{i < k} (1 - α i)`. Nesterov assumes
`f ∈ S^{1,1}_{μ,L}`, `φ₀` convex and `α k ∈ (0, 1)`; none of this is used. -/
theorem estimateSeq_le (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hα : ∀ k, α k ∈ Icc (0 : ℝ) 1) (k : ℕ) (z : H) :
    estimateSeq f f' μ α y φ₀ k z ≤
      (1 - ∏ i ∈ range k, (1 - α i)) * f z + (∏ i ∈ range k, (1 - α i)) * φ₀ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlow : f (y k) + ⟪f' (y k), z - y k⟫ + μ / 2 * ‖z - y k‖ ^ 2 ≤ f z :=
      StrongConvexOn.add_hasGradientWithinAt_add_le hf (mem_univ _) (mem_univ _)
        (hasGradientWithinAt_univ.2 (hf' (y k)))
    rw [estimateSeq_succ, prod_range_succ]
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (hα k).2)
    have h2 := mul_le_mul_of_nonneg_left hlow (hα k).1
    nlinarith

/-- [Nesterov, Lemma 2.2.2][Nesterov]: for a `μ`-strongly convex `f` with gradient `f'`,
`α k ∈ [0, 1]` and `∑ α k = ∞`, the recursion (2.2.4) and `λ k = ∏_{i < k} (1 - α i)` are
estimating sequences of `f`, for any `φ₀` and any points `y k`. -/
theorem isEstimatingSequence_estimateSeq (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hα : ∀ k, α k ∈ Icc (0 : ℝ) 1) (hs : ¬ Summable α) :
    IsEstimatingSequence f (estimateSeq f f' μ α y φ₀) fun k ↦ ∏ i ∈ range k, (1 - α i) :=
  ⟨prod_one_sub_nonneg hα, tendsto_prod_one_sub hα hs, fun k z ↦ by
    simpa using estimateSeq_le (y := y) (φ₀ := φ₀) hf hf' hα k z⟩

end Gradient

/-- **The one-step identity** behind [Nesterov, Lemma 2.2.3][Nesterov]: for
`γ' = (1 - a) γ + a μ ≠ 0` and `γ' v' = (1 - a) γ v + a μ y - a g`, the combination
`(1 - a) (c + γ / 2 ‖z - v‖²) + a (b + ⟪g, z - y⟫ + μ / 2 ‖z - y‖²)` of a quadratic and a lower
model is the quadratic `c' + γ' / 2 ‖z - v'‖²` with
`c' = (1 - a) c + a b - a² / (2 γ') ‖g‖² + a (1 - a) γ / γ' (μ / 2 ‖y - v‖² + ⟪g, v - y⟫)`. -/
theorem estimate_step_eq {a γ μ γ' c b : ℝ} {v y g v' : H} (hγ' : γ' = (1 - a) * γ + a * μ)
    (hne : γ' ≠ 0) (hv' : γ' • v' = ((1 - a) * γ) • v + (a * μ) • y - a • g) (z : H) :
    (1 - a) * (c + γ / 2 * ‖z - v‖ ^ 2) + a * (b + ⟪g, z - y⟫ + μ / 2 * ‖z - y‖ ^ 2) =
      (1 - a) * c + a * b - a ^ 2 / (2 * γ') * ‖g‖ ^ 2 +
        a * (1 - a) * γ / γ' * (μ / 2 * ‖y - v‖ ^ 2 + ⟪g, v - y⟫) + γ' / 2 * ‖z - v'‖ ^ 2 := by
  set e := v - y with he
  set w := z - v' with hw
  have hb : v' - y = γ'⁻¹ • (((1 - a) * γ) • e - a • g) := by
    rw [eq_inv_smul_iff₀ hne, smul_sub, hv', he, hγ']
    module
  have hzy : z - y = w + γ'⁻¹ • (((1 - a) * γ) • e - a • g) := by
    rw [← hb, hw]; abel
  have hzv : z - v = w + γ'⁻¹ • (((1 - a) * γ) • e - a • g) - e := by
    rw [← hb, hw, he]; abel
  have hyv : y - v = -e := by rw [he]; abel
  rw [hzy, hzv, hyv]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
    RCLike.conj_to_real]
  rw [real_inner_comm e w, real_inner_comm g w, real_inner_comm g e]
  rw [hγ'] at hne ⊢
  field_simp
  ring

/-- **The canonical form** [Nesterov, Lemma 2.2.3][Nesterov]: if `φ₀ z = c 0 + γ 0 / 2 ‖z - v 0‖²`
and `γ`, `v`, `c` follow Nesterov's recursions
`γ (k + 1) = (1 - α k) γ k + α k μ`, `γ (k + 1) v (k + 1) = (1 - α k) γ k v k + α k μ y k -
α k f' (y k)` and
`c (k + 1) = (1 - α k) c k + α k f (y k) - α k² / (2 γ (k + 1)) ‖f' (y k)‖² +
α k (1 - α k) γ k / γ (k + 1) (μ / 2 ‖y k - v k‖² + ⟪f' (y k), v k - y k⟫)`, with
`γ (k + 1) ≠ 0`, then `φ k z = c k + γ k / 2 ‖z - v k‖²`: `c k = φ k*` is the minimal value of
`φ k`, and `v k` its minimizer for `γ k > 0`. -/
theorem estimateSeq_eq {γ c : ℕ → ℝ} {v : ℕ → H} (hφ₀ : ∀ z, φ₀ z = c 0 + γ 0 / 2 * ‖z - v 0‖ ^ 2)
    (hγ : ∀ k, γ (k + 1) = (1 - α k) * γ k + α k * μ) (hγne : ∀ k, γ (k + 1) ≠ 0)
    (hv : ∀ k, γ (k + 1) • v (k + 1) = ((1 - α k) * γ k) • v k + (α k * μ) • y k - α k • f' (y k))
    (hc : ∀ k, c (k + 1) = (1 - α k) * c k + α k * f (y k) -
      α k ^ 2 / (2 * γ (k + 1)) * ‖f' (y k)‖ ^ 2 + α k * (1 - α k) * γ k / γ (k + 1) *
        (μ / 2 * ‖y k - v k‖ ^ 2 + ⟪f' (y k), v k - y k⟫))
    (k : ℕ) (z : H) : estimateSeq f f' μ α y φ₀ k z = c k + γ k / 2 * ‖z - v k‖ ^ 2 := by
  induction k generalizing z with
  | zero => exact hφ₀ z
  | succ k ih =>
    rw [estimateSeq_succ, ih, estimate_step_eq (hγ k) (hγne k) (hv k), hc]

end Recursion

/-! ### The general scheme of optimal methods -/

section Scheme

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {f' : H → H} {L μ : ℝ} {γ α : ℕ → ℝ} {x y v : ℕ → H}

/-- A run of **Nesterov's general scheme of optimal methods** (2.2.7)
([Nesterov, Section 2.2.1][Nesterov]): `γ 0 > 0`, `v 0 = x 0`, and for every `k`
* `α k ∈ [0, 1]` with `L α k² = (1 - α k) γ k + α k μ = γ (k + 1)` (step (a));
* `y k = (α k γ k v k + γ (k + 1) x k) / (γ k + α k μ)` (step (b));
* `f (x (k + 1)) ≤ f (y k) - ‖f' (y k)‖² / (2 L)` (step (c), for example the gradient step
  `x (k + 1) = y k - f' (y k) / L` of the constant step scheme I (2.2.19));
* `v (k + 1) = ((1 - α k) γ k v k + α k μ y k - α k f' (y k)) / γ (k + 1)` (step (d)).

The equations of steps (b) and (d) are multiplied out. Nesterov computes `α k ∈ (0, 1)` as the
positive root of the equation of step (a). -/
structure IsOptimalMethodRun (f : H → ℝ) (f' : H → H) (L μ : ℝ) (γ α : ℕ → ℝ) (x y v : ℕ → H) :
    Prop where
  /-- `γ 0 > 0`. -/
  γ_zero_pos : 0 < γ 0
  /-- `v 0 = x 0`. -/
  v_zero : v 0 = x 0
  /-- `α k ∈ [0, 1]`. -/
  α_mem : ∀ k, α k ∈ Icc (0 : ℝ) 1
  /-- Step (a): `L α k² = γ (k + 1)`. -/
  mul_sq : ∀ k, L * α k ^ 2 = γ (k + 1)
  /-- Step (a): `γ (k + 1) = (1 - α k) γ k + α k μ`. -/
  γ_succ : ∀ k, γ (k + 1) = (1 - α k) * γ k + α k * μ
  /-- Step (b), multiplied out. -/
  y_eq : ∀ k, (γ k + α k * μ) • y k = (α k * γ k) • v k + γ (k + 1) • x k
  /-- Step (c). -/
  le_x : ∀ k, f (x (k + 1)) ≤ f (y k) - ‖f' (y k)‖ ^ 2 / (2 * L)
  /-- Step (d), multiplied out. -/
  v_succ : ∀ k, γ (k + 1) • v (k + 1) =
    ((1 - α k) * γ k) • v k + (α k * μ) • y k - α k • f' (y k)

namespace IsOptimalMethodRun

variable (h : IsOptimalMethodRun f f' L μ γ α x y v)
include h

/-- `γ k > 0` for every `k`, for `L > 0`. -/
theorem γ_pos (hL : 0 < L) (k : ℕ) : 0 < γ k := by
  induction k with
  | zero => exact h.γ_zero_pos
  | succ k ih =>
    rcases (h.α_mem k).1.eq_or_lt with h0 | h0
    · rw [h.γ_succ k, ← h0]
      simpa using ih
    · rw [← h.mul_sq k]
      positivity

/-- `γ k ≥ μ` for `γ 0 ≥ μ` (from `γ (k + 1) - μ = (1 - α k) (γ k - μ)`, (2.2.10)). -/
theorem le_γ (hγμ : μ ≤ γ 0) (k : ℕ) : μ ≤ γ k := by
  induction k with
  | zero => exact hγμ
  | succ k ih =>
    rw [h.γ_succ k]
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h.α_mem k).2)]

/-- `γ k ≥ γ 0 λ k` for `μ ≥ 0`. -/
theorem mul_prod_le_γ (hμ : 0 ≤ μ) (k : ℕ) : γ 0 * ∏ i ∈ range k, (1 - α i) ≤ γ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h.γ_succ k, prod_range_succ]
    have := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h.α_mem k).2)
    nlinarith [mul_nonneg (h.α_mem k).1 hμ]

/-- [Nesterov, Lemma 2.2.4][Nesterov], linear part: for `γ 0 ≥ μ`, `α k ≥ √(μ / L)`, so
`λ k = ∏_{i < k} (1 - α i) ≤ (1 - √(μ / L))ᵏ`. For `γ 0 = μ` equality holds, since then
`γ k = μ` and `α k = √(μ / L)`. -/
theorem prod_le_pow (hL : 0 < L) (hγμ : μ ≤ γ 0) (k : ℕ) :
    ∏ i ∈ range k, (1 - α i) ≤ (1 - √(μ / L)) ^ k := by
  calc ∏ i ∈ range k, (1 - α i) ≤ ∏ _i ∈ range k, (1 - √(μ / L)) := by
        refine prod_le_prod₀ (fun i _ ↦ sub_nonneg.2 (h.α_mem i).2) fun i _ ↦ ?_
        have hα := h.α_mem i
        have hge : √(μ / L) ≤ α i := by
          rw [show α i = √(α i ^ 2) by rw [Real.sqrt_sq hα.1]]
          refine Real.sqrt_le_sqrt ?_
          rw [div_le_iff₀ hL, mul_comm, h.mul_sq i]
          exact h.le_γ hγμ (i + 1)
        linarith
    _ = (1 - √(μ / L)) ^ k := by simp

/-- [Nesterov, Lemma 2.2.4][Nesterov], sublinear part, in the form of the first edition: for
`μ ≥ 0` and every `γ 0 > 0`, `λ k = ∏_{i < k} (1 - α i) ≤ 4 L / (2 √L + k √(γ 0))²`. The proof
shows `1 / √(λ (k + 1)) - 1 / √(λ k) ≥ √(γ 0 / L) / 2` from `L α k² = γ (k + 1) ≥ γ 0 λ (k + 1)`,
in the form `√(λ k) (2 + k √(γ 0 / L)) ≤ 2`. For `γ 0 ≤ 4 L + μ` this implies the second bound
`4 L / ((γ 0 - μ) (k + 1)²)` of the second edition's (2.2.9). -/
theorem prod_le_four_mul_div (hL : 0 < L) (hμ : 0 ≤ μ) (k : ℕ) :
    ∏ i ∈ range k, (1 - α i) ≤ 4 * L / (2 * √L + k * √(γ 0)) ^ 2 := by
  set c := √(γ 0 / L) with hc_def
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = γ 0 / L := Real.sq_sqrt (div_nonneg h.γ_zero_pos.le hL.le)
  have key : ∀ k : ℕ, √(∏ i ∈ range k, (1 - α i)) * (2 + k * c) ≤ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hl0 := prod_one_sub_nonneg h.α_mem k
      have hl1 := prod_one_sub_nonneg h.α_mem (k + 1)
      set t := √(∏ i ∈ range k, (1 - α i)) with ht_def
      set s := √(∏ i ∈ range (k + 1), (1 - α i)) with hs_def
      have ht0 : 0 ≤ t := Real.sqrt_nonneg _
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hα := h.α_mem k
      have hs2 : s ^ 2 = (1 - α k) * t ^ 2 := by
        rw [hs_def, ht_def, Real.sq_sqrt hl1, Real.sq_sqrt hl0, prod_range_succ]
        ring
      -- `α k ≥ c s`, from `L α k² = γ (k + 1) ≥ γ 0 λ (k + 1)`
      have hαcs : c * s ≤ α k := by
        have h1 : γ 0 * s ^ 2 ≤ L * α k ^ 2 := by
          rw [h.mul_sq k, hs_def, Real.sq_sqrt hl1]
          exact h.mul_prod_le_γ hμ (k + 1)
        have h2 : (c * s) ^ 2 ≤ α k ^ 2 := by
          rw [mul_pow, hc2, div_mul_eq_mul_div, div_le_iff₀ hL]
          linarith
        exact (pow_le_pow_iff_left₀ (mul_nonneg hc hs0) hα.1 two_ne_zero).1 h2
      have hst : s ≤ t := by
        refine (pow_le_pow_iff_left₀ hs0 ht0 two_ne_zero).1 ?_
        rw [hs2]
        nlinarith [mul_nonneg hα.1 (sq_nonneg t)]
      rcases ht0.eq_or_lt with ht | ht
      · have hs : s = 0 := le_antisymm (ht ▸ hst) hs0
        rw [hs, zero_mul]
        norm_num
      · -- `c s t² ≤ t² - s² ≤ 2 t (t - s)`, so `c s t ≤ 2 (t - s)`
        have h3 : c * s * t ^ 2 ≤ 2 * t * (t - s) := by
          nlinarith [mul_le_mul_of_nonneg_right hαcs (sq_nonneg t)]
        have h4 : c * s * t ≤ 2 * (t - s) := by
          have : t * (c * s * t) ≤ t * (2 * (t - s)) := by nlinarith
          exact le_of_mul_le_mul_left this ht
        have h5 : t * (s * (2 + k * c)) ≤ s * 2 := by
          have := mul_le_mul_of_nonneg_left ih hs0
          nlinarith
        have : t * (s * (2 + ((k + 1 : ℕ) : ℝ) * c)) ≤ t * 2 := by
          push_cast
          nlinarith
        exact le_of_mul_le_mul_left this ht
  have hl := prod_one_sub_nonneg h.α_mem k
  have hD : 0 < 2 + k * c := by positivity
  have hsq : √(∏ i ∈ range k, (1 - α i)) ≤ 2 / (2 + k * c) := (le_div_iff₀ hD).2 (key k)
  have hlam : ∏ i ∈ range k, (1 - α i) ≤ (2 / (2 + k * c)) ^ 2 := by
    rw [← Real.sq_sqrt hl]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  have hcL : c * √L = √(γ 0) := by
    rw [hc_def, ← Real.sqrt_mul (div_nonneg h.γ_zero_pos.le hL.le), div_mul_cancel₀ _ hL.ne']
  have e : 2 * √L + k * √(γ 0) = (2 + k * c) * √L := by
    rw [← hcL]
    ring
  have hsL : 0 < √L := Real.sqrt_pos.2 hL
  rw [e, mul_pow, Real.sq_sqrt hL.le]
  calc ∏ i ∈ range k, (1 - α i) ≤ (2 / (2 + k * c)) ^ 2 := hlam
    _ = 4 * L / ((2 + k * c) ^ 2 * L) := by
      field_simp
      ring

section Gradient

variable [CompleteSpace H]

/-- The invariant of the scheme: `f (x k) + γ k / 2 ‖z - v k‖² ≤ φ k z` for Nesterov's
estimating sequence `φ = ConvexAnalysis.estimateSeq f f' μ α y φ₀` with
`φ₀ z = f (x 0) + γ 0 / 2 ‖z - x 0‖²`. By [Nesterov, Lemma 2.2.3][Nesterov] (here
`ConvexAnalysis.estimate_step_eq`) this says `f (x k) ≤ φ k*`, which Nesterov derives before the
scheme (2.2.7). -/
theorem le_estimateSeq (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hμ : 0 ≤ μ) (hL : 0 < L) (k : ℕ) (z : H) :
    f (x k) + γ k / 2 * ‖z - v k‖ ^ 2 ≤
      estimateSeq f f' μ α y (fun z ↦ f (x 0) + γ 0 / 2 * ‖z - x 0‖ ^ 2) k z := by
  induction k generalizing z with
  | zero => simp [h.v_zero]
  | succ k ih =>
    have hγk := h.γ_pos hL k
    have hγk1 := h.γ_pos hL (k + 1)
    have ha := h.α_mem k
    -- the lower model at `y k` and the invariant at `k`
    have hφ : (1 - α k) * (f (x k) + γ k / 2 * ‖z - v k‖ ^ 2) +
        α k * (f (y k) + ⟪f' (y k), z - y k⟫ + μ / 2 * ‖z - y k‖ ^ 2) ≤
        estimateSeq f f' μ α y (fun z ↦ f (x 0) + γ 0 / 2 * ‖z - x 0‖ ^ 2) (k + 1) z := by
      rw [estimateSeq_succ]
      have := mul_le_mul_of_nonneg_left (ih z) (sub_nonneg.2 ha.2)
      linarith
    rw [estimate_step_eq (h.γ_succ k) hγk1.ne' (h.v_succ k)] at hφ
    refine le_trans ?_ hφ
    -- the minimal value is at least `f (x (k + 1))`
    have hconv : f (y k) + ⟪f' (y k), x k - y k⟫ ≤ f (x k) := by
      have := StrongConvexOn.add_hasGradientWithinAt_add_le hf (mem_univ (y k)) (mem_univ (x k))
        (hasGradientWithinAt_univ.2 (hf' (y k)))
      nlinarith [sq_nonneg ‖x k - y k‖]
    -- the choice of `y k`: `α k γ k (v k - y k) + γ (k + 1) (x k - y k) = 0`
    have hy : (α k * γ k) • (v k - y k) + γ (k + 1) • (x k - y k) = 0 := by
      have e := h.y_eq k
      rw [h.γ_succ k] at e ⊢
      calc (α k * γ k) • (v k - y k) + ((1 - α k) * γ k + α k * μ) • (x k - y k)
          = ((α k * γ k) • v k + ((1 - α k) * γ k + α k * μ) • x k) -
              (γ k + α k * μ) • y k := by module
        _ = 0 := by rw [← e, sub_self]
    have hinner : α k * γ k * ⟪f' (y k), v k - y k⟫ + γ (k + 1) * ⟪f' (y k), x k - y k⟫ = 0 := by
      have := congrArg (fun w ↦ ⟪f' (y k), w⟫) hy
      simpa [inner_add_right, inner_smul_right] using this
    have hcoef : α k ^ 2 / (2 * γ (k + 1)) = 1 / (2 * L) := by
      rw [← h.mul_sq k]
      rcases ha.1.eq_or_lt with h0 | h0
      · exfalso
        have := h.mul_sq k
        rw [← h0] at this
        simp at this
        linarith
      · have := hL.ne'
        have := h0.ne'
        field_simp
    have hnn : 0 ≤ α k * (1 - α k) * γ k / γ (k + 1) * (μ / 2 * ‖y k - v k‖ ^ 2) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.2 ha.2)) hγk.le) hγk1.le)
        (by positivity)
    have hle := h.le_x k
    have e2 : α k * (1 - α k) * γ k / γ (k + 1) * ⟪f' (y k), v k - y k⟫ =
        -((1 - α k) * ⟪f' (y k), x k - y k⟫) := by
      field_simp
      linear_combination (1 - α k) * hinner
    have hxk := mul_le_mul_of_nonneg_left hconv (sub_nonneg.2 ha.2)
    rw [mul_add] at hxk
    have e3 : ‖f' (y k)‖ ^ 2 / (2 * L) = 1 / (2 * L) * ‖f' (y k)‖ ^ 2 := by ring
    rw [hcoef, mul_add, e2]
    linarith

/-- **The rate of the general scheme of optimal methods** [Nesterov, Theorem 2.2.1][Nesterov]: for
a `μ`-strongly convex `f`, `μ ≥ 0`, with gradient `f'`, `L > 0`, and a run of the scheme (2.2.7),
`f (x k) - f z ≤ λ k (f (x 0) - f z + γ 0 / 2 ‖x 0 - z‖²)` with `λ k = ∏_{i < k} (1 - α i)`, for
every `z`. Nesterov states it for a minimizer `z = x*` and `f ∈ S^{1,1}_{μ,L}`; no Lipschitz
gradient is needed, only step (c) of the scheme. -/
theorem sub_le (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hμ : 0 ≤ μ) (hL : 0 < L) (k : ℕ) (z : H) :
    f (x k) - f z ≤
      (∏ i ∈ range k, (1 - α i)) * (f (x 0) - f z + γ 0 / 2 * ‖x 0 - z‖ ^ 2) := by
  have h1 := h.le_estimateSeq hf hf' hμ hL k z
  have h2 := estimateSeq_le (y := y) (φ₀ := fun z ↦ f (x 0) + γ 0 / 2 * ‖z - x 0‖ ^ 2) hf hf'
    h.α_mem k z
  have h3 : 0 ≤ γ k / 2 * ‖z - v k‖ ^ 2 := by have := h.γ_pos hL k; positivity
  rw [norm_sub_rev]
  nlinarith

/-- The rate of the general scheme at a minimizer: with an `L`-Lipschitz gradient,
`f (x 0) - f x⋆ ≤ L / 2 ‖x 0 - x⋆‖²` (2.1.9), so
`f (x k) - f x⋆ ≤ λ k (L + γ 0) / 2 ‖x 0 - x⋆‖²`, the first step of the proof of
[Nesterov, Theorem 2.2.2][Nesterov]. -/
theorem sub_le_of_isMinOn (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hLip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hμ : 0 ≤ μ) (hL : 0 < L) {xs : H}
    (hxs : IsMinOn f univ xs) (k : ℕ) :
    f (x k) - f xs ≤ (∏ i ∈ range k, (1 - α i)) * ((L + γ 0) / 2 * ‖x 0 - xs‖ ^ 2) := by
  have h1 := h.sub_le hf hf' hμ hL k xs
  have h2 := descent_lemma hf' hLip xs (x 0)
  rw [gradient_eq_zero_of_isMinOn (hf' xs) hxs, inner_zero_left, add_zero] at h2
  have hl := prod_one_sub_nonneg h.α_mem k
  have := mul_le_mul_of_nonneg_left (show f (x 0) - f xs + γ 0 / 2 * ‖x 0 - xs‖ ^ 2 ≤
    (L + γ 0) / 2 * ‖x 0 - xs‖ ^ 2 by linarith) hl
  linarith

/-- **The rate of the optimal method** for `γ 0 = 3 L + μ` [Nesterov, Theorem 2.2.2][Nesterov],
its `O(1 / k²)` form (the second bound of (2.2.13)): for a `μ`-strongly convex `f`, `μ ≥ 0`, with
an `L`-Lipschitz gradient and a minimizer `x⋆`,
`f (x k) - f x⋆ ≤ 2 (4 L + μ) ‖x 0 - x⋆‖² / (3 (k + 1)²)`, which is
`2 (4 + q) L ‖x 0 - x⋆‖² / (3 (k + 1)²)` with `q = μ / L`; for `μ = 0` this is
`8 L ‖x 0 - x⋆‖² / (3 (k + 1)²)`, (2.2.18) of [Nesterov, Remark 2.2.1][Nesterov]. From
`ConvexAnalysis.IsOptimalMethodRun.prod_le_four_mul_div`. -/
theorem sub_le_div_sq (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hLip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hμ : 0 ≤ μ) (hL : 0 < L) (hγ0 : γ 0 = 3 * L + μ)
    {xs : H} (hxs : IsMinOn f univ xs) (k : ℕ) :
    f (x k) - f xs ≤ 2 * (4 * L + μ) * ‖x 0 - xs‖ ^ 2 / (3 * ((k : ℝ) + 1) ^ 2) := by
  have h1 := h.sub_le_of_isMinOn hf hf' hLip hμ hL hxs k
  have h2 := h.prod_le_four_mul_div hL hμ k
  set a := √L with ha
  set b := √(γ 0) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 hL
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = L := Real.sq_sqrt hL.le
  have hb2 : b ^ 2 = 3 * L + μ := by rw [hb, Real.sq_sqrt (by linarith), hγ0]
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  -- `2 b ≥ 3 a`, so `(2 a + k b)² ≥ 3 a² (k + 1)²`
  have hab : 3 * a ≤ 2 * b := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    nlinarith
  have hsq : 3 * L * ((k : ℝ) + 1) ^ 2 ≤ (2 * a + k * b) ^ 2 := by
    rw [← ha2]
    nlinarith [mul_le_mul_of_nonneg_left hab (mul_nonneg hk ha0.le), sq_nonneg (k * b),
      mul_nonneg hk hk]
  have hlam : ∏ i ∈ range k, (1 - α i) ≤ 4 / (3 * ((k : ℝ) + 1) ^ 2) := by
    refine h2.trans ?_
    rw [div_le_div_iff₀ (pow_pos (by nlinarith [mul_nonneg hk hb0]) 2) (by positivity)]
    nlinarith
  have hR : 0 ≤ (L + γ 0) / 2 * ‖x 0 - xs‖ ^ 2 := by
    have := h.γ_zero_pos
    positivity
  calc f (x k) - f xs ≤ (∏ i ∈ range k, (1 - α i)) * ((L + γ 0) / 2 * ‖x 0 - xs‖ ^ 2) := h1
    _ ≤ 4 / (3 * ((k : ℝ) + 1) ^ 2) * ((L + γ 0) / 2 * ‖x 0 - xs‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hlam hR
    _ = 2 * (4 * L + μ) * ‖x 0 - xs‖ ^ 2 / (3 * ((k : ℝ) + 1) ^ 2) := by
        rw [hγ0]
        field_simp
        ring

end Gradient

end IsOptimalMethodRun

end Scheme

/-! ### The constant step scheme III -/

section ConstantStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {L μ a : ℝ} {x y : ℕ → H}

/-- **The constant step scheme III** (2.2.22) is a run of the general scheme
([Nesterov, Section 2.2.1][Nesterov]): for `f` with an `L`-Lipschitz gradient, `μ > 0`,
`a ∈ (0, 1]` with `L a² = μ` (so `a = √(μ / L)`), `y 0 = x 0`,
`x (k + 1) = y k - f' (y k) / L` and `y (k + 1) = x (k + 1) + β (x (k + 1) - x k)` with
`β = (1 - a) / (1 + a)`, the sequences `γ k = μ`, `α k = a`, `x`, `y` and
`v 0 = x 0`, `v (k + 1) = x k + (x (k + 1) - x k) / a` are a run of (2.2.7). Nesterov derives the
scheme from (2.2.7) by eliminating `v` and `γ` (the schemes (2.2.20) and (2.2.22) with
`α 0 = √(μ / L)`). -/
theorem isOptimalMethodRun_of_constantStep (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hLip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hμ : 0 < μ) (ha : a ∈ Ioc (0 : ℝ) 1)
    (haL : L * a ^ 2 = μ) (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((1 - a) / (1 + a)) • (x (k + 1) - x k)) :
    ∃ v, IsOptimalMethodRun f f' L μ (fun _ ↦ μ) (fun _ ↦ a) x y v := by
  have ha0 : a ≠ 0 := ha.1.ne'
  have hL : 0 < L := by
    by_contra hL
    have : L * a ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hL) (sq_nonneg a)
    linarith
  have h1a : (1 + a) ≠ 0 := by linarith [ha.1]
  have hβ : (1 + a) * ((1 - a) / (1 + a)) = 1 - a := by field_simp
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  let v : ℕ → H := fun k ↦ Nat.casesOn k (x 0) fun k ↦ x k + a⁻¹ • (x (k + 1) - x k)
  have hv0 : v 0 = x 0 := rfl
  have hv1 : ∀ k, v (k + 1) = x k + a⁻¹ • (x (k + 1) - x k) := fun k ↦ rfl
  -- step (b): `(1 + a) y k = a v k + x k`
  have hyv : ∀ k, (1 + a) • y k = a • v k + x k := by
    intro k
    cases k with
    | zero => rw [hy0, hv0]; module
    | succ k =>
      rw [hy k, hv1 k]
      linear_combination (norm := module) hβ • (x (k + 1) - x k) - hai • (x (k + 1) - x k)
  -- the gradient from the step
  have hg : ∀ k, f' (y k) = L • (y k - x (k + 1)) := by
    intro k
    rw [hx k, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  refine ⟨v, ⟨hμ, hv0, fun _ ↦ ⟨ha.1.le, ha.2⟩, fun _ ↦ haL, fun _ ↦ by ring, fun k ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · -- step (b)
    linear_combination (norm := module) μ • hyv k
  · -- step (c): the gradient step decreases `f` by `‖f' (y k)‖² / (2 L)`
    have h := apply_sub_smul_gradient_le hf' hLip L⁻¹ (y k)
    rw [← hx k] at h
    have e : L⁻¹ * (1 - L⁻¹ * L / 2) * ‖f' (y k)‖ ^ 2 = ‖f' (y k)‖ ^ 2 / (2 * L) := by
      field_simp
      ring
    linarith
  · -- step (d)
    rw [hv1 k, hg k, ← haL]
    have hvk := hyv k
    linear_combination (norm := module) hai • ((L * a) • (x (k + 1) - x k)) +
      ((1 - a) * L * a) • hvk

/-- **The rate of the constant step scheme III** [Nesterov, Section 2.2.1][Nesterov], (2.2.22):
for a `μ`-strongly convex `f` with an `L`-Lipschitz gradient, `0 < μ ≤ L`, `y 0 = x 0`,
`x (k + 1) = y k - f' (y k) / L` and `y (k + 1) = x (k + 1) + β (x (k + 1) - x k)` with
`β = (1 - √(μ / L)) / (1 + √(μ / L))`,
`f (x k) - f z ≤ (1 - √(μ / L))ᵏ (f (x 0) - f z + μ / 2 ‖x 0 - z‖²)` for every `z`, by
[Nesterov, Theorem 2.2.1][Nesterov] with `γ 0 = μ`, where `λ k = (1 - √(μ / L))ᵏ`. -/
theorem constantStep_sub_le (hf : StrongConvexOn univ μ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hLip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hμ : 0 < μ) (hμL : μ ≤ L) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) +
      ((1 - √(μ / L)) / (1 + √(μ / L))) • (x (k + 1) - x k)) (k : ℕ) (z : H) :
    f (x k) - f z ≤ (1 - √(μ / L)) ^ k * (f (x 0) - f z + μ / 2 * ‖x 0 - z‖ ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have ha : √(μ / L) ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.2 (div_pos hμ hL), Real.sqrt_le_one.2 ((div_le_one hL).2 hμL)⟩
  have haL : L * √(μ / L) ^ 2 = μ := by
    rw [Real.sq_sqrt (div_pos hμ hL).le]
    field_simp
  obtain ⟨v, hv⟩ := isOptimalMethodRun_of_constantStep hf' hLip hμ ha haL hy0 hx hy
  simpa using hv.sub_le hf hf' hμ.le hL k z

/-- **The rate of the constant step scheme III** at a minimizer `x⋆`:
`f (x k) - f x⋆ ≤ (1 - √(μ / L))ᵏ (L + μ) / 2 ‖x 0 - x⋆‖²`. This sharpens (2.2.23) of
[Nesterov, Section 2.2.1][Nesterov], which has `e^{-k √(μ / L)} ≥ (1 - √(μ / L))ᵏ`. -/
theorem constantStep_sub_le_of_isMinOn (hf : StrongConvexOn univ μ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hLip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hμ : 0 < μ) (hμL : μ ≤ L) (hy0 : y 0 = x 0) (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) +
      ((1 - √(μ / L)) / (1 + √(μ / L))) • (x (k + 1) - x k)) {xs : H}
    (hxs : IsMinOn f univ xs) (k : ℕ) :
    f (x k) - f xs ≤ (1 - √(μ / L)) ^ k * ((L + μ) / 2 * ‖x 0 - xs‖ ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have h1 := constantStep_sub_le hf hf' hLip hμ hμL hy0 hx hy k xs
  have h2 := descent_lemma hf' hLip xs (x 0)
  rw [gradient_eq_zero_of_isMinOn (hf' xs) hxs, inner_zero_left, add_zero] at h2
  have hq : 0 ≤ 1 - √(μ / L) := sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  have := mul_le_mul_of_nonneg_left (show f (x 0) - f xs + μ / 2 * ‖x 0 - xs‖ ^ 2 ≤
    (L + μ) / 2 * ‖x 0 - xs‖ ^ 2 by linarith) (pow_nonneg hq k)
  linarith

/-- The positive root `(μ - γ + √((γ - μ)² + 4 L γ)) / (2 L)` of step (a) of the scheme (2.2.7),
`L a² = (1 - a) γ + a μ`. -/
noncomputable def optimalMethodRoot (L μ γ : ℝ) : ℝ :=
  (μ - γ + √((γ - μ) ^ 2 + 4 * L * γ)) / (2 * L)

/-- For `L > 0`, `γ > 0` and `μ ≤ L`, `optimalMethodRoot L μ γ ∈ (0, 1]` solves
`L a² = (1 - a) γ + a μ`. -/
theorem optimalMethodRoot_spec {γ : ℝ} (hL : 0 < L) (hμL : μ ≤ L) (hγ : 0 < γ) :
    optimalMethodRoot L μ γ ∈ Ioc (0 : ℝ) 1 ∧
      L * optimalMethodRoot L μ γ ^ 2 = (1 - optimalMethodRoot L μ γ) * γ +
        optimalMethodRoot L μ γ * μ := by
  have hD : 0 ≤ (γ - μ) ^ 2 + 4 * L * γ := by positivity
  set r := √((γ - μ) ^ 2 + 4 * L * γ) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (γ - μ) ^ 2 + 4 * L * γ := Real.sq_sqrt hD
  -- `r > γ - μ` and `r ≤ 2 L + γ - μ`
  have h1 : γ - μ < r := by
    rcases le_or_gt (γ - μ) 0 with h | h
    · nlinarith [mul_pos hL hγ]
    · nlinarith [mul_pos hL hγ]
  have h2 : r ≤ 2 * L + γ - μ := by
    nlinarith
  unfold optimalMethodRoot
  rw [← hr]
  refine ⟨⟨div_pos (by linarith) (by linarith), ?_⟩, ?_⟩
  · rw [div_le_one (by linarith)]
    linarith
  · field_simp
    nlinarith

/-- **Nesterov's general scheme has a run** from every `x₀` and `γ₀ > 0`, for `f` with an
`L`-Lipschitz gradient, `L > 0` and `0 ≤ μ ≤ L`: the **constant step scheme I** (2.2.19), with
`α k = ConvexAnalysis.optimalMethodRoot L μ (γ k)` and the gradient step
`x (k + 1) = y k - f' (y k) / L` in step (c). -/
theorem exists_isOptimalMethodRun (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hLip : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hL : 0 < L) (hμ : 0 ≤ μ) (hμL : μ ≤ L)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (x₀ : H) :
    ∃ (γ α : ℕ → ℝ) (x y v : ℕ → H), γ 0 = γ₀ ∧ x 0 = x₀ ∧
      (∀ k, x (k + 1) = y k - L⁻¹ • f' (y k)) ∧ IsOptimalMethodRun f f' L μ γ α x y v := by
  -- one step on the state `(x k, v k, γ k)`
  let yOf : H × H × ℝ → H := fun p ↦
    (p.2.2 + optimalMethodRoot L μ p.2.2 * μ)⁻¹ • ((optimalMethodRoot L μ p.2.2 * p.2.2) • p.2.1 +
      (L * optimalMethodRoot L μ p.2.2 ^ 2) • p.1)
  let step : H × H × ℝ → H × H × ℝ := fun p ↦
    (yOf p - L⁻¹ • f' (yOf p),
      (L * optimalMethodRoot L μ p.2.2 ^ 2)⁻¹ •
        (((1 - optimalMethodRoot L μ p.2.2) * p.2.2) • p.2.1 +
          (optimalMethodRoot L μ p.2.2 * μ) • yOf p - optimalMethodRoot L μ p.2.2 • f' (yOf p)),
      L * optimalMethodRoot L μ p.2.2 ^ 2)
  let st : ℕ → H × H × ℝ := fun k ↦ Nat.rec (x₀, x₀, γ₀) (fun _ p ↦ step p) k
  have hst : ∀ k, st (k + 1) = step (st k) := fun k ↦ rfl
  have hpos : ∀ k, 0 < (st k).2.2 := by
    intro k
    induction k with
    | zero => exact hγ₀
    | succ k ih =>
      rw [hst]
      have := (optimalMethodRoot_spec hL hμL ih).1.1
      exact mul_pos hL (pow_pos this 2)
  refine ⟨fun k ↦ (st k).2.2, fun k ↦ optimalMethodRoot L μ (st k).2.2, fun k ↦ (st k).1,
    fun k ↦ yOf (st k), fun k ↦ (st k).2.1, rfl, rfl, fun k ↦ rfl,
    ⟨hγ₀, rfl, fun k ↦ ?_, fun k ↦ rfl, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · exact Ioc_subset_Icc_self (optimalMethodRoot_spec hL hμL (hpos k)).1
  · exact (optimalMethodRoot_spec hL hμL (hpos k)).2
  · -- step (b)
    have ha := (optimalMethodRoot_spec hL hμL (hpos k)).1
    have hne : (st k).2.2 + optimalMethodRoot L μ (st k).2.2 * μ ≠ 0 := by
      have := hpos k
      have := mul_nonneg ha.1.le hμ
      positivity
    simp only [hst, step, yOf]
    rw [smul_inv_smul₀ hne]
  · -- step (c)
    have h := apply_sub_smul_gradient_le hf' hLip L⁻¹ (yOf (st k))
    have e : L⁻¹ * (1 - L⁻¹ * L / 2) * ‖f' (yOf (st k))‖ ^ 2 =
        ‖f' (yOf (st k))‖ ^ 2 / (2 * L) := by
      field_simp
      ring
    simp only [hst, step]
    linarith
  · -- step (d)
    have hne : L * optimalMethodRoot L μ (st k).2.2 ^ 2 ≠ 0 := by
      have := hpos (k + 1)
      rw [hst] at this
      exact this.ne'
    simp only [hst, step]
    rw [smul_inv_smul₀ hne]

end ConstantStep

/-! ### A slip in the optimality discussion after Theorem 2.2.2 -/

/-- The displayed inequality `f (x k) - f* ≤ 10 μ R² / (3 (e^{(k + 1) √q} - 1))`, `q = μ / L`,
which [Nesterov, Section 2.2.1][Nesterov] derives from (2.2.13) after Theorem 2.2.2, is false for
`k = 0`: `f x = L / 2 x²` on `ℝ` is `μ`-strongly convex for `μ = L / 100` with the
`L`-Lipschitz gradient `L x` and the minimizer `0`, and from `x 0 = R ≠ 0`,
`f (x 0) - f 0 = L R² / 2 > 10 μ R² / (3 (e^{√q} - 1))`, since `e^{1/10} - 1 ≥ 1/10`. -/
theorem not_sub_le_ten_mul_div_of_quadratic {L R : ℝ} (hL : 0 < L) (hR : R ≠ 0) :
    StrongConvexOn univ (L / 100) (fun x : ℝ ↦ L / 2 * x ^ 2) ∧
      (∀ x : ℝ, HasGradientAt (fun x : ℝ ↦ L / 2 * x ^ 2) (L * x) x) ∧
      (∀ x y : ℝ, ‖L * x - L * y‖ ≤ L * ‖x - y‖) ∧ IsMinOn (fun x : ℝ ↦ L / 2 * x ^ 2) univ 0 ∧
      10 * (L / 100) * ‖R - 0‖ ^ 2 / (3 * (Real.exp (((0 : ℕ) + 1) * √((L / 100) / L)) - 1)) <
        L / 2 * R ^ 2 - L / 2 * 0 ^ 2 := by
  refine ⟨?_, fun x ↦ ?_, fun x y ↦ ?_, fun x _ ↦ ?_, ?_⟩
  · rw [strongConvexOn_iff_convex]
    have : (fun x : ℝ ↦ L / 2 * x ^ 2 - L / 100 / 2 * ‖x‖ ^ 2) =
        fun x ↦ (99 * L / 200) • x ^ 2 := by
      ext x
      rw [Real.norm_eq_abs, sq_abs, smul_eq_mul]
      ring
    rw [this]
    exact (Even.convexOn_pow even_two).smul (by positivity)
  · refine HasDerivAt.hasGradientAt' ?_
    have := ((hasDerivAt_pow 2 x).const_mul (L / 2))
    convert this using 1
    push_cast
    ring
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg hL.le]
  · rw [Set.mem_ofPred_eq]
    nlinarith [sq_nonneg x]
  · have hR2 : 0 < R ^ 2 := by positivity
    have hq : √((L / 100) / L) = 1 / 10 := by
      rw [show L / 100 / L = (1 / 10) ^ 2 by field_simp; norm_num]
      exact Real.sqrt_sq (by norm_num)
    have he : 1 / 10 ≤ Real.exp (1 / 10) - 1 := by linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
    rw [hq, sub_zero]
    simp only [Nat.cast_zero, zero_add, one_mul, Real.norm_eq_abs, sq_abs]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ L * R ^ 2)]

end ConvexAnalysis
