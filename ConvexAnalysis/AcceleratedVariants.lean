/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.Algorithms

/-!
# Variants of accelerated proximal gradient methods

Backtracking for the proximal gradient method and FISTA, FISTA with variable steps and weights in
`(0, 1]`, Nesterov's second method in the form of Auslender–Teboulle, and the three-sequence form
of FISTA, for `F = f + g` on a real Hilbert space `H` with a convex `f : H → ℝ` with an
`L`-Lipschitz gradient `f'` and a proper lower semicontinuous convex `g : H → EReal`. All of them
have the rate `O(1 / k²)` of FISTA (`O(1 / k)` for the proximal gradient method).

## Main definitions

* `ConvexAnalysis.backtrack P s β`: the first of the trial steps `s, s β, s β², …` at which the
  condition `P` holds.
* `ConvexAnalysis.ProxGradSufficientDecrease f f' g x τ`: the sufficient decrease condition
  `f x⁺ ≤ f x + ⟪f' x, x⁺ - x⟫ + ‖x⁺ - x‖² / (2 τ)` of the proximal gradient step
  `x⁺ = prox_{τ g} (x - τ f' x)` [Beck, (10.20)][Beck].

## Main statements

* `ConvexAnalysis.backtrack_spec`, `ConvexAnalysis.backtrack_steps_spec`: if the condition holds
  on `(0, δ]`, backtracking terminates with a step in `[min s (β δ), s]`
  [Beck, Remark 10.19][Beck]; along a sequence, backtracking from the previous step gives
  nonincreasing steps with this lower bound ([Beck, Section 10.4.2][Beck]; by
  [Beck, Remark 10.22][Beck] the rates do not need the monotonicity). Every step `τ ≤ 1 / L`
  satisfies the sufficient decrease condition
  (`ConvexAnalysis.proxGradSufficientDecrease_of_mul_le_one`, [Beck, Remark 10.17][Beck]).
* `ConvexAnalysis.ista_rate_backtrack`, `ConvexAnalysis.ista_rate_backtrack_of_trial`: the
  **proximal gradient method with backtracking**, from the previous step (Beck's procedure B2) or
  from any trial steps `σ k ≥ min τ (β / L)`,
  `F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 (N + 1) min τ (β / L))` [Beck, Theorem 10.21][Beck];
  `ConvexAnalysis.ista_rate_backtrack_of_strongConvexOn`: the **linear rates** of the distances and
  the values for strongly convex `f` [Beck, Theorem 10.29][Beck].
* `ConvexAnalysis.fista_rate_backtrack`, `ConvexAnalysis.fista_rate_backtrack_beckTeboulle`:
  **FISTA with backtracking**, `F (x (N + 1)) - F x⋆ ≤ 2 ‖x 0 - x⋆‖² / (min τ (β / L) (N + 2)²)`
  for the Beck–Teboulle weights [Beck, Theorem 10.34][Beck].
* `ConvexAnalysis.fista_rate_of_weights`, `ConvexAnalysis.fista_rate_of_weights_of_descent`:
  **FISTA with variable steps and weights `θ k ∈ (0, 1]`** with
  `(1 - θ (k + 1)) γ (k + 1) / θ (k + 1)² ≤ γ k / θ k²`,
  `F (x (N + 1)) - F x⋆ ≤ θ N² / (2 γ N) ‖x 0 - x⋆‖²`, for steps `γ k ≤ 1 / L` or under the
  sufficient decrease condition (the last-iterate bound (26) in the proof of
  [Tseng2008, Corollary 2 (a)][Tseng2008]); `ConvexAnalysis.fista_weights_inv_iff` and
  `ConvexAnalysis.fista_momentum_inv_eq` translate between `θ` and the momentum weights
  `t = 1 / θ`; `ConvexAnalysis.two_div_weights_le`: `θ k = 2 / (k + 2)` is admissible for
  nonincreasing steps.
* `ConvexAnalysis.nesterovSecond_step_le`, `ConvexAnalysis.nesterovSecond_rate_of_descent`,
  `ConvexAnalysis.nesterovSecond_rate`, `ConvexAnalysis.nesterovSecond_rate_two_div`:
  **Nesterov's second method** (Auslender–Teboulle) `y k = (1 - θ k) x k + θ k z k`,
  `z (k + 1) = prox_{(γ k / θ k) g} (z k - (γ k / θ k) f' (y k))`,
  `x (k + 1) = (1 - θ k) x k + θ k z (k + 1)` has the same rate,
  `F (x (N + 1)) - F x⋆ ≤ θ N² / (2 γ N) ‖z 0 - x⋆‖²` (the bound (26) in the proof of
  [Tseng2008, Corollary 1 (a)][Tseng2008]), so `2 L ‖z 0 - x⋆‖² / (N + 2)²` for
  `θ k = 2 / (k + 2)` and `γ k = 1 / L`.
* `ConvexAnalysis.threeSequence_eq`, `ConvexAnalysis.threeSequence_rate_of_weights`,
  `ConvexAnalysis.threeSequence_rate`: **the three-sequence form**
  `y k = (1 - θ k) x k + θ k z k`, `x (k + 1) = prox_{γ k g} (y k - γ k f' (y k))`,
  `z (k + 1) = x k + (x (k + 1) - x k) / θ k` is FISTA with `t k = 1 / θ k`, with the rate
  `θ N² / (2 γ N) ‖z 0 - x⋆‖²`, so `2 L ‖z 0 - x⋆‖² / (N + 2)²` for `θ k = 2 / (k + 2)` and
  `γ = 1 / L`; `ConvexAnalysis.acceleratedGradient_threeSequence_rate` for `g = 0`.

The general results behind these are in `Algorithms.lean`: the fundamental inequality under the
sufficient decrease condition (`ConvexAnalysis.proxGradStep_le_of_descent`), the proximal gradient
method with variable steps (`ConvexAnalysis.ista_rate_of_descent`,
`F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 ∑_{k ≤ N} γ k)`), and FISTA with variable steps
(`ConvexAnalysis.fista_lyapunov_succ_le_of_descent`, `ConvexAnalysis.fista_rate_of_descent`,
`F (x (N + 1)) - F x⋆ ≤ ‖x 0 - x⋆‖² / (2 γ N t N²)` if
`γ (k + 1) (t (k + 1)² - t (k + 1)) ≤ γ k t k²`), of which the fixed-step results there are the
case `γ k = 1 / L`.

## Implementation notes

Steps are step sizes `γ k`, as in `proxGradStep f' g γ x`; Beck's backtracking works with the
constants `L k = 1 / γ k` and the factor `η = 1 / β > 1`, so his constant `α L_f` is
`1 / min τ (β / L)` here. The rates under the sufficient decrease condition need no Lipschitz
constant; it enters only through the lower bound of the steps found by backtracking. The
backtracking theorems take the steps as hypotheses `γ (k + 1) = backtrack (P (k + 1)) (γ k) β`,
with the sufficient decrease condition at the current point (`x k` for the proximal gradient
method, `y k` for FISTA), so steps and iterates can be defined together by recursion. This is the
warm start of Beck's procedures B2 and B3, which begin each search at the previous constant
`L (k - 1)`. For the proximal gradient method any trial steps bounded below will do
(`ista_rate_backtrack_of_trial`, [Beck, Remark 10.22][Beck]), so the steps may also grow again;
FISTA needs nonincreasing steps for its weight condition.

FISTA in `Algorithms.lean` uses momentum weights `t k ≥ 1`; Tseng and optlib use `θ k = 1 / t k`
in `(0, 1]`, as does Nesterov's second method here. Tseng states his results for a fixed `L` in a
normed space with a Bregman distance, the library for variable steps in a Hilbert space with
`D (x, z) = ‖x - z‖² / 2`; his Algorithm 1 with the choice (18) is the method that he attributes to
Auslender and Teboulle [AuslenderTeboulle2006]. The rates compare with a minimizer `x⋆`; the step
inequality `nesterovSecond_step_le` holds for any comparison point `w` in the domain of `g`
(Tseng's (24) without the term `Δ_f / θ ≥ 0`). Tseng's Corollaries 1 (a) and 2 (a) bound the best
iterate against `ε`-minimizers; the last-iterate bounds proved here are (26) in their proofs.
Tseng needs `f` smooth only on `dom g` for Algorithm 1; here `f` is smooth on all of `H`. Since
`θ 0 = 1`, the point `x 0` does not enter
Nesterov's second method or the three-sequence form, and the bounds use `z 0`.

The scope follows optlib's files `NesterovAccelerationFirst`, `NesterovAccelerationSecond`
(Yuxuan Wu, Chenyi Li) and `NesterovSmooth` (Chenyi Li, Ziyu Wang, Zaiwen Wen), which state these
methods in Hilbert spaces for a convex real-valued `h`, with the proximal minimizer as hypothesis,
and fixed or variable steps `≤ 1 / L`. They are covered for lower semicontinuous `h` (automatic in
finite dimension), and no proof was adapted from them; optlib's Lean files have no backtracking.
Mathlib has no accelerated or proximal gradient methods and no backtracking, and no open Mathlib PR
proposes them
(searched on 2026-12-02 for FISTA, Nesterov, accelerated, backtracking, line search, Armijo,
proximal gradient, gradient descent).

## References

* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Sections 10.4 and 10.7
  (Theorems 10.16, 10.21 and 10.34, Remarks 10.17, 10.19, 10.22 and 10.32).
* [P. Tseng, *On accelerated proximal gradient methods for convex-concave
  optimization*][Tseng2008], manuscript, University of Washington, 2008, Algorithms 1 and 2,
  Propositions 1 and 2, Corollaries 1 and 2.
* [A. Auslender, M. Teboulle, *Interior gradient and proximal methods for convex and conic
  optimization*][AuslenderTeboulle2006], SIAM J. Optim. 16 (2006), 697–725.
* [A. Beck, M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*][BeckTeboulle2009], SIAM J. Imaging Sci. 2 (2009), 183–202.

## Tags

accelerated gradient method, FISTA, Nesterov's second method, Auslender–Teboulle method,
backtracking, line search, sufficient decrease, proximal gradient method, rate of convergence
-/

@[expose] public section

open Set Finset
open scoped InnerProductSpace

namespace ConvexAnalysis

/-! ### Backtracking -/

section Backtracking

/-- **Backtracking**: the first of the trial steps `s, s β, s β², …` at which `P` holds, that is
`s β ^ i` with the least `i` such that `P (s β ^ i)` (and `s` if there is none). With
`β ∈ (0, 1)` this is one search of Beck's backtracking procedures for the step size `s β ^ i`
instead of the constant `L η ^ i`: with `s` the previous step it is B2 and B3 of
[Beck, Sections 10.4.2 and 10.7.1][Beck] (both start at `L (k - 1)`), with a fixed `s` it is the
restart of B1 [Beck, Section 10.3.3][Beck]. -/
noncomputable def backtrack (P : ℝ → Prop) (s β : ℝ) : ℝ :=
  s * β ^ sInf {i : ℕ | P (s * β ^ i)}

variable {s β δ : ℝ}

/-- **Backtracking terminates** [Beck, Remark 10.19][Beck]: if `P` holds for all steps in
`(0, δ]`, `s > 0` and `β ∈ (0, 1)`, then the step found by backtracking satisfies `P` and lies in
`[min s (β δ), s]`. -/
theorem backtrack_spec {P : ℝ → Prop} (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (hP : ∀ τ, 0 < τ → τ ≤ δ → P τ) :
    P (backtrack P s β) ∧ min s (β * δ) ≤ backtrack P s β ∧ backtrack P s β ≤ s := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hs) hβ1
  have hne : {i : ℕ | P (s * β ^ i)}.Nonempty := by
    refine ⟨n, hP _ (by positivity) ?_⟩
    rw [lt_div_iff₀ hs] at hn
    linarith [mul_comm (β ^ n) s]
  have hPm : P (s * β ^ sInf {i : ℕ | P (s * β ^ i)}) := Nat.sInf_mem hne
  refine ⟨hPm, ?_, mul_le_of_le_one_right hs.le (pow_le_one₀ hβ0.le hβ1.le)⟩
  unfold backtrack
  generalize hm : sInf {i : ℕ | P (s * β ^ i)} = m
  cases m with
  | zero => simp
  | succ j =>
    have hj : j ∉ {i : ℕ | P (s * β ^ i)} := Nat.notMem_of_lt_sInf (by omega)
    have hδj : δ < s * β ^ j := by
      by_contra h
      exact hj (hP _ (by positivity) (not_lt.1 h))
    rw [pow_succ, ← mul_assoc, mul_comm _ β]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hδj.le hβ0.le)

/-- The step found by backtracking is the initial step `s` or `β` times a rejected trial step. -/
theorem backtrack_eq_or_exists (P : ℝ → Prop) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) :
    backtrack P s β = s ∨ ∃ t, backtrack P s β < t ∧ t ≤ s ∧ β * t = backtrack P s β ∧ ¬P t := by
  unfold backtrack
  generalize hm : sInf {i : ℕ | P (s * β ^ i)} = m
  cases m with
  | zero => simp
  | succ j =>
    have hj : j ∉ {i : ℕ | P (s * β ^ i)} := Nat.notMem_of_lt_sInf (by omega)
    refine Or.inr ⟨s * β ^ j, ?_, mul_le_of_le_one_right hs.le (pow_le_one₀ hβ0.le hβ1.le), ?_, hj⟩
    · rw [pow_succ, ← mul_assoc]
      exact mul_lt_of_lt_one_right (by positivity) hβ1
    · ring

/-- Backtracking returns the initial step `s` if the condition holds at `s`. -/
theorem backtrack_eq_self {P : ℝ → Prop} (hP : P s) : backtrack P s β = s := by
  have h0 : sInf {i : ℕ | P (s * β ^ i)} = 0 := Nat.sInf_eq_zero.2 (Or.inl (by simpa using hP))
  unfold backtrack
  rw [h0, pow_zero, mul_one]

/-- **Backtracking along a sequence** ([Beck, Section 10.4.2, Remark 10.19][Beck]): if each
`P k` holds for all steps in `(0, δ]`, and the steps are found by backtracking from the previous
step, `γ 0 = backtrack (P 0) s β` and `γ (k + 1) = backtrack (P (k + 1)) (γ k) β`, then `P k (γ k)`
holds, and the steps are nonincreasing and lie in `[min s (β δ), s]`. -/
theorem backtrack_steps_spec {P : ℕ → ℝ → Prop} {γ : ℕ → ℝ} (hs : 0 < s) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hP : ∀ k τ, 0 < τ → τ ≤ δ → P k τ)
    (hγ0 : γ 0 = backtrack (P 0) s β) (hγ : ∀ k, γ (k + 1) = backtrack (P (k + 1)) (γ k) β)
    (k : ℕ) : P k (γ k) ∧ min s (β * δ) ≤ γ k ∧ γ (k + 1) ≤ γ k ∧ γ k ≤ s := by
  have hm : 0 < min s (β * δ) := lt_min hs (mul_pos hβ0 hδ)
  have key : ∀ k, P k (γ k) ∧ min s (β * δ) ≤ γ k ∧ γ k ≤ s := by
    intro k
    induction k with
    | zero =>
      rw [hγ0]
      exact backtrack_spec hs hβ0 hβ1 hδ (hP 0)
    | succ k ih =>
      obtain ⟨-, h1, h2⟩ := ih
      obtain ⟨h3, h4, h5⟩ := backtrack_spec (hm.trans_le h1) hβ0 hβ1 hδ (hP (k + 1))
      rw [hγ k]
      exact ⟨h3, le_min h1 (min_le_right _ _) |>.trans h4, h5.trans h2⟩
  obtain ⟨h1, h2, h3⟩ := key k
  refine ⟨h1, h2, ?_, h3⟩
  rw [hγ k]
  exact (backtrack_spec (hm.trans_le h2) hβ0 hβ1 hδ (hP (k + 1))).2.2

end Backtracking

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → ℝ} {f' : H → H} {g : H → EReal} {L : ℝ}

/-- The **sufficient decrease condition** of the proximal gradient step with step size `τ` at
`x`: `f x⁺ ≤ f x + ⟪f' x, x⁺ - x⟫ + ‖x⁺ - x‖² / (2 τ)` for `x⁺ = prox_{τ g} (x - τ f' x)`
[Beck, (10.20)][Beck]. Backtracking searches for a step that satisfies it. -/
def ProxGradSufficientDecrease (f : H → ℝ) (f' : H → H) (g : H → EReal) (x : H) (τ : ℝ) : Prop :=
  f (proxGradStep f' g τ x) ≤ f x + ⟪f' x, proxGradStep f' g τ x - x⟫_ℝ +
    ‖proxGradStep f' g τ x - x‖ ^ 2 / (2 * τ)

/-- Every step `0 < τ ≤ 1 / L` satisfies the sufficient decrease condition, by the descent lemma
([Beck, Remark 10.17][Beck], there for `τ = 1 / L`). -/
theorem proxGradSufficientDecrease_of_mul_le_one (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {τ : ℝ} (hτ : 0 < τ) (hτL : τ * L ≤ 1) (x : H) :
    ProxGradSufficientDecrease f f' g x τ :=
  descent_lemma_of_mul_le_one hf' hL hτ hτL x _

/-- The steps found by backtracking for the proximal gradient step at the points `x k`. -/
private theorem backtrack_proxGrad (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) {τ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ1 : β < 1) {γ : ℕ → ℝ} {x : ℕ → H}
    (hγ0 : γ 0 = backtrack (ProxGradSufficientDecrease f f' g (x 0)) τ β)
    (hγ : ∀ k, γ (k + 1) = backtrack (ProxGradSufficientDecrease f f' g (x (k + 1))) (γ k) β)
    (k : ℕ) :
    ProxGradSufficientDecrease f f' g (x k) (γ k) ∧ min τ (β / L) ≤ γ k ∧ γ (k + 1) ≤ γ k ∧
      0 < γ k := by
  obtain ⟨h1, h2, h3, -⟩ := backtrack_steps_spec (P := fun k ↦ ProxGradSufficientDecrease f f' g
    (x k)) hτ hβ0 hβ1 (inv_pos.2 hL0)
    (fun _ _ h0 h1 ↦ proxGradSufficientDecrease_of_mul_le_one hf' hL h0
      ((le_div_iff₀ hL0).1 (by rwa [one_div])) _) hγ0 hγ k
  rw [← div_eq_mul_inv] at h2
  exact ⟨h1, h2, h3, (lt_min hτ (div_pos hβ0 hL0)).trans_le h2⟩

/-- **The proximal gradient method with backtracking from any trial steps** ([Beck, Theorem
10.21][Beck], which by [Beck, Remark 10.22][Beck] needs only the sufficient decrease condition and
the lower bound of the steps): for convex `f` with an `L`-Lipschitz gradient, `τ > 0`,
`β ∈ (0, 1)`, trial steps `σ k ≥ min τ (β / L)`, steps found by backtracking from them,
`γ k = backtrack (ProxGradSufficientDecrease f f' g (x k)) (σ k) β`, and
`x (k + 1) = prox_{γ k g} (x k - γ k f' (x k))`, every `y` with `g y = s` finite satisfies
`F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 (N + 1) min τ (β / L))`. This covers a fixed trial step
`σ k = τ` (as in Beck's procedure B1 for the nonconvex case), the warm start of B2
(`ista_rate_backtrack`) and other rules that let the steps grow again. -/
theorem ista_rate_backtrack_of_trial (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {τ β : ℝ} (hτ : 0 < τ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {σ γ : ℕ → ℝ} {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (x k)) (hσ : ∀ k, min τ (β / L) ≤ σ k)
    (hγ : ∀ k, γ k = backtrack (ProxGradSufficientDecrease f f' g (x k)) (σ k) β)
    {y : H} {s : ℝ} (hy : g y = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f y + s) ≤ ‖x 0 - y‖ ^ 2 / (2 * (N + 1) * min τ (β / L)) := by
  have hm : 0 < min τ (β / L) := lt_min hτ (div_pos hβ0 hL0)
  have hb : ∀ k, ProxGradSufficientDecrease f f' g (x k) (γ k) ∧ min τ (β / L) ≤ γ k := by
    intro k
    obtain ⟨h1, h2, -⟩ := backtrack_spec (hm.trans_le (hσ k)) hβ0 hβ1 (inv_pos.2 hL0)
      (fun _ h0 h1 ↦ proxGradSufficientDecrease_of_mul_le_one hf' hL h0
        ((le_div_iff₀ hL0).1 (by rwa [one_div])) (x k))
    rw [← hγ k] at h1 h2
    rw [← div_eq_mul_inv] at h2
    exact ⟨h1, (le_min (hσ k) (min_le_right _ _)).trans h2⟩
  obtain ⟨r, hr, h⟩ := ista_rate_of_descent hf hf' hg hglsc hgp (fun k ↦ hm.trans_le (hb k).2) hx
    (fun k ↦ by
      have := (hb k).1
      rw [ProxGradSufficientDecrease, ← hx k] at this
      exact this) hy N
  refine ⟨r, hr, h.trans ?_⟩
  have hsum : (N + 1) * min τ (β / L) ≤ ∑ k ∈ range (N + 1), γ k := by
    have := Finset.card_nsmul_le_sum (range (N + 1)) γ (min τ (β / L)) fun k _ ↦ (hb k).2
    rw [card_range, nsmul_eq_mul] at this
    exact_mod_cast this
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- **The proximal gradient method with backtracking** [Beck, Theorem 10.21][Beck] (with the
backtracking procedure B2 of [Beck, Section 10.4.2][Beck], which starts the search at the previous
step, written for step sizes): for convex `f` with an `L`-Lipschitz gradient, an initial step
`τ > 0`, `β ∈ (0, 1)`, `γ 0 = backtrack (ProxGradSufficientDecrease f f' g (x 0)) τ β`,
`γ (k + 1) = backtrack (ProxGradSufficientDecrease f f' g (x (k + 1))) (γ k) β`, and
`x (k + 1) = prox_{γ k g} (x k - γ k f' (x k))`, every `y` with `g y = s` finite satisfies
`F (x (N + 1)) - F y ≤ ‖x 0 - y‖² / (2 (N + 1) min τ (β / L))`. For `τ ≥ β / L` this is the rate
of `ista_rate` with `L` replaced by `L / β`; Beck's constant `α L_f` is `1 / min τ (β / L)`. The
case of `ista_rate_backtrack_of_trial` with the trial steps `τ, γ 0, γ 1, …`. -/
theorem ista_rate_backtrack (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {τ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ1 : β < 1) {γ : ℕ → ℝ} {x : ℕ → H} (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (x k))
    (hγ0 : γ 0 = backtrack (ProxGradSufficientDecrease f f' g (x 0)) τ β)
    (hγ : ∀ k, γ (k + 1) = backtrack (ProxGradSufficientDecrease f f' g (x (k + 1))) (γ k) β)
    {y : H} {s : ℝ} (hy : g y = s) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f y + s) ≤ ‖x 0 - y‖ ^ 2 / (2 * (N + 1) * min τ (β / L)) := by
  have hb := backtrack_proxGrad hf' hL0 hL hτ hβ0 hβ1 hγ0 hγ
  refine ista_rate_backtrack_of_trial (σ := fun k ↦ Nat.rec τ (fun j _ ↦ γ j) k) hf hf' hL0 hL hg
    hglsc hgp hτ hβ0 hβ1 hx (fun k ↦ ?_) (fun k ↦ ?_) hy N
  · rcases k with _ | k
    · exact min_le_left _ _
    · exact (hb k).2.1
  · rcases k with _ | k
    · exact hγ0
    · exact hγ k

/-- **Linear convergence of the proximal gradient method with backtracking** for a `μ`-strongly
convex `f`, `μ ≥ 0` [Beck, Theorem 10.29][Beck] (with the backtracking procedure B2): with the steps
of `ista_rate_backtrack`, `δ = min τ (β / L)` and a minimizer `x⋆` of `F = f + g` with `g x⋆ = s`,
`‖x N - x⋆‖² ≤ (1 - δ μ)ᴺ ‖x 0 - x⋆‖²` and
`F (x (N + 1)) - F x⋆ ≤ (1 - δ μ)ᴺ⁺¹ ‖x 0 - x⋆‖² / (2 δ)`. -/
theorem ista_rate_backtrack_of_strongConvexOn {μ : ℝ} (hf : StrongConvexOn univ μ f) (hμ : 0 ≤ μ)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {τ β : ℝ} (hτ : 0 < τ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {γ : ℕ → ℝ} {x : ℕ → H}
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (x k))
    (hγ0 : γ 0 = backtrack (ProxGradSufficientDecrease f f' g (x 0)) τ β)
    (hγ : ∀ k, γ (k + 1) = backtrack (ProxGradSufficientDecrease f f' g (x (k + 1))) (γ k) β)
    {xs : H} {s : ℝ} (hs : g xs = s) (hxs : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (N : ℕ) :
    ‖x N - xs‖ ^ 2 ≤ (1 - min τ (β / L) * μ) ^ N * ‖x 0 - xs‖ ^ 2 ∧
      ∃ r : ℝ, g (x (N + 1)) = r ∧ f (x (N + 1)) + r - (f xs + s) ≤
        (1 - min τ (β / L) * μ) ^ (N + 1) * ‖x 0 - xs‖ ^ 2 / (2 * min τ (β / L)) := by
  have hb := backtrack_proxGrad hf' hL0 hL hτ hβ0 hβ1 hγ0 hγ
  refine ista_rate_of_strongConvexOn_of_descent hf hμ hf' hg hglsc hgp
    (lt_min hτ (div_pos hβ0 hL0)) (fun k ↦ (hb k).2.1) hx (fun k ↦ ?_) hs hxs N
  have := (hb k).1
  rwa [ProxGradSufficientDecrease, ← hx k] at this

/-- **FISTA with backtracking** (the proof of [Beck, Theorem 10.34][Beck] with the weights of
[Beck, Remark 10.35][Beck]; the backtracking procedure B3 of [Beck, Section 10.7.1][Beck], written
for step sizes): for convex `f` with an `L`-Lipschitz gradient, momentum weights
`t 0 = 1`, `t k ≥ 1`, `t (k + 1)² - t (k + 1) ≤ t k²`, an initial step `τ > 0`, `β ∈ (0, 1)`,
steps found by backtracking from the previous step at the points `y k`, and the iteration
`y 0 = x 0`, `x (k + 1) = prox_{γ k g} (y k - γ k f' (y k))`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)`,
`F (x (N + 1)) - F x⋆ ≤ ‖x 0 - x⋆‖² / (2 min τ (β / L) t N²)` for a minimizer `x⋆` of `F = f + g`.
-/
theorem fista_rate_backtrack (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {τ β : ℝ} (hτ : 0 < τ) (hβ0 : 0 < β)
    (hβ1 : β < 1) {γ t : ℕ → ℝ} {x y : ℕ → H} (ht0 : t 0 = 1) (ht1 : ∀ k, 1 ≤ t k)
    (htt : ∀ k, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    (hγ0 : γ 0 = backtrack (ProxGradSufficientDecrease f f' g (y 0)) τ β)
    (hγ : ∀ k, γ (k + 1) = backtrack (ProxGradSufficientDecrease f f' g (y (k + 1))) (γ k) β)
    {xs : H} {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ ‖x 0 - xs‖ ^ 2 / (2 * min τ (β / L) * t N ^ 2) := by
  have hb := backtrack_proxGrad hf' hL0 hL hτ hβ0 hβ1 hγ0 hγ
  have htt' : ∀ k, γ (k + 1) * (t (k + 1) ^ 2 - t (k + 1)) ≤ γ k * t k ^ 2 := fun k ↦ by
    have h0 : 0 ≤ t (k + 1) ^ 2 - t (k + 1) := by nlinarith [ht1 (k + 1)]
    calc γ (k + 1) * (t (k + 1) ^ 2 - t (k + 1)) ≤ γ k * (t (k + 1) ^ 2 - t (k + 1)) :=
          mul_le_mul_of_nonneg_right (hb k).2.2.1 h0
      _ ≤ γ k * t k ^ 2 := mul_le_mul_of_nonneg_left (htt k) (hb k).2.2.2.le
  obtain ⟨r, hr, h⟩ := fista_rate_of_descent hf hf' hg hglsc hgp (fun k ↦ (hb k).2.2.2) ht0 ht1
    htt' hy0 hx (fun k ↦ by
      have := (hb k).1
      rw [ProxGradSufficientDecrease, ← hx k] at this
      exact this) hy hs hmin N
  refine ⟨r, hr, h.trans ?_⟩
  have htN : 0 < t N := lt_of_lt_of_le one_pos (ht1 N)
  have hm : 0 < min τ (β / L) := lt_min hτ (div_pos hβ0 hL0)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb N).2.1 two_pos.le)
      (sq_nonneg _))

/-- **FISTA with backtracking and the Beck–Teboulle weights** [Beck, Theorem 10.34][Beck]:
`F (x (N + 1)) - F x⋆ ≤ 2 ‖x 0 - x⋆‖² / (min τ (β / L) (N + 2)²)`. Beck's constant `α L_f` is
`1 / min τ (β / L)`, which is `L / β` for `τ ≥ β / L`. -/
theorem fista_rate_backtrack_beckTeboulle (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {τ β : ℝ} (hτ : 0 < τ)
    (hβ0 : 0 < β) (hβ1 : β < 1) {γ t : ℕ → ℝ} {x y : ℕ → H} (ht0 : t 0 = 1)
    (ht : ∀ k, t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    (hγ0 : γ 0 = backtrack (ProxGradSufficientDecrease f f' g (y 0)) τ β)
    (hγ : ∀ k, γ (k + 1) = backtrack (ProxGradSufficientDecrease f f' g (y (k + 1))) (γ k) β)
    {xs : H} {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤
        2 * ‖x 0 - xs‖ ^ 2 / (min τ (β / L) * ((N : ℝ) + 2) ^ 2) := by
  obtain ⟨r, hr, h⟩ := fista_rate_backtrack hf hf' hL0 hL hg hglsc hgp hτ hβ0 hβ1 ht0
    (one_le_beckTeboulle ht0 ht) (fun k ↦ (beckTeboulle_sq_sub ht k).le) hy0 hx hy hγ0 hγ hs
    hmin N
  refine ⟨r, hr, h.trans ?_⟩
  have hN := le_beckTeboulle ht0 ht N
  have hm : 0 < min τ (β / L) := lt_min hτ (div_pos hβ0 hL0)
  have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have htN : 0 < t N := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : ((N : ℝ) + 2) ^ 2 ≤ 4 * t N ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hm.le (sq_nonneg ‖x 0 - xs‖))]

/-! ### FISTA with weights in `(0, 1]` -/

/-- The weights `θ k = 2 / (k + 2)` lie in `(0, 1]`. -/
theorem two_div_add_two_pos_le_one (k : ℕ) : 0 < 2 / ((k : ℝ) + 2) ∧ 2 / ((k : ℝ) + 2) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [k.cast_nonneg (α := ℝ)]

/-- The weights `θ k = 2 / (k + 2)` satisfy the condition
`(1 - θ (k + 1)) γ (k + 1) / θ (k + 1)² ≤ γ k / θ k²` of `fista_rate_of_weights` and
`nesterovSecond_rate` for nonincreasing steps `γ k ≥ 0` ([Tseng2008, (19)][Tseng2008], there for
constant steps). -/
theorem two_div_weights_le {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (hγγ : ∀ k, γ (k + 1) ≤ γ k)
    (k : ℕ) :
    (1 - 2 / (((k + 1 : ℕ) : ℝ) + 2)) * γ (k + 1) / (2 / (((k + 1 : ℕ) : ℝ) + 2)) ^ 2 ≤
      γ k / (2 / ((k : ℝ) + 2)) ^ 2 := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have e1 : (1 - 2 / (((k + 1 : ℕ) : ℝ) + 2)) * γ (k + 1) / (2 / (((k + 1 : ℕ) : ℝ) + 2)) ^ 2 =
      γ (k + 1) * ((k + 1) * (k + 3)) / 4 := by
    push_cast
    field_simp
    ring
  have e2 : γ k / (2 / ((k : ℝ) + 2)) ^ 2 = γ k * (k + 2) ^ 2 / 4 := by
    field_simp
    ring
  rw [e1, e2]
  have h1 : ((k : ℝ) + 1) * (k + 3) ≤ (k + 2) ^ 2 := by nlinarith
  have h2 := mul_le_mul (hγγ k) h1 (by positivity) (hγ k)
  linarith

/-- **Weights in `(0, 1]` as momentum weights**: for `θ ≠ 0` and `t = 1 / θ`, the condition
`(1 - θ') γ' / θ'² ≤ γ / θ²` of [Tseng2008, (15)][Tseng2008] (with variable steps) is the condition
`γ' (t'² - t') ≤ γ t²` of `fista_rate_of_descent`. -/
theorem fista_weights_inv_iff {θ θ' γ γ' : ℝ} (hθ' : θ' ≠ 0) :
    (1 - θ') * γ' / θ' ^ 2 ≤ γ / θ ^ 2 ↔ γ' * (θ'⁻¹ ^ 2 - θ'⁻¹) ≤ γ * θ⁻¹ ^ 2 := by
  have e : (1 - θ') * γ' / θ' ^ 2 = γ' * (θ'⁻¹ ^ 2 - θ'⁻¹) := by field_simp
  rw [e, div_eq_mul_inv, ← inv_pow]

/-- **The momentum of FISTA with weights in `(0, 1]`**: for `t = 1 / θ`, the momentum
`(t k - 1) / t (k + 1)` of `fista_rate_of_descent` is `θ (k + 1) (1 / θ k - 1)`, the momentum of
[Tseng2008, (27)][Tseng2008]. -/
theorem fista_momentum_inv_eq (θ θ' : ℝ) : (θ⁻¹ - 1) / θ'⁻¹ = θ' * (θ⁻¹ - 1) := by
  rw [div_inv_eq_mul, mul_comm]

/-- **FISTA with variable steps under the sufficient decrease condition and weights in `(0, 1]`**
(the rate behind [Tseng2008, Corollary 2 (a)][Tseng2008]: its proof bounds the last iterate by
(26), here with variable steps): for steps `γ k > 0` that satisfy
`f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫ + ‖x (k + 1) - y k‖² / (2 γ k)`, weights
`θ 0 = 1`, `θ k ∈ (0, 1]` with `(1 - θ (k + 1)) γ (k + 1) / θ (k + 1)² ≤ γ k / θ k²`, and the
iteration `y 0 = x 0`, `x (k + 1) = prox_{γ k g} (y k - γ k f' (y k))`,
`y (k + 1) = x (k + 1) + θ (k + 1) (1 / θ k - 1) (x (k + 1) - x k)`,
`F (x (N + 1)) - F x⋆ ≤ θ N² / (2 γ N) ‖x 0 - x⋆‖²` for a minimizer `x⋆` of `F = f + g`. It is
`fista_rate_of_descent` with `t k = 1 / θ k` (`fista_weights_inv_iff`, `fista_momentum_inv_eq`). -/
theorem fista_rate_of_weights_of_descent (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y : ℕ → H} {γ θ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (hθ0 : θ 0 = 1)
    (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hθγ : ∀ k, (1 - θ (k + 1)) * γ (k + 1) / θ (k + 1) ^ 2 ≤ γ k / θ k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + (θ (k + 1) * ((θ k)⁻¹ - 1)) • (x (k + 1) - x k))
    {xs : H} {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ θ N ^ 2 / (2 * γ N) * ‖x 0 - xs‖ ^ 2 := by
  obtain ⟨r, hr, h⟩ := fista_rate_of_descent (t := fun k ↦ (θ k)⁻¹) hf hf' hg hglsc hgp hγ
    (by simp [hθ0]) (fun k ↦ one_le_inv_iff₀.2 (hθ k))
    (fun k ↦ (fista_weights_inv_iff (hθ (k + 1)).1.ne').1 (hθγ k)) hy0 hx hdesc
    (fun k ↦ by rw [hy k, fista_momentum_inv_eq]) hs hmin N
  refine ⟨r, hr, h.trans_eq ?_⟩
  have := (hθ N).1.ne'
  have := (hγ N).ne'
  field_simp

/-- **FISTA with variable steps `γ k ≤ 1 / L` and weights in `(0, 1]`** ([Tseng2008, Algorithm 2,
Corollary 2 (a)][Tseng2008], there with `γ k = 1 / L`, the bound being (26) in the proof;
optlib's `NesterovAccelerationFirst`): for steps `0 < γ k ≤ 1 / L`, weights `θ 0 = 1`,
`θ k ∈ (0, 1]` with `(1 - θ (k + 1)) γ (k + 1) / θ (k + 1)² ≤ γ k / θ k²`, and the iteration
`y 0 = x 0`, `x (k + 1) = prox_{γ k g} (y k - γ k f' (y k))`,
`y (k + 1) = x (k + 1) + θ (k + 1) (1 / θ k - 1) (x (k + 1) - x k)`,
`F (x (N + 1)) - F x⋆ ≤ θ N² / (2 γ N) ‖x 0 - x⋆‖²` for a minimizer `x⋆` of `F = f + g`. For
`γ k = 1 / L` and `θ k = 2 / (k + 2)` it is `fista_rate_of_linear_two`:
`2 L ‖x 0 - x⋆‖² / (N + 2)²`. -/
theorem fista_rate_of_weights (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y : ℕ → H} {γ θ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (hγL : ∀ k, γ k * L ≤ 1) (hθ0 : θ 0 = 1) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hθγ : ∀ k, (1 - θ (k + 1)) * γ (k + 1) / θ (k + 1) ^ 2 ≤ γ k / θ k ^ 2) (hy0 : y 0 = x 0)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hy : ∀ k, y (k + 1) = x (k + 1) + (θ (k + 1) * ((θ k)⁻¹ - 1)) • (x (k + 1) - x k))
    {xs : H} {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ θ N ^ 2 / (2 * γ N) * ‖x 0 - xs‖ ^ 2 :=
  fista_rate_of_weights_of_descent hf hf' hg hglsc hgp hγ hθ0 hθ hθγ hy0 hx
    (fun k ↦ descent_lemma_of_mul_le_one hf' hL (hγ k) (hγL k) _ _) hy hs hmin N

/-! ### Nesterov's second method -/

/-- **One step of Nesterov's second method** (the Auslender–Teboulle form,
[Tseng2008, (24)][Tseng2008], there with `γ = 1 / L`; for any comparison point `w` with `g w = s`
finite): for `θ ∈ (0, 1]`, a step `γ > 0`, `y = (1 - θ) x + θ z`,
`z⁺ = prox_{(γ / θ) g} (z - (γ / θ) f' y)` and `x⁺ = (1 - θ) x + θ z⁺` with the sufficient
decrease condition `f x⁺ ≤ f y + ⟪f' y, x⁺ - y⟫ + ‖x⁺ - y‖² / (2 γ)` (true for `γ ≤ 1 / L`) and
`g x = r` finite, `g x⁺ = r'` is finite and
`2 γ (F x⁺ - F w) + θ² ‖z⁺ - w‖² ≤ 2 γ (1 - θ) (F x - F w) + θ² ‖z - w‖²` for `F = f + g`.
Tseng needs `f` smooth only on `dom g` for Algorithm 1; here `f` is differentiable on all of
`H`. -/
theorem nesterovSecond_step_le (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {θ γ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hγ : 0 < γ) {x z y z' x' : H} (hy : y = (1 - θ) • x + θ • z)
    (hz' : z' = prox (fun w ↦ ((γ / θ : ℝ) : EReal) * g w) (z - (γ / θ) • f' y))
    (hx' : x' = (1 - θ) • x + θ • z')
    (hdesc : f x' ≤ f y + ⟪f' y, x' - y⟫_ℝ + ‖x' - y‖ ^ 2 / (2 * γ)) {r : ℝ} (hr : g x = r)
    {w : H} {s : ℝ} (hw : g w = s) :
    ∃ r' : ℝ, g x' = r' ∧
      2 * γ * (f x' + r' - (f w + s)) + θ ^ 2 * ‖z' - w‖ ^ 2 ≤
        2 * γ * (1 - θ) * (f x + r - (f w + s)) + θ ^ 2 * ‖z - w‖ ^ 2 := by
  have hc : 0 < γ / θ := div_pos hγ hθ0
  -- the prox optimality condition: `(z - (γ / θ) f' y - z') / (γ / θ) ∈ ∂g z'`
  have hsub : HasSubgradientAt g ((γ / θ)⁻¹ • (z - (γ / θ) • f' y - z')) z' :=
    (hg.prox_const_mul_eq_iff hglsc hgp hc).1 hz'.symm
  obtain ⟨rz, hrz⟩ := hsub.exists_coe
  have h1 := (hasSubgradientAt_iff_of_eq_coe hrz).1 hsub w
  rw [hw, EReal.coe_le_coe_iff] at h1
  -- `g x' ≤ (1 - θ) g x + θ g z'`
  have hgx := hg.apply_smul_add_smul_le hr.le hrz.le (sub_nonneg.2 hθ1) hθ0.le
    (sub_add_cancel 1 θ)
  rw [← hx'] at hgx
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, g x' = r' :=
    ⟨_, (EReal.coe_toReal (hgx.trans_lt (EReal.coe_lt_top _)).ne (hgp.ne_bot x')).symm⟩
  rw [hr', EReal.coe_le_coe_iff] at hgx
  refine ⟨r', hr', ?_⟩
  -- the gradient inequalities of `f` at `y`
  have hcx := (hasSubgradientAt_coe_iff.1 (hasSubgradientAt_coe_of_hasGradientAt hf (hf' y))) x
  have hcw := (hasSubgradientAt_coe_iff.1 (hasSubgradientAt_coe_of_hasGradientAt hf (hf' y))) w
  -- the vectors
  have ev1 : x' - y = (1 - θ) • (x - y) + θ • (w - y) + θ • (z' - w) := by
    rw [hx', hy]
    module
  have ev2 : x' - y = θ • (z' - z) := by
    rw [hx', hy]
    module
  have ev3 : γ • ((γ / θ)⁻¹ • (z - (γ / θ) • f' y - z')) = θ • (z - z') - γ • f' y := by
    have e1 : γ * (γ / θ)⁻¹ = θ := by field_simp
    have e2 : θ * (γ / θ) = γ := by field_simp
    rw [smul_smul, e1, smul_sub, smul_sub, smul_smul, e2]
    module
  -- the scalar identities
  have i1 : ⟪f' y, x' - y⟫_ℝ = (1 - θ) * ⟪f' y, x - y⟫_ℝ + θ * ⟪f' y, w - y⟫_ℝ +
      θ * ⟪f' y, z' - w⟫_ℝ := by
    rw [ev1, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
  have i2 : ‖x' - y‖ ^ 2 = θ ^ 2 * ‖z' - z‖ ^ 2 := by
    rw [ev2, norm_smul, Real.norm_of_nonneg hθ0.le, mul_pow]
  have i3 : γ * ⟪w - z', (γ / θ)⁻¹ • (z - (γ / θ) • f' y - z')⟫_ℝ =
      -(θ * ⟪z' - w, z - z'⟫_ℝ) + γ * ⟪f' y, z' - w⟫_ℝ := by
    rw [← real_inner_smul_right, ev3, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, ← neg_sub z' w, inner_neg_left, inner_neg_left]
    rw [real_inner_comm (f' y) (z' - w)]
    ring
  have i4 : ‖z - w‖ ^ 2 = ‖z' - z‖ ^ 2 + 2 * ⟪z' - w, z - z'⟫_ℝ + ‖z' - w‖ ^ 2 := by
    rw [show z - w = (z - z') + (z' - w) by abel, norm_add_sq_real, norm_sub_rev z z',
      real_inner_comm]
  have hd' : 2 * γ * f x' ≤ 2 * γ * f y + 2 * γ * ⟪f' y, x' - y⟫_ℝ + ‖x' - y‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hdesc (by positivity : (0 : ℝ) ≤ 2 * γ)
    have e : 2 * γ * (‖x' - y‖ ^ 2 / (2 * γ)) = ‖x' - y‖ ^ 2 := by field_simp
    nlinarith
  have h1' := mul_le_mul_of_nonneg_left h1 hγ.le
  rw [mul_add, i3] at h1'
  have m1 := mul_le_mul_of_nonneg_left hcx
    (by nlinarith : (0 : ℝ) ≤ 2 * γ * (1 - θ))
  have m2 := mul_le_mul_of_nonneg_left hcw (by positivity : (0 : ℝ) ≤ 2 * γ * θ)
  have m3 := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ 2 * θ)
  have m4 := mul_le_mul_of_nonneg_left hgx (by positivity : (0 : ℝ) ≤ 2 * γ)
  rw [real_inner_comm] at m1 m2
  rw [i1, i2] at hd'
  nlinarith

/-- **Rate of Nesterov's second method under the sufficient decrease condition** (the
Auslender–Teboulle form; [Tseng2008, Algorithm 1 with (18), Corollary 1 (a)][Tseng2008], there
with `γ k = 1 / L`, the bound being (26) in the proof of Corollary 1 (a), which itself bounds the
best iterate against `ε`-minimizers): for steps `γ k > 0` with
`f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫ + ‖x (k + 1) - y k‖² / (2 γ k)`, weights
`θ 0 = 1`, `θ k ∈ (0, 1]` with `(1 - θ (k + 1)) γ (k + 1) / θ (k + 1)² ≤ γ k / θ k²`, and the
iteration `y k = (1 - θ k) x k + θ k z k`,
`z (k + 1) = prox_{(γ k / θ k) g} (z k - (γ k / θ k) f' (y k))`,
`x (k + 1) = (1 - θ k) x k + θ k z (k + 1)`,
`F (x (N + 1)) - F x⋆ ≤ θ N² / (2 γ N) ‖z 0 - x⋆‖²` for a minimizer `x⋆` of `F = f + g`. Since
`θ 0 = 1`, `x 0` does not enter (Tseng and optlib take `x 0 = z 0`). Tseng needs `f` smooth only
on `dom g` for Algorithm 1; here `f` is differentiable everywhere, and no Lipschitz constant is
assumed. -/
theorem nesterovSecond_rate_of_descent (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y z : ℕ → H} {γ θ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (hθ0 : θ 0 = 1)
    (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hθγ : ∀ k, (1 - θ (k + 1)) * γ (k + 1) / θ (k + 1) ^ 2 ≤ γ k / θ k ^ 2)
    (hy : ∀ k, y k = (1 - θ k) • x k + θ k • z k)
    (hz : ∀ k, z (k + 1) =
      prox (fun w ↦ ((γ k / θ k : ℝ) : EReal) * g w) (z k - (γ k / θ k) • f' (y k)))
    (hx : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • z (k + 1))
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (y k) + ⟪f' (y k), x (k + 1) - y k⟫_ℝ +
      ‖x (k + 1) - y k‖ ^ 2 / (2 * γ k))
    {xs : H} {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ θ N ^ 2 / (2 * γ N) * ‖z 0 - xs‖ ^ 2 := by
  -- the energy `2 γ k (F (x (k + 1)) - F x⋆) + θ k² ‖z (k + 1) - x⋆‖²` stays below
  -- `θ k² ‖z 0 - x⋆‖²`
  have key : ∀ k, ∃ r : ℝ, g (x (k + 1)) = r ∧
      2 * γ k * (f (x (k + 1)) + r - (f xs + s)) + θ k ^ 2 * ‖z (k + 1) - xs‖ ^ 2 ≤
        θ k ^ 2 * ‖z 0 - xs‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      -- `θ 0 = 1`, so `x 0` does not enter: compare with the step from `x⋆`
      have e1 : y 0 = (1 - θ 0) • xs + θ 0 • z 0 := by rw [hy 0, hθ0]; simp
      have e2 : x 1 = (1 - θ 0) • xs + θ 0 • z 1 := by rw [hx 0, hθ0]; simp
      obtain ⟨r, hr, h⟩ := nesterovSecond_step_le hf hf' hg hglsc hgp (hθ 0).1 (hθ 0).2 (hγ 0)
        e1 (hz 0) e2 (hdesc 0) hs hs
      refine ⟨r, hr, ?_⟩
      rw [hθ0] at h ⊢
      simpa using h
    | succ k ih =>
      obtain ⟨r, hr, hE⟩ := ih
      obtain ⟨r', hr', h⟩ := nesterovSecond_step_le hf hf' hg hglsc hgp (hθ (k + 1)).1
        (hθ (k + 1)).2 (hγ (k + 1)) (hy (k + 1)) (hz (k + 1)) (hx (k + 1)) (hdesc (k + 1)) hr hs
      refine ⟨r', hr', ?_⟩
      have hv : 0 ≤ f (x (k + 1)) + r - (f xs + s) := by
        have h1 := isMinOn_iff.1 hmin (x (k + 1)) (mem_univ _)
        rw [hs, hr, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        linarith
      have hθk := (hθ k).1
      have hθk1 := (hθ (k + 1)).1
      -- `(1 - θ (k + 1)) γ (k + 1) θ k² ≤ γ k θ (k + 1)²`
      have hw : (1 - θ (k + 1)) * γ (k + 1) * θ k ^ 2 ≤ γ k * θ (k + 1) ^ 2 := by
        have := hθγ k
        rwa [div_le_div_iff₀ (by positivity) (by positivity)] at this
      have m1 := mul_le_mul_of_nonneg_left h (sq_nonneg (θ k))
      have m2 := mul_le_mul_of_nonneg_left hE (sq_nonneg (θ (k + 1)))
      have m3 := mul_le_mul_of_nonneg_right hw (by linarith : (0 : ℝ) ≤ 2 * (f (x (k + 1)) + r -
        (f xs + s)))
      have hgoal : θ k ^ 2 * (2 * γ (k + 1) * (f (x (k + 1 + 1)) + r' - (f xs + s)) +
          θ (k + 1) ^ 2 * ‖z (k + 1 + 1) - xs‖ ^ 2) ≤
            θ k ^ 2 * (θ (k + 1) ^ 2 * ‖z 0 - xs‖ ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left hgoal (by positivity)
  obtain ⟨r, hr, h⟩ := key N
  refine ⟨r, hr, ?_⟩
  have hγN := hγ N
  have hθN := (hθ N).1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖z (N + 1) - xs‖, mul_nonneg (sq_nonneg (θ N)) (sq_nonneg ‖z (N + 1) - xs‖)]

/-- **Rate of Nesterov's second method** (the Auslender–Teboulle form; [Tseng2008, Algorithm 1
with (18), Corollary 1 (a)][Tseng2008], there with `γ k = 1 / L`, the bound being (26) in the
proof; optlib's `NesterovAccelerationSecond`): for convex `f` with an `L`-Lipschitz gradient, steps
`0 < γ k ≤ 1 / L`, weights `θ 0 = 1`, `θ k ∈ (0, 1]` with
`(1 - θ (k + 1)) γ (k + 1) / θ (k + 1)² ≤ γ k / θ k²`, and the iteration of
`nesterovSecond_rate_of_descent`, `F (x (N + 1)) - F x⋆ ≤ θ N² / (2 γ N) ‖z 0 - x⋆‖²` for a
minimizer `x⋆` of `F = f + g`. Tseng needs `f` smooth only on `dom g` for Algorithm 1; here `f`
is smooth on all of `H`. -/
theorem nesterovSecond_rate (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g) (hglsc : LowerSemicontinuous g)
    (hgp : IsProper g) {x y z : ℕ → H} {γ θ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (hγL : ∀ k, γ k * L ≤ 1) (hθ0 : θ 0 = 1) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hθγ : ∀ k, (1 - θ (k + 1)) * γ (k + 1) / θ (k + 1) ^ 2 ≤ γ k / θ k ^ 2)
    (hy : ∀ k, y k = (1 - θ k) • x k + θ k • z k)
    (hz : ∀ k, z (k + 1) =
      prox (fun w ↦ ((γ k / θ k : ℝ) : EReal) * g w) (z k - (γ k / θ k) • f' (y k)))
    (hx : ∀ k, x (k + 1) = (1 - θ k) • x k + θ k • z (k + 1))
    {xs : H} {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ θ N ^ 2 / (2 * γ N) * ‖z 0 - xs‖ ^ 2 :=
  nesterovSecond_rate_of_descent hf hf' hg hglsc hgp hγ hθ0 hθ hθγ hy hz hx
    (fun k ↦ descent_lemma_of_mul_le_one hf' hL (hγ k) (hγL k) (y k) (x (k + 1))) hs hmin N

/-- **Nesterov's second method with `θ k = 2 / (k + 2)` and step `1 / L`** ([Tseng2008,
Corollary 1 (a), (19)][Tseng2008], the bound being (26) in the proof; optlib's
`Nesterov_second_fix_stepsize_converge`): `F (x (N + 1)) - F x⋆ ≤ 2 L ‖z 0 - x⋆‖² / (N + 2)²`,
the `O(1 / k²)` rate of FISTA. -/
theorem nesterovSecond_rate_two_div (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y z : ℕ → H}
    (hy : ∀ k, y k = (1 - 2 / ((k : ℝ) + 2)) • x k + (2 / ((k : ℝ) + 2)) • z k)
    (hz : ∀ k, z (k + 1) = prox (fun w ↦ ((L⁻¹ / (2 / ((k : ℝ) + 2)) : ℝ) : EReal) * g w)
      (z k - (L⁻¹ / (2 / ((k : ℝ) + 2))) • f' (y k)))
    (hx : ∀ k, x (k + 1) = (1 - 2 / ((k : ℝ) + 2)) • x k + (2 / ((k : ℝ) + 2)) • z (k + 1))
    {xs : H} {s : ℝ} (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs)
    (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ 2 * L * ‖z 0 - xs‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨r, hr, h⟩ := nesterovSecond_rate (γ := fun _ ↦ L⁻¹) (θ := fun k ↦ 2 / ((k : ℝ) + 2))
    hf hf' hL hg hglsc hgp (fun _ ↦ inv_pos.2 hL0) (fun _ ↦ (inv_mul_cancel₀ hL0.ne').le)
    (by norm_num) two_div_add_two_pos_le_one
    (two_div_weights_le (fun _ ↦ (inv_pos.2 hL0).le) fun _ ↦ le_rfl) hy hz hx hs hmin N
  refine ⟨r, hr, h.trans_eq ?_⟩
  field_simp

/-! ### The three-sequence form -/

omit [CompleteSpace H] in
/-- **The three-sequence form is FISTA** ([Tseng2008, Proposition 2][Tseng2008], whose proof uses
`z k = x (k - 1) + (x k - x (k - 1)) / θ (k - 1)` and `y k = (1 - θ k) x k + θ k z k`; optlib's
`NesterovSmooth`): if `y k = (1 - θ k) x k + θ k z k` and
`z (k + 1) = x k + (x (k + 1) - x k) / θ k`, then
`y (k + 1) = x (k + 1) + θ (k + 1) (1 / θ k - 1) (x (k + 1) - x k)`, the momentum step of
`fista_rate_of_weights`. Nothing is assumed about how `x (k + 1)` is computed from `y k`. -/
theorem threeSequence_eq {x y z : ℕ → H} {θ : ℕ → ℝ}
    (hy : ∀ k, y k = (1 - θ k) • x k + θ k • z k)
    (hz : ∀ k, z (k + 1) = x k + (θ k)⁻¹ • (x (k + 1) - x k)) (k : ℕ) :
    y (k + 1) = x (k + 1) + (θ (k + 1) * ((θ k)⁻¹ - 1)) • (x (k + 1) - x k) := by
  rw [hy (k + 1), hz k]
  module

/-- **Rate of the three-sequence form with variable steps and weights in `(0, 1]`**: for steps
`0 < γ k ≤ 1 / L`, weights `θ 0 = 1`, `θ k ∈ (0, 1]` with
`(1 - θ (k + 1)) γ (k + 1) / θ (k + 1)² ≤ γ k / θ k²`, and `y k = (1 - θ k) x k + θ k z k`,
`x (k + 1) = prox_{γ k g} (y k - γ k f' (y k))`, `z (k + 1) = x k + (x (k + 1) - x k) / θ k`,
`F (x (N + 1)) - F x⋆ ≤ θ N² / (2 γ N) ‖z 0 - x⋆‖²` for a minimizer `x⋆` of `F = f + g`. By
`threeSequence_eq` these are the iterates of `fista_rate_of_weights` from `z 0` (`x 0` does not
enter since `θ 0 = 1`). -/
theorem threeSequence_rate_of_weights (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hg : ConvexFun g) (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y z : ℕ → H}
    {γ θ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (hγL : ∀ k, γ k * L ≤ 1) (hθ0 : θ 0 = 1)
    (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hθγ : ∀ k, (1 - θ (k + 1)) * γ (k + 1) / θ (k + 1) ^ 2 ≤ γ k / θ k ^ 2)
    (hy : ∀ k, y k = (1 - θ k) • x k + θ k • z k)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g (γ k) (y k))
    (hz : ∀ k, z (k + 1) = x k + (θ k)⁻¹ • (x (k + 1) - x k)) {xs : H} {s : ℝ}
    (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ θ N ^ 2 / (2 * γ N) * ‖z 0 - xs‖ ^ 2 := by
  -- FISTA from `x' 0 = y 0 = z 0`
  set x' : ℕ → H := fun k ↦ if k = 0 then z 0 else x k with hx'
  have hy0 : y 0 = x' 0 := by simp [hx', hy 0, hθ0]
  obtain ⟨r, hr, h⟩ := fista_rate_of_weights hf hf' hL hg hglsc hgp (x := x') hγ hγL hθ0 hθ hθγ
    hy0 (fun k ↦ by simp [hx', hx k])
    (fun k ↦ by
      rw [threeSequence_eq hy hz k]
      rcases k with _ | k
      · simp [hx', hθ0]
      · simp only [hx', ↓reduceIte, Nat.succ_ne_zero]) hs hmin N
  refine ⟨r, hr, ?_⟩
  simpa [hx'] using h

/-- **Rate of the three-sequence form** with `θ k = 2 / (k + 2)` and step `1 / L` (optlib's
`nesterov_algorithm_smooth`, here with a proximal step): for
`y k = (1 - θ k) x k + θ k z k`, `x (k + 1) = prox_{g / L} (y k - f' (y k) / L)`,
`z (k + 1) = x k + (x (k + 1) - x k) / θ k`,
`F (x (N + 1)) - F x⋆ ≤ 2 L ‖z 0 - x⋆‖² / (N + 2)²` for a minimizer `x⋆` of `F = f + g`. By
`threeSequence_eq` these are FISTA iterates with `t k = (k + 2) / 2`, from `z 0`, the setting of
`fista_rate_of_linear_two`. -/
theorem threeSequence_rate (hf : ConvexOn ℝ univ f) (hf' : ∀ x, HasGradientAt f (f' x) x)
    (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖) (hg : ConvexFun g)
    (hglsc : LowerSemicontinuous g) (hgp : IsProper g) {x y z : ℕ → H}
    (hy : ∀ k, y k = (1 - 2 / ((k : ℝ) + 2)) • x k + (2 / ((k : ℝ) + 2)) • z k)
    (hx : ∀ k, x (k + 1) = proxGradStep f' g L⁻¹ (y k))
    (hz : ∀ k, z (k + 1) = x k + (2 / ((k : ℝ) + 2))⁻¹ • (x (k + 1) - x k)) {xs : H} {s : ℝ}
    (hs : g xs = s) (hmin : IsMinOn (fun w ↦ (f w : EReal) + g w) univ xs) (N : ℕ) :
    ∃ r : ℝ, g (x (N + 1)) = r ∧
      f (x (N + 1)) + r - (f xs + s) ≤ 2 * L * ‖z 0 - xs‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨r, hr, h⟩ := threeSequence_rate_of_weights (γ := fun _ ↦ L⁻¹)
    (θ := fun k ↦ 2 / ((k : ℝ) + 2)) hf hf' hL hg hglsc hgp (fun _ ↦ inv_pos.2 hL0)
    (fun _ ↦ (inv_mul_cancel₀ hL0.ne').le) (by norm_num) two_div_add_two_pos_le_one
    (two_div_weights_le (fun _ ↦ (inv_pos.2 hL0).le) fun _ ↦ le_rfl) hy hx hz hs hmin N
  refine ⟨r, hr, h.trans_eq ?_⟩
  field_simp

/-- **Rate of the three-sequence form of the accelerated gradient method** (`g = 0`; optlib's
`nesterov_algorithm_smooth`): for convex `f` with an `L`-Lipschitz gradient,
`y k = (1 - θ k) x k + θ k z k`, `x (k + 1) = y k - f' (y k) / L`,
`z (k + 1) = x k + (x (k + 1) - x k) / θ k` with `θ k = 2 / (k + 2)`, and a minimizer `x⋆` of `f`,
`f (x (N + 1)) - f x⋆ ≤ 2 L ‖z 0 - x⋆‖² / (N + 2)²`. -/
theorem acceleratedGradient_threeSequence_rate (hf : ConvexOn ℝ univ f)
    (hf' : ∀ x, HasGradientAt f (f' x) x) (hL0 : 0 < L) (hL : ∀ x y, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    {x y z : ℕ → H} (hy : ∀ k, y k = (1 - 2 / ((k : ℝ) + 2)) • x k + (2 / ((k : ℝ) + 2)) • z k)
    (hx : ∀ k, x (k + 1) = y k - L⁻¹ • f' (y k))
    (hz : ∀ k, z (k + 1) = x k + (2 / ((k : ℝ) + 2))⁻¹ • (x (k + 1) - x k)) {xs : H}
    (hmin : IsMinOn f univ xs) (N : ℕ) :
    f (x (N + 1)) - f xs ≤ 2 * L * ‖z 0 - xs‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨r, hr, h⟩ := threeSequence_rate hf hf' hL0 hL convexFun_zero lowerSemicontinuous_const
    ⟨fun _ ↦ EReal.bot_lt_zero, 0, EReal.zero_lt_top⟩ hy
    (fun k ↦ (hx k).trans (proxGradStep_zero f' L⁻¹ (y k)).symm) hz (xs := xs) (s := 0) (by simp)
    (isMinOn_coe_add_zero_iff.2 hmin) N
  have hr0 : r = 0 := by simpa using hr.symm
  rw [hr0] at h
  linarith

end ConvexAnalysis
