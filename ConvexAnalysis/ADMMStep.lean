/-
Copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5
-/
module

public import ConvexAnalysis.ADMM

/-!
# ADMM with a dual step `τ ρ`

The **alternating direction method of multipliers** for `min f x + g z` subject to
`A x + B z = c`, with convex `f : H → EReal`, `g : G → EReal`, bounded linear `A : H →L[ℝ] K`,
`B : G →L[ℝ] K` between real Hilbert spaces, `c : K`, a penalty `ρ > 0` and a dual step `τ ρ`:
* `x (k + 1) ∈ argmin f + (ρ / 2) ‖A · + B z k - c + y k / ρ‖²`,
* `z (k + 1) ∈ argmin g + (ρ / 2) ‖A x (k + 1) + B · - c + y k / ρ‖²`,
* `y (k + 1) = y k + τ ρ (A x (k + 1) + B z (k + 1) - c)`,

with `0 < τ < (1 + √5) / 2`. The subproblems are those of `ConvexAnalysis/ADMM.lean` (where
`τ = 1`): `f u + ⟪y k, A u⟫ + (ρ / 2) ‖A u + B z k - c‖²` differs from the objective above by a
constant. For `τ ≠ 1` ADMM is not the Douglas–Rachford method on the dual, so the proof here is
the direct Lyapunov argument of Fazel, Pong, Sun and Tseng
[FPST, Theorem B.1][FazelPongSunTseng2013], with their proximal terms `S`, `T` and the moduli
`Σ_f`, `Σ_g` set to `0`.

## Main definitions

None: as in `ConvexAnalysis/ADMM.lean`, the iterates enter as hypotheses `IsMinOn … univ`, and a
Kuhn–Tucker point `(x⋆, z⋆, y⋆)` (`-A† y⋆ ∈ ∂f x⋆`, `-B† y⋆ ∈ ∂g z⋆`, `A x⋆ + B z⋆ = c`) as
hypotheses on `ConvexAnalysis.HasSubgradientAt`.

## Main statements

* `ConvexAnalysis.admm_norm_sub_sq_add_le`: the **Lyapunov inequality**
  ([FPST, (B.13)][FazelPongSunTseng2013]) for every `τ > 0`: with `r k = A x k + B z k - c` and
  `d = B z (k + 2) - B z (k + 1)`,
  `‖y (k + 2) - y⋆‖² + τ ρ² ‖B z (k + 2) - B z⋆‖² + τ ρ² ((2 - τ) ‖r (k + 2)‖² + ‖d‖²
  - 2 (1 - τ) ⟪d, r (k + 1)⟫) ≤ ‖y (k + 1) - y⋆‖² + τ ρ² ‖B z (k + 1) - B z⋆‖²`. For
  `0 < τ < (1 + √5) / 2` the last terms on the left dominate a positive multiple of
  `‖r (k + 2)‖² + ‖d‖²` up to a telescoping multiple of `‖r‖²` (the cases (B.8) and (B.9) of
  FPST), so a Lyapunov function decreases.
* `ConvexAnalysis.admm_exists_tendsto_toWeakSpace_of_lt_goldenRatio`: **convergence of ADMM with
  dual step `τ ρ`**: if a Kuhn–Tucker point `(x⋆, z⋆, y⋆)` exists and
  `0 < τ < (1 + √5) / 2`, the multipliers `y k` converge weakly to a Lagrange multiplier `y'` of
  `(x⋆, z⋆)`, the residuals `A x k + B z k - c` and `B z (k + 1) - B z k` tend to `0`, and
  `f (x k) + g (z k)` tends to the optimal value; in norm if `K` is finite-dimensional
  (`ConvexAnalysis.admm_exists_tendsto_of_lt_goldenRatio`). No lower semicontinuity of `f`, `g`
  is needed.
* `ConvexAnalysis.admm_exists_tendsto_of_injective_of_lt_goldenRatio`: **convergence of the primal
  iterates**: if moreover `K` is finite-dimensional, `A` and `B` are injective and `f`, `g` are
  lower semicontinuous, then `(x k, z k, y k)` converges to a Kuhn–Tucker point
  ([FPST, Theorem B.1 (c)][FazelPongSunTseng2013]);
  `ConvexAnalysis.admm_exists_tendsto_of_injective` is the case `τ = 1`.

## Implementation notes

FPST's multiplier is `-y`, their `λ` is `ρ`. Their Theorem B.1 assumes finite dimension, closed
proper convex `f`, `g`, a constraint qualification and positive definite `Σ_f + S + λ A* A`,
`Σ_g + T + λ B* B`; with `S = T = 0` and `Σ_f = Σ_g = 0` the last two are injectivity of `A` and
`B`. Here only the existence of a Kuhn–Tucker point is assumed for the multipliers, the residuals
and the values, in Hilbert spaces and for `EReal`-valued convex `f`, `g`:
* the Lyapunov inequality uses only the monotonicity of `∂f` and `∂g`
  (`ConvexAnalysis.inner_sub_sub_nonneg_of_mem_subdifferential`) at the iterates, given by the
  optimality condition `ConvexAnalysis.ConvexFun.hasSubgradientAt_of_isMinOn_add_norm_sq` of the
  subproblems;
* the multipliers converge weakly by Salzo's form of Opial's lemma
  (`ConvexAnalysis.exists_mem_tendsto_toWeakSpace_of_tendsto_inner`) on the set of Lagrange
  multipliers of the given `(x⋆, z⋆)`: for two of them the Lyapunov functions differ by
  `-2 ⟪y (k + 1), y₁ - y₂⟫` plus a constant, and a weak cluster point `y'` of `y k` satisfies
  `f x⋆ + g z⋆ ≤ f u + g v + ⟪A u + B v - c, y'⟫` for all `u`, `v` (the limit of the subgradient
  inequalities at the iterates, with the values converging to the optimum), so it is a Lagrange
  multiplier; no closedness of the graphs of `∂f`, `∂g` is needed;
* for the primal iterates, `K` finite-dimensional and `A`, `B` injective make `H` and `G`
  finite-dimensional and the iterates bounded; a cluster point `(x', z')` is feasible, and lower
  semicontinuity gives `f x' + g z' ≤ f x⋆ + g z⋆`, so `(x', z', y')` is a Kuhn–Tucker point; its
  Lyapunov function decreases and tends to `0` along the subsequence, hence along the sequence.

Without injectivity the primal iterates need not converge, and `B z k` need not converge to
`B z'` for a Kuhn–Tucker point, even for `τ = 1` (the example in the module docstring of
`ConvexAnalysis/ADMM.lean`). For `τ = 1` the module `ConvexAnalysis/ADMM.lean` proves more through
the Douglas–Rachford method: `A x k` and `c - B z k` converge weakly.

Not formalized: the semi-proximal terms `S`, `T` of FPST (they need the optimality condition of
`f + (1 / 2) ‖· - x k‖²_S + (ρ / 2) ‖A · + w‖²`) and the moduli `Σ_f`, `Σ_g`; the range
`τ ∈ (0, 2)` when one block is absent [FPST, Theorem B.1 (d)][FazelPongSunTseng2013]; the ergodic
`O(1 / N)` rate of [Beck, Theorem 15.4][Beck]. That `τ ≥ (1 + √5) / 2` can fail is not shown here:
a numerical search over scalar quadratic problems (`f = a x² / 2`, `g = b z² / 2`, `A = 1`,
`B = -1`) found no divergence for `τ < 2`. FPST base their proof on ideas of Fortin and Glowinski
for `B = id` (the remarks before their Theorem B.1).

optlib (`Optlib/Algorithm/ADMM`) proves the convergence of `(x k, z k, y k)` to a Kuhn–Tucker
point for `0 < τ < (1 + √5) / 2` in finite dimension, for real-valued convex lower semicontinuous
`f`, `g` with unique solutions of the subproblems and injective `A`, `B`; this is covered by
`ConvexAnalysis.admm_exists_tendsto_of_injective_of_lt_goldenRatio`. The proof here follows FPST;
no proof was adapted from optlib. Mathlib has no ADMM, and no open Mathlib pull request proposes
one (searched for ADMM, alternating direction, method of multipliers, augmented Lagrangian).

## References

* [M. Fazel, T. K. Pong, D. Sun, P. Tseng, *Hankel matrix rank minimization with applications to
  system identification and realization*][FazelPongSunTseng2013], SIAM J. Matrix Anal. Appl. 34
  (2013), 946–977, Appendix B (numbers of the authors' public version).
* [A. Beck, *First-Order Methods in Optimization*][Beck], SIAM, 2017, Chapter 15.

## Tags

alternating direction method of multipliers, ADMM, dual step size, golden ratio, Lyapunov
function, Lagrange multiplier, Kuhn–Tucker point, convergence of the primal iterates
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped InnerProductSpace InnerProduct

namespace ConvexAnalysis

variable {H G K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : G → EReal}

section Constants

/-- `τ ^ 2 < τ + 1` for `0 < τ < (1 + √5) / 2`. -/
private theorem sq_lt_add_one_of_lt {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < (1 + √5) / 2) :
    τ ^ 2 < τ + 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  nlinarith [mul_pos (sub_pos.2 hτ') (show 0 < τ - (1 - √5) / 2 by nlinarith)]

/-- The constants of the Lyapunov function of [FPST, Theorem B.1][FazelPongSunTseng2013]: for
`0 < τ` with `τ ^ 2 < τ + 1` there are `a ≥ 0` and `α > 0` such that
`a R' + α (R' + D) ≤ (2 - τ) R' + D - 2 (1 - τ) P + a R` whenever `D - 2 P + R ≥ 0` and
`τ ^ 2 D + 2 τ P + R ≥ 0` (the cases `τ ≤ 1` and `τ > 1` of the reference, with
`P = ⟪d, r⟫`, `D = ‖d‖ ^ 2`, `R = ‖r‖ ^ 2`). -/
private theorem admm_lyapunov_constants {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ^ 2 < τ + 1) :
    ∃ a α : ℝ, 0 ≤ a ∧ 0 < α ∧ ∀ P D R R' : ℝ, 0 ≤ R' → 0 ≤ D → 0 ≤ D - 2 * P + R →
      0 ≤ τ ^ 2 * D + 2 * τ * P + R →
      a * R' + α * (R' + D) ≤ (2 - τ) * R' + D - 2 * (1 - τ) * P + a * R := by
  rcases le_or_gt τ 1 with h1 | h1
  · refine ⟨1 - τ, τ, by linarith, hτ, fun P D R R' hR' hD h _ ↦ ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h]
  · refine ⟨(τ - 1) / τ, (1 + τ - τ ^ 2) / τ, div_nonneg (by linarith) hτ.le,
      div_pos (by linarith) hτ, fun P D R R' hR' hD _ h ↦ ?_⟩
    have key : 0 ≤ (τ - 1) * ((τ + 1) * D + 2 * τ * P + R) :=
      mul_nonneg (by linarith) (by nlinarith)
    have e : (2 - τ) * R' + D - 2 * (1 - τ) * P + (τ - 1) / τ * R -
        ((τ - 1) / τ * R' + (1 + τ - τ ^ 2) / τ * (R' + D)) =
        τ⁻¹ * ((τ - 1) * ((τ + 1) * D + 2 * τ * P + R)) := by
      field_simp
      ring
    nlinarith [mul_nonneg (inv_nonneg.2 hτ.le) key]

end Constants

section Lyapunov

/-- The algebra of the Lyapunov inequality of [FPST, Theorem B.1][FazelPongSunTseng2013]: with
`e = y (k + 1) - y⋆`, `r = A x (k + 1) + B z (k + 1) - c`, `r'` the next residual,
`d = B z (k + 2) - B z (k + 1)` and `b = B z (k + 2) - B z⋆`, the three monotonicity inequalities
give the Lyapunov inequality. -/
private theorem admm_lyapunov_aux {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) (e r r' d b : K)
    (i1 : 0 ≤ ⟪r' - b, -(e + ρ • (r' - d))⟫_ℝ) (i2 : 0 ≤ ⟪b, -(e + ρ • r')⟫_ℝ)
    (i3 : 0 ≤ ⟪d, ((1 - τ) * ρ) • r - ρ • r'⟫_ℝ) :
    ‖e + (τ * ρ) • r'‖ ^ 2 + τ * ρ ^ 2 * ‖b‖ ^ 2 +
      τ * ρ ^ 2 * ((2 - τ) * ‖r'‖ ^ 2 + ‖d‖ ^ 2 - 2 * (1 - τ) * ⟪d, r⟫_ℝ) ≤
    ‖e‖ ^ 2 + τ * ρ ^ 2 * ‖b - d‖ ^ 2 := by
  have h0 : 0 ≤ 2 * τ * ρ := by positivity
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right] at i1 i2 i3 ⊢
  rw [real_inner_comm d r', real_inner_comm e r'] at i1
  rw [real_inner_comm e r', real_inner_comm b d]
  nlinarith [mul_nonneg h0 i1, mul_nonneg h0 i2, mul_nonneg h0 i3]

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace K] {x : ℕ → H} {z : ℕ → G}
  {y : ℕ → K} {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c : K} {ρ τ : ℝ}

omit [CompleteSpace G] in
/-- The optimality condition of the `x`-step, written with `y k`:
`-A† (y k + ρ (A x (k + 1) + B z k - c)) ∈ ∂f (x (k + 1))`. -/
private theorem admm_hasSubgradientAt_fst' (hf : ConvexFun f) (hfp : IsProper f) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1))) (k : ℕ) :
    HasSubgradientAt f (-((A†) (y k + ρ • (A (x (k + 1)) + B (z k) - c)))) (x (k + 1)) := by
  have h := hf.hasSubgradientAt_of_isMinOn_add_norm_sq hfp A (w := B (z k) - c + ρ⁻¹ • y k)
    (by simpa only [add_sub_assoc, add_assoc] using hx k)
  have e : y k + ρ • (A (x (k + 1)) + B (z k) - c) =
      ρ • (A (x (k + 1)) + (B (z k) - c + ρ⁻¹ • y k)) := by
    rw [smul_add, smul_add, smul_inv_smul₀ hρ.ne']
    module
  rwa [e, map_smul]

omit [CompleteSpace H] in
/-- The optimality condition of the `z`-step, written with `y k`:
`-B† (y k + ρ (A x (k + 1) + B z (k + 1) - c)) ∈ ∂g (z (k + 1))`. -/
private theorem admm_hasSubgradientAt_snd' (hg : ConvexFun g) (hgp : IsProper g) (hρ : 0 < ρ)
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (k : ℕ) :
    HasSubgradientAt g (-((B†) (y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)))) (z (k + 1)) := by
  have e' : ∀ v, A (x (k + 1)) + B v - c + ρ⁻¹ • y k =
      B v + (A (x (k + 1)) - c + ρ⁻¹ • y k) := fun v ↦ by abel
  have h := hg.hasSubgradientAt_of_isMinOn_add_norm_sq hgp B (w := A (x (k + 1)) - c + ρ⁻¹ • y k)
    (by simpa only [e'] using hz k)
  have e : y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) =
      ρ • (B (z (k + 1)) + (A (x (k + 1)) - c + ρ⁻¹ • y k)) := by
    rw [smul_add, smul_add, smul_inv_smul₀ hρ.ne']
    module
  rwa [e, map_smul]

/-- **The Lyapunov inequality of ADMM with dual step `τ ρ`** ([FPST, Theorem B.1, (B.13)]
[FazelPongSunTseng2013] with `S = T = 0` and `Σ_f = Σ_g = 0`): for iterates
`x (k + 1) ∈ argmin f + (ρ / 2) ‖A · + B z k - c + y k / ρ‖²`,
`z (k + 1) ∈ argmin g + (ρ / 2) ‖A x (k + 1) + B · - c + y k / ρ‖²`,
`y (k + 1) = y k + τ ρ (A x (k + 1) + B z (k + 1) - c)` and a Kuhn–Tucker point `(x⋆, z⋆, y⋆)`,
with the residuals `r k = A x k + B z k - c` and `d = B z (k + 2) - B z (k + 1)`,
`‖y (k + 2) - y⋆‖² + τ ρ² ‖B z (k + 2) - B z⋆‖² + τ ρ² ((2 - τ) ‖r (k + 2)‖² + ‖d‖² -
2 (1 - τ) ⟪d, r (k + 1)⟫) ≤ ‖y (k + 1) - y⋆‖² + τ ρ² ‖B z (k + 1) - B z⋆‖²`, for every `τ > 0`.
It combines the monotonicity of `∂f` and `∂g` at the iterates and at the Kuhn–Tucker point with
the monotonicity of `∂g` between two consecutive `z`-iterates. FPST's multiplier is `-y`. -/
theorem admm_norm_sub_sq_add_le (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + (τ * ρ) • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) (k : ℕ) :
    ‖y (k + 2) - ys‖ ^ 2 + τ * ρ ^ 2 * ‖B (z (k + 2)) - B zs‖ ^ 2 +
        τ * ρ ^ 2 * ((2 - τ) * ‖A (x (k + 2)) + B (z (k + 2)) - c‖ ^ 2 +
          ‖B (z (k + 2)) - B (z (k + 1))‖ ^ 2 - 2 * (1 - τ) *
            ⟪B (z (k + 2)) - B (z (k + 1)), A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ) ≤
      ‖y (k + 1) - ys‖ ^ 2 + τ * ρ ^ 2 * ‖B (z (k + 1)) - B zs‖ ^ 2 := by
  have sfx : HasSubgradientAt f (-((A†) (y (k + 1) + ρ • (A (x (k + 2)) + B (z (k + 1)) - c))))
      (x (k + 2)) := admm_hasSubgradientAt_fst' hf hxs.isProper hρ hx (k + 1)
  have sgz : HasSubgradientAt g (-((B†) (y (k + 1) + ρ • (A (x (k + 2)) + B (z (k + 2)) - c))))
      (z (k + 2)) := admm_hasSubgradientAt_snd' hg hzs.isProper hρ hz (k + 1)
  have sgz' := admm_hasSubgradientAt_snd' hg hzs.isProper hρ hz k
  have i1 := inner_sub_sub_nonneg_of_mem_subdifferential sfx hxs
  have i2 := inner_sub_sub_nonneg_of_mem_subdifferential sgz hzs
  have i3 := inner_sub_sub_nonneg_of_mem_subdifferential sgz sgz'
  rw [neg_sub_neg, ← map_sub, ContinuousLinearMap.adjoint_inner_right] at i1 i2 i3
  have e1 : A (x (k + 2) - xs) = (A (x (k + 2)) + B (z (k + 2)) - c) - (B (z (k + 2)) - B zs) := by
    rw [map_sub, ← hcs]
    abel
  have e2 : ys - (y (k + 1) + ρ • (A (x (k + 2)) + B (z (k + 1)) - c)) =
      -((y (k + 1) - ys) + ρ • ((A (x (k + 2)) + B (z (k + 2)) - c) -
        (B (z (k + 2)) - B (z (k + 1))))) := by
    module
  have e3 : ys - (y (k + 1) + ρ • (A (x (k + 2)) + B (z (k + 2)) - c)) =
      -((y (k + 1) - ys) + ρ • (A (x (k + 2)) + B (z (k + 2)) - c)) := by
    module
  have e4 : y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c) -
      (y (k + 1) + ρ • (A (x (k + 2)) + B (z (k + 2)) - c)) =
      ((1 - τ) * ρ) • (A (x (k + 1)) + B (z (k + 1)) - c) -
        ρ • (A (x (k + 2)) + B (z (k + 2)) - c) := by
    rw [hy k]
    module
  rw [e1, e2] at i1
  rw [map_sub, e3] at i2
  rw [map_sub, e4] at i3
  have h := admm_lyapunov_aux hρ hτ (y (k + 1) - ys) (A (x (k + 1)) + B (z (k + 1)) - c)
    (A (x (k + 2)) + B (z (k + 2)) - c) (B (z (k + 2)) - B (z (k + 1))) (B (z (k + 2)) - B zs)
    i1 i2 i3
  have e5 : y (k + 2) - ys = y (k + 1) - ys + (τ * ρ) • (A (x (k + 2)) + B (z (k + 2)) - c) := by
    rw [hy (k + 1)]
    abel
  have e6 : B (z (k + 1)) - B zs = B (z (k + 2)) - B zs - (B (z (k + 2)) - B (z (k + 1))) := by
    abel
  rwa [e5, e6]

/-- The Lyapunov function of [FPST, Theorem B.1][FazelPongSunTseng2013] (FPST's `ψ` plus the
multiple of `‖r‖²` of (B.8), (B.9), scaled by `τ ρ`), at the iterates `k + 1`. -/
private noncomputable def admmLyapunov (A : H →L[ℝ] K) (B : G →L[ℝ] K) (c : K) (ρ τ a : ℝ)
    (x : ℕ → H) (z : ℕ → G) (y : ℕ → K) (zs : G) (ys : K) (k : ℕ) : ℝ :=
  ‖y (k + 1) - ys‖ ^ 2 + τ * ρ ^ 2 * ‖B (z (k + 1)) - B zs‖ ^ 2 +
    τ * ρ ^ 2 * a * ‖A (x (k + 1)) + B (z (k + 1)) - c‖ ^ 2

/-- Sufficient decrease of the Lyapunov function, with the constants `a`, `α` of
`ConvexAnalysis.admm_lyapunov_constants`. -/
private theorem admm_lyapunov_descent (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ)
    (hτ : 0 < τ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + (τ * ρ) • (A (x (k + 1)) + B (z (k + 1)) - c)) {a α : ℝ}
    (hcα : ∀ P D R R' : ℝ, 0 ≤ R' → 0 ≤ D → 0 ≤ D - 2 * P + R →
      0 ≤ τ ^ 2 * D + 2 * τ * P + R →
      a * R' + α * (R' + D) ≤ (2 - τ) * R' + D - 2 * (1 - τ) * P + a * R)
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) (k : ℕ) :
    admmLyapunov A B c ρ τ a x z y zs ys (k + 1) + τ * ρ ^ 2 * α *
        (‖A (x (k + 2)) + B (z (k + 2)) - c‖ ^ 2 + ‖B (z (k + 2)) - B (z (k + 1))‖ ^ 2) ≤
      admmLyapunov A B c ρ τ a x z y zs ys k := by
  have h := admm_norm_sub_sq_add_le hf hg hρ hτ hx hz hy hxs hzs hcs k
  set r := A (x (k + 1)) + B (z (k + 1)) - c
  set r' := A (x (k + 2)) + B (z (k + 2)) - c
  set d := B (z (k + 2)) - B (z (k + 1))
  have h1 : 0 ≤ ‖d‖ ^ 2 - 2 * ⟪d, r⟫_ℝ + ‖r‖ ^ 2 := by
    rw [← norm_sub_sq_real]
    positivity
  have h2 : 0 ≤ τ ^ 2 * ‖d‖ ^ 2 + 2 * τ * ⟪d, r⟫_ℝ + ‖r‖ ^ 2 := by
    have := sq_nonneg ‖τ • d + r‖
    rwa [norm_add_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs,
      ← mul_assoc] at this
  have hc := hcα ⟪d, r⟫_ℝ (‖d‖ ^ 2) (‖r‖ ^ 2) (‖r'‖ ^ 2) (sq_nonneg _) (sq_nonneg _) h1 h2
  have hτρ : 0 ≤ τ * ρ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hc hτρ
  simp only [admmLyapunov]
  rw [show k + 1 + 1 = k + 2 from rfl]
  nlinarith

/-- The consequences of the Lyapunov inequality: the Lyapunov function is antitone and
nonnegative, the residuals `A x k + B z k - c` and `B z (k + 1) - B z k` tend to `0`, and
`y (k + 1)`, `B z (k + 1)` stay in balls around `y⋆`, `B z⋆`. -/
private theorem admm_lyapunov_consequences (hf : ConvexFun f) (hg : ConvexFun g) (hρ : 0 < ρ)
    (hτ : 0 < τ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + (τ * ρ) • (A (x (k + 1)) + B (z (k + 1)) - c)) {a α : ℝ}
    (ha : 0 ≤ a) (hα : 0 < α)
    (hcα : ∀ P D R R' : ℝ, 0 ≤ R' → 0 ≤ D → 0 ≤ D - 2 * P + R →
      0 ≤ τ ^ 2 * D + 2 * τ * P + R →
      a * R' + α * (R' + D) ≤ (2 - τ) * R' + D - 2 * (1 - τ) * P + a * R)
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    Antitone (admmLyapunov A B c ρ τ a x z y zs ys) ∧
      (∀ k, 0 ≤ admmLyapunov A B c ρ τ a x z y zs ys k) ∧
      Tendsto (fun k ↦ A (x k) + B (z k) - c) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ B (z (k + 1)) - B (z k)) atTop (𝓝 0) ∧
      (∀ k, ‖y (k + 1) - ys‖ ^ 2 ≤ admmLyapunov A B c ρ τ a x z y zs ys 0) ∧
      (∀ k, τ * ρ ^ 2 * ‖B (z (k + 1)) - B zs‖ ^ 2 ≤ admmLyapunov A B c ρ τ a x z y zs ys 0) := by
  set V := admmLyapunov A B c ρ τ a x z y zs ys
  have hdesc := admm_lyapunov_descent hf hg hρ hτ hx hz hy hcα hxs hzs hcs
  have hτρ : 0 < τ * ρ ^ 2 := by positivity
  have hV0 : ∀ k, 0 ≤ V k := fun k ↦ by
    simp only [V, admmLyapunov]
    positivity
  have hanti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have := hdesc k
    have : 0 ≤ τ * ρ ^ 2 * α * (‖A (x (k + 2)) + B (z (k + 2)) - c‖ ^ 2 +
        ‖B (z (k + 2)) - B (z (k + 1))‖ ^ 2) := by positivity
    linarith
  have hsum : Summable fun k ↦ ‖A (x (k + 2)) + B (z (k + 2)) - c‖ ^ 2 +
      ‖B (z (k + 2)) - B (z (k + 1))‖ ^ 2 :=
    summable_of_mul_le_sub (mul_pos hτρ hα) (fun _ ↦ by positivity) hV0 fun k ↦ by
      linarith [hdesc k]
  have hlim := hsum.tendsto_atTop_zero
  have hr2 : Tendsto (fun k ↦ A (x (k + 2)) + B (z (k + 2)) - c) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_norm_sq (squeeze_zero (fun _ ↦ by positivity)
      (fun k ↦ le_add_of_nonneg_right (sq_nonneg _)) hlim)
  have hd2 : Tendsto (fun k ↦ B (z (k + 2)) - B (z (k + 1))) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_norm_sq (squeeze_zero (fun _ ↦ by positivity)
      (fun k ↦ le_add_of_nonneg_left (sq_nonneg _)) hlim)
  refine ⟨hanti, hV0, (tendsto_add_atTop_iff_nat (f := fun k ↦ A (x k) + B (z k) - c) 2).1 hr2,
    (tendsto_add_atTop_iff_nat (f := fun k ↦ B (z (k + 1)) - B (z k)) 1).1 hd2,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · have h1 := hanti (Nat.zero_le k)
    have : 0 ≤ τ * ρ ^ 2 * a * ‖A (x (k + 1)) + B (z (k + 1)) - c‖ ^ 2 := by positivity
    have : 0 ≤ τ * ρ ^ 2 * ‖B (z (k + 1)) - B zs‖ ^ 2 := by positivity
    simp only [V, admmLyapunov] at h1 ⊢
    linarith
  · have h1 := hanti (Nat.zero_le k)
    have : 0 ≤ τ * ρ ^ 2 * a * ‖A (x (k + 1)) + B (z (k + 1)) - c‖ ^ 2 := by positivity
    have : 0 ≤ ‖y (k + 1) - ys‖ ^ 2 := by positivity
    simp only [V, admmLyapunov] at h1 ⊢
    linarith

end Lyapunov

section Lagrangian

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace K] {A : H →L[ℝ] K} {B : G →L[ℝ] K}
  {c : K}

/-- The subgradient inequalities of `f` at `x₀` and of `g` at `z₀`, added:
`f x₀ + g z₀ - ⟪A u - A x₀, p⟫ - ⟪B v - B z₀, q⟫ ≤ f u + g v` for `-A† p ∈ ∂f x₀`,
`-B† q ∈ ∂g z₀`. -/
private theorem add_le_add_of_hasSubgradientAt {x₀ : H} {z₀ : G} {p q : K}
    (hp : HasSubgradientAt f (-((A†) p)) x₀) (hq : HasSubgradientAt g (-((B†) q)) z₀)
    (u : H) (v : G) :
    f x₀ + g z₀ + ((-⟪A u - A x₀, p⟫_ℝ - ⟪B v - B z₀, q⟫_ℝ : ℝ) : EReal) ≤ f u + g v := by
  obtain ⟨s, hs⟩ := hp.exists_coe
  obtain ⟨t, ht⟩ := hq.exists_coe
  have h1 := (hasSubgradientAt_iff_of_eq_coe hs).1 hp u
  have h2 := (hasSubgradientAt_iff_of_eq_coe ht).1 hq v
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub] at h1
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub] at h2
  rw [hs, ht]
  calc ((s : ℝ) : EReal) + t + ((-⟪A u - A x₀, p⟫_ℝ - ⟪B v - B z₀, q⟫_ℝ : ℝ) : EReal) =
      ((s + -⟪A u - A x₀, p⟫_ℝ : ℝ) : EReal) + ((t + -⟪B v - B z₀, q⟫_ℝ : ℝ) : EReal) := by
        norm_cast
        ring_nf
    _ ≤ f u + g v := add_le_add h1 h2

/-- **The Lagrangian bound of a Kuhn–Tucker point**: if `-A† y⋆ ∈ ∂f x⋆`, `-B† y⋆ ∈ ∂g z⋆` and
`A x⋆ + B z⋆ = c`, then `f x⋆ + g z⋆ - ⟪A u + B v - c, y⋆⟫ ≤ f u + g v` for all `u`, `v`. -/
private theorem add_le_lagrangian_of_kkt {xs : H} {zs : G} {ys : K}
    (hxs : HasSubgradientAt f (-((A†) ys)) xs) (hzs : HasSubgradientAt g (-((B†) ys)) zs)
    (hcs : A xs + B zs = c) (u : H) (v : G) :
    f xs + g zs + ((-⟪A u + B v - c, ys⟫_ℝ : ℝ) : EReal) ≤ f u + g v := by
  have h := add_le_add_of_hasSubgradientAt hxs hzs u v
  have e : -⟪A u - A xs, ys⟫_ℝ - ⟪B v - B zs, ys⟫_ℝ = -⟪A u + B v - c, ys⟫_ℝ := by
    have e' : A u + B v - c = (A u - A xs) + (B v - B zs) := by
      rw [← hcs]
      abel
    rw [e', inner_add_left]
    ring
  rwa [e] at h

/-- **A minimizer of the Lagrangian is a Kuhn–Tucker point**: if `(x₀, z₀)` is feasible, `f x₀`,
`g z₀` are finite and `f x₀ + g z₀ - ⟪A u + B v - c, y'⟫ ≤ f u + g v` for all `u`, `v`, then
`-A† y' ∈ ∂f x₀` and `-B† y' ∈ ∂g z₀`. -/
private theorem hasSubgradientAt_of_le_lagrangian (hfp : IsProper f) (hgp : IsProper g)
    {x₀ : H} {z₀ : G} {y' : K} (hfx : f x₀ ≠ ⊤) (hgz : g z₀ ≠ ⊤) (hc : A x₀ + B z₀ = c)
    (hL : ∀ u v, f x₀ + g z₀ + ((-⟪A u + B v - c, y'⟫_ℝ : ℝ) : EReal) ≤ f u + g v) :
    HasSubgradientAt f (-((A†) y')) x₀ ∧ HasSubgradientAt g (-((B†) y')) z₀ := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, f x₀ = s := ⟨_, (EReal.coe_toReal hfx (hfp.ne_bot x₀)).symm⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, g z₀ = t := ⟨_, (EReal.coe_toReal hgz (hgp.ne_bot z₀)).symm⟩
  constructor
  · refine (hasSubgradientAt_iff_of_eq_coe hs).2 fun u ↦ ?_
    rcases eq_or_ne (f u) ⊤ with hu | hu
    · rw [hu]
      exact le_top
    obtain ⟨s', hs'⟩ : ∃ s' : ℝ, f u = s' := ⟨_, (EReal.coe_toReal hu (hfp.ne_bot u)).symm⟩
    have h := hL u z₀
    rw [hs, ht, hs'] at h
    have h' : s + t + -⟪A u + B z₀ - c, y'⟫_ℝ ≤ s' + t := by exact_mod_cast h
    rw [hs', EReal.coe_le_coe_iff, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      map_sub]
    have e : A u + B z₀ - c = A u - A x₀ := by
      rw [← hc]
      abel
    rw [e] at h'
    linarith
  · refine (hasSubgradientAt_iff_of_eq_coe ht).2 fun v ↦ ?_
    rcases eq_or_ne (g v) ⊤ with hv | hv
    · rw [hv]
      exact le_top
    obtain ⟨t', ht'⟩ : ∃ t' : ℝ, g v = t' := ⟨_, (EReal.coe_toReal hv (hgp.ne_bot v)).symm⟩
    have h := hL x₀ v
    rw [hs, ht, ht'] at h
    have h' : s + t + -⟪A x₀ + B v - c, y'⟫_ℝ ≤ s + t' := by exact_mod_cast h
    rw [ht', EReal.coe_le_coe_iff, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      map_sub]
    have e : A x₀ + B v - c = B v - B z₀ := by
      rw [← hc]
      abel
    rw [e] at h'
    linarith

end Lagrangian

section Convergence

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace K] {x : ℕ → H} {z : ℕ → G}
  {y : ℕ → K} {A : H →L[ℝ] K} {B : G →L[ℝ] K} {c : K} {ρ τ : ℝ}

/-- `‖w‖ ≤ 1 + ‖w‖²`. -/
private theorem norm_le_one_add_sq {E : Type*} [SeminormedAddCommGroup E] (w : E) :
    ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by
  nlinarith [sq_nonneg (‖w‖ - 1 / 2)]

/-- **Convergence of ADMM with dual step `τ ρ`** ([FPST, Theorem B.1][FazelPongSunTseng2013] with
`S = T = 0`, for the multipliers, the residuals and the values) for `min f x + g z` subject to
`A x + B z = c`, with convex `f : H → EReal`, `g : G → EReal`, bounded linear `A`, `B` between
real Hilbert spaces, `ρ > 0` and `0 < τ < (1 + √5) / 2`: if the iterates satisfy
`x (k + 1) ∈ argmin f + (ρ / 2) ‖A · + B z k - c + y k / ρ‖²`,
`z (k + 1) ∈ argmin g + (ρ / 2) ‖A x (k + 1) + B · - c + y k / ρ‖²`,
`y (k + 1) = y k + τ ρ (A x (k + 1) + B z (k + 1) - c)`,
and a Kuhn–Tucker point `(x⋆, z⋆, y⋆)` exists, then
* the multipliers `y k` converge weakly to a Lagrange multiplier `y'` of `(x⋆, z⋆)`:
  `-A† y' ∈ ∂f x⋆` and `-B† y' ∈ ∂g z⋆`;
* the residuals `A x k + B z k - c` and `B z (k + 1) - B z k` tend to `0`;
* the objective values `f (x k) + g (z k)` converge to the optimal value `f x⋆ + g z⋆`.
No lower semicontinuity of `f`, `g` and no solvability of the subproblems for other right-hand
sides is assumed; FPST assume finite dimension, closed `f`, `g` and a constraint qualification.
For `τ = 1` this is part of `ConvexAnalysis.admm_exists_tendsto_toWeakSpace`, proved there through
the Douglas–Rachford method. -/
theorem admm_exists_tendsto_toWeakSpace_of_lt_goldenRatio (hf : ConvexFun f) (hg : ConvexFun g)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hτ' : τ < (1 + √5) / 2)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + (τ * ρ) • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ y', HasSubgradientAt f (-((A†) y')) xs ∧ HasSubgradientAt g (-((B†) y')) zs ∧
      Tendsto (fun k ↦ toWeakSpace ℝ K (y k)) atTop (𝓝 (toWeakSpace ℝ K y')) ∧
      Tendsto (fun k ↦ A (x k) + B (z k) - c) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ B (z (k + 1)) - B (z k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x k) + g (z k)) atTop (𝓝 (f xs + g zs)) := by
  obtain ⟨a, α, ha, hα, hcα⟩ := admm_lyapunov_constants hτ (sq_lt_add_one_of_lt hτ hτ')
  have hfp := hxs.isProper
  have hgp := hzs.isProper
  obtain ⟨-, hV, hr, hd, hyb, hzb⟩ :=
    admm_lyapunov_consequences hf hg hρ hτ hx hz hy ha hα hcα hxs hzs hcs
  set V0 := admmLyapunov A B c ρ τ a x z y zs ys 0
  have hV0 : 0 ≤ V0 := hV 0
  have hτρ : 0 < τ * ρ ^ 2 := by positivity
  -- bounds
  set My := ‖y 0‖ + ‖ys‖ + 1 + V0
  have hyM : ∀ k, ‖y k‖ ≤ My := fun k ↦ by
    rcases k with _ | k
    · linarith [norm_nonneg ys]
    · have h1 := norm_sub_norm_le (y (k + 1)) ys
      linarith [norm_le_one_add_sq (y (k + 1) - ys), hyb k, norm_nonneg (y 0)]
  set MB := ‖B zs‖ + 1 + V0 / (τ * ρ ^ 2)
  have hBM : ∀ k, ‖B (z (k + 1))‖ ≤ MB := fun k ↦ by
    have h1 := norm_sub_norm_le (B (z (k + 1))) (B zs)
    have h2 : ‖B (z (k + 1)) - B zs‖ ^ 2 ≤ V0 / (τ * ρ ^ 2) := by
      rw [le_div_iff₀ hτρ]
      linarith [hzb k]
    linarith [norm_le_one_add_sq (B (z (k + 1)) - B zs)]
  obtain ⟨Mr, hMr⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hr)
  have hrM : ∀ k, ‖A (x k) + B (z k) - c‖ ≤ Mr := fun k ↦ hMr _ ⟨k, rfl⟩
  have hr1 : Tendsto (fun k ↦ A (x (k + 1)) + B (z (k + 1)) - c) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun k ↦ A (x k) + B (z k) - c) 1).2 hr
  -- the vectors of the optimality conditions
  set pk : ℕ → K := fun k ↦ y k + ρ • (A (x (k + 1)) + B (z k) - c)
  set qk : ℕ → K := fun k ↦ y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)
  have sfx : ∀ k, HasSubgradientAt f (-((A†) (pk k))) (x (k + 1)) :=
    admm_hasSubgradientAt_fst' hf hfp hρ hx
  have sgz : ∀ k, HasSubgradientAt g (-((B†) (qk k))) (z (k + 1)) :=
    admm_hasSubgradientAt_snd' hg hgp hρ hz
  have hqM : ∀ k, ‖qk k‖ ≤ My + ρ * Mr := fun k ↦ by
    calc ‖qk k‖ ≤ ‖y k‖ + ‖ρ • (A (x (k + 1)) + B (z (k + 1)) - c)‖ := norm_add_le _ _
      _ ≤ My + ρ * Mr := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
        gcongr
        · exact hyM k
        · exact hrM (k + 1)
  have hAM : ∀ u, ∀ k, ‖A u - A (x (k + 1))‖ ≤ ‖A u‖ + (Mr + ‖c‖ + MB) := fun u k ↦ by
    have e : A (x (k + 1)) = (A (x (k + 1)) + B (z (k + 1)) - c) + c - B (z (k + 1)) := by abel
    calc ‖A u - A (x (k + 1))‖ ≤ ‖A u‖ + ‖A (x (k + 1))‖ := norm_sub_le _ _
      _ ≤ ‖A u‖ + (Mr + ‖c‖ + MB) := by
        gcongr
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (hrM (k + 1)) le_rfl)) (hBM k))
  -- the Lagrangian inequality at the iterates
  have hT : ∀ k u v, -⟪A u - A (x (k + 1)), pk k⟫_ℝ - ⟪B v - B (z (k + 1)), qk k⟫_ℝ =
      -⟪qk k, A u + B v - c⟫_ℝ + ⟪qk k, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ +
        ρ * ⟪A u - A (x (k + 1)), B (z (k + 1)) - B (z k)⟫_ℝ := fun k u v ↦ by
    have hpq : pk k = qk k - ρ • (B (z (k + 1)) - B (z k)) := by
      simp only [pk, qk]
      module
    have e : A u + B v - c = (A u - A (x (k + 1))) + (B v - B (z (k + 1))) +
        (A (x (k + 1)) + B (z (k + 1)) - c) := by abel
    have alg : ∀ Q D a' b' r : K,
        -⟪a', Q - ρ • D⟫_ℝ - ⟪b', Q⟫_ℝ = -⟪Q, a' + b' + r⟫_ℝ + ⟪Q, r⟫_ℝ + ρ * ⟪a', D⟫_ℝ := by
      intro Q D a' b' r
      rw [inner_sub_right, real_inner_smul_right, inner_add_right, inner_add_right,
        real_inner_comm Q a', real_inner_comm Q b']
      ring
    rw [hpq, e]
    exact alg _ _ _ _ _
  have hIL : ∀ k u v, f (x (k + 1)) + g (z (k + 1)) +
      ((-⟪qk k, A u + B v - c⟫_ℝ + ⟪qk k, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ +
        ρ * ⟪A u - A (x (k + 1)), B (z (k + 1)) - B (z k)⟫_ℝ : ℝ) : EReal) ≤ f u + g v :=
    fun k u v ↦ by
      rw [← hT]
      exact add_le_add_of_hasSubgradientAt (sfx k) (sgz k) u v
  have hqr : Tendsto (fun k ↦ ⟪qk k, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ) atTop (𝓝 0) :=
    tendsto_inner_zero_of_norm_le hqM hr1
  have hAd : ∀ u, Tendsto (fun k ↦ ⟪A u - A (x (k + 1)), B (z (k + 1)) - B (z k)⟫_ℝ) atTop
      (𝓝 0) := fun u ↦ tendsto_inner_zero_of_norm_le (hAM u) hd
  -- the objective values
  choose a1 ha1 using fun k ↦ (sfx k).exists_coe
  choose b1 hb1 using fun k ↦ (sgz k).exists_coe
  obtain ⟨p, hp⟩ := hxs.exists_coe
  obtain ⟨q, hq⟩ := hzs.exists_coe
  have hlow : ∀ k, p + q + -⟪A (x (k + 1)) + B (z (k + 1)) - c, ys⟫_ℝ ≤ a1 k + b1 k := fun k ↦ by
    have h := add_le_lagrangian_of_kkt hxs hzs hcs (x (k + 1)) (z (k + 1))
    rw [hp, hq, ha1, hb1] at h
    exact_mod_cast h
  have hup : ∀ k, a1 k + b1 k ≤ p + q - (⟪qk k, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ +
      ρ * ⟪A xs - A (x (k + 1)), B (z (k + 1)) - B (z k)⟫_ℝ) := fun k ↦ by
    have h := hIL k xs zs
    rw [hp, hq, ha1, hb1, hcs, sub_self, inner_zero_right, neg_zero, zero_add] at h
    have h' : a1 k + b1 k + (⟪qk k, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ +
        ρ * ⟪A xs - A (x (k + 1)), B (z (k + 1)) - B (z k)⟫_ℝ) ≤ p + q := by exact_mod_cast h
    linarith
  have hab : Tendsto (fun k ↦ a1 k + b1 k) atTop (𝓝 (p + q)) := by
    have hL : Tendsto (fun k ↦ p + q + -⟪A (x (k + 1)) + B (z (k + 1)) - c, ys⟫_ℝ) atTop
        (𝓝 (p + q)) := by
      have h := ((hr1.inner (tendsto_const_nhds (x := ys))).neg).const_add (p + q)
      rwa [inner_zero_left, neg_zero, add_zero] at h
    have hU : Tendsto (fun k ↦ p + q - (⟪qk k, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ +
        ρ * ⟪A xs - A (x (k + 1)), B (z (k + 1)) - B (z k)⟫_ℝ)) atTop (𝓝 (p + q)) := by
      have h := (hqr.add ((hAd xs).const_mul ρ)).const_sub (p + q)
      rwa [mul_zero, add_zero, sub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU hlow hup
  have hval1 : Tendsto (fun k ↦ f (x (k + 1)) + g (z (k + 1))) atTop (𝓝 (f xs + g zs)) := by
    have h := (continuous_coe_real_ereal.tendsto _).comp hab
    rw [hp, hq, ← EReal.coe_add]
    exact h.congr fun k ↦ by simp only [Function.comp_apply, EReal.coe_add, ha1, hb1]
  have hval : Tendsto (fun k ↦ f (x k) + g (z k)) atTop (𝓝 (f xs + g zs)) :=
    (tendsto_add_atTop_iff_nat (f := fun k ↦ f (x k) + g (z k)) 1).1 hval1
  -- Opial's lemma in Salzo's form on the Lagrange multipliers of `(x⋆, z⋆)`
  set C : Set K := {y' | HasSubgradientAt f (-((A†) y')) xs ∧ HasSubgradientAt g (-((B†) y')) zs}
  have hybdd : IsBounded (range y) :=
    isBounded_iff_forall_norm_le.2 ⟨My, by rintro _ ⟨k, rfl⟩; exact hyM k⟩
  have hconv : ∀ y₁ ∈ C, ∀ y₂ ∈ C, ∃ l, Tendsto (fun k ↦ ⟪y k, y₁ - y₂⟫_ℝ) atTop (𝓝 l) := by
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨hanti₁, hV₁, -⟩ :=
      admm_lyapunov_consequences hf hg hρ hτ hx hz hy ha hα hcα hy₁.1 hy₁.2 hcs
    obtain ⟨hanti₂, hV₂, -⟩ :=
      admm_lyapunov_consequences hf hg hρ hτ hx hz hy ha hα hcα hy₂.1 hy₂.2 hcs
    have hL₁ := tendsto_atTop_ciInf hanti₁ ⟨0, by rintro _ ⟨k, rfl⟩; exact hV₁ k⟩
    have hL₂ := tendsto_atTop_ciInf hanti₂ ⟨0, by rintro _ ⟨k, rfl⟩; exact hV₂ k⟩
    have h := ((hL₁.sub hL₂).const_sub (‖y₁‖ ^ 2 - ‖y₂‖ ^ 2)).div_const 2
    refine ⟨_, (tendsto_add_atTop_iff_nat (f := fun k ↦ ⟪y k, y₁ - y₂⟫_ℝ) 1).1
      (h.congr fun k ↦ ?_)⟩
    simp only [admmLyapunov]
    rw [norm_sub_sq_real (y (k + 1)) y₁, norm_sub_sq_real (y (k + 1)) y₂, inner_sub_right]
    ring
  have hclus : ∀ y' (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ K (y (φ k))) atTop (𝓝 (toWeakSpace ℝ K y')) → y' ∈ C := by
    intro y' φ hφ hyw
    have hφt := hφ.tendsto_atTop
    have hqw : Tendsto (fun j ↦ toWeakSpace ℝ K (qk (φ j))) atTop (𝓝 (toWeakSpace ℝ K y')) := by
      refine tendsto_toWeakSpace_of_tendsto_sub hyw ?_
      have h := (hr1.comp hφt).const_smul ρ
      rw [smul_zero] at h
      exact h.congr fun j ↦ by simp only [qk, Function.comp_apply, add_sub_cancel_left]
    have hL : ∀ u v, f xs + g zs + ((-⟪A u + B v - c, y'⟫_ℝ : ℝ) : EReal) ≤ f u + g v := by
      intro u v
      rcases eq_or_ne (f u) ⊤ with hu | hu
      · rw [hu, EReal.top_add_of_ne_bot (hgp.ne_bot v)]
        exact le_top
      rcases eq_or_ne (g v) ⊤ with hv | hv
      · rw [hv, EReal.add_top_of_ne_bot (hfp.ne_bot u)]
        exact le_top
      obtain ⟨s, hs⟩ : ∃ s : ℝ, f u = s := ⟨_, (EReal.coe_toReal hu (hfp.ne_bot u)).symm⟩
      obtain ⟨t, ht⟩ : ∃ t : ℝ, g v = t := ⟨_, (EReal.coe_toReal hv (hgp.ne_bot v)).symm⟩
      have hle : ∀ k, a1 k + b1 k + (-⟪qk k, A u + B v - c⟫_ℝ +
          ⟪qk k, A (x (k + 1)) + B (z (k + 1)) - c⟫_ℝ +
          ρ * ⟪A u - A (x (k + 1)), B (z (k + 1)) - B (z k)⟫_ℝ) ≤ s + t := fun k ↦ by
        have h := hIL k u v
        rw [ha1, hb1, hs, ht] at h
        exact_mod_cast h
      have hlim : Tendsto (fun j ↦ a1 (φ j) + b1 (φ j) + (-⟪qk (φ j), A u + B v - c⟫_ℝ +
          ⟪qk (φ j), A (x (φ j + 1)) + B (z (φ j + 1)) - c⟫_ℝ +
          ρ * ⟪A u - A (x (φ j + 1)), B (z (φ j + 1)) - B (z (φ j))⟫_ℝ)) atTop
          (𝓝 (p + q + (-⟪y', A u + B v - c⟫_ℝ + 0 + ρ * 0))) :=
        (hab.comp hφt).add ((((tendsto_inner_of_tendsto_toWeakSpace hqw _).neg).add
          (hqr.comp hφt)).add (((hAd u).comp hφt).const_mul ρ))
      have h := le_of_tendsto' hlim fun j ↦ hle (φ j)
      rw [hp, hq, hs, ht, real_inner_comm]
      exact_mod_cast (by linarith : p + q + -⟪y', A u + B v - c⟫_ℝ ≤ s + t)
    rw [hp, hq] at hL
    exact hasSubgradientAt_of_le_lagrangian hfp hgp (hp ▸ EReal.coe_ne_top p)
      (hq ▸ EReal.coe_ne_top q) hcs (by rwa [hp, hq])
  obtain ⟨y', hy'C, hyw⟩ := exists_mem_tendsto_toWeakSpace_of_tendsto_inner hybdd hconv hclus
  exact ⟨y', hy'C.1, hy'C.2, hyw, hr, hd, hval⟩

/-- **Convergence of ADMM with dual step `τ ρ`**, `0 < τ < (1 + √5) / 2`, if `K` is
finite-dimensional (from `ConvexAnalysis.admm_exists_tendsto_toWeakSpace_of_lt_goldenRatio`; `H`
and `G` may be infinite-dimensional): the multipliers `y k` converge in norm to a Lagrange
multiplier `y'` of the Kuhn–Tucker pair `(x⋆, z⋆)`, the residuals `A x k + B z k - c` and
`B z (k + 1) - B z k` tend to `0`, and the values converge to the optimal value. -/
theorem admm_exists_tendsto_of_lt_goldenRatio [ProperSpace K] (hf : ConvexFun f)
    (hg : ConvexFun g) (hρ : 0 < ρ) (hτ : 0 < τ) (hτ' : τ < (1 + √5) / 2)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + (τ * ρ) • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ y', HasSubgradientAt f (-((A†) y')) xs ∧ HasSubgradientAt g (-((B†) y')) zs ∧
      Tendsto y atTop (𝓝 y') ∧ Tendsto (fun k ↦ A (x k) + B (z k) - c) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ B (z (k + 1)) - B (z k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x k) + g (z k)) atTop (𝓝 (f xs + g zs)) := by
  obtain ⟨y', h1, h2, h3, h4, h5, h6⟩ :=
    admm_exists_tendsto_toWeakSpace_of_lt_goldenRatio hf hg hρ hτ hτ' hx hz hy hxs hzs hcs
  exact ⟨y', h1, h2, tendsto_of_tendsto_toWeakSpace h3, h4, h5, h6⟩

/-- **Convergence of the primal ADMM iterates** with dual step `τ ρ`,
`0 < τ < (1 + √5) / 2` ([FPST, Theorem B.1 (c)][FazelPongSunTseng2013] with `S = T = 0`): under
the hypotheses of `ConvexAnalysis.admm_exists_tendsto_toWeakSpace_of_lt_goldenRatio`, if moreover
`K` is finite-dimensional, `A` and `B` are injective (FPST's positive definiteness of `λ A* A` and
`λ B* B`; then `H` and `G` are finite-dimensional) and `f`, `g` are lower semicontinuous, then
`(x k, z k, y k)` converges to a Kuhn–Tucker point `(x', z', y')`. This is optlib's
`ADMM_convergence`, there for real-valued `f`, `g` and subproblems with unique solutions. Without
injectivity the primal iterates need not converge (the example in the module docstring of
`ConvexAnalysis/ADMM.lean`). -/
theorem admm_exists_tendsto_of_injective_of_lt_goldenRatio [ProperSpace K] (hf : ConvexFun f)
    (hg : ConvexFun g) (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g)
    (hA : Function.Injective A) (hB : Function.Injective B) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hτ' : τ < (1 + √5) / 2)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + (τ * ρ) • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ x' z' y', HasSubgradientAt f (-((A†) y')) x' ∧ HasSubgradientAt g (-((B†) y')) z' ∧
      A x' + B z' = c ∧ Tendsto x atTop (𝓝 x') ∧ Tendsto z atTop (𝓝 z') ∧
      Tendsto y atTop (𝓝 y') := by
  have : FiniteDimensional ℝ K := FiniteDimensional.of_locallyCompactSpace ℝ
  have : FiniteDimensional ℝ H := FiniteDimensional.of_injective (A : H →ₗ[ℝ] K) hA
  have : FiniteDimensional ℝ G := FiniteDimensional.of_injective (B : G →ₗ[ℝ] K) hB
  obtain ⟨KA, -, hKA⟩ := (A : H →ₗ[ℝ] K).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  obtain ⟨KB, -, hKB⟩ := (B : G →ₗ[ℝ] K).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hB)
  have hAn : ∀ u u', ‖u - u'‖ ≤ KA * ‖A u - A u'‖ := fun u u' ↦ by
    simpa only [dist_eq_norm, ContinuousLinearMap.coe_coe] using hKA.le_mul_dist u u'
  have hBn : ∀ v v', ‖v - v'‖ ≤ KB * ‖B v - B v'‖ := fun v v' ↦ by
    simpa only [dist_eq_norm, ContinuousLinearMap.coe_coe] using hKB.le_mul_dist v v'
  have hfp := hxs.isProper
  have hgp := hzs.isProper
  have hτρ : 0 < τ * ρ ^ 2 := by positivity
  obtain ⟨a, α, ha, hα, hcα⟩ := admm_lyapunov_constants hτ (sq_lt_add_one_of_lt hτ hτ')
  obtain ⟨y', hy'1, hy'2, hyc, hr, -, hval⟩ :=
    admm_exists_tendsto_of_lt_goldenRatio hf hg hρ hτ hτ' hx hz hy hxs hzs hcs
  obtain ⟨-, -, -, -, -, hzb⟩ :=
    admm_lyapunov_consequences hf hg hρ hτ hx hz hy ha hα hcα hxs hzs hcs
  set V0 := admmLyapunov A B c ρ τ a x z y zs ys 0
  have hr1 : Tendsto (fun k ↦ A (x (k + 1)) + B (z (k + 1)) - c) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun k ↦ A (x k) + B (z k) - c) 1).2 hr
  obtain ⟨Mr, hMr⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hr1)
  -- the primal iterates are bounded
  have hBz : ∀ k, ‖B (z (k + 1)) - B zs‖ ≤ 1 + V0 / (τ * ρ ^ 2) := fun k ↦ by
    have h2 : ‖B (z (k + 1)) - B zs‖ ^ 2 ≤ V0 / (τ * ρ ^ 2) := by
      rw [le_div_iff₀ hτρ]
      linarith [hzb k]
    linarith [norm_le_one_add_sq (B (z (k + 1)) - B zs)]
  have hzM : ∀ k, ‖z (k + 1)‖ ≤ ‖zs‖ + KB * (1 + V0 / (τ * ρ ^ 2)) := fun k ↦ by
    have := hBn (z (k + 1)) zs
    have := norm_sub_norm_le (z (k + 1)) zs
    have := mul_le_mul_of_nonneg_left (hBz k) KB.coe_nonneg
    linarith
  have hxM : ∀ k, ‖x (k + 1)‖ ≤ ‖xs‖ + KA * (Mr + (1 + V0 / (τ * ρ ^ 2))) := fun k ↦ by
    have e : A (x (k + 1)) - A xs =
        (A (x (k + 1)) + B (z (k + 1)) - c) - (B (z (k + 1)) - B zs) := by
      rw [← hcs]
      abel
    have h1 : ‖A (x (k + 1)) - A xs‖ ≤ Mr + (1 + V0 / (τ * ρ ^ 2)) := by
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add (hMr _ ⟨k, rfl⟩) (hBz k))
    have := hAn (x (k + 1)) xs
    have := norm_sub_norm_le (x (k + 1)) xs
    have := mul_le_mul_of_nonneg_left h1 KA.coe_nonneg
    linarith
  have hS : IsBounded (range fun k ↦ (x (k + 1), z (k + 1))) := by
    refine isBounded_iff_forall_norm_le.2 ⟨max (‖xs‖ + KA * (Mr + (1 + V0 / (τ * ρ ^ 2))))
      (‖zs‖ + KB * (1 + V0 / (τ * ρ ^ 2))), ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Prod.norm_def]
    exact max_le_max (hxM k) (hzM k)
  -- a cluster point `(x', z')`
  obtain ⟨w, -, φ, hφ, hw⟩ := tendsto_subseq_of_bounded hS fun k ↦ mem_range_self k
  have hφt := hφ.tendsto_atTop
  have hxφ : Tendsto (fun j ↦ x (φ j + 1)) atTop (𝓝 w.1) := (continuous_fst.tendsto w).comp hw
  have hzφ : Tendsto (fun j ↦ z (φ j + 1)) atTop (𝓝 w.2) := (continuous_snd.tendsto w).comp hw
  have hfeas : A w.1 + B w.2 = c := by
    have h1 : Tendsto (fun j ↦ A (x (φ j + 1)) + B (z (φ j + 1)) - c) atTop
        (𝓝 (A w.1 + B w.2 - c)) :=
      (((A.continuous.tendsto _).comp hxφ).add ((B.continuous.tendsto _).comp hzφ)).sub_const c
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 (hr1.comp hφt))
  -- `f x' + g z'` is at most the optimal value
  have hlsc : LowerSemicontinuousAt (fun v : H × G ↦ f v.1 + g v.2) w :=
    LowerSemicontinuousAt.add' ((hflsc w.1).comp continuousAt_fst)
      ((hglsc w.2).comp continuousAt_snd)
      (EReal.continuousAt_add (.inr (hgp.ne_bot _)) (.inl (hfp.ne_bot _)))
  have hvalφ : Tendsto (fun j ↦ f (x (φ j + 1)) + g (z (φ j + 1))) atTop (𝓝 (f xs + g zs)) :=
    ((tendsto_add_atTop_iff_nat (f := fun k ↦ f (x k) + g (z k)) 1).2 hval).comp hφt
  have hle : f w.1 + g w.2 ≤ f xs + g zs := by
    refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    have hev : ∀ᶠ j in atTop, t < f (x (φ j + 1)) + g (z (φ j + 1)) := hw.eventually (hlsc t ht)
    exact ge_of_tendsto hvalφ (hev.mono fun _ h ↦ h.le)
  obtain ⟨p, hp⟩ := hxs.exists_coe
  obtain ⟨q, hq⟩ := hzs.exists_coe
  have hfx : f w.1 ≠ ⊤ := fun h ↦ by
    rw [h, EReal.top_add_of_ne_bot (hgp.ne_bot _), hp, hq, top_le_iff] at hle
    exact (EReal.add_lt_top (EReal.coe_ne_top p) (EReal.coe_ne_top q)).ne hle
  have hgz : g w.2 ≠ ⊤ := fun h ↦ by
    rw [h, EReal.add_top_of_ne_bot (hfp.ne_bot _), hp, hq, top_le_iff] at hle
    exact (EReal.add_lt_top (EReal.coe_ne_top p) (EReal.coe_ne_top q)).ne hle
  -- `(x', z', y')` is a Kuhn–Tucker point
  have hkkt := hasSubgradientAt_of_le_lagrangian hfp hgp hfx hgz hfeas fun u v ↦
    (add_le_add_left hle _).trans (add_le_lagrangian_of_kkt hy'1 hy'2 hcs u v)
  -- the Lyapunov function of `(x', z', y')` tends to `0`
  obtain ⟨hanti, hV, -⟩ :=
    admm_lyapunov_consequences hf hg hρ hτ hx hz hy ha hα hcα hkkt.1 hkkt.2 hfeas
  set V := admmLyapunov A B c ρ τ a x z y w.2 y'
  have hVφ : Tendsto (fun j ↦ V (φ j)) atTop (𝓝 0) := by
    have hy1 : Tendsto (fun k ↦ y (k + 1)) atTop (𝓝 y') :=
      (tendsto_add_atTop_iff_nat (f := y) 1).2 hyc
    have h1 : Tendsto (fun j ↦ ‖y (φ j + 1) - y'‖ ^ 2) atTop (𝓝 0) := by
      simpa using (((hy1.comp hφt).sub_const y').norm.pow 2)
    have h2 : Tendsto (fun j ↦ ‖B (z (φ j + 1)) - B w.2‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((((B.continuous.tendsto _).comp hzφ).sub_const (B w.2)).norm.pow 2)
    have h3 : Tendsto (fun j ↦ ‖A (x (φ j + 1)) + B (z (φ j + 1)) - c‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hr1.comp hφt).norm.pow 2)
    have h := (h1.add (h2.const_mul (τ * ρ ^ 2))).add (h3.const_mul (τ * ρ ^ 2 * a))
    simp only [mul_zero, add_zero] at h
    exact h
  have hV0 : Tendsto V atTop (𝓝 0) := by
    have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact hV k⟩
    rwa [tendsto_nhds_unique (hlim.comp hφt) hVφ] at hlim
  -- hence the iterates converge
  have hBz' : Tendsto (fun k ↦ B (z (k + 1)) - B w.2) atTop (𝓝 0) := by
    refine tendsto_zero_of_tendsto_norm_sq (squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hV0.div_const (τ * ρ ^ 2)).trans (by rw [zero_div])))
    rw [le_div_iff₀ hτρ]
    have : 0 ≤ τ * ρ ^ 2 * a * ‖A (x (k + 1)) + B (z (k + 1)) - c‖ ^ 2 := by positivity
    have : 0 ≤ ‖y (k + 1) - y'‖ ^ 2 := by positivity
    simp only [V, admmLyapunov]
    linarith
  have hz1 : Tendsto (fun k ↦ z (k + 1)) atTop (𝓝 w.2) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ hBn _ _) ?_)
    simpa using hBz'.norm.const_mul (KB : ℝ)
  have hx1 : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 w.1) := by
    have hAx : Tendsto (fun k ↦ A (x (k + 1)) - A w.1) atTop (𝓝 0) := by
      have h := hr1.sub hBz'
      rw [sub_zero] at h
      refine h.congr fun k ↦ ?_
      rw [← hfeas]
      abel
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ hAn _ _) ?_)
    simpa using hAx.norm.const_mul (KA : ℝ)
  exact ⟨w.1, w.2, y', hkkt.1, hkkt.2, hfeas, (tendsto_add_atTop_iff_nat (f := x) 1).1 hx1,
    (tendsto_add_atTop_iff_nat (f := z) 1).1 hz1, hyc⟩

/-- **Convergence of the primal ADMM iterates** for the classical dual step `ρ` (`τ = 1`, the
form of `ConvexAnalysis.admm_exists_tendsto`): if `K` is finite-dimensional, `A` and `B` are
injective, `f`, `g` are convex and lower semicontinuous and a Kuhn–Tucker point exists, then
`(x k, z k, y k)` converges to a Kuhn–Tucker point. The case `τ = 1` of
`ConvexAnalysis.admm_exists_tendsto_of_injective_of_lt_goldenRatio`. -/
theorem admm_exists_tendsto_of_injective [ProperSpace K] (hf : ConvexFun f) (hg : ConvexFun g)
    (hflsc : LowerSemicontinuous f) (hglsc : LowerSemicontinuous g) (hA : Function.Injective A)
    (hB : Function.Injective B) (hρ : 0 < ρ)
    (hx : ∀ k, IsMinOn (fun u ↦ f u +
      ((ρ / 2 * ‖A u + B (z k) - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (x (k + 1)))
    (hz : ∀ k, IsMinOn (fun v ↦ g v +
      ((ρ / 2 * ‖A (x (k + 1)) + B v - c + ρ⁻¹ • y k‖ ^ 2 : ℝ) : EReal)) univ (z (k + 1)))
    (hy : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c))
    {xs : H} {zs : G} {ys : K} (hxs : HasSubgradientAt f (-((A†) ys)) xs)
    (hzs : HasSubgradientAt g (-((B†) ys)) zs) (hcs : A xs + B zs = c) :
    ∃ x' z' y', HasSubgradientAt f (-((A†) y')) x' ∧ HasSubgradientAt g (-((B†) y')) z' ∧
      A x' + B z' = c ∧ Tendsto x atTop (𝓝 x') ∧ Tendsto z atTop (𝓝 z') ∧
      Tendsto y atTop (𝓝 y') :=
  admm_exists_tendsto_of_injective_of_lt_goldenRatio (τ := 1) hf hg hflsc hglsc hA hB hρ one_pos
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]) hx hz
    (fun k ↦ by rw [one_mul]; exact hy k) hxs hzs hcs

end Convergence

end ConvexAnalysis
