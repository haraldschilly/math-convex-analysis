# Package M18-J: inexact Newton methods for optimization (Newton–CG, Steihaug)

Read `research/m18/common-brief.md` first; its rules apply. Sources: [NW, Section 7.1][NW] (book
pp. 165–175: (7.1)–(7.12), Theorems 7.1–7.3, Algorithms 7.1, 7.2); T. Steihaug, *The conjugate gradient method and
trust regions in large scale optimization*, SIAM J. Numer. Anal. 20 (1983) 626–637 (new key `Steihaug1983`, check at
Crossref); [DemboEisenstatSteihaug1982] is in the bibliography. Check every number against the book before citing it.

ReasBook (Apache 2.0, `optpku/ReasBook`, branch `book/sun-yuan-optimization-theory-methods-v4.30.0`, Sun–Yuan
Chapter 6, files `Algorithm_6_1_12`, `Lemma_6_1_13`, `Theorem_6_1_14`, `Theorem_6_1_11`, `Theorem_6_1_11_Path`; all
sorry-free) has the *preconditioned* Steihaug–CG as a 30-field structure on `EuclideanSpace ℝ (Fin n)` with matrices,
the model decrease `q(s_{j+1}) = q(s_j) - ½ (g_jᵀv_j)² / d_jᵀBd_j`, the monotonicity of the weighted norm (Sun–Yuan
Theorem 6.1.14, the analogue of NW Theorem 7.3) and the double dogleg (Dennis–Mei) path. Nothing there on the Cauchy
decrease or on convergence. Its matrix framework does not port; take proof ideas only and say so in the docstring
(if a proof is followed closely, name the source and authors in the file header).

## Existing API (reuse, do not duplicate)
- `NonlinearEquations.lean` with `r = f'`, `J = A` (Hessian): `inexactNewton_tendsto_of_lt_one` (Dembo–Eisenstat–
  Steihaug, every forcing term `η < 1`, Q-linear in `‖J x⋆ ·‖`; this *is* NW (7.4)/Theorem 7.1), `inexactNewton_tendsto`,
  `inexactNewton_isLittleO` (`η k → 0`: superlinear, Theorem 7.2 first part), `inexactNewton_quadratic`,
  `inexactNewton_quadratic_of_lt_one` (`η k = O(‖∇f‖)`: quadratic), `inexactNewton_angle`,
  `inexactNewton_summable_and_tendsto_of_wolfeConditions`; the rate bridges in `ConvergenceRateBridges.lean`.
- `ConjugateGradient.lean`: `IsCGRun A b x r p`, `cgState`, `isCGRun_cgState`, `IsCGRun.inner_r_p`,
  `inner_r_succ_p`, `inner_map_p_p` (conjugacy), `inner_r_r_of_lt`, `span_r_eq_krylovSubspace_and_span_p_eq`,
  `le_add_of_mem_krylovSubspace`, `apply_eq_of_finrank_le` (termination). **These lemmas carry the global hypothesis
  `hA : ∀ z ≠ 0, 0 < ⟪A z, z⟫`** (section `variable … include hA`). Steihaug and Newton–CG run CG on an indefinite
  `B`; the algebra only needs `0 < ⟪B (p i), p i⟫` for `i < k`.
- `TrustRegion.lean`: `quadraticModel`, `cauchyPoint`, `quadraticModel_cauchyPoint_le`, `decrease_of_cauchyPoint`
  (a model value below the Cauchy point gives (4.20)), `IsTrustRegionRun`, `frequently_norm_lt`, `tendsto_gradient`
  (NW Theorem 4.6; hypotheses `hdec`, `hp : ‖p k‖ ≤ γ Δ k`).
- `TrustRegionLocal.lean` (M18-B): `eventually_norm_sub_le_of_norm_apply_add_le`,
  `forall_eventually_norm_sub_le_of_norm_apply_add_le` (residual `‖B p + ∇f‖ ≤ η ‖∇f‖` when `‖p^N‖ ≤ Δ/2` gives
  (4.53)), `IsLocalTrustRegionRun.convergesQLinearly` / `.convergesQSuperlinearly` / `_of_hessian` variants.
- `LineSearch.lean`: `WolfeConditions`, `ArmijoCondition`, `tendsto_gradient_of_wolfeConditions` (angle condition
  `δ ‖f'‖ ‖p‖ ≤ -⟪f', p⟫`); `NewtonLineSearch.lean` for the unit step near a strict minimizer.

## Content, in priority order
1. **Refactor the CG algebra** to the weaker hypothesis. Add versions of `inner_map_p_p`, `inner_r_r_of_lt`,
   `inner_r_p`, the step formula and the model decrease that assume only `∀ i < k, 0 < ⟪B (p i), p i⟫` (state them
   for indices `≤ k`; the old statements become one-line corollaries, keep their names). Prove the model identity
   `q(z (j+1)) = q(z j) - ‖r j‖⁴ / (2 ⟪B p j, p j⟫)` (q = `quadraticModel 0 g B`). Do not change `IsCGRun`.
2. **The Steihaug step.** A predicate `IsSteihaugStep B g Δ ε p` (CG run from `z 0 = 0` on `B z = -g`, i.e. `IsCGRun B
   (-g)`, and an index `j` with the three exits of Algorithm 7.2: (a) `⟪B d j, d j⟫ ≤ 0` and `p = z j + τ d j` with
   `‖p‖ = Δ`, (b) `‖z j + α d j‖ ≥ Δ` and the same boundary point, (c) `‖r (j+1)‖ < ε` and `p = z (j+1)`; plus
   `‖r 0‖ ≥ ε` or `p = 0` for the first test). Results:
   - **[NW, Theorem 7.3][NW]**: `‖z j‖` is strictly increasing along the run, so `‖p‖ ≤ Δ` (the last inequality of the
     book's chain is `≤`, not `<`, on exit (c)). The proof uses only `⟪r i, r l⟫ = 0` and `⟪d i, d l⟫ > 0`, both
     algebraic under item 1.
   - **Cauchy decrease** (NW p. 171): the first iterate `z 1` is the Cauchy point `cauchyPoint g B Δ` (or the boundary
     point on the steepest-descent ray), and the model decreases along the run, so `m(p) ≤ m(p^C)`; then
     `decrease_of_cauchyPoint` gives (4.20) with `c₁ = 1/2`.
   - existence of a Steihaug step in finite dimension (CG terminates by `apply_eq_of_finrank_le`, or exits earlier).
3. **Global convergence of trust-region Newton–CG**: `IsTrustRegionRun` with Steihaug steps satisfies the hypotheses
   of `tendsto_gradient` (`γ = 1`), so `‖∇f (x k)‖ → 0` (NW Theorem 4.6 applied; name it as a corollary).
4. **Local superlinear convergence of trust-region Newton–CG** (NW p. 171: "if `ε_k` is defined by (7.3)… the trust
   region becomes inactive"): near a strict local minimizer with positive definite Hessian, if `‖p^N‖ ≤ Δ/2` then CG
   never meets exits (a)/(b) before (c) (norm monotonicity plus `‖z j‖ ≤ ‖p^N‖`: `z j` minimizes the convex model over
   the Krylov space, and the iterates increase in norm towards `p^N`), so the step satisfies the residual test with
   `ε_k = η_k ‖∇f(x k)‖`. Feed this to `forall_eventually_norm_sub_le_of_norm_apply_add_le` and
   `IsLocalTrustRegionRun.convergesQSuperlinearly` (forcing `η_k → 0`), resp. quadratic for `η_k = O(‖∇f‖)`.
5. **Line-search Newton–CG** (Algorithm 7.1): inner CG from 0 with the negative-curvature exit (`j = 0`: `p = -g`;
   otherwise `p = z j`) and residual exit. Lemmas: `⟪g, p⟫ = -∑_{i<j} α_i ‖r i‖² < 0` (descent); under
   `m ‖z‖² ≤ ⟪B z, z⟫ ≤ M' ‖z‖²` the angle bound `(m / M') ‖g‖ ‖p‖ ≤ -⟪g, p⟫` (from `⟪B z j, z j⟫ = -⟪g, z j⟫` and
   `z j` minimizing the model over a Krylov space that contains `g`). With Wolfe steps, `tendsto_gradient_of_wolfeConditions`
   gives global convergence for uniformly positive definite Hessians.
6. **NW Theorems 7.1 and 7.2** as corollaries of the `inexactNewton_*` theorems with `r = f'`, `J = ∇²f` (one short
   statement each, stated in the optimization vocabulary: `‖∇²f(x_k) p_k + ∇f(x_k)‖ ≤ η_k ‖∇f(x_k)‖`, unit steps).
   Cheap; can come first if the implementer wants an early commit.

Left out (say so in the docstring): preconditioning (7.13) and Sun–Yuan's weighted version, Lanczos/Algorithm 7.3
(trust-region Newton–Lanczos), the claim that the Steihaug step is "at least half as good" as the optimal step
(cited by NW from Yuan, not proved there), the double dogleg (optional extra item if time: Sun–Yuan Theorem 6.1.11,
restated in Hilbert space on top of `doglegPath` with the curve `0 → p^C → η p^N → p^N`, `γ ≤ η ≤ 1`).

Doubts for FINDINGS.md (check, do not over-claim): the proof of NW Theorem 7.3 invokes Theorem 5.2 (stated for
positive definite `A`) for an indefinite `B_k`; the needed orthogonality holds algebraically as long as all
`d_iᵀ B d_i > 0` — a gap in the argument, not in the statement. The strict chain "`… < ‖p_k‖`" fails on the
residual exit (`p_k = z_{j+1}`, equality). Theorem 7.1's proof is a sketch.

## Non-vacuity
`verify/NonVacuity.lean`: a Steihaug step for a concrete indefinite `B` on `EuclideanSpace ℝ (Fin 2)` (exit (a)) and
for a positive definite one (exit (c)); the global theorem of item 3 applied to `f y = y²/2 + y⁴/4` on `ℝ` (or a
2-D strongly convex quadratic plus quartic) with a concrete run.

File: `NewtonCG.lean` (the CG refactor stays in `ConjugateGradient.lean`). Mathlib search terms: conjugate gradient,
Steihaug, trust region, Newton–CG, Krylov. Finish as in the common brief; tick item M18-J in ROADMAP.
