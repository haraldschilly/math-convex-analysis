# Briefs M18-J to M18-N: summary of the research agent (2026-12-15)

Intermediate research notes; not checked by a second reader. Briefs: package-J.md … package-N.md.

## Possible finding (to be verified when N is implemented)
Nesterov 2018, (4.2.45): the constant `C = 6 L₃` does not follow from the book's argument. The proof (p. 284) claims
`√2 (k+3) / (3 √((k+1)(k+2))) ≥ 2/3`, which holds only for `k ≤ 2`; at `k = 3` it reduces to `36 < 40` (checked on
the rendered page). The argument works with `C ≥ 4 (L + M) = 12 L`, and then the constant in (4.2.47) is 14, not 8.
A secondary source quotes 14 for Nesterov's 2008 paper (not seen). ReasBook's Theorem 4.2.3 uses `C = 6L` and leaves
exactly this step as a `sorry`. Open: whether the bound with 8 holds by another proof. Plan: formalize the failing
step, prove the corrected theorem, record a proof gap in FINDINGS.md.

## J – Newton–CG and Steihaug (NW 7.1), `NewtonCG.lean` (+ refactor of `ConjugateGradient.lean`)
- NW Theorem 7.3 (CG iterates grow in norm), Cauchy decrease of the Steihaug step (via `decrease_of_cauchyPoint`),
  global convergence via `tendsto_gradient` (NW 4.6), local superlinear convergence via
  `forall_eventually_norm_sub_le_of_norm_apply_add_le` and `IsLocalTrustRegionRun.convergesQSuperlinearly`;
  line-search Newton–CG (descent, angle bound `m/M'`, `tendsto_gradient_of_wolfeConditions`).
- NW Theorems 7.1, 7.2 are corollaries of the existing `inexactNewton_*` results (`r = f'`, `J = ∇²f`).
- Prerequisite: CG lemmas assume global positive definiteness; need versions with positive curvature only along the
  directions processed so far (old statements as corollaries).
- ReasBook (Sun–Yuan 6.1.11–6.1.14): preconditioned, matrix-based, no convergence results; ideas only.
- Doubts: the proof of Theorem 7.3 cites Theorem 5.2 (positive definite) for an indefinite `B`; its strict chain of
  inequalities fails on the residual exit.

## K – limited-memory BFGS, `LimitedMemoryBFGS.lean`
- `lbfgsInv` as iterated `bfgsInvUpdate`, positive definiteness, two-loop recursion (Algorithm 7.4) equal to it;
  R-linear rate of Liu–Nocedal 1989, Theorem 6.1 (6.5), reusing `trace_bfgsUpdate`, `det_bfgsUpdate`,
  `trace_sub_log_det_bfgsUpdate_le`, `WolfeConditions.mul_inner_sq_div_le`; scaling (7.20), memoryless BFGS.
- Compact representation (Theorem 7.4) low priority (middle matrix nonsingular, as NW claim — checked).
- NW has no convergence theorem for L-BFGS; cite Liu–Nocedal. Our version needs only gradients (FINDINGS: weaker
  hypotheses).

## L – self-concordant functions, `SelfConcordant.lean` (maybe `SymmetricTrilinear.lean`)
- Closedness as "f → ∞ at the frontier", (5.1.4) squared; Newton decrement without inverses (`A x p = f' x`).
- Order: Lemma 5.1.2 (equal arguments; book has no proof; adapt ReasBook's sorry-free interpolation proof with
  attribution); Lemma 5.1.3, Theorem 5.1.5 (Dikin ellipsoid), 5.1.6; Theorems 5.1.7–5.1.9 (reuse
  `sub_le_inner_sub_of_le_hessian`); closure rules 5.1.1, 5.1.2, 5.1.4, Examples 5.1.1; Theorems 5.1.12, 5.1.13,
  5.1.15, 5.1.16, damped step (5.1.28); Section 5.2.1 (Theorems 5.2.1, 5.2.2; variant A needs no integral).
- Doubts: Lemma 5.1.2 and Corollary 5.1.1 unproved in the book; Theorem 5.1.16's uniqueness needs "no straight
  lines" (`x − log x` on `(0,∞)×ℝ` is a counterexample without it); check Theorem 5.1.4's constant.

## M – barriers and path-following, `SelfConcordantBarrier.lean`
- Barrier condition as (5.3.6). Order: Theorems 5.3.1–5.3.3, polyhedral barrier with `ν = m`; 5.3.7–5.3.9,
  Corollary 5.3.4; Theorem 5.3.10, Lemma 5.3.2, one-step Lemma 5.2.2; Theorem 5.3.11 with an explicit iteration
  bound (book: O-form; ReasBook's version has two `sorry`s). Newton variant C (τ = 0.29, β ≈ 0.126) or variant A
  (β = 1/9, γ = 5/36, checked).
- Doubt: the proof of (5.3.23) applies (5.3.10) at a point of the closure, where only `≤ ν` holds.

## N – accelerated cubic Newton, `AcceleratedCubicNewton.lean`
- Lemma 4.2.5 squared (no `rpow`), uniform convexity of `‖·‖³/3`, growth estimate (4.2.42), estimating-sequence
  invariant with general weights, Theorem 4.2.3 with corrected constants, restart (Lemma 4.2.7).
- Reuse `IsCubicNewtonStep`, `.apply_add_le_add` ((4.2.30)), `exists_isCubicNewtonStep`,
  `norm_sub_sub_apply_le_of_segment_subset`; Theorem 4.2.2 is `cubicNewton_rate_of_convexOn` with `M = L`.
- Needs a globally Lipschitz Hessian (the points `y_k` can leave the level set). Constants of Lemma 4.2.7 and
  Theorem 4.2.4 change with the corrected (4.2.47); Theorem 4.2.4's stage lengths are not integers.

## Suggested ROADMAP changes
- L: Section 5.1 without 5.1.5 (Fenchel duality) and Theorem 5.1.11, plus Section 5.2.1.
- M: Sections 5.3.1–5.3.4 plus Lemma 5.2.2 (5.3.5 optional); leave Sections 5.2.2–5.2.3, Theorem 5.3.6, 5.4–5.5 to M28.
- J: Theorems 7.1, 7.2 are corollaries of `NonlinearEquations.lean`; weaken the CG lemmas first.
- K: cite Liu–Nocedal for convergence; compact representation optional. N: record the (4.2.45)/(4.2.47) gap.
- Order: L before M; J, K, N independent; J and K cheapest, N medium, L largest.
