# Package M18-B: local convergence of the trust-region Newton method [NW, Theorem 4.9] and what it unlocks

Read `research/m18/common-brief.md` first; its rules apply. Text: Nocedal–Wright 2nd ed. (PDF in
`<local copies of the reference books>/`; extract with pdftotext): Section 4.4 (Theorem 4.9, its proof, and the paragraph after it on the
dogleg, subspace and nearly exact steps), Section 10.3 (Levenberg–Marquardt, its local convergence remarks),
Section 11.2 (trust-region methods for nonlinear equations, Theorem 11.8 and Algorithm 11.5). Check every number.

## Existing API (reuse, do not duplicate)
- `TrustRegion.lean`: `quadraticModel`, Cauchy point and decrease, `IsTrustRegionRun f f' B Δmax η x p Δ` (Algorithm
  4.1), condition (4.20) (`decrease_of_cauchyPoint`, ...), global convergence (Theorems 4.5, 4.6), Moré–Sorensen,
  dogleg. Read its docstring's "Left out" paragraph.
- `NewtonLineSearch.lean`: Newton's quadratic local convergence [NW, Theorem 3.5] (`exists_forall_newtonSeq_quadratic`
  etc.); `Kantorovich.lean`: Taylor bounds for Lipschitz Hessians/Jacobians; `CubicNewton.lean`:
  `isSymmetric_of_hasFDerivAt_gradient`; `LineSearchRates.lean`.
- `NonlinearLeastSquares.lean` (item L of M17: Gauss–Newton, Levenberg–Marquardt subproblem) and
  `NonlinearEquations.lean` (item P: Newton, inexact Newton, merit functions, Theorems 11.6/11.7), with their
  "Left out" lists.
- `ConvergenceRates.lean` (package M18-A, if committed by the time you start; otherwise state rates in the existing
  `IsLittleO` / explicit form and the lead adds bridges later). Check `git log` for it.

## Content, in priority order
1. **[NW, Theorem 4.9]**: for `f` with Hessian Lipschitz near a point `x⋆` satisfying the second-order sufficient
   conditions, a trust-region run with `B k = ∇²f (x k)` that converges to `x⋆`, whose steps satisfy (4.20)
   eventually and are asymptotically similar to Newton steps (4.53) whenever `‖p_kᴺ‖ ≤ Δ k / 2`: the radius is
   eventually inactive and the convergence is superlinear; with `p k = p_kᴺ` eventually, quadratic. State it on the
   library's `IsTrustRegionRun` (or a local variant, if the run predicate fixes things the theorem does not need —
   justify). Work in a real Hilbert space or finite dimension as the existing file does; say which hypotheses of NW
   are not needed (e.g. whether "Lipschitz" can be weakened to continuity of the Hessian for the superlinear part, as
   the library did for Theorem 3.5 — check), and check NW's proof for slips (FINDINGS calibration: natural and
   charitable reading; misprints go under "Gaps and slips").
2. **The steps that satisfy it**: NW's paragraph after the proof: dogleg (and the exact subproblem solution) eventually
   take the Newton step under the hypotheses of 4.9, hence quadratic convergence. At least the dogleg and the exact
   (Moré–Sorensen) step, using the existing definitions.
3. **What it unlocks** (each as far as it is reasonable): the local convergence of the Levenberg–Marquardt method
   (left out in item L; NW Section 10.3 states it with reference to 4.9 — read exactly what NW claims, e.g. local
   quadratic convergence for zero-residual problems) and [NW, Theorem 11.8] (local quadratic convergence of the
   trust-region method for nonlinear equations; item P left it out because it needs eventual acceptance of exact
   Newton steps and an eventual form of Theorem 11.3 (iii) — both may now be in reach). Record precisely what was
   left out.
4. Optional: [NW, Theorem 4.8] (second-order necessary conditions at limit points, Moré–Sorensen) if cheap; otherwise
   say it stays left out.

## Non-vacuity
`verify/NonVacuity.lean`: Theorem 4.9 applied to a concrete run (e.g. a strictly convex quartic or `x²/2 + x⁴/4` in
one dimension where the dogleg run takes Newton steps), and one unlocked result on concrete data.

File: extend `TrustRegion.lean` if it stays below ~2000 lines, otherwise a new `TrustRegionLocal.lean`. Mathlib
search terms: trust region, superlinear convergence, Levenberg Marquardt, Newton method local convergence.
Finish as in the common brief; tick item M18-B in ROADMAP and update the "Left out" notes of items J, L, P of M17
(and the module docstrings) that point to Theorem 4.9 / 11.8.
