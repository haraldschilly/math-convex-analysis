# Package M18-A: a common API for rates of convergence [Ortega–Rheinboldt, Chapter 9]

Read `research/m18/common-brief.md` first; its rules apply. Text: Ortega–Rheinboldt, *Iterative Solution
of Nonlinear Equations in Several Variables* (1970), Chapter 9 (R- and Q-factors, orders); extract with pdftotext
from the PDF in `<local copies of the reference books>/` (a library scan; find the chapter and check every number you cite against it).

## Why
The library states local rates in many shapes: `=o(‖x k - x⋆‖)` with `Asymptotics.IsLittleO`, explicit
`‖x (k+1) - x⋆‖ ≤ C ‖x k - x⋆‖²`, contraction factors `q`, `C qᵏ` bounds (grep `IsLittleO`, `superlinear`,
`quadratic`, `le_geom`, `R-linear`, `Q-linear` in `ConvexAnalysis/`: NonlinearEquations, NewtonLineSearch, Kantorovich,
QuasiNewtonSuperlinear, Broyden, SQP, LineSearchRates, ConjugateGradient, IntervalNewton, ...). M18 adds many more
(trust-region Newton, L-BFGS, inexact Newton–CG, self-concordant Newton, cubic regularization). A small common
vocabulary makes the statements comparable and lets later packages state rates uniformly. Krylov subspaces and the
Chebyshev bound already exist (`ConjugateGradient.lean`); not part of this package.

## Content, in priority order
1. **Definitions** for a sequence `x : ℕ → E` in a (semi)normed group converging to `x⋆` (choose names that fit
   DESIGN.md's conventions and do not clash with Mathlib; check Mathlib for anything similar, e.g. in
   `Mathlib/Analysis/SpecificLimits` or `Asymptotics`): Q-linear convergence with factor `q < 1` (eventually
   `‖x (k+1) - x⋆‖ ≤ q ‖x k - x⋆‖`), Q-superlinear (`‖x (k+1) - x⋆‖ = o(‖x k - x⋆‖)`), Q-quadratic and Q-order `p > 1`
   (eventually `≤ C ‖x k - x⋆‖ ^ p`), R-linear (`‖x k - x⋆‖ ≤ C qᵏ`, `q < 1`) and R-superlinear (≤ a sequence
   `εₖ` with `εₖ₊₁/εₖ → 0`, or Ortega–Rheinboldt's root form; pick the cleanest and justify). Optionally the R- and
   Q-factors themselves (`limsup ‖x k - x⋆‖^(1/k)` etc., in `ℝ≥0∞` or `EReal`) if the relations below read better
   with them; the predicates come first.
2. **Relations**: Q-quadratic ⇒ Q-superlinear ⇒ Q-linear with every factor `q > 0` ⇒ R-linear; Q-order `p` ⇒ order
   `p'` for `p' ≤ p`; Q-superlinear ⇒ `‖x (k+1) - x k‖ / ‖x k - x⋆‖ → 1` (the lemma used by Dennis–Moré; check
   whether the library has it, e.g. in `QuasiNewtonSuperlinear.lean`, and reuse/generalize rather than duplicate);
   R-linear does not imply Q-linear (a concrete counterexample sequence); [Ortega–Rheinboldt, Theorem 9.3.1] (the
   R-factor is at most the Q-factor) if the factors are defined; independence of R-rates from the norm on a
   finite-dimensional space (any two norms are equivalent; Q-linear with a factor depends on the norm: a
   counterexample if cheap).
3. **Bridges from the existing theorems**: for each existing local convergence theorem whose conclusion is a rate in
   one of the shapes above (Newton for equations and for minimization, inexact Newton (linear, superlinear,
   quadratic), Broyden, BFGS (Dennis–Moré), SQP local theorems, Kantorovich, interval Newton if it has a rate, the
   CG Chebyshev bound as R-linear), add a short corollary in the new vocabulary (in the new file, or next to the
   theorem if the import order requires it) — do NOT rewrite the existing statements. List in the ROADMAP item which
   theorems got a bridge and which shapes did not fit.
4. Only if cheap: sublinear rate vocabulary `O(1/k)` / `O(1/k²)` for function values (`f (x k) - f⋆ ≤ C / k`), with
   the bridges from the first-order methods (gradient descent, FISTA, Nesterov). Say in the ROADMAP item if left.

## Non-vacuity
`verify/NonVacuity.lean`: concrete sequences: `2⁻ᵏ` (Q-linear, not superlinear), `2^(-2ᵏ)` (Q-quadratic), the
R-linear but not Q-linear sequence, and one bridge applied (e.g. Newton on a concrete scalar equation).

File name: suggestion `ConvergenceRates.lean`. Mathlib search terms: rate of convergence, Q-linear, superlinear,
quadratic convergence, order of convergence.
Finish as in the common brief; tick item M18-A in ROADMAP (M18 section).
