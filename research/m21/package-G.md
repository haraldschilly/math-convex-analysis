# M21-G. The ergodic rate of ADMM

Source: [Beck, Theorem 15.4], with Theorem 3.60 (see package C for the lemma) and Sections 15.2, 15.4 for the special cases. The
rules are those of `research/m19/common-brief.md` and `AGENTS.md`. The notes are the lead's sketch; verify each claim.

Existing API: `ADMM.lean` (steps as minimizers, subgradients at the steps, multipliers, `add_sub_inner_le_of_kkt`),
`ADMMStep.lean` (longer dual steps), `PrimalDual.lean`, `ConvexOn.sum_mul_sub_le_of_centerMass`, the lemma of package C (`abs_sub_le_and_mul_infeasibility_le`, `abs_le_and_mul_le_two_mul_of_add_mul_le` in `LagrangeDual.lean`) that
turns a bound on `F x - F* + gamma |residual|` into one on each term. Record at the head of `ADMMStep.lean` and in `ROADMAP.md` that
the item left open there is done.

Suggested file: `ADMMErgodic.lean`.

1. **AD-PMM** (proximal ADMM) in Hilbert spaces with positive semidefinite `G` and `Q` (bounded, self-adjoint, nonnegative):
   the run as a predicate through the two minimization steps; the variational inequality of one step for every feasible or
   arbitrary comparison point and every multiplier; the telescoping sum.
2. **Rates** (15.13) and (15.14) for the averages: value and residual, with `gamma >= 2 |y*|`; the bound for the
   primal-dual gap at an arbitrary pair, from which both follow. Separate which hypotheses the existence of a multiplier needs.
   Recompute the constants with `C = rho B†B + Q`.
3. **Special cases**: plain ADMM (`G = Q = 0`); linearized ADMM (`G = a I - rho A†A` with `a >= rho |A|^2`), whose steps are proximal
   operators, with the explicit form of the steps.
4. **Example**: one of the applications of Section 15.4 with explicit steps (least squares with an `l1` term), and a concrete
   run in `verify/NonVacuity.lean`.

Convergence of the iterates of AD-PMM only if it follows shortly from `ADMM.lean`; otherwise left out with a record.
