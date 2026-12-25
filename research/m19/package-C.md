# M19-C. Local theory: active-set identification and the method of multipliers

Sources: [NW, Theorem 18.1] (Robinson 1974; stated without proof), [NW, Section 18.1, "Inequality constraints"],
[NW, Theorem 17.6] (Bertsekas, *Nonlinear Programming*, Proposition 4.2.3; stated without proof), [NW, Theorem 17.5].
The notes below are the lead's sketch, not checked; verify each claim.

Existing API: `SQP.lean` (`kktMatrix`, `isInvertible_kktMatrix`, `eventually_forall_inner_pos`,
`exists_eventually_norm_le_of_tendsto`, `sqp_quadratic`, `IsKKTPoint.sqp_quadratic`), `LineSearchSQP.lean`
(`IsSQPStep` and its bridges), `QuadraticProgramming.lean` (`IsQPKKTPoint`, uniqueness), `MeritFunctions.lean`
(`exists_forall_norm_sqpStep_le`, second-order corrections), `Sensitivity.lean` (implicit function theorem for KKT
points, strict complementarity), `AugmentedLagrangian.lean`, `ConvergenceRates.lean`.

Suggested files: `ActiveSetIdentification.lean` (parts 1-3), `MultiplierMethodLocal.lean` (part 4).

1. **Theorem 18.1.** At a KKT point with LICQ, strict complementarity and the second-order sufficient conditions, for
   `(x, l)` near `(x*, l*)` the subproblem (18.11) has a KKT point `(p, l+)` with the active set `A(x*)`, and `p` is a
   strict local solution of the subproblem; `(p, l+)` is near `(0, l*)`. Sketch: solve the equality-constrained KKT
   system for `A(x*)`; its solution depends continuously on the data and is `(0, l*)` at `(x*, l*)`; the inactive
   constraints stay inactive and the multipliers positive. State it also for any Hessian `B` near the exact one.
   Uniqueness: near `0` the step with these properties is unique; the subproblem may have other local solutions far
   away if `B` is indefinite. Make the statement say which one is meant, and give an example if it is short.
2. **Consequence: local quadratic convergence of SQP with inequality constraints**: runs that take the solution near
   `0` of (18.11) coincide with the equality-constrained method on `A(x*)`, so `IsKKTPoint.sqp_quadratic` applies. The
   inactive multipliers are `0` after one step. Also superlinear convergence of quasi-Newton versions if it is short.
3. **Identification by convergence**: if `x_k -> x*`, `l_k -> l*` for the multipliers of the subproblems and strict
   complementarity holds, then the active set of the subproblem is `A(x*)` for all large `k`. Without strict
   complementarity only the inclusions between the strongly active, active and all active indices hold; give an
   example where identification fails.
4. **Theorem 17.6.** Under the assumptions of Theorem 17.5: constants `delta, eps, M` such that for `mu >= mubar`,
   `|l - l*| <= mu delta` the augmented Lagrangian has a unique minimizer in the ball of radius `eps`, with (17.45),
   (17.46) and (c). Sketch (Bertsekas): the implicit function theorem for the system in `(x, l+)` with parameters
   `t = (l - l*) / mu` and `g = 1 / mu`, uniformly for `g` in the compact interval `[0, 1/mubar]`; check that the
   Jacobian is invertible on the whole interval. NW take `mubar` from Theorem 17.5, whose conclusion is only that
   `x*` is a strict local minimizer; the proof needs a positive definite Hessian at `mubar`. Check whether the
   statement fails when `mubar` is such that the Hessian is only semidefinite, and treat this as a remark on the
   choice of `mubar`, since NW's proof of 17.5 does give (17.41).
   Consequence: linear convergence of the method of multipliers for fixed large `mu`, superlinear for `mu_k -> oo`.

Non-vacuity: a problem with one active and one inactive inequality constraint for parts 1-3; for part 4 the
examples of `verify/NonVacuity.lean` for Theorem 17.5.

If the package gets too large, finish parts 1-3 and leave 4 for a second round; say so in the report.

Not in this package: degenerate problems without LICQ (stabilized SQP), global convergence.
