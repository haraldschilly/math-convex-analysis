# M19-A. Merit functions, the Maratos effect and line search SQP

Sources: [NW, Sections 15.4-15.6, 18.3, 18.4, 18.7]. Read them first; the notes below are the lead's, not checked in
Lean, so check each claim before you rely on it.

Existing API: `PenaltyMethods.lean` (`l1Penalty`, `l1Infeasibility`, `constraintViolation`, exactness
`IsLocalMinOn.isLocalMin_l1Penalty`, `IsKKTPoint.eventually_lt_l1Penalty`, stationarity), `SQP.lean` (`kktMatrix`,
`sqp_hasDerivAt_l1Penalty`, `exists_inner_sub_mul_sum_abs_neg`, `IsKKTPoint.sqp_quadratic`),
`NonlinearProgramming.lean` (`IsKKTPoint`, `feasibleSet`, `LICQAt`), `NewtonLineSearch.lean`, `TrustRegion.lean`
(`quadraticModel`). Exactness of the `l1` function is done: do not prove it again.

Suggested files: `MeritFunctions.lean` (parts 1-3) and `LineSearchSQP.lean` (parts 4-5).

1. **Exact merit functions.** [NW, Definition 15.1] as a predicate, or as the plain statement if a predicate brings
   nothing; the instance for the `l1` function from the existing theorems. For equality constraints the exact `l2`
   function (15.25), exactness from the same argument (its threshold is the euclidean norm of the multipliers).
   Fletcher's augmented Lagrangian (15.26) is optional: gradient at a KKT point is zero, strict local minimizer for
   large `mu`.
2. **The Maratos effect** [NW, Example 15.4] (Powell): on the unit circle in `R^2`, `f x = 2 (|x|^2 - 1) - x_1`,
   `c x = |x|^2 - 1`, `x* = (1, 0)`, multiplier `3/2`. The step (15.35) is the SQP step for `B = I` (show it, through
   `kktMatrix`), its error is quadratic in the old one, and yet `f` and `|c|` both increase for every feasible iterate
   other than `(1, 0)` and `(-1, 0)`. Hence every merit function `f + mu h(c)` with `h >= 0`, `h 0 = 0` rejects it.
   Avoid angles if a point of the circle `(a, b)`, `a^2 + b^2 = 1`, is easier.
3. **The second-order correction** (15.36) for equality constraints: the minimum norm solution of
   `A_k q = -c(x_k + p_k)`; `|c(x_k + p_k + q_k)| = O(|p_k|^3)` for steps with `A_k p_k = -c(x_k)` near a point with
   LICQ and Lipschitz `c'`. Then, if within reach: under the second-order sufficient conditions and
   `mu > |lambda*|_inf` the corrected full step of the SQP method satisfies the sufficient decrease condition with
   `eta < 1/2` near `x*`, so that the Maratos effect does not occur. State precisely which Hessian is used.
4. **The directional derivative and the model for inequality constraints**: along a solution `p` of the subproblem
   (18.11) with multipliers `l`, `mu >= |l|_inf`: the decrease of the model `q_mu` (18.49), and the bound
   `D <= -<B p, p> - (mu - |l|_inf) h(x)`. Note the sign of the complementarity terms.
5. **Global convergence of line search SQP** [NW, Theorem 18.3], which the book states without proof (from Powell).
   A run is a predicate: `p_k` a KKT point of (18.11) with multipliers `l_k`, backtracking from the unit step with
   the stated test. Lead's sketch: the merit function decreases and is bounded below on the compact region, so
   `alpha_k (q(0) - q(p_k)) -> 0`; uniform continuity of the derivatives on the compact convex region bounds
   `alpha_k` below as long as the model decrease is, so the model decrease tends to `0`; for `B_k` positive
   semidefinite and bounded, `<B_k p_k, p_k> -> 0` gives `B_k p_k -> 0`, the infeasibility tends to `0`, and bounded
   multipliers have a convergent subsequence. This suggests that `B_k` need only be positive semidefinite, and that
   `p_k -> 0` is not needed; check this, in particular the complementarity `l_i c_i(x) = 0` in the limit, and if it
   fails, say where. Check also that the book's hypotheses suffice as stated.
   Existence of runs: the backtracking stops if the model decrease is positive.

Non-vacuity: a run of the line search method on a small problem with an inequality constraint that is active at the
solution; the Maratos example itself.

Not in this package: the watchdog strategy (15.3), filters (package B), Theorem 18.1 (package C), quasi-Newton SQP
(Theorem 18.6), trust-region SQP.
