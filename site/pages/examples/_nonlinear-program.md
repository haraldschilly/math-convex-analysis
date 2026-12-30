<!-- description: A smooth nonconvex program: a KKT point, constraint qualification, second-order condition and quadratic convergence of SQP. -->

**The problem.**

$$\min \; x_0^2 + x_1^2 \quad \text{subject to} \quad x_0 x_1 - 1 \ge 0 .$$

**Theorems that do the work.** `IsKKTPoint.eventually_lt_of_hasGradientAt`: a KKT point at which the Hessian of the
Lagrangian is positive on the critical cone (directions other than $0$) is a strict local solution.
`IsKKTPoint.sqp_quadratic_of_hasGradientAt` adds LICQ, strict complementarity and Lipschitz-like bounds on the
Hessians, and gives quadratic convergence of SQP steps of bounded length from a start close enough to the solution and
its multiplier.

**Try.** Replace the constraint by another smooth one, or the objective; the gradients and Hessians of the first section
have to follow.
