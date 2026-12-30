<!-- description: Multipliers for affine constraints without an interior point, and the sum rule for a function and a polyhedron. -->

**The problem.** For convex $f \colon E \to [-\infty, +\infty]$ and finitely many $a_k \in E$, $\beta_k \in \mathbb{R}$,

$$\min \; f(y) \quad \text{subject to} \quad \langle a_k, y \rangle \le \beta_k .$$

**The theorem that does the work** is `isMinOn_setOf_inner_le_iff_exists_multipliers`: if some point of the (algebraic)
relative interior of the domain of $f$ satisfies the constraints, then a feasible $x$ with $f(x) > -\infty$ is a minimizer
exactly if there are $\lambda \ge 0$ with $\lambda_k (\langle a_k, x \rangle - \beta_k) = 0$ and
$-\sum_k \lambda_k a_k \in \partial f(x)$. No strict inequality is needed.

**Try.** The last section takes a linear function on the unit ball; replace it by another convex function whose domain
contains a feasible point in its relative interior.
