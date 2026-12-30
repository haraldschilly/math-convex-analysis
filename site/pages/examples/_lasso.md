<!-- description: A lasso problem: optimality with subgradients, soft thresholding, and error bounds for ISTA and FISTA. -->

**The problem.**

$$\min_{x \in \mathbb{R}^2} F(x) = \tfrac{1}{2} \|A x - b\|^2 + 2 \left( |x_0| + |x_1| \right).$$

**Theorems that do the work.** `isMinOn_lasso_iff` says that, for a weight $\mu \ge 0$, $x$ is optimal exactly if
$u = A^{T}(b - A x)$ has $|u_i| \le \mu$ and $u_i x_i = \mu |x_i|$. `ista_rate_lasso` (step $\gamma > 0$ with
$\gamma \|A\|^2 \le 1$) and `fista_rate_lasso` (a constant $L > 0$ with $L \ge \|A\|^2$) bound $F(x_{N+1}) - F(y)$
for every $y$.

**Try.** Raise the weight $2$: more entries of the solution become zero, and $(0, 1)$ has to be replaced by the new
solution.
