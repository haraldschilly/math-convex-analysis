<!-- description: A convex program with two constraints, certified by multipliers, and an error bound for gradient descent on its Lagrangian. -->

**The problem.**

$$\min \; x_0^2 + 2 x_1^2 \quad \text{subject to} \quad 3 - x_0 - x_1 \le 0, \quad x_0 - \tfrac{5}{2} \le 0.$$

**Theorems that do the work.** `isMinOn_of_kkt_of_forall_le`: if $\mu_i \ge 0$, $\mu_i g_i(x) = 0$ and subgradients
$u_0 \in \partial f(x)$, $u_i \in \partial g_i(x)$ satisfy $u_0 + \sum_i \mu_i u_i = 0$, then a feasible
$x$ minimizes $f$ on the feasible set. Here $x = (2, 1)$ and $\mu = (4, 0)$. `gradientDescent_rate` bounds the error of gradient descent for a
convex $f$ with an $L$-Lipschitz gradient and a step $\gamma \le 1/L$:

$$f(x_{N+1}) - f(y) \le \frac{\|x_0 - y\|^2}{2 \gamma (N + 1)} \quad \text{for every } y.$$

**Try.** Change the right-hand side $3$ of the first constraint: the solution and the multipliers change with it, and
the certificate must be recomputed.
