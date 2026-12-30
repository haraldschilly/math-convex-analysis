<!-- description: Iterative hard thresholding for least squares with at most one nonzero entry: linear convergence, and a run that stops at a point that is not a solution. -->

**The problem.**

$$\min \; \tfrac{1}{2} \|A x - b\|^2 \quad \text{over } x \in \mathbb{R}^2 \text{ with at most one nonzero entry}.$$

**The theorem that does the work** is `iterativeHardThresholding_exists_forall_le_pow`: for steps $\gamma_k$ in
$[\gamma_0, \gamma_1]$ with $\gamma_0 > 0$ and $\gamma_1 \|A\|^2 < 1$, a run of iterative hard thresholding converges
linearly to a local minimizer on the constraint set.

**Try.** Change $b$: the two candidate limits change, and one may or may not be the solution.
