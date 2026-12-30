<!-- description: Does a minimizer exist on an unbounded feasible set? Least squares and sums of exponentials with linear constraints. -->

**The problems.** On a set $S$ given by finitely many linear inequalities,

$$\min_{x \in S} \|A x - b\|^2 \qquad \text{and} \qquad \min_{x \in S} \sum_{i} \exp(a_i x + b_i).$$

**Theorems that do the work.** Both write the objective as $\varphi(L x)$ with a linear map $L$ into a
finite-dimensional space, take $S$ nonempty and $\varphi$ lower semicontinuous on $L(S)$, and give a minimizer on $S$.
`IsPolyhedralSet.exists_isMinOn_comp_of_isBounded` asks that for one $x_0 \in S$ the set of $y \in L(S)$ with
$\varphi(y) \le \varphi(L x_0)$ is bounded. `ConvexOn.exists_isMinOn_comp_of_isPolyhedralSet` asks that $\varphi$ is
convex on $L(S)$, and that every direction of recession $d$ of $S$ with $\varphi(L x + t L d) \le \varphi(L x)$ for all
$x \in S$, $t \ge 0$, satisfies $\varphi(L x + L d) = \varphi(L x)$ for all $x \in S$.

**Try.** Change the constraint of the two concrete problems at the end; for the sums of exponentials you have to check
the directions again.
