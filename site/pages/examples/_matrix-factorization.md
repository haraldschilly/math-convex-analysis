<!-- description: Nonnegative matrix factorization with a sparse factor: PALM converges to a critical point, with semialgebraicity proved by tactics. -->

**The problem.** For a given $m \times n$ matrix $M$ and weight $\mu \ge 0$,

$$\min_{X \ge 0, \; Y} \; \|X\|^2 + \|Y\|^2 + \mu \, \operatorname{card} \{ (l, j) : Y_{lj} \ne 0 \}
+ \tfrac{1}{2} \|X Y - M\|^2 .$$

**The theorem that does the work** is `palm_bilinearLeastSquares_exists_tendsto`. It needs semialgebraic, lower
semicontinuous terms, each bounded below with bounded sublevel sets and finite somewhere, and positive continuous step
sizes below the inverse squared norm of the partial multiplication. Then the PALM iterates converge to a critical point.

**Try.** Change the terms in $X$ or $Y$, for example another constraint on $X$; `semialg` and `fun_prop` show that the
new term is semialgebraic. Keep bounded sublevel sets.
