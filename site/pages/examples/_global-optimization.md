<!-- description: Verified bounds for the global minimum of a nonconvex polynomial, uniqueness of the minimizer, and the Piyavskii-Shubert method. -->

**The problem.**

$$\min_{x \in [-2, 2]} x^4 - 3 x^2 + x .$$

**What does the work.** The tactics `dyadic_bound` and `dyadic_unique_zero` prove bounds and uniqueness of a zero on
boxes by interval arithmetic with subdivision, checked by Lean's kernel. For the method,
`IsPiyavskiiRun.exists_isMinOn_and_tendsto`: if the Piyavskii–Shubert method is run
with a constant $L$ and $f$ is Lipschitz on $[a, b]$ with a constant at most $L$, then the best value found converges
to the minimum.

**Try.** Change the polynomial or the interval. The numbers of the bounds are yours to guess; the tactic fails if a
bound is not true, and it needs some room between a bound and the minimum.
