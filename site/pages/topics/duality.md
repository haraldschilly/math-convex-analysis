<!--
title: Duality and optimality conditions
description: Conjugation, Fenchel–Moreau, Fenchel–Rockafellar and Attouch–Brézis, KKT conditions, linear and quadratic programs, with their Lean names.
parent: topics/index.html
toc: yes
-->

# Duality and optimality conditions

The *conjugate* of $f \colon H \to [-\infty, +\infty]$ records, for each slope $u$, how far the linear function
$\langle \cdot, u \rangle$ rises above $f$:
$$f^{*}(u) = \sup_{x \in H} \left( \langle x, u \rangle - f(x) \right).$$
A minimization problem has a dual problem written with conjugates. This page lists when the two have the same value,
and which conditions characterize solutions. $H$ and $K$ are real Hilbert spaces, $A \colon H \to K$ is bounded and
linear, $A^{\dagger}$ is its adjoint. *Proper* means never $-\infty$ and not identically $+\infty$, *lsc* lower
semicontinuous. Sums of extended values follow the [rules of the library](reading.html#infinite-values).

{{figure: deps-duality}}

## Fenchel–Young inequality

For every $f$ and all $x, u \in H$,
$$\langle x, u \rangle - f(x) \le f^{*}(u).$$
If $f(x) = r \in \mathbb{R}$, then $u \in \partial f(x)$ if and only if $f^{*}(u) = \langle x, u \rangle - r$.

The first statement is the source of weak duality, the second turns subgradients into an equation. The inequality is
written with a difference on purpose: $\langle x, u \rangle \le f(x) + f^{*}(u)$ fails if $f(x) = -\infty$ or
$f \equiv +\infty$.

Lean: `inner_sub_le_fenchelConjugate`, `hasSubgradientAt_iff_fenchelConjugate_eq`. Book:
[BC, Proposition 16.10](book-index.html#BC-proposition-16.10), there for proper $f$.

{{figure: conjugate}}

## Fenchel–Moreau theorem

Let $f$ be convex, lsc and never $-\infty$. Then $f^{**} = f$.

{{statement: ConvexAnalysis.ConvexFun.fenchelConjugate_fenchelConjugate_eq, variables}}

So a lower semicontinuous convex function that never takes $-\infty$ is the supremum of its affine
minorants. Without the side condition,
$f^{**} = f$ holds if and only if $f$ is convex, lsc, and proper or identically $+\infty$ or $-\infty$
(`fenchelConjugate_fenchelConjugate_eq_iff`).

Lean: `ConvexFun.fenchelConjugate_fenchelConjugate_eq`. Book:
[BC, Theorem 13.37](book-index.html#BC-theorem-13.37), [R, Theorem 12.2](book-index.html#R-theorem-12.2). Bauschke and
Combettes state it for proper $f$.

## Primal–dual optimality conditions

Consider the primal problem $\inf_x f(x) + g(Ax)$ and the dual problem
$\sup_w -f^{*}(A^{\dagger} w) - g^{*}(-w)$. The dual value is never larger than the primal value, for all $f$, $g$
(`iSup_neg_fenchelConjugate_sub_le_iInf_add_comp`). Moreover, if $f(x) + g(Ax)$ is a real number, then
$$A^{\dagger} w \in \partial f(x) \text{ and } -w \in \partial g(Ax) \iff
-f^{*}(A^{\dagger} w) - g^{*}(-w) = f(x) + g(Ax).$$

No convexity is needed. A pair $(x, w)$ with these properties is a certificate: $x$ solves the primal and $w$ the dual
problem.

Lean: `hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq`. Book:
[BC, Theorem 19.1](book-index.html#BC-theorem-19.1), where the dual variable is $-w$ and $f, g \in \Gamma_0$.

## Fenchel–Rockafellar duality

Let $f$ and $g$ be convex and lsc with $0 \in \operatorname{sri}(\operatorname{dom} g - A(\operatorname{dom} f))$. Then
there is $w \in K$ with
$$\inf_{x \in H} \left( f(x) + g(Ax) \right) = -f^{*}(A^{\dagger} w) - g^{*}(-w).$$

So the values agree and the dual problem has a solution; the primal problem need not have one.

{{statement: ConvexAnalysis.exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior, variables}}

Two other conditions give the same conclusion:

- $f$, $g$ convex, not necessarily lsc, and $g$ bounded above by a real number near $Ax_0$ for some
  $x_0 \in \operatorname{dom} f$ (`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`;
  [BC, Theorem 15.23](book-index.html#BC-theorem-15.23),
  [R, Corollary 31.2.1](book-index.html#R-corollary-31.2.1));
- $f$ convex, $g$ polyhedral, and $\operatorname{dom} g$ contains a point of the relative interior of
  $A(\operatorname{dom} f)$, that is, a point $y$ of the set $D = A(\operatorname{dom} f)$ such that the cone generated
  by $D - y$ is a linear subspace (`exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun`;
  [BC, Fact 15.25 (i)](book-index.html#BC-fact-15.25), there for finite-dimensional $K$ and proper lsc $f$).

Lean: `exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior`. Book:
[BC, Theorem 15.23](book-index.html#BC-theorem-15.23), there for proper $f$ and $g$.

## Attouch–Brézis theorem

Let $f, g \colon H \to [-\infty, +\infty]$ be convex and lsc with
$0 \in \operatorname{sri}(\operatorname{dom} f - \operatorname{dom} g)$. Then $(f + g)^{*} = f^{*} \mathbin{\square} g^{*}$,
and the infimal convolution is exact: for every $u$ there is $w$ with
$$(f + g)^{*}(u) = f^{*}(w) + g^{*}(u - w).$$

This is the conjugate form of the sum rule for subdifferentials. The condition cannot be weakened to: the cone
generated by $\operatorname{dom} f - \operatorname{dom} g$ is closed. The library has a counterexample in $\mathbb{R}^2$
(`exists_fenchelConjugate_add_ne_infimalConvolution`).

Lean: `fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_strongRelativeInterior`,
`exists_fenchelConjugate_add_eq_add_of_zero_mem_strongRelativeInterior`. Book:
[BC, Theorem 15.3](book-index.html#BC-theorem-15.3).

## KKT conditions for convex programs

Let $f_0$ and the finitely many $g_i \colon H \to \mathbb{R}$ be convex, the $g_i$ continuous, $A \colon H \to K$ with
$K$ finite-dimensional, and $b \in K$. Assume *Slater's condition*: some $z$ has $Az = b$ and $g_i(z) < 0$ for all $i$.
If $x$ minimizes $f_0$ subject to $Ay = b$ and $g_i(y) \le 0$, then there are $\mu \ge 0$, $\nu \in K$,
$u_0 \in \partial f_0(x)$ and $u_i \in \partial g_i(x)$ with
$$u_0 + \sum_i \mu_i u_i + A^{\dagger} \nu = 0, \qquad \mu_i g_i(x) = 0.$$

Conversely, a feasible $x$ with such multipliers is a solution, for any functions $f_0$, $g_i$. No continuity of $f_0$
is needed. With gradients in place of subgradients, the continuity of the $g_i$ can be dropped too
(`exists_kkt_of_isMinOn_of_hasGradientAt`).

Lean: `exists_kkt_of_isMinOn`, `isMinOn_of_kkt`. Book: part of
[R, Theorem 28.3](book-index.html#R-theorem-28.3); [BV, Chapter 5].

Under Slater's condition there are also multipliers without a primal solution: some $\mu \ge 0$ closes the duality gap
and solves the Lagrangian dual (`exists_dual_eq_primal`, for constraints $g_i \le 0$ on a convex set in any real vector
space).

## Linear programs

Let $A$ be a real $m \times n$ matrix, $b \in \mathbb{R}^m$, $c \in \mathbb{R}^n$, with primal
$\min \{ c^{\top}x : Ax = b,\ x \ge 0 \}$ and dual $\max \{ b^{\top}y : y^{\top}A \le c^{\top} \}$. If the primal is
feasible and its objective is bounded below on the feasible set, then both problems have solutions and the two values
are equal.

No constraint qualification is needed. For feasible $x$ and $y$, the values agree exactly when
$(c - A^{\top}y)_j x_j = 0$ for all $j$ (`lp_complementary_slackness`).

Lean: `exists_lp_strong_duality`. Book: [BV, Chapter 5].

{{figure: lp-value}}

## KKT conditions for nonlinear programs

Minimize $f(x)$ subject to $c_i(x) = 0$ for $i \in E$ and $c_i(x) \ge 0$ for the other $i$ (finitely many constraints,
$x$ in a real Hilbert space). Let $x$ be a feasible local minimizer at which $f$ is differentiable, the equality
constraints are strictly differentiable, the active inequality constraints differentiable and the inactive ones
continuous. If the gradients of the active constraints are linearly independent (LICQ), then there is exactly one
$\lambda$ with
$$\nabla f(x) = \sum_i \lambda_i \nabla c_i(x), \qquad \lambda_i \ge 0 \ (i \notin E), \qquad \lambda_i c_i(x) = 0.$$

These are the first-order conditions used by the methods below. Under the Mangasarian–Fromovitz
condition multipliers exist and form a nonempty compact set
(`IsLocalMinOn.nonempty_and_isCompact_setOf_isKKTPoint_of_mfcqAt`). Nocedal and Wright assume $f$ and $c_i$
continuously differentiable.

Lean: `IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt`. Book:
[NW, Theorem 12.1](book-index.html#NW-theorem-12.1).

## Second-order sufficient conditions

Now let $H$ be finite-dimensional, $(x, \lambda)$ a KKT point of the program above, and $f$ and the $c_i$ with
$\lambda_i \neq 0$ twice differentiable at $x$. Suppose that the Hessian of the Lagrangian
$f - \sum_i \lambda_i c_i$ at $x$ is positive on the nonzero vectors of the *critical cone*: the $w$ with
$\langle \nabla c_i(x), w \rangle = 0$ for $i \in E$ and for the active inequality constraints with $\lambda_i > 0$, and
$\langle \nabla c_i(x), w \rangle \ge 0$ for the other active inequality constraints. (A gradient that does not exist
counts as $0$ here.)
Then there are $\sigma > 0$ and a neighbourhood of $x$ in which every feasible $y$ has
$$f(y) \ge f(x) + \sigma \lVert y - x \rVert^2.$$

So $x$ is a strict local minimizer with quadratic growth. No constraint qualification is needed.

Lean: `IsKKTPoint.exists_forall_add_sq_le`. Book: [NW, Theorem 12.6](book-index.html#NW-theorem-12.6), there for twice
continuously differentiable functions on $\mathbb{R}^n$.

## Methods for linear, quadratic and nonlinear programs

The library also analyses methods. Each line names one result; the hypotheses are in the statement.

- Simplex method: started at a feasible basis of a nondegenerate program that is bounded below, the method stops after
  finitely many pivots, at a solution, whatever the pivot rule
  (`simplex_terminates`; [NW, Theorem 13.4](book-index.html#NW-theorem-13.4)). Bland's rule never cycles.
- Interior-point methods for linear programs: the long-step path-following method, started in its neighbourhood of the
  central path, needs of the order of $n \log(1/\varepsilon)$ iterations at most to reduce the duality measure by the
  factor $\varepsilon$
  (`longStep_dualityMeasure_le`; [NW, Theorem 14.4](book-index.html#NW-theorem-14.4)).
- Quadratic programs: for symmetric positive semidefinite $G$, a KKT point is a global solution
  (`IsQPKKTPoint.isMinOn`; [NW, Theorem 16.4](book-index.html#NW-theorem-16.4)). In finite dimension and for positive
  definite symmetric $G$, the active-set method ends at the solution after finitely many steps, if each of its moves has positive
  length
  (`activeSet_terminates`).
- Quadratic penalty method: if the program has a feasible point, the penalty parameter tends to $\infty$ and each
  iterate is a global minimizer of the penalty function, then every cluster point of the iterates at which $f$ and the
  $c_i$ are continuous solves the program (`isMinOn_of_mapClusterPt_quadraticPenalty`;
  [NW, Theorem 17.1](book-index.html#NW-theorem-17.1)).
- Augmented Lagrangian, sequential quadratic programming, interior-point and filter methods for nonlinear programs: see
  the [list of files](CONTENTS.md#conjugation-duality-and-optimality-conditions).

## More in this topic

- All files, with what each one proves:
  [conjugation, duality and optimality conditions](CONTENTS.md#conjugation-duality-and-optimality-conditions).
  It includes duality without interior points, polyhedra and Minkowski–Weyl, and closedness of images.
- Worked examples in Lean: [`Examples/ConvexProgram.lean`](Examples/ConvexProgram.lean),
  [`Examples/LinearProgram.lean`](Examples/LinearProgram.lean),
  [`Examples/NonlinearProgram.lean`](Examples/NonlinearProgram.lean),
  [`Examples/AffineConstraints.lean`](Examples/AffineConstraints.lean).
- [Findings](findings.html) include statements in Nocedal–Wright and Bauschke–Combettes on optimality conditions and
  qualification conditions.
- Related topics: [convex functions](topics/convex-functions.html), [algorithms](topics/algorithms.html).
