<!--
title: Algorithms and their convergence
description: Rates and convergence theorems for first-order, splitting, line search, derivative-free and stochastic methods, as proved in Lean.
parent: topics/index.html
label: Algorithms
toc: yes
-->

# Algorithms and their convergence

This page lists what the library proves about iterative methods: at which step sizes, for which problems, and in
which sense the iterates or the values converge. An algorithm is stated as a recursion (or a predicate on the
sequences) that is assumed to hold; a result then speaks about every such sequence.

Unless a result says otherwise, $H$ is a real Hilbert space, $f \colon H \to \mathbb{R}$ is defined everywhere,
and $g \colon H \to (-\infty, +\infty]$ is *proper* (not identically $+\infty$), lower semicontinuous and convex.
The proximity operator is

$$\operatorname{prox}_{\gamma g}(x) = \operatorname{argmin}_{p \in H} \left( \gamma\, g(p) + \tfrac{1}{2} \Vert p - x \Vert^{2} \right).$$

Weak convergence means $\langle x_k, v \rangle \to \langle z, v \rangle$ for every $v \in H$; in finite dimension
it is the same as convergence in norm.

## Methods at a glance

| Method | Problem | Step size | Conclusion | Lean name |
|---|---|---|---|---|
| Gradient descent | $\min f$, $f$ convex, $L$-smooth | $0 < \gamma \le 1/L$ | values, $O(1/N)$ | `gradientDescent_rate` |
| Proximal gradient (ISTA) | $\min f+g$ | $0 < \gamma \le 1/L$ | values, $O(1/N)$ | `ista_rate` |
| Forward–backward | $\min f+g$, with a minimizer | $0 < \gamma < 2/L$ | weak convergence | `forwardBackward_exists_tendsto_toWeakSpace` |
| Proximal point | $\min g$ | any fixed $\gamma > 0$ | values, $O(1/N)$ | `proximalPoint_rate` |
| FISTA | $\min f+g$, with a minimizer | $1/L$ | values, $O(1/N^2)$ | `fista_rate_beckTeboulle` |
| V-FISTA | $\min f+g$, $f$ $\mu$-strongly convex | $1/L$ | values, linear | `vfista_sub_le` |
| Subgradient, Polyak step | $\min_C f$ with a minimizer | $(f(x_k)-f^\star)/\Vert u_k\Vert^2$ | best value, $O(1/\sqrt{N})$ | `projectedSubgradient_polyak_best_le` |
| Subgradient | $f$ $\sigma$-strongly convex on $C$ | $2/(\sigma(k+1))$ | best value, $O(1/k)$ | `projectedSubgradient_best_le_of_strongConvexOn` |
| Frank–Wolfe | $\min_C f+g$, convex, $\nabla f$ Lipschitz, $C$ bounded | $2/(k+2)$, adaptive or exact | values, $O(1/k)$ | `condGrad_rate` |
| Douglas–Rachford | $0 \in Ax+Bx$ | $\gamma>0$, relaxed | weak convergence | `IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace` |
| Chambolle–Pock | $\min f + g\circ K$ | $\tau\sigma\Vert K\Vert^2<1$ | weak convergence | `chambollePock_exists_tendsto_toWeakSpace` |
| ADMM | $\min f(x)+g(z)$, $Ax+Bz=c$ | penalty $\rho>0$ | multipliers weakly, values | `admm_exists_tendsto_toWeakSpace` |
| Conjugate gradients | $Ax=b$, $A$ symmetric positive definite | exact | $A$-norm, linear | `IsCGRun.inner_sub_le_chebyshev` |
| BFGS | $f$ strongly convex, $L$-smooth, finite dimension | Wolfe | iterates converge | `bfgs_tendsto_of_strongConvexOn` |
| Trust region | $f$ bounded below, $L$-smooth near the level set | radius rule, $0<\eta<1/4$, Cauchy decrease | $\nabla f(x_k)\to 0$ | `IsTrustRegionRun.tendsto_gradient` |
| Pattern search | smooth $f$, no derivatives used | poll | $\liminf \Vert\nabla f(x_k)\Vert = 0$ | `IsPatternSearchRun.frequently_norm_gradient_lt` |
| SGD, fixed step | Polyak–Łojasiewicz, $L$-smooth | small constant | linear to a noise floor | `IsSGDSeq.integral_sub_le_of_polyakLojasiewicz_of_const` |

The table is a summary; the sections below give the full statements. In the rows from proximal gradient to
V-FISTA without the proximal point method, $f$ is convex and $L$-smooth (its gradient is $L$-Lipschitz). The two
subgradient rows need bounded subgradients. Douglas–Rachford needs a zero of $A+B$, Chambolle–Pock and ADMM a
Kuhn–Tucker point.

{{figure: deps-algorithms}}

## First-order methods and their rates

In this section $f$ is convex and differentiable on all of $H$ with an $L$-Lipschitz gradient, and $F = f+g$.

### Proximal gradient method: the rate of the values

For $x_{k+1} = \operatorname{prox}_{\gamma g}(x_k - \gamma \nabla f(x_k))$ with $0<\gamma\le 1/L$, every $y$ with
$g(y)$ finite and every $N \ge 0$,

$$F(x_{N+1}) - F(y) \le \frac{\Vert x_0 - y\Vert^{2}}{2\gamma (N+1)}.$$

No minimizer is assumed. With a minimizer $y$ this is the usual $O(1/N)$ rate; it contains gradient descent
($g=0$) and the proximal point method ($f=0$). Lean: `ista_rate`.
[Beck, Theorem 10.21](book-index.html#Beck-theorem-10.21) states it for a minimizer and in finite dimension.

{{statement: ConvexAnalysis.ista_rate, variables}}

### FISTA: the accelerated rate

Take $t_0 = 1$, $t_{k+1} = \tfrac{1}{2}\left(1+\sqrt{1+4t_k^2}\right)$, $y_0 = x_0$ and

$$x_{k+1} = \operatorname{prox}_{g/L}\left(y_k - \tfrac1L \nabla f(y_k)\right), \qquad y_{k+1} = x_{k+1} + \frac{t_k - 1}{t_{k+1}}\,(x_{k+1}-x_k),$$

with $L>0$. If $x^\star$ minimizes $F$ and $g(x^\star)$ is finite, then

$$F(x_{N+1}) - F(x^\star) \le \frac{2L \Vert x_0 - x^\star\Vert^{2}}{(N+2)^{2}}.$$

Lean: `fista_rate_beckTeboulle`, the bound of [Beck, Theorem 10.34](book-index.html#Beck-theorem-10.34).
The same bound holds against every point $z$ with $g(z)$ finite, so no minimizer is needed
(`fista_rate_beckTeboulle_of_mem_dom`). Other momentum weights are covered by `fista_rate`.

### Strong convexity: a linear rate

Let $f$ be in addition $\mu$-strongly convex with $0<\mu\le L$, let $g(x_0)$ be finite, and use the constant
momentum $\beta = (1-\sqrt{\mu/L})/(1+\sqrt{\mu/L})$ in place of $(t_k-1)/t_{k+1}$. Then for every $z$ with
$g(z)$ finite

$$F(x_k) - F(z) \le \left(1-\sqrt{\mu/L}\right)^{k} \left( F(x_0) - F(z) + \tfrac{\mu}{2}\Vert x_0 - z\Vert^{2} \right).$$

The rate depends on the square root of the condition number. Lean: `vfista_sub_le`
([Beck, Theorem 10.42](book-index.html#Beck-theorem-10.42), where $z$ is a minimizer). A version with a strongly
convex $g$ is `vfista_sub_le_of_strongConvexFun`.

{{figure: rates}}

### Do the iterates converge?

A rate for the values says nothing about the points. Let $F$ have a minimizer.

- For a fixed step $0<\gamma<2/L$ the proximal gradient iterates converge weakly to a minimizer (the whole
  sequence), and in norm in finite dimension: `forwardBackward_exists_tendsto_toWeakSpace`
  ([BC, Corollary 28.9](book-index.html#BC-corollary-28.9)) and `forwardBackward_exists_tendsto`.
- The FISTA iterates $x_k$ and $y_k$ with step $1/L$ converge weakly to the same minimizer:
  `fista_exists_tendsto_toWeakSpace_beckTeboulle` for the momentum above
  ([BM, Theorem 6.1](book-index.html#BM-theorem-6.1), a result of 2025).

### Subgradient method with Polyak's step

Here $f$ is real valued, $C$ is convex, $u_k$ is a subgradient of $f + \iota_C$ at $x_k$ (where $\iota_C$ is $0$ on
$C$ and $+\infty$ outside), and $x_{k+1}$ is a nearest point of $C$ to $x_k - t_k u_k$. Assume that $x^\star$
minimizes $f$ on $C$ and that $t_k = (f(x_k)-f(x^\star))/\Vert u_k\Vert^2$ whenever $u_k\ne 0$. If
$\Vert u_k\Vert\le G$ for $k<N$ and $N>0$, then each best point $x_m$ among $x_0,\dots,x_{N-1}$ satisfies

$$f(x_m) - f(x^\star) \le \frac{G\, d(x_0, X^\star)}{\sqrt N},$$

where $X^\star$ is the set of minimizers. Lean: `projectedSubgradient_polyak_best_le`
([Beck, Theorem 8.13](book-index.html#Beck-theorem-8.13)). If moreover $C$ is closed, $f$ is convex and lower
semicontinuous on $C$, and $\Vert u_k\Vert\le G$ for all $k$, the iterates converge weakly to a minimizer
(`projectedSubgradient_polyak_exists_tendsto_toWeakSpace`;
[Beck, Theorem 8.17](book-index.html#Beck-theorem-8.17) is the finite-dimensional case).

### Frank–Wolfe (conditional gradient)

Let $f$ and $g \colon H\to\mathbb R$ be convex on $C$, $\nabla f$ be $L$-Lipschitz on $C$ ($L>0$), and let $\Omega$
bound the diameter of $C$. Each step picks $p_k \in C$ minimizing $\langle \nabla f(x_k), p\rangle + g(p)$ and sets
$x_{k+1} = x_k + t_k(p_k-x_k)$, where $t_k$ is $2/(k+2)$, the adaptive step, or an exact line search. With
$F=f+g$, for all $y\in C$ and $k\ge1$,

$$F(x_k) - F(y) \le \frac{2L\,\Omega^{2}}{k}.$$

The method needs a linear minimization instead of a projection. Lean: `condGrad_rate`
([Beck, Theorem 13.14](book-index.html#Beck-theorem-13.14), stated there for a minimizer $y$ and one step rule).
Without convexity of $f$, and with the adaptive or the exact line search step, the Frank–Wolfe gap tends to $0$
(`condGrad_tendsto_condGradGap_zero`).

## Splitting and ADMM

A set-valued operator $A$ is *monotone* if $\langle x-y, u-v\rangle \ge 0$ for $u \in Ax$, $v \in Ay$, and
*maximal* if no monotone operator has a larger graph. Its *resolvent* is $J_{\gamma A} = (\mathrm{Id}+\gamma A)^{-1}$.

### Forward–backward and Douglas–Rachford

Let $A$ and $B$ be maximal monotone, $\gamma>0$, $\rho_k\in[0,2]$ with $\sum_k \rho_k(2-\rho_k) = \infty$, and let
$0 \in Az+Bz$ for some $z$. The Douglas–Rachford iteration

$$x_{k+1} = x_k + \rho_k \left( J_{\gamma B}(2 J_{\gamma A}x_k - x_k) - J_{\gamma A}x_k \right)$$

converges weakly to some $x$, and the *shadow sequence* $J_{\gamma A}x_k$ converges weakly to $J_{\gamma A}x$, which
is a zero of $A+B$. It handles two nonsmooth terms through their resolvents only. Lean:
`IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`
([BC, Theorem 26.11](book-index.html#BC-theorem-26.11), with $A$ and $B$ exchanged); the case $A=\partial f$,
$B=\partial g$ is `douglasRachford_exists_tendsto_toWeakSpace`.

If $B$ is single valued with $\Vert Bx-By\Vert^2 \le L\,\langle Bx-By, x-y\rangle$ (cocoercive) and
$0<\gamma<2/L$, then $x_{k+1} = J_{\gamma A}(x_k - \gamma Bx_k)$ converges weakly to a zero of $A+B$, if there is
one. Lean: `IsMaximalMonotone.forwardBackward_exists_tendsto_toWeakSpace`
([BC, Theorem 26.14](book-index.html#BC-theorem-26.14)).

### Chambolle–Pock

For convex lower semicontinuous $f$ on $H$, $g$ on a second Hilbert space $G$, a bounded linear
$K\colon H\to G$, and $\tau,\sigma>0$ with $\tau\sigma\Vert K\Vert^2<1$,

$$x_{k+1} = \operatorname{prox}_{\tau f}(x_k - \tau K^{\dagger}y_k), \qquad y_{k+1} = \operatorname{prox}_{\sigma g^{*}}\left(y_k + \sigma K(2x_{k+1}-x_k)\right),$$

where $g^*$ is the convex conjugate. If a Kuhn–Tucker pair exists ($-K^\dagger y \in \partial f(x)$,
$y\in\partial g(Kx)$), then $(x_k, y_k)$ converges weakly to such a pair, which solves the problem and its dual with
equal values. Lean: `chambollePock_exists_tendsto_toWeakSpace` (the method of Chambolle and Pock with $\theta = 1$,
which they treat in finite dimension).

### ADMM

For $\min f(x)+g(z)$ subject to $Ax+Bz=c$, with convex $f$, $g$ (values in $[-\infty,+\infty]$), bounded linear $A$,
$B$ between Hilbert spaces and $\rho>0$, let the iterates satisfy

$$x_{k+1} \in \operatorname{argmin}_x\, f(x) + \tfrac\rho2 \Vert Ax+Bz_k-c+y_k/\rho\Vert^2,$$

$$z_{k+1} \in \operatorname{argmin}_z\, g(z) + \tfrac\rho2 \Vert Ax_{k+1}+Bz-c+y_k/\rho\Vert^2,$$

$$y_{k+1} = y_k+\rho\,(Ax_{k+1}+Bz_{k+1}-c).$$

If a Kuhn–Tucker point $(x^\star,z^\star,y^\star)$ exists, then the multipliers $y_k$ converge weakly to a Lagrange
multiplier, $Ax_k + Bz_k - c \to 0$, and $f(x_k)+g(z_k)$ tends to the optimal value. No lower semicontinuity is
assumed, and convergence of $x_k$, $z_k$ themselves is not claimed. Lean: `admm_exists_tendsto_toWeakSpace`.

The averages $\bar x$, $\bar z$ of the iterates $1,\dots,N+1$ have an ergodic $O(1/N)$ rate: for every
$\gamma\ge 2\Vert y^\star\Vert$ and

$$\delta = \frac{\rho\Vert B(z^\star-z_0)\Vert^2 + (\gamma+\Vert y_0\Vert)^2/\rho}{2(N+1)},$$

$$\left| f(\bar x)+g(\bar z) - f(x^\star) - g(z^\star) \right| \le \delta, \qquad \gamma\, \Vert A\bar x+B\bar z-c\Vert \le 2\delta.$$

Lean: `admm_average_le_and_le_and_mul_norm_le` ([Beck, Theorem 15.4](book-index.html#Beck-theorem-15.4), which
states the upper bound for the value and the bound for the residual).

## Line search, trust region, quasi-Newton, conjugate gradients

### Zoutendijk's theorem

A line search method takes $x_{k+1}=x_k+\alpha_k p_k$, $\alpha_k\ge0$, along descent directions
$\langle\nabla f(x_k),p_k\rangle<0$, with steps that satisfy the Wolfe conditions with constants $0<c_1$ and
$c_2<1$. If $f(x_k)$ is bounded below and $\nabla f$ is $L$-Lipschitz on the level set $\{f\le f(x_0)\}$, then

$$\sum_{k} \frac{\langle\nabla f(x_k),p_k\rangle^{2}}{\Vert p_k\Vert^{2}} < \infty.$$

It is the tool behind most global convergence proofs: if the angle between $p_k$ and $-\nabla f(x_k)$ stays away
from $90^\circ$, then $\nabla f(x_k)\to0$ (`tendsto_gradient_of_wolfeConditions`).
Lean: `summable_inner_sq_div_norm_sq_of_wolfeConditions`
([Nocedal–Wright, Theorem 3.2](book-index.html#NW-theorem-3.2)).

{{statement: ConvexAnalysis.summable_inner_sq_div_norm_sq_of_wolfeConditions, variables}}

### BFGS: global and superlinear convergence

In finite dimension, let $f$ be strongly convex with a Lipschitz gradient. Then BFGS from a symmetric positive
definite $B_0$, with $B_kp_k=-\nabla f(x_k)$ and Wolfe steps $\alpha_k>0$ ($0<c_1$, $c_2<1$), converges to the
unique minimizer. Lean: `bfgs_tendsto_of_strongConvexOn`, a special case of
[Nocedal–Wright, Theorem 6.5](book-index.html#NW-theorem-6.5) with bounds on the whole space.

Superlinear convergence of such iterates, $x_{k+1}-x^\star = o(\Vert x_k-x^\star\Vert)$, is `bfgs_isLittleO_sub`
([Theorem 6.6](book-index.html#NW-theorem-6.6), corrected). It assumes near $x^\star$ a Hessian with
$\Vert\nabla^2f(y)-\nabla^2f(x^\star)\Vert \le L\Vert y-x^\star\Vert$, $\nabla f(x^\star)=0$,
$\nabla^2f(x^\star)$ positive definite, $0\le c_1<1/2$, $0<c_2<1$, a line search that takes $\alpha_k=1$ whenever
that step satisfies the Wolfe conditions (for all large $k$), and $\sum_k\Vert x_k-x^\star\Vert^2<\infty$. The
printed theorem has weaker conditions on the line search and is false as stated; see [the findings](findings.html).

### Trust region methods

Let $m_k$ be the quadratic model at $x_k$ with a matrix $B_k$, $\Vert B_k\Vert\le\beta$, and let the radius
$\Delta_k$ follow the usual rule: quartered if the ratio $\rho_k$ of actual to predicted decrease is below $1/4$,
doubled (up to a maximum) if $\rho_k>3/4$ on the boundary; the step is taken if $\rho_k>\eta$. Assume $f$ bounded
below on the level set, $\nabla f$ Lipschitz on a neighborhood of it, steps with $\Vert p_k\Vert\le\gamma\Delta_k$
and a Cauchy-type decrease

$$m_k(0)-m_k(p_k)\ge c_1\Vert\nabla f(x_k)\Vert\min\left(\Delta_k, \Vert\nabla f(x_k)\Vert/\beta\right).$$

Then:

- for $0\le\eta<1/4$, $\liminf_k\Vert\nabla f(x_k)\Vert=0$: `IsTrustRegionRun.frequently_norm_lt`
  ([Nocedal–Wright, Theorem 4.5](book-index.html#NW-theorem-4.5));
- for $0<\eta<1/4$, $\nabla f(x_k)\to0$: `IsTrustRegionRun.tendsto_gradient`
  ([Theorem 4.6](book-index.html#NW-theorem-4.6)).

Both hold in every real Hilbert space. The exact solutions of the subproblem are characterized by the
Moré–Sorensen theorem, also in the library.

### Conjugate gradients: the Chebyshev bound

Let $H$ be finite dimensional, $A$ symmetric positive definite with eigenvalues in $[a,c]$, $a>0$, $\kappa=c/a$,
$Ax^\star=b$, and $\Vert z\Vert_A^2=\langle Az,z\rangle$. The conjugate gradient iterates satisfy

$$\Vert x_k-x^\star\Vert_A \le 2\left(\frac{\sqrt\kappa-1}{\sqrt\kappa+1}\right)^{k}\Vert x_0-x^\star\Vert_A .$$

Lean: `IsCGRun.inner_sub_le_chebyshev`, which states the squared form
([Nocedal–Wright, (5.36)](book-index.html#NW-formula-5.36)).

## Derivative-free and stochastic methods

### Pattern search

The method polls $f(x_k+\gamma_k p)$ for directions $p\in D_k$ and moves if the value falls by more than
$\rho(\gamma_k)$, without shrinking the step; otherwise it multiplies $\gamma_k$ by a factor at most $\theta<1$.
Assume: $\rho>0$ and nondecreasing on $(0,\infty)$ with $\rho(t)/t\to0$ as $t\downarrow0$; $f(x_k)$ bounded below;
$\nabla f$ uniformly continuous; either the expansion factors bounded above or the contraction factors bounded below
by a positive number; and each $D_k$ contains directions with lengths in $[\beta_{\min},\beta_{\max}]$,
$\beta_{\min}>0$, whose cosine measure is at least some $\delta>0$ (every $v\ne0$ has one of them at an angle with
cosine at least $\delta$). Then

$$\liminf_{k\to\infty}\Vert\nabla f(x_k)\Vert = 0.$$

Lean: `IsPatternSearchRun.frequently_norm_gradient_lt`, for [Nocedal–Wright, Algorithm 9.2], for which the book
states no convergence theorem. Without the condition on the factors it fails.

### Stochastic gradient method

On a probability space with a filtration $(\mathcal F_k)$, let $x_{k+1}=x_k-a\,g_k$ with a fixed step $a\ge0$,
where $x_0$ is $\mathcal F_0$-measurable, $g_k$ is $\mathcal F_{k+1}$-measurable and all are square integrable.
Assume $\nabla f$ is $L$-Lipschitz, and along the iterates, almost surely, with constants $c>0$, $\mu>0$:

- $2c\,(f(x_k)-f^\star)\le\Vert\nabla f(x_k)\Vert^2$ (Polyak–Łojasiewicz), where $f^\star$ is any real number for which this holds,
  typically $\min f$;
- $\mu\Vert\nabla f(x_k)\Vert^2\le \mathbb E[\langle\nabla f(x_k),g_k\rangle\mid\mathcal F_k]$;
- $\mathbb E[\Vert g_k\Vert^2\mid\mathcal F_k]\le M+M_G\Vert\nabla f(x_k)\Vert^2$.

If $aLM_G\le\mu$ and $ac\mu\le1$, then

$$\mathbb E f(x_k)-f^\star \le \frac{aLM}{2c\mu} + (1-ac\mu)^{k}\left(\mathbb E f(x_0)-f^\star-\frac{aLM}{2c\mu}\right).$$

Linear convergence up to a noise level proportional to the step. Lean:
`IsSGDSeq.integral_sub_le_of_polyakLojasiewicz_of_const`, after Bottou, Curtis and Nocedal (Theorem 4.6); the
condition $ac\mu\le1$ is a hypothesis here and cannot be dropped. With steps $\alpha_k=\beta/(\gamma+k)$ there is an $O(1/k)$ rate (`IsSGDSeq.integral_sub_le_div_of_polyakLojasiewicz`),
if $\gamma>0$, $M\ge0$, $\beta c\mu>1$ and the first step is small:

$$\alpha_0 L M_G \le \mu, \qquad \alpha_0 c \mu \le 1.$$

### Stochastic subgradient method: almost sure convergence

Let $f \colon H \to \mathbb{R}$ be strongly convex with minimizer $x^\star$, let $u_k$ be a subgradient of $f$ at $x_k$,
and let the steps satisfy $\alpha_k\ge0$, $\sum\alpha_k=\infty$ and $\sum\alpha_k^2<\infty$. Assume almost surely,
for constants $A, B\ge0$,

$$\langle u_k, x_k - x^\star\rangle \le \mathbb E[\langle g_k, x_k - x^\star\rangle \mid \mathcal F_k], \qquad \mathbb E[\Vert g_k\Vert^2 \mid \mathcal F_k] \le A\Vert x_k - x^\star\Vert^2 + B.$$

Then $x_k\to x^\star$ almost surely. Lean: `IsSGDSeq.ae_tendsto_of_strongConvexOn`.

## More in this topic

- All files of this topic: [Algorithms and their convergence](CONTENTS.md#algorithms-and-their-convergence).
- Examples: [lasso](Examples/Lasso.lean), [elastic net](Examples/ElasticNet.lean),
  [sparse least squares](Examples/SparseLeastSquares.lean), [matrix factorization](Examples/MatrixFactorization.lean).
- [Findings](findings.html): where printed statements about these methods are false or have gaps.
- Related topics: [proximal and monotone operators](topics/proximal-and-monotone-operators.html),
  [nonconvex analysis](topics/nonconvex-analysis.html),
  [Newton-type, interval and global methods](topics/newton-interval-global.html).
