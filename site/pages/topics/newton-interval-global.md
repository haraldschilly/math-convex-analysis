<!--
title: Newton-type, interval and global methods
description: Newton's method, cubic regularization, interval existence tests, branch and bound, concave minimization and the complexity of global optimization, as proved in Lean.
parent: topics/index.html
label: Newton, interval, global
toc: yes
-->

# Newton-type, interval and global methods

This page covers three kinds of results. Newton-type methods solve $F(x) = 0$ with the help of derivatives.
Interval and radii polynomial tests prove that a solution exists in a given set. Global optimization looks for the
minimum of a function that need not be convex, and asks what can be certified about it.

Here $E$ and $G$ are real Banach spaces and $H$ is a real Hilbert space, unless a result says otherwise.
$F'(x)$ is the derivative of $F$ at $x$, a bounded linear map.

{{figure: deps-newton}}

## The Newton–Kantorovich theorem

Let $F \colon E \to G$ have the derivative $F'$ on a set $D$, with $F'(x_{0})$ invertible and

$$\Vert F'(x_{0})^{-1} \Vert \le \beta, \quad \Vert F'(x_{0})^{-1} F(x_{0}) \Vert \le \eta, \quad \Vert F'(x) - F'(y) \Vert \le L \Vert x - y \Vert \ (x, y \in D).$$

Assume $L \ge 0$, $h = \beta L \eta \le \tfrac{1}{2}$, and that $D$ contains the closed ball of radius
$t^{\ast} = 2\eta / (1 + \sqrt{1 - 2h})$ around $x_{0}$. Then every Newton iterate
$x_{k+1} = x_{k} - F'(x_{k})^{-1} F(x_{k})$ is defined and stays in that ball, and the iterates converge to a zero
$x^{\ast}$ of $F$ with

$$\Vert x^{\ast} - x_{k} \Vert \le \frac{2\, (2h)^{2^{k} - 1}\, \eta}{2^{k}}.$$

If $D$ is convex, $x^{\ast}$ is the only zero in $D$ within distance $t^{\ast}$ of $x_{0}$. No zero is assumed to
exist beforehand, which is why the theorem can turn an approximate solution into a proof of an exact one.

Lean: `newton_kantorovich`. It corresponds to
[Ortega–Rheinboldt, Theorem 12.6.2](book-index.html#OrtegaRheinboldt1970-theorem-12.6.2), stated there on
$\mathbb{R}^{n}$; the library has it on Banach spaces, with a larger region of uniqueness than the one written
above.

## Local quadratic convergence of Newton's method

Let $F \colon E \to E$ with $F(x^{\ast}) = 0$ have a derivative on a closed ball around $x^{\ast}$ that is
Lipschitz there, with $F'(x^{\ast})$ invertible. Then there are a radius $\rho > 0$ and a constant $C$ such that
from every $x_{0}$ within distance $\rho$ of $x^{\ast}$ the Newton iterates are defined, stay within that distance,
converge to $x^{\ast}$ and satisfy

$$\Vert x_{k+1} - x^{\ast} \Vert \le C\, \Vert x_{k} - x^{\ast} \Vert^{2}.$$

Lean: `exists_forall_newtonSeq_quadratic`, the rate of
[Nocedal–Wright, Theorem 11.2](book-index.html#NW-theorem-11.2) under a Lipschitz derivative.

For minimization, a related question is whether a line search accepts the full step. Let $f \colon H \to \mathbb{R}$
have a gradient near $x^{\ast}$ with $\nabla f(x^{\ast}) = 0$, let $\nabla f$ be differentiable at $x^{\ast}$ with a
derivative $A$ satisfying $\langle Az, z \rangle \ge \mu \Vert z \Vert^{2}$ for some $\mu > 0$, and let
$x_{k} \to x^{\ast}$ with directions $p_{k}$ such that $\nabla f(x_{k}) + A p_{k} = o(\Vert p_{k} \Vert)$. Then for
$0 \le c_{1} < \tfrac{1}{2}$ the step $1$ satisfies the Armijo condition
$f(x_{k} + p_{k}) \le f(x_{k}) + c_{1} \langle \nabla f(x_{k}), p_{k} \rangle$ for all large $k$.

Lean: `eventually_armijoCondition_one`,
[Nocedal–Wright, Theorem 3.6](book-index.html#NW-theorem-3.6). The book allows $c_{1} = \tfrac{1}{2}$, where the
statement fails; see the [findings](findings.html).

## Cubic regularization of Newton's method

Let $f \colon H \to \mathbb{R}$ be twice differentiable. A *cubic Newton step* $h$ at $x$ with parameter $M$ is a
solution of

$$\nabla f(x) + \nabla^{2} f(x)\, h + \tfrac{M}{2} \Vert h \Vert\, h = 0, \qquad \nabla^{2} f(x) + \tfrac{M}{2} \Vert h \Vert\, I \succeq 0.$$

For $M \ge 0$ and a symmetric Hessian these are exactly the global minimizers of the quadratic model of $f$ plus
$\tfrac{M}{6} \Vert h \Vert^{3}$ (`isMinOn_cubicModel_iff`).

Take $x_{k+1} = x_{k} + h_{k}$ with such steps and a fixed $M$. Assume the Hessian is $L$-Lipschitz on a set $S$
whose interior contains the level set $\lbrace f \le f(x_{0}) \rbrace$, that $0 \le L \le M$ and $M > 0$, and that
$f(x_{k}) \ge m$ for all $k$. Then for every $N$ some $k \le N$ satisfies, with
$\delta = 12\, (f(x_{0}) - m) / (M (N+1))$,

$$\Vert \nabla f(x_{k+1}) \Vert \le \frac{L+M}{2}\, \delta^{2/3}, \qquad \nabla^{2} f(x_{k+1}) \succeq - \frac{2L+M}{2}\, \delta^{1/3}\, I.$$

So the method gives a second-order guarantee on nonconvex problems.

Lean: `cubicNewton_rate`, [Nesterov, Theorem 4.1.1](book-index.html#Nesterov-theorem-4.1.1).

If $f$ is also convex and every point of the level set is within distance $R$ of a minimizer $x^{\ast}$, then

$$f(x_{k+1}) - f(x^{\ast}) \le \frac{9\, (L+M)\, R^{3}}{2\, (k+5)^{2}}.$$

Lean: `cubicNewton_rate_of_convexOn`, [Nesterov, Theorem 4.1.4](book-index.html#Nesterov-theorem-4.1.4).

## Interval tests: exactly one zero in a box

Let $X = [a, b]$ be a box in $\mathbb{R}^{n}$ and $f \colon \mathbb{R}^{n} \to \mathbb{R}^{n}$ continuous on $X$. Let
$\mathcal{A}$ be a set of matrices that *encloses the slopes* of $f$ on $X$: for all $x, y \in X$ some
$A \in \mathcal{A}$ has $f(x) - f(y) = A (x - y)$. For a matrix $Y$ and a point $x_{0} \in X$, the Krawczyk set is

$$K(X) = \lbrace x_{0} - Y f(x_{0}) + (I - YA)(x - x_{0}) : A \in \mathcal{A},\ x \in X \rbrace.$$

If $K(X)$ lies in the interior of $X$, then $f$ has exactly one zero in $X$. No invertibility is assumed. This is
the basic step by which interval methods prove that a computed box contains a solution.

{{statement: ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_subset_interior, variables}}

It corresponds to [Neumaier, Theorem 5.1.8](book-index.html#Neumaier1990-theorem-5.1.8). The library states it for
the exact set $K(X)$; a test computed with a larger interval enclosure follows.

The *interval Newton* test is the counterpart with the set
$N = \lbrace x_{0} - v : A v = f(x_{0}) \text{ for some } A \in \mathcal{A} \rbrace$: if $\mathcal{A}$ is compact,
convex, consists of invertible matrices and encloses the slopes, and $N \subseteq X$, then there is exactly one
zero in $X$ (`existsUnique_eq_zero_of_intervalNewton_subset`,
[Neumaier, Theorem 5.1.7](book-index.html#Neumaier1990-theorem-5.1.7)).

For concrete functions there are two tactics that run such tests with exact arithmetic inside Lean:
`dyadic_unique_zero` for statements like "there is exactly one $x \in [1, 2]$ with $x^{2} = 2$", and
`dyadic_bound` for bounds such as $x e^{-x} < 0.3679$ on $[0, 10]$.

{{figure: interval-newton}}

## The radii polynomial theorem

This is the infinite-dimensional relative used in computer-assisted proofs. Let $F \colon E \to G$ be a map between
normed spaces, real or complex, with $E$ complete, differentiable on the closed ball $B$ of radius $r$ around
$x_{0}$. Let $A \colon G \to E$ be an injective bounded linear map, an approximate inverse of $F'(x_{0})$, with

$$\Vert A F(x_{0}) \Vert \le Y, \qquad \Vert I - A F'(x) \Vert \le Z \ (x \in B), \qquad Z < 1, \qquad Y + Z r \le r.$$

Then $F$ has exactly one zero in $B$.

Lean: `existsUnique_eq_zero_of_radii_polynomial`. The reference is
[Day–Lessard–Mischaikow, Theorem 2.1](book-index.html#DLM2007-theorem-2.1), which is stated componentwise in a
weighted maximum norm. In such a norm and with the strict inequality $Y + Zr < r$ the library's theorem is a
special case of it; with $\le$, general Banach spaces and an $A$ that is only injective it goes further.

## Convergence of branch and bound

A *subdivision tree* splits the feasible set $D$: every node has a set, the sets of the children lie in that of the
parent and cover its feasible part. The method keeps a finite collection of nodes, always selects one with the least
lower bound $\beta$, evaluates $f$ at a feasible point of its set and replaces it by its children. A child may be
deleted only if all its feasible points are worse than the best value found so far.

Assume that every nested sequence of sets has diameter tending to $0$, that the bounds are valid, and that they are
*consistent*: along nodes whose diameters tend to $0$, $f(y) - \beta$ tends to $0$ for feasible points $y$ of the
nodes. If $D$ is compact and $f$ is lower semicontinuous on $D$, then $f$ has a minimizer $z$ on $D$, and the lower
bounds and the best values found both tend to $f(z)$. The nodes live in any pseudometric space.

{{statement: ConvexAnalysis.BranchAndBound.IsRun.exists_isMinOn_and_tendsto, variables}}

The related results of Horst and Tuy are
[Theorem IV.3](book-index.html#HT-theorem-IV.3) and [Proposition IV.3](book-index.html#HT-proposition-IV.3); the
library's form needs no monotonicity of the bounds. Under the same hypotheses the stopping test
"best value minus least bound $\le \varepsilon$" holds after finitely many steps, for every $\varepsilon > 0$
(`exists_incumbent_sub_bound_le`).

A concrete instance is the Lipschitz method. Let $f$ be $K$-Lipschitz in the maximum norm on a box $[a, b]$ in
$\mathbb{R}^{n}$. The method evaluates $f$ at the center $c$ of a box and halves the box along a longest side. Its
lower bound is

$$f(c) - \tfrac{K}{2} \cdot (\text{longest side}),$$

raised to the bound of the parent box if that is larger. The stopping test then holds after fewer than

$$\max\left(1, \left(\frac{K \Vert b - a \Vert_{\infty}}{\varepsilon}\right)^{n}\right)$$

steps (`exists_lt_incumbent_sub_lipschitzBound_le`).

## Convex underestimators: αBB

For a box $[l, u]$ in $\mathbb{R}^{n}$ and parameters $\alpha_{i} \ge 0$ let

$$\underline{f}(x) = f(x) + \sum_{i} \alpha_{i}\, (l_{i} - x_{i})(u_{i} - x_{i}).$$

Then $\underline{f} \le f$ on the box (`alphaBB_le`), and the gap is at most
$\sum_{i} \alpha_{i} (u_{i} - l_{i})^{2} / 4$ (`sub_alphaBB_le`). If $f$ is twice differentiable on a convex set and
$f''(x)[v, v] + 2 \sum_{i} \alpha_{i} v_{i}^{2} \ge 0$ there, $\underline{f}$ is convex on that set
(`convexOn_alphaBB`). These bounds give a convergent branch and bound method; the library also derives valid
parameters from an interval Hessian.

## Concave minimization and d.c. programs

A concave function that is lower semicontinuous on a nonempty compact convex set $K$ of a Hausdorff locally convex
space attains its minimum over $K$ at an extreme point of $K$.

Lean: `ConcaveOn.exists_mem_extremePoints_isMinOn`,
[Horst–Tuy, Theorem I.1](book-index.html#HT-theorem-I.1). The semicontinuity cannot be dropped: on the closed unit
disk there is a concave function with no minimum at all
(`exists_concaveOn_closedBall_forall_not_isMinOn`; see the [findings](findings.html)).

For a difference $g - h$, let $g, h \colon H \to [-\infty, +\infty]$, with $h$ proper, convex and lower
semicontinuous, and $g$ arbitrary. *Toland–Singer duality* states

$$\inf_{x \in \operatorname{dom} g} \bigl( g(x) - h(x) \bigr) = \inf_{v \in \operatorname{dom} h^{\ast}} \bigl( h^{\ast}(v) - g^{\ast}(v) \bigr),$$

where $\operatorname{dom} g = \lbrace g < +\infty \rbrace$.

Lean: `iInf_sub_eq_iInf_fenchelConjugate_sub`,
[Bauschke–Combettes, Corollary 14.20](book-index.html#BC-corollary-14.20), where $g$ is assumed convex, lower
semicontinuous and proper.

There is also an exact test for global optimality. Let $h$ be convex and lower semicontinuous, and $g(x)$, $h(x)$
finite. Then $x$ minimizes $g - h$ on $\operatorname{dom} g$ if and only if
$\partial_{\varepsilon} h(x) \subseteq \partial_{\varepsilon} g(x)$ for every $\varepsilon > 0$, where
$\partial_{\varepsilon}$ is the set of $\varepsilon$-subgradients (Hiriart-Urruty's condition,
`isMinOn_sub_iff_epsSubdifferential_subset`).

## How many evaluations does global optimization need?

Consider functions $f$ that are $L$-Lipschitz on $[0, 1]^{n}$ in the maximum norm, and deterministic methods that
choose each query from the values seen before and then answer with a point $\hat{x}$ of the box. The goal is
$f(\hat{x}) < \min f + \varepsilon$. For $n \ge 1$ and $0 < \varepsilon \le L/2$, the least number of queries with
which some method reaches the goal for every such $f$ is exactly

$$\left( \left\lfloor \frac{L}{2\varepsilon} \right\rfloor + 1 \right)^{n}.$$

A uniform grid attains it, and no adaptive method does better.

{{statement: ConvexAnalysis.ZeroOrder.isLeast_pow_of_two_mul_le_mem_Icc, variables}}

This sharpens [Nesterov, Theorem 1.1.2](book-index.html#Nesterov-theorem-1.1.2), a lower bound of the form
$\lfloor L / (2 \varepsilon) \rfloor^{n}$. In the form of an optimal worst-case error the value is classical
(Sukharev, Novak).

## More in this topic

- All files of this topic: [Newton-type methods, interval methods and global optimization](CONTENTS.md#newton-type-methods-interval-methods-and-global-optimization).
- Examples: [global optimization](Examples/GlobalOptimization.lean),
  [a nonlinear program](Examples/NonlinearProgram.lean).
- [Findings](findings.html): among them points of Horst–Tuy, Nocedal–Wright and Neumaier.
- Related topics: [algorithms and their convergence](topics/algorithms.html),
  [duality](topics/duality.html), [nonconvex analysis](topics/nonconvex-analysis.html).
