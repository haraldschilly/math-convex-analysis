<!--
title: Convex functions and subdifferentials
description: Continuity, subgradients and their calculus, the Brøndsted–Rockafellar theorem and existence of minimizers, with their Lean names.
parent: topics/index.html
toc: yes
-->

# Convex functions and subdifferentials

A convex function may take the value $+\infty$ to encode a constraint, and it need not be differentiable. Its
derivative is replaced by a set of slopes, the subdifferential
$$\partial f(x) = \{ u \in H : f(y) \ge f(x) + \langle y - x, u \rangle \text{ for all } y \in H \},$$
defined where $f(x)$ is finite and empty elsewhere. Below, $H$ and $K$ are real Hilbert spaces and
$f \colon H \to [-\infty, +\infty]$. *Convex* means that the epigraph is convex, *proper* that $f$ never takes the value
$-\infty$ and is not identically $+\infty$, and *lsc* lower semicontinuous. The notation is explained in
[how to read a statement](reading.html).

{{figure: subgradients}}

## Fermat's rule

For every proper $f$, convex or not, and every $x \in H$,
$$x \text{ minimizes } f \iff 0 \in \partial f(x).$$

It turns minimization into an inclusion. The calculus below splits that inclusion into parts.

Lean: `IsProper.zero_mem_subdifferential_iff`. Book: [BC, Theorem 16.3](book-index.html#BC-theorem-16.3).

## Continuity

Let $E$ be a real normed space and $f \colon E \to [-\infty, +\infty]$ convex. If $f$ is bounded above by a real number
near $x$, then $f$ is continuous at $x$. If $E$ is complete and $f$ is lsc on $\operatorname{int} \operatorname{dom} f$,
then $f$ is continuous at every point of $\operatorname{int} \operatorname{dom} f$.

So one bound near a point is enough, and this is the condition under which most sum rules and duality theorems are
stated. Bauschke and Combettes state the first result for proper functions on a Hilbert space.

Lean: `ConvexFun.continuousAt_of_eventually_le`, `ConvexFun.continuousAt_of_lowerSemicontinuous`. Book:
[BC, Theorem 8.38](book-index.html#BC-theorem-8.38), [BC, Corollary 8.39 (ii)](book-index.html#BC-corollary-8.39).

## Existence of subgradients

Let $f$ be convex and lsc on $\operatorname{int} \operatorname{dom} f$. At every
$x \in \operatorname{int} \operatorname{dom} f$ with $f(x) > -\infty$ the set $\partial f(x)$ is not empty:

{{statement: ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_lowerSemicontinuous, variables}}

The same holds at every point of the domain where $f$ is continuous and greater than $-\infty$. Bauschke and Combettes assume $f$
proper and lsc in the first statement and proper in the second.

Lean: `ConvexFun.nonempty_subdifferential_of_lowerSemicontinuous`,
`ConvexFun.nonempty_subdifferential_of_continuousAt`. Book:
[BC, Proposition 16.27](book-index.html#BC-proposition-16.27), [BC, Proposition 16.17](book-index.html#BC-proposition-16.17).

## Max formula

Let $f$ be convex, $f(x) > -\infty$ and $f$ bounded above near $x$. For $d \in H$ and $\alpha \in \mathbb{R}$,
$$\exists v \in \partial f(x) \colon \langle d, v \rangle \ge \alpha
\iff f(x) + t\alpha \le f(x + td) \text{ for all } t > 0.$$

In other words, the largest value of $\langle d, v \rangle$ over $\partial f(x)$ is attained and equals the one-sided
directional derivative of $f$ at $x$ in the direction $d$. The Lean statement is the equivalence above; it does not use
directional derivatives. Rockafellar states the result on $\mathbb{R}^n$ at points of the relative interior of the
domain.

Lean: `ConvexFun.exists_mem_subdifferential_le_inner_iff`. Book:
[R, Theorem 23.4](book-index.html#R-theorem-23.4), [BC, Theorem 17.18](book-index.html#BC-theorem-17.18).

## Sum and chain rule

Let $f \colon H \to [-\infty, +\infty]$ and $g \colon K \to [-\infty, +\infty]$ be convex and lsc, $A \colon H \to K$
bounded and linear, and $0 \in \operatorname{sri}(\operatorname{dom} g - A(\operatorname{dom} f))$. Then for all
$x \in H$
$$\partial (f + g \circ A)(x) = \partial f(x) + A^{\dagger} \partial g(Ax).$$

{{statement: ConvexAnalysis.subdifferential_add_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior, variables}}

Here $A^{\dagger}$ is the adjoint and $\operatorname{sri}$ the
[strong relative interior](reading.html#maps-convergence-interiors). With Fermat's rule it gives the optimality
condition for minimizing $f + g \circ A$. Bauschke and Combettes assume $f$ and $g$ proper.

Without lsc, the same identity holds if $g$ is continuous at a point $Ax_0 \in \operatorname{dom} g$ with
$x_0 \in \operatorname{dom} f$ (`subdifferential_add_comp_continuousLinearMap`). The case $K = H$, $A = \operatorname{Id}$
is the sum rule $\partial(f + g) = \partial f + \partial g$ (`subdifferential_add_of_zero_mem_strongRelativeInterior`,
and `subdifferential_add` under a continuity condition).

Lean: `subdifferential_add_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior`. Book:
[BC, Theorem 16.47 (i)](book-index.html#BC-theorem-16.47); for the sum rule,
[BC, Corollary 16.48 (i)](book-index.html#BC-corollary-16.48).

## Max rule

Let $f_1, \dots, f_m \colon H \to [-\infty, +\infty]$ be upper semicontinuous at $x$, and let those which are *active*
at $x$, that is $f_i(x) = F(x)$ for $F = \max_i f_i$, be convex. Then
$$\partial F(x) = \operatorname{conv} \bigcup_{i \text{ active}} \partial f_i(x).$$

The inactive functions need not be convex, and no closure is needed on the right.

Lean: `subdifferential_iSup_eq_convexHull`. Book: [BC, Theorem 18.5](book-index.html#BC-theorem-18.5), there for convex
functions continuous at $x$.

## Differentiable functions

If $f \colon H \to \mathbb{R}$ is convex and Fréchet differentiable at $x$, then $\partial f(x) = \{ \nabla f(x) \}$.

So results about subgradients apply to gradients without a change of notation.

Lean: `subdifferential_coe_eq_singleton_of_hasGradientAt`. Book:
[BC, Proposition 17.31](book-index.html#BC-proposition-17.31), there for Gâteaux differentiable functions with values
in $\left]-\infty, +\infty\right]$.

## Brøndsted–Rockafellar theorem

An $\varepsilon$-subgradient $u_0 \in \partial_{\varepsilon} f(x_0)$ satisfies the subgradient inequality up to an
error $\varepsilon$. Let $f$ be convex and lsc, $u_0 \in \partial_{\varepsilon} f(x_0)$ and $\mu > 0$. Then there are
$x$ and $u \in \partial f(x)$ with
$$\lVert x - x_0 \rVert \le \frac{\varepsilon}{\mu}, \quad \lVert u - u_0 \rVert \le \mu, \quad
f(x) + \mu \lVert x - x_0 \rVert \le f(x_0) + \langle x - x_0, u_0 \rangle.$$

Approximate subgradients are close to exact ones. From it follows that, if $f$ also never takes the
value $-\infty$, the points with $\partial f(x) \neq \emptyset$ are dense in $\operatorname{dom} f$.

Lean: `HasEpsSubgradientAt.exists_mem_subdifferential_norm_sub_le`. Book:
[BC, Theorem 16.58](book-index.html#BC-theorem-16.58).

## Existence of minimizers

Three statements, for convex lsc $f$:

- If some sublevel set $\{ x : f(x) \le \alpha \}$ with $\alpha \in \mathbb{R}$ is nonempty and bounded, then $f$ has a
  minimizer (`ConvexFun.exists_isMinOn_of_isBounded_setOf_le`;
  [BC, Theorem 11.10](book-index.html#BC-theorem-11.10), there for quasiconvex functions on a constraint set).
- If $H$ is finite-dimensional, $f$ is proper and the recession function
  $d \mapsto \sup_{x \in \operatorname{dom} f} \left( f(x + d) - f(x) \right)$ of $f$ is positive at every $d \neq 0$,
  then $f$ has a minimizer (`ConvexFun.exists_isMinOn_of_recessionFunction_pos`;
  [R, Theorem 27.2](book-index.html#R-theorem-27.2)).
- In a Banach space: if $f$ is proper, uniformly convex (for example strongly convex) and bounded below by a real
  number, then $f$ has exactly one minimizer (`UniformConvexFun.existsUnique_isMinOn_of_coe_le`).

The first uses weak compactness in place of compactness; the second is a condition on the growth of $f$ along rays. The
third applies for example to $f + \tfrac{1}{2} \lVert \cdot - x \rVert^2$ with $f$ bounded below, whose minimizer is a
proximal point.

## More in this topic

- All files, with what each one proves: [convex functions and subdifferentials](CONTENTS.md#convex-functions-and-subdifferentials).
- A worked example in Lean: [`Examples/ConvexFunctions.lean`](Examples/ConvexFunctions.lean); existence of solutions:
  [`Examples/ExistenceOfSolutions.lean`](Examples/ExistenceOfSolutions.lean).
- [Findings](findings.html) include entries on relative interiors and on the uniqueness of the antiderivative of a
  subdifferential.
- Related topics: [duality](topics/duality.html), [nonsmooth analysis](topics/nonsmooth-analysis.html).
