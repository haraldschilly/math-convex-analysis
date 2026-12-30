<!--
title: Nonconvex analysis
description: Limiting subdifferentials, the Kurdyka–Łojasiewicz property, semialgebraic functions and convergence of descent methods, as proved in Lean.
parent: topics/index.html
label: Nonconvex analysis
toc: yes
-->

# Nonconvex analysis

This topic is about first-order methods on nonconvex problems: what a critical point is when there is no gradient,
and why a bounded sequence of iterates converges to one. The answer used here is the Kurdyka–Łojasiewicz (KL)
property, which every semialgebraic function on a finite-dimensional space has. $H$ is a real Hilbert space and
$f \colon H \to [-\infty, +\infty]$.

A vector $u$ is a *Fréchet subgradient* of $f$ at $x$ if $f(x)$ is finite and
$f(y) \ge f(x) + \langle y - x, u \rangle - o(\Vert y - x\Vert)$ as $y \to x$. The *limiting subdifferential*
$\partial_L f(x)$ collects the limits of Fréchet subgradients $u_k$ at points $x_k \to x$ with $f(x_k) \to f(x)$
(limits in norm). A point with $0 \in \partial_L f(x)$ is *critical*.

{{figure: deps-nonconvex}}

## Subdifferentials

### Relation to Clarke's generalized gradient

If $H$ is finite dimensional and $f \colon H \to \mathbb{R}$ is Lipschitz near $x$, then

$$\partial_C f(x) = \operatorname{co}\, \partial_L f(x).$$

So the limiting subdifferential is the finer of the two. Lean:
`clarkeSubdifferential_eq_convexHull_limitingSubdifferential`
([Rockafellar–Wets, Theorem 9.61](book-index.html#RW-theorem-9.61)).

{{figure: clarke-limiting}}

### Chain rule

If $F \colon H \to K$ is continuously differentiable at $x$ with surjective derivative, $K$ a second Hilbert space,
then for every $g \colon K \to [-\infty, +\infty]$

$$\partial_L (g \circ F)(x) = F'(x)^{\dagger}\, \partial_L g(F(x)).$$

It computes subdifferentials of composite functions without any convexity. Lean:
`limitingSubdifferential_comp_of_surjective` ([Rockafellar–Wets, Exercise 10.7](book-index.html#RW-exercise-10.7)).

## Semialgebraic functions and the KL property

### The Tarski–Seidenberg theorem

A set in a real vector space is *semialgebraic* if membership is decided by the signs of finitely many polynomial
functions. The image of a semialgebraic set under a linear map into a finite-dimensional space is semialgebraic.
Hence sets and functions described with quantifiers over such spaces are semialgebraic; the library has a tactic,
`semialg`, that proves this from the formula. Lean: `IsSemialgebraic.image_linearMap`.

### Semialgebraic functions have the KL property

The function $f$ has the *KL exponent* $\theta$ at $z$ if $\partial_L f(z) \neq \emptyset$ and, for some $c > 0$,

$$\left( f(x) - f(z) \right)^{\theta} \le c\, \Vert u \Vert \qquad \text{for all } u \in \partial_L f(x)$$

and all $x$ near $z$ with $f(z) < f(x) < f(z) + \eta$, for some $\eta > 0$. Let $H$ be finite dimensional and $f$ semialgebraic (its
epigraph is). Then at every $z$ with $\partial_L f(z) \ne \emptyset$ there is an exponent $\theta = 1 - 1/N$ with a
positive integer $N$; in particular $f$ is a KL function. Lower semicontinuity is not needed, and $N$ is not
computed. Lean: `IsSemialgebraicEReal.exists_hasKLExponentAt_one_sub_inv` and `IsSemialgebraicEReal.isKLFunction`
([Bolte–Sabach–Teboulle, Theorem 5.1](book-index.html#BolteSabachTeboulle2014-theorem-5.1)).

{{statement: ConvexAnalysis.IsSemialgebraicEReal.isKLFunction, variables}}

## Convergence of descent methods

### The abstract convergence theorem

Let $H$ be finite dimensional, $f > -\infty$ a KL function and $(x_k)$ a bounded sequence with, for constants
$a > 0$ and $b$:

- sufficient decrease: $f(x_{k+1}) + a \Vert x_{k+1} - x_k \Vert^2 \le f(x_k)$;
- relative error: some $w \in \partial_L f(x_{k+1})$ has $\Vert w\Vert \le b \Vert x_{k+1} - x_k\Vert$;
- continuity: if a subsequence tends to $z$, its values tend to $f(z)$.

Then $\sum_k \Vert x_{k+1} - x_k \Vert < \infty$ and the whole sequence converges to a critical point. Any method
with these properties is covered. Lean: `IsKLFunction.exists_tendsto_of_descent`, after Attouch, Bolte and Svaiter.

{{statement: ConvexAnalysis.IsKLFunction.exists_tendsto_of_descent, variables}}

### Rates from the exponent

Let the sequence satisfy the first two conditions with $a, b > 0$, let a subsequence tend to $z$ with its values,
and let $f$ have the KL exponent $\theta \in [0, 1)$ at $z$. Then

- $\theta = 0$: $x_k = z$ after finitely many steps;
- $\theta \le 1/2$: linear convergence, $f(x_k) - f(z) = O(q^{2k})$ and $\Vert x_k - z\Vert = O(q^k)$ with $q < 1$;
- $\theta > 1/2$: $f(x_k) - f(z) = O\left(k^{-1/(2\theta - 1)}\right)$ and $\Vert x_k - z\Vert = O\left(k^{-(1-\theta)/(2\theta-1)}\right)$.

Lean: `IsDescentSeqTo.rates`, part of
[Frankel–Garrigos–Peypouquet, Theorem 4](book-index.html#FrankelGarrigosPeypouquet2015-theorem-4). Versions with
explicit constants are in the same file.

### Proximal gradient and PALM for semialgebraic problems

Let $H$ be finite dimensional, $f \colon H \to \mathbb{R}$ semialgebraic with an $L$-Lipschitz gradient,
$g \colon H \to (-\infty, +\infty]$ semialgebraic, lower semicontinuous and somewhere finite, neither of them
convex. Let $x_{k+1}$ be a minimizer of the proximal subproblem of $\gamma_k g$ at $x_k - \gamma_k \nabla f(x_k)$,
with $\gamma_k \in [\gamma_0, \gamma_1]$, $\gamma_0 > 0$ and $\gamma_1 L < 1$. Then every **bounded** sequence of
iterates converges to a critical point of $f + g$, has finite length, and converges at least at a polynomial rate
of unknown order. Lean: `proxGrad_exists_tendsto_of_isSemialgebraic`
([Attouch–Bolte–Svaiter, Theorem 5.1](book-index.html#AttouchBolteSvaiter2013-theorem-5.1)).

The same holds for PALM (proximal alternating linearized minimization) on $f(x) + g(y) + \Phi(x,y)$, with $x$ and
$y$ in finite-dimensional spaces. Here $f$ and $g$ are semialgebraic, lower semicontinuous and proper, $\Phi$ is
semialgebraic with a gradient that is Lipschitz on bounded sets, and the partial gradients $\nabla_x\Phi(\cdot,y)$
and $\nabla_y\Phi(x,\cdot)$ are Lipschitz with constants $L_1(y)$ and $L_2(x)$. The step sizes $s_k$ for $x$ and $t_k$
for $y$ lie in $[\tau_0,\tau_1]$ with $\tau_0>0$, and for one $\kappa>1$

$$\kappa\, s_k L_1(y_k) \le 1, \qquad \kappa\, t_k L_2(x_{k+1}) \le 1.$$

Lean: `palm_exists_tendsto_of_isSemialgebraic`
([Bolte–Sabach–Teboulle, Theorem 3.1](book-index.html#BolteSabachTeboulle2014-theorem-3.1)). Boundedness is a
separate question; `proxGrad_isBounded_range` and `palm_isBounded_range` give conditions for it.

## Linear rates for concrete problems

### ISTA for the lasso

For every linear map $A$ from $\mathbb{R}^n$ into a Hilbert space, injective or not, every $b$, $\mu \ge 0$,
$\gamma > 0$ with $\gamma \Vert A \Vert^2 < 2$ and every start, the iterates of ISTA (soft thresholding) converge to a
minimizer $w$ of $F(x) = \tfrac12 \Vert A x - b\Vert^2 + \mu \Vert x\Vert_1$, with

$$\Vert x_k - w\Vert \le C q^k, \qquad F(x_k) - F(w) \le C q^{2k} \qquad (q < 1).$$

No strong convexity is assumed. $C$ and $q$ are not explicit and may depend on the start. Lean:
`ista_exists_forall_le_pow`, a variant of
[Bolte et al., Theorem 25](book-index.html#BolteNguyenPeypouquetSuter2017-theorem-25).

### Iterative hard thresholding

Let $x_{k+1}$ be a nearest vector with at most $s$ nonzero entries to $x_k - \gamma_k A^{\dagger}(Ax_k - b)$, with
$\gamma_k \in [\gamma_0, \gamma_1]$, $\gamma_0 > 0$, $\gamma_1 \Vert A\Vert^2 < 1$. Then $x_k$ converges linearly to
a local minimizer $w$ of $\tfrac12\Vert Ax - b\Vert^2$ over such vectors. If $w$ has fewer than $s$ nonzero entries,
it is a global minimizer over all of $\mathbb{R}^n$. No condition on the matrix is needed. Lean:
`iterativeHardThresholding_exists_forall_le_pow`.

## More in this topic

- All files of this topic: [Nonconvex analysis](CONTENTS.md#nonconvex-analysis), including KL calculus,
  Hoffman's error bound and polyhedral functions.
- Examples: [sparse least squares](Examples/SparseLeastSquares.lean),
  [matrix factorization](Examples/MatrixFactorization.lean).
- [Findings](findings.html): where printed statements are false or have gaps.
- Related topics: [algorithms](topics/algorithms.html), [nonsmooth analysis](topics/nonsmooth-analysis.html),
  [neural networks](topics/neural-networks.html).
