<!--
title: Proximal maps and monotone operators
description: Proximal points, the Moreau envelope, maximal monotonicity, resolvents, Minty's and Rockafellar's theorems, with their Lean names.
parent: topics/index.html
label: Proximal and monotone operators
toc: yes
-->

# Proximal maps and monotone operators

The *proximal map* of $f$ sends $x$ to the minimizer of
$$f(y) + \tfrac{1}{2} \lVert y - x \rVert^2.$$
It generalizes the projection onto a set and is the basic step of splitting methods. Behind it is the theory of
*monotone operators*: set-valued maps $T \colon H \to 2^H$ with $\langle x - y, u - v \rangle \ge 0$ whenever
$u \in Tx$ and $v \in Ty$. The subdifferential of a function is monotone. $T$ is *maximally monotone* if no monotone
operator has a strictly larger graph. Below, $H$ is a real Hilbert space, $\Gamma_0(H)$ the proper, lsc, convex
functions $H \to [-\infty, +\infty]$; in the Lean statements these are three hypotheses.

{{figure: deps-proximal}}

## Proximal points

Let $f \in \Gamma_0(H)$. For every $x$ the function above has exactly one minimizer $\operatorname{prox}_f x$, and
$$p = \operatorname{prox}_f x \iff x - p \in \partial f(p).$$
Moreover $\operatorname{prox}_f$ is firmly nonexpansive:
$$\lVert \operatorname{prox}_f x - \operatorname{prox}_f y \rVert^2 \le
\langle \operatorname{prox}_f x - \operatorname{prox}_f y, x - y \rangle.$$

The equivalence turns a minimization into an inclusion. Firm nonexpansiveness is the property behind the convergence
proofs of proximal methods.

Lean: `ConvexFun.exists_isProxAt`, `IsProxAt.eq` (uniqueness), `ConvexFun.prox_eq_iff`, `ConvexFun.norm_prox_sub_prox_sq_le_inner`. Book:
[BC, Definition 12.23](book-index.html#BC-definition-12.23),
[BC, Proposition 16.44](book-index.html#BC-proposition-16.44),
[BC, Proposition 12.28](book-index.html#BC-proposition-12.28).

{{figure: soft-threshold}}

## Projection theorem

Let $C \subseteq H$ be nonempty, closed and convex, and $P_C = \operatorname{prox}_{\iota_C}$ its projection. Then
$$P_C x = p \iff p \in C \text{ and } \langle y - p, x - p \rangle \le 0 \text{ for all } y \in C.$$

It is the optimality condition of the nearest point, used throughout for constrained problems.

Lean: `Convex.prox_convexIndicator_eq_iff`. Book: [BC, Theorem 3.16](book-index.html#BC-theorem-3.16).

## Moreau decomposition

Let $f \in \Gamma_0(H)$ and $x \in H$. Then
$$\operatorname{prox}_f x + \operatorname{prox}_{f^{*}} x = x.$$

{{statement: ConvexAnalysis.ConvexFun.prox_add_prox_fenchelConjugate, variables}}

It computes the proximal map of $f^{*}$ from that of $f$. For a closed convex cone it is the decomposition of $x$ into
its projections onto the cone and onto the polar cone.

Lean: `ConvexFun.prox_add_prox_fenchelConjugate`. Book: [BC, Theorem 14.3](book-index.html#BC-theorem-14.3).

## Moreau envelope

For $\gamma > 0$ let $e_{\gamma} f(x) = \inf_y f(y) + \lVert y - x \rVert^2 / (2\gamma)$. If $f \in \Gamma_0(H)$, then
$e_{\gamma} f$ is real-valued and Fréchet differentiable with
$$\nabla e_{\gamma} f(x) = \frac{x - \operatorname{prox}_{\gamma f} x}{\gamma},$$
and this gradient is $\gamma^{-1}$-Lipschitz.

The envelope is a smooth function with the same minimizers as $f$; smoothing methods are built on it.

Lean: `ConvexFun.hasGradientAt_moreauEnvelope`, `ConvexFun.lipschitzWith_gradient_moreauEnvelope`,
`ConvexFun.isMinOn_moreauEnvelope_iff`. Book: [BC, Proposition 12.30](book-index.html#BC-proposition-12.30),
[BC, Proposition 17.5](book-index.html#BC-proposition-17.5).

{{figure: moreau}}

## Maximal monotonicity of the subdifferential

Let $f \in \Gamma_0(H)$. Then $\partial f$ is maximally monotone.

This is why results on monotone operators apply to convex minimization: $0 \in \partial f(x)$ is the problem of finding
a zero of a maximally monotone operator.

Lean: `ConvexFun.isMaximalMonotone_subdifferential`. Book:
[BC, Theorem 20.25](book-index.html#BC-theorem-20.25).

## Minty's theorem and the resolvent

A monotone operator $T$ on $H$ is maximally monotone if and only if for every $x \in H$ there is $p$ with
$x - p \in Tp$, that is, $\operatorname{ran}(\operatorname{Id} + T) = H$. For maximally monotone $T$ the point $p$ is
unique, and the *resolvent* $J_T \colon x \mapsto p$ is firmly nonexpansive on all of $H$.

{{statement: ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty, variables}}

So a set-valued operator is replaced by a single-valued map. For $T = \partial f$ the resolvent is
$\operatorname{prox}_f$. The zeros of $T$ are the fixed points of $J_T$, and if there is one, the iterates
$x_{k+1} = J_{\gamma T} x_k$ with a fixed $\gamma > 0$ converge weakly to a zero
(`IsMaximalMonotone.proximalPoint_exists_tendsto_toWeakSpace`;
[BC, Theorem 23.41](book-index.html#BC-theorem-23.41), which also allows variable steps).

Lean: `IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty`,
`IsMaximalMonotone.isFirmlyNonexpansive_resolventMap`. Book:
[BC, Theorem 21.1](book-index.html#BC-theorem-21.1), [BC, Corollary 23.11](book-index.html#BC-corollary-23.11).

## Sum of maximally monotone operators

Let $A$ and $B$ be maximally monotone with $0 \in \operatorname{sri}(\operatorname{dom} A - \operatorname{dom} B)$. Then
$A + B$ is maximally monotone.

A sum of maximally monotone operators need not be maximal; with this condition, results such as Minty's theorem apply
to $A + B$. It holds for example if $\operatorname{dom} A$ meets the interior of $\operatorname{dom} B$.

Lean: `IsMaximalMonotone.add_of_zero_mem_strongRelativeInterior`. Book:
[BC, Corollary 25.5 (v)](book-index.html#BC-corollary-25.5), which asks in addition that the domains be convex.

## Rockafellar's cyclic monotonicity theorem

An operator is *cyclically monotone* if $\sum_{i=1}^{n} \langle x_{i+1} - x_i, u_i \rangle \le 0$ for all $n$ and all
$u_i \in T x_i$, with $x_{n+1} = x_1$. It is *maximally cyclically
monotone* if no cyclically monotone operator has a strictly larger graph. An operator $T \colon H \to 2^H$ is maximally cyclically monotone if and only if
$T = \partial f$ for some $f \in \Gamma_0(H)$. And $f$ is determined up to a constant: if $f, g \in \Gamma_0(H)$ and
$\partial f(x) \subseteq \partial g(x)$ for all $x$, then $f = g + c$ for some $c \in \mathbb{R}$.

It characterizes which operators are subdifferentials.

Lean: `isMaximalCyclicallyMonotone_iff_exists_eq_subdifferential`,
`ConvexFun.exists_eq_add_const_of_subdifferential_subset`. Book:
[BC, Theorem 22.18](book-index.html#BC-theorem-22.18), [R, Theorem 24.9](book-index.html#R-theorem-24.9),
[BC, Proposition 22.19](book-index.html#BC-proposition-22.19), where $\partial f = \partial g$ is assumed.

## Minty–Browder theorem

Let $F \colon H \to H$ be monotone and *hemicontinuous* (continuous along segments, tested against the direction of the
segment), and coercive in the following sense: for some $x_0$ and every $r \in \mathbb{R}$, the set of $x$ with
$\langle F x, x - x_0 \rangle \le r \lVert x - x_0 \rVert$ is bounded. Then $F$ is surjective.

It solves monotone equations $Fx = u$ in infinite dimension, without compactness.

Lean: `surjective_of_monotone_of_coercive`. Book:
[Granas–Dugundji, Theorem (4.4.7)](book-index.html#GranasDugundji2003-theorem-4.4.7).

## More in this topic

- All files, with what each one proves: [proximal and monotone operators](CONTENTS.md#proximal-and-monotone-operators).
  It includes the calculus of proximal maps, polar cones, Yosida approximations and variational inequalities.
- Worked examples in Lean: [`Examples/ConvexFunctions.lean`](Examples/ConvexFunctions.lean) computes proximal points;
  [`Examples/Lasso.lean`](Examples/Lasso.lean) solves a problem with a proximal gradient method.
- [Findings](findings.html) include an entry on the uniqueness of the antiderivative and one on cyclic monotonicity of
  linear maps.
- Related topics: [algorithms](topics/algorithms.html), [fixed points and games](topics/fixed-points-and-games.html).
