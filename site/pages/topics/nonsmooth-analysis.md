<!--
title: Nonsmooth analysis
description: Ekeland's variational principle, Clarke's generalized gradient and its calculus, multiplier rules and inverse function theorems for Lipschitz data, as proved in Lean.
parent: topics/index.html
label: Nonsmooth analysis
toc: yes
-->

# Nonsmooth analysis

This topic is about functions and sets without derivatives: locally Lipschitz functions and maps, and arbitrary
sets. The main tool is Clarke's generalized gradient. Here $H$ is a real Hilbert space. Much of the calculus is also
proved in normed spaces, with the generalized gradient as a set of linear functionals.

For $f$ Lipschitz near $x$, Clarke's *generalized directional derivative* and *generalized gradient* are

$$f^{\circ}(x; v) = \limsup_{y \to x,\; t \downarrow 0} \frac{f(y + t v) - f(y)}{t}, \qquad \partial_C f(x) = \{ u \in H : \langle v, u \rangle \le f^{\circ}(x; v) \text{ for all } v \}.$$

The set $\partial_C f(x)$ is nonempty, convex, closed, and bounded by a local Lipschitz constant of $f$
(`nonempty_clarkeSubdifferential`, `norm_le_of_mem_clarkeSubdifferential`), and $f^{\circ}(x; v)$ is the largest
$\langle v, u \rangle$ over it (`exists_mem_clarkeSubdifferential_inner_eq`). For a convex continuous $f$ it is the
subdifferential of convex analysis.

## Variational principle

### Ekeland's variational principle

Let $X$ be a complete metric space and $f \colon X \to [-\infty, +\infty]$ lower semicontinuous and bounded below by a
real number, $f(x_0) < +\infty$ and $k > 0$. Then there is $w$ with

$$f(w) + k\, d(w, x_0) \le f(x_0), \qquad f(w) < f(x) + k\, d(x, w) \quad \text{for all } x \ne w.$$

An approximate minimizer exists although a minimizer may not. The principle also gives Caristi's fixed point theorem
and characterizes completeness. Lean: `exists_forall_lt_add_mul_dist`.

In the strong form, $f(x_0)$ is also finite and at most $\inf f+\varepsilon$. Then for every $l>0$ one can take
$k=\varepsilon/l$ and has in addition $d(w,x_0)\le l$: `exists_dist_le_forall_lt_add_mul_dist`
([BC, Theorem 1.46](book-index.html#BC-theorem-1.46)).

{{statement: ConvexAnalysis.exists_forall_lt_add_mul_dist, variables}}

## The generalized gradient and its calculus

### Limits of gradients

Let $H$ be finite dimensional, $f$ Lipschitz near $x$ and $S$ any set of measure zero. By Rademacher's theorem $f$
is differentiable almost everywhere near $x$, and

$$\partial_C f(x) = \operatorname{co} \{ \lim_k \nabla f(x_k) : x_k \to x,\ x_k \notin S,\ f \text{ differentiable at } x_k \}.$$

This is how the generalized gradient is computed in examples. Lean:
`clarkeSubdifferential_eq_convexHull_gradientLimits`, after Clarke's book, Chapter 2.

{{statement: ConvexAnalysis.clarkeSubdifferential_eq_convexHull_gradientLimits, variables}}

### Sum, chain and maximum rules

For $f$, $g$ Lipschitz near $x$,

$$\partial_C (f + g)(x) \subseteq \partial_C f(x) + \partial_C g(x),$$

and for a second Hilbert space $K$, $G \colon H \to K$ strictly differentiable at $x$ and $f \colon K \to \mathbb{R}$ Lipschitz near $G(x)$,

$$\partial_C (f \circ G)(x) \subseteq G'(x)^{\dagger}\, \partial_C f(G(x)).$$

For finitely many $f_i$ Lipschitz near $x$, the set $\partial_C (\max_i f_i)(x)$ lies in the convex hull of the
$\partial_C f_i(x)$ of the functions that attain the maximum at $x$. In general these are inclusions, not equations.
Equality holds in the sum and maximum rules if the functions are *regular* (the ordinary directional derivative
exists and equals $f^{\circ}$), and in the chain rule for instance if $G'(x)$ is surjective. Lean:
`clarkeSubdifferential_add_subset`, `clarkeSubdifferential_comp_subset_of_hasStrictFDerivAt` and
`clarkeSubdifferential_iSup_subset`, the last part of
[Clarke, Proposition 2.3.12](book-index.html#Clarke-proposition-2.3.12).

### Lebourg's mean value theorem

If $f$ is Lipschitz near every point of the segment $[x, y]$, then there are $z$ in the open segment and
$u \in \partial_C f(z)$ with

$$f(y) - f(x) = \langle y - x, u \rangle.$$

It replaces the mean value theorem where there is no gradient. Lean: `exists_mem_clarkeSubdifferential_sub_eq_inner`.

## Optimality conditions

### Stationarity over a set

If $x \in C$ is a local minimizer over $C$ of $f$, which is Lipschitz on a neighborhood of $x$, then

$$0 \in \partial_C f(x) + N_C(x),$$

where $N_C(x)$ is Clarke's normal cone, defined for every set $C$. Lean:
`IsLocalMinOn.zero_mem_clarkeSubdifferential_add_clarkeNormalCone`.

### Multiplier rule for Lipschitz data

Let $x$ be a local minimizer of $f$ subject to finitely many $g_i \le 0$, $h_j = 0$ and $y \in C$, all functions
Lipschitz near $x$, and $C$ complete near $x$ (a closed set is). Then there are $\lambda \ge 0$, $r_i \ge 0$ with
$r_i g_i(x) = 0$, and $s_j$, with $\lambda^2 + \sum r_i^2 + \sum s_j^2 = 1$, such that

$$0 \in \lambda\, \partial_C f(x) + \sum_i r_i\, \partial_C g_i(x) + \sum_j s_j\, \partial_C h_j(x) + N_C(x).$$

These are the Fritz John conditions: `IsLocalMinOn.exists_fritzJohn`. Under a constraint qualification (no abnormal
multiplier) one can take $\lambda = 1$. It follows from Slater's condition if there are no equalities and $C$ and the
active $g_i$ are convex, and from the Mangasarian–Fromovitz condition, for example for strictly differentiable
constraints without a set constraint. Lean: `IsLocalMinOn.exists_kkt`. Clarke's book treats this in Sections 6.1
and 6.3.

### Exact penalization

Let $f$ be $K$-Lipschitz on $S$, let $C \subseteq S$ be nonempty and closed relative to $S$, and $k > K$. Then a
point of $S$ minimizes $f + k\, d_C$ over $S$ if and only if it lies in $C$ and minimizes $f$ over $C$. A constraint
can thus be moved into the objective without changing the solutions. Lean: `isMinOn_add_mul_infDist_iff`
([Clarke, Proposition 2.4.3](book-index.html#Clarke-proposition-2.4.3)).

## Inverse and solvability theorems

### Inverse function theorem for Lipschitz maps

Let $F \colon E \to G$ be Lipschitz near $x$ between finite-dimensional normed spaces, and let Clarke's
*generalized Jacobian* at $x$ (the convex hull of the limits of derivatives at nearby points) consist of bijective
linear maps only. Then $F$ is a homeomorphism from an open neighborhood of $x$ onto an open neighborhood of $F(x)$,
with a Lipschitz inverse. The convex hull cannot be dropped, as $t \mapsto |t|$ shows. Lean:
`exists_openPartialHomeomorph_of_bijective`
([Clarke, Theorem 7.1.1](book-index.html#Clarke-theorem-7.1.1)).

### The Lyusternik–Graves theorem

Let $h \colon E \to F$ be a map between Banach spaces that is strictly differentiable at $x$ with surjective
derivative. Then there is $m > 0$ such that for all $y$ near $x$ and all $q$ near $h(x)$ the equation $h(z) = q$ has a
solution with

$$\Vert z - y \Vert \le m\, \Vert h(y) - q \Vert .$$

This is metric regularity; it is the basis of multiplier rules for equality constraints. Lean:
`exists_eq_and_norm_sub_le_of_hasStrictFDerivAt`.

## More in this topic

- All files of this topic: [Nonsmooth analysis](CONTENTS.md#nonsmooth-analysis), including tangent cones,
  Rockafellar–Wets cone geometry, calm problems, value functions and Rademacher's theorem.
- [Findings](findings.html): where printed statements are false or have gaps.
- Related topics: [nonconvex analysis](topics/nonconvex-analysis.html), [duality](topics/duality.html),
  [neural networks](topics/neural-networks.html).
