<!--
title: Fixed points and games
description: The theorems of Brouwer, Schauder, Kakutani, Ky Fan and Nash and related results, with their Lean names.
parent: topics/index.html
toc: yes
-->

# Fixed points and games

A *fixed point* of a map $f$ is a point with $f(x) = x$, of a set-valued map $\Phi$ a point with $x \in \Phi(x)$.
Existence theorems of this kind give solutions of equations, of variational inequalities and equilibria of games. They
rest on compactness and convexity, not on contraction, and they need not say how to compute the point.

{{figure: deps-fixed-points}}

## Brouwer and Schauder

Let $C$ be a nonempty compact convex set in a real normed space and $f \colon C \to C$ continuous. Then $f$ has a fixed
point.

{{statement: ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex, variables}}

Brouwer's theorem is the finite-dimensional case. The library proves it first, by Milnor's analytic argument, and
Schauder's theorem from it. In a Hausdorff locally convex space the same statement is Tychonoff's theorem. The later
results on this page rest on these.

Lean: `exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional` (Brouwer),
`exists_isFixedPt_of_isCompact_of_convex` (Schauder),
`exists_isFixedPt_of_isCompact_of_convex_of_locallyConvexSpace` (Tychonoff). Book: the original papers; for Tychonoff
also [Granas–Dugundji, Theorem (7.1.10)](book-index.html#GranasDugundji2003-theorem-7.1.10).

## Kakutani–Fan–Glicksberg

Let $K$ be a nonempty compact convex set in a locally convex real topological vector space. Let $\Phi$ map each
$x \in K$ to a nonempty closed convex subset of $K$, and be upper hemicontinuous on $K$ (for every
open $V \supseteq \Phi(x)$, $\Phi(y) \subseteq V$ for all $y \in K$ near $x$). Then $x \in \Phi(x)$ for some
$x \in K$.

The space need not be Hausdorff. In a normed space the same holds for a map with nonempty convex values whose graph is
closed (Kakutani's theorem).

Lean: `exists_mem_self_of_upperHemicontinuousOn_of_locallyConvexSpace`, `exists_mem_self_of_isClosed_graph`. Book:
[Granas–Dugundji, Theorem (7.8.6)](book-index.html#GranasDugundji2003-theorem-7.8.6), there in a Hausdorff space.

## Ky Fan's KKM lemma

Let $a_i$, $i \in I$, be points of a real topological vector space and $F_i$ closed sets such that for every finite
$J \subseteq I$ the convex hull of $\{ a_i : i \in J \}$ lies in $\bigcup_{i \in J} F_i$. If one $F_i$ is compact, then
$\bigcap_{i \in I} F_i \neq \emptyset$.

The index set $I$ is arbitrary. The library proves the minimax inequality below with a
variant of the lemma, in which a compact convex set containing the points $a_i$, not one of the $F_i$, gives the common
point.

Lean: `IsKKMMap.iInter_nonempty_of_isCompact`. Book:
[Granas–Dugundji, Theorem (5.8.2)](book-index.html#GranasDugundji2003-theorem-5.8.2).

## Ky Fan's minimax inequality

Let $C$ be a nonempty compact convex set in a real topological vector space and $\varphi \colon C \times C \to
\mathbb{R}$, with $\varphi(x, \cdot)$ lower semicontinuous and $\varphi(\cdot, y)$ quasiconcave. If
$\varphi(x, x) \le c$ for all $x \in C$, then there is $y \in C$ with $\varphi(x, y) \le c$ for all $x \in C$.

{{statement: ConvexAnalysis.exists_forall_le_of_lowerSemicontinuousOn_of_quasiconcaveOn, variables}}

One choice of $\varphi$ gives a variational inequality, another a best approximation theorem.

Lean: `exists_forall_le_of_lowerSemicontinuousOn_of_quasiconcaveOn`. Book:
[Granas–Dugundji, Theorem (7.1.5)](book-index.html#GranasDugundji2003-theorem-7.1.5),
[Theorem (7.1.7)](book-index.html#GranasDugundji2003-theorem-7.1.7).

## Variational inequalities

Let $H$ be a real inner product space, $K \subseteq H$ nonempty, compact and convex, and $F \colon H \to H$ continuous
on $K$. Then there is $x \in K$ with
$$\langle F x, y - x \rangle \ge 0 \quad \text{for all } y \in K$$
(Hartman–Stampacchia).

With $F = \nabla f$ it is the first-order condition for minimizing $f$ over $K$. The library proves it from Ky Fan's
inequality; completeness of $H$ is not needed. Without compactness it holds for monotone hemicontinuous $F$ on a
nonempty bounded closed convex set of a Hilbert space (`exists_isVISolution_of_monotoneOn_of_isBounded`).

Lean: `exists_isVISolution_of_isCompact`. Book:
[Granas–Dugundji, Theorem (5.8.3)](book-index.html#GranasDugundji2003-theorem-5.8.3).

## Nash's theorem

Consider finitely many players, each with a finite nonempty set of pure strategies and a real payoff for every profile
of pure strategies. A *mixed strategy* is a probability vector on the pure strategies, and a player's expected payoff is
taken with all players choosing independently. Then there is a profile of mixed strategies from which no player can
raise their expected payoff by changing only their own strategy.

Lean: `exists_isNashEquilibrium`. It follows from Kakutani's theorem for the map of best responses. Book: Nash's
paper of 1950, as cited in the docstring.

## Nonlinear alternative of Leray and Schauder

Let $C$ be a convex set in a real normed space, $O$ open with $0 \in C \cap O$, $U = C \cap O$ and
$\bar{U} = C \cap \overline{U}$ its closure in $C$. Let $f$ be continuous on $\bar{U}$ with $f(\bar{U})$ in a compact
subset of $C$. Then $f$ has a fixed point in $\bar{U}$, or there are $x \in \bar{U} \setminus O$ and $t \in (0, 1)$
with $x = t f(x)$.

The map need not send $\bar{U}$ into itself: it is enough that $x = t f(x)$ has no solution on the boundary. Let $C$ be
convex with $0 \in C$, and let $f \colon C \to C$ be continuous and map bounded sets into compact subsets of $C$. Then a
bound on all solutions of $x = t f(x)$, $0 < t < 1$, already gives a fixed point (`exists_isFixedPt_of_isBounded_setOf_eq_smul`).

Lean: `exists_isFixedPt_or_exists_eq_smul`. Book:
[Granas–Dugundji, Theorem (6.5.2)](book-index.html#GranasDugundji2003-theorem-6.5.2).

## Poincaré–Miranda theorem

Let $f \colon [a, b] \to \mathbb{R}^n$ be continuous on a box $[a, b] \subset \mathbb{R}^n$ with $a_i \le b_i$, with $f_i \le 0$ on the face
$x_i = a_i$ and $f_i \ge 0$ on the face $x_i = b_i$ for every $i$. Then $f$ has a zero in the box.

It is the $n$-dimensional intermediate value theorem.

Lean: `exists_mem_Icc_eq_zero`. Book: the original papers of Poincaré and Miranda.

## More in this topic

- All files, with what each one proves: [fixed points and games](CONTENTS.md#fixed-points-and-games). It includes the
  theorem of Himmelberg, the hairy ball theorem and functions of eigenvalues and singular values of matrices.
- [Findings](findings.html) include an entry on the KKM lemma and Ky Fan's inequality without the Hausdorff property.
- Related topics: [proximal and monotone operators](topics/proximal-and-monotone-operators.html),
  [Newton-type, interval and global methods](topics/newton-interval-global.html).
