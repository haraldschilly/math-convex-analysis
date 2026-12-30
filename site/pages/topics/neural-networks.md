<!--
title: Neural networks
description: Activation functions as proximity operators, Lipschitz bounds, equilibrium networks, backpropagation at kinks and interval bound propagation, as proved in Lean.
parent: topics/index.html
label: Neural networks
toc: yes
-->

# Neural networks

This topic applies convex analysis and monotone operator theory to layered networks. A *layer* is a map
$x \mapsto R(Wx + b)$ with a weight $W$ (a bounded linear map), a bias $b$ and an *activation* $R$; a network
composes finitely many layers. The results are about these functions; training is not treated here.

## Activations and Lipschitz bounds

### Activations are proximity operators

A function $\varphi \colon \mathbb{R} \to \mathbb{R}$ is the proximity operator of a proper, lower semicontinuous,
convex $f$ that is minimal at $0$ if and only if $\varphi$ is nondecreasing, $1$-Lipschitz and $\varphi(0) = 0$.
ReLU, $\tanh$ and soft thresholding are of this kind; the sigmoid is after subtracting $1/2$. So a layer is an
object of monotone operator theory. Lean: `isProxActivation_iff_real`, after
[Combettes–Pesquet, Proposition 2.3](book-index.html#CombettesPesquet2020a-proposition-2.3).

{{statement: ConvexAnalysis.isProxActivation_iff_real, variables}}

### A Lipschitz bound better than the product of the norms

Take $m$ layers with weights $W_0, \dots, W_{m-1}$ between real normed spaces. Let each activation but the last be
*$\alpha_k$-averaged* in the norm sense, $\Vert R_k x - R_k y - (1-\alpha_k)(x-y)\Vert \le \alpha_k \Vert x - y\Vert$
with $\alpha_k \in [0,1]$, and let the last one be $1$-Lipschitz. Then the network is $\theta$-Lipschitz for an
explicit $\theta$ built from the $\alpha_k$ and the norms of products of consecutive weights, with

$$\Vert W_{m-1} \cdots W_0 \Vert \le \theta \le \prod_{k < m} \Vert W_k \Vert .$$

For two layers $\theta = (1 - \alpha_0)\Vert W_1 W_0\Vert + \alpha_0 \Vert W_1\Vert\, \Vert W_0\Vert$. Proximity
operators are $\tfrac12$-averaged. Lean: `lipschitzWith_layeredNetwork` and
`norm_linearNetwork_le_networkLipschitzBound_le_prod`
([Combettes–Pesquet, Proposition 4.3](book-index.html#CombettesPesquet2020b-proposition-4.3)).

## Equilibrium networks

An equilibrium network has one layer and takes as its output a fixed point $z = R(Wz + c)$.

### The equilibrium exists and is unique

Let $H$ be a real Hilbert space, $R$ firmly nonexpansive (every proximity operator is), and let $I - W$ be
$m$-strongly monotone with $m > 0$: $m\Vert v\Vert^2 \le \langle (I-W)v, v\rangle$. Then for every $c$ there is
exactly one $z$ with $z = R(Wz + c)$. With $c = Ux + b$, the output $z$ is $\Vert U\Vert/m$-Lipschitz in the input
$x$. Lean: `existsUnique_isFixedPt_layer` and `lipschitzWith_of_forall_isFixedPt_layer`.

Weights of the form $W = (1-m)I - A^{\dagger}A + B - B^{\dagger}$ satisfy the condition for all $A$, $B$
(`mul_norm_sq_le_inner_sub_monDEQWeight_apply`, the monotone operator equilibrium networks of
[Winston and Kolter](book-index.html#WinstonKolter2020-proposition-1)).

### Backpropagation through the equilibrium

In addition let $R$ be differentiable at $W z(x_0) + U x_0 + b$ with derivative $D$, and let a loss $\ell$ have the
gradient $g$ at $z(x_0)$. If $v$ solves the backward equation $v = D^{\dagger}(W^{\dagger} v + g)$, then

$$\nabla (\ell \circ z)(x_0) = U^{\dagger} v .$$

The gradient costs one more fixed point, not a record of the forward iterations. Lean:
`hasGradientAt_comp_of_forall_isFixedPt_layer`
([Winston–Kolter, Theorem 2](book-index.html#WinstonKolter2020-theorem-2)).

## Backpropagation at kinks

### Backpropagation is correct almost everywhere

Let the scalar activations (one per neuron, between Euclidean spaces) be locally Lipschitz and differentiable
outside a countable set. Choose *any* number as "derivative" at each kink. Then for almost every input $x$ (Lebesgue
measure), the product of Jacobians that backpropagation computes is the derivative of the network at $x$. Lean:
`ae_hasFDerivAt_layeredNetwork_backprop`
([Berner–Elbrächter–Grohs–Jentzen, Theorem III.1](book-index.html#BernerElbrachterGrohsJentzen2019-theorem-III.1),
there for ReLU).

{{statement: ConvexAnalysis.ae_hasFDerivAt_layeredNetwork_backprop, variables}}

### At a kink it can leave Clarke's generalized gradient

The function $\operatorname{relu}(t) - \operatorname{relu}(-t)$ is $t$, so Clarke's generalized gradient at $0$ is
$\{1\}$. Backpropagation with $\operatorname{relu}'(0) = s$ returns $2s$, which lies in that set only for
$s = 1/2$. Lean: `two_mul_mem_clarkeSubdifferential_relu_sub_relu_neg_iff`.

### Conservative fields

Bolte and Pauwels explain what backpropagation computes. A *conservative field* $D$ of a locally Lipschitz $f$
assigns to each point a set, so that $(f \circ \gamma)'(t) = \langle v, \gamma'(t)\rangle$ for all
$v \in D(\gamma(t))$, for almost every $t$, along every absolutely continuous curve $\gamma$. The library also
requires nonempty values, a closed graph and local boundedness. Their definition does not imply local
boundedness; once it is added, the two definitions agree. In finite dimension, for almost every $x$ every
$v \in D(x)$ is the gradient of $f$ at $x$, and, for every $x$,

$$\partial_C f(x) \subseteq \operatorname{co} D(x).$$

Lean: `IsConservativeField.ae_hasGradientAt`
([Bolte–Pauwels, Theorem 1](book-index.html#BoltePauwels2021-theorem-1)) and
`IsConservativeField.clarkeSubdifferential_subset_convexHull`
([Corollary 1](book-index.html#BoltePauwels2021-corollary-1)). If each activation has a conservative field, the
Jacobian products of backpropagation form a conservative Jacobian of the network
(`isConservativeMap_backpropJacobians`).

## Verification

### Interval bound propagation is sound

For a layer $x \mapsto \tau(Ax + c)$ with a matrix $A$ and nondecreasing activations applied entry by entry, and
$x$ in a box $l \le x \le u$,

$$\tau(A^{+} l + A^{-} u + c) \;\le\; \tau(Ax + c) \;\le\; \tau(A^{+} u + A^{-} l + c),$$

where $A^{+} = \max(A, 0)$ and $A^{-} = \min(A, 0)$, entry by entry. Applied layer by layer this encloses the
output of the network, which is how one certifies that a classification cannot change within a box. Lean:
`matrixNetwork_mem_ibp`. The same file checks a small ReLU classifier with exact rational arithmetic.

## More in this topic

- All files of this topic: [Neural networks](CONTENTS.md#neural-networks).
- [Findings](findings.html): among them statements about conservative fields.
- Related topics: [proximal and monotone operators](topics/proximal-and-monotone-operators.html),
  [nonsmooth analysis](topics/nonsmooth-analysis.html), [fixed points and games](topics/fixed-points-and-games.html).
