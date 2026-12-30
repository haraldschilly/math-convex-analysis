<!-- description: First steps with the library: convex functions with values in [-∞, +∞], subgradients, conjugates and proximal points on the real line. -->

**The setting.** A function $f \colon \mathbb{R} \to [-\infty, +\infty]$, and four objects built from it: the
subdifferential, the conjugate and the proximal point,

$$\partial f(x) = \{ u : f(x) + (y - x) u \le f(y) \text{ for all } y \}, \qquad
f^{*}(u) = \sup_{x} \left( x u - f(x) \right),$$

$$\operatorname{prox}_{f}(x) = \operatorname{argmin}_{y} \left( f(y) + \tfrac{1}{2} (y - x)^2 \right),$$

where $\partial f(x)$ is defined at points with $f(x)$ finite.

**Theorems used.** `convexFun_coe_iff` connects Mathlib's convexity with the library's. `HasSubgradientAt.prox_eq`
finds a proximal point from a subgradient. `ConvexFun.lipschitzWith_prox` needs $f$ convex, lower semicontinuous and
never $-\infty$, and finite somewhere.

**Try.** Change the function $|x|$ or the point $3$ of the proximal point example: the new point $p$ has to satisfy
$x - p \in \partial f(p)$.
