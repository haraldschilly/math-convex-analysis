<!-- description: A strongly convex elastic net problem solved by proximal gradient steps, with and without momentum, with linear rates. -->

**The problem.**

$$\min_{x \in \mathbb{R}^2} F(x) = \tfrac{1}{2} \|A x - b\|^2 + \tfrac{1}{2} \|x\|^2 + 2 \left( |x_0| + |x_1| \right),$$

split into $f(x) = \tfrac{1}{2} \|A x - b\|^2 + \tfrac{1}{2} \|x\|^2$, which is $1$-strongly convex with a $9$-Lipschitz
gradient, and $g(x) = 2 (|x_0| + |x_1|)$. The solution is $x^{\star} = (0, 5/6)$.

**Theorems that do the work.** For $\mu$-strongly convex $f$ with $L$-Lipschitz gradient, $g$ proper, lower
semicontinuous and convex, and step $1/L$: `ista_sub_le_pow_of_strongConvexOn` has the factor $1 - \mu/L$ for the
values, `ista_norm_sub_sq_le_of_strongConvexOn` for the squared distance. With the momentum
$(1 - \sqrt{\mu/L}) / (1 + \sqrt{\mu/L})$, `vfista_sub_le` and `vfista_norm_sq_le` have the factor
$1 - \sqrt{\mu/L}$, for $0 < \mu \le L$.

| | factor | bound for $F(x_k) - F(x^{\star})$ |
|---|---|---|
| proximal gradient | $8/9$ | $\tfrac{25}{8} (8/9)^k$ for $k \ge 1$ |
| V-FISTA | $2/3$ | $\tfrac{175}{72} (2/3)^k$ |

**Try.** Change the weight of the ridge term: it is the modulus $\mu$, and it enters $L$, the solution and the factors.
