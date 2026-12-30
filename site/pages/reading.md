<!--
title: How to read a statement
description: One Lean statement of the library taken apart piece by piece, and a dictionary from the notation of convex analysis books to Lean names.
parent: topics/index.html
toc: yes
-->

# How to read a statement

Every theorem of the library is stated in the language of the proof assistant Lean 4. Lean checks the proof; you only
need to read the statement. This page takes one statement apart and then lists how the notation of the books is written
here.

## One statement

The theorem: let $H$ be a real Hilbert space and $f \colon H \to [-\infty, +\infty]$ convex. Suppose that $f$ is lower
semicontinuous on $\operatorname{int} \operatorname{dom} f$, that $x \in \operatorname{int} \operatorname{dom} f$ and
that $f(x) > -\infty$. Then $\partial f(x) \neq \emptyset$.

{{statement: ConvexAnalysis.ConvexFun.nonempty_subdifferential_of_lowerSemicontinuous, variables}}

The piece in front of the theorem, "variables in scope", declares objects that the statement may use:

- `H : Type*` is some set, of any size.
- `[NormedAddCommGroup H]` says that `H` is a normed abelian group (addition and norm), and
  `[InnerProductSpace ℝ H]` that it is a real vector space whose norm comes from an inner product.
- `[CompleteSpace H]` says that `H` is complete. With the two lines before, $H$ is a real Hilbert space.
- `f : H → EReal` is a function on $H$ with values in $[-\infty, +\infty]$, and `u x : H` are two points. A variable
  that the theorem does not use, such as `u` here, plays no part in it.

Then comes the theorem itself:

- `theorem ConvexFun.nonempty_subdifferential_of_lowerSemicontinuous` is its name. By convention the name describes
  the conclusion (here: the subdifferential is nonempty) and, after `of_`, a main hypothesis (here: lower
  semicontinuity). The part
  `ConvexFun.` says that it is about a convex function, and lets one write `hf.nonempty_…` for a proof `hf` of
  convexity.
- `(hf : ConvexFun f)` is a hypothesis: `hf` is the label, `ConvexFun f` the assertion that $f$ is convex.
- `(hlsc : LowerSemicontinuousOn f (interior (effectiveDomain f)))` is lower semicontinuity of $f$ on
  $\operatorname{int} \operatorname{dom} f$. Function application is written without parentheses and commas:
  `interior (effectiveDomain f)` is "the interior of the domain of `f`".
- `(hx : x ∈ interior (effectiveDomain f))` and `(hbot : ⊥ < f x)` are the last two hypotheses; `⊥` is $-\infty$.
- The colon after the last hypothesis starts the conclusion: `(subdifferential f x).Nonempty`, the set
  $\partial f(x)$ is not empty.
- The proof follows in the source after `:=`. It is left out here.

Note what is *not* assumed: $f$ need not be proper, and need not be lower semicontinuous outside the interior of its
domain. If a hypothesis is not written in the statement or in its variables, the theorem does not use it.

## The kinds of brackets

| Lean | name | meaning |
|---|---|---|
| `(x : H)` | explicit argument | someone who applies the theorem supplies it; hypotheses are usually of this kind |
| `{x : H}` | implicit argument | Lean reads it off from the other arguments |
| `⦃x : H⦄` | strict implicit argument | the same, but Lean fills it in only once a later argument is given |
| `[CompleteSpace H]` | instance argument | a structure or property of a type that Lean looks up by itself |

For reading a statement the difference does not matter: all of them are assumptions.

Some more signs: `∀` and `∃` are the quantifiers, `↦` defines a function (`fun y ↦ ‖y‖` is $y \mapsto \|y\|$),
`•` is a multiple of a vector, `⟪x, y⟫_ℝ` the inner product, `H →L[ℝ] K` the bounded linear maps, `A†` the adjoint,
`A '' C` the image of $C$ under $A$, `⨅` and `⨆` are infimum and supremum, and `𝓝 x` is the neighbourhoods of $x$, so
that `∀ᶠ y in 𝓝 x, f y ≤ M` says that $f \le M$ near $x$. `(f y : EReal)` or `↑(f y)` is the real number $f(y)$
regarded as an extended real.

## Infinite values

Functions of convex analysis take values in `EReal` $= [-\infty, +\infty]$; `⊤` is $+\infty$ and `⊥` is $-\infty$. A
constraint is written with the value $+\infty$, and suprema and infima always exist. Arithmetic follows the
conventions of the mathematics library [Mathlib](https://github.com/leanprover-community/mathlib4):

- $(+\infty) + (-\infty) = (-\infty) + (+\infty) = -\infty$, and so $(+\infty) - (+\infty) = -\infty$. Some books use
  the opposite rule $\infty + (-\infty) = +\infty$.
- $0 \cdot (\pm\infty) = 0$, so the multiple $0 \cdot f$ is the zero function, also where $f = +\infty$.
- $\sup \emptyset = -\infty$ and $\inf \emptyset = +\infty$.

A function is *proper* (`IsProper f`) if it never takes the value $-\infty$ and is not identically $+\infty$. For
proper functions no sum of the form $\infty - \infty$ occurs in $f(x) + g(x)$. Where a statement allows improper
functions, read its sums by the rules above.

Two similar conventions concern real numbers: in Lean $a / 0 = 0$, and an operation that has no value in a given case
(a proximal point that does not exist, say) returns a fixed default instead of being undefined. A theorem about such
an operation assumes what makes the value the intended one.

## From the books to Lean

The Lean names below are those of the library, which live in the namespace `ConvexAnalysis`, or of Mathlib (for
example `LowerSemicontinuous`, `gradient`, `LipschitzWith`, `IsMinOn`). $H$ is a real inner product space; theorems that
need it to be complete say so.

### Functions and sets

| Books | Lean | Conventions |
|---|---|---|
| $f \colon H \to [-\infty, +\infty]$ | `f : H → EReal` | a real function enters as `fun x ↦ (f x : EReal)` |
| $f$ is proper | `IsProper f` | never $-\infty$, somewhere $< +\infty$ |
| $f$ is convex | `ConvexFun f` | the epigraph, with real heights, is convex |
| $f$ is lower semicontinuous | `LowerSemicontinuous f` | for the norm topology |
| $f \in \Gamma_0(H)$ | `ConvexFun f`, `LowerSemicontinuous f`, `IsProper f` | three hypotheses; there is no single name |
| $\operatorname{dom} f$ | `effectiveDomain f` | $\{x : f(x) < +\infty\}$, including points with value $-\infty$ |
| $\operatorname{epi} f$ | `epigraph f` | a subset of $H \times \mathbb{R}$ |
| $\iota_C$ | `convexIndicator C` | $0$ on $C$, $+\infty$ outside |
| $\sigma_C$ | `supportFunction C` | $\sigma_{\emptyset} = -\infty$ |
| $f^{*}$, $f^{**}$ | `fenchelConjugate f`, `fenchelConjugate (fenchelConjugate f)` | $f^{*}(u) = \sup_x \langle x, u \rangle - f(x)$, a function on $H$ again |
| $f \mathbin{\square} g$ | `infimalConvolution f g` | $\inf_y f(y) + g(x - y)$; that it is exact is stated as existence of such a $y$ |
| $\operatorname{argmin} f$ | `IsMinOn f univ x` | $x$ is a minimizer. `IsMinOn f C x` says $f(x) \le f(y)$ on $C$, but not that $x \in C$ |
| $f$ is $m$-strongly convex | `StrongConvexFun m f` | $f(ax + by) \le as + bt - ab \tfrac{m}{2} \lVert x - y \rVert^2$ whenever $f(x) \le s$, $f(y) \le t$ with real $s, t$, and $a, b \ge 0$, $a + b = 1$; for a real function on a set, Mathlib's `StrongConvexOn C m f` |

### Differentiation

| Books | Lean | Conventions |
|---|---|---|
| $u \in \partial f(x)$ | `u ∈ subdifferential f x`, `HasSubgradientAt f u x` | $f(x)$ is finite and $f(x) + \langle y - x, u \rangle \le f(y)$ for all $y$; no properness assumed |
| $\partial_{\varepsilon} f(x)$ | `epsSubdifferential ε f x` | the same inequality with $-\varepsilon$ |
| $g = \nabla f(x)$ | `HasGradientAt f g x`, `gradient f x` | Mathlib's Fréchet gradient of a real function |
| $N_C(x)$ | `normalCone C x` | empty for $x \notin C$; $C$ need not be convex |
| $C^{\ominus}$, $C^{\circ}$ | `polarCone C`, `polar C` | $\langle x, u \rangle \le 0$, or $\le 1$, for all $x \in C$ |

### Proximal maps and operators

| Books | Lean | Conventions |
|---|---|---|
| $\operatorname{prox}_f x$ | `prox f x`; `IsProxAt f p x` | minimizer of $f(y) + \tfrac{1}{2} \lVert y - x \rVert^2$; `x` itself if there is none |
| $\operatorname{prox}_{\gamma f} x$ | `prox (fun y ↦ (γ : EReal) * f y) x` | |
| $P_C x$ (projection) | `prox (convexIndicator C) x` | the nearest point of $C$; for a nonempty closed convex set in a Hilbert space |
| Moreau envelope of index $\gamma$ | `moreauEnvelope γ f x` | $\inf_y f(y) + \lVert y - x \rVert^2 / (2\gamma)$, meant for $\gamma > 0$ |
| $T \colon H \to 2^H$ | `T : H → Set H` | $u \in Tx$ is `u ∈ T x`; $\operatorname{dom} T$ is `{x | (T x).Nonempty}` |
| $T^{-1}$, $A + B$ | `fun u ↦ {x | u ∈ T x}`, `fun x ↦ A x + B x` | a single-valued $B$ is `fun x ↦ {B x}` |
| $T$ monotone, maximally monotone | `IsMonotoneOp T`, `IsMaximalMonotone T` | |
| $T$ strongly monotone with constant $\beta$ | `IsStronglyMonotone β T` | $\langle x - y, u - v \rangle \ge \beta \lVert x - y \rVert^2$ |
| resolvent $J_T = (\operatorname{Id} + T)^{-1}$ | `ConvexAnalysis.resolvent T x` (a set), `resolventMap T x` (a point) | $p \in J_T x$ iff $x - p \in Tp$; `resolventMap` returns `x` if there is no such $p$ |
| Yosida approximation of index $\gamma$ | `yosidaApprox γ T` | $\gamma^{-1} (x - J_{\gamma T} x)$ |

### Maps, convergence, interiors

| Books | Lean | Conventions |
|---|---|---|
| nonexpansive | `LipschitzWith 1 T` | |
| firmly nonexpansive | `IsFirmlyNonexpansive T` | $\lVert Tu - Tv \rVert^2 \le \langle Tu - Tv, u - v \rangle$ |
| $\alpha$-averaged | `IsAveraged α T` | $\alpha \in (0, 1)$ |
| $\beta$-cocoercive | written out | $\beta \lVert Bx - By \rVert^2 \le \langle Bx - By, x - y \rangle$ |
| $\operatorname{Fix} T$ | `Function.fixedPoints T`, `Function.IsFixedPt T x` | |
| $x_n \rightharpoonup z$ (weakly) | `Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z))` | |
| $\operatorname{core} C$ | `core C` | points $x \in C$ with $\operatorname{cone}(C - x) = H$ |
| $\operatorname{sri} C$ | `strongRelativeInterior C` | $x \in C$ with $\operatorname{cone}(C - x) = \overline{\operatorname{span}}(C - x)$ |
| $\operatorname{qri} C$ | `quasiRelativeInterior C` | $x \in C$ with $\overline{\operatorname{cone}}(C - x) = \overline{\operatorname{span}}(C - x)$ |
| $\operatorname{ri} C$ of Bauschke–Combettes | `algebraicRelativeInterior C` | $x \in C$ with $\operatorname{cone}(C - x) = \operatorname{span}(C - x)$ |
| $\operatorname{ri} C$ of Rockafellar | `intrinsicInterior ℝ C` | Mathlib's; interior relative to the affine hull |

Here $\operatorname{cone} D = \bigcup_{t > 0} tD$. For convex sets in finite dimension the two relative interiors agree.

## Where to go next

The [topics](topics/index.html) state the main theorems in ordinary notation with their Lean names. The
[index of cited results](book-index.html) leads from a theorem number in a book to the declarations.
