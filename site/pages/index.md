<!--
title: Convex analysis in Lean 4
description: A Lean 4 library of convex and nonsmooth analysis, monotone operators and optimization, with proofs checked by Lean.
label: Home
-->

# Convex analysis and optimization in Lean 4

A library of convex and nonsmooth analysis, monotone operator theory and optimization, written in the
language of the proof assistant Lean 4, on top of its mathematics library
[Mathlib](https://github.com/leanprover-community/mathlib4). Lean checks every proof. Most statements are about real
Hilbert spaces, and about functions with values in $[-\infty, +\infty]$.

It has {{count: theorems}} theorems and lemmas and {{count: definitions}} definitions in {{count: files}} files.
Their documentation cites {{count: cited results}} numbered results of {{count: works}} books and papers.

## One theorem, twice

The Fenchel–Moreau theorem says that a convex function can be recovered from its conjugate. Let $H$ be a real Hilbert
space and let $f \colon H \to [-\infty, +\infty]$ be convex, lower semicontinuous and never $-\infty$. Then

$$f^{**} = f, \qquad \text{where} \quad f^{*}(u) = \sup_{x \in H} \left( \langle x, u \rangle - f(x) \right).$$

The same statement in Lean:

{{statement: ConvexAnalysis.ConvexFun.fenchelConjugate_fenchelConjugate_eq, variables}}

How to read it: each pair of parentheses names a hypothesis, here that `f` is convex, lower semicontinuous and never
`⊥` (which is $-\infty$). The text after the last colon is the conclusion, with `fenchelConjugate f` for $f^{*}$. The
variables above it say that `H` is a real Hilbert space.

## Where to start

<div class="entry">
<a class="entry-card" href="topics/index.html"><b>Read the theorems</b><span>For mathematicians who do not use Lean: the
topics of the library and their main theorems.</span></a>
<a class="entry-card" href="getting-started.html"><b>Use it in Lean</b><span>Add the library to a project, the setting
of its statements, a table of goals and theorems.</span></a>
<a class="entry-card" href="findings.html"><b>Check a reported error</b><span>Statements in books and papers that are
false as stated or have gaps in their proofs, with Lean statements.</span></a>
<a class="entry-card" href="trust.html"><b>Decide how far to trust it</b><span>What Lean checks, what people and AI
agents checked, and what nobody guarantees.</span></a>
</div>

Never read Lean before? Start with [how to read a statement](reading.html).

To find the Lean name of a result in a book, use the [index of cited results](book-index.html). Every statement is in
the [API documentation](docs/ConvexAnalysis.html), and the [declaration map](leanviz/) shows what each one uses.

## Classical theorems in the library

Here $H$ and $K$ are real Hilbert spaces, and a *proper* function never takes the value $-\infty$ and is not
$+\infty$ everywhere. Each entry ends with the name of its Lean statement.

- **Fenchel–Rockafellar duality.** For convex $f$ on $H$ and $g$ on $K$ and a bounded linear map $A \colon H \to K$:
  if $g$ is bounded above by a real number near $Ax_0$ for some $x_0$ with $f(x_0) < +\infty$, then
  $$\inf_{x \in H} \left( f(x) + g(Ax) \right) = \max_{w \in K} \left( -f^{*}(A^{\dagger} w) - g^{*}(-w) \right).$$
  `exists_neg_fenchelConjugate_sub_eq_iInf_add_comp`
- **Karush–Kuhn–Tucker conditions.** Let $x$ minimize a convex $f_0 \colon H \to \mathbb{R}$
  subject to finitely many inequalities $g_i \le 0$, with $g_i \colon H \to \mathbb{R}$ convex, and to $Az = b$, with
  $A$ bounded linear into a finite-dimensional $K$. Assume Slater's condition (some $z$ has $Az = b$ and all
  $g_i(z) < 0$) and that $f_0$ and all $g_i$ have gradients at $x$. Then there are $\mu \ge 0$ and $\nu$ with
  $\mu_i g_i(x) = 0$ and
  $$\nabla f_0(x) + \sum_i \mu_i \nabla g_i(x) + A^{\dagger} \nu = 0.$$
  `exists_kkt_of_isMinOn_of_hasGradientAt`
- **Moreau decomposition.** For proper, lower semicontinuous, convex $f$ and every $x \in H$,
  $$\operatorname{prox}_{f} x + \operatorname{prox}_{f^{*}} x = x.$$
  `ConvexFun.prox_add_prox_fenchelConjugate`
- **Minty's theorem.** A monotone set-valued operator $T$ on $H$ is maximal monotone if and only if every $x \in H$
  lies in $p + T p$ for some $p$. `IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty`
- **Rockafellar's theorem.** The subdifferential $\partial f$ of a proper, lower semicontinuous, convex function on $H$
  is maximal monotone. `ConvexFun.isMaximalMonotone_subdifferential`
- **Ekeland's variational principle.** Let $f \colon X \to [-\infty, +\infty]$ be lower semicontinuous on a complete
  metric space and bounded below by a real number, $f(x_0) < +\infty$ and $k > 0$. Then some $w$ has
  $f(w) + k\,d(w, x_0) \le f(x_0)$, and $f(w) < f(x) + k\,d(x, w)$ for all $x \ne w$.
  `exists_forall_lt_add_mul_dist`
- **Kakutani's fixed point theorem.** Let $C$ be a nonempty compact convex subset of a real normed space. If $\Phi$
  maps each point of $C$ to a nonempty convex subset of $C$ and has a closed graph, then $x \in \Phi(x)$ for some
  $x \in C$. `exists_mem_self_of_isClosed_graph`
- **Nash's theorem.** Every game with finitely many players, each with finitely many strategies and at least one, has
  an equilibrium in mixed strategies. `exists_isNashEquilibrium`
- **Newton–Kantorovich theorem.** Let $F$ map between Banach spaces and be differentiable on a set $D$, with
  $F'(x_0)$ invertible, $\|F'(x_0)^{-1}\| \le \beta$, $\|F'(x_0)^{-1} F(x_0)\| \le \eta$, and $F'$ Lipschitz on $D$
  with constant $L \ge 0$. If $h = \beta L \eta \le 1/2$ and $D$ contains the closed ball around $x_0$ of radius
  $r = 2\eta / (1 + \sqrt{1 - 2h})$, then Newton's method from $x_0$ converges to a zero of $F$ in that ball.
  `newton_kantorovich`
- **Rate of FISTA.** Let $F = f + g$ with $f \colon H \to \mathbb{R}$ convex and differentiable, its gradient
  Lipschitz with constant $L > 0$, and $g$ proper, lower semicontinuous and convex. Let $y_0 = x_0$,
  $x_{k+1} = \operatorname{prox}_{g/L} (y_k - \nabla f(y_k)/L)$ and
  $y_{k+1} = x_{k+1} + \tfrac{t_k - 1}{t_{k+1}} (x_{k+1} - x_k)$, with weights $t_0 = 1$, $t_k \ge 1$,
  $t_{k+1}^2 - t_{k+1} \le t_k^2$. If $x^{\star}$ minimizes $F$, then
  $$F(x_{N+1}) - F(x^{\star}) \le \frac{L \|x_0 - x^{\star}\|^2}{2 t_N^2}.$$
  `fista_rate`

## How it is made

The statements and proofs are written by an AI system (Claude, Anthropic). Lean checks the proofs. Whether a
statement says what its documentation claims is reviewed by AI agents, not by a human reading every one; see
[what is checked](trust.html).

The [papers](papers.html) describe the library and the errors found on the way. Other formalizations are listed under
[related work](related.html).
