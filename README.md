# Convex analysis and optimization in Lean 4

[![Lean build](https://github.com/haraldschilly/math-convex-analysis/actions/workflows/lean.yml/badge.svg)](https://github.com/haraldschilly/math-convex-analysis/actions/workflows/lean.yml)
[![Documentation](https://github.com/haraldschilly/math-convex-analysis/actions/workflows/docs.yml/badge.svg)](https://dev.harald.schil.ly/math-convex-analysis/)

A Lean 4 library of convex and nonsmooth analysis, monotone operator theory and optimization on top of the current
[Mathlib](https://github.com/leanprover-community/mathlib4). Lean checks every proof. Most statements are about
real Hilbert spaces, finite-dimensional only where the proof needs it, and about functions with values in `EReal`. The
plan follows Bauschke–Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* (2nd ed., 2017), and
adds topics from further textbooks on optimization.

| To … | see |
|---|---|
| use the library in your project | [Getting started](GETTING_STARTED.md): dependency, setting, a table of goals and theorems |
| read worked problems | [`Examples/`](Examples/): six files, from a linear program to global optimization |
| find a file by topic | [Contents](CONTENTS.md) |
| find the Lean name of a result in a book | [Index of cited results](https://dev.harald.schil.ly/math-convex-analysis/book-index.html) |
| look up a statement | [API documentation](https://dev.harald.schil.ly/math-convex-analysis/docs/ConvexAnalysis.html) |
| see what a theorem uses and what uses it | [Declaration map](https://dev.harald.schil.ly/math-convex-analysis/leanviz/) |

The [website](https://dev.harald.schil.ly/math-convex-analysis/) has all of these in one place.

## Example

A linear program with its data and a dual solution (from [`Examples/LinearProgram.lean`](Examples/LinearProgram.lean)):

```lean
/-- Hours and doors needed for each kind of shelf. -/
def A : Matrix (Fin 3) (Fin 2) ℝ := !![2, 3; 1, 3; 0, 1]

/-- What is available. -/
def b : Fin 3 → ℝ := ![36, 24, 8]

/-- The profit for each kind of shelf. -/
def c : Fin 2 → ℝ := ![30, 60]

/-- The production plan. -/
def x : Fin 2 → ℝ := ![12, 4]

/-- The dual solution: a price for each resource. -/
def y : Fin 3 → ℝ := ![10, 10, 0]
```

The plan `x` is optimal, because the prices `y` are feasible for the dual program and have the same value:

```lean
theorem optimal :
    IsMaxOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x ≤ b} x ∧
      IsMinOn (fun y ↦ b ⬝ᵥ y) {y | 0 ≤ y ∧ c ≤ y ᵥ* A} y :=
  lp_le_isMaxOn_and_isMinOn_of_eq A b c x_feasible.1 x_feasible.2 y_feasible.1 y_feasible.2
    (values.1.trans values.2.symm)
```

`x_feasible`, `y_feasible` and `values` are proved in the same file, by computation.

## What it covers

The first column links to the list of files, the last one to a few main theorems in the declaration map.

| Topic | Includes | Main theorems, for example |
|---|---|---|
| [Convex functions and subdifferentials](CONTENTS.md#convex-functions-and-subdifferentials) | subgradients of `f : H → EReal`, Fermat's rule, sum and chain rules, the max rule, ε-subdifferentials | [`IsProper.zero_mem_subdifferential_iff`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.IsProper.zero_mem_subdifferential_iff), [`subdifferential_add`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.subdifferential_add), [`subdifferential_add_comp_continuousLinearMap`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.subdifferential_add_comp_continuousLinearMap) |
| [Conjugation, duality, optimality conditions](CONTENTS.md#conjugation-duality-and-optimality-conditions) | Fenchel–Moreau and Fenchel–Rockafellar, Lagrangian duality and KKT, linear and quadratic programs, nonlinear programs with penalty, SQP, filter and interior-point methods | [`ConvexFun.fenchelConjugate_fenchelConjugate_eq`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.ConvexFun.fenchelConjugate_fenchelConjugate_eq), [`exists_kkt_of_isMinOn`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.exists_kkt_of_isMinOn), [`exists_lp_strong_duality`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.exists_lp_strong_duality), [`IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt), [`sqp_quadratic`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.sqp_quadratic) |
| [Proximal and monotone operators](CONTENTS.md#proximal-and-monotone-operators) | proximal maps, Moreau envelopes, resolvents, Minty's theorem, sums of maximal monotone operators, variational inequalities | [`ConvexFun.isProxAt_prox`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.ConvexFun.isProxAt_prox), [`IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty), [`ConvexFun.isMaximalMonotone_subdifferential`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.ConvexFun.isMaximalMonotone_subdifferential) |
| [Algorithms and their convergence](CONTENTS.md#algorithms-and-their-convergence) | gradient, subgradient and proximal methods, FISTA, operator splitting, ADMM, line search, trust regions, BFGS, conjugate gradients, derivative-free and stochastic methods | [`gradientDescent_rate`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.gradientDescent_rate), [`fista_rate`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.fista_rate), [`IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace), [`admm_exists_tendsto_toWeakSpace`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.admm_exists_tendsto_toWeakSpace), [`bfgs_tendsto`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.bfgs_tendsto) |
| [Nonsmooth analysis](CONTENTS.md#nonsmooth-analysis) | Ekeland's principle, Clarke's generalized gradient and its calculus | [`exists_forall_lt_add_mul_dist`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.exists_forall_lt_add_mul_dist), [`clarkeSubdifferential_eq_convexHull_gradientLimits`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.clarkeSubdifferential_eq_convexHull_gradientLimits) |
| [Nonconvex analysis](CONTENTS.md#nonconvex-analysis) | Fréchet and limiting subdifferentials, the Kurdyka–Łojasiewicz property, PALM | [`palm_exists_tendsto_of_isKLFunction`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.palm_exists_tendsto_of_isKLFunction) |
| [Fixed points and games](CONTENTS.md#fixed-points-and-games) | from Brouwer and Schauder to Kakutani–Fan–Glicksberg, Ky Fan's inequality, Nash equilibria | [`exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional), [`exists_mem_self_of_isClosed_graph_of_locallyConvexSpace`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.exists_mem_self_of_isClosed_graph_of_locallyConvexSpace), [`exists_isNashEquilibrium`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.exists_isNashEquilibrium) |
| [Neural networks](CONTENTS.md#neural-networks) | activations as proximal maps, equilibrium networks, backpropagation at kinks, robustness certificates | [`existsUnique_isFixedPt_layer`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.existsUnique_isFixedPt_layer), [`ae_forall_hasFDerivAt_layeredNetwork`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.ae_forall_hasFDerivAt_layeredNetwork) |
| [Newton-type and interval methods, global optimization](CONTENTS.md#newton-type-methods-interval-methods-and-global-optimization) | Newton–Kantorovich, interval Newton, verified computation, complexity bounds, cutting planes, mirror descent, branch and bound, concave and d.c. programs | [`newton_kantorovich`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.newton_kantorovich), [`existsUnique_eq_zero_of_intervalNewton_subset`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.existsUnique_eq_zero_of_intervalNewton_subset), [`BranchAndBound.IsRun.isMinOn_of_mapClusterPt`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.BranchAndBound.IsRun.isMinOn_of_mapClusterPt), [`IsPiyavskiiRun.exists_isMinOn_and_tendsto`](https://dev.harald.schil.ly/math-convex-analysis/leanviz/#/d/ConvexAnalysis.IsPiyavskiiRun.exists_isMinOn_and_tendsto) |

[`FINDINGS.md`](FINDINGS.md) lists statements in the literature that the formalization showed to be false as stated, gaps
in published proofs, and results proved here under weaker hypotheses than in their source. [`ROADMAP.md`](ROADMAP.md)
has the plan, what is done and what is open; [`DESIGN.md`](DESIGN.md) the choices behind the statements and definitions.

## Related work

- [optlib](https://github.com/optsuite/optlib) (Apache-2.0) formalizes much of optimization, but
  on Lean 4.13 and a Mathlib from 2024. It has subgradients, proximal operators, KKT conditions under
  constraint qualifications and convergence rates. It does not have conjugate functions, strong
  duality or minimax. Code adapted from optlib names its source and authors.
- [ReasBook](https://github.com/optpku/ReasBook) (Apache-2.0) formalizes all 39 sections of Rockafellar's *Convex
  Analysis* (1970) on `ℝⁿ`, on Lean 4.26.0: about 420,000 lines in 557 files on its `v4.26.0` branch, with no
  `sorry` in its sources. Other version branches formalize further books: Chapters 1–15 of Beck's *First-Order Methods
  in Optimization*, Chapters 1–7 of Nesterov's *Lectures on Convex Optimization* and Sun–Yuan's *Optimization Theory and
  Methods* (these three without `sorry` on at least one branch, by a text search on 2026-12-26), and Chapters 1–20 of
  Bauschke–Combettes in Hilbert spaces, in progress (975 files, 273 of them with `sorry`). It follows each book result
  by result, on a Mathlib version fixed per branch. This library is organized by topic across several books, on current
  Mathlib, and covers part of the same results; the module docstrings and [`FINDINGS.md`](FINDINGS.md) say where the two
  overlap or differ.
- [TorchLean](https://arxiv.org/abs/2602.22631) formalizes neural networks in Lean 4 with a PyTorch-style API:
  execution, reverse-mode differentiation, and interval and affine bound propagation, proved sound for its own
  computation-graph semantics, with certificate checkers that run as compiled code (runtime floats for VNN-COMP).
  This library has checkers of the same shape for its own layered networks, run in the kernel by `decide +kernel` on
  exact rationals (`NetworkVerification.lean`), next to activations as proximity operators, equilibrium networks,
  backpropagation at kinks and conservative fields.
- Mathlib has convex functions, Hahn–Banach separation, cones and Farkas-type lemmas, and Sion's minimax
  theorem (`Mathlib/Topology/Sion.lean`). An open Mathlib PR, #45868, proposes subgradients along a
  bilinear pairing.

## Build and checks

```sh
lake exe cache get                   # Mathlib build cache
lake build ConvexAnalysis --wfail    # any warning, including `sorry`, fails the build
```

Toolchain and Mathlib follow Mathlib master; the exact commit is pinned in `lake-manifest.json`. CI checks on every push
that no declaration uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`, searches for theorems whose
hypotheses contradict each other, applies main theorems to concrete data, builds the examples, and re-checks the
library with con-leche, an external checker, and Tenet, an independent kernel. [`CHECKS.md`](CHECKS.md) describes these checks, what they do not
show, and how to build the website.

## Papers

- H. Schilly, Claude (Opus 5.5 and 5.6), *Convex analysis and optimization in Lean 4*, technical report on this library,
  [aiXiv:2611.03751](https://aixiv.online/abs/2611.03751); source in [`paper/`](paper/), PDF also on the
  [website](https://dev.harald.schil.ly/math-convex-analysis/schilly-convex-analysis-lean4.pdf).
- H. Schilly, Claude (Opus 5.5), *Nesterov's lower bound for Lipschitz minimization on the cube: two gaps, the exact
  constant, and a Lean proof*, [aiXiv:2611.03750](https://aixiv.online/abs/2611.03750); source in
  [`notes/lipschitz-complexity/`](notes/lipschitz-complexity/).
- H. Schilly, Claude (Opus 5.5), *A remark on local boundedness of conservative set-valued fields*,
  [aiXiv:2612.01069](https://aixiv.online/abs/2612.01069); source in [`notes/conservative-local-boundedness/`](notes/conservative-local-boundedness/).
- H. Schilly, Claude (Opus 5.5), *Eleven textbook statements in convex analysis and optimization that need correction:
  counterexamples checked in Lean*, [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112); source in
  [`notes/textbook-corrections/`](notes/textbook-corrections/).

[`research/`](research/) keeps intermediate working material (package briefs, review reports, literature searches); it is
not part of the library's results.

## Use of AI

This library is written with substantial assistance from Claude (Anthropic), which drafts
statements and proofs. Lean checks every proof. Whether each statement says what its docstring claims,
and whether it matches the cited source, is checked by independent AI review agents, not by a human
reading every statement; the author sets the goals and makes the decisions. Contributions to Mathlib,
if any, follow Mathlib's own rules on AI use.

In practice a lead agent plans the work from `ROADMAP.md`, helper agents draft independent files in parallel, and the
lead integrates, builds and commits them. After each milestone, or a substantial part of one, an independent review
agent checks the new statements against the literature, the hypotheses, the definitions and the API; `ROADMAP.md`
records every review and what it changed.

## License

Apache-2.0.
