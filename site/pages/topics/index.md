<!--
title: Theorems by topic
description: The topics of the library, what each one includes, and links to main theorems.
label: Theorems
-->

# Theorems by topic

The first column links to the list of files, the last one to a few main theorems in the declaration map.

| Topic | Includes | Main theorems, for example |
|---|---|---|
| [Convex functions and subdifferentials](CONTENTS.md#convex-functions-and-subdifferentials) | subgradients of `f : H → EReal`, Fermat's rule, sum and chain rules, the max rule, ε-subdifferentials | [`IsProper.zero_mem_subdifferential_iff`](leanviz/#/d/ConvexAnalysis.IsProper.zero_mem_subdifferential_iff), [`subdifferential_add`](leanviz/#/d/ConvexAnalysis.subdifferential_add) |
| [Conjugation, duality, optimality conditions](CONTENTS.md#conjugation-duality-and-optimality-conditions) | Fenchel–Moreau and Fenchel–Rockafellar, Lagrangian duality and KKT, linear and quadratic programs, nonlinear programs with penalty, SQP, filter and interior-point methods | [`ConvexFun.fenchelConjugate_fenchelConjugate_eq`](leanviz/#/d/ConvexAnalysis.ConvexFun.fenchelConjugate_fenchelConjugate_eq), [`IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt`](leanviz/#/d/ConvexAnalysis.IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt) |
| [Proximal and monotone operators](CONTENTS.md#proximal-and-monotone-operators) | proximal maps, Moreau envelopes, resolvents, Minty's theorem, sums of maximal monotone operators, variational inequalities | [`IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty`](leanviz/#/d/ConvexAnalysis.IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty), [`ConvexFun.isMaximalMonotone_subdifferential`](leanviz/#/d/ConvexAnalysis.ConvexFun.isMaximalMonotone_subdifferential) |
| [Algorithms and their convergence](CONTENTS.md#algorithms-and-their-convergence) | gradient, subgradient and proximal methods, FISTA, operator splitting, ADMM, line search, trust regions, BFGS, conjugate gradients, derivative-free and stochastic methods | [`fista_rate`](leanviz/#/d/ConvexAnalysis.fista_rate), [`IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace`](leanviz/#/d/ConvexAnalysis.IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace) |
| [Nonsmooth analysis](CONTENTS.md#nonsmooth-analysis) | Ekeland's principle, Clarke's generalized gradient and its calculus, tangent and normal cones, multiplier rules, generalized Jacobians | [`exists_forall_lt_add_mul_dist`](leanviz/#/d/ConvexAnalysis.exists_forall_lt_add_mul_dist), [`clarkeSubdifferential_eq_convexHull_gradientLimits`](leanviz/#/d/ConvexAnalysis.clarkeSubdifferential_eq_convexHull_gradientLimits) |
| [Nonconvex analysis](CONTENTS.md#nonconvex-analysis) | Fréchet and limiting subdifferentials, the Kurdyka–Łojasiewicz property with convergence rates, PALM | [`palm_exists_tendsto_of_isKLFunction`](leanviz/#/d/ConvexAnalysis.palm_exists_tendsto_of_isKLFunction) |
| [Fixed points and games](CONTENTS.md#fixed-points-and-games) | from Brouwer and Schauder to Kakutani–Fan–Glicksberg, Ky Fan's inequality, Nash equilibria | [`exists_mem_self_of_isClosed_graph_of_locallyConvexSpace`](leanviz/#/d/ConvexAnalysis.exists_mem_self_of_isClosed_graph_of_locallyConvexSpace), [`exists_isNashEquilibrium`](leanviz/#/d/ConvexAnalysis.exists_isNashEquilibrium) |
| [Neural networks](CONTENTS.md#neural-networks) | activations as proximal maps, equilibrium networks, backpropagation at kinks, robustness certificates | [`existsUnique_isFixedPt_layer`](leanviz/#/d/ConvexAnalysis.existsUnique_isFixedPt_layer), [`ae_forall_hasFDerivAt_layeredNetwork`](leanviz/#/d/ConvexAnalysis.ae_forall_hasFDerivAt_layeredNetwork) |
| [Newton-type and interval methods, global optimization](CONTENTS.md#newton-type-methods-interval-methods-and-global-optimization) | Newton–Kantorovich, interval Newton, verified computation, complexity bounds, cutting planes, mirror descent, branch and bound, concave and d.c. programs | [`newton_kantorovich`](leanviz/#/d/ConvexAnalysis.newton_kantorovich), [`BranchAndBound.IsRun.isMinOn_of_mapClusterPt`](leanviz/#/d/ConvexAnalysis.BranchAndBound.IsRun.isMinOn_of_mapClusterPt) |

For the statements themselves, follow a theorem to the [declaration map](leanviz/) or look it up in the
[API documentation](docs/ConvexAnalysis.html). If you know a result by its number in a book, start from the
[index of cited results](book-index.html).
