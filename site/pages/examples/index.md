<!--
title: Worked examples
description: Small problems solved with the library, each one a Lean file that is compiled on every push.
label: Examples
-->

# Worked examples

Each example is one small problem, read from top to bottom: the mathematics, then the Lean file with its explanations.
Lean compiles the files on every push. The difficulty says how much Lean you need to follow the proofs.

- **Basic:** the proofs are short, mostly one theorem applied to numbers.
- **Medium:** some hypotheses have to be proved by hand, with coordinates or inequalities.
- **Advanced:** longer proofs, or several parts of Mathlib at once.

## Start here

| Example | What it shows | Main theorem | Difficulty |
|---|---|---|---|
| [First steps](Examples/ConvexFunctions.lean) | `ConvexOn` and `ConvexFun`, constraints, a subgradient, a conjugate, a proximal point | `HasSubgradientAt.prox_eq` | Basic |

## Certify that a point is optimal

| Example | What it shows | Main theorem | Difficulty |
|---|---|---|---|
| [Linear program](Examples/LinearProgram.lean) | an optimal plan certified by dual prices; the optimal value as a function of the supplies | `lp_le_isMaxOn_and_isMinOn_of_eq` | Basic |
| [Convex program](Examples/ConvexProgram.lean) | a program with constraints, certified by multipliers; gradient descent with a price | `isMinOn_of_kkt_of_forall_le` | Medium |
| [Affine constraints](Examples/AffineConstraints.lean) | multipliers without an interior point; the sum rule for a function and a polyhedron | `isMinOn_setOf_inner_le_iff_exists_multipliers` | Medium |
| [Nonlinear program](Examples/NonlinearProgram.lean) | a KKT point, LICQ, the second-order condition, convergence of SQP | `IsKKTPoint.eventually_lt_of_hasGradientAt` | Advanced |

## Show that a solution exists

| Example | What it shows | Main theorem | Difficulty |
|---|---|---|---|
| [Existence of a minimizer](Examples/ExistenceOfSolutions.lean) | unbounded feasible sets: least squares and sums of exponentials with linear constraints | `ConvexOn.exists_isMinOn_comp_of_isPolyhedralSet` | Advanced |

## Run a method and bound its error

| Example | What it shows | Main theorem | Difficulty |
|---|---|---|---|
| [Lasso](Examples/Lasso.lean) | optimality with subgradients, soft thresholding, error bounds for ISTA and FISTA | `fista_rate_lasso` | Basic |
| [Elastic net](Examples/ElasticNet.lean) | a strongly convex problem: linear rates with and without momentum | `vfista_sub_le` | Medium |
| [Sparse least squares](Examples/SparseLeastSquares.lean) | a nonconvex constraint: linear convergence, and a run that stops at a point that is not a solution | `iterativeHardThresholding_exists_forall_le_pow` | Medium |
| [Matrix factorization](Examples/MatrixFactorization.lean) | a nonconvex, nonsmooth problem: PALM converges to a critical point | `palm_bilinearLeastSquares_exists_tendsto` | Advanced |

## Bound a global minimum

| Example | What it shows | Main theorem | Difficulty |
|---|---|---|---|
| [Global optimization](Examples/GlobalOptimization.lean) | a nonconvex function: bounds for the minimum, the unique minimizer, the Piyavskii–Shubert method | `IsPiyavskiiRun.exists_isMinOn_and_tendsto` | Basic |

To use the same theorems in your own project, see [Getting started](getting-started.html).
