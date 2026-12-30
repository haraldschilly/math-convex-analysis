<!--
title: Worked examples
description: Small problems solved with the library, each one a Lean file that is compiled on every push.
label: Examples
-->

# Worked examples

Each example is one small problem, read from top to bottom. The files are compiled on every change to the library,
so their statements and proofs are checked by Lean. The links go to the source on GitHub.

| Example | What it shows |
|---|---|
| [`ConvexFunctions.lean`](Examples/ConvexFunctions.lean) | `ConvexOn` and `ConvexFun`, constraints, a subgradient, a conjugate, a proximal point |
| [`LinearProgram.lean`](Examples/LinearProgram.lean) | an optimal plan certified by dual prices; the optimal value; a bound for changed supplies; the standard form; the optimal value as a function of the supplies, and the exact worth of one more hour |
| [`ConvexProgram.lean`](Examples/ConvexProgram.lean) | a convex program with constraints, certified by multipliers; an error bound for gradient descent |
| [`AffineConstraints.lean`](Examples/AffineConstraints.lean) | multipliers for affine constraints without an interior point; the sum rule for a function and a polyhedron |
| [`ExistenceOfSolutions.lean`](Examples/ExistenceOfSolutions.lean) | whether a minimizer exists on an unbounded feasible set: least squares and sums of exponentials with linear constraints |
| [`Lasso.lean`](Examples/Lasso.lean) | the optimality condition with subgradients, soft thresholding, error bounds for ISTA and FISTA |
| [`NonlinearProgram.lean`](Examples/NonlinearProgram.lean) | a KKT point, LICQ, the second-order condition, a strict local solution, convergence of SQP |
| [`GlobalOptimization.lean`](Examples/GlobalOptimization.lean) | a nonconvex function: bounds for the minimum, the unique minimizer, the Piyavskii–Shubert method |
| [`SparseLeastSquares.lean`](Examples/SparseLeastSquares.lean) | iterative hard thresholding: linear convergence, the two possible limits, a run that stops at a point that is not a solution |
| [`MatrixFactorization.lean`](Examples/MatrixFactorization.lean) | nonnegative matrix factorization with a sparse factor: semialgebraic terms with the tactic fun_prop, convergence of PALM to a critical point |

To use the same theorems in your own project, see [Getting started](getting-started.html).
