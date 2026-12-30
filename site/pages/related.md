<!--
title: Related work
description: Other formalizations of convex analysis, optimization and neural networks in Lean, and how this library differs.
-->

# Related work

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
- [oka](https://github.com/chrisflav/oka) (Hoshi, Koizumi, Merten; Apache-2.0; its metadata file also lists Claude
  (Anthropic) among the authors) formalizes complex analytic geometry and has the Tarski–Seidenberg theorem on the way. The files in `ConvexAnalysis/Semialgebraic/` that are adapted from it name
  the source, the commit, the authors and the changes in their headers.
- [TorchLean](https://arxiv.org/abs/2602.22631) formalizes neural networks in Lean 4 with a PyTorch-style API:
  execution, reverse-mode differentiation, and interval and affine bound propagation, proved sound for its own
  computation-graph semantics, with certificate checkers that run as compiled code (runtime floats for VNN-COMP).
  This library has checkers of the same shape for its own layered networks, run in the kernel by `decide +kernel` on
  exact rationals (`NetworkVerification.lean`), next to activations as proximity operators, equilibrium networks,
  backpropagation at kinks and conservative fields.
- Mathlib has convex functions, Hahn–Banach separation, cones and Farkas-type lemmas, and Sion's minimax
  theorem (`Mathlib/Topology/Sion.lean`). An open Mathlib PR, #45868, proposes subgradients along a
  bilinear pairing.
