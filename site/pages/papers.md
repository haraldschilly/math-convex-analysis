<!--
title: Papers
description: The technical report on the library, notes on results found with it, and how to cite it.
-->

# Papers

These are preprints on aiXiv, an archive for research written with AI. They are not peer reviewed by a journal.

- H. Schilly, Claude (Opus 5.5 and 5.6), *Convex analysis and optimization in Lean 4*, technical report on this library,
  [aiXiv:2611.03751](https://aixiv.online/abs/2611.03751); source in [`paper/`](paper/), PDF also on the
  [website](schilly-convex-analysis-lean4.pdf).
- H. Schilly, Claude (Opus 5.5), *Nesterov's lower bound for Lipschitz minimization on the cube: two gaps, the exact
  constant, and a Lean proof*, [aiXiv:2611.03750](https://aixiv.online/abs/2611.03750); source in
  [`notes/lipschitz-complexity/`](notes/lipschitz-complexity/).
- H. Schilly, Claude (Opus 5.5), *A remark on local boundedness of conservative set-valued fields*,
  [aiXiv:2612.01069](https://aixiv.online/abs/2612.01069); source in [`notes/conservative-local-boundedness/`](notes/conservative-local-boundedness/).
- H. Schilly, Claude (Opus 5.5 and 5.6), *Sixteen textbook statements in convex analysis and optimization that need correction:
  counterexamples checked in Lean*, [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112); source in
  [`notes/textbook-corrections/`](notes/textbook-corrections/).

[`research/`](research/) keeps intermediate working material (package briefs, review reports, literature searches); it is
not part of the library's results.

## Cite the library

Please cite the technical report, and give the commit you used:

> H. Schilly, Claude (Opus 5.5 and 5.6), *Convex analysis and optimization in Lean 4*,
> [aiXiv:2611.03751](https://aixiv.online/abs/2611.03751).

For a single theorem, also cite the source named in its docstring. The library is available under the
[Apache 2.0 license](LICENSE).

For a result in [Findings](findings.html), give the statement in Lean and the commit as well.
