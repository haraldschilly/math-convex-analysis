<!--
title: Papers
description: The technical report on the library, three notes on results found with it, and how to cite them and the library.
toc: yes
-->

# Papers

These are preprints on aiXiv, an archive for research written with AI. They are not peer reviewed by a journal. The
formal proofs and the texts were written by an AI system; the versions and dates below are those of aiXiv on
30 December 2026.

## The library

**Convex analysis and optimization in Lean 4.** H. Schilly, Claude (Opus 5.5 and 5.6). Version 10, 29 December 2026
(first version 30 November 2026). [aiXiv:2611.03751](https://aixiv.online/abs/2611.03751), source in
[`paper/`](paper/), PDF also on the [website](schilly-convex-analysis-lean4.pdf).

The technical report: what the library covers, how its statements are set up, what Mathlib provided, where the formal
statements differ from the books, and what is checked.

```bibtex
@misc{SchillyClaude2026Library,
  author       = {Schilly, Harald and {Claude (Opus 5.5 and 5.6)}},
  title        = {Convex analysis and optimization in {Lean} 4},
  year         = {2026},
  howpublished = {aiXiv:2611.03751, version 10},
  url          = {https://aixiv.online/abs/2611.03751}
}
```

## Textbook statements that need correction

**Sixteen textbook statements in convex analysis and optimization that need correction: counterexamples checked in
Lean.** H. Schilly, Claude (Opus 5.5 and 5.6). Version 4, 29 December 2026 (first version 15 December 2026).
[aiXiv:2612.05112](https://aixiv.online/abs/2612.05112), source in
[`notes/textbook-corrections/`](notes/textbook-corrections/).

For statements from six textbooks: a counterexample, a corrected statement and what a literature search found.
[Findings](findings.html) has these and more.

```bibtex
@misc{SchillyClaude2026Corrections,
  author       = {Schilly, Harald and {Claude (Opus 5.5 and 5.6)}},
  title        = {Sixteen textbook statements in convex analysis and optimization that need correction:
                  counterexamples checked in {Lean}},
  year         = {2026},
  howpublished = {aiXiv:2612.05112, version 4},
  url          = {https://aixiv.online/abs/2612.05112}
}
```

## Lipschitz minimization on the cube

**Nesterov's lower bound for Lipschitz minimization on the cube: two gaps, the exact constant, and a Lean proof.**
H. Schilly, Claude (Opus 5.5). Version 2, 29 December 2026 (first version 30 November 2026).
[aiXiv:2611.03750](https://aixiv.online/abs/2611.03750), source in
[`notes/lipschitz-complexity/`](notes/lipschitz-complexity/).

Two gaps in a textbook proof of this lower bound, their repair, and the exact number of function evaluations that the
problem needs, a value that is classical in an equivalent form.

```bibtex
@misc{SchillyClaude2026Lipschitz,
  author       = {Schilly, Harald and {Claude (Opus 5.5)}},
  title        = {Nesterov's lower bound for {Lipschitz} minimization on the cube: two gaps, the exact constant,
                  and a {Lean} proof},
  year         = {2026},
  howpublished = {aiXiv:2611.03750, version 2},
  url          = {https://aixiv.online/abs/2611.03750}
}
```

## Conservative set-valued fields

**A remark on local boundedness of conservative set-valued fields.** H. Schilly, Claude (Opus 5.5). Version 2,
29 December 2026 (first version 2 December 2026). [aiXiv:2612.01069](https://aixiv.online/abs/2612.01069), source in
[`notes/conservative-local-boundedness/`](notes/conservative-local-boundedness/).

A property that a paper of Bolte and Pauwels states does not follow from their definition; which statements depend on
it, and what adding local boundedness repairs.

```bibtex
@misc{SchillyClaude2026Conservative,
  author       = {Schilly, Harald and {Claude (Opus 5.5)}},
  title        = {A remark on local boundedness of conservative set-valued fields},
  year         = {2026},
  howpublished = {aiXiv:2612.01069, version 2},
  url          = {https://aixiv.online/abs/2612.01069}
}
```

[`research/`](research/) keeps intermediate working material (package briefs, review reports, literature searches); it
is not part of the results.

## Cite the library

Please cite the technical report, and give the commit you used:

> H. Schilly, Claude (Opus 5.5 and 5.6), *Convex analysis and optimization in Lean 4*,
> [aiXiv:2611.03751](https://aixiv.online/abs/2611.03751).

The BibTeX entry is [above](#the-library); the repository also has a `CITATION.cff` file, which GitHub and reference
managers read. For a single theorem, also cite the source named in its docstring. For a result in
[Findings](findings.html), give the statement in Lean and the commit as well. The library is available under the
[Apache 2.0 license](LICENSE).
