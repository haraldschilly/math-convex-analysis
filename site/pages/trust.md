<!--
title: What is checked
description: What Lean and other tools check in this library, what only AI agents reviewed, what is not guaranteed, and how to check it yourself.
label: Trust
toc: yes
-->

# What is checked

The statements and proofs of this library are written by an AI system (Claude, Anthropic), except for code adapted
from the project [oka](https://github.com/chrisflav/oka), which the file headers name. This page says what you do and
do not have to take on its word.

## Checked by machine

Lean is a proof assistant: a program that accepts a proof only if every step follows from the definitions and the
axioms. The part of Lean that decides this is called its kernel. These checks run on every push to the repository:

- **Build.** Lean's kernel checks every proof of the library. The build fails on any warning, so a missing step
  marked with `sorry` fails it.
- **Axioms.** `verify/Axioms.lean` is a program that visits every declaration and fails unless it depends on nothing
  but the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`.
- **Sources.** `verify/check_sources.sh` is a script that fails if a file of the library is left out of the build, or
  if a source file contains a command that could get a proof past the kernel.
- **A second checker.** [con-leche](https://github.com/leanprover/con-leche) is a checker written separately from
  Lean's kernel, with a consistency proof in Lean; it re-checks the library and everything it imports.
- **Contradictory hypotheses.** A theorem whose hypotheses can never hold together is true and useless.
  `verify/Vacuity.lean` is a scan that uses automated tactics to look for such theorems, and for definitions that hold
  for everything or for nothing.
- **Concrete data.** `verify/NonVacuity.lean` applies the main theorems of most files to concrete data, so that
  Lean checks that their hypotheses can hold.

A further check runs when the website is built, on every push to the main branch.
[Tenet](https://github.com/keithadler/tenet) is another independent implementation of Lean's kernel; it re-checks the
compiled library and everything it imports, and the website is not published if it rejects a declaration.

[Build and checks](CHECKS.md) gives the commands and the details.

## Checked by AI agents

The kernel does not check that a statement says what its documentation says, or that it matches the cited book or
paper. This was checked by AI review agents: agents that did not write the code, given the files and the plan but not
the author's conclusions, and asked first about statements, hypotheses and definitions. The reviewers were Claude and,
for later parts, also Gemini (Google). Their findings were fixed, or recorded with the reason why not.

The [roadmap](ROADMAP.md#reviews) records the reviews, and [`research/`](research/) keeps many of the review reports.
No human has read every statement. The human author sets the goals, makes the decisions and is responsible for the
library.

## What is not guaranteed

- **The meaning of a statement.** A statement may be weaker than the text suggests, or a definition may differ from
  the one you know. Before you rely on a result, read its Lean statement and the definitions it uses.
- **The citations.** A theorem number in a docstring says which result a declaration is about. It may prove only a
  special case, a variant or a step; see the [index of cited results](book-index.html).
- **Hypotheses.** The scan for contradictory hypotheses finds only what its tactics see. Finding nothing does not
  prove that hypotheses are consistent, and only some theorems are applied to concrete data.
- **The reviews.** AI reviewers can err, and most of them are of the same kind as the author of the code. They are no
  independent human check.
- **Findings.** A counterexample in Lean shows that the Lean statement it refutes is false. That this statement is
  what the book or paper claims is a matter of reading. Where part of an argument is only on paper, the entry of
  [Findings](findings.html) says so.
- **Novelty.** Nothing here is claimed to be new. Searches of the literature can miss earlier work.
- **The tools.** Like every Lean proof, these rest on the correctness of the program that checks them, and tests
  evaluated with `decide +kernel` also on the kernel's arithmetic on large numbers (the GMP library).

## The axioms of one theorem

In the [declaration map](leanviz/), every declaration has a page with a list of all axioms it depends on, directly or
indirectly; for example [`fista_rate`](leanviz/#/d/ConvexAnalysis.fista_rate). In the API documentation, the link
"map" next to a declaration leads there.

Lean itself answers the same question. With the repository built, make a file with the lines `import ConvexAnalysis`
and `#print axioms ConvexAnalysis.fista_rate`, and run `lake env lean` on it.

## Check it yourself

You need git and [Lean's installer elan](https://github.com/leanprover/elan). The exact versions of Lean and Mathlib
are pinned in the repository.

```sh
git clone https://github.com/haraldschilly/math-convex-analysis
cd math-convex-analysis
lake exe cache get                   # Mathlib, already built
lake build ConvexAnalysis --wfail
verify/check_sources.sh
lake env lean verify/Axioms.lean
lake env lean verify/Vacuity.lean
lake env lean -DwarningAsError=true verify/NonVacuity.lean
verify/con-leche.sh                  # a few minutes, about 6 GB of memory
```

The results of the same runs on GitHub are public: the
[runs of the Lean build](https://github.com/haraldschilly/math-convex-analysis/actions/workflows/lean.yml) and of the
[website build](https://github.com/haraldschilly/math-convex-analysis/actions/workflows/docs.yml).

## If you find an error

Please report a wrong statement, a wrong citation or a misleading description as an
[issue on GitHub](https://github.com/haraldschilly/math-convex-analysis/issues), or by email to the address in the
[imprint](imprint.html). Name the declaration or the page, and the commit if you have it.

So far, wrong statements have been corrected in the repository, whose history keeps the earlier version, and
corrections to the published [papers](papers.html) have appeared as new versions on aiXiv.
