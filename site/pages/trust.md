<!--
title: What is checked
description: What Lean and other tools check in this library, what only AI agents reviewed, and what is not guaranteed.
label: Trust
-->

# What is checked

The statements and proofs of this library are written by an AI system (Claude, Anthropic). This page says what you do
and do not have to take on its word.

## Checked by machine

- **Proofs.** Lean, a proof assistant, checks every proof. A proof with a gap or a warning fails the build.
- **Axioms.** Every declaration may use only the three standard axioms of Lean (`propext`, `Classical.choice`,
  `Quot.sound`).
- **A second opinion.** On every push, [con-leche](https://github.com/leanprover/con-leche), an external checker,
  re-checks the library. The website build re-checks it with [Tenet](https://github.com/keithadler/tenet), another
  independent implementation of Lean's kernel.
- **Empty statements.** A theorem whose hypotheses can never hold together is true and useless. A scan looks for such
  cases with automated tactics, and main theorems are applied to concrete data. Both are partial: a scan that finds
  nothing proves no hypotheses consistent.

[Build and checks](CHECKS.md) gives the commands and the details.

## Not checked by machine

Lean does not check that a statement says what its documentation says, or that it matches the cited book or paper.
Independent AI agents review this, and the [roadmap](ROADMAP.md) records the reviews. No human has read every
statement. Before you rely on a result, read its Lean statement.

The same holds for [Findings](findings.html): a counterexample in Lean shows that the Lean statement it refutes is
false, and reading tells whether that statement is what the book or paper claims.
