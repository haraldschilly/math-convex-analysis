# Notes for coding agents

## Before you write Lean
- Read `DESIGN.md` (setting, `EReal`, names, proof standards) and `ROADMAP.md` (what is done, what is next).
- Before you start a topic, check that Mathlib master does not already have it and that no open Mathlib
  PR covers it (`gh search prs --repo leanprover-community/mathlib4 <topic>`). Record what you find in
  `DESIGN.md` or `ROADMAP.md`.
- Cite the reference text by chapter, `[BC, Chapter n]`. Give a theorem number only after you have checked
  it against the book.

## Build
```sh
lake exe cache get
lake build ConvexAnalysis --wfail
lake env lean verify/Axioms.lean 2>&1 | python3 verify/check_axioms.py verify/Axioms.lean
```
Files use the module system (`module`, `public import`, `@[expose] public section`), like Mathlib.
Add each new file to `ConvexAnalysis.lean`, and add each main theorem to `verify/Axioms.lean`.
Lines are at most 100 characters.

## Rules
- No `sorry`, `axiom` or `native_decide` in committed code. CI fails on any warning.
- Update `ROADMAP.md` and the status table in `README.md` when an item is done.
- Do not open pull requests, issues or comments on Mathlib or on other projects. Mathlib forbids
  LLM-written comments and has strict rules on AI-generated code. A human author decides about any
  Mathlib contribution and writes all text there.
- Code adapted from another library names its source and authors in the file header.
