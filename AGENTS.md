# Notes for coding agents

## Before you write Lean
- Read `DESIGN.md` (setting, `EReal`, names, proof standards) and `ROADMAP.md` (what is done, what is next).
- Before you start a topic, check that Mathlib master does not already have it and that no open Mathlib
  PR covers it (`gh search prs --repo leanprover-community/mathlib4 <topic>`). Look also at optlib and
  ReasBook (`README.md`), whose proofs may be adapted with attribution. Record what you find in `DESIGN.md`
  or `ROADMAP.md`.
- Cite the reference text by chapter, `[BC, Chapter n]`. Give a theorem number only after you have checked
  it against the book.

## Build
```sh
lake exe cache get
lake build ConvexAnalysis --wfail
verify/check_sources.sh
lake env lean verify/Axioms.lean
```
Files use the module system (`module`, `public import`, `@[expose] public section`), like Mathlib.
Add each new file to `ConvexAnalysis.lean`; `verify/check_sources.sh` fails otherwise. `verify/Axioms.lean`
checks every declaration, so there is no list to maintain.
Lines are at most 100 characters.

## Rules
- No `sorry`, `axiom` or `native_decide` in committed code. CI fails on any warning.
- Update `ROADMAP.md` and the status table in `README.md` when an item is done.
- Do not open pull requests, issues or comments on Mathlib or on other projects. Mathlib forbids
  LLM-written comments and has strict rules on AI-generated code. A human author decides about any
  Mathlib contribution and writes all text there.
- Code adapted from another library names its source and authors in the file header.
- All files, comments and commit messages are in English.

## Reviews
When a milestone is done, or a substantial part of one (several roadmap items, typically one or two new
files), have an independent reviewer (for example a subagent) check it before you report it as done, not
after every small step. Give the reviewer the files, `DESIGN.md` and `ROADMAP.md`, not your own
conclusions. Ask first about statements, hypotheses, definitions and the API shape later milestones need;
proof simplifications come second. Then fix each finding or record in `ROADMAP.md` why not, rebuild,
rerun the axiom check and commit.
