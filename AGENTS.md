# Notes for coding agents

## Before you write Lean
- Read `DESIGN.md` (setting, `EReal`, names, proof standards, relation to Mathlib) and `ROADMAP.md`
  (what is done, what is next).
- Before you start a topic, check that Mathlib master does not already have it and that no open Mathlib
  PR covers it (`gh search prs --repo leanprover-community/mathlib4 <topic>`). Look also at optlib and
  ReasBook (`README.md`), whose proofs may be adapted with attribution. Record what you find in the module
  docstring, and update section 7 of `DESIGN.md` if a Mathlib PR is worth following.
- Cite the reference text by result, `[BC, Theorem 5.5][BC]`, and by chapter, `[BC, Chapter 5][BC]`, only where no
  single result fits. Give a theorem number only after you have checked it against the book. If the library's
  statement is more general than the cited one or a special case of it, say so in the docstring.

## Build
```sh
lake exe cache get
lake build ConvexAnalysis --wfail
verify/check_sources.sh
lake env lean verify/Axioms.lean
lake env lean verify/Vacuity.lean
lake env lean -DwarningAsError=true verify/NonVacuity.lean
verify/con-leche.sh   # optional locally (a few minutes, about 6 GB); CI runs it
```
Files use the module system (`module`, `public import`, `@[expose] public section`), like Mathlib.
Add each new file to `ConvexAnalysis.lean`; `verify/check_sources.sh` fails otherwise. `verify/Axioms.lean`
checks every declaration, so there is no list to maintain. `verify/Vacuity.lean` (about 3 minutes) tries to
derive `False` from the hypotheses of every theorem and to prove or refute every `Prop`-valued definition
for all arguments (its canaries check each kind of check); a hit must be fixed or put on its allow-list with a reason. `VACUITY_MODULES=M1,M2`
restricts it to some modules. `verify/NonVacuity.lean` applies the main theorems to concrete data.
Lines are at most 100 characters.

## Documentation
Docstrings follow Mathlib's documentation guidelines (https://leanprover-community.github.io/contribute/doc.html);
doc-gen4 builds the API documentation from them.
- Every work you cite needs an entry in `docs/references.bib`. Use the short keys already in use (`BC`, `R`, `RW`,
  `BV`, `Beck`, `Clarke`, `HT`, `NP03`, `BM`, ...) and `AuthorYear` keys otherwise. Check bibliographic data you are
  not sure of at Crossref.
- Write citations so that doc-gen4 links them: `[BC, Theorem 5.5][BC]`, `[R, Section 23][R]`,
  `[Kantorovich–Akilov, Chapter XVIII][KantorovichAkilov1982]`; a bare `[BC]` links as well. In the
  `## References` section of a module, link each entry to its key:
  `* [H. H. Bauschke, P. L. Combettes, *Convex Analysis …*][BC], 2nd ed., Springer, 2017, Chapter 5.`
- Module docstrings start with `# Title` and a summary, followed by the sections in Mathlib's order:
  `## Main definitions`, `## Main statements`, `## Notation` (if any), `## Implementation notes`, `## References`,
  `## Tags` (a comma-separated keyword line). Name main results in bold and write Lean names in backticks, fully
  qualified, so that they link.
- Every public declaration has a docstring. Check with a scratch file containing `import ConvexAnalysis`,
  `import Batteries.Linter` and `#lint only docBlame docBlameThm in ConvexAnalysis`.

## Rules
- No `sorry`, `axiom` or `native_decide` in committed code. CI fails on any warning.
- A new main theorem whose hypotheses are not obviously satisfiable together (several numeric
  conditions, a new predicate, iterates with conditions) gets an `example` in `verify/NonVacuity.lean`
  that applies it to concrete data; a new predicate gets an object that satisfies it.
- Update `ROADMAP.md` and the status table in `README.md` when an item is done.
- Do not open pull requests, issues or comments on Mathlib or on other projects. Mathlib forbids
  LLM-written comments and has strict rules on AI-generated code. A human author decides about any
  Mathlib contribution and writes all text there.
- Code adapted from another library names its source and authors in the file header.
- All files, comments and commit messages are in English.

## Workflow
1. **Plan in `ROADMAP.md`.** A milestone is split into work packages (lettered items), each a coherent topic,
   typically one or two new files. Proposals come from comparing the library with its reference texts (the
   coverage section of `ROADMAP.md`); the author selects them. Planning stays in `ROADMAP.md`, not in issues.
2. **One package at a time.** Packages are done one after another (one Lean process at a time), by an agent
   that follows this file. When a package is done, its `ROADMAP.md` item is ticked and says what the files
   contain, what was left out and why, and what the Mathlib search found.
3. **Review** (next section) after each package. After larger packages and at the end of a milestone, add a
   second review by a language model of a different family (for example Gemini through its command-line
   tool, reading the commit). Reviewers err as well: check each finding against the source and the Lean
   code before acting on it.
4. **Push.** CI runs the build with `--wfail`, `verify/check_sources.sh`, the axiom check, the vacuity scan,
   `verify/NonVacuity.lean` and the external checker con-leche (`verify/con-leche.sh`); the documentation
   build re-checks every declaration with Tenet, a second independent kernel, and builds the website from
   `README.md`, `ROADMAP.md` and `DESIGN.md`.
5. **Findings about the literature.** If a formalization shows that a published statement is wrong as
   stated, formalize the counterexample, prove the corrected statement, and record both in the module
   docstring and in `ROADMAP.md`, and add it to `FINDINGS.md` (also results proved under weaker hypotheses than
   in their source), with links to the Lean statements. A short note on it (in `notes/`) is written only if the
   author decides so; once published, `FINDINGS.md` links it.
6. **After a milestone** (or several): a docking pass (next sections), then an update of the technical paper
   `paper/paper.tex` (statistics, new sections, findings) with an independent review of the paper by two
   model families. The tag `paper-vN.M` makes CI build the PDF and a release; `paper/aixiv-new-version.sh`
   uploads a new version to aiXiv. The author decides what is published.

## Reviews
When a milestone is done, or a substantial part of one (several roadmap items, typically one or two new
files), have an independent reviewer (for example a subagent) check it before you report it as done, not
after every small step. Give the reviewer the files, `DESIGN.md` and `ROADMAP.md`, not your own
conclusions. Ask first about statements, hypotheses, definitions and the API shape later milestones need;
proof simplifications come second. Then fix each finding or record in `ROADMAP.md` why not, rebuild,
rerun the axiom check and commit.

## Mathlib updates and docking
To update Mathlib, or to look for lemmas and proofs that Mathlib already has, follow
`.claude/skills/mathlib-sync/SKILL.md` (a skill for Claude Code; other agents can read it as a procedure). Its tools:
`tools/mathlib_changes.sh OLD_REV` (what changed in Mathlib since the previous pin, and the state of the Mathlib PRs
we track) and `tools/MathlibOnly.lean` (our theorems whose statements use only Mathlib's notions). The aim is less
code of our own: replace our lemmas and proofs by Mathlib's where no statement gets weaker, and prove each result once.
