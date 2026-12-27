---
name: mathlib-sync
description: Update Mathlib to the newest master, repair the library, and dock onto Mathlib - find what Mathlib (new or old) already proves, replace our own proofs and lemmas by it, and remove duplication inside the library, so there is less code of our own to maintain. Use when asked to bump or update Mathlib, to check what is new in Mathlib, to look for lemmas Mathlib already has, or for a "docking", "maintenance" or "simplification" review. Best run by a dedicated agent with the whole library to itself.
---

# Mathlib sync and docking review

Goal: less code of our own. Every lemma we prove that Mathlib also proves is maintenance without
value, and every result proved twice inside the library can drift apart. This review keeps Mathlib
current, repairs what the update breaks, and then replaces our proofs by Mathlib's (or by one proof
of ours) wherever that does not weaken a statement.

Read `AGENTS.md`, `DESIGN.md` (section 5, names, and section 7: what the library adds to Mathlib and
the tracked Mathlib PRs) and the Reviews section of `ROADMAP.md` first. All the usual rules hold:
`--wfail`, no `sorry`, docstrings, English, 100-character lines.

Run it alone: phase 1 touches every file, and the other phases change signatures across files. One
Lean process at a time (a Mathlib build plus `exact?` searches need several GB of RAM). Make `lake`
available first, as the machine's own notes describe.

## Phase 1: update Mathlib and repair the build

1. Start from a clean tree whose build is green. Note the old Mathlib commit:
   `OLD=$(jq -r '.packages[] | select(.name == "mathlib") | .rev' lake-manifest.json)`.
2. `lake update mathlib`, then copy Mathlib's toolchain: `cp .lake/packages/mathlib/lean-toolchain .`
   If the toolchain changed, run `lake update` once more so that the other dependencies match it.
3. `lake exe cache get`, then `lake build ConvexAnalysis --wfail`.
4. Repair errors and warnings. A deprecation warning fails CI: switch to the new Mathlib name rather
   than silencing it. If a lemma of ours broke because Mathlib changed a definition, first check
   whether Mathlib now proves what the lemma said (phase 3), before repairing its proof.
5. `verify/check_sources.sh`, `lake env lean verify/Axioms.lean`, `verify/examples.sh` and `verify/check_site.sh`.
6. The documentation build pins the same Mathlib: in `docbuild/`, set the doc-gen4 `rev` to the new
   toolchain tag if it changed, then `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4` (see
   `.github/workflows/docs.yml`).
7. Commit this alone ("Update Mathlib to <short rev>"), with the repairs, so that later phases can be
   reviewed and reverted separately.

If the update breaks so much that the repair is large, say so and stop after a summary; the author
decides whether to bump now.

## Phase 2: what is new in Mathlib

`tools/mathlib_changes.sh "$OLD"` prints new files, added, removed and deprecated declarations in the
directories the library imports from (and the convex/optimization areas), deprecated names we use,
and the state of every Mathlib PR number named in `DESIGN.md`, `ROADMAP.md`, `README.md` and `CONTENTS.md`. It
over-reports; read it for:

- **Tracked PRs that were merged** (for example `LipschitzSmoothWith`, `CocoerciveWith`, Mathlib's
  subgradients). The table in `DESIGN.md`, section 7, says for each what we do when it lands:
  usually a bridge lemma from Mathlib's form, or switching to Mathlib's definition and deleting ours. Switching a definition is a
  design change: propose it with a sketch of the consequences, do not do it unasked.
- **New Mathlib results in our areas** (convexity, conjugates, subgradients, inner product spaces,
  weak topologies, fixed points, `EReal`, semicontinuity): compare them with our files.
- **Claims that Mathlib lacks something**: re-check the list in `DESIGN.md`, section 7, and the
  "Mathlib has no …" notes in module docstrings against the new Mathlib, and act on any that no
  longer holds.

## Phase 3: dock onto Mathlib

This phase is useful without an update as well.

1. `lake env lean tools/MathlibOnly.lean > mathlib-only.txt` (outside the repository, or delete it
   afterwards) lists every public theorem whose statement uses only Mathlib's notions, with its
   statement and full names. These are general facts that Mathlib may have. Theorems about our own
   definitions can also dock (a lemma about `prox` may follow from Mathlib's projection theorem), but
   start with this list.
2. For each candidate, search Mathlib without finding our own copy:
   - a scratch file with `import Mathlib` (not `ConvexAnalysis`) and
     `example : <statement> := by exact?` (or `apply?`; give up after a minute);
   - Loogle (`https://loogle.lean-lang.org/?q=...`) by constants and shape, or LeanSearch by
     description;
   - `grep -rn` in `.lake/packages/mathlib/Mathlib` for the key constants.
   Search queries contain only mathematics; never anything about the user or the machine.
3. Act on each hit:
   - **Same statement in Mathlib**: delete ours and use Mathlib's name at the call sites.
   - **Mathlib's is more general or differently shaped**: derive ours from it in a line or two, or
     delete ours if the call sites read as well with Mathlib's form.
   - **Ours is more general**: keep it, and say in the docstring how it relates to Mathlib's.
   - **A long proof that a Mathlib lemma shortens** (a telescoping sum, a compactness argument, an
     order-theoretic step): shorten it, if the gain is clear.
   Public names that disappear go in the report; `README.md`, `CONTENTS.md`, `GETTING_STARTED.md`, `ROADMAP.md`, `DESIGN.md` and
   `paper/paper.tex` must not name them afterwards (the Reviews section of `ROADMAP.md` may, as
   history). The published note in `notes/` cites the library by commit and is not changed.

## Phase 4: duplication inside the library

Look for results proved more than once:
- parallel APIs (a Hilbert-space and a normed-space version, an `ℝ` and an `EReal` version, a
  `ConvexOn` and a `ConvexFun` version): prove the general one and derive the other through a bridge
  lemma, as `Clarke.lean` does from `ClarkeBanach.lean`;
- a theorem subsumed by another with the same or weaker hypotheses (`git grep` its conclusion);
- a proof repeating an argument that is a lemma elsewhere (induction boilerplate, the same
  `calc`, the same unpacking of a hypothesis).
Statements must not get weaker; if removing a duplicate would weaken a statement users rely on,
keep the statement and derive it.

## Finish

- `lake build ConvexAnalysis --wfail`, `verify/check_sources.sh`, `lake env lean verify/Axioms.lean`.
- If the changes are substantial (several files or any changed statement), an independent reviewer
  checks them as `AGENTS.md` says: give it the diff, `DESIGN.md` and `ROADMAP.md`, not your
  conclusions, and ask it to compare old and new statements (`git show <old>:<file>`) so that nothing
  got weaker. Fix its findings.
- Record: in `DESIGN.md`, section 7, changes to the list and the tracked PRs; in
  `ROADMAP.md`, a Reviews entry with the Mathlib commits (old..new), what was replaced, removed or
  derived, line counts before and after (`find ConvexAnalysis -name '*.lean' -exec cat {} + | wc -l`), and what was left and why;
  `CONTENTS.md` if file contents changed.
- Commit (phase 1 separately from the rest) and check CI.

Report: old and new Mathlib commits; what the update broke and how it was repaired; merged tracked PRs
and what was done about them; declarations replaced by Mathlib's (ours → Mathlib's), derived, or
removed; internal duplicates removed; lines before and after; open candidates and why they were left.
