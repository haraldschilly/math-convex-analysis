# Intermediate research notes

**This directory holds intermediate working material, not results of the library.** It records how the work
was planned and reviewed: implementation briefs written before a package was formalized, the reports of the
review agents (Claude and Gemini), literature searches, and a to-do list. The notes were written by AI agents
and were not edited for publication. They may contain errors, open questions and claims that a later check
refuted; possible findings about the literature mentioned here are unconfirmed until they appear in
[`FINDINGS.md`](../FINDINGS.md) with a Lean proof.

What counts is the Lean code in [`ConvexAnalysis/`](../ConvexAnalysis/), the plan and the record of what was
done in [`ROADMAP.md`](../ROADMAP.md), and the findings in [`FINDINGS.md`](../FINDINGS.md). Where a note and
those files disagree, those files are right.

Local paths were replaced by placeholders such as `<local copies of the reference books>` and
`<scratch directory>`; the reference books themselves are not part of the repository.

## Contents

- [`m18/`](m18/): milestone M18.
  - `common-brief.md` and `package-A.md` … `package-N.md`: the briefs for the implementation agents of the work
    packages M18-A to M18-N. All are implemented; `briefs-F-I-summary.md` and
    `briefs-J-N-summary.md` summarize them, with the possible findings the research agents reported (the outcome is in
    `ROADMAP.md`).
  - `review-A-claude.md` … `review-N-claude.md`: the independent Claude reviews of the packages.
  - `litsearch-HT-XI1.md`: the literature search on Horst–Tuy, Proposition XI.1.
  - `lead-todo.md`: open small items.
- [`m19/`](m19/): briefs and Claude reviews of the work packages M19-A to M19-G, and of version 1.5 of the paper.
- [`usability/`](usability/): the brief of the usability round and the Claude review of its first package.
- [`gemini-reviews/`](gemini-reviews/): prompts and reports of the Gemini reviews of the packages from M18-D on, the paper
  (versions 1.3 to 1.5) and the note on textbook corrections.
- [`corrections-note/`](corrections-note/): the literature search, briefs and Claude reviews behind the note
  [aiXiv:2612.05112](https://aixiv.online/abs/2612.05112) (source in
  [`notes/textbook-corrections/`](../notes/textbook-corrections/)).
