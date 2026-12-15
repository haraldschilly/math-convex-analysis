# Draft of the collected note on textbook statements that are false as stated

You work in a git worktree of <repository root>/ on a new local branch `corrections-note` (create it from
the current main if your worktree is not on it). Never push. The note is NOT to be published; the author decides
later. Do not run lake or lean (another agent needs the memory); LaTeX is fine.

Read first: `FINDINGS.md` (section "Statements that are false as stated", and the gaps section), the literature
search `research/corrections-note/search.md` (authoritative for what is known; read the verdict and
"Novelty claim" of each item and follow its wording advice strictly), the existing note
`notes/conservative-local-boundedness/` (style, layout, build script, how Lean names are typeset, the appendix with
the library commit, the author line and the AI disclosure), and for each item the module docstring and the Lean
statements it links (read the Lean code to state counterexamples and corrected statements exactly; every
hypothesis of a Lean statement you state must appear in the note).

Write `notes/textbook-corrections/schilly-textbook-corrections.tex` (+ `references.bib`, `build.sh` like the first
note). Working title: "Ten textbook statements in convex analysis and optimization that are false as stated:
counterexamples checked in Lean" (adjust the count to the items you include). Content:
1. Introduction: the library, how the items were found (formalizing the textbooks, the review agents, Lean forcing
   every hypothesis), what the note claims and does not claim: the books' statements are wrong as printed; for most
   items the correct form is in the original source or known in substance (say so per item, citing it); what is
   added is the explicit counterexample checked by Lean, the corrected statement, and for some items a sharp form.
   State the calibration: for each item the natural and the charitable reading.
2. One section per item, in a fixed shape: the statement as printed (quote exactly what FINDINGS.md/search.md
   quote; do not invent quotations — where you lack the exact wording, paraphrase and say so), what goes wrong in
   the proof, the counterexample (with a short human proof), the corrected statement (with the Lean name), the
   literature status (from search.md), and whether later results of the book are affected. Items: BC Theorem 5.33
   (iii); BC Proposition 6.19 (iv) (with the sharp iff); NW Theorem 3.6 at c1 = 1/2; NW Theorem 6.1; NW Theorem 6.6;
   NW Theorem 17.3 (as an ambiguity: quote "the first-order necessary conditions of Theorem 12.1"); the remark after
   NW Theorem 18.2 (with NW's own "some margin" context); Horst–Tuy Theorem I.1 (as the precise statement of a known
   fact: Rockafellar §32, Bauer's principle); Nesterov Theorem 1.3.4 (classical condition, Forsgren–Gill–Wright);
   Neumaier Lemma 4.5.6 (ii) (with the sharp iff and the H-matrix case). Group them by book or by kind, your choice.
3. A short section on gaps that are not false statements, a few lines each: Nesterov's display after Theorem 2.2.2,
   NW Theorem 19.1 read for all iterates (with the caveat that the counterexample uses a singular consistent Newton
   system), Beck Theorem 8.31 at k = 0, NW Theorem 11.3 (i) (already in the official errata, entry 44).
4. A short discussion: where the errors sit (an "obvious" step, a hypothesis lost between source and book), what
   the authors of books could take from it — modestly, one paragraph.
5. Appendix: the library commit (use the current main HEAD of the worktree), the Lean names per item, how to check
   them; the AI disclosure in the style of the first note (Claude wrote the Lean code and the note; reviews by
   Claude agents and by Gemini; Harald Schilly is responsible).
Length: aim for 15–20 pages. Bibliography: every cited work with full data (DOIs checked at Crossref where you are
not sure; the search file has URLs); public versions (arXiv) where they exist.

Build with the build script; fix errors, undefined references and overfull boxes. Commit on the branch
`corrections-note` ("Draft of the collected note on textbook corrections"), no push. Final message: the branch and
commit, page count, the list of items with the literature status you wrote for each, and anything you were unsure
about (quotations you could not verify, Lean statements that did not match FINDINGS.md).
