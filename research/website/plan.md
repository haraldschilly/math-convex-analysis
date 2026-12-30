# Website rework: plan (W0, 2026-12-30)

Two agents read the live site as the four readers of the `ROADMAP.md` section "Website" (from the HTML, without a browser).
This page has what they found, what we decided from it, and the rules for the work packages.

## What the readers ran into

- **Mathematician, no Lean.** No formula on the site is typeset. The start page names Fenchel–Moreau as plain text and links raw
  Lean names. No page explains how to read a Lean statement, or how the notions of the books (`Γ₀(H)`, `dom f`, `f*`, `∂f`,
  `prox`, `ι_C`) are written here. A row of the book index does not say which declaration is the theorem itself.
- **Lean user.** "I want to prove …" has no row for strong convexity or linear rates, though the theorems exist
  (`StronglyConvexFista.lean`). Examples are only on GitHub, and none has a strongly convex problem.
- **Reader coming from a finding.** The page of findings has 23,000 words. An entry mixes the printed claim, the counterexample, the
  correction and the literature in one paragraph; no list by book, no visible permalink. No page says how to cite.
- **Sceptic.** What is checked, by whom, and what is not guaranteed is spread over the README, `CHECKS.md`, the paper and the
  declaration map. The page of a declaration in the API documentation has no link to its axioms.
- **Technical.** Long Lean names overflow at phone width; no description, preview, canonical link, icon, sitemap, robots.txt or
  404 page; no skip link and no focus style; a line of `ROADMAP.md` that starts with `#44900` becomes a heading; API pages have
  no way back to the site and load files from cdnjs and jsDelivr; the start page loads two badges from GitHub.

## Decisions

1. **The start page gets its own source.** `README.md` stays the page for GitHub and is no longer a page of the site.
2. **Pages written for the site live in `site/pages/*.md`**, one file per page, found by the build without a list to edit. A file
   starts with a comment block of metadata: title for the browser tab, one-sentence description, and the parent in the
   breadcrumb. Subfolders are `topics/` and `examples/`.
3. **Formulas are MathML made at build time** from `$…$` and `$$…$$`: no script, no request to another server.
4. **No JavaScript is needed to read a page.** Scripts only add filters and search. Everything is served from our own site.
5. **Navigation:** Getting started, Theorems, Examples, Book index, Findings, Trust, Papers, API, Map, GitHub. Contents, Design,
   Roadmap, Build and checks and Imprint are in the footer.
6. **Names in backticks** that are declarations of the library link to their API page on every page made for the site, and the
   build fails on a full name that does not exist.
7. **Lean code on a page comes from a file that CI compiles** (`Examples/`, or a declaration's own statement); it is never typed into the page.

## Packages

| | Content | Owns |
|---|---|---|
| **P1** | frame: page discovery, MathML, highlighting, navigation, phone layout, metadata, sitemap, 404, start page (W1, part of W6) | `site/build.py`, `site/style.css`, `site/pages/index.md` |
| **P2** | examples as pages, a new strongly convex example (W3) | `site/examples.py`, `site/pages/examples/`, `Examples/` |
| **P3** | topics I: how to read a statement with a dictionary; convex functions, duality, proximal and monotone operators, fixed points and games (W2) | `site/pages/reading.md`, its files in `site/pages/topics/` |
| **P4** | topics II: algorithms, nonsmooth and nonconvex analysis, neural networks, Newton-type and interval methods, global optimization (W2) | its files in `site/pages/topics/` |
| **P5** | findings: fields, filter by book and kind, permalinks (W5) | `FINDINGS.md`, `site/findings.py` |
| **P6** | trust, papers and citing, search, API pages without other servers, links from the API to the map (W6) | `site/pages/trust.md`, `site/pages/papers.md`, `site/search.py`, `site/api_docs.py`, `CITATION.cff`, `site/imprint.md` |
| **P7** | figures and dependency diagrams as SVG from code (W4) | `site/figures/` |

P1 goes first, P2 to P6 run in parallel on top of it, P7 follows. An independent review reads the mathematics of P2 to P5 and P7
against the Lean statements, and the claims of P6 against the checks.

## Rules for every package

- `AGENTS.md` holds: English, own words, no close paraphrase of a book, no invented result numbers. A result number is taken from the
  docstring of the declaration or from the book index, never from memory.
- **A formula says what the Lean statement says.** Read the Lean statement first; give all hypotheses that matter (space,
  convexity, lower semicontinuity, step sizes, strict inequalities). If a page simplifies, it says so.
- Write for the named reader: short paragraphs, plain words, one idea each, no praise, no history of the project. Explain a term
  or a tool's name at its first use.
- Colours only through the tokens in `site/style.css`; readable in light and dark mode and at 360 px width.
- A package edits only what it owns. What it needs elsewhere it reports.
- `verify/check_site.sh` must pass (python packages `markdown`, `latex2mathml`, `pygments`).

## How to write a page (after P1)

`site/pages/**/x.md` becomes `**/x.html`; the docstring of `site/build.py` has the full description. The file starts with

```
<!--
title: ...            (required)
description: ...      (required, one sentence)
parent: topics/index.html   (default index.html)
label: ...            (name in the breadcrumb, optional)
toc: yes              (optional)
-->
```

- Links: files of the repository relative to its root (`CONTENTS.md`, `ConvexAnalysis/Prox.lean#ConvexAnalysis.prox`); pages of the
  site by their path from the root of the site, also from subfolders (`topics/index.html`, `book-index.html#BC-theorem-5.5`).
- `$...$` and `$$...$$`; `\$` is a dollar. Operator names: `\operatorname{prox}`. An unknown command fails the build.
- `` `name` `` links to the API page, with or without `ConvexAnalysis.` if it is unambiguous.
- `{{statement: fista_rate}}` or `{{statement: fista_rate, variables}}` on a line of its own shows the statement from the source;
  not inside a list or table. `{{count: theorems}}` gives a number from the build.
- `{{figure: name}}` on a line of its own puts in a figure; the names are those of `site/figures/__init__.py`.
- A module `site/examples.py`, `site/findings.py`, `site/search.py` or `site/api_docs.py` may define `pages(site)` and
  `finish(site, pages)`.
