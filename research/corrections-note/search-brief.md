# Literature search for the collected note on textbook corrections

The Lean library <repository root>/ (read FINDINGS.md first; follow its links into the Lean files and module
docstrings) found several textbook statements that are false as stated. A short collected note (later, in `notes/`)
will present them. Before anything is written, each item needs a thorough search: is it known?

Items (the section "Statements that are false as stated" of FINDINGS.md, except Bolte–Pauwels, which is already
published as a note):
1. Bauschke–Combettes (2nd ed. 2017), Theorem 5.33 (iii) (quasi-Fejér sequences, d_C(x_n) converges).
2. Bauschke–Combettes, Proposition 6.19 (iv) (sri condition with D = L(C), span D closed).
3. Nocedal–Wright (2nd ed. 2006), Theorem 3.6 at c1 = 1/2 (unit step eventually accepted; due to Dennis–Moré).
4. Nocedal–Wright, Theorem 6.1 (SR1 finite termination).
5. Nocedal–Wright, Theorem 6.6 (superlinear convergence of BFGS).
6. Nocedal–Wright, Theorem 17.3, first part (exactness of the l1 penalty).
7. Nocedal–Wright, the remark after Theorem 18.2 (l1 merit function, reduced Hessian).
8. Horst–Tuy (3rd ed. 1996), Theorem I.1 as literally stated.
9. Nesterov, Lectures on Convex Optimization (2018), Theorem 1.3.4 (barrier function method).
10. Neumaier, Interval Methods for Systems of Equations (1990), Lemma 4.5.6 (ii).
Also, more briefly (gaps, not false statements): Nesterov 2018 display after Theorem 2.2.2; Nocedal–Wright Theorem
19.1 read for all iterates; Beck (First-Order Methods in Optimization, 2017) Theorem 8.31 at k = 0.

For each item, search and report:
- official errata lists (Bauschke's and Combettes' pages for BC; Nocedal's/Wright's pages and third-party errata
  lists such as Carreira-Perpiñán's for NW; Beck's page; Springer pages for Nesterov 2004/2018; anything for
  Horst–Tuy and Neumaier); quote the relevant entry or say it is absent;
- the earlier edition's version (BC 1st ed. 2011: number and wording if findable; NW 1st ed. 1999; Nesterov 2004
  "Introductory Lectures"; Horst–Tuy earlier editions) — only what is publicly visible (previews, Google Books
  snippets, lecture notes quoting it);
- the original source the book relies on (e.g. Dennis–Moré 1974 Math. Comp. and 1977 SIAM Review for NW 3.6;
  Conn–Gould–Toint 1991 / Khalfan–Byrd–Schnabel for SR1; Byrd–Nocedal 1989, Powell for BFGS; Han–Mangasarian 1979 for
  exact penalties; Combettes 2001 "Quasi-Fejérian analysis" for BC 5.33; Borwein–Lewis or Bauschke–Borwein for sri;
  Fiacco–McCormick for barrier methods; Alefeld–Herzberger / Neumaier's papers for 4.5.6) and whether the original
  statement has the missing hypothesis, i.e. whether the error is in the book only;
- later literature that states the result correctly, or repeats the error, or points out the problem (papers,
  lecture notes, theses, MathOverflow/Math.SE).
Rules: cite public versions (arXiv, author pages) where they exist; do not download paywalled PDFs through
unofficial sites. Do not put the user's name or machine details into any query. Queries contain only mathematics
and bibliographic terms. Do not contact anyone.

Write the result to research/corrections-note/search.md: one section per item with what you searched,
what you found (with URLs and exact quotes), and a verdict (known / not known / partly known: e.g. stated correctly
in the original but wrong in the book). Your final message summarizes the verdicts in a table and names any item
whose novelty claim would be unsafe.
