# Literature search for the collected note on textbook corrections

Date: 2026-12-05. Brief: `search-brief.md` in this directory. The search was split into four parts, run in
parallel, and assembled here in the order of the brief; the coordinator spot-checked key claims (see "Coordinator's
check" subsections and the list below). Book wordings were checked against the texts used for the library's
citation checks. "Verified" means the exact text was seen; "inferred" marks conclusions not seen stated. No
paywalled text was obtained through unofficial sites; copies of books on course or file-sharing sites were not
opened. Google Books (API quota, captcha) and the Internet Archive search-inside were not reachable, so earlier
editions could only be checked where the authors or others made text public.

Spot checks by the coordinator: arXiv:2512.17039 (Arakcheev–Bauschke, "Fejér and Fejér* Monotonicity: New Results
and Limiting Examples", 18 Dec 2025) exists and covers quasi-Fejér monotonicity; arXiv:2309.13816 (Liu–Dai, 25 Sep
2023) exists; Bertsekas–Ozdaglar, JOTA 114 (2002), Example 7.3 was read in the author's copy (g1 = x2,
g2 = x1⁶ + x2³, f = −x1⁴ − x2, Fc(x1, 0) = −x1⁴ + c x1⁶ has a local maximum at 0 for every c > 0); NW Theorem 17.3
and (18.36) were read in the book (items 6 and 7).

Contents: errata lists common to the Nocedal–Wright items; items 1–13; side findings; summary table.

## Conventions of the four parts

Part A: Conventions. "Verified" means the exact text was seen in a fetched public document, or in the book text as
checked for the library. "Inferred" marks conclusions drawn from that text. Downloads went to fresh scratch
directories; only text was extracted. Google Books (both the API and the web search inside) and the Internet Archive
"search inside" for the lending copy of BC 2011 were not reachable (quota exhausted, captcha, HTTP 403). So none of
the earlier-edition wording below comes from Google Books snippets.

Part B: Book: J. Nocedal, S. J. Wright, *Numerical Optimization*, 2nd ed., Springer 2006 (NW). The exact wording of the
three theorems was checked against the text of the 2nd edition (Theorem 3.6 on p. 46, Theorem 6.1 on pp. 147–148,
Theorem 6.6 on p. 158 with proof to p. 160).

Part C: Book: J. Nocedal, S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006 (NW).

Part D: Conventions: "verified" means that I saw the exact text, either on a public web page or PDF, or in the
book text the library uses to check citations. The book wordings quoted below (Horst–Tuy, Rockafellar,
Nesterov 2018, Beck) come from that text, extracted with pdftotext; formulas are reconstructed from the
OCR and, where marked, checked against a rendering of the page. "Inferred" marks conclusions I did not
see stated.

## Errata lists for Nocedal–Wright (items 3–7, 12)

### From the search for items 3–5
All of these were read in full. None has an entry on the three problems.

- **Nocedal's book page** https://users.iems.northwestern.edu/~nocedal/book/ links "Errata2 (Second edition,
  August 2006)" → `errata2.pdf` and "Errata1 (First edition, January 2000)" → `errata.html`.
  - https://users.iems.northwestern.edu/~nocedal/book/errata2.html says only "Errata in the Second Edition
    [not yet posted]".
  - https://users.iems.northwestern.edu/~nocedal/book/errata2.pdf, "Corrections to Numerical Optimization,
    Second Edition, Published August 2006 (Last updated May 27, 2008)", 80 entries. Chapter 3 entries: 6 (p. 32),
    7 (pp. 34–35), 8 (p. 40), 9–10 (p. 49), 11 (p. 55), 12 (p. 63). None for pp. 46–47 (Theorem 3.6).
    Chapter 6 entries: 22 (p. 145), 23 and 24 (p. 158), 25 (p. 162). Nothing for pp. 147–148 (Theorem 6.1).
    Entries 23 and 24 fix formulas inside the proof of Theorem 6.6: "23. p. 158, formula (6.57) should be
    M̃k = ‖ỹk‖²/(ỹkᵀs̃k) ≤ (1 + c̄εk)²/(1 − c̄εk)" and "24. p. 158, formula (6.58) should be
    M̃k ≤ 1 + (3c̄ + c̄²εk)/(1 − c̄εk) εk ≤ 1 + cεk". Nothing on the statement of Theorem 6.6, the line search, or
    the closing sentence of its proof (p. 160).
- **Wright's page** https://pages.cs.wisc.edu/~swright/ links "list of typos" →
  https://pages.cs.wisc.edu/~swright/NumericalOptimization/NumOpt2-typos.pdf ("Last updated May 17, 2008",
  79 entries). It is an earlier version of the same list: it lacks Nocedal's entry 12 (p. 63) and is otherwise the
  same (its entries 22 and 23 are the p. 158 formulas). Nothing relevant.
- **First-edition errata** (1999 book), linked from `errata.html`:
  https://users.iems.northwestern.edu/~nocedal/book/1stprint.pdf ("Corrections to First Printing") and
  https://users.iems.northwestern.edu/~nocedal/book/2ndprint.pdf ("Corrections to Second Printing … Last updated
  October 2, 2008"). Relevant entries, from the second list: "2. page 47, line −5. Replace gk by ∇fk in this
  formula." and "4. pages 50-51. In Theorems 3.5 and 3.6 we only need to assume that f is twice continuously
  differentiable (not three times)." The quasi-Newton chapter of the 1st edition is Chapter 8 (about pp. 193–221).
  Its only entries are about p. 208 (the Broyden class needs 0 ≤ φk ≤ 1) and the exercises on pp. 220–221.
- **Carreira-Perpiñán's list**
  https://faculty.ucmerced.edu/mcarreira-perpinan/teaching/EECS260/2026-Spring/errata-miguel.txt (2nd ed.,
  3rd printing, "2010, 2018", and 1st ed., 6th printing, "2005"). Entries touching Chapters 3 and 6 of the 2nd
  edition, quoted in full:
  "- "strongly convex function" appears in several places (eg exercises 3.3, 3.4, 6.1) but is never defined."
  and "- P. 143 l. 14: "the the"." There is no other entry for pp. 30–63 (Ch. 3) or pp. 135–163 (Ch. 6).
  1st edition: "- P. 40, fig. 3.5: the points of tangency are slightly offset wrt their corresponding dotted
  vertical line, which obscures the mean value theorem argument." (Ch. 3). "- P. 220, exercise 8.1: (a) Strict
  (strong) convexity hasn't been defined in the book I think. …" (Ch. 8, quasi-Newton). Nothing on Theorems
  3.5/3.6, SR1 termination or BFGS superlinear convergence.
- **Wolkowicz's typo lists for the 1st edition** (Waterloo courses W01, W02, W03, W04), for example
  https://www.math.uwaterloo.ca/~hwolkowi/henry/teachingandresrchURAsGradsPostdocs/w04/666.w04/typos.html and
  …/w02/fields.w02/typos.html. Chapter 3 entries: "Page 47, above (3.24), the gradient at xk changed notation to
  gk" and remarks on exercises 3.2–3.4 (p. 62). No entries on Chapter 8.
- I found no other course errata for NW (searched "Numerical Optimization Nocedal Wright errata/typos" with
  several variants).

The 1st edition itself (1999) is not publicly viewable. The Google Books API was over its quota and the book's
search-inside page returned nothing. The only full-text hits were unauthorized copies on course and file-sharing
sites, which I did not open. So I could not verify the 1st-edition wording of any of the three theorems.

### From the search for items 6, 7, 12
These lists were read in full. Downloads were saved as text and searched by page number.

- **Official errata, 2nd edition** (Nocedal's page): https://users.iems.northwestern.edu/~nocedal/book/errata2.pdf,
  "Corrections to Numerical Optimization, Second Edition … (Last updated May 27, 2008)", 80 entries. The entries jump
  from p. 344 (Chapter 12) to p. 443 (Chapter 16), then from p. 488 (entry 71, Chapter 16) to p. 600 (entry 72,
  Appendix A). **There is no entry for Chapters 17, 18 or 19** (about pp. 497–597). The HTML page
  https://users.iems.northwestern.edu/~nocedal/book/errata2.html still says "Errata in the Second Edition [not yet
  posted]".
- **Wright's list** (linked from https://pages.cs.wisc.edu/~swright/ as "list of typos"):
  https://pages.cs.wisc.edu/~swright/NumericalOptimization/NumOpt2-typos.pdf, "(Last updated May 17, 2008)". It is
  essentially the same list, with pages 5 … 344, 443 … 488, 600 … 629. **No entry for Chapters 17–19.**
- **Carreira-Perpiñán's list** (UC Merced):
  https://faculty.ucmerced.edu/mcarreira-perpinan/teaching/EECS260/2026-Spring/errata-miguel.txt ("Errata to the 3rd
  printing … 2nd ed. … Miguel A. Carreira-Perpinan, 2010, 2018", plus a list for the 6th printing of the 1st edition,
  2005). The complete entries for Chapters 17–19 of the 2nd edition (pp. 497–597) are:
  - "P. 517: last line and following lines in next page: k should be \mu_k (an easier proof for the 2nd-order
    conditions is obtained by writing w = u + v, where u \in null(A) and v is orthogonal to u)." (By its page number this
    seems to concern the augmented-Lagrangian proof in Section 17.3, not Theorem 17.3. This is inferred, not checked
    against the book.)
  - "P. 530: chapter 14 -> 19."
  - "P. 532: algorithm 18.1 needs "k <- k + 1"."
  - "P. 564ff: the use of the slack variables and their associated Lagrange multipliers is a bit unclear (this also
    happens in earlier discussions of interior-point methods). To get eqs. (19.2) one needs to apply the KKT conditions
    to the problems without slacks s and introduce s afterwards (otherwise, the constraint s >= 0 needs its own Lagrange
    multipliers). In eqs. (19.5) I can't see how to get rid of the Lagrange multipliers for s. In eq. (19.7), the
    Lagrangian ignores the inequality (19.1)."
  - "P. 595: 19.5a: "thatensure"."

  None of these concerns Theorem 17.3, the remark after Theorem 18.2, or Theorem 19.1. The 1st-edition part of the
  list has Chapter 17–18 entries (figures, Frameworks 17.1/17.2, pp. 497, 498, 511, 514, Exercise 18.7). None concerns
  exact penalties or the merit function along the SQP step.
- **1st-edition official errata**: https://users.iems.northwestern.edu/~nocedal/book/errata.html, which links
  `1stprint.pdf` and `2ndprint.pdf` ("Corrections to Second Printing of Numerical Optimization (Last updated October 2,
  2008)", 91 entries). The Chapter 17–18 entries are 73–88 (pp. 498–575). Entry 84 is the closest to item 7:
  "page 548, line 8. The term Dφ(xk ; pk ) should read: "D(φ(xk ; µ); pk )". The same correction should be made in page
  552, line -3". It is notation only. Entries 82–83 (pp. 542–543) fix the reduced-Hessian step formulas
  ("pk = Zk pZ + Yk pY"). No entry concerns exactness hypotheses or the descent claim.
- **Wolkowicz's typo lists for the 1st edition** (Waterloo course pages, e.g.
  https://www.math.uwaterloo.ca/~hwolkowi/henry/teachingandresrchURAsGradsPostdocs/w04/666.w04/typos.html): the last
  entry is p. 487 (Problem 16.4). Nothing for Chapters 17–18.

Side remark, not one of my items: the official 2nd-edition errata entry 44 reads "p. 279, line 11. "at most 1/2" →
"at most 3/4"". This is exactly the slip that FINDINGS.md records for the proof of NW Theorem 11.3 (i). That entry is
therefore already known to the authors, and FINDINGS.md could cite the errata.

## Item 1: Bauschke–Combettes (2nd ed. 2017), Theorem 5.33 (iii): `d_C(x_n)` of a quasi-Fejér sequence converges

The book's wording (2nd ed., checked against the book text):

> Definition 5.32. Let C be a nonempty subset of H and let (x_n) be a sequence in H. Then (x_n) is quasi-Fejér
> monotone with respect to C if (∀x ∈ C)(∃(ε_n) ∈ ℓ¹₊(N))(∀n ∈ N) ‖x_{n+1} − x‖² ≤ ‖x_n − x‖² + ε_n. (5.41)
>
> Theorem 5.33 ... Then the following hold: (i) For every x ∈ C, (‖x_n − x‖) converges. (ii) (x_n) is bounded.
> (iii) (d_C(x_n)) converges. (iv) ...
>
> Proof. ... (iii): Taking the infimum in (5.41) over x ∈ C yields (∀n ∈ N) d²_C(x_{n+1}) ≤ d²_C(x_n) + ε_n. Hence,
> the claim follows from Lemma 5.31.

### Searched
- Errata. The Springer "Correction to" chapter of the 2nd ed. (https://doi.org/10.1007/978-3-319-48311-5_31, read
  through WebFetch after the Springer cookie redirect; curl was stopped by a JavaScript challenge). Bauschke's home
  page https://cmps-people.ok.ubc.ca/bauschke/ and its research.html and links.html (people.ok.ubc.ca timed out).
  Combettes' old page https://pcombet.math.ncsu.edu/ (now only a pointer) and his new page
  https://plcombettes.github.io/ (all links listed). Searched for "Bauschke Combettes errata", "Correction to: Convex
  Analysis and Monotone Operator Theory", and an Obsidian page of Bauschke (HTTP 404).
- 1st edition (2011). The ETH table of contents PDF
  (https://toc.library.ethz.ch/objects/pdf/e01_978-1-4419-9466-0_01.pdf). The authors' own sample PDF "livre1.pdf"
  (cover, front matter, table of contents, the whole of Chapter 5, index; 200 KB). It was formerly at
  https://pcombet.math.ncsu.edu/livre1.pdf and was fetched from the Wayback copy of that author URL
  (20220307233652).
- The original source. P. L. Combettes, "Quasi-Fejérian analysis of some optimization algorithms", in *Inherently
  Parallel Algorithms in Feasibility and Optimization and their Applications*, Elsevier, 2001, from the author's page
  https://plcombettes.github.io/ipa.pdf. Also Combettes, "Fejér monotonicity in convex optimization" (Encyclopedia of
  Optimization), https://plcombettes.github.io/eoo.pdf.
- Later work by Combettes. Combettes–Vũ, "Variable metric quasi-Fejér monotonicity" (arXiv:1206.5705, Nonlinear
  Anal. 2013). Combettes–Pesquet, "Stochastic quasi-Fejér block-coordinate fixed point iterations with random
  sweeping" (arXiv:1404.7536, SIAM J. Optim. 2015).
- Later literature. Queries: "Theorem 5.33(iii)" with Bauschke Combettes quasi-Fejér; quasi-Fejér distance not
  convergent counterexample; "type III" distance; MathOverflow/MSE. Read: Behling–Bello-Cruz–Iusem–Ribeiro–Santos,
  "Fejér* monotonicity in optimization algorithms" (arXiv:2410.08331v3); Arakcheev–Bauschke, "Fejér and Fejér*
  monotonicity: new results and limiting examples" (arXiv:2512.17039v1, Dec 2025); Arakcheev–Bauschke, "On Opial's
  Lemma" (arXiv:2503.22004v2); Pischke, arXiv:2312.01852; Franci–Grammatico survey, arXiv:2111.11374.
- Ermol'ev's original papers (Kibernetika 1969; Ermol'ev–Tuniev) are not public and were not read.

### Found
- **Springer correction (2nd ed., dated 14 January 2020).** It lists corrections in "Chapters 1, 2, 3, 6–13, 17, 18,
  20, 23, 24, 26, 29, 30 and back matter" (search snippet). The full list, as rendered by WebFetch (a summary with
  short verbatim fragments, not a raw copy), has **no entry for Chapter 5**. Its only Chapter 6 entry is the line
  after Eq. (6.3) ("= " replaced by "≤"). So Definition 5.32 and Theorem 5.33 are not corrected.
- **Author pages.** Neither has an errata list. Bauschke's page only says "The second edition of the book Convex
  Analysis and Monotone Operator Theory in Hilbert Spaces, written jointly with Patrick L. Combettes, Springer, has
  appeared in 2017." Combettes' page links only to the Springer book page.
- **1st edition: the topic does not exist there (verified).** The 1st-ed. table of contents lists Chapter 5 as
  "5.1 Fejer Monotone Sequences 75; 5.2 Krasnosel'skii-Mann Iteration 78; 5.3 Iterating Compositions of Averaged
  Operators 82; Exercises 85". The authors' sample PDF contains the whole of Chapter 5 and the index. Neither has
  any quasi-Fejér notion: the index entry is "Fejér monotone, 75, 83, 86, 160, ...", with no "quasi-Fejér".
  **Definition 5.32 and Theorem 5.33 are new in the 2nd edition** (Section 5.4).
- **The original source is correct (verified, Combettes 2001, Definition 1.1).** It distinguishes three types:
  - "Quasi-Fejér of Type I if (∃(ε_n) ∈ ℓ₊ ∩ ℓ¹)(∀x ∈ S)(∀n ∈ N) ‖x_{n+1} − x‖ ≤ ‖x_n − x‖ + ε_n"
  - "Type II if (∃(ε_n) ∈ ℓ₊ ∩ ℓ¹)(∀x ∈ S)(∀n ∈ N) ‖x_{n+1} − x‖² ≤ ‖x_n − x‖² + ε_n"
  - "Type III if (∀x ∈ S)(∃(ε_n) ∈ ℓ₊ ∩ ℓ¹)(∀n ∈ N) ‖x_{n+1} − x‖² ≤ ‖x_n − x‖² + ε_n"

  BC's Definition 5.32 is exactly Type III. The convergence of the distance is claimed **only for Types I and II**:
  - Proposition 3.5 (Type I): "(i) (∀n ∈ N) d_S(x_{n+1}) ≤ d_S(x_n) + ε_n. (ii) (d_S(x_n)) converges." Its proof:
    "(i): Take the infimum over x ∈ S in (2)."
  - Proposition 3.6 (Type II): "(i) (∀n ∈ N) d_S(x_{n+1})² ≤ d_S(x_n)² + ε_n. (ii) (d_S(x_n)) converges."
  - Proposition 3.3 (Type III) lists only boundedness, Type III relative to conv S, convergence of ‖x_n − x‖ for
    x in the closed convex hull, and convergence of ⟨x_n | x − x′⟩. **No distance claim.**
  - Theorem 3.11 adds its distance criterion (iv) only "If S is closed and (x_n) is quasi-Fejér of Type I or II
    relative to S".

  So BC 5.33 (iii) carries a Type I/II result over to Type III. BC's proof is Combettes' Type I proof "take the
  infimum", which needs one ε for all x.
- **Combettes' later papers keep the distinction (verified).**
  - Combettes–Vũ, Definition 3.1, separates φ-quasi-Fejér monotonicity "(∃(η_n))(∀z ∈ C)(∃(ε_n)) ..." (3.1) from
    "stationarily φ-quasi-Fejér monotone ... (∃(ε_n))(∃(η_n))(∀z ∈ C)(∀n)" (3.2). The infimum argument for
    d_C (Proposition 3.4, proof steps (3.8)–(3.10)) assumes "(x_n) ... such that (3.2) is satisfied", i.e. the
    stationary (uniform-error) form.
  - Combettes–Pesquet, Proposition 2.3, allows errors ϑ_n(z), χ_n(z), η_n(z) that depend on z. It claims only a.s.
    boundedness, convergence of ‖x_n − z‖, and weak and strong convergence criteria. No distance claim.
- **Related later literature.**
  - Arakcheev–Bauschke, "Fejér and Fejér* monotonicity" (arXiv:2512.17039, Dec 2025; Bauschke is a BC author). Its
    Example 3.19 ("shadows and distance may fail to converge for Fejér*") works in ℓ² with x_n = e_1 + e_{n/2}
    (n even), e_0 + e_1 (n odd) and M = span(e_{n+1}) (finitely supported vectors orthogonal to e_0). It states
    "(i) ... (x_n) is Fejér* with respect to M" and "(iii) ... the scalar sequence (d_Y(x_n)) = (1, 1, 1, 1, 0, 1,
    0, ...) is not convergent", where Y = {e_0}^⊥ is the closure of M. Its Corollary 7.7 (after Behling et al.
    [arXiv:2410.08331, Theorem 4.2]) says: "Let (x_n) be a Fejér* monotone sequence with respect to a nonempty
    subset M of X. Then (x_n) is quasi-Fejér of Type III with respect to M."
    - Inferred: since d_M = d_Y, these two results together give a sequence that is quasi-Fejér in BC's sense with
      respect to a nonempty convex, **non-closed** set M, with d_M(x_n) not convergent. That is a counterexample to
      BC 5.33 (iii) for convex C.
    - The paper does not make this connection. It cites BC for Proposition 5.4(iii), (iv), 5.7, 5.9 and Theorems
      5.5, 5.11, 5.12, never Theorem 5.33. Section 7 states Combettes' three types correctly.
    - Remark 7.2 says "every property established in [Combettes 2001] for quasi-Fejér Type III sequences is also
      valid for Opial sequences". This is consistent with Combettes 2001 not claiming distance convergence for Type
      III.
  - Arakcheev–Bauschke, "On Opial's Lemma", Example 3.13. An Opial sequence with respect to the closed subspace
    Y = {e_0}^⊥ with "(d_Y(x_n)) = (1, 0, 1, 0, ...) ... not convergent". Inferred: this sequence is not Type III
    with respect to Y (the positive increments are 2y_k, not summable for every y ∈ ℓ²). So it is not itself a
    counterexample to BC 5.33 (iii).
  - No paper, thesis, MathOverflow or MSE post was found that cites "Theorem 5.33(iii)" or points out the error. No
    counterexample with a **closed** convex C (the library's x_k = (−1)^k e_k with the closed convex hull of
    {0} ∪ {e_j}) was found.

### Verdict
**Partly known.** The original source, Combettes 2001, is correct: it proves distance convergence only for uniform
(Type I/II) errors. Combettes–Vũ 2013 explicitly needs "stationary" errors for this argument. The error arises only
in the 2nd edition of BC, which defines quasi-Fejér as Type III. A counterexample for convex, non-closed C follows
implicitly from Arakcheev–Bauschke 2025, Example 3.19 with Corollary 7.7. No erratum exists, and no published text
names BC Theorem 5.33 (iii) as false.

### Novelty claim
**Careful wording needed.**
- Safe: "We found no erratum or published remark that BC Theorem 5.33 (iii) is false. The statement is new in the
  2nd edition. Combettes' original paper states the distance property only for quasi-Fejér sequences of Types I and
  II."
- Safe as far as found: the closed convex counterexample.
- Unsafe: calling the phenomenon itself new. Arakcheev–Bauschke (arXiv:2512.17039) Example 3.19 plus Corollary 7.7
  already give a Type III sequence with non-convergent distance to a convex set. The note should cite this, Combettes
  2001 (Propositions 3.3, 3.5, 3.6) and Combettes–Vũ (the "stationarily" variant).

## Item 2: Bauschke–Combettes (2nd ed.), Proposition 6.19 (iv): `D = L(C)` and `span D` closed imply `0 ∈ sri(D − L(C))`

The book's wording (2nd ed., checked against the book text):

> Proposition 6.19. Let C be a convex subset of H, let K be a real Hilbert space, let L ∈ B(H, K), and let D be a
> convex subset of K. Suppose that one of the following holds: ... (iv) D = L(C) and span D is closed. ... Then
> 0 ∈ sri(D − L(C)).
>
> Proof. ... (iv): Since D − L(C) = D − D = −(D − D) = −(D − L(C)), Proposition 6.4(ii) yields
> cone(D − L(C)) = cone(D − D) = span(D − D) = span D = [closure of span D] = [closure of span(D − D)] =
> [closure of span(D − L(C))].

The step `span(D − D) = span D` fails unless 0 ∈ aff D.

### Searched
- Errata: the same pages as in item 1 (Springer correction chapter, both author pages). Queries: "Bauschke Combettes
  Proposition 6.19 error OR erratum OR mistake OR typo strong relative interior", "Proposition 6.19(iv)" Bauschke
  Combettes, "D = L(C) and span D is closed", MathOverflow/MSE on BC and sri.
- 1st edition: the ETH table of contents; the authors' sample PDF (index); Becker–Combettes, "An algorithm for
  splitting parallel sums of linearly composed monotone operators" (https://plcombettes.github.io/jnca2.pdf, J.
  Nonlinear Convex Anal. 2014), which cites the 1st ed. Google Books and the archive.org search inside could not be
  used (see the top of this file).
- Sources on sri and qualification conditions: Boţ–Csetnek–Wanka (arXiv:0906.0453, 2009), "Regularity conditions via
  generalized interiority notions in convex optimization"; Long–Mordukhovich–Nam (arXiv:2307.15869, 2023),
  "Generalized relative interiors and generalized convexity in infinite dimensions"; search on Zălinescu's intrinsic
  core and closed affine hull. Zălinescu's book (2002), Simons' "From Hahn–Banach to Monotonicity", Attouch–Brezis
  (1986) and Rodrigues–Simons (1988) have no public text, so their wording was not checked directly.

### Found
- **Errata.** The Springer correction chapter has one Chapter 6 entry only: the line after Eq. (6.3) ("=" → "≤").
  There is no entry for Proposition 6.19. No author errata page exists (see item 1).
- **1st edition.** Wording **not verified**.
  - Section "6.2 Generalized Interiors" runs pp. 90–96 (ETH table of contents). The index of the authors' sample PDF
    has "strong relative interior, 90, 95, 96, 209, 210, 212, 215, 217, 234, 236, 381".
  - Becker–Combettes, citing "[2] ... Springer, New York, 2011", write "(ii)⇒(i): This follows from [2, Proposition
    6.19(i)]" for a closed-subspace condition. Inferred: the 1st ed. also has a Proposition 6.19 listing sri
    conditions, with (i) as in the 2nd ed.
  - Whether item (iv) is in the 1st ed. could not be checked.
- **The sharp condition follows from classical facts (verified quotes).**
  - Boţ–Csetnek–Wanka (2009), citing Zălinescu and others: "x ∈ sqri(U) ⇔ x ∈ icr(U) and aff(U) is a closed linear
    subspace of X." (3) Here sqri is BC's sri: cone(U − x) is a closed linear subspace.
  - Long–Mordukhovich–Nam (2023), Proposition 3.10: "Let Ω be a nonempty convex set in X. Then ... sqri(Ω) = iri(Ω)
    if aff(Ω) is closed, ∅ otherwise."
  - BC's own Example 6.10: "Let C be a nonempty convex subset of H such that C = −C. ... (ii) Suppose that span C is
    closed. Then 0 ∈ sri C."
  - Inferred: applied to U = D − D (symmetric, with 0 ∈ icr U), these give the library's sharp form: 0 ∈
    sri(D − D) iff span(D − D) is closed. So the corrected (iv) is an immediate consequence of known results.
  - Boţ–Csetnek–Wanka also list the classical condition "(RC4F) ... aff(dom f − dom g) is a closed linear subspace of
    X and 0 ∈ icr(dom f − dom g)". This is the closedness of the affine hull of the difference set, not of span D.
- **Origin of (iv).** No source states the condition "D = L(C) and span D closed" (or "dom f = dom g and span dom f
  closed"). It looks like BC's own addition to the list. Inferred, not verified.
- **Later literature.** Papers cite Proposition 6.19 (i), (vii), (viii) and (x) (e.g. arXiv:2006.06995, 2408.07235).
  No citation of (iv) was found, and no remark that it is false. The library's own check found that BC never cite
  (iv) internally.

### Verdict
**Partly known.** The correct statement (0 ∈ sri(D − D) iff the span of D − D is closed) follows directly from
classical characterizations (Zălinescu's sqri = icr when the affine hull is closed, as quoted by Boţ–Csetnek–Wanka
2009 and Long–Mordukhovich–Nam 2023) and from BC's own Example 6.10 (ii). The error in BC's item (iv) itself, which
uses span D instead of span(D − D), is in no erratum and in no publication found.

### Novelty claim
**Careful wording needed.**
- Safe: "the slip in Proposition 6.19 (iv) appears not to have been noted (no erratum, no published remark)".
- Not new: the corrected condition is a direct consequence of known results, so it should be presented as such,
  citing Zălinescu (via Boţ–Csetnek–Wanka (3)), Long–Mordukhovich–Nam Prop. 3.10 and BC Example 6.10 (ii).
- Do not claim anything about the 1st edition: its wording of (iv) could not be checked.

## Item 3: NW Theorem 3.6 at c1 = 1/2 (unit step eventually admissible)

### Searched
- The errata lists above.
- Dennis–Moré 1974 (Math. Comp. 28): the AMS page returned HTTP 403. I read instead the authors' technical report
  version, Cornell TR 73-157 (Jan. 1973), https://hdl.handle.net/1813/5979. It is a scan, which I rendered and
  read page by page.
- Dennis–Moré 1977 (SIAM Review 19): its technical report version, Cornell TR 74-217 (Nov. 1974),
  https://ecommons.cornell.edu/entities/publication/219e364e-f1a0-4c76-b544-bb4a86437eb1 (scan, read page by page).
- Moré–Sorensen, "Newton's method", Argonne report ANL-82-8 (1982), https://www.osti.gov/servlets/purl/5326201
  (later in G. H. Golub (ed.), *Studies in Numerical Analysis*, MAA 1984).
- Dennis–Schnabel 1983 Theorem 6.3.4: no public text found (queries "Theorem 6.3.4" "Dennis and Schnabel", etc.).
  Not verified. Kelley 1999, Sun–Yuan 2006 and Bonnans et al.: no legitimate public text found. Not checked.
- Web queries: "c1 ≤ 1/2" / "c1 < 1/2" with Wolfe, Dennis–Moré, unit step, "admissible for all k greater than a
  certain index", Armijo "c1 = 1/2" counterexample, "why c1 < 1/2", Math.SE/SciComp (no hits), lecture notes.
- Lecture notes read: UW-Madison CS 726 (Spring 2023) Lectures 20 and 21, Carreira-Perpiñán's EECS260 notes,
  Heidelberg "Nonlinear Optimization" notes (2024), CMU/other slides found by the searches.

### Found
- **NW 2nd ed., p. 46** (verified): "Theorem 3.6. Suppose that f : IRⁿ → IR is twice continuously
  differentiable. Consider the iteration xk+1 = xk + αk pk, where pk is a descent direction and αk satisfies the
  Wolfe conditions (3.6) with c1 ≤ 1/2. If the sequence {xk} converges to a point x* such that ∇f(x*) = 0 and
  ∇²f(x*) is positive definite, and if the search direction satisfies (3.35) … then (i) the step length αk = 1 is
  admissible for all k greater than a certain index k0; and (ii) if αk = 1 for all k > k0, {xk} converges to x*
  superlinearly." NW give no proof. The next remark is: "It is easy to see that if c1 > 1/2, then the line search
  would exclude the minimizer of a quadratic, and unit step lengths may not be admissible." The chapter notes
  (p. 62) say: "Theorem 3.6 is due to Dennis and Moré." NW's bibliography lists only Dennis–Moré 1977 (SIAM
  Review, ref. [91]), not the 1974 Math. Comp. paper.
- **Dennis–Moré 1977, TR 74-217 version, §6, pp. 35–38** (verified from the scan): condition "(6.7)
  f(xk + λk pk) ≤ f(xk) + αλk⟨∇f(xk), pk⟩, α ∈ (0,1/2)." The text continues: "The reason for choosing α < 1/2 is
  that with this choice, Theorem 6.4 shows that if {xk} converges to a local minimizer of f at which ∇²f(x*) is
  positive definite, and {pk} converges to the Newton step −∇²f(xk)⁻¹∇f(xk) in both length and direction, then
  λk = 1 will satisfy (6.7) for all sufficiently large k." Then: "Theorem 6.4: Let f: Rⁿ → R be twice continuously
  differentiable in an open set D and consider iteration (6.6) where ⟨∇f(xk), pk⟩ < 0 and λk is chosen to satisfy
  (6.7) and (6.8). If {xk} converges to a point x* in D at which ∇²f(x*) is positive definite and (6.10)
  lim ‖∇f(xk) + ∇²f(xk)pk‖/‖pk‖ = 0, then there is an index k0 ≥ 0 such that λk = 1 is admissible for k ≥ k0.
  Moreover, ∇f(x*) = 0 and {xk} converges superlinearly to x*." The proof uses the strict inequality: "(6.12)
  f(xk + pk) − f(xk) − 1/2⟨∇f(xk), pk⟩ ≤ (1/2 − α)η‖pk‖²."
  So the source NW cite has the strict condition α < 1/2, and the slip c1 ≤ 1/2 is NW's.
  A side observation (TR version; the journal version was not checked): read literally, Dennis–Moré's
  "Moreover … converges superlinearly" does not require the unit step to be taken. The proof appeals to their
  Theorem 3.1, which needs λk → 1 (TR p. 34: "as long as {μk} and {λk} converge to zero and unity, respectively,
  iteration (6.5) is superlinearly convergent"). NW's part (ii) adds the missing "if αk = 1 for all k > k0".
- **Dennis–Moré 1974, TR 73-157 version** (verified, read in full as a scan): the paper treats the
  characterization (Theorem 2.2), DFP with exact line searches and without line searches, other methods, and
  concluding remarks. It has no Armijo or Wolfe unit-step acceptance theorem. The unit-step result is from the 1977
  survey.
- **Moré–Sorensen, ANL-82-8, p. 19** (verified from the scan), about the stopping rule SR(μ, η) with
  φ(α) ≤ φ(0) + αμφ′(0): "We assume that μ < ½ because if φ is a quadratic with φ′(0) < 0 and φ″(0) > 0 then the
  global minimizer α* of φ satisfies φ(α*) = φ(0) + ½α*φ′(0), and thus α* satisfies (4.5) only if μ ≤ ½. The
  restriction μ < ½ also allows α = 1 to be ultimately acceptable to Newton and quasi-Newton methods; failure to
  take μ < ½ prevents these methods from converging superlinearly." This is the clearest classical statement that
  the strict inequality is needed. They give no counterexample.
- **Later texts with the correct strict condition** (verified): Heidelberg notes (E. Herberg, 2024,
  https://scoop.iwr.uni-heidelberg.de/teaching/2024ss/lecture-nonlinear-optimization/nonlinear-optimization-lecture-notes.pdf)
  use "Armijo parameter σ ∈ (0, 1/2)" throughout. Jin–Mokhtari, arXiv:2404.16731 (BFGS with Armijo–Wolfe) assume
  "0 < α < β < 1 and 0 < α < 1/2" and that "the line search always starts by testing the unit step size".
- **Repeats NW's c1 ≤ 1/2** (verified): UW-Madison CS/ISyE/Math/Stat 726, Spring 2023, Lecture 21,
  https://pages.cs.wisc.edu/~yudongchen/cs726_sp23/Lecture_21_quasi_Newton.pdf: "Theorem 1 (Theorem 3.6 in
  Nocedal-Wright). … αk satisfies Weak Wolfe Conditions (WWC) with c1 ≤ 1/2. …". The ½ is typeset as a fraction,
  which pdftotext extracts as "12".
- **No explicit counterexample or remark on c1 = 1/2** was found in papers, lecture notes or Q&A sites. The Q&A
  searches returned no hits. Search engines found only the standard explanation that ½ is the threshold for
  quadratics, which is NW's own remark.

### Verdict
**Partly known.** The source NW cite (Dennis–Moré 1977, Theorem 6.4) is stated correctly with α ∈ (0, 1/2).
Moré–Sorensen (1982/84) say explicitly that μ < ½ is needed for the unit step to be "ultimately acceptable". NW's
"c1 ≤ 1/2" is a slip of the book only. It is not in any errata list and is repeated in at least one recent course
(UW-Madison 2023). I found no published counterexample at c1 = 1/2.

### Novelty claim
**Careful wording needed.** It is safe to say: NW's Theorem 3.6 admits c1 = 1/2, unlike its source, and no
errata list records this. It is also safe to say we found no explicit counterexample at c1 = 1/2 in the literature,
and to present x²/2 − x⁴/4 as a concrete one. It is unsafe to suggest that the need for the strict inequality is
new. Dennis–Moré build their theorem on α < 1/2, and Moré–Sorensen state that "failure to take μ < ½ prevents these
methods from converging superlinearly". Cite both as the correct form.

## Item 4: NW Theorem 6.1 (SR1 finite termination on a strongly convex quadratic)

### Searched
- The errata lists above (nothing for pp. 147–148 or for 1st-ed. Ch. 8).
- Dennis–Moré 1977, TR 74-217 version, §7 (verified from the scan).
- Fiacco–McCormick 1968 and Fletcher, *Practical Methods of Optimization*: no legitimate public text. The only
  copies found were unauthorized and were not opened. I relied on works that quote them.
- Conn–Gould–Toint 1991 (Math. Prog. 50) and Khalfan–Byrd–Schnabel 1993 (SIAM J. Optim. 3): no public full text.
  The DTIC report ADA233965 returned HTTP 403. I used the OpenAlex abstract of KBS.
- Queries: "SR1 quadratic termination n+1", "at most n steps" SR1, "Fiacco and McCormick" SR1, "Theorem 6.1"
  Nocedal Wright SR1, "hereditary" SR1 denominator vanishes, Math.SE.
- Lecture notes and papers read: Leyffer's ANL lecture notes (2016), NTNU TMA4180 slides (2014, 2021), Andrei's
  technical reports, Ye–Lin–Zhang–Chang arXiv:2105.07162, Lin–Ye–Zhang JMLR 23 (2022),
  Ansari-Önnestam–Forsgren arXiv:2407.03072, Carreira-Perpiñán's EECS260 notes.

### Found
- **NW 2nd ed., pp. 147–148** (verified): "Theorem 6.1. Suppose that f : IRⁿ → IR is the strongly convex quadratic
  function f(x) = bᵀx + ½xᵀAx, where A is symmetric positive definite. Then for any starting point x0 and any
  symmetric starting matrix H0, the iterates {xk} generated by the SR1 method (6.25), (6.28) converge to the
  minimizer in at most n steps, provided that (sk − Hk yk)ᵀyk ≠ 0 for all k. Moreover, if n steps are performed,
  and if the search directions pi are linearly independent, then Hn = A⁻¹." In NW's proof, the linearly
  independent case ends with "the next iterate xn+1 will be the solution", which is n + 1 steps. The dependent
  case derives Hk yk = sk at the first dependent step, which contradicts the hypothesis, and then uses "the
  nonsingularity of Hk". NW's chapter notes give no source for Theorem 6.1.
- **Dennis–Moré 1977, TR 74-217, pp. 41–42** (verified): "The following theorem, essentially due to Fiacco and
  McCormick (1968), shows that this method has very interesting behavior when it is applied to a quadratic
  functional. Theorem 7.1: Let A ∈ L(Rⁿ) be a nonsingular symmetric matrix, and set yk = Ask for 0 ≤ k ≤ m where
  {s0,…,sm} spans Rⁿ. Let H0 be symmetric and for k = 0,…,m generate the matrices (7.6) Hk+1 = Hk + (sk − Hkyk)
  (sk − Hkyk)ᵀ/⟨sk − Hkyk, yk⟩ where it is assumed that (7.7) ⟨sk − Hkyk, yk⟩ ≠ 0. Then Hm+1 = A⁻¹." They go on:
  "The gist of Theorem 7.1 lies in the fact that if we have an iteration of the form xk+1 = xk + sk and (7.7)
  holds, then the use of (7.6) allows one to minimize a quadratic functional in a finite number of steps.
  Unfortunately, there is no guarantee that (7.7) will hold although it is not difficult to show that if
  A⁻¹ − H0 is semidefinite (positive or negative) and if {Hk} is generated by (7.6) when (7.7) holds, and
  Hk+1 = Hk otherwise, then Hm+1 = A⁻¹."
  This classical form is a statement about matrices for *given* spanning steps, so the denominator condition can
  hold. It gives no step count, and its skip variant comes with a semidefiniteness assumption. NW recast it for the
  steps the method itself generates, where the condition cannot hold "for all k".
- **n + 1 in the classical literature:**
  - Andrei, technical reports XXITR5/XXITR7 (https://camo.ici.ro/neculai/XXITR5.pdf,
    https://camo.ici.ro/neculai/XXITR7.pdf), verified: "Fiacco and McCormick [1968] showed that if the search
    directions are linearly independent and the denominator of (4) is always non-zero, then the SR1 method without
    line searches minimize a strongly convex quadratic function in at most n + 1 steps. In this case Bn+1 is
    exactly the Hessian of the quadratic function." (The "+" is dropped in the PDF text; "Bn 1" clearly means
    Bn+1.)
  - Leyffer, "Optimization: Applications, Algorithms, and Computation" (2016),
    https://wiki.mcs.anl.gov/leyffer/images/0/05/NonLinOpt.pdf, verified, in Fletcher's notation (δ, γ, B for the
    inverse): "Theorem 4.2.1 (Quadratic Termination of the Rank-One Formula) If the rank-one formula, (4.6), is
    well defined, and if δ(1), …, δ(n) are linearly independent, then the rank-one method terminates in at most
    n + 1 steps with B(n+1) = H⁻¹ for a quadratic function with positive definite Hessian." The notation suggests
    this follows Fletcher's *Practical Methods of Optimization* (inferred, not verified).
  - Khalfan–Byrd–Schnabel 1993 (abstract via OpenAlex, doi:10.1137/0803001): "the SR1 method with a line search is
    (n + 1)-step q-superlinearly convergent".
  - Lin–Ye–Zhang, JMLR 23 (2022), https://jmlr.org/papers/volume23/21-1282/21-1282.pdf: "for the SR1 update, our
    bound recovers the classical result of Nocedal and Wright (2006, Theorem 6.1), showing that the update stops
    after finite steps because Gd = A and λd+1 = 0". Their own count is d + 1.
- **Repeats NW's "at most n steps"** (verified):
  - NTNU TMA4180 slides 2014, https://www.math.ntnu.no/emner/TMA4180/2014v/Misc/lecture09.pdf: "Theorem 6.1, N&W
    Exact in n steps on convex quadratic functions (if updates never skipped)".
  - NTNU TMA4180 2021 (E. Köbis), https://wiki.math.ntnu.no/_media/tma4180/2021v/lecture19_20.pdf: NW's statement
    word for word.
  - Ye–Lin–Zhang–Chang, arXiv:2105.07162, Remark 2: "Theorem 6.1 of Nocedal & Wright (2006) shows that the vanilla
    SR1 can solve a quadratic function at most n steps given the condition that uₖᵀ(A − AGₖ⁻¹A)uₖ ≠ 0 for all k".
    Their Corollary 2 claims "Let f(x) be quadratic and initial Hessian approximation A ⪯ G0. Then SR1 find the
    minimizer of the objective function at most n steps."
    My own check, to be verified before use: their Algorithm 1 takes xk+1 = xk − Gk⁻¹∇f(xk). The library's
    1-D example, A = 1, x0 = 1, G0 = 2 (that is, H0 = 1/2, which satisfies A ⪯ G0), gives x1 = 1/2 and x2 = 0, so
    it needs two steps with n = 1. Their proof applies Theorem 1 at k = n, although Theorem 1's hypothesis
    uᵢᵀ(Gᵢ − A)uᵢ > 0 fails at i = n. The count n is right when G0 − A is singular, for example
    G0 = λmax(A)·I.
- **Points out the problem:** nobody that I found. Dennis–Moré note that (7.7) is not guaranteed. The NTNU 2014
  slide adds "(if updates never skipped)". Ye et al. call NW's condition an "extra assumption" that their result
  avoids. No source says that NW's hypothesis is vacuous, that "n" should be "n + 1", or that Hk can become
  singular from a positive definite H0 and stall the skip variant.

### Verdict
**Partly known.** The classical sources state the result in a correct form: Dennis–Moré's Theorem 7.1 (for given
spanning steps, "essentially due to Fiacco and McCormick"), and "at most n + 1 steps" in Fiacco–McCormick as quoted
by Andrei and in Fletcher-style notes. The "n steps" bound and the hypothesis "for all k", which cannot be
satisfied, are NW's, and lecture slides and two recent papers repeat them. None of the errata lists has an entry.
The vacuity and the singular-Hk stall are not pointed out anywhere I found.

### Novelty claim
**Careful wording needed.** Do not claim that "n + 1" is a new correct bound: it is the classical count
(Fiacco–McCormick, Fletcher, Khalfan–Byrd–Schnabel), and NW's own proof says xn+1. Safe claims: NW's statement
deviates from the classical one; its hypothesis cannot hold along SR1 iterates (NW's own proof derives Hk yk = sk at
the dependent step); with the satisfiable reading the bound n fails (1-D example); and under the skip convention a
positive definite H0 can produce a singular H1 and a stall. Dennis–Moré's remark that (7.7) is not guaranteed, and
their semidefinite skip variant, should be cited as related prior observations.

## Item 5: NW Theorem 6.6 (superlinear convergence of BFGS)

### Searched
- The errata lists above. Only formula fixes (6.57) and (6.58) inside the proof.
- Byrd–Nocedal 1989 (SIAM J. Numer. Anal. 26, 727–739): no public full text. I got the abstract from Crossref and
  OpenAlex (doi:10.1137/0726042). Queries for a preprint or for the theorem as quoted elsewhere found nothing.
- Powell 1976 (SIAM-AMS Proc. IX), Griewank–Toint 1982 (Numer. Math. 39): no public text or abstract (OpenAlex has
  none). Not checked.
- Nocedal, "Theory of algorithms for unconstrained optimization", Acta Numerica 1992: no public full text.
- Nocedal–Yuan 1993, "Analysis of a self-scaling quasi-Newton method", Math. Prog. 61, from Yuan's page:
  https://lsec.cc.ac.cn/pub/yyx/papers/MP-61-1993-19-37.pdf (read).
- Moré–Sorensen ANL-82-8 (above). Dennis–Moré 1977 TR (above).
- Queries: "Theorem 6.6" BFGS superlinear Nocedal Wright, Byrd Nocedal 1989 statement, BFGS superlinear unit step
  line search, lecture notes repeating NW 6.6, arXiv BFGS rate papers (2404.16731, 2003.09174, 2004.14866).

### Found
- **NW 2nd ed., p. 158** (verified): "Theorem 6.6. Suppose that f is twice continuously differentiable and that
  the iterates generated by the BFGS algorithm converge to a minimizer x* at which Assumption 6.2 holds. Suppose
  also that (6.52) holds. Then xk converges to x* at a superlinear rate." Assumption 6.2 is only "The Hessian
  matrix G is Lipschitz continuous at x*". The proof ends (p. 160): "The limit (3.36) and Theorem 3.6 imply that the
  unit step length αk = 1 will satisfy the Wolfe conditions near the solution, and hence that the rate of
  convergence is superlinear." Algorithm 6.1 (p. 140) asks only that "αk is computed from a line search procedure
  to satisfy the Wolfe conditions (3.6)". The surrounding text contains the missing hypotheses:
  - §3.3 (p. 46), for quasi-Newton methods: "The line search algorithm will always try the step length α = 1
    first, and will accept this value if it satisfies the Wolfe conditions. … This implementation detail turns
    out to be crucial in obtaining a fast rate of convergence."
  - §6.1 "Implementation" (p. 142): the line search "should always try the step length αk = 1 first, because this
    step length will eventually always be accepted (under certain conditions), thereby producing superlinear
    convergence".
  - The proof uses G*^{1/2} and G*^{-1/2} with "x* is a minimizer of f" (p. 157). Positive definiteness comes only
    from Assumption 6.1 of the preceding global theorem (6.5), where (6.52) is said to follow ("An extension of the
    analysis just given shows that the rate of convergence of the iterates is linear … (6.52). We will not prove
    this claim").
  - After Theorem 3.6 (p. 47) NW remark that for c1 > 1/2 "unit step lengths may not be admissible".
- **Byrd–Nocedal 1989**, abstract (Crossref, verified): "The BFGS method for unconstrained optimization, using a
  variety of line searches, including backtracking, is shown to be globally and superlinearly convergent on
  uniformly convex problems." So the original setting is uniformly convex, which makes the Hessian positive
  definite, and the line searches include backtracking, which starts from the unit step. I could not see the
  exact theorem: whether it assumes c1 < 1/2 and the unit step tried first is not verified.
- **Nocedal–Yuan 1993, pp. 28–29** (verified): "superlinear convergence would be obtained if the steplength αk is
  chosen appropriately. Byrd, Liu and Nocedal (1991, Lemma 3.2), show that if (4.1) and (4.2) hold, then setting
  αk = 1 for all large k gives a Q-superlinear rate of convergence (this is just a restatement of the well-known
  Dennis and Moré (1974) condition). The BFGS method satisfies (4.1) and (4.2), so that asymptotically only one
  function evaluation per iteration is needed if the trial value αk = 1 is always used in the line search." Also:
  "For general steplengths, Lemma 3.2 of Byrd, Liu and Nocedal (1990) implies that superlinear convergence is
  obtained only if …". So the authors' own papers tie the superlinear rate to unit steps.
- **Dennis–Moré 1977 TR, Theorem 6.4** (see item 3). Its "Moreover … superlinearly" has the same unstated
  dependence on λk = 1 (TR version).
- **Moré–Sorensen ANL-82-8, p. 57** (verified, OCR): about Powell's BFGS result: "if f … is convex on the level
  set Ω, then {∇f(xk)} converges to zero. Moreover, if {xk} converges to x* and ∇²f(x*) is positive definite,
  then {xk} converges superlinearly to x*." This is in their setting μ < ½ (item 3), and the Hessian is assumed
  positive definite.
- **Correct modern statements:** Jin–Mokhtari, arXiv:2404.16731: superlinear rate when "the line search always
  starts by testing the unit step size", with 0 < α < 1/2.
- **Repeats NW 6.6** (verified):
  - NTNU TMA4180 2021 (E. Köbis), https://wiki.math.ntnu.no/_media/tma4180/2021v/lecture19_20.pdf: "Theorem
    (Theorem 6.6 in N&W) Suppose that f : Rⁿ → R is twice continuously differentiable and that the iterates
    generated by the BFGS algorithm converge to a minimizer x∗ at which Assumption 2 above holds. Suppose also that
    Σ‖xk − x∗‖ < +∞ holds. Then {xk} converges to x∗ at a superlinear rate."
  - NTNU 2014 slides (URL in item 4) give a shortened version with the same hypotheses.
  - UW-Madison 2023 Lecture 21 restates Theorem 3.6 with c1 ≤ 1/2 (item 3).
- **Points out the problem:** nobody that I found, in errata, papers, notes or Q&A sites.

### Verdict
**Partly known.** In the literature the needed hypotheses are standard: unit step tried first, Armijo constant below
1/2, and a positive definite Hessian (uniform convexity in Byrd–Nocedal's abstract, positive definite ∇²f(x*) in
Moré–Sorensen, unit steps in Nocedal–Yuan). NW mention them in the surrounding text (§3.3, §6.1 Implementation,
Assumption 6.1), but the statement of Theorem 6.6 and Algorithm 6.1 omit them. No errata entry and no published
remark notes the gap, and lecture slides repeat the statement verbatim.

### Novelty claim
**Careful wording needed.** Frame it as a gap in the theorem statement, not as a new mathematical insight. That
quasi-Newton superlinear convergence needs unit steps, c1 < 1/2 and a positive definite Hessian is classical
(Dennis–Moré, Moré–Sorensen, Nocedal–Yuan), and NW's own text states the unit-step proviso in §3.3 and §6.1.
Defensible claims:
- the theorem as stated, for Algorithm 6.1 with arbitrary Wolfe steps and only Assumption 6.2, is false;
- the concrete counterexamples (x² with steps 1/2, for (c1, c2) = (1/4, 1/2) and (3/4, 7/8); x⁴ with unit steps)
  appear not to be published;
- no errata list mentions the gap.
Avoid "new" for the observation that c1 > 1/2 rules out superlinear convergence. It follows at once from NW's remark
after Theorem 3.6 and from Moré–Sorensen.

## Item 6: NW Theorem 17.3, first part (exactness of the ℓ1 penalty without a constraint qualification)

### Searched
- Errata lists (above).
- Queries for the theorem wording ("strict local solution" "first-order necessary conditions" ℓ1 penalty μ > μ*),
  the 1st edition (Theorem 15.x/17.x, "merit functions"), Han–Mangasarian 1979 (abstract, Theorem 4.4, Theorem 4.6),
  Pietrzykowski, Charalambous, Fletcher Theorem 14.3.1, Bertsekas, calmness (Burke 1991), "KKT multipliers exist but
  not exact", "admits Lagrange multipliers" "exact penalty" counterexample, and "Theorem 17.3" with "constraint
  qualification".
- Pages read: Burke 1991 survey (author's reprint); Bertsekas–Koksal 2000 and Bertsekas–Ozdaglar 2002 (author's page,
  MIT); Springer abstract page of Han–Mangasarian; arXiv 2309.13816; NTNU TMA4180 lecture 17; Diehl's lecture notes;
  Carreira-Perpiñán's lecture notes; arXiv 2404.16826.
- Blocked or not used: the DTIC report ADA063998 (HTTP 403 for automated access); Google Books API (quota exhausted).
  Copies of the book or of Han–Mangasarian on course sites, academia.edu and Springer proxy mirrors were deliberately
  not opened.

### Found
**(a) Errata.** No entry in any list (see above).

**(b) 1st edition.** I could not find a publicly visible copy of the 1999 wording or number. The 1st-edition errata
have no relevant entry. Not verified.

**Wording of the 2nd edition (needs a check against the book).** The NTNU slides reproduce the theorem with an explicit
reference to Theorem 12.1. The library's docstring does not quote that phrase, so I cannot tell whether "of Theorem
12.1" is NW's wording or the lecturer's. NTNU TMA4180 (2021), lecture 17 (E. Köbis),
https://wiki.math.ntnu.no/_media/tma4180/2021v/lecture17.pdf:
> "Suppose that x∗ is a strict local minimizer of the nonlinear programming problem (P) at which the first-order
> necessary conditions of Theorem 12.1 in N&W are satisfied with Lagrange multipliers λ∗i , i ∈ E ∪ I. Then x∗ is a
> local minimizer of (Ppenalty ) for all µ > µ∗ , where µ∗ = ||λ∗ ||∞ = max |λ∗i |. If, in addition, the second-order
> sufficient conditions of Theorem 12.6 in N&W hold and µ > µ∗ , then x∗ is a strict local minimizer of (Ppenalty ).
> For the proof, see Theorem 4.4 in S. P. Han, O. L. Mangasarian …"

If NW's text really says "the first-order necessary conditions of Theorem 12.1", then the reading "LICQ included" is
more natural than FINDINGS.md suggests, because Theorem 12.1 assumes LICQ. **Please check the exact sentence in the
book before writing the note.** Diehl's exam summary (https://www.syscop.de/files/2015ws/numopt/numopt_0.pdf, App. B)
gives it without "of Theorem 12.1": "Suppose that x∗ is a strict local solution of the NLP at which the first-order
necessary conditions are satisfied ,with Lagrange multipliers λ∗i …".

**(c) Original sources.**
- **Han–Mangasarian 1979** (Math. Programming 17, 251–269, doi:10.1007/BF01588250). The Springer abstract page was
  fetched; its tool allowed only short quotes: "It is shown that the existence of a strict local minimum satisfying
  the constraint qualification" [of Mangasarian–Fromovitz, ref. [16]] "or McCormick's second order sufficient
  optimality condition implies the existence of a class of exact local penalty functions …", and "A lower bound to the
  penalty parameter is given by a norm of the optimal Lagrange multipliers" (the dual norm). A search-engine snippet
  of the paper's introduction reads "Theorem 4.4 shows that for sufficiently large but finite α, P(x, α) has a local
  minimum point at any strict local minimum point x̄ of (1.1) which satisfies the constraint qualification of [16]";
  this was seen as a snippet only. So the original first-order result **has a constraint qualification (MFCQ)**.
  The second-order result (Thm. 4.6) needs no CQ.
- **Burke 1991**, "An exact penalization viewpoint of constrained optimization", SIAM J. Control Optim. 29(4),
  968–998, author's reprint https://sites.math.washington.edu/~burke/papers/reprints/10-Exact-Penalty.pdf. His
  historical review (Section 6) confirms the hypotheses:
  > "Han and Mangasarian … show that if the Mangasarian-Fromovitz constraint qualification is satisfied at a strict
  > local solution x̄ to P, then there exists an ᾱ ≥ 0 such that x̄ is a local solution to Pα for all α ≥ ᾱ."

  On the second-order results:
  > "Charalambous [13, Thm. 2], Han and Mangasarian [33, Thm. 4.6], and Lasserre [44, Thm. 2] essentially show that if
  > K-T(x̄) ≠ ∅ and the second-order sufficiency condition of Pennisi … holds for some y ∈ K-T(x̄), then x̄ is a strict
  > local minimum for Pα for all α > ‖y‖∞. These results do not require the imposition of the basic constraint
  > qualification (2.7)."

  On Pietrzykowski 1969: "He shows that if x̄ is a strict local minimum for P near which f and g are differentiable and
  at which ∇g(x̄) is surjective, then x̄ is a strict local minimum for Pα for all α sufficiently large." In other words,
  Pietrzykowski assumes LICQ. Lasserre and Fletcher [Practical Methods, §14.3] work "under the hypothesis that the
  active constraint gradients are linearly independent". Burke's Theorem 2.1 (from Burke, "Calmness and exact
  penalization", SIAM J. Control Optim. 29 (1991) 493–497) gives exact penalization **iff** calmness:
  "P is calm at x̄ with modulus ᾱ … if and only if x̄ is a local minimum … of Pα(x) = f(x) + α dist(g(x)|C) for all
  α ≥ ᾱ."
- Fletcher's Theorem 14.3.1 itself was not seen. Its content here is taken from Burke's description only.
- **Conclusion on (c).** In every original, the first-order part assumes a CQ (MFCQ in Han–Mangasarian Thm. 4.4,
  surjectivity in Pietrzykowski, LICQ in Lasserre and Fletcher). Only the second-order part goes without a CQ. NW's
  Theorem 17.3 merges Han–Mangasarian 4.4 and 4.6, and the CQ of 4.4 is not stated (or is left implicit in "of Theorem
  12.1", see above). **The problem is in the book, not in the source.**

**(d) Later literature.**
- **The phenomenon is known, with an almost identical example.** D. P. Bertsekas, A. E. Ozdaglar, "Pseudonormality
  and a Lagrange multiplier theory for constrained optimization", JOTA 114 (2002) 287–343, author's copy
  https://www.mit.edu/~dimitrib/Pseudonormality.pdf, Example 7.3:
  > "Here, we show that, when X = ℜn, the admittance of Lagrange multipliers with quasiregularity (but not
  > quasinormality) holding, does not imply the admittance of an exact penalty. Let C = {x ∈ ℜ2 | g1(x) ≤ 0,
  > g2(x) ≤ 0}, where g1(x) = x2, g2(x) = x1^6 + x2^3. … we consider the function f(x) = −x1^4 − x2, which is a
  > smooth function with a strict local minimum at x*. However, x* is not a local minimum of the function Fc(x), no
  > matter how large c is chosen. … l(x1) = Fc(x1, 0) = −x1^4 + c x1^6, which has a local maximum at x* for any
  > c > 0. Hence, the existence of Lagrange multipliers does not guarantee the existence of an exact penalty."

  In this example KKT multipliers exist (μ1 = 1, any μ2 ≥ 0; ∇g2(0) = 0), x* is a strict local minimum, and Fc is the
  ℓ1 penalty, so it is a direct counterexample to the first part of NW Theorem 17.3 read without a CQ. The mechanism
  is the same as in min −x² s.t. x³ = 0 (a vanishing constraint gradient lets a quartic or quadratic decrease beat a
  sextic or cubic penalty). BO do not mention NW. The same distinction appears in Bertsekas–Koksal, "Enhanced
  optimality conditions and exact penalty functions", Allerton 2000, https://www.mit.edu/~dimitrib/exactpen.pdf, which
  attributes exactness under LICQ to Pietrzykowski and under MFCQ to "Zangwill [Zan67], Han and Mangasarian [HaM79],
  and Bazaraa and Goode [BaG82]".
- In calmness terms (Burke): for min −x² s.t. x³ = u the value function is −|u|^{2/3}, so the problem is not calm at 0
  and no exact penalty parameter exists. This is a one-line consequence of Burke's theorem (my derivation; not found
  stated for this example).
- **Repetitions of the error:**
  - X.-W. Liu, Y.-H. Dai, "Exact penalty method for D-stationary point of nonlinear optimization", arXiv:2309.13816
    (v1, 25 Sep 2023, only version), Proposition 6: "Conversely, if x* is a strict local minimizer of the original
    problem (1) at which the KKT conditions are satisfied with Lagrange multipliers μ* and λ*, then x* is a local
    minimizer of problem (16) for all ρ<ρ*" (ρ* = 1/max{‖μ*‖∞, ‖λ*‖∞}; the penalty is scaled reciprocally). It assumes
    no CQ and cites "Theorem 4.4 of [16]" (Han–Mangasarian) and "Theorem 17.3 of [23]" (NW 2nd ed.). This is the
    error copied from NW into a research paper. The proposition as stated is false; the min −x², x³ = 0 example
    refutes it.
  - Lecture notes that restate NW (NTNU TMA4180 2021, Diehl's notes above, Carreira-Perpiñán's notes
    https://faculty.ucmerced.edu/mcarreira-perpinan/teaching/EECS260/2026-Spring/lecture-notes.pdf: "is exact for µ∗ =
    largest Lagrange multiplier … (th. 17.3)").
- **Correct statements** with a CQ: Han–Mangasarian, Burke, and Bertsekas–Koksal/Ozdaglar above; also arXiv:2611.29042
  (equality constraints, strict local minimizer with MFCQ; seen only in a search summary, not verified).
- No paper, note, MathOverflow or Math.SE post was found that says NW Theorem 17.3 needs a CQ.

### Verdict
**Partly known.** The source (Han–Mangasarian Thm. 4.4) has the CQ, and the book drops it or leaves it implicit. The
phenomenon (KKT multipliers plus a strict local minimum without exactness of the ℓ1 penalty) is published, with an
almost identical example, in Bertsekas–Ozdaglar 2002, Example 7.3. Nobody seems to have pointed out the flaw in NW, and
at least one 2023 arXiv paper (Liu–Dai, Prop. 6) repeats it.

### Novelty claim
**Careful wording needed.** Do not claim the counterexample idea as new: cite Bertsekas–Ozdaglar 2002 Ex. 7.3 and
Burke's calmness characterization. A safe claim is that NW's statement, read with "first-order necessary conditions" =
KKT, omits the CQ that its source (Han–Mangasarian Thm. 4.4) assumes, and that this seems not to have been noted; Liu–Dai
(arXiv:2309.13816, Prop. 6) is an instance where the gap propagated. First check whether NW write "first-order
necessary conditions **of Theorem 12.1**" (as the NTNU slides do). If so, describe the issue as an ambiguity (does
"conditions of Theorem 12.1" include its LICQ hypothesis?) rather than a plain error.

### Coordinator's check (wording of NW Theorem 17.3)
Checked against the text of the 2nd edition: NW write "Suppose that x∗ is a strict local solution of the nonlinear
programming problem (17.6) at which the first-order necessary conditions of Theorem 12.1 are satisfied, with
Lagrange multipliers λi∗, i ∈ E ∪ I. Then x∗ is a local minimizer of φ1(x; µ) for all µ > µ∗, where
µ∗ = ‖λ∗‖∞ = max |λi∗|. (17.23)" Theorem 12.1 is titled "First-Order Necessary Conditions" and assumes LICQ at x∗;
its conclusion is the KKT system (12.34). So the phrase "of Theorem 12.1" is NW's own wording, not the NTNU
lecturer's. The item is an ambiguity of the statement (does "the first-order necessary conditions of Theorem 12.1"
include that theorem's LICQ hypothesis, or only its conclusion (12.34)?), not a plain error. FINDINGS.md already
mentions both readings, but its wording "first-order necessary conditions" (without "of Theorem 12.1") should be
brought in line with the book before the note is written. Together with Bertsekas–Ozdaglar Example 7.3, this makes
the item weak for a corrections note.

## Item 7: NW, remark after Theorem 18.2 (ℓ1 merit function along the SQP step, reduced Hessian)

### Searched
- Errata lists (above), including the 1st-edition entries for pp. 536–575.
- Queries: "reduced Hessian" "positive definite" "descent direction" "ℓ1 merit function"; penalty parameter update
  rules ("(1−ρ)‖c‖₁", "σ = 1 if pᵀWp > 0"); Han 1977; Powell 1978; Byrd–Nocedal 1990 reduced Hessian; Boggs–Tolle
  1995; Byrd–Curtis–Nocedal 2008; NW (18.36).
- Pages read: Byrd–Curtis–Nocedal 2008 (author's copy); Uno PR #1048; Udel SQP notes; NIST IR 4702/4900 (Boggs–Tolle
  technical reports; not the Acta Numerica survey).
- Not available: Boggs–Tolle, Acta Numerica 4 (1995) 1–51 (no legal public copy found; Scribd copy not used); the DTIC
  copy of Byrd–Nocedal's report CU-CS-398-88 (ADA201078; HTTP 403); Han 1977 and Powell 1978 full texts (paywalled;
  the Springer proxy mirror was not used).

### Found
**(a) Errata.** None for the remark in the 2nd edition (no Chapter 18 entries in the official or Wright lists;
Carreira-Perpiñán only "P. 530 …" and "P. 532: algorithm 18.1 needs k <- k + 1"). The 1st-edition errata have only
notation fixes in this section (entry 84, "D(φ(xk ; µ); pk )", p. 548; entries 82–83 on the reduced-Hessian step).

**(b) 1st edition.** The section exists (errata entry 84 on p. 548 concerns the merit-function directional derivative
there), but the wording of the corresponding theorem and of the parenthetical remark could not be seen publicly. Not
verified.

**(c) Sources.**
- **Han 1977** (JOTA 22, 297–309, doi:10.1007/BF00932858): according to a search-engine summary of the paper, the
  descent proof uses that the matrix H is positive definite and that the multiplier sup-norm is below r. Full positive
  definiteness is assumed. This was seen only through a search summary.
- **Powell 1978** (damped BFGS, positive definite B_k): standard. Not re-read.
- **Byrd–Curtis–Nocedal 2008**, "An inexact SQP method for equality constrained optimization", SIAM J. Optim. 19,
  351–369, author's copy https://coral.ise.lehigh.edu/frankecurtis/files/papers/ByrdCurtNoce08.pdf. They assume
  only that W_k is positive definite on the null space of A_k ("Assuming that Wk is positive definite on the null space
  of the constraints is natural for line search algorithms, for otherwise there would be no guarantee of descent"). The
  penalty parameter is **not** μ > ‖λ‖∞. It is the step-dependent rule
  > "(3.6)  πk ≥ ( gkᵀ dk + max{½ dkᵀ Wk dk , 0} ) / ( (1 − τ)(‖ck‖ − ‖rk‖) ) =: πk^trial"

  With an exact step (r_k = 0), gᵀd = −dᵀWd − λ_{k+1}ᵀc, so when dᵀWd < 0 the rule asks for
  π ≳ ‖λ_{k+1}‖_* + |dᵀWd| / ‖c‖. Since |dᵀWd| = O(‖c‖²) when W is positive definite on the null space, this is
  exactly a margin proportional to ‖c_k‖ (my computation, not stated in these words in the paper). Their Lemma 4.7
  proves that the penalty parameter stays bounded, using the decomposition d = u + v (tangential and normal) with the
  normal component controlled by ‖c‖. This is the "more detailed analysis" in the form the library proves.
- **NW's own rule (18.36).** The Uno solver PR https://github.com/cvanaret/Uno/pull/1048 ("Merit function: pick
  appropriate penalty parameter for descent") calls its update "Nocedal & Wright (18.36) in inverse form", a rule that
  enforces predicted reduction ≥ σ × the reduction in infeasibility. It also states the motivating bug: "nothing
  guaranteed that the direction was a descent direction for the merit function". From memory, not checked against the
  book: NW (18.36) is μ ≥ (∇fᵀp + (σ/2) pᵀ∇²ₓₓL p)/((1 − ρ)‖c‖₁) with σ = 1 if pᵀ∇²ₓₓL p > 0 and σ = 0 otherwise,
  the same structure as BCN (3.6). If so, NW's own penalty update a few pages later already contains the ‖c‖-dependent
  correction, and only the parenthetical remark after (18.32) is imprecise. **Check (18.36) in the book.**
- **Probable origin of the remark (my inference).** In *reduced-Hessian* SQP variants (Byrd–Nocedal 1990, Math.
  Program. 49, 285–323; Nocedal–Overton 1985), the step ignores the cross term: p = Y p_Y + Z p_Z with
  (ZᵀBZ) p_Z = −Zᵀg. Then gᵀp = −λ̂ᵀc − p_Zᵀ(ZᵀBZ)p_Z with the least-squares multiplier λ̂, so μ > ‖λ̂‖∞ and a positive
  definite reduced Hessian do give descent. For the full-space step (18.9) with an indefinite W, the cross term
  enters, and the claim with λ_{k+1} needs the ‖c‖-proportional margin. I did not find this contrast stated anywhere.

**(d) Later literature.** No source found that repeats the remark literally or points out that it fails at infeasible
iterates. The step-dependent penalty rules (BCN 2008 (3.6); NW (18.36); Burke–Curtis–Wang–Wang, "Inexact sequential
quadratic optimization with penalty parameter updates within the QP solve", arXiv:1803.09224) are the standard
practical fix, and they implicitly encode the ‖c‖-proportional term. No explicit counterexample like
min y2² − y1² s.t. y1 = 0 at (1, 0) was found.

### Verdict
**Partly known, implicitly.** The correct mechanism (penalty margin depending on the step's negative curvature, i.e.
O(‖c_k‖) when only the reduced Hessian is positive definite) is built into published penalty-update rules (BCN 2008
(3.6) with its boundedness Lemma 4.7, NW's own (18.36)). Nobody seems to have stated that NW's parenthetical remark,
read with (18.32), is false, or given a counterexample.

### Novelty claim
**Careful wording needed.** The counterexample and the explicit "margin ≥ K‖c_k‖₁" formulation appear new as far as
this search reaches. But the note should say that the practical rules (NW (18.36), Byrd–Curtis–Nocedal 2008 (3.6))
already account for it, and that the remark is a slip in an aside, not an error in a theorem. Check NW (18.36) first. If
it is as recalled, say so explicitly, since it shows NW handle the case correctly a few pages later.

### Coordinator's check (NW (18.36))
Checked against the text of the 2nd edition (pp. 542–543): (18.35) is "qµ(0) − qµ(pk) ≥ ρµ[m(0) − m(pk)]" with
m(p) = ‖ck + Ak p‖1, and "(18.35) is satisfied for µ ≥ (∇fkᵀpk + (σ/2) pkᵀ∇²ₓₓLk pk) / ((1 − ρ)‖ck‖1). (18.36)" NW
continue: "The constant σ is used to handle the case in which the Hessian ∇²ₓₓLk is not positive definite. We define
σ as 1 if pkᵀ∇²ₓₓLk pk > 0, [0 otherwise] (18.37)". So the recollection in the section above is correct: NW's own
penalty update, one page after the remark, is step-dependent and divides by ‖ck‖1, i.e. it already contains the
‖ck‖-dependent correction that the parenthetical remark after (18.32) lacks. The note should say so.

## Item 8: Horst–Tuy, Theorem I.1 (concave minimum at an extreme point)

### Searched
- Web: "Horst Tuy Global Optimization Theorem I.1 concave compact convex extreme point"; the exact phrase
  "global minimum of f over D is attained at an extreme point of D"; Horst–Tuy 1990 first edition and
  "Theorem 1.1"; Horst–Pardalos–Thoai "Introduction to Global Optimization" concave minimization extreme
  point; Tuy "Convex Analysis and Global Optimization" lower semicontinuous concave minimum extreme point;
  Bauer maximum principle and Aliprantis–Border Theorem 7.69; "convex function compact convex set does not
  attain its maximum"; "concave function closed disk no minimum discontinuous on boundary"; site-restricted
  searches on math.stackexchange.com and mathoverflow.net (no matching threads came back).
- Errata: I found no errata list for Horst–Tuy, and no publisher (Springer) correction notice.
- Google Books search inside the 1990 edition (id HyyaAAAAIAAJ) was blocked by a captcha, and the Google
  Books API refused with a quota error. So no earlier-edition wording could be checked.
- Read: the book text of HT 3rd ed. (Section I.2.1); Rockafellar, *Convex Analysis* (1970), Section 32
  (pages 343–346, checked against page images); Wikipedia "Bauer maximum principle"; K. C. Border,
  Caltech Ec 181 notes, Topic 19; I. Ball, arXiv:2305.04893; J. Kwon, note on convex lsc functions on compact
  domains; Bertsekas, *Convex Optimization Theory* summary; arXiv:2103.06797; arXiv:1011.4401.

### Found
- **The book (verified, HT 3rd ed. 1996, p. 11).** Problem (2) of Section I.2.1 is stated as "minimize f(x)
  s.t. x ∈ D (2) where D ⊂ ℝⁿ is nonempty, closed and convex, and where f: A → ℝ is concave on a suitable set
  A ⊂ ℝⁿ containing D." So A = D is allowed. Then: "Theorem I.1. Let f: D → ℝ be concave and let D ⊂ ℝⁿ be
  nonempty, compact and convex. Then the global minimum of f over D is attained at an extreme point of D."
  Proof: "The global minimum of f over the compact set D exists by the well-known Theorem of Weierstraß since
  a concave function defined on ℝⁿ is continuous everywhere." So the proof uses concavity on all of ℝⁿ,
  which the statement does not assume. In Chapter IV (Definition IV.11, Theorems IV.4, IV.5, IV.9) the same
  book does assume lower semicontinuity explicitly, for convex envelopes on compact convex sets.
- **Errata:** none found for HT (searched). Earlier editions (1990, 1993): wording not visible publicly
  (Google Books blocked). Not determined.
- **Rockafellar 1970 already has an explicit counterexample of this kind (verified, pp. 345–346).** After
  Corollary 32.3.2 (a convex f on a nonempty closed bounded convex C ⊂ ri(dom f) attains its supremum at an
  extreme point), Rockafellar writes: "The condition C ⊂ ri (dom f) in Corollary 32.3.2 cannot be weakened to
  C ⊂ dom f, even when f is closed, without a risk that the supremum of f relative to C might not be attained
  or might not be finite. This is illustrated by the following pair of examples." His first example is
  f(ξ₁, ξ₂) = ξ₁²/ξ₂ − ξ₂ for ξ₂ > 0, f(0, 0) = 0, +∞ otherwise (a closed proper convex function) on
  C = {(ξ₁, ξ₂) | ξ₁² ≤ ξ₂ ≤ 1}: "Clearly f(ξ₁, ξ₂) < 1 throughout C. ... Thus 1 is the supremum of f relative
  to C, and this supremum is not attained." (Corrected 2026-12-05 against the page image of p. 345: the first
  example uses ξ₁² ≤ ξ₂ ≤ 1. The set D = {ξ₁⁴ ≤ ξ₂ ≤ 1} is his second example, p. 346, on which f is unbounded
  above along the boundary curve.) So −f restricted to C is a real-valued concave function on a
  compact convex subset of ℝ², even upper semicontinuous, with no minimum: a counterexample to HT
  Theorem I.1 as literally stated, published 26 years before the 3rd edition. It also shows that upper
  semicontinuity is not enough and that lower semicontinuity is the right hypothesis. Corollary 32.3.1 is
  stated with the attainment hypothesis: "if the supremum of f relative to C is attained at all, it is
  attained at some extreme point of C."
- **Correct standard forms (verified).**
  - Border, Ec 181 notes, Topic 19 (https://healy.econ.ohio-state.edu/kcb/Ec181/Lecture19.pdf):
    "19.1.5 Bauer Maximum Principle If C is a compact convex subset of a locally convex Hausdorff space,
    then every upper semicontinuous convex function on C has a maximizer that is an extreme point." For
    concave minimization this means lower semicontinuity.
  - Ball, "Bauer's Maximum Principle for Quasiconvex Functions", arXiv:2305.04893: "Let f:K→[−∞,∞) be upper
    semicontinuous and convex"; it cites Aliprantis–Border (2006, p. 298) for the standard proof. Secondary
    sources cite Aliprantis–Border Theorem 7.69 for usc convex functions; I did not see the book's own text.
  - Wikipedia, "Bauer maximum principle" (https://en.wikipedia.org/wiki/Bauer_maximum_principle): stated for
    "convex and continuous" functions, with the minimum principle for concave continuous functions. It makes
    no remark on semicontinuity.
  - Bertsekas, *Convex Optimization Theory* summary (http://www.athenasc.com/convexdualitycondenced.pdf),
    Proposition 2.4.1: "Let C be a closed convex subset of ℜn that has at least one extreme point. A concave
    function f : C ↦ ℜ that attains a minimum over C attains the minimum at some extreme point of C." (The
    attainment hypothesis is explicit.)
- **An explicit remark with exactly the library's construction (verified).** J. Kwon, "On the supremum of
  convex lower semicontinuous functions on compact domains", note dated July 31, 2025
  (https://joon-kwon.github.io/articles/convex-lsc-on-compact.pdf), p. 2: "dropping lower semicontinuity, a
  function with value 0 in the interior of a Euclidean ball and arbitrary finite values on the boundary is
  convex, and therefore can either be unbounded or bounded with no maximum attained on its domain." Negated,
  this is the library's disk counterexample (0 inside, −θ/2π on the boundary). Kwon's main result
  (convex lsc functions with compact domain, bounded, with no maximum) answers in the negative a question
  that Rockafellar's 1970 example already settles; Kwon cites only Gale–Klee–Rockafellar 1968, not
  Rockafellar Section 32. Neither Kwon nor Rockafellar mentions Horst–Tuy.
- **Literature repeating the unconditional statement (verified).**
  - Mori, Nitanda, Takeda, "BODAME: Bilevel Optimization for Defense Against Model Extraction",
    arXiv:2103.06797v1, appendix: "We use the following Lemma (see e.g. Theorem 1.1, (Horst and Tuy, 1996))
    ... Lemma 1 (Concave function minimization on a nonempty compact convex set). Let S ⊂ ℝᴹ be nonempty,
    compact and convex. Let L : S → ℝ be concave. Then the global minimum of L on S is attained at an extreme
    point of S." They apply it to a continuous concave quadratic, so their result is unaffected.
  - Pal, "Combinatorial Geometry of Graph Partitioning – I", arXiv:1011.4401v1: "Fact 1. For every concave
    programming problem there is an extreme point of the convex feasible set C which globally minimizes the
    optimization problem." (No compactness or semicontinuity; even looser.)
- **Original sources:** Bauer 1958 (Arch. Math. 9) is cited everywhere for the usc-convex/lsc-concave form;
  I did not see Bauer's text, so it is inferred from secondary sources that the semicontinuity hypothesis is
  in the original. HT's proof itself presupposes f concave on ℝⁿ, so the slip is in the statement of HT
  only.

### Verdict
**Known** in substance. The missing hypothesis is standard (Bauer's principle is stated with
semicontinuity). Rockafellar (1970, §32, pp. 345–346) gives an explicit closed-convex example that shows the
unconditional statement false, even for usc concave functions. Kwon (2025) states the library's
"0 inside, arbitrary on the boundary" construction. No source found that names HT Theorem I.1 as wrong, and
there is no erratum. The error is in HT's statement only (its proof assumes f concave on ℝⁿ), and at least
one later paper copies the unconditional form from HT.

### Novelty claim
**Unsafe** as a claim of a new counterexample; **careful wording needed** otherwise. Say: "As printed,
HT Theorem I.1 omits a semicontinuity hypothesis (its proof assumes f concave on ℝⁿ); the classical examples
(Rockafellar 1970, §32) show it fails, even for usc f; lower semicontinuity suffices (Bauer 1958)." Cite
Rockafellar's example, and Kwon (2025) for the disk construction. Present it as a precise statement of a known
caveat, not as a discovery.

## Item 9: Nesterov 2018, Theorem 1.3.4 (barrier function method)

### Searched
- Web: Nesterov "Lectures on Convex Optimization" 2018 errata; Nesterov 2004 "Introductory Lectures"
  errata; the exact phrase "Let the barrier F(x) be bounded below on"; "Introductory Lectures on Convex
  Optimization" 2004 Theorem 1.3.4 barrier; Nesterov barrier theorem counterexample isolated feasible point
  Slater; "barrier method fails isolated feasible point closure of the strictly feasible set"; Fiacco–McCormick
  barrier convergence "closure of R0" / "robust set" / Theorem 8; ReasBook Nesterov barrier.
- Errata: Crossref API (`filter=updates:` and `updated-by`) for the 2018 book DOI 10.1007/978-3-319-91578-4,
  its chapters _1 and _2, and the 2004 book DOI 10.1007/978-1-4419-8853-9 with chapters _1 and _2. There are
  no correction records, and the 2018 book's `has-part` lists only chapters _1 to _7, with no "Correction to"
  chapter. The Springer book pages themselves could not be fetched (login redirect, HTTP 303), so I could not
  inspect them for an erratum PDF. No author errata page was found.
- Read: Nesterov 2018 book text, Section 1.3.3; Nesterov's 1998 lecture notes "Introductory Lectures on
  Convex Programming, Volume I: Basic course" (July 2, 1998; the circulated draft of the 2004 book), via a
  public copy at https://hengshuaiyao.github.io/papers/nesterov03.pdf; Forsgren–Gill–Wright, SIAM Review 44
  (2002), author copy (the KTH URL https://people.kth.se/~andersf/doc/sirev41494.pdf now returns an HTML page;
  I read the Wayback Machine copy of that author PDF); ReasBook source at tag v4.30.0 on GitHub.
- Not accessible: Fiacco–McCormick 1968 / SIAM 1990 reprint (paywalled); Wright, Acta Numerica 1992
  (paywalled); the 2004 Kluwer/Springer book text.

### Found
- **The book (verified, Nesterov 2018, pp. 56–57).** The Slater condition: "∃x̄ ∈ ℝⁿ : fj(x̄) < 0, j = 1...m.
  (1.3.11)". "Let F0 = Q ∩ int F ... Barrier Function Method 0. Choose x0 ∈ F0 ...". "Theorem 1.3.4 Let the
  barrier F(·) be bounded below on F0. Then lim_{k→∞} Ψ*_k = f*." The proof: "For arbitrary x̄ ∈ F0 we have
  lim sup Ψ*_k ≤ lim [f0(x̄) + (1/t_k) F(x̄)] = f0(x̄). Therefore lim sup Ψ*_k ≤ f*." The second step needs
  inf_{F0} f0 ≤ f*, which the hypotheses do not give.
- **Earlier version (verified, 1998 lecture notes, pp. 48–49).** There it is "Theorem 1.3.2 Let the problem
  (1.3.4) satisfy Assumption 1.3.2. Then lim Ψ*_k = f*", where "Assumption 1.3.2 The barrier F(x) is below
  bounded: F(x) ≥ F* for all x ∈ Q", Q is the feasible set (no basic set), x0 ∈ int Q, and the proof reads
  "Let x̄ ∈ int Q. Then lim Ψ*_k ≤ lim [f0(x̄) + (1/t_k)F(x̄)] = f0(x̄). Therefore lim Ψ*_k ≤ f*." The same gap
  is present, so it predates the 2018 edition. The 2004 book's numbering and wording were not checked (no
  public copy). It is inferred that the 2004 text lies between the two.
- **Errata:** none found (Crossref has no correction records; the Springer pages could not be inspected).
- **The classical barrier literature has the missing hypothesis, with an isolated-point example (verified).**
  Forsgren, Gill, Wright, "Interior methods for nonlinear optimization", SIAM Rev. 44 (2002) 525–597,
  Section 3.3, p. 548: "A new, not so mild requirement is a prescribed relationship between N* and the
  strictly feasible region: that at least one of the points in N* must lie in the closure of strict(F) ...
  This assumption is needed because barrier methods can be viewed as finding the infimum of f subject to
  c(x) > 0, so that a sequence of barrier minimizers, each of which lies in strict(F), cannot converge to a
  feasible point in a neighborhood that contains no other feasible points. For example, consider minimizing
  f(x) = (x + 1)² subject to c1(x) = x(x − 1) ≥ 0 and c2(x) = x ≥ 0. ... the feasible region F for both
  constraints consists of the origin and points satisfying x ≥ 1. The smallest value of f in F is f* = 1,
  which occurs only at x* = 0 ... But since strict(F) is the open interval (1, ∞), the origin does not lie in
  the closure of strict(F)". Their Theorem 3.10 assumes "(b) at least one point in N* is in the closure of
  strict(F)". They write: "The proof of this theorem follows those of [33, Theorems 8 and 10] and [110,
  Theorem 7]", where [33] is Fiacco–McCormick 1968/1990 and [110] is M. H. Wright, Acta Numerica 1992. They
  also note that "the proofs in [33] are not completely correct because the logarithmic interior function can
  be negative" (a different issue). The FGW example is essentially the library's counterexample: an isolated
  feasible global minimizer outside cl(strict F). Inferred, not verified: Fiacco–McCormick's Theorems 8/10
  and Wright's Theorem 7 contain the closure condition (b). FGW say they follow these proofs and present (b)
  as part of the classical theory, but I could not read either source.
- **ReasBook (verified, optpku/ReasBook tag v4.30.0,
  `ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_10_23.lean`).**
  The docstring reads: "Theorem 1.10.23: if the barrier `F` is bounded below on `𝓕₀ = Q ∩ interior 𝓕`, then
  the global optimal values `Ψₖ*` of the auxiliary objectives `x ↦ f₀(x) + (1 / tₖ) F(x)` converge to the
  optimal value `f*` of `f₀` on `𝓕₀`." The formal statement is
  `Tendsto method.auxiliaryOptimalValue atTop (nhds (primalProblem).optimalValue)` with
  `primalProblem := SetConstrainedMinimizationProblem.unconstrained objective` and
  `objective : ↥(Q ∩ interior 𝓕) → ℝ`, i.e. the optimal value over F0. This is the corrected form, adopted
  silently: the file does not remark that it differs from the book. (The ReasBook README says the formalization
  follows the 2018 edition despite the 2004 directory name.)
- **The second slip** (Slater point x̄ ∈ ℝⁿ rather than in Q, so F0 may be empty while the method starts at
  x0 ∈ F0): no source found discussing it.

### Verdict
**Partly known.** The phenomenon and the needed hypothesis are classical. FGW 2002 state that barrier
minimizers cannot approach an isolated feasible minimizer outside cl(strict F), with an example of the same
kind, and they assume the closure condition in their convergence theorem (following Fiacco–McCormick and
Wright 1992). The hypothesis is missing in Nesterov's statement in both the 1998 notes and the 2018 book.
No erratum or source names Nesterov's theorem as false. ReasBook formalizes the corrected statement without
comment.

### Novelty claim
**Careful wording needed.** Do not claim that the counterexample idea is new: cite FGW 2002, §3.3, and its
isolated-point example, and say the closure condition goes back to the classical SUMT theory. Safe to say:
"Nesterov's Theorem 1.3.4 omits the condition that the feasible set lie in the closure of F0 (the condition is
standard in the barrier literature); with it, or with the limit replaced by inf_{F0} f0, the theorem holds."
The Slater-point remark (x̄ ∈ ℝⁿ, not in Q) seems unremarked, but it is minor.

## Item 10: Neumaier, *Interval Methods for Systems of Equations* (1990), Lemma 4.5.6 (ii)

The book's wording: "4.5.6 Lemma Let A ∈ IRⁿˣⁿ (n > 1). Then (i) If 0 ∉ A₁₁ then ⟨Σ(A)⟩ ≥ Σ(⟨A⟩). (ii) If ⟨A⟩ = A̲
then ⟨Σ(A)⟩ = Σ(A̲). (iii) If A is an M-matrix then Σ(A) is an M-matrix, and Σ(A) = [Σ(A̲), Σ(Ā)]. (iv) If A is an
H-matrix then Σ(A) is an H-matrix." Proof of (ii): "If ⟨A⟩ = A̲ then the preceding argument holds with equality."
(The book scan's OCR is poor; this wording follows the library docstring, and the scan confirms the structure.) The
lemma is introduced by "We now show that every H-matrix has a triangular decomposition. We need the following
auxiliary result." The book's notes to Section 4.5 attribute Theorem 4.5.7 to Alefeld (1977b), Proposition 4.5.2 and
Theorem 4.5.15 to Neumaier (1987a), and give no source for Lemma 4.5.6.

### Searched
- Errata. Neumaier's pages https://arnold-neumaier.at/interval.html, https://arnold-neumaier.at/books.html,
  https://arnold-neumaier.at/publist.html and the home page (links). Cambridge UP book page (listing only). Queries:
  Neumaier "Interval Methods for Systems of Equations" errata OR corrections; "Lemma 4.5.6" Neumaier interval.
- Original and related sources.
  - Neumaier 1987a, "Overestimation in linear interval equations" (SIAM J. Numer. Anal. 24), author's scan
    https://arnold-neumaier.at/scan/50.pdf. Image-only; viewed at low resolution, and its first pages are about
    overestimation and preconditioning, not Schur complements. Not usable as a text source.
  - Alefeld–Mayer, "The Cholesky method for interval data" (LAA 1993), author copy
    https://na.math.kit.edu/alefeld/download/1993_The_Cholesky_method_for_interval_data.pdf.
  - Hladík, "An overview of polynomially computable characteristics of special interval matrices" (arXiv:1711.08732).
  - Rump, Acta Numerica 2010 (text checked for Schur complement or comparison-matrix lemmas).
  - Zhang–Luo–Xu–Jiang, "Schur complements of generally diagonally dominant matrices ..." (ELA 18, 2009,
    https://emis.de/ft/15533).
  - Searches on interval Gaussian algorithm, Schur complement, comparison matrix, H-matrix (Mayer, Frommer–Mayer,
    Mayer–Pieper, Alefeld 1977) and on Schur complements of H-matrices (Liu–Huang, Bru et al.).
- Not public, not read: Alefeld 1977 (Computing Suppl. 1); Mayer 1991 "Old and new aspects of the interval Gaussian
  algorithm"; Frommer–Mayer 1993; Mayer–Pieper 1993; Mayer's 2017 book; Carlson–Markham 1979; Liu–Huang 2004.

### Found
- **Errata: none.**
  - interval.html has the book entry only: "Interval Methods for Systems of Equations, Encyclopedia of Mathematics and
    its Applications 37, Cambridge Univ. Press, Cambridge 1990 (out of print)", with links to Amazon and CUP. No
    errata or corrections link anywhere on the page.
  - publist.html lists the book (entry N64, "255 pp.") with no erratum. The only "Erratum" on that list belongs to an
    unrelated paper (Reliable Computing 6 (2000), 227).
  - books.html is a link collection with no errata. No third-party errata list was found.
- **Later literature on interval elimination.**
  - Alefeld–Mayer 1993 modify "the Schur complement defined in [13, p. 155]" ([13] = Neumaier 1990) for interval
    Cholesky. They use the comparison matrix and the H-matrix property ("[A] is an H-matrix if and only if ⟨[A]⟩ is
    an M-matrix"; "the H-matrix property of [L] follows from Corollary 3.7.4 in [13]"). They do not restate Lemma
    4.5.6 (ii).
  - Hladík (arXiv:1711.08732) states only Alefeld's result: "for an H-matrix A, the interval Gaussian elimination can
    be carried out ...".
  - No paper was found that restates "⟨A⟩ = A̲ ⇒ ⟨Σ(A)⟩ = Σ(A̲)", either correctly or incorrectly.
- **Deterministic analogue.** The real-matrix literature studies whether Schur complements of H-matrices (and of
  strictly or irreducibly diagonally dominant matrices) are H-matrices. The ELA paper writes: "As is well known, the
  Schur complements of strictly or irreducibly diagonally dominant matrices are H-matrices; however, the same is not
  true of generally diagonally dominant matrices." All these results assume H-matrix or diagonal-dominance
  hypotheses.
  - Inferred: the same counterexample works for real matrices. A = (1, −1; −1, 1/2) equals its comparison matrix, but
    its Schur complement is −1/2, whose comparison matrix is 1/2. Under the H-matrix hypothesis, ⟨A⟩ = A̲ makes A̲
    an M-matrix, so Σ(A̲) is an M-matrix with positive diagonal, and equality holds. The H-matrix hypothesis is
    exactly what fixes the statement, and it is the hypothesis under which the literature (and Neumaier in (iv) and
    Theorem 4.5.7) uses such identities.
  - No public text was found that states the equality form ⟨A/α⟩ = ⟨A⟩/α with an explicit hypothesis, so this point
    is not backed by a quote.

### Verdict
**Not known.** There is no erratum (the author's pages have none), and no later text restates or corrects (ii). The
statement is true under the H-matrix hypothesis, which is the only context where Neumaier uses it. The correct
H-matrix version is implicit in standard facts (Schur complements of M-matrices are M-matrices; Lemma 4.5.6 (iii)),
but no published text states the correction.

### Novelty claim
**Safe, with modest wording.**
- Say "we found no erratum or later correction". Present it as a slip in the statement whose intended use (for
  H-matrices, in (iv) and Theorem 4.5.7) is correct, not as a new mathematical phenomenon. The fix (the diagonal of
  Σ(A̲) must be nonnegative, e.g. H-matrices) is elementary.
- Caveat: the non-public interval literature (Mayer 1991 survey, Mayer's 2017 book, Alefeld 1977) could not be
  checked, so "not noted in the literature" should be phrased as "as far as we could find".

## Item 11: Nesterov 2018, display after Theorem 2.2.2 (a gap)

### Searched
- Web: Nesterov 2018 errata; Nesterov 2004 errata; Nesterov 2004 "Theorem 2.2.2" "γ0 = L" "4/(k+2)²";
  Nesterov 2018 Lemma 2.2.4 hyperbolic bound "10μR²"; "estimating sequences" Theorem 2.2.2 "3L+μ" "23/3".
- Errata: Crossref (no correction records for the 2018 book or its Chapter 2,
  10.1007/978-3-319-91578-4_2, nor for the 2004 book's Chapter 2); the Springer pages could not be fetched.
- Read: the 2018 book text, p. 91 (checked against a page image); the 1998 lecture notes, Section 2.2.

### Found
- **The book (verified, Nesterov 2018, p. 91, in the proof of Theorem 2.2.2).** "For our scheme, we have
  f(x_k) − f* ≤^{(2.2.13)} (10μR²/3) [e^{(k+1) q_f^{1/2}} − 1]^{−1}. Therefore, we guarantee that for
  k > √Q_f ln(1 + 10μR²/(3ε)) our problem will be solved." This is followed by (2.2.17), √Q_f (ln(μR²/(2ε)) +
  ln(23/3)). Theorem 2.2.2 itself takes γ0 = 3L + μ, and (2.2.13) is the sinh⁻² bound.
- **Earlier version (verified, 1998 lecture notes, Section 2.2.1).** There Theorem 2.2.2 is different: "Let us
  take in (2.2.6) γ0 = L. Then this scheme generates a sequence {x_k} such that f(x_k) − f* ≤
  L min{(1 − √(μ/L))^k, 4/(k+2)²} ‖x0 − x*‖²", and the optimality argument uses
  "f(x_k) − f* ≤ LR²(1 − √(μ/L))^k". No hyperbolic bound, no display with e^{(k+1)√q} − 1. So the slip arrived
  with the new γ0 = 3L + μ analysis of the 2018 edition (Lemma 2.2.4 in hyperbolic form). Inferred, not
  verified: the 2004 book follows the 1998 notes here.
- **Errata / later literature:** nothing found. No lecture notes reproducing the display turned up.

### Verdict
**Not known.** No erratum, and no discussion found. The display is new in the 2018 edition (the 1998 draft
has a different Theorem 2.2.2), so the slip is in the 2018 book only.

### Novelty claim
**Safe**, as a minor slip in an intermediate display whose conclusions ((2.2.17) and the iteration
guarantee) remain true. Wording should stress that no result of the book is affected. Caveat: the 2004 text
was not seen directly.

## Item 12 (gap): NW Theorem 19.1 read for all iterates

### Searched
- Errata lists (above): none for Chapter 19 except Carreira-Perpiñán's slack-variable remark (pp. 564ff, quoted above)
  and the "thatensure" typo (p. 595).
- Queries: Theorem 19.1 wording, "all limit points" outer iterates LICQ interior point; Byrd–Gilbert–Nocedal 2000;
  Byrd–Hribar–Nocedal 1999; Byrd–Liu–Nocedal 1997; Wächter–Biegler 2000.
- Pages read: Nocedal's publications page and the preprint of Byrd–Gilbert–Nocedal
  (https://users.iems.northwestern.edu/~nocedal/PDFfiles/byrd-gilb.pdf, dated August 10, 1998); arXiv:2410.21070;
  Optimization Online entry of Wächter–Biegler.

### Found
**(a) Errata.** No entry concerning Theorem 19.1 in any list.

**(b) 1st edition.** Not applicable. Chapter 19 (interior-point methods for nonlinear programming) is new in the 2nd
edition; Springer's description lists "new chapters on nonlinear interior methods and derivative-free methods".

**(c) Probable source: Byrd–Gilbert–Nocedal**, "A trust region method based on interior point techniques for
nonlinear programming", Math. Program. 89 (2000) 149–185. NW's attribution was not checked; the source is inferred from
the identical structure and wording. Preprint, Section 5 ("Overall Algorithm", Algorithm II with inner stop tests
(5.1)–(5.2)):
> "All the iterates generated by this algorithm form a single sequence {(xk, sk)}k≥0. The index kl−1 (l ≥ 1) labels
> the starting point of the lth outer iteration, which ends at the point (xkl, skl)."

> "Theorem 5.1. … (B) At each outer iteration l of Algorithm II, the inner algorithm succeeds in finding a pair
> (xkl, skl) satisfying (5.1)–(5.2). All limit points x̂ of {xkl} are feasible. Furthermore, if any limit point x̂ of
> {xkl} satisfies the linear independence constraint qualification, then the first order optimality conditions of
> the problem … hold at x̂"

So the source explicitly states the result for the **outer iterates x_{k_l}**, in a setting where k also counts inner
iterations, which is exactly the subsequence the library uses. NW's "all limit points x̂ of {x_k}" drops the
subscript. The imprecision is in the book only. Byrd–Liu–Nocedal 1997 (local behavior) and Byrd–Hribar–Nocedal 1999
(SIAM J. Optim. 9, 877–900) are listed on Nocedal's page; not read in detail, since they are local or algorithmic.

**(d) Later literature.**
- Stated correctly, for outer iterates: Y. Pei, J. Guo, D. Zhu, arXiv:2410.21070 (v3, 2026), Theorem 3 (II): "All
  limit points x̂ of {xkj} are feasible. Furthermore, if any limit point x̂ of {xkj} satisfies LICQ, then the
  first-order optimality condition for the problem (1) hold at x̂", with a proof copied from BGN Theorem 5.1.
- **Wächter–Biegler 2000**, "Failure of global convergence for a class of interior point methods for nonlinear
  programming", Math. Program. 88, 565–574, doi:10.1007/PL00011386 (Optimization Online entry
  https://optimization-online.org/2000/08/189/, no PDF there). The abstract was quoted in segments by the fetch tool:
  "Using a simple analytical example, we demonstrate that a class of interior point methods for general nonlinear
  programming," "including some current methods, is not globally convergent." "It is shown that those algorithms do
  produce limit points that are neither feasible nor stationary points" "of some measure of the constraint violation,
  when applied to a well-posed problem." This is relevant context. Infeasible limit points of IP iterates are a known
  phenomenon. NW present this example themselves as Example 19.2, and the library formalizes it. In the
  Wächter–Biegler example the inner stop test is never met (steps shrink to zero), so it does not contradict Theorem
  19.1 for outer iterates. The library's example instead exploits a singular primal–dual matrix along inner iterates.
  Also related: Byrd–Marazzi–Nocedal, "On the convergence of Newton iterations to non-stationary points", Math.
  Program. 99 (2004), and the robust IP literature (Liu–Sun, SIAM J. Optim., doi:10.1137/S1052623402400641), which
  cites both examples. Seen only in search summaries.
- Nothing found that comments on the "{x_k}" vs. "{x_{k_l}}" reading of NW Theorem 19.1.

### Verdict
**Not known as a remark on NW, but the correct statement is standard.** The source (BGN 2000, Thm. 5.1 (B)) states it
for the outer iterates, and NW's wording drops the outer-iterate subscript. This is a gap of formulation in the book
only, and the proof and Exercise 19.2 (b) show the intended meaning. Infeasible limit points of IP methods in general
are well known (Wächter–Biegler 2000).

### Novelty claim
**Safe if worded as a gap, not an error.** Say that NW's formulation, read for all iterates, is false (with the
singular-(19.6) example), that the source BGN 2000 states it correctly for outer iterates, and cite Wächter–Biegler 2000
as the known example of infeasible limit points (a different mechanism: stalled inner loop, nonsingular systems). Do
not present "IP iterates can have infeasible limit points" as new.

## Item 13: Beck 2017, Theorem 8.31 at k = 0 (a gap)

### Searched
- Web: Beck "First-Order Methods in Optimization" errata; Beck homepage Tel Aviv University errata PDF;
  Beck errata "Theorem 8.31" / "Section 8.3"; Beck "Theorem 8.31" projected subgradient weights k = 0.
- Errata: Beck's homepage, i.e. the Google Sites page linked from his Tel Aviv University profile
  (https://en-exact-sciences.tau.ac.il/profile/becka → https://sites.google.com/site/amirbeck314), including
  its Books page (https://sites.google.com/site/amirbeck314/books). The Books page lists for this book only
  the SIAM book website, sample Chapters 6 and 10 and six tables of formulas, with **no errata link**, and the
  home page and navigation have no errata link either. https://www.tau.ac.il/~becka/ returns HTTP 403. The
  SIAM book page (https://epubs.siam.org/doi/book/10.1137/1.9781611974997) returns HTTP 403, so it could not
  be checked. Crossref has no correction records for the book DOI or for Chapter 8 (10.1137/1.9781611974997.ch8).
  The errata PDF mentioned in the task brief was **not found**. I cannot exclude that one exists elsewhere,
  but none is linked from the author's pages that I could read.
- Read: the book text, Section 8.2.5 (pp. 219–221) and Section 8.3.3; Lacoste-Julien, Schmidt, Bach,
  arXiv:1212.2002v2.

### Found
- **The book (verified, Beck 2017, pp. 219–221).** "Theorem 8.31 ... stepsize t_k = 2/(σ(k+1)). (a) ... Then
  for any k ≥ 0, f^k_best − f_opt ≤ 2L_f²/(σ(k+1)) (8.44) ... (b) Define the sequence of averages
  x^(k) = Σ_{n=0}^k α^k_n x^n, where α^k_n ≡ 2n/(k(k+1)). Then for all k ≥ 0, f(x^(k)) − f_opt ≤
  2L_f²/(σ(k+1)) (8.46)". The proof of (a) sums n(f(x^n) − f_opt) over n = 0..k, giving (8.49) with right side
  L_f² k/σ, and then uses "the known identity Σ_{n=0}^k n = k(k+1)/2" to divide. At k = 0 that sum is 0. The
  proof of (b) divides (8.49) by k(k+1)/2. Footnote 43: "The analysis of the stochastic and deterministic
  projected subgradient method in the strongly convex case is based on the work of Lacoste-Julien, Schmidt,
  and Bach [77]."
- **The same k = 0 issue is inherited (verified):** Remark 8.32 (the recursion x^(k+1) = k/(k+2) x^(k) +
  2/(k+2) x^{k+1}, which ignores x^(0)); Theorem 8.33 ("for any nonnegative integer k satisfying
  k ≥ 2L_f²/(σε) − 1 ... f(x^(k)) − f_opt ≤ ε", which includes k = 0 when ε ≥ 2L_f²/σ); and Theorem 8.37 (the
  stochastic version, with the same weights α^k_n = 2n/(k(k+1)) and part (a) "for any k ≥ 0").
- **The original (verified, arXiv:1212.2002v2).** Steps are indexed from t = 1: "w_t = Π_K(w_{t−1} − γ_t
  g_t)" with "γ_t = 2/(µ(t+1))", and the inequalities are multiplied by t and summed "from t = 1 to t = T". The
  average is "w̄_T = 2/((T+1)(T+2)) Σ_{t=0}^T (t+1) w_t" ("a weight of t + 1 for each iterate w_t", abstract).
  Every weight is positive and the normalisation is never 0/0. Beck's reindexing (step 2/(σ(n+1)) at x^n,
  weight n) gives x^0 the weight 0 and makes k = 0 degenerate. So the gap is in the book only.
- **Later literature:** nothing found that remarks on it.

### Verdict
**Not known.** No errata on the author's pages. The source paper (Lacoste-Julien–Schmidt–Bach) indexes
from 1 with positive weights, so there is no 0/0 there; the degenerate k = 0 case is an artefact of the book's
reindexing.

### Novelty claim
**Safe but trivial.** Present it as a boundary-case gap: (8.46) and (8.47) are undefined at k = 0, and the
proof of (8.44) divides by 0 there, although (8.44) itself holds at k = 0 by the strong subgradient
inequality. Mention that Theorems 8.33 and 8.37 and Remark 8.32 inherit it. State that it was checked against
the author's homepage only, since the SIAM page could not be read.

## Side findings (not items of the brief)

- **NW Theorem 11.3 (i), proof**: the official 2nd-edition errata (errata2.pdf, May 27, 2008) has entry 44,
  "p. 279, line 11. 'at most 1/2' → 'at most 3/4'". FINDINGS.md lists exactly this slip ("the bracket in (11.22) is
  at most `3/4` ..., not `1/2` as NW say"; the book text reads "the term in square brackets in (11.22) is at most
  1/2"). It is known to the authors; FINDINGS.md and the module docstring of `NonlinearEquations.lean` could cite the
  errata entry. (Reported by the part-C search; the page number was not re-checked here.)
- **NW Theorem 6.6, proof**: errata entries 23 and 24 correct formulas (6.57), (6.58) inside the proof; the library's
  docstring might mention that it follows the corrected formulas.
- **NW 1st-edition errata**, entry 4 of the second-printing list: "In Theorems 3.5 and 3.6 we only need to assume
  that f is twice continuously differentiable (not three times)" — so the 1st edition stated Theorem 3.6 with C³;
  its c1 condition could not be seen.
- **Ye–Lin–Zhang–Chang, arXiv:2105.07162, Corollary 2** ("Let f(x) be quadratic and initial Hessian approximation
  A ⪯ G0. Then SR1 find the minimizer ... at most n steps") appears to fail on the library's 1-D example
  (A = 1, x0 = 1, G0 = 2 gives x1 = 1/2, x2 = 0). The part-B search's own computation; to be checked before use.
  The paper repeats NW's "n steps" (Remark 2), as do NTNU lecture slides (2014, 2021).
- **Liu–Dai, arXiv:2309.13816, Proposition 6** repeats NW Theorem 17.3 with "KKT conditions" and no CQ (citing NW
  and Han–Mangasarian), so it is false as stated (min −x² s.t. x³ = 0). This is where the gap actually propagated.
- **Mori–Nitanda–Takeda, arXiv:2103.06797** (and Pal, arXiv:1011.4401) restate Horst–Tuy Theorem I.1
  unconditionally; their applications use continuous functions and are unaffected.
- **Nesterov's 1998 lecture notes** (Theorem 1.3.2) already contain the gap of Theorem 1.3.4 (2018); the display
  after Theorem 2.2.2 (item 11) is new in 2018.

## Summary of verdicts

| # | Item | Errata | Original source | Verdict | Novelty claim |
|---|------|--------|-----------------|---------|---------------|
| 1 | BC 2nd ed., Thm 5.33 (iii) | none (Springer correction 2020 has no Ch. 5 entry; no author list) | Combettes 2001 correct: distance convergence only for Types I/II (uniform errors); BC's Def. 5.32 is Type III; section new in 2nd ed. | partly known | careful: error unnoted; Arakcheev–Bauschke 2025 (Ex. 3.19 + Cor. 7.7) implicitly give a counterexample for convex non-closed C; closed convex counterexample apparently new |
| 2 | BC 2nd ed., Prop. 6.19 (iv) | none | no source for (iv) found; sharp condition follows from Zălinescu's sqri = icr characterization and BC Ex. 6.10 (ii) | partly known | careful: slip unnoted, correction is a consequence of known results; 1st-ed. wording unchecked |
| 3 | NW Thm 3.6 at c1 = 1/2 | none (official, Wright, Carreira-Perpiñán, 1st-ed. lists) | Dennis–Moré 1977 Thm 6.4 has α ∈ (0, 1/2); Moré–Sorensen 1982: "failure to take μ < ½ prevents ... superlinearly" | partly known (book-only slip) | careful: need for c1 < 1/2 is classical; counterexample at c1 = 1/2 apparently unpublished |
| 4 | NW Thm 6.1 (SR1) | none | Dennis–Moré 1977 Thm 7.1 (Fiacco–McCormick) correct, for given spanning steps; classical count n + 1 | partly known | careful: n + 1 not new; vacuity of the hypothesis, failure of n, singular-H stall unremarked |
| 5 | NW Thm 6.6 (BFGS) | only formula fixes (6.57)/(6.58) in the proof | unit steps, c1 < 1/2, positive definite Hessian standard (Byrd–Nocedal 1989 abstract, Nocedal–Yuan 1993, Moré–Sorensen) and in NW's own §3.3, §6.1 | partly known | careful: present as a gap in the statement; concrete counterexamples apparently new |
| 6 | NW Thm 17.3, first part | none | Han–Mangasarian 1979 Thm 4.4 assumes MFCQ | partly known | **unsafe** as an error/new counterexample: NW say "first-order necessary conditions of Theorem 12.1" (ambiguity, LICQ arguably included); Bertsekas–Ozdaglar 2002 Ex. 7.3 is the same phenomenon; only Liu–Dai 2023 Prop. 6 is plainly false |
| 7 | NW remark after Thm 18.2 | none | full-space descent needs a margin ∝ ‖c‖; NW's own (18.36) and Byrd–Curtis–Nocedal 2008 (3.6) build it in | partly known (implicitly) | careful: counterexample apparently new, but it is an aside and NW's (18.36) a page later is correct |
| 8 | Horst–Tuy, Thm I.1 literal | none found | proof assumes f concave on ℝⁿ; Bauer 1958 has semicontinuity | **known** | **unsafe**: Rockafellar 1970 §32 (pp. 345–346) gives a counterexample (even usc); Kwon 2025 states the disk construction |
| 9 | Nesterov 2018, Thm 1.3.4 | none found (Crossref; Springer pages not reachable) | closure condition classical (Fiacco–McCormick, Wright 1992, per FGW 2002 Thm 3.10) | partly known | **unsafe** as a new counterexample: FGW 2002 §3.3 has the same isolated-point example; the slip in Nesterov (also 1998 notes) is unnoted; Slater-point remark unremarked |
| 10 | Neumaier 1990, Lemma 4.5.6 (ii) | none (author pages) | no source given in the book; H-matrix setting is what all literature uses | not known | safe, modest wording ("as far as we could find"; some interval literature paywalled) |
| 11 | Nesterov 2018, display after Thm 2.2.2 (gap) | none found | display new in 2018 (1998 notes differ) | not known | safe; minor, no result affected |
| 12 | NW Thm 19.1 for all iterates (gap) | none | Byrd–Gilbert–Nocedal 2000 Thm 5.1 (B) states it for outer iterates x_{k_l} | not known as a remark on NW | safe if worded as a gap; cite Wächter–Biegler 2000 for infeasible limit points in general |
| 13 | Beck 2017, Thm 8.31 at k = 0 (gap) | none found on author's pages (SIAM page 403; no errata PDF located) | Lacoste-Julien–Schmidt–Bach 2012 index from 1, positive weights | not known | safe but trivial; Remark 8.32, Thms 8.33, 8.37 inherit it |

Items whose novelty claim would be unsafe: **8** (Horst–Tuy: known counterexamples since Rockafellar 1970),
**6** (NW 17.3: NW's wording refers to Theorem 12.1, and the phenomenon is in Bertsekas–Ozdaglar 2002), **9**
(Nesterov 1.3.4: the isolated-point example and the closure condition are in Forsgren–Gill–Wright 2002), and the
phenomenon (not the textbook slip) in **1** (Arakcheev–Bauschke 2025). For all "partly known" items the note can
claim only that the book's statement is wrong and unremarked, citing the correct classical form.
