# Review of usability U2

Reviewed: `git diff b92c519 HEAD` (40bf6f9, 7290fdb, d7ce1f9). I regenerated the docstring JSON with Lean and ran the U2 scripts on it. The new structure works, and the move of the file tables lost nothing. **Fix findings 1–5 before the index goes live:** it silently misses 28 declarations, and some of its tags say the opposite of what is true.

## Findings

### Must fix

**1. Citations with a space between the brackets are dropped without a warning.**
- **Place:** `CITATION` in `site/book_index.py`, and the docstrings themselves.
- **Evidence:** 34 citations have the form `[Neumaier, Theorem 4.5.1 (ii)] [Neumaier1990]`, usually because of a line break between the brackets. The regex does not match them, and "citations not understood" does not count them.
- **Missing from the index:**
  - `IsCirculationConservative` under Bolte–Pauwels Definition 1, although it is that definition.
  - `HasTriangularDecomp.isRegular`, `.mono` and `.solutionSet_subset` under Neumaier Theorem 4.5.1.
  - All three equality cases of Neumaier Theorem 4.5.8.
  - Neumaier Lemma 4.5.6 (iii) and (iv), Corollary 4.1.6 and Theorem 3.7.5 (iii).
  - `PathDifferentiable.of_convexOn`, `networkLipschitzBound_mono`, and the whole work of Berner et al. (Theorem III.1).
- The links are also incomplete in the API documentation. The live page for `HasTriangularDecomp.mono` shows the theorem number as plain text and links only "[Neu90]".
- **Proposal:** join the brackets in the sources. Let `check_sources.sh` or `test_book_index.py` fail on `\]\s+\[Key\]` for every key in `references.bib`. Add one of these declarations to `PAIRS`.

**2. The tag "caveat" is wrong or misleading in 9 of its 48 rows.** It reacts to any "fails" or "false" in the sentence.

| Row | Why it misleads |
|---|---|
| Neumaier Cor. 5.4.3 (ii), `exists_ne_zero_of_hansenSenguptaBox_eq_none` | True theorem; "some equation fails" describes the conclusion |
| HT Thm VI.5, `polyhedralUnderestimation_length_le` | True theorem; "the stopping test fails" is a hypothesis |
| NW Example 19.2, `basicIP_waechterBiegler` | Confirms the book's example |
| Beck Thm 9.8, `existsUnique_isMinOn_mirrorStep` | Proves the part that is true |
| Beck Thm 9.24, `existsUnique_isMinOn_mirrorStep_effectiveDomain` | Same |
| NW Thm 17.5, `not_isLocalMin_augmentedLagrangian_neg_sq` | Shows that the multiplier matters; the theorem is not false |
| NW (3.6), `not_isLittleO_of_armijoCondition_sq` | The formula is a condition; Theorem 6.6 is what fails |
| HT Algorithm XI.3 (two rows) | Proposition XI.1 fails, not the algorithm |

**3. Real counterexamples and corrections have no tag.**
- **Counterexamples:** `EllipsoidMethodCounterexample.exists_lt_sub` (Nesterov 3.2.11) and `sr1_iterate_one_eq_half_and_iterate_two_eq_zero` (NW 6.1).
- **Corrections**, because only "corrected form of" is recognized and not "…, corrected" or "The corrected …":
  - `rad_gaussInv_le_of_mid_eq_zero` (Neumaier 4.5.12)
  - `IsDBisection.lt_or_eq_and_lt` and `IsTestIndex.le_and_zeroCount_lt` (HT VII.11)
  - `zero_mem_strongRelativeInterior_image_sub_image` (BC 6.19 (iv))
  - `IsEllipsoidRun.exists_sub_le_of_subset_closedBall` (Nesterov 3.2.11)
  - `IsOptimalMethodRun.sub_le_mul_exp_div` (the display after Nesterov 2.2.2)
- All 9 rows tagged "corrected" are right.

**Decision on "caveat": drop it.** Replace it by **counterexample**, set only by explicit phrases such as "is false as stated/printed", "fails as stated" or "counterexample to". Extend **corrected** to the forms above. The Findings column already marks false statements. Of the results with a "caveat", only seven have no mark there: HT Algorithm XI.3, HT VI.5, NW Algorithm 19.1, NW Example 19.2, NW (3.6), Nesterov (4.2.45) and Neumaier 5.4.3. Most of these are the false alarms above.

**4. Some rows attribute the wrong result.**
- **HT Corollary VII.1** lists `IsConsistentOnPaths.isNormal` untagged. Its docstring says this corollary "is not covered here".
- **Nesterov Lemma 5.3.1** lists `IsSelfConcordantBarrier.of_concaveOn_exp_neg_div` untagged, but it proves the converse.
- **HT Proposition XI.2** lists `IsPiyavskiiRun.mapClusterPt_of_isMinOn`, a converse "not stated there".
- **BC Proposition 22.17** lists `not_isParamonotone_rightAngleRotation`, which only shows that a hypothesis is needed.
- **Nesterov Lemma 2.2.3** lists `estimate_step_eq`, the identity "behind" it.
- **HT Theorem II.1** tags `mem_of_tendsto_of_tendsto_cuts` as "setting", although it states the convergence principle.
- **HT Theorem V.1** lists `le_of_forall_cutSet_apply_le_one`, which states the stopping test of Algorithm V.1 and uses V.1.
- **Proposal:** move side remarks out of the first sentence of these docstrings. Add tags **converse** and **step** ("behind", "one step of"). Let "with the hypotheses of" mean "setting" only if another result is cited as the statement.

**5. The index test does not notice a shrunken index.**
- **Evidence:** I kept about a tenth of the docstrings plus the 26 known declarations. `test_book_index.py` still reported OK, with 307 rows instead of 1,358.
- **Proposal:** require a minimum number of rows and works (for example 1,200 and 35), and add pairs from the smaller works.

### Should fix

**6. An untagged row can be read as "proved as printed".** The introduction warns against this, but only in its third paragraph, and 2,523 of 3,131 pairs are untagged first-sentence citations.
- 33 of these pairs list a definition or structure under a theorem, for example `scOmegaStar` under Nesterov Theorem 5.1.9.
- Special cases are missed when words stand between "case" and "of": `fenchelConjugate_comp_smul` is "the case `L = c • id` of" BC 13.23 (iv). "Sharpening" is also missed (Nesterov 2.1.15).
- **Proposal:** export the declaration kind and mark definitions with "def". Begin the page with: "A name listed here cites the result. It may prove a special case, a variant or only a step. No tag means that the script found no such hint, not that the statement agrees with the book."
- **Better tag names:** "proof" → "used in its proof"; "setting" → "hypotheses or notation"; "the remark next to it" → "nearby remark"; "compare" → "for comparison".

**7. Marks from `FINDINGS.md` get lost.**
- GKV Theorem 4.5 has no mark. The reader stops at the semicolon in "Theorems 2.7, 4.3, 4.5; preprint numbering".
- The Liu–Nocedal entry has none, because the author is missing from `AUTHORS`.
- Marks on NW 18.6, NW 11.7, NW Example 13.1 and HT Lemma VII.5 have no row to appear in, and nothing reports it.
- **Proposal:** accept `;` in the lookahead, add the author, and print every entry without a mark or row.

**8. Two counterexamples cannot be found from the theorem.** `isKKTPoint_neg_sq_and_not_isLocalMin_l1Penalty` and `isMinOn_quadraticPenalty_zero_and_feasibleSet_eq_empty` write "Theorem 17.3 of [NW][NW]" and "Theorem 17.1 of [NW][NW]". About ten docstrings do the same with algorithms, such as "Algorithm 11.1 of [Moore–Kearfott–Cloud, Section 11.2.1]".
- **Proposal:** use `[NW, Theorem 17.3][NW]`.

**9. "On every push" is not true for Tenet.** `README.md` says CI re-checks with con-leche and Tenet on every push. Tenet runs only in `docs.yml`, on pushes to `main`.
- **Proposal:** "…with con-leche; the website build on `main` also uses Tenet."

**10. Layout of the index page.**
- The collapsed "177 numbered formulas" has no arrow. The CSS removes the marker and restores it only for summaries with an `h2`.
- Rows have no anchors, so nobody can link to "BC, Theorem 16.3". Add ids such as `BC-theorem-16.3`.
- The index tables are not wrapped in `.table-wrap`, unlike all other tables, so narrow screens may overflow.
- NW 4.9 lists 19 names and BC 6.19 lists 17, all with equal weight. Put untagged theorems first and fold the rest when there are more than about six.
- There is no filter box for 1,358 rows.

### Minor

**11. The map check uses the wrong list.** `check_links.py` compares `leanviz/#/d/NAME` with the names in the API documentation, not with the map's data. A declaration missing only from the map would pass. Check against `leanviz/data`, or say so in the script header.

**12. The start page repeats itself.** The four cards and the first README table give the same links, and the sentence "The website has all of these" also appears on the website. Hide the table there.

**13. A dangling reference in `CHECKS.md`.** "`verify/NonVacuity.lean` does that" now starts its own bullet, and "that" has lost its antecedent. Write "shows for at least one main theorem of each file that its hypotheses can hold".

## Part A: as a reader

1. **Two minutes:** yes. The purpose, the example, the topics and the start are clear. The long names in the topic table are hard to scan; two per topic would do.
2. **Searches in the index:**

| Looked for | Found |
|---|---|
| BC Theorem 5.5 | `FejerMonotone.exists_tendsto_toWeakSpace`, at once |
| BC Chapter 27 | 27.2, 27.8 and 27.21 only. For a constraint: 27.8, `ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientWithinAt` |
| Fermat's rule | BC 16.3, `IsProper.zero_mem_subdifferential_iff`; found only by knowing the number or from the README |
| NW Theorem 12.1 | `IsLocalMinOn.existsUnique_isKKTPoint_of_licqAt`, first and untagged |
| Beck, proximal gradient | 10.21 `ista_rate`, 10.29, 10.34 `fista_rate`. The tag "proof" on `fista_rate` makes the main theorem look like a helper |
| Nesterov, lower bound | 2.1.7 `LowerBound.exists_le_sub_of_forall_mem_span`; 2.1.13 for the strongly convex case |

3. **Navigation:** the order is good. "Index" is ambiguous; call it "Book index". Examples are missing from the navigation. In the index, list Bauschke–Combettes first, since the library follows it; now Nocedal–Wright leads because of its formula count.

## Part B: checked and correct

- **Tables:** all 193 file rows are identical to the old README and under the same headings. All 193 library files are listed.
- **Text that disappeared from the README:**
  - The short design list (subgradients as vectors, `EReal`, epigraph convexity, namespace). `GETTING_STARTED.md` covers these; the alignment of names with open Mathlib PRs is now only in `DESIGN.md`, if there.
  - The explicit mention of the radii polynomial theorem in the overview.
  - The con-leche running time.
- **Text that changed:** the scan and example counts were updated, and the technical report now names Opus 5.5 and 5.6, as on its title page.
- **Numbers:** 652 examples in `NonVacuity.lean`; six example files; README of 146 lines. The 7,748 theorems, 191 predicates and 88 set-valued definitions without a hit, and about 490,000 con-leche declarations, agree with the CI figures recorded in `paper/paper.tex`. The allow-list is empty.
- **Scripts:** the index test, the Markdown links (503), the site links (3,996) and `check_sources.sh` pass. `check_links.py` failed as it should on a deleted API page, a wrong map name and a missing index page.
- **Deploy:** all 2,670 API anchors used by the index exist on the live site, built from an older commit. A failing link check stops the deploy and leaves the old site online. I found no HTML escaping problem.
- **Rename in 40bf6f9:** the old name remains as an alias, and no current text uses it.
- **Copyright:** the index has only numbers, Lean names and tags. `tools/text_overlap.py` gives two hits in the files changed here: the title of the Bauschke–Combettes book, and the nine-word phrase "is at least as good as the Cauchy point" in `CONTENTS.md:189`, a common technical phrase. No problem found.

**Index sample:** 92 random rows over 17 works, plus all 48 "caveat" and 9 "corrected" rows. I compared the sample with the docstrings and Lean statements, both cut off when long, and most of the tagged rows with the docstring only. Apart from the rows in findings 4 and 6, the sampled attributions agree with the docstrings.

## Not checked

- The cited results against the books themselves.
- The ReasBook, optlib and TorchLean claims; these paragraphs are unchanged from the old README.
- The layout in a browser; I judged it from the HTML and CSS.
- The full Lean build, axiom check, vacuity scan, con-leche and Tenet. The U2 commits have not yet run in CI, as far as the run list shows.

The repository is unchanged, and `u2-review/` is deleted.
