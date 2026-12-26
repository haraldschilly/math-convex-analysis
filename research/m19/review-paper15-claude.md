# Review of the draft of paper v1.5 (`ecb678b`, library at `b2f6849`) by an independent Claude agent

**I found no false mathematical statement in the paper.** The formal results I compared agree with Lean except for the omitted hypotheses below. Two claims about the library are wrong as written (findings 1 and 2), and the overview table overprints the page number (finding 3). Line numbers refer to `paper/paper.tex`.

## Must fix

1. **Wrong / overclaim: Sec. "literature", l. 2613–2616, and intro, l. 402–404.** The paper says the library proves a corrected statement for each false one. That fails for Neumaier, Corollary 4.4.7. `IntervalGaussSeidel.lean` has only the two counterexamples, and its docstring lists the corollary with `CA`, `Cb` as left out.
   - Fix for l. 2615: "… and the library proves a corrected statement, except for Neumaier's Corollary 4.4.7, where we only indicate the presumable correction ($CA$ and $Cb$ for $A$ and $b$)."
   - Fix for the intro: "For all but one of the false statements the library proves a corrected one, and for all but one (another one) Lean checks a counterexample in the library; …"

2. **Wrong: Sec. "novelty", l. 2852–2853.** "The attempt either succeeds or produces the counterexample" is a false dichotomy, and the paper itself lists open questions.
   - Fix: "the attempt succeeds, or it shows which hypothesis is missing, and often leads to a counterexample."

3. **Layout: Table 2.1, PDF p. 6.** The float is 79.9 pt too tall. The page number is printed on the "Total" row, and the caption runs off the bottom of the page.
   - Fix: shorten the "Main results" entries to at most two lines, or split the table. A smaller font alone may not be enough.

4. **AI use: last paragraph, l. 3220–3226.** It describes the reviews of earlier versions but not of v1.5. Add this once the reviews are done: "The draft of version 1.5 was reviewed by an independent Claude agent [and by Gemini]; their findings were checked against the Lean code before the text was changed." Name only reviews that took place.

## Missing hypotheses

5. **Sec. "nlpmethods", l. 1018–1020.** "Strict complementarity alone identifies the active set" omits hypotheses of `eventually_activeSet_linearized_eq`.
   - Fix: "If $(p_k,\lambda_k)$ are KKT points of the subproblems with $x_k\to x^*$, $p_k\to0$, $\lambda_k\to\lambda^*$, $x^*$ is feasible, and the inactive constraints and their gradients are continuous at $x^*$, then strict complementarity identifies the active set, without a constraint qualification or second-order condition."

6. **Same section, l. 1015 (Robinson), minor.** The paper names only continuity of the gradients. Lean also assumes that the constraint functions are continuous at $x^*$. Write "for constraints and gradients continuous at $x^*$".

7. **Beck, l. 2636–2638.** "In finite dimension the claim holds iff $\operatorname{dom}\psi$ meets $\operatorname{int}\operatorname{dom}\omega$" needs the lemma's standing assumptions. Prefix it with "Under the other assumptions of the lemma".

8. **Multiplicative weights, l. 1334, minor.** The regret $L\sqrt{2N\log n}$ needs losses with entries bounded by $L$ in absolute value, and a constant step chosen for the horizon $N$. Add "for losses with entries in $[-L,L]$ and the constant step $\sqrt{2\log n/N}/L$".

9. **Nocedal–Wright, remark after Theorem 18.2, l. 2656–2657.** "Holds with a margin $\mu-\|\lambda\|_\infty$ proportional to $\|c_k\|_1$" does not say which direction is needed.
   - Fix: "holds if $\mu-\|\lambda\|_\infty$ exceeds a fixed multiple of $\|c_k\|_1$, for bounded $B_k$ uniformly positive on the null spaces."

## Credit and related work

10. **Mathlib, l. 2947–2959.** "Mathlib had none of its topics apart from those just named … same holds for the topics added since" is too strong. Mathlib has the Kullback–Leibler divergence (`InformationTheory.klFun`, `klDiv`), which the entropy module itself records.
    - Add: "Mathlib defines the Kullback–Leibler divergence; a pull request with Pinsker's inequality for finite distributions (\#36637) was closed unmerged. A pull request on the Brunn–Minkowski inequality (\#44928) is open. The full list of tracked pull requests is in `DESIGN.md`."

11. **ReasBook, l. 2984–2986, and the ADMM paragraph, l. 1607–1614.** Three overlaps are missing:
    - ADMM multiplier step sizes: ReasBook formalizes arXiv:2611.09169, with convergence in finite dimension for factors up to about 1.886, beyond the golden ratio, and counterexamples just above. This belongs under "goes further".
    - A sum theorem (`RockafellarSum_2026`).
    - From Sun–Yuan, Chapter 12: a Maratos example, second-order corrections, the watchdog technique, and global convergence of Wilson–Han–Powell for equality constraints.

12. **Gonzaga–Karas–Vanti, l. 1057–1073.** The preprint caveat appears only at l. 2714–2715. Add at the first citation: "We follow the authors' preprint; the journal version was not available to us."

## Statistics

13. **Table 4.1, fifth run.** "+116" (160,479 to 160,595) leaves out the 87 lines added when acting on the review. The timeline goes to 160,682. Write "+203", or add "+87 after the review" under Remarks.

14. **Table 6.1, l. 3073, and the source header.** The time 16:06 for `7cf633a` is the author date. Its committer date is 16:12, and all other rows match committer dates. Use 16:12.

All other recomputed figures agree:

| Item | Value |
|---|---|
| Files / lines / theorems | 193 / 160,682 / 7,284 (515 private) |
| Definitions etc. | 887 |
| Commits / `example`s | 388 / 649 |
| Table 2.1 | column sums, and the four rows I recomputed |
| FINDINGS entries (false / context / gaps / weaker) | 19 / 5 / 37 / 39 |
| Axiom check in CI | 14,296 declarations (93,959 visited) |
| Vacuity scan in CI | 7,748 scanned, 0 hits |
| con-leche in CI | 489,508 |
| Tenet in CI | 499,456 in 5,667 modules, 0 failed |

## Writing

15. **Notation.**
    - The cutting-plane paragraph (l. 2314–2316) uses $1/n$ and vol without introducing $n$. Write "Let $Q\subset\mathbb R^n$ be …".
    - $K$ is a Hilbert space in Sec. 2.1, a compact set in the line-search SQP theorem and a constant at l. 1046. Rename the last two, for example $D$ and $\kappa$.

16. **L. 2771–2772.** "collects eleven of the items of this section and the previous paragraphs" → "collects eleven of these items".

17. **Repetition; these are the best cuts for a 58-page paper.**
    - The ReasBook search history appears in the changes paragraph, docking, related work and the novelty section. Keep it in the novelty section and cross-refer.
    - The checks are described in the introduction, the standards section and the checks section. Keep the last in full.
    - Gemini's role is described three times. Keep the final paragraph.
    - The sharp forms of Neumaier 4.5.6 and BC 6.19 appear in three sections.
    - The repair details of docking runs 3 and 4, and the "Further results" lists, can be shortened.

18. **Closeness to the books.** `tools/text_overlap.py` on 31 reference texts gives three 9-word hits in the paper (l. 1111, 1422, 1778). All are standard mathematical phrases, so nothing needs rewriting. I noticed no close paraphrase.

19. **Minor source points.** There are stray double blank lines (l. 1167, 1781, 2044, 2215); the one at l. 1781 is inside a theorem. `BohnenblustKarlin1950` is in the bibliography file but never cited.

## Checked without findings

- **Lean:** the M19 results, and more than ten unchanged theorems, including Newton–Kantorovich, S-FISTA, BFGS, Douglas–Rachford and the Piyavskii bound. Every `\lean{}` name exists in the sources.
- **ReasBook:** more than the three requested facts, among them file counts, `sorry` counts, and the two Nesterov counterexamples with their date.
- **Bibliography:** seven of the nine new entries match Crossref. The `Nemirovski1995` link works. For `Bertsekas1982` I matched publisher, year and ISBN only.
- **References:** no undefined references or citations.

## Not checked

- The statements and quotations against the original books and papers; I used `FINDINGS.md` and the docstrings.
- The gaps and weaker-hypotheses entries of `FINDINGS.md`, beyond headings and counts.
- The proofs in ReasBook (not built) and the claims about optlib.
- The other 14 rows of Table 2.1 individually, and unchanged theorems outside the sample.
- The count "555 of 3,487" main statements used in `NonVacuity.lean`. I confirmed 3,487; my own looser name matching gives 629, so this neither confirms nor refutes 555.
- The layout of most PDF pages. I viewed pp. 5–8 and 46.
- No Lean build was run, and nothing in the repository was changed.
