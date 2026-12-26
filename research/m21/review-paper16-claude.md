# Review of paper v1.6

I reviewed `paper/paper.tex` at `b1e2ad9` against the library at `bd39a42`. Line numbers refer to `paper.tex` at `b1e2ad9`. No theorem environment is false. Findings 1–4 are sentences in the running text that say something different from the Lean statement, and they should be fixed before the tag. I changed no repository file.

## A. Statements that differ from the Lean theorem

**1. §2.13, "Alternating minimization", l. 1337–1338: the two-block rate.**
- **Text:** "the smaller of the two partial Lipschitz constants suffices". It gives no rate and no hypotheses.
- **Lean:** `IsAltMinPairRun.apply_succ_le_add` gives the bound m + 2·min(L₁R₁², L₂R₂²)/(k+4). For every k it needs a point z with F(z) ≤ m, ‖u_k − z₁‖ ≤ R₁ and ‖v_k − z₂‖ ≤ R₂.
- **Problem:** the smaller *product* L_iR_i² counts. That is the smaller constant only when the radius is common.
- **Replace by:** "For two blocks, a start that is already minimal in the second one, and for every k a point z with F(z) ≤ m whose blocks are within R of those of x_k, F(x_{k+1}) − m ≤ 2 min(L₁, L₂)R²/(k + 4), where L_i is the Lipschitz constant of the i-th partial derivative in its own block (`IsAltMinPairRun.apply_succ_le_add`); a rate with min(L₁, L₂) is due to [Beck2015]."

**2. §2.13, dual subgradient method, l. 1289–1291: the rate under a Slater point.**
- **Text:** "t_n‖g(x_n)‖ and t_n are of the order 1/√(n+1) in the sense of the Lean statement".
- **Lean:** `IsDualSubgradientRun.partialAverage_le_of_slater` has one-sided conditions, t_n‖g(x_n)‖ ≤ 1/√(n+1) ≤ L·t_n. It also needs a finite infimum over the feasible set, which the text omits.
- **Replace by:** "If there is a Slater point, the infimum over the feasible set is finite, and t_n‖g(x_n)‖ ≤ 1/√(n+1) ≤ L t_n for a constant L, the averages over the last half of the iterates have an error of order 1/√k in the value, from both sides, and in the constraints".

**3. §2.8, "Merit functions", l. 913–918: the second-order correction.**
- **Problem:** the shortened text no longer says what p is, or that the model Hessian must be near the Hessian of the Lagrangian. "The smoothness assumptions of the Lean statement" does not cover this, because it is not a smoothness condition.
- **Lean:** `exists_forall_l1Penalty_add_lt` needs x ≠ x⋆ near x⋆, B near ∇²ₓₓL(x⋆, λ⋆), and (p, l) solving the Newton–KKT system with B.
- **Replace by:** "…proves, for equality constraints in finite dimension: let x⋆ be a KKT point with linearly independent constraint gradients and a Hessian of the Lagrangian positive definite on their null space, let the gradients be differentiable at x⋆ and those of the c_i Lipschitz near it, and let η < 1/2 and μ > ‖λ⋆‖_∞. Then for all x ≠ x⋆ near x⋆ and every SQP step p whose model Hessian is near that Hessian, the corrected step p + q passes the test with the directional derivative".

**4. §2.14, "Damped Newton and logistic regression", l. 1445–1449: role of Bach's estimates and parameters.**
- **Problem 1:** the text reads as if Bach's estimates give the quadratic phase. In the proof of `IsDampedNewtonRun.exists_quadratic_logistic_intercept` that phase comes from the general theorem, `IsDampedNewtonRun.exists_quadratic`, with global Lipschitz constants of the gradient and the Hessian. Only the scalar self-concordance bound enters, to bound the Hessian from below on a ball.
- **Problem 2:** the text ties the result to scikit-learn's parameters. The theorem holds for all 0 < α < 1/2 and 0 < β < 1.
- **Replace by:** "…has a unique minimizer iff both classes have positive weight (…). Then damped Newton, for all 0 < α < 1/2 and 0 < β < 1, among them the Armijo parameters of scikit-learn, reaches the quadratically convergent phase after finitely many steps (…); a self-concordance estimate as in Bach bounds the Hessian from below on the initial sublevel set."

**5. §2.15, ergodic ADMM, l. 1619–1620.**
- **Text:** "The upper bound on the value alone needs no multiplier".
- **Lean:** `IsProxADMMRun.average_le_of_feasible` compares with every feasible point, takes γ = 0, and needs f and g proper.
- **Replace by:** "For proper f and g the upper bound on the value holds against every feasible point, with γ = 0 and without a multiplier".

**6. Small gaps in hypotheses.**
- **l. 1243, greedy coordinate descent:** add "L > 0, step 1/L in a coordinate with the largest partial derivative in absolute value", and say that R is measured in the ℓ₁ norm.
- **Theorem 2.20, l. 1328:** "two consecutive ones" can be read cyclically, and in that reading Powell's example contradicts it. Write "two consecutive ones, i and i + 1".
- **Theorem 2.20, l. 1325 and 1329:** "proper metric spaces" and "coordinate-wise minimum" are undefined. Add "(closed balls are compact)" and "(no change of a single block lowers F)".
- **Theorem 2.18, l. 1313:** say that the derivatives of ω are also taken within C.
- **Corollaries of Theorem 2.18:** the linear, exponentiated gradient and Poisson rates need N ≥ 1.
- **§2.10, l. 1000:** the paragraph uses "distance generating functions" before the term is explained. Write "natural functions ω for the Bregman steps".
- **Legendre section:** f is introduced on a normed space, but the library defines "essentially strictly convex" on inner product spaces. Say so at that term.

## B. Claims about the paper, the literature and the checks

**7. §1, contribution 3, l. 335–340.**
- **Problem:** it announces places "where the formal statements came out more general than the form in which they were first written". The section on this was deleted.
- **Replace by:** "and on the places where the formal statements need weaker hypotheses than the sources or differ from them, including textbook statements that are false as stated, …".

**8. §4.5, l. 2740–2742: credit for exempting two blocks.**
- **Problem:** only Yu (2021) is credited. The library's own docstring (`AlternatingMinimization.lean`, l. 86) says that Tseng's Theorem 4.1 (c) of 2001 already exempts two blocks.
- **Replace by:** "The product domain for Theorem 14.3 of Beck is known from lecture notes of Yu, who calls it necessary. That two blocks need no uniqueness is in Tseng's Theorem 4.1 (c) and in Yu's notes. We found no published counterexample."

**9. §3.8, l. 2509–2511: what continuous integration checks.**
- **Problem:** the text says CI checks "that the names in the Markdown files exist". The site check covers links in Markdown, and Lean names in the docstrings of the library. Of the Markdown files, only the names in `GETTING_STARTED.md` are checked, by `verify/examples.sh`.
- **Replace by:** "Continuous integration also checks the links of the website and the Lean names in the docstrings and in `GETTING_STARTED.md`."

**10. §4.8, l. 2858–2859: the `exact?` searches.**
- **Problem:** "tried 23 general statements … and found none of them in Mathlib" omits that four searches stopped at the heartbeat limit, as `ROADMAP.md` records.
- **Fix:** add "(four searches stopped at the time limit)".

**11. Chapter 5, "Mathlib", l. 2870–2875: open pull requests.**
- **Problem:** the text says open pull requests overlap "only as below". The docstrings of the spectral files also name #33406 (majorization), #32126 (singular values) and #44525 (Schatten classes). All three are still open.
- **Fix:** add after the list: "Pull requests on majorization (#33406), singular values (#32126) and Schatten classes (#44525) are close to Section 2.16 but contain none of its results." Check the section number.

## C. Layout (all 58 pages viewed)

**12. Stretched lines.** Nothing is cut off and there is no "??". Long unbreakable Lean names cause wide gaps on many pages:
- **Worst:** p. 16 (after Theorem 2.15) and p. 8 (Lean line of Theorem 2.6, where the underscores are letter-spaced).
- **Also:** pp. 4, 6, 7, 9, 11, 15, 20, 26, 27, 35 and 37.
- **Fix:** set the "Lean:" lines `\raggedright` through one macro, and allow breaks after `_` and `.` in `\lean`. For the running paragraphs, a larger `\emergencystretch` helps once the names can break.

**13. Single places.**
- **p. 15:** the formula ⟨x − y, ∇f(y)⟩ in Theorem 2.13 (iii) breaks inside the bracket. Display it.
- **p. 18:** Listing 2.2 has a thin white gap in the background at `L⁻¹`.
- **p. 53:** only four lines of Chapter 7 spill over. The cuts in part D should remove them.

**14. Bibliography.**
- **Lost capitals:** protect them with braces in [37] and [51] ("quasi-newton"), [140] ("in python"), [179] ("reduction theory") and [86] ("optimization. necessary").
- **Uncited entries:** six entries in `references.bib` are no longer cited and can go: AndreaniHaeserMartinez2011, AndreaniMartinezSvaiter2010, AuslenderTeboulle2006, FalkHoffman1976, Powell1973, Tseng2008.

## D. Writing and cuts

**15. Proposed cuts, largest gain first.**
- **§6.2, l. 2971 ff.:** the list of dated sizes is history and repeats "Changes in 1.6". Replace it by: "The library grew to 215 files with 178,521 lines by 26 December 2026."
- **§4.5, the paragraph on Tseng's theorem:** cut it to about half. Keep the reading that fails and the statement that parts (a) and (b) are not affected; refer to `FINDINGS.md` for the rest.
- **§6.4, "Wrong findings", l. 3044:** two sentences are enough: how many there were, and that each finding is checked against the source and the Lean code.
- **§4.7, "Weaker hypotheses", l. 2835:** it repeats the 46 entries already counted in §4.5. State the number once.
- **ReasBook's counterexample to Nesterov's Theorem 4.2.3:** it is mentioned three times. Keep the one in §4.5.
- **Library size:** it appears in the abstract, "Changes in 1.6", Table 2.1 and §6.2. Keep the abstract and the table.

**16. History and undefined terms.**
- **l. 1158:** delete "the fixed-step theorems are now derived from these".
- **§6.2:** "usability round" and the codes M12 and M16–M21 mean nothing to an outside reader. Write "the work on examples and the index", and explain once that M*n* is a milestone of `ROADMAP.md`.

## Checked and found correct

**Statements, compared with Lean:**
- **Legendre functions:** Theorem 2.13, the normed-space direction, the ℓ² counterexample and the mirror step.
- **Proximal gradient and gradient steps:** linear rate of the values, backtracking, V-FISTA, and gradient steps in normed spaces with both constants.
- **Bregman method:** Theorem 2.18 and its corollaries, apart from finding 6.
- **Subgradient methods:** the constant (2 + log 3)Λ√Θ/√(k+1) and the general dual subgradient bound.
- **Dual proximal gradient:** Theorem 2.19 and its examples.
- **Alternating minimization:** Theorem 2.20, the convex case, and the p-block rate 2Lp(p−1)R²/(k+2).
- **Ergodic ADMM:** δ and 2δ.
- **Spectral functions:** Theorem 2.24 and its consequences.
- **Pattern search:** all hypotheses, and the claim that the method can fail without them.
- **Damped Newton:** the iteration bound (9.36) and where each assumption is made.

**Literature findings:**
- Beck's Theorem 14.3 agrees with the copy of the book I read. I recomputed the counterexample's iterates and limit, and the Lean statement contains all printed hypotheses.
- The Tseng paragraph, the smaller slips in Beck, and the entry on Lemma 9.7 agree with `FINDINGS.md`.
- The wording is neutral. Apart from finding 8, the credits agree with `FINDINGS.md`.

**Numbers, recomputed or read from the CI logs of `bd39a42`; all match:**
- **Size:** 215 files, 178,521 lines, 8,065 theorems (595 private), 953 definitions, and the spectral row of Table 2.1.
- **Findings:** 20, 5, 42 and 46.
- **Checks:** 15,740 declarations, 96,827 constants, the results of the vacuity scan, 507,888 (con-leche), 517,959 (Tenet), 747 examples, thirteen canaries and eight degenerate witnesses.
- **Index and coverage:** 1,498 rows for 46 works. For Beck, 174, 48 and 52 of 274 theorems (72%), and 61, 43 and 80 of 184 (61%), with their intervals.
- **Process:** 440 commits, all with the co-author line; 107 reviews of 57 packages.

All Lean names and citation keys used in the paper exist.

## Not checked

- I ran no Lean build. I read the statements, but did not recompile the proofs.
- In Table 2.1 I checked only the totals and the spectral row.
- I did not check the counts 653 and 3,856, or the claim that at least one main theorem of each file is covered.
- I took the review counts before M21 from `ROADMAP.md`.
- I did not check claims about ReasBook and optlib in their repositories. For open Mathlib pull requests, I checked only the state of the three in finding 11.
- I did not consult the primary sources Tseng, Yu, Lewis, Davis, Gao–Zhang, He–Yuan, Combettes–Dũng–Vũ and Chambolle–Pock. Finding 8 rests on the library's docstring.
- Apart from Theorem 14.3, I did not compare the items on Beck with the book.
- I did not check the new bibliography entries at Crossref.
- I did not run `tools/text_overlap.py`. Run it before publication.
- I did not review older passages that are unchanged since version 1.5.
