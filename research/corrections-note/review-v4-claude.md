# Review of the corrections note, version 4 (commit de012c4), by an independent Claude subagent, 2026-12-29

All findings were checked and acted on. On finding 8: the combined statement is in the library
(`ConvexAnalysis.IsEllipsoidRun.exists_sub_le_of_two_pow_mul_le_of_le_one`) and is now cited.

I found no error in any counterexample or corrected statement, and no misquotation in the new text. The findings are about credit, completeness, internal consistency and wording. Nothing in the repository was changed.

## Findings, most serious first

**1. Line 1058, credit for Theorem 4.2.3 is overclaimed.**
- The note says "Ours are the diagnosis of the proof and the proof of the corrected statement."
- ReasBook has both. In the branch cited, the docstring of `Theorem_4_2_3.lean` says: "At k = 3 the squared ratio in the line after (4.2.44) is 2/5 < 4/9". That is the same diagnosis at the same k.
- The theorem `acceleratedCubicRegularization_gap_le_inverse_cubic_rate` in that file is the corrected bound (C = 12L₃, constant 14).
- Lines 1098f. already concede the second point ("ReasBook proves the corrected statement as well"), so the note contradicts itself.
- ReasBook also proves a uniform estimate with the smaller C = (6+3√2)L₃. That is worth a clause, since "corrected" does not mean "smallest possible C".
- Fix: "ReasBook also notes that the estimate after (4.2.44) fails at k = 3 and proves the corrected bound. Our library has its own proofs of both, and shows that condition (4.2.43) holds for all k iff C ≥ 4(L₃+M)."

**2. Lines 1104 and 156, the list of affected results is incomplete, and the count is inconsistent.**
- The introduction says "the constants of two results that use Theorem 4.2.3". Line 1104 lists three places: Lemma 4.2.7, Theorem 4.2.4 and (4.2.70).
- Missing: (4.2.75) on p. 292, whose first estimate cites (4.2.47) explicitly.
- Missing: the restart count (12e(1+…))^{1/3} on p. 293, which comes from Lemma 4.2.7.
- (4.2.72) also inherits the constant from (4.2.70).
- Page 290 states without proof that Theorem 4.2.3 also holds for the modified method.
- Fix: add these to line 1104, and in line 156 write "the constants of the results that use Theorem 4.2.3". Line 1757f. ("the constants behind Theorem 4.2.3") should read "the constants that rest on Theorem 4.2.3".

**3. Line 1614, the heading claim of the slips section is not true of the new slip on Theorem 4.2.4.**
- The section says the slips are ones "whose theorems, as intended, are true".
- The paragraph on Theorem 4.2.4 ends "Whether the bound of the theorem holds for the process as printed is open here". That theorem also rests on the false bound of Theorem 4.2.3.
- Exercise 9.13 has no printed proof, so the criterion "correction is forced by the statement's own proof" does not cover it either.
- Fix: for example "…whose theorems are true as intended, or, for Theorem 4.2.4 of Nesterov, true after a small change of the method". Also mention the exercise separately.

**4. Appendix "Use of AI" (from line 1856), no paragraph for version 4.**
- Versions 2 and 3 each say who found the items and how they were reviewed. For version 4 only the model version is named.
- The general sentence "the others were found during the formalization or its reviews" is wrong for the falsity of Theorem 4.2.3, which comes from ReasBook.
- Fix: add a "Version 4" paragraph on origin and reviews, including ReasBook's role.

**5. Line 1434, credit to Tseng for the corrected hypothesis is missing.**
- Tseng's Section 5 has Assumption C2, "dom f₀ = Y₁ × ⋯ × Y_N". Together with B1–B3 (f₀ continuous on its domain, and so on) it gives that every cluster point is a coordinatewise minimum.
- This is the product-domain hypothesis of the corrected theorem, in a refereed paper from 2001. It is a better source than Yu's notes.
- The note discusses only Theorem 4.1 (c).
- Fix: add one sentence citing C2. "Partly known" in the table can stay, or become "condition known".

**6. Lines 1676–1682 (Algorithm 18.3), the acceptance test is not named.**
- Theorem 18.3 concerns the method of Section 18.7, with η ∈ (0,1) and the model decrease q_μ(0) − q_μ(p).
- Algorithm 18.3 has η ∈ (0, 0.5) and tests with the directional derivative D₁.
- Lean uses the Section 18.7 test in both the counterexample and the positive theorem. The module docstring says the D₁ test is "Not treated".
- I checked the counterexample by hand and by script. The step is α_k = τ/(2^{k+3}x_k) ≤ τ/8.
  - The Section 18.7 test accepts it for all η < 1.
  - The D₁ test needs α_k ≤ (1−η)/2. That always holds for η ≤ 3/4, so for the whole range of the algorithm, but fails for η near 1.
- So the counterexample works for both tests. But "any η, τ ∈ (0,1)" is right only for the Section 18.7 test, and "with this rule it holds" is proved only for that test.
- Fix: write "with the acceptance test of Section 18.7, to which Theorem 18.3 refers, and any η, τ ∈ (0,1)", and add "for η < 1/2 the steps also pass the test of Algorithm 18.3 (on paper)".

**7. Line 1086, the file path in ReasBook is wrong as given.**
- The book's directory has its own `Chap04/`, containing only section files. The cited file is in `Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Theorem_4_2_3/ProfileCounterexample.lean` under that directory.
- Its imports also reach a separate package, ReasLib, pinned at commit c3dc0c3.
- I followed the whole import closure in both repositories (379 modules, not counting Mathlib). It has no `sorry`, `admit`, `axiom` or `native_decide`, so the note's claim is correct.
- Fix: give the full path and say that the search covered the pinned ReasLib as well.

**8. Lines 1040–1044, "The printed form is right for large k" is stronger than the two Lean results cited.**
- The first result has the printed Lipschitz condition but the constant 2MR. The second has the constant MR but f Lipschitz on all of Q.
- The combination (printed condition and MR together) looks true to me: the actual volume ratio is eventually less than half the printed one, so the comparison points lie in B(x*,R). But it is not one of the cited theorems.
- Both Lean results are also about the best of the first k test points.
- Fix: "For large k each of the two changes can be avoided: …", or prove and cite the combination.

**9. Lines 894–909 (Proposition IX.4), a small fairness point.**
- The printed text calls f "a concave function", which elsewhere in the book usually means a real-valued one (f: ℝⁿ→ℝ). A reader could take finiteness from that word.
- The note's answer is sound: p. 449 introduces dom f, p. 462 allows unbounded Y, and Algorithm IX.4 does not check finiteness. But it should name this reading.
- Fix: add "One may read 'concave function' as real-valued; then the proposition is true, but it does not apply to the f of the section."

**10. Theorem at lines 1030–1035 (ellipsoid method), a hypothesis is implicit.**
- The theorem never says that y₀, y₁, … is a run of the method started from the ball B₂(y₀,R).
- Fix: begin "Let (y_j) be a run of the ellipsoid method started with B₂(y₀,R), n ≥ 2, …", and add M ≥ 0.

**11. Lines 154–158, the sentence is hard to read.**
- "Apart from one remark … and the conical form …, a step …and the constants …, none of the errors propagates …(…), as far as we checked" mixes two lists and a long parenthesis.
- Fix: split it in two, for example "Four errors reach other parts of their book: …. Beyond these, and the results named here that rest on a listed item, none propagates as far as we checked."

**12. Minor: ReasBook on Theorem 3.2.11.** Its version assumes not only the distance bound but also that the selected point lies in B(x*,R). Adding that shows both gaps are assumed away.

## Verdict per new item

- **Horst–Tuy, Proposition IX.4:** correct. The counterexample, the run of Algorithm IX.4, the quotations and pages, and both Lean names check out. See finding 9.
- **Nesterov, Theorem 3.2.11:** correct.
  - I recomputed the seven steps exactly in ℚ(√3). They agree with the Lean data, and only y₂ and y₇ are feasible.
  - With the unit vector c, ⟨c, x−x*⟩ is 1.149 at y₂ and 1.028 at y₇, both above 1.
  - The linear example and "k ≥ 10 in the plane" are right.
  - See findings 8, 10 and 12.
- **Nesterov, Theorem 4.2.3:** correct.
  - The quotient falls below 2/3 from k = 3 on, and C ≥ 4(L₃+M) is the exact condition.
  - ReasBook's two theorems say what the note reports: Euclidean plane, Lipschitz constant 1, C = 6, x₀ = 0, constants 8 and 14. Its first-steps and special-case results exist.
  - Credit and the list of effects need findings 1, 2 and 7.
- **Beck, Lemma 9.7 (with Theorems 9.8, 9.12 and 9.24):** correct and fair. The counterexample meets every printed hypothesis, the quotations are exact, the Lean theorems match, and ReasBook's added condition is described correctly.
- **Beck, Theorem 14.3:** correct and fair. I checked the block minimizers by hand and the iterates numerically. The Lean theorem has exactly the stated hypotheses. The remarks on Tseng's Theorem 4.1 are right: this F is not regular on X⁰, so parts (a) and (b) are indeed not concerned. See finding 5.
- **Slip, Nesterov Theorem 4.2.4:** correct. The cubic step has residual exactly 0, and the squared distance grows from 169 to 106954/625 ≈ 171.1. The constant 112 is right. See finding 3.
- **Slip, Nocedal–Wright Algorithm 18.3:** correct in substance. See finding 6.
- **Slip, Nocedal–Wright Theorem 17.6:** correct; quotation, pages and Lean statements agree.
- **Slip, Nocedal–Wright Exercise 9.13:** correct; η is the supremum over a box that contains both points.
- **Remark on PALM:** mathematically correct, and the Lean statement matches. I could not get the paper, so the quotation from Remark 3.4 (i) is not checked. The remark of Attouch et al. is described correctly.

## Counts, Lean names, LaTeX

- **Counts:** all agree. Sixteen items, fifteen false as printed, fourteen counterexamples in our library, 8 + 6 + 2 readings, ten slips, and the Discussion's classes 6 + 4 + 1 + 2 + 1 + 1 + 1 = 16. The only mismatch is "two results" in finding 2.
- **Lean names:** every name cited in the new items exists and states what the note says, except for the points in findings 6 and 8.
- **LaTeX:** the existing log shows no undefined references and no overfull boxes. I did not rebuild it.

## Not checked

- **Sources I could not get:** Nesterov's 2008 paper (constants 12L₃ and 14, and its Theorem 3) and the PALM paper.
- **Sources I did not look up:** Bauschke–Bolte–Teboulle, Bertsekas 1982, Thieu, Nesterov's 1998 notes and the errata lists.
- **Nemirovski's notes:** I downloaded them but did not confirm the exact statement.
- **Checked against the sources:** Yu, Vontobel–Koetter, Bubeck, Tseng and Attouch et al.; the statements about them are right.
