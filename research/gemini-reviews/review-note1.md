### Summary Verdict

**Mathematical errors found: yes** — one clear mathematical error in a quoted characterization in Section 2.2 (Finding 1), one logical gap in a counterexample justification in Section 2.1 (Finding 2), and one omitted sign condition in Section 3.4 (Finding 3). Every counterexample construction itself (all nine main items, both context items, and the counterexamples in Section 6) and every main corrected theorem statement checked out by hand and against Lean. All 74 `ConvexAnalysis` declarations cited via `\lean{...}` exist at commit `2b5509f` and match the stated hypotheses, with one misplaced/omitted Lean citation in Section 6 (Finding 4) and a few minor attribution imprecisions (Findings 10–13).

**Unverified literature claims:** Because the printed textbooks and external papers are not present in this repository, all verbatim textbook quotations, page/theorem/equation numbers (for Bauschke–Combettes, Nocedal–Wright, Horst–Tuy, Nesterov, Neumaier, Beck, Rockafellar, and Sukharev), historical attributions (Combettes 2001, Arakcheev–Bauschke 2025, Zălinescu 2002, Boţ–Csetnek 2012, Long–Mordukhovich–Nam 2024, Dennis–Moré 1977, Moré–Sorensen 1982, Andrei 2021, Leyffer 2016, Byrd–Nocedal 1989, Nocedal–Yuan 1993, Dı́ez 2003, Byrd–Curtis–Nocedal 2008, Kwon 2025, Mori–Nitanda–Takeda 2021, Forsgren–Gill–Wright 2002, Nesterov 1998, ReasBook, Han–Mangasarian 1979, Pietrzykowski 1969, Burke 1991, Bertsekas–Ozdaglar 2002, Liu–Dai 2023, Byrd–Gilbert–Nocedal 2000, Lacoste-Julien–Schmidt–Bach 2012), and negative errata-search claims (`BCcorrection`, `NWerrata`, authors' web pages) are **unverified** against their primary sources.

---

### Numbered Findings

1. **Affine vs. linear subspace in the characterization of $\operatorname{sri} U$**
   - **Location:** Section 2.2 (Proposition 6.19 (iv), Literature), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L334-L336):
     > "The sharp condition follows from known facts: $x\in\operatorname{sri} U$ iff $x$ lies in the intrinsic core of the convex set $U$ and $\operatorname{aff} U$ is a closed \emph{linear} subspace"
   - **Severity:** **error** (mathematical error).
   - **What is wrong:** For a general convex set $U$ and $x \in U$, $x \in \operatorname{sri} U$ does *not* require $\operatorname{aff} U$ to be a *linear* subspace; $\operatorname{aff} U$ need not contain $0$. For example, $U = \{1\} \subset \mathbb{R}$ has $1 \in \operatorname{sri} U$ since $\operatorname{cone}(U - 1) = \{0\} = \overline{\operatorname{span}}(U - 1)$, yet $\operatorname{aff} U = \{1\}$ is not a linear subspace. What holds is that $\operatorname{aff} U$ is a closed *affine* subspace (equivalently, $\operatorname{aff}(U - x) = \operatorname{span}(U - U)$ is a closed linear subspace). The italicized emphasis on *linear* makes the error prominent (it is true for $U = D - D$ only because $0 \in D - D$).
   - **Concrete fix:** Replace "$\operatorname{aff} U$ is a closed \emph{linear} subspace" with "$\operatorname{aff} U$ is a closed affine subspace (equivalently, $\operatorname{aff}(U - x) = \operatorname{span}(U - U)$ is a closed linear subspace)".

2. **Logical slip in ruling out a common summable error sequence**
   - **Location:** Section 2.1 (Theorem 5.33 (iii), Counterexample), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L223-L224):
     > "The errors $\varepsilon_k(z)$ depend on $z$, as (5.41) allows; no common summable bound exists, since $\sup_{z\in C}\varepsilon_k(z) \ge 2$."
   - **Severity:** **error** (logical gap in justification).
   - **What is wrong:** That the *chosen* upper bounds $\varepsilon_k(z) = 2(\langle z, e_k\rangle + \langle z, e_{k+1}\rangle)$ satisfy $\sup_{z\in C} \varepsilon_k(z) \ge 2$ does not by itself imply that no *other* common summable bound $\tilde\varepsilon_k$ exists for the sequence $(x_k)$ (indeed, for odd $k$ the actual difference $\|x_{k+1} - z\|^2 - \|x_k - z\|^2$ is nonpositive, so $\tilde\varepsilon_k = 0$ works for odd $k$ despite $\sup_{z\in C} \varepsilon_k(z) = 2$). What rules out any common summable bound is that for every *even* $k$, the actual increase $\|x_{k+1} - e_k\|^2 - \|x_k - e_k\|^2$ equals $2$ (or directly by Theorem 2.1, since $d_C(x_k)$ does not converge).
   - **Concrete fix:** Replace "since $\sup_{z\in C}\varepsilon_k(z) \ge 2$" with "since for every even $k$ the actual increase $\|x_{k+1} - e_k\|^2 - \|x_k - e_k\|^2$ equals $2$ (alternatively, by Theorem~\ref{thm:bc533}, any common summable bound would force $(d_C(x_k))$ to converge)".

3. **Omitted positivity assumption $\delta > 0$ in the SQP scaling family**
   - **Location:** Section 3.4 (Remark after Theorem 18.2, Counterexample), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L623-L626):
     > "At $x = (\delta,0)$ the step is $(-\delta,0)$, again with $\lambda_{k+1} = 0$, and the directional derivative is $2\delta^2 - \mu\delta$, positive for $\mu < 2\delta = 2\norm{c_k}$"
   - **Severity:** **error** (minor mathematical oversight).
   - **What is wrong:** The formula $D(\phi_1(x;\mu); p) = 2\delta^2 - \mu\delta$ and the equality $2\delta = 2\|c_k\|$ require $\delta > 0$; for $\delta < 0$, the directional derivative is $2\delta^2 - \mu|\delta| = 2\delta^2 + \mu\delta$.
   - **Concrete fix:** Write "At $x = (\delta,0)$ ($\delta > 0$)".

4. **Misplaced and omitted Lean declaration names for Nesterov's display after Theorem 2.2.2**
   - **Location:** Section 6 (Slips in proofs), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1013-L1015):
     > "The conclusions drawn from it, the iteration bound and (2.2.17), follow from (2.2.13) (\lean{IsOptimalMethodRun.sub_le_mul_exp_div}, \lean{IsOptimalMethodRun.sub_le_of_lt_mul_log})."
   - **Severity:** **error** (wrong Lean attribution).
   - **What is wrong:** In [EstimateSequences.lean](ConvexAnalysis/EstimateSequences.lean#L885-L990), `IsOptimalMethodRun.sub_le_mul_exp_div` proves the *corrected display* $f(x_k) - f(x^\star) \le 10\mu R^2 E / (3(E-1)^2)$ (not the iteration bound or (2.2.17)); `IsOptimalMethodRun.sub_le_of_lt_mul_log` proves the first iteration bound; and (2.2.17) is proved by `IsOptimalMethodRun.sub_le_of_lt_mul_log_add`, which is not cited at all.
   - **Concrete fix:** Cite `\lean{IsOptimalMethodRun.sub_le_mul_exp_div}` after the corrected display (stating the bound $10\mu R^2 E/(3(E-1)^2)$), and cite `\lean{IsOptimalMethodRun.sub_le_of_lt_mul_log}` and `\lean{IsOptimalMethodRun.sub_le_of_lt_mul_log_add}` for the iteration bound and (2.2.17).

5. **Commit hash mismatch between `references.bib` and Appendix A**
   - **Location:** [references.bib](notes/textbook-corrections/references.bib#L485) vs. Appendix A, [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1081-L1082):
     > `note = {Commit \texttt{0459962}; ...}` vs. `at commit \texttt{2b5509f}\footnote{Full hash \texttt{2b5509fe205cf49a95efe7923a92336dd9cae091}.}`
   - **Severity:** **inconsistency** (reproducibility defect).
   - **What is wrong:** `references.bib` retains an older commit (`0459962`) predating the Horst–Tuy Proposition XI.1 and Theorem XI.1 formalizations (added in `438c400` and `2b5509f`), so readers checking out the commit from the bibliography will not find several declarations cited in Sections 5.2 and 6.
   - **Concrete fix:** Update `Commit \texttt{0459962}` in [references.bib](notes/textbook-corrections/references.bib#L485) to `Commit \texttt{2b5509f}`.

6. **Inconsistent and partly unfair boundary between the "nine items", the "two context statements", and the "five slips"**
   - **Location:** Section 1 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L122-L134)), Section 3.4 ([L597-L612](notes/textbook-corrections/schilly-textbook-corrections.tex#L597-L612)), Section 5 ([L850-L858](notes/textbook-corrections/schilly-textbook-corrections.tex#L850-L858)), and Section 6 ([L1032-L1039](notes/textbook-corrections/schilly-textbook-corrections.tex#L1032-L1039)):
     > "This is our criterion for not counting it among the nine items: for those the reader has to take the missing hypothesis from a proof, a source, another chapter, a later page, an implementation section or a sentence that states an aim rather than an assumption, or has to change the statement."
   - **Severity:** **unfair** / **inconsistency**.
   - **What is wrong:** The criterion looks reverse-engineered to keep a particular split, and produces a glaring asymmetry:
     - Section 3.4 (Nocedal–Wright's parenthetical remark after Theorem 18.2) is *not* a theorem, proposition, or lemma; it explicitly flags "*a more detailed analysis shows*", is followed in the very next sentence by "with some margin", and is followed on the next page by the step-dependent penalty rule (18.36)–(18.37) explicitly introduced for non-positive-definite Hessians. Treating it as a headline "textbook statement that needs correction" by reading it literally together with (18.32) is harsh on Nocedal–Wright (as Section 3.4's own prose half-concedes: "supports reading the remark as loose", "It is a slip in an aside").
     - Conversely, Horst–Tuy's Proposition XI.1 *is* a numbered proposition, whose preceding setup paragraph resets the notation (shifting from $k$ to $k-1$ points without repeating $a, b \in \{x^1,\dots,x^{k-1}\}$) and which fails on the book's own Algorithm XI.3 at step 3 — yet it is excluded from the headline list.
     - Similarly, Nocedal–Wright Theorem 19.1 (a numbered theorem with a formalized counterexample when read for all iterates of Algorithm 19.1) and Beck Theorem 8.31(b) ($0/0$ weights at $k=0$ in the statement) are placed in Section 6 ("Slips in proofs"), even though they are slips in theorem statements, not only proofs.
   - **Concrete fix:** Reclassify using a transparent, principled rule — for example, restrict the headline list to *numbered statements* (moving the parenthetical remark after NW Theorem 18.2 to Section 5 or 6, and deciding consistently whether HT Proposition XI.1 belongs in the main list or in "context" alongside NW Theorem 17.3 and NW Theorem 19.1).

7. **Overstated novelty/literature claim on SR1 singularity**
   - **Location:** Section 3.2 (NW Theorem 6.1, Literature), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L503-L504):
     > "We found no remark that the hypothesis is vacuous, that $n$ should be $n+1$, or that $H_k$ can become singular from a positive definite $H_0$."
   - **Severity:** **unfair** (overstatement).
   - **What is wrong:** That the SR1 update does not preserve positive definiteness and can produce a singular (or indefinite) $H_k$ from a positive definite $H_0$ is elementary and standard (NW themselves stress in Section 6.2 that SR1 does not preserve positive definiteness). What is genuinely specific and interesting in Counterexample (c) is that *the SR1 iteration (6.25), (6.28) on a strongly convex quadratic can hit a singular $H_k$ with $H_k \nabla f_k = 0$ and stall away from the solution even from a positive definite $H_0$*, contradicting the implicit nonsingularity assumption in NW's proof.
   - **Concrete fix:** Replace "or that $H_k$ can become singular from a positive definite $H_0$" with "or that, under NW's skip rule, the iteration (6.25), (6.28) can produce a singular $H_k$ with $H_k\nabla f_k = 0$ and stall away from the solution even from a positive definite $H_0$".

8. **"Charitable reading" stretched beyond its own definition for BC Proposition 6.19 (iv) (and Nesterov)**
   - **Location:** Section 1 (Calibration), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L121-L129) and Table 1 ([L148-L149](notes/textbook-corrections/schilly-textbook-corrections.tex#L148-L149)):
     > "the \emph{charitable} one, the strongest repair that the surrounding text supports. ... For seven items the charitable reading is true but needs a hypothesis that the statement does not contain and that the reader has to take from elsewhere: ... or by changing a set or a value in the statement (Proposition~6.19\,(iv) of \cite{BC}, Nesterov)."
   - **Severity:** **inconsistency** / **presentation**.
   - **What is wrong:** Nothing in the surrounding text of BC Proposition 6.19 (iv) supports reading "$\operatorname{span} D$" as "$\operatorname{span}(D - D)$" — on the contrary, the printed proof explicitly writes "$\operatorname{span}(D - D) = \operatorname{span} D$", showing that the authors meant $\operatorname{span} D$ literally and mistakenly equated the two. Replacing $\operatorname{span} D$ by $\operatorname{span}(D - D)$ is a *correction*, not a "charitable reading that the surrounding text supports". Furthermore, the sentence in lines 122–129 is grammatically mismatched ("needs a hypothesis ... that the reader has to take from elsewhere ... or by changing a set or a value").
   - **Concrete fix:** Separate genuinely text-supported charitable readings from minimal repairs that change the statement (like BC Proposition 6.19 (iv) and Nesterov Theorem 1.3.4's limit $\inf_{\mathcal F_0} f_0$), and tighten the sentence in lines 122–130 accordingly.

9. **Abstract mismatches Section 6 on both textbook count and slip type**
   - **Location:** Abstract, [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L74-L88) vs. Section 6 ([L1003-L1041](notes/textbook-corrections/schilly-textbook-corrections.tex#L1003-L1041)):
     > "While formalizing parts of five textbooks on convex analysis and optimization in Lean~4, we found nine statements that need correction ... Five slips in proofs complete the note."
   - **Severity:** **inconsistency**.
   - **What is wrong:** (a) Section 6 includes Beck's Theorem 8.31, which is from a *sixth* textbook not mentioned in the abstract. (b) Two of the five items in Section 6 (NW Theorem 19.1 on all iterates vs. outer iterates, and Beck Theorem 8.31 (b) with $0/0$ weights at $k = 0$) are slips in *statements/formulations*, not only proofs — which line 1005 acknowledges ("slips in proofs or imprecise formulations"), contradicting the abstract and Section 6 heading.
   - **Concrete fix:** In the abstract, write "Five slips in proofs or formulations (including one from Beck) complete the note" (or mention all six textbooks in the opening sentence), and retitle Section 6 "Slips in proofs and formulations".

10. **Incomplete Lean citation for Nesterov's counterexample**
    - **Location:** Section 4.2 (Nesterov Theorem 1.3.4, Counterexample), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L750-L751):
      > "Lean (\lean{not_tendsto_iInf_nesterovBarrier}) states each claim of this paragraph, for every sequence $t_k\to\infty$."
    - **Severity:** **inconsistency** (minor Lean mismatch).
    - **What is wrong:** In [BarrierMethods.lean](ConvexAnalysis/BarrierMethods.lean#L565-L615), `not_tendsto_iInf_nesterovBarrier` directly uses `Ioo (-1) 0` and does not itself state that `{x | nesterovF1 x ≤ 0} = [-1, 0] ∪ {1}` or `interior {x | nesterovF1 x ≤ 0} = (-1, 0)`; those two claims of the paragraph are proved in the preceding theorems `setOf_nesterovF1_nonpos` and `interior_setOf_nesterovF1_nonpos`.
    - **Concrete fix:** Cite `setOf_nesterovF1_nonpos`, `interior_setOf_nesterovF1_nonpos`, and `not_tendsto_iInf_nesterovBarrier` together.

11. **Misleading placement of Lean citations for SQP $\delta$-scaling and NW Theorem 11.3 (i)**
    - **Location:** Section 3.4 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L623-L627)) and Section 6 ([L1039-L1041](notes/textbook-corrections/schilly-textbook-corrections.tex#L1039-L1041)):
      > "the failure occurs arbitrarily close to the solution when the margin is small (\lean{sqp_reflHessian} computes the data for a unit vector $e$ in any real inner product space)."
      > "The bound $1/2$ in the proof of Theorem~11.3\,(i) of \cite{NW} should be $3/4$ (\lean{inexactNewton_tendsto});"
    - **Severity:** **inconsistency** (minor Lean attribution).
    - **What is wrong:** (a) [sqp_reflHessian](ConvexAnalysis/SQP.lean#L1011-L1018) formalizes the $\delta = 1, \mu = 1$ case ($x = e$), not the $\delta$-scaled family (which is on paper only and is omitted from Appendix A's paper-only list at lines 1122–1125). (b) [inexactNewton_tendsto](ConvexAnalysis/NonlinearEquations.lean#L321-L327) proves Q-linear convergence for $\kappa\eta < q < 1$, not the arithmetic correction $1/2 \to 3/4$ in NW's proof.
    - **Concrete fix:** Move the `\lean{sqp_reflHessian}` parenthetical to the end of the $x = (1,0)$ sentence (and list the $\delta$-scaling remark in Appendix A's paper-only summary), and rephrase line 1040 as "The bound $1/2$ in the proof of Theorem~11.3\,(i) of \cite{NW} should be $3/4$; the theorem holds (\lean{inexactNewton_tendsto}), and this is already entry~44 of \cite{NWerrata}."

12. **Minor sign imprecision in Appendix A's description of `l1Penalty`**
    - **Location:** Appendix A, [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1112):
      > "\lean{l1Penalty} is (17.22) with the violations $c_i$ and $\min(c_i,0)$."
    - **Severity:** **inconsistency** (minor).
    - **What is wrong:** In [PenaltyMethods.lean](ConvexAnalysis/PenaltyMethods.lean#L135-L153), `l1Infeasibility` sums `|constraintViolation E c i x|`, i.e., $|c_i|$ for $i \in \mathcal E$ and $|\min(c_i, 0)| = [c_i]^-$ for $i \notin \mathcal E$, whereas $\min(c_i, 0)$ itself is nonpositive.
    - **Concrete fix:** Change to "with the violations $|c_i|$ and $|\min(c_i,0)|$" (or "taking absolute values of $c_i$ and $\min(c_i,0)$").

13. **Minor notation, wording, and hygiene inconsistencies**
    - **Location:** Table 1 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L159)), Section 4.3 ([L839-L842](notes/textbook-corrections/schilly-textbook-corrections.tex#L839-L842)), preamble ([L16](notes/textbook-corrections/schilly-textbook-corrections.tex#L16)), and [references.bib](notes/textbook-corrections/references.bib#L195-L205):
      > Table 1: `limit $\inf_{F_0} f_0$, or feasible set in $\cl F_0$` (vs. `$\mathcal F_0$` throughout Section 4.2); Section 4.3: `Not found.` followed by `so ``not noted'' means as far as we could find.`
    - **Severity:** **inconsistency** (minor).
    - **What is wrong:** Notation drift (`F_0` vs. `\mathcal F_0`), minor wording drift ("Not found" vs. "not noted"), an unused package `\usepackage{longtable}`, and three uncited BibTeX entries (`DennisMore1974`, `KhalfanByrdSchnabel1993`, `WaechterBiegler2000`).
    - **Concrete fix:** Use `\mathcal F_0` in Table 1, align "not noted" with "not found" in Section 4.3, and remove the unused package and uncited BibTeX entries.

14. **Two paper-only mathematical remarks need one extra clause to be self-contained**
    - **Location:** Section 2.1 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L242-L244)) and Section 5.2 ([L962-L963](notes/textbook-corrections/schilly-textbook-corrections.tex#L962-L963)):
      > "If $\operatorname{span}(C - C)$ is finite-dimensional (in particular in finite dimension), $d_C(x_k)$ converges also for errors that depend on the point, since the component of $x_k$ in $\operatorname{span}(C - C)$ converges"
      > "At the second point every choice gives $\Delta_2 = L(b-a)/2$, so the proposition holds there."
    - **Severity:** **presentation** (clarity).
    - **What is wrong:** Both claims are true, but slightly elliptical. (a) In Section 2.1, convergence of $d_C(x_k)$ uses both convergence of the projection $u_k$ of $x_k - c_0$ onto $V = \operatorname{span}(C - C)$ *and* convergence of the orthogonal residual norm $\|w_k\|^2 = \|x_k - c_0\|^2 - \|u_k\|^2$ (for a fixed $c_0 \in C$, giving $d_C(x_k)^2 = d_{C - c_0}(u_k)^2 + \|w_k\|^2$). (b) In Section 5.2, $\Delta_2 = L(b-a)/2$ for every choice holds specifically because Algorithm XI.3 starts at the midpoint $x^1 = (a+b)/2$; for another start such as $x^1 = a$, Piyavskii's second point $x^2 = b$ gives $\Delta_2 = L(b-a)/2 > L(b-a)/3 = \Delta_2(a + \frac{2}{3}(b-a))$.
    - **Concrete fix:** Add the convergence of the orthogonal component's norm in Section 2.1, and write "At the second point of Algorithm~XI.3 (which starts at the midpoint) every choice gives $\Delta_2 = L(b-a)/2$" in Section 5.2.

15. **AI co-authorship and institutional affiliation**
    - **Location:** Title block, [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L63-L67):
      > `\and Claude (Opus 5.5)\thanks{An AI system (large language model), Anthropic. See Appendix~\ref{sec:ai} for the use of AI in this work.}\\ {\normalsize Anthropic}`
    - **Severity:** **presentation** (journal policy).
    - **What is wrong:** Virtually all mathematical journals (Springer, SIAM, Elsevier, AMS, COPE guidelines) prohibit listing an AI system as an author because it cannot assume scholarly or legal accountability (as Appendix B itself notes, Harald Schilly "is responsible for the content"). Placing "Anthropic" in the affiliation line also implies institutional authorship/endorsement.
    - **Concrete fix:** List Harald Schilly as sole author and keep the full AI disclosure in an Acknowledgments note and Appendix B.

16. **Suitability for a "short communications" venue: length, inline Lean identifiers, and unchecked primary references**
    - **Location:** Whole manuscript, especially Section 6 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1003-L1041)) and the "Literature" paragraphs throughout Sections 2–5.
    - **Severity:** **presentation**.
    - **What is wrong:** At ~1,140 lines of LaTeX, the draft is long for a short communication, especially since several items are already known in substance. Three specific cuts/edits would make it much tighter for a journal referee:
      1. **Trim or cut Section 6:** Including minor slips — particularly NW Theorem 11.3 (i), which is already entry 44 of NW's official errata — dilutes the main contribution.
      2. **Move long `\lean{...}` names out of the prose:** Inline 40–60 character identifiers (e.g., `strongWolfeConditions_halving_and_not_armijoCondition_one`) interrupt mathematical reading. A compact cross-reference table in Appendix A mapping each section/theorem number to its Lean declarations would keep the prose clean without losing verifiability.
      3. **Resolve or cut "could not check" literature disclaimers:** Several Literature paragraphs rely on secondary summaries or record paywall blocks ("we could not see the theorem itself", "we could not access the text", "we did not check the journal version", "the publisher's pages could not be inspected", "an inference"). While the candor is admirable in a draft, a journal referee will ask the authors either to verify the key primary sources (e.g., Byrd–Nocedal 1989, Fiacco–McCormick 1968, Wright 1992, the published version of Liu–Dai 2025, and BC's first edition) or to remove unverified speculations.
    - **Concrete fix:** Cut NW Theorem 11.3 (i) and condense the rest of Section 6 (or drop Section 6 altogether), tabulate the Lean declaration names in Appendix A, and verify or prune the uninspected literature references before submission.
