**Verdict:** **No mathematical error was found** in the mathematics of version 2 (commit `ca14abe`): the counterexample to Neumaier's Theorem 4.5.12, the step-by-step interval Gaussian elimination, the fat hull $\mathbf{B}^{\mathrm{H}}(C\mathbf{b})$, the thin $\mathbf{A}^{\mathrm{F}}\mathbf{b}$, the midpoint-inverse preconditioning $C = \check{\mathbf{A}}^{-1}$, the diagnosis of the proof gap, the corrected theorem and corollary, both counterexamples to Corollary 4.4.7, and the truth of Corollary 4.4.7's intended statements all check out by hand and match [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean) and [NonVacuity.lean](verify/NonVacuity.lean). Every count ("ten", "nine", "nine of the ten", "five", "three", "six"), every `\lean{...}` declaration name, and the cited commits (`d8dec6f`, `2b5509f`), Lean toolchain (`v4.37.0-rc2`), and Mathlib commit (`07be4be`) are consistent with the repository.

Below is the numbered list of findings (all in [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex)), followed by a summary of checks and items unverified without the book.

---

### Findings

1. **Suspicious quotation in the proof of Theorem 4.5.12 ("$\check{\mathbf{B}}$ is strictly diagonally dominant")**
   - **Location:** Section 4.4 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L907)), *Statement as printed*.
   - **Severity:** inconsistency / wording (*unverified* without Neumaier 1990, p. 163).
   - **What is wrong:** The quoted proof reads: ``Then $\check\B$ is strictly diagonally dominant and $\langle\B\rangle = \langle C\A\rangle$``. The construction $\mathbf{B}_{ik} := [-1, 1](C\mathbf{A})_{ik}$ ($i \ne k$) makes $\check{\mathbf{B}}$ **diagonal**—which is the exact hypothesis required by Theorem 4.5.11 (as stated on line 912). Strict diagonal dominance of the midpoint is *not* enough for Theorem 4.5.11 (in the counterexample, $\check{\mathbf{A}} = \begin{pmatrix} 5/2 & 1 \\ 1 & 2 \end{pmatrix}$ is already strictly diagonally dominant, yet Theorem 4.5.11 fails). Either the transcription inadvertently replaced "diagonal" by "strictly diagonally dominant" from the theorem statement above, or Neumaier's book itself has a misprint here.
   - **Concrete fix:** Re-check the page image of p. 163 of Neumaier (1990). If the book prints `diagonal`, fix the quotation; if the book literally prints `strictly diagonally dominant`, add `[sic]` or a brief parenthetical note pointing out that $\check{\mathbf{B}}$ is in fact diagonal as Theorem 4.5.11 requires.

2. **Discussion mischaracterizes the Theorem 4.5.12 proof gap as "uses a theorem outside its hypotheses"**
   - **Location:** Section 6, Discussion ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1230-L1233)).
   - **Severity:** inconsistency.
   - **What is wrong:** Line 1230 writes: *"One is a proof step that uses a theorem outside its hypotheses: the proof of Theorem 4.5.12 of Neumaier needs Theorem 4.5.11 for a matrix whose midpoint is not diagonal, and its passage to a wider matrix that meets these hypotheses changes what Theorem 4.4.9 then bounds: the hull of the wider system, not of the given one."* Neither Theorem 4.5.11 nor Theorem 4.4.9 is actually used outside its hypotheses in Neumaier's proof: as Section 4.4 ([lines 925–929](notes/textbook-corrections/schilly-textbook-corrections.tex#L925-L929)) and the lesson at [lines 1243–1245](notes/textbook-corrections/schilly-textbook-corrections.tex#L1243-L1245) correctly state, $\mathbf{B}$ satisfies the hypotheses of both Theorem 4.5.11 and Theorem 4.4.9 (with preconditioner $I$); the error is substituting a wider object to meet those hypotheses and then reading Theorem 4.4.9's conclusion as if it still spoke of the original matrix $\mathbf{A}$.
   - **Concrete fix:** Replace the opening clause at line 1230 with e.g. *"One is a proof step that replaces an object by a wider one to meet a theorem's hypotheses and overlooks that the conclusion changes accordingly: the proof of Theorem~4.5.12 of Neumaier..."*.

3. **Minor inconsistency between "Effect on the book: Small" and "none affects the later results"**
   - **Location:** Section 4.4 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L994)), compared with Section 1 ([lines 148–150](notes/textbook-corrections/schilly-textbook-corrections.tex#L148-L150)) and Section 6 ([lines 1240–1241](notes/textbook-corrections/schilly-textbook-corrections.tex#L1240-L1241)).
   - **Severity:** inconsistency / wording.
   - **What is wrong:** Line 994 opens with `Effect on the book. Small.`, yet the rest of the paragraph explains that case (24) holds as printed, Theorem 4.5.13 survives the $\mathbf{B}$-argument, and no other citation of Theorem 4.5.12 was found. Every other non-propagating item says `None`, `None found`, or `None beyond the theorem` (as in Section 3.3, line 613), and Section 6 asserts *"none affects the later results of its book"*.
   - **Concrete fix:** Change `Small.` on line 994 to `None found beyond the theorem.` (or `None on later results.`).

4. **Incomplete justification in the paper-only remark on Theorem 4.5.13 (and unspecified norm)**
   - **Location:** Section 4.4 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L995-L1000)).
   - **Severity:** wording (*exact statements of Theorems 4.4.11 and 4.5.13 are unverified without the book*).
   - **What is wrong:** The remark notes that Theorem 4.5.13 assumes $\lVert C\mathbf{A} - I \rVert \le \beta < 1/2$ and $0 \in (C\mathbf{A})^{\mathrm{G}}(C\mathbf{b})$, and explains that Theorem 4.4.11 applied to $\mathbf{B}$ survives because it involves only $\operatorname{rad}(C\mathbf{b})$ and $\lVert \mathbf{B} - I \rVert = \lVert C\mathbf{A} - I \rVert$. Two details are left implicit: (i) the hypothesis $0 \in (C\mathbf{A})^{\mathrm{G}}(C\mathbf{b})$ also passes in the right direction to $0 \in \mathbf{B}^{\mathrm{F}}(C\mathbf{b})$ via $(C\mathbf{A})^{\mathrm{G}}(C\mathbf{b}) \subseteq \mathbf{B}^{\mathrm{G}}(C\mathbf{b}) \subseteq \mathbf{B}^{\mathrm{F}}(C\mathbf{b})$, and (ii) $\lVert \cdot \rVert$ has no subscript (unlike $\lVert \cdot \rVert_\infty$ in (23)–(24)) without stating that it is an absolute/scaled max norm (where $|\mathbf{B} - I| = |C\mathbf{A} - I|$ entrywise implies equal norms).
   - **Concrete fix:** Add `and 0 \in (C\A)^\Gu(C\bb) \subseteq \B^\Fu(C\bb)` and briefly note `|\B - I| = |C\A - I|` (or specify the norm from Theorem 4.5.13).

5. **Overloaded `\Sigma_k` for summation in the quoted proof of Theorem 4.5.12**
   - **Location:** Section 4.4 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L911)).
   - **Severity:** wording / typography (*unverified* whether Neumaier's print uses capital $\Sigma$).
   - **What is wrong:** Line 911 writes `$\Sigma_k\,|C\A - I|_{ik} \le \beta$` using `\Sigma_k` (uppercase Greek letter $\Sigma$) instead of `\sum_k`, while the same subsection uses `\sum` everywhere else ([lines 886, 894, 966](notes/textbook-corrections/schilly-textbook-corrections.tex#L886)) and already overloads $\Sigma$ for both the solution set $\Sigma(\mathbf{A}, \mathbf{b})$ and the Schur complement $\Sigma(\mathbf{A})$.
   - **Concrete fix:** Replace `\Sigma_k\,` with `\sum_k` (standard LaTeX summation).

6. **Missing quantification of $\mathbf{b}$ in the quoted statement of Theorem 4.5.12**
   - **Location:** Section 4.4 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L891)).
   - **Severity:** wording (*unverified* without Neumaier 1990, p. 162).
   - **What is wrong:** The quoted opening sentence reads `Let $\A \in \IR^{n\times n}$ and $C \in \R^{n\times n}$.` without introducing $\mathbf{b} \in \mathbb{IR}^n$, even though $\mathbf{b}$ appears in (23).
   - **Concrete fix:** Check p. 162 of Neumaier (1990). If the book includes $\mathbf{b} \in \mathbb{IR}^n$ (or "for every $\mathbf{b} \in \mathbb{IR}^n$"), restore it; if Neumaier omitted it, the quote is faithful as is.

7. **Undefined notation and forward equation reference in Table 1**
   - **Location:** Section 1, Table 1 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L176-L177)).
   - **Severity:** wording.
   - **What is wrong:** The charitable-reading cell for Neumaier Thm. 4.5.12 reads `in addition $\midp(C\A)$ diagonal, e.g.\ $C = \check\A^{-1}$ as in (24): true`. On page 2, neither $\check{\mathbf{A}}$ nor `(24)` has been defined yet (both first appear in Section 4.4, lines 887 and 903), and the cell mixes $\operatorname{mid}(C\mathbf{A})$ with $\check{\mathbf{A}}^{-1}$ in the same phrase.
   - **Concrete fix:** Write `in addition $\midp(C\A)$ diagonal, e.g.\ $C = \midp(\A)^{-1}$: true` (or `as in its midpoint-inverse case`).

8. **Precision on what `verify/NonVacuity.lean` checks for the preconditioned counterexample**
   - **Location:** Section 4.4 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L955-L961)).
   - **Severity:** overclaim (minor) / wording.
   - **What is wrong:** Lines 955–961 state the explicit matrices $C = \check{\mathbf{A}}^{-1}$, $C\mathbf{A} = \begin{pmatrix}[3/4,5/4]&0\\ [-1/8,1/8]&1\end{pmatrix}$, and $C\mathbf{b} = (0,1)^\top$, and then say *"Both facts are checked in Lean in the library's file of examples (`verify/NonVacuity.lean`)"*. In [NonVacuity.lean](verify/NonVacuity.lean#L13153-L13248), Lean checks $\operatorname{rad}(\mathbf{A}^{\mathrm{F}}\mathbf{b})_i \le 0$, `counterexample_mid_inv` ($\check{\mathbf{A}}^{-1}$), condition (24) with $\beta = 1/4$, and $\operatorname{rad}((C\mathbf{A})^{\mathrm{G}}(C\mathbf{b}))_i \le 0$ (which implies thinness and hence equality to $\mathbf{A}^{\mathrm{H}}\mathbf{b} = (0,1)$); the explicit entries of $C\mathbf{A}$ and $C\mathbf{b}$ appear only in a docstring, not as Lean equalities.
   - **Concrete fix:** Reword slightly, e.g. *"Thinness of both $\A^\Fu\bb$ and $(C\A)^\Gu(C\bb)$ (together with $\check\A^{-1}$ and (24) for $\beta = 1/4$) is checked in Lean in `verify/NonVacuity.lean`, the first with the library's form of Theorem~4.4.9, the second with the corollary below."*

9. **Inconsistent boldface convention for interval vectors in Section 4.4 and Corollary 4.4.7**
   - **Location:** Section 4.4 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L879-L886)), ([line 940](notes/textbook-corrections/schilly-textbook-corrections.tex#L940)), and Section 5 ([line 1194](notes/textbook-corrections/schilly-textbook-corrections.tex#L1194)).
   - **Severity:** inconsistency / wording.
   - **What is wrong:** Line 879–880 announces *"and write interval vectors in bold"*, yet lines 883–886 write the interval vectors $a, a', b', x', z$ (and line 1194 writes $z^1$) in lightface while bolding $\mathbf{b}$, $\mathbf{x}$, and even the scalar component $\mathbf{b}_1$.
   - **Concrete fix:** Replace *"and write interval vectors in bold"* with *"and write $\bb, \xx$ in bold for interval vectors"* (matching the actual usage), or bold all interval vectors consistently.

10. **Section 5 lead-in wording vs. Corollary 4.4.7 being a misprint**
    - **Location:** Section 5 ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1161-L1162)) and ([lines 1195–1197](notes/textbook-corrections/schilly-textbook-corrections.tex#L1195-L1197)).
    - **Severity:** wording.
    - **What is wrong:** Line 1161 introduces Section 5 as *"Six further items are slips in proofs or imprecise formulations whose theorems, as intended, are true."* Corollary 4.4.7 is not merely an "imprecise formulation"—as line 1197 itself notes, it is a misprint (dropping $C$ in $\mathbf{A}$ and $\mathbf{A}^{\mathrm{F}}\mathbf{b}$) that renders both parts literally false.
    - **Concrete fix:** Change line 1161 to *"Six further items are slips in proofs, misprints, or imprecise formulations whose theorems, as intended, are true."*

11. **`\lean{...}` used for file paths in Appendix A**
    - **Location:** Appendix A ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1268-L1269)), compared with lines 23–24, 189, 960, and 1271.
    - **Severity:** wording / inconsistency (minor).
    - **What is wrong:** Line 189 states that `\lean{...}` marks Lean names in the namespace `ConvexAnalysis`, and lines 960 and 1271 format file paths with `\texttt{verify/NonVacuity.lean}` and `\texttt{verify/Axioms.lean}`, whereas lines 1268–1269 format the file paths with `\lean{ConvexAnalysis/IntervalGaussSeidel.lean}` and `\lean{verify/NonVacuity.lean}`.
    - **Concrete fix:** Use `\texttt{...}` (or `\path{...}` from `url`/`hyperref` if line breaking is desired) consistently for file paths.

---

### Verification Summary & Unverified Book Claims

- **Recomputed and confirmed (no errors):**
  - *Theorem 4.5.12 counterexample:* $\mathbf{A} = \begin{pmatrix}[2,3] & 1 \\ 1 & 2\end{pmatrix}$, $\mathbf{b} = (1, 2)^\top$, $C = I$: row ratios are $1/2$ in both rows ($\beta = 1/2 < 1$, strictly diagonally dominant H-matrix); $x_1 = 2 - 2x_2$ and $(2t - 1)(x_2 - 1) = 0$ for $t \in [2, 3]$ give $\Sigma(\mathbf{A}, \mathbf{b}) = \{(0, 1)\}$ and $\operatorname{rad}\mathbf{A}^{\mathrm{H}}\mathbf{b} = 0$. Interval Gauss elimination gives $\alpha^{-1} = [1/3, 1/2]$, $\Sigma(\mathbf{A}) = [3/2, 5/3]$, reduced rhs $[3/2, 5/3]$, $x_2 = [9/10, 10/9]$, $x_1 = [-1/9, 1/10]/[2,3] = [-1/18, 1/20]$, and $\lVert \operatorname{rad}\mathbf{A}^{\mathrm{G}}\mathbf{b}\rVert_\infty = \max(19/360, 19/180) = 19/180 > 0$.
  - *Proof gap and auxiliary computations:* $\mathbf{B} = \begin{pmatrix}[2,3] & [-1,1] \\ [-1,1] & 2\end{pmatrix}$ contains $\begin{pmatrix}2 & -1 \\ -1 & 2\end{pmatrix}$, which solves to $(4/3, 5/3) \in \Sigma(\mathbf{B}, \mathbf{b})$, so $\mathbf{B}^{\mathrm{H}}\mathbf{b}$ is fat. $\mathbf{A}^{\mathrm{F}}\mathbf{b} = (0, 1)$ is verified directly as the unique Jacobi fixed point. For $C = \check{\mathbf{A}}^{-1} = \begin{pmatrix}1/2 & -1/4 \\ -1/4 & 5/8\end{pmatrix}$, $|\check{\mathbf{A}}^{-1}|\operatorname{rad}(\mathbf{A}) = \begin{pmatrix}1/4 & 0 \\ 1/8 & 0\end{pmatrix}$ gives (24) with $\beta = 1/4$, $C\mathbf{A} = \begin{pmatrix}[3/4, 5/4] & 0 \\ [-1/8, 1/8] & 1\end{pmatrix}$, $C\mathbf{b} = (0, 1)^\top$, and $(C\mathbf{A})^{\mathrm{G}}(C\mathbf{b}) = (0, 1)$.
  - *Corrected theorem & corollary vs. Lean:* Theorem 4.3 (`rad_gaussInv_le_of_mid_eq_zero`), its corollary (`rad_gaussInv_le_of_inv_mid`), and `not_forall_rad_gaussInv_le` in [IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L1786-L1980) match the text, including the explanation of why `IsHMatrix` is kept separate in Lean (due to `x / 0 = 0`) and why `(24)` implies `(22)` with the same $\beta$ ($\frac{\beta - t}{1 - t} \le \beta$ for $0 \le t \le \beta < 1$).
  - *Corollary 4.4.7:* Both counterexamples—(i) $C = 0, \mathbf{A} = 1, \mathbf{b} = 1, \mathbf{x} = [-1, 0]$ giving $\mathbf{x} \subseteq \mathbf{x}$ and $\mathbf{A}^{\mathrm{F}}\mathbf{b} = 1 \not\subseteq \mathbf{x}$; (ii) thin $\mathbf{A} = \begin{pmatrix}1 & 2 \\ 2 & 1\end{pmatrix}$ (not an H-matrix), $C = \mathbf{A}^{-1} = \begin{pmatrix}-1/3 & 2/3 \\ 2/3 & -1/3\end{pmatrix}$, $\mathbf{b} = (1, 1)^\top$, $\mathbf{x} = [0, 1]^2$ giving $C\mathbf{b} = (1/3, 1/3)^\top \in \operatorname{int}(\mathbf{x})$—are correct and match `not_forall_fixedPointInv_le_of_krawczyk` and `not_forall_isHMatrix_of_krawczyk_lt` ([IntervalGaussSeidel.lean](ConvexAnalysis/IntervalGaussSeidel.lean#L1989-L2040)), including the exact equivalence $C\mathbf{b} + (I - C\mathbf{A})\mathbf{x} = C\mathbf{b} - (C\mathbf{A} - I)\mathbf{x}$. The intended statements with $C\mathbf{A}$ and $C\mathbf{b}$ are mathematically true and indeed not formalized in the repository.
  - *Repository consistency:* All `\lean{...}` declaration names exist in `ConvexAnalysis/`; commit `d8dec6f` (`d8dec6fee2ba8a007596dbeaef7a20440a6678e4`), commit `2b5509f`, Lean `v4.37.0-rc2`, Mathlib `07be4be`, and [references.bib](notes/textbook-corrections/references.bib#L450) all match the repository, and no Lean files changed between `d8dec6f` and `ca14abe`.

- **Unverified without Neumaier (1990):**
  - Verbatim quotations and page/equation numbers of Theorem 4.5.12 and its proof (pp. 162–163, including Findings 1, 5, and 6 above), Theorem 4.5.11 and the preceding quote (p. 161), Theorem 4.4.9 / (4.4.22) (p. 148), Theorem 4.5.13 and Theorem 4.4.11 (p. 163), Section 4.5 notes quote (p. 168), Corollary 4.4.7 and its proof (p. 147), and the claim about Theorem 5.5.1 (p. 204) and absence of other citations of Theorem 4.5.12 in the book.
  - Literature-search negative results for Theorem 4.5.12 (appropriately hedged in the note by *"Mayer's book on interval analysis (2017) was not consulted, so 'not found' means as far as we could find"*).
