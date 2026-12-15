# Referee report: draft note "Ten textbook statements … false as stated" (branch corrections-note, b9caf6c)

Reviewer: independent Claude agent (Opus 5.5), 2026-12-05. Read only; no Lean or lake run.

## How I checked

- **Counterexamples.** I redid every hand computation in the note: BC 5.33, BC 6.19, NW 3.6 (identity,
  bound |p| ≤ 3x, both strong Wolfe inequalities), NW 6.1 (a)–(c) (all matrices), NW 6.6 (a)–(c)
  (Wolfe inequalities, the secant recursion with r³ + r² = 1), NW 17.3, NW 18.2 (KKT system, φ₁ along
  the step, the δ-family), HT disk, Nesterov (feasible set, Slater value, F ≥ 0, limit 0), Neumaier
  (thin 2×2 matrix and the proof of the corrected lemma), and the Nesterov 2.2.2 display (I re-derived
  the form E/(E−1)² from (2.2.13)).
- **Lean.** Every Lean name in the note and in Table 2 exists at b9caf6c. ConvexAnalysis has no diff
  between 0459962 and b9caf6c, so the commit in Appendix A is right. I read the signatures of all
  corrected statements and of the main counterexamples: QuasiFejer, GeneralizedInteriors,
  NewtonLineSearch, QuasiNewtonUpdates, QuasiNewtonSuperlinear, PenaltyMethods, SQP, BarrierMethods,
  ConcaveMinimization, IntervalGaussElimination and EstimateSequences. Signatures were not read for the
  Gaps section, except `not_sub_le_ten_mul_div_of_quadratic`.
- **Quotations.** I checked them against pdftotext of the local PDFs (BC 2017, NW 2006, HT 1996,
  Nesterov 2018, Neumaier 1990) and, where the OCR was poor, against page images: Rockafellar
  pp. 345–346 and Neumaier p. 157.

## Verdict on mathematics

**I found no error in any counterexample, corrected statement, or Lean citation.** Every counterexample
is correct by hand. Every corrected theorem states the hypotheses of its Lean declaration accurately,
and I found no omitted hypothesis and no wrong name.

**I found one mathematical misstatement in a literature paragraph** (item 1 below): the Rockafellar
example is misquoted. There are also two internal inconsistencies (items 2, 3) and one miscited source
(item 9).

## Findings

1. **§3.1 Literature (HT), lines 763–766. Severity: error (misquotation).** The note says Rockafellar's
   "first example" is f = ξ₁²/ξ₂ − ξ₂ on C = {ξ₁⁴ ≤ ξ₂ ≤ 1}. The page image of [R, p. 345] shows that
   the first example uses C = {ξ₁² ≤ ξ₂ ≤ 1}. There f < 1, the supremum 1 is not attained, and −f is
   bounded below by −1 with no minimum. The set {ξ₁⁴ ≤ ξ₂ ≤ 1} is Rockafellar's *second* example D
   (p. 346). On D, f equals ξ₁⁻² − ξ₂ along the boundary and is unbounded above. The conclusion drawn
   (a real-valued concave, upper semicontinuous function on a compact convex set with no minimum) holds
   for both sets, so the argument survives, but the description is wrong.
   *Fix:* replace ξ₁⁴ by ξ₁². Optionally add: "his second example, on {ξ₁⁴ ≤ ξ₂ ≤ 1}, makes −f
   unbounded below". The same error is in search.md (Item 8, "Found", Rockafellar bullet), so correct
   it there too. FINDINGS.md:139 gives no formula and is unaffected.

2. **§1 Calibration, lines 135–136. Severity: error (internal inconsistency).** "None of the errors
   propagates to a later result of its book" contradicts §2.3 "Effect on the book" ("The proof of
   Theorem 6.6 invokes Theorem 3.6") and the description of Theorem 6.6, whose proof uses Theorem 3.6
   at c₁ ≤ 1/2.
   *Fix:* "None of the errors propagates beyond the items listed here (the proof of NW Theorem 6.6
   invokes Theorem 3.6), as far as we checked; …".

3. **Title, abstract (lines 61–62, 75–76), §1 lines 104–105. Severity: overclaim.** The note claims
   that ten statements are "false as printed", but its own analysis says otherwise for two of them:
   - NW Theorem 6.1 is *vacuous* as printed (natural reading), which makes it formally true. It is
     false only under the charitable reading.
   - NW Theorem 17.3 is called an ambiguity whose Reading A is true. search.md's coordinator check
     calls it "weak for a corrections note".

   The remark after NW Theorem 18.2 is a parenthetical aside, not a stated result. A book author would
   object at once to the count "ten false statements".
   *Fix (recommended):* move NW 17.3 to §5, renamed "Gaps and ambiguities", and say "nine". Or keep ten
   but retitle, for example "Ten textbook statements … that fail as stated" or "… need correction",
   and in the abstract write "eight are false as printed, one is vacuous as printed and false under
   its only satisfiable reading, and one is ambiguous".

4. **§2.1 (BC 5.33) Literature, lines 260–263. Severity: unfair (omission).** Arakcheev–Bauschke is
   cited without saying that Bauschke is an author of [BC]. The link "Example 3.19 with Corollary 7.7
   gives a counterexample" is our inference (search.md marks it "Inferred"). Readers, and the BC
   authors, should see both facts.
   *Fix:* "Arakcheev and Bauschke (the latter an author of [BC]) … together give, by our inference, a
   counterexample …".

5. **§2.1 Readings and Effect on the book, lines 204–205 and 268–270. Severity: presentation /
   fairness.** There is stronger evidence that the order of quantifiers in (5.41) is deliberate. In the
   proof of BC Proposition 5.34(i), the squared estimate (5.46) has the error δλₙ‖eₙ‖ with
   δ = 2β + Σλₙ‖eₙ‖ and β = supₙ‖xₙ − x‖, so the error depends on the fixed point x. Only the
   unsquared estimate (5.43) has an error λₙ‖eₙ‖ independent of x. "Effect on the book" refers to
   "the error λₙ‖eₙ‖ in the proof" without saying which estimate.
   *Fix:* in Readings add "BC's own application needs this: the error in (5.46) depends on x through
   β". In "Effect on the book" write: "the unsquared estimate (5.43) has the uniform error λₙ‖eₙ‖
   (Combettes' Type I), so (iii) holds there (`inexactKrasnoselskiiMann_tendsto_infDist`)".

6. **§2.2 (BC 6.19(iv)), counterexample. Severity: what a book author would object to.** The
   counterexample needs a discontinuous linear functional (a Hamel basis, hence the axiom of choice),
   and an author may call it pathological. The note should pre-empt this. The point is also sharp,
   which strengthens the item. If span D is closed but span(D − D) is not, then span(D − D) is a dense
   hyperplane of the closed subspace span D = span(D − D) + ℝd, that is, the kernel of a discontinuous
   linear functional on span D. So *every* counterexample to (iv) is of this kind, and (iv) holds in
   any setting where all linear functionals on closed subspaces are continuous.
   *Fix:* add two sentences after the proof saying that every counterexample has this form, so the
   failure of (iv) is exactly the existence of a discontinuous functional, which no explicit
   construction provides.

7. **§3.1 (HT) Effect on the book, lines 774–775, and Readings. Severity: unfair / inaccurate.** The
   claim "the book's applications concern functions concave on an open set containing D" is not quite
   right. HT explicitly treat objectives "defined only on D" that "cannot be finitely extended to ℝⁿ"
   (Chapter VI, around p. 265: "(iii) D is a polytope, while f(x) is finite only on D"). In those cases
   D is a polytope, and there Theorem I.1 holds *as printed* by the book's own proof: every x ∈ D is a
   convex combination of the finitely many vertices, so f(x) ≥ minᵢ f(vᵢ). More generally, the
   printed proof is correct whenever f restricted to ext D attains its infimum. Only attainment fails.
   *Fix:* in Readings or "Where the proof fails" add: "As printed, the theorem holds for polytopes D
   (finitely many extreme points), the main setting of the book; the counterexample needs infinitely
   many extreme points." Correct "Effect on the book" accordingly.

8. **§2.4 (NW 6.6) Literature, lines 586–588. Severity: overclaim (probable).** "The concrete
   counterexamples (a)–(c) appear not to be published." (a) is a trivial run (steps 1/2 on x²).
   (c) is the secant method at a triple root of 4x³. As far as I know, the linear convergence of the
   secant method at a root of multiplicity m, with ratio the positive root of r^m + r^(m−1) = 1
   (r³ + r² = 1 for m = 3), is classical. A candidate source, which I did not verify, is P. Díez,
   "A note on the convergence of the secant method for simple and multiple roots", Appl. Math. Lett.
   16 (2003) 1211–1215.
   *Fix:* say "(c) is an instance of the classical linear convergence of the secant method at
   multiple roots", after checking a source, and limit "not published" to "not stated as
   counterexamples to Theorem 6.6".

9. **§2.3 (NW 6.1) Literature, lines 499–501. Severity: error (miscitation).** Khalfan–Byrd–Schnabel
   1993 is cited for "the count n+1 is the classical one". Their "(n+1)-step q-superlinear
   convergence" is an asymptotic rate notion for SR1 with a line search on general functions, not
   finite termination on quadratics. search.md has only their abstract.
   *Fix:* drop KBS here and cite Fiacco–McCormick through Andrei's quotation (search.md, Item 4: "in at
   most n + 1 steps") together with Leyffer. Or say explicitly that KBS concerns a different notion.

10. **§2.3 (NW 6.1), counterexample (c), lines 470–478. Severity: presentation.** The text does not
    say that run (c) violates even the charitable hypothesis: at k = 1 the denominator is 0 while
    ∇f₂ = x₁ ≠ 0. So (c) refutes nothing in the theorem. It shows why the skip variant needs
    nonsingular H_k (the second corrected theorem).
    *Fix:* add "Run (c) does not satisfy the charitable hypothesis (the denominator vanishes at k = 1
    while ∇f₂ ≠ 0); it shows that the skip convention needs the injectivity assumption of the second
    theorem below."

11. **§2.5 (NW 17.3) Readings. Severity: fairness (add evidence for Reading A).** The next theorem,
    NW's Theorem 17.4, says "it satisfies the KKT conditions (12.34)", so when NW mean only the KKT
    system they cite (12.34). This supports Reading A, as does Theorem 17.5's explicit LICQ.
    *Fix:* mention it. It strengthens the case that this item is an ambiguity, not an error (see 3).

12. **§2.5 Literature, lines 647–650, and §6 line 976. Severity: overclaim / care.** The text says Liu
    and Dai "state the converse direction". That phrase is confusing: their Proposition 6 is the
    *same* implication as NW 17.3; "conversely" refers to their own preceding statement. The note also
    read only the arXiv v1 (bib note), not the journal version (JORSC 2025). Calling a published
    paper's proposition false requires saying which version was read.
    *Fix:* "state the same implication (Proposition 6 of the arXiv version; the journal version was
    not checked) without a constraint qualification".

13. **§2.6 (NW 18.2) Readings. Severity: fairness.** There is a natural charitable reading that is
    *true* and simple: under a positive definite reduced Hessian, p_k (≠ 0) is a descent direction for
    φ₁ for all μ large enough, the threshold depending on the iterate. If c_k ≠ 0 this is immediate.
    If c_k = 0, p_k lies in the null space and `inner_sub_mul_sum_abs_neg_of_kktMatrix_of_eq_zero`
    applies. So the remark fails only in its threshold ‖λ_{k+1}‖∞. NW themselves add that increasing μ
    to satisfy (18.32) "may select inappropriate values of µ", which supports reading the remark as
    loose.
    *Fix:* state this reading and say that the falsity concerns only the threshold.

14. **§1 Calibration, lines 131–134. Severity: presentation (count unclear).** "For seven items the
    charitable reading needs a hypothesis …". Nine items remain after excluding 17.3. For NW 6.1 even
    the charitable reading is false. For BC 5.33 the charitable reading contradicts the definition
    rather than "taking a hypothesis from elsewhere". The reader cannot reconstruct "seven".
    *Fix:* list the items, or add a column to Table 1 with "charitable reading true? yes/no".

15. **§6 Discussion, line 975. Severity: presentation (count).** "four of the statements are repeated
    in lecture notes or papers". By the note and search.md there are five: NW 3.6 (UW-Madison 2023),
    NW 6.1 (NTNU slides, Ye–Lin–Zhang–Chang), NW 6.6 (NTNU), NW 17.3 (Liu–Dai, NTNU, Diehl) and HT I.1
    (Mori–Nitanda–Takeda, Pal). Ye et al.'s Corollary 2 may also be a research-paper instance for
    NW 6.1; search.md says "to be checked before use".
    *Fix:* recount, and name them.

16. **Abstract, line 88, and §5 heading/intro, lines 909–912. Severity: presentation.** "Four gaps in
    proofs that are not false statements" is not accurate. Nesterov's display after Theorem 2.2.2 *is*
    a false inequality (false at k = 0, as §5 says), and NW 19.1 "read for all iterates" is called
    false.
    *Fix:* "four slips in proofs or imprecise formulations whose theorems, as intended, are true".

17. **§3.3 (Neumaier) footnote, lines 854–856. Severity: presentation (can be strengthened).** I read
    p. 157 of the scan as an image (pdf page 173). The wording of Lemma 4.5.6 and of the proof of (ii)
    matches the quotation exactly, including the underline in "⟨A⟩ = A̲". Also, the counterexample is
    a *thin* matrix with ⟨A⟩ = A = A̲, so it refutes (ii) under any reading of the hypothesis.
    *Fix:* "checked against the page image (p. 157)", and add the robustness remark.

18. **§3.1 (HT) Corrected statement / Literature, lines 757 and 760. Severity: minor overclaim.**
    "Bauer's principle is stated with semicontinuity [Bauer1958]". search.md did not read Bauer's
    paper; it relies on secondary sources (Border, Ball citing Aliprantis–Border Thm 7.69).
    *Fix:* cite a source that was read (Aliprantis–Border via Ball/Border), or write "as it is usually
    stated".

19. **§2.1, line 246–247. Severity: minor (sharpen).** The on-paper claim is correct. I checked it:
    ⟨xₙ, v⟩ converges for v ∈ span(C − C), and the orthogonal component of xₙ has convergent distance
    to the constant Qx (x ∈ C), so d_C(xₙ)² = d_{PC}(Pxₙ)² + ‖Qxₙ − c‖² converges. It holds whenever
    span(C − C) is finite-dimensional, not only in finite dimension.
    *Fix (optional):* "whenever span(C − C) is finite-dimensional".

20. **§5 (Gaps). Severity: cut.** The NW Theorem 11.3(i) slip is already entry 44 of the official
    errata. It has no place in a corrections note; cut it, or keep at most one line saying it is
    known. Beck 8.31 at k = 0 is a 0/0 boundary case ("safe but trivial" in search.md); cut it or
    reduce it to one sentence. NW 19.1 ends with "not settled here" and needs a singular primal–dual
    system that NW themselves discuss as a degenerate case. Either shorten it to three lines or move it
    to the library's FINDINGS only.

21. **Appendix A, Table 2. Severity: cut.** It repeats the Lean names already given in each item
    (about 1 page). Keep only the file per item, or drop the table and keep the paragraph "What must be
    trusted", which is valuable.

22. **Length. Severity: presentation.** The PDF has 20 pages, the upper end of the target. Items 20
    and 21 save about 1.5 pages. Further, the abstract (lines 73–90) repeats §1's "What we claim" and
    "Calibration" nearly verbatim; shorten it to about 8 lines (list of items, kinds of errors, what is
    checked, AI disclosure). The "Shape of the items" paragraph can go, since the items show it.

23. **§1 lines 106–111. Severity: presentation.** "They were found in three ways" lists seven items;
    6.1, 17.3 and 18.2 are not placed.
    *Fix:* add them, or drop the classification here; §6 repeats it anyway.

24. **Author line. Severity: presentation (venue).** "Claude (Opus 5.5) … Anthropic" as an author is
    accepted on aiXiv but not by arXiv or most journals. This is the author's decision; it matters
    only if the note goes elsewhere. The AI disclosure in Appendix B is clear and adequate.

## Items checked and found correct (no action)

- BC 5.33: counterexample (sum of errors ≤ 4; d_C equals 0 or 1; sup_z ε_k(z) ≥ 2); Theorem 2.1 matches
  `tendsto_infDist_of_norm_sub_sq_le` (normed group, C may be empty); the literature statements match
  search.md.
- BC 6.19: the quote matches the book; counterexample (span D = H, D − D = ker φ dense and proper);
  Theorem 2.2 matches `Convex.zero_mem_strongRelativeInterior_sub_self_iff` (real vector space with a
  topology, D nonempty and convex); the corollary matches `zero_mem_strongRelativeInterior_image_sub_image`.
- NW 3.6: the quote matches pp. 46–47; f(x+p) − f(x) − ½f′p = −p³(x + p/4); |p| ≤ 3x on (0, 1/2]; with
  α = x/(2|p|) both strong Wolfe conditions hold (−x²/8 ≤ x⁴/64; x² ≤ 1/4) for c₁ = 1/2, c₂ = 5/8; the
  corrected theorem matches `eventually_armijoCondition_one` (complete H, gradient near x*, derivative A at
  x*, coercive A, 0 ≤ c₁ < 1/2).
- NW 6.1: the quote matches pp. 147–148; vacuity argument; (b) x₁ = 1/2, denominator 1/8, H₁ = 1,
  x₂ = 0; (c) all entries, denominator −18/125, H₁ singular, H₁x₁ = 0; both corrected theorems match
  their Lean signatures (including "for k ≤ n" in the first and injectivity of H₀…Hₙ in the second).
- NW 6.6: the quote matches; (a) both Wolfe pairs; (b) (y − x)(y − (2c₁ − 1)x) ≤ 0; (c) the secant
  recursion, r⁴ ≤ r, r³ ≈ 0.43 ≤ 0.9, L = 12 suffices for Lipschitz at 0; the corrected theorem matches
  `bfgs_isLittleO_sub` (finite-dimensional E, square-summable errors, unit step eventually taken when
  it is a Wolfe step).
- NW 17.3: the quote matches the book ("of Theorem 12.1"); the counterexample and the calmness remark
  (value −|u|^{2/3}) are correct; the corrected theorem matches `IsLocalMinOn.isLocalMin_l1Penalty`
  (complete H, non-strict local min, LICQ, strict differentiability, inactive constraints continuous).
- NW 18.2: the quote matches p. 542; p = (−1, 0), λ = 0, φ₁ = t(1 − t); at (δ, 0) the derivative is
  2δ² − μδ; the Proposition and the theorem match `not_forall_l1Penalty_lt_of_reducedHessian` and
  `exists_inner_sub_mul_sum_abs_neg`.
- HT I.1: the quote matches p. 11; the disk counterexample is correct; the theorem matches
  `ConcaveOn.exists_mem_extremePoints_isMinOn` (f concave and lsc on K only).
- Nesterov 1.3.4: the quote matches pp. 56–57 (f* is the optimal value of (1.3.5); Definition 1.3.2 of a
  barrier is satisfied by −log(−f₁)); feasible set [−1, 0] ∪ {1}; f₁(−1/2) = −9/16; F > 0 on (−1, 0);
  Ψ* → 0; the second half of Nesterov's proof only needs inf_{F₀} f₀ ≥ f*, which holds, so the failing
  step is the one the note names; the theorems match `tendsto_iInf_add_div` and
  `tendsto_iInf_add_div_of_subset_closure`.
- Neumaier 4.5.6(ii): the quote matches the page image; the counterexample and the proof of
  Theorem 3.3 are correct (endpoint computation off and on the diagonal); the theorem matches
  `IntervalArith.comparison_schur_eq_iff` ((n+1)×(n+1), 0 ∉ A₀₀).
- Nesterov 2.2.2 display: (2.2.13) gives 2(4+q)μR²E/(3(E − 1)²); the k = 0 inequality holds numerically
  (0.317 LR² < 0.5 LR²).
- Literature status: consistent with search.md for all ten items, apart from the points raised in 4, 8, 9,
  12 and 18. "Not found" claims are hedged appropriately (BC 6.19 "may be the authors' own addition (an
  inference)", Neumaier "as far as we could find").
