# Referee report 2: commit 721f6bd (branch corrections-note)

Scope: the new subsection on Horst–Tuy (HT), Proposition XI.1, the new paragraph on the proof of HT
Theorem XI.1, the related changes in the abstract, introduction, discussion and appendices, and the
bib entry Sukharev1992. I read the whole note once. Sources checked: HT 3rd ed. pp. 605, 611–616
(text and page images); Sukharev 1992 (a local copy exists), pp. 169–173 and the definition of
one-step optimality on p. 34 (images for the formulas); Sukharev 1985 (the paper HT cite; local,
3 pages); Crossref for DOI 10.1007/978-94-011-2759-2; Lean at 2b5509f:
`ConvexAnalysis/LipschitzOptimization.lean` and `ConvexAnalysis/GlobalComplexity.lean`. I did not
run lake or lean, and I changed no files.

**Mathematical error: none found in the new material.** I redid by hand the counterexample, the
value Delta_2 = L(b-a)/2 at the second point, the reading of the Theorem XI.1 misprint, and checked
the Lean statements against the note's claims. All quotations from HT match the book, apart from the
elision in finding 3. One paraphrase of Sukharev is wrong (finding 1), and one quotation of Sukharev
is silently corrected (finding 2).

## Checks that passed (no action needed)

- **Quotations from HT.** p. 613 "Obviously, the second and the third evaluation points ...", p. 614
  "Now suppose that for k ≥ 3 ...", the definition of Φ_{k-1}(f) and φ*, (17), (18), Proposition
  XI.1 (p. 615), "the nearest evaluation points to the left and to the right of x^{P,k}", Theorem
  XI.1 (p. 605), the formula for f^1(x̄), and "whenever f(x*) > f(x^j) - L(x^j - x*)" all match
  the page images. Algorithm XI.3 is described correctly: x^1 = (a+b)/2, and x^{k+1} ∈ argmin F_k.
- **Counterexample.** F_2 = 1/2 - u on [0,1], with unique minimizer 1. Every φ ∈ Φ_2 equals
  1/2 - u on [0,1/2], and φ ≥ g := max{1/2 - u, v - |u - t|} ∈ Φ_2. On [1/2,t] the two cones of g
  cross at u = 1/2 + (s-v)/2 ∈ [1/2,t], with value (v-s)/2. On [t,1] both cones decrease, and
  g(1) = v + s - 1/2 because v ≥ -s. So Δ_3 = sup_v [min{0,v} - min{(v-s)/2, v+s-1/2}] =
  max{s/2, 1/2-s}. This gives 1/4 at s = 1/2 and 1/6 at s = 1/3, and 1/6 is the optimum over s. The
  witness max{1/2-u, u-1} has its minimum -1/4 at 3/4. A point t ≤ 1/2 gives 1/2.
- **Second point.** Δ_2 ≤ f(x^1) - (f(x^1) - L(b-a)/2), and the linear function with slope ±L
  pointing away from y attains this bound for every y. So Δ_2 = L(b-a)/2 for every choice of y.
- **Theorem XI.1 slip.** For x^j < x*, f(x^j) - L(x^j - x*) = f(x^j) + L(x* - x^j) ≥ f(x*) by the
  Lipschitz property, so the printed condition never holds. With x* - x^j, the condition fails
  exactly when f drops by L(x* - x^j). By the Lipschitz property f is then linear on [x^j, x*], and
  f^1 = f. A constant f with L > 0 makes the argument work. Correct.
- **Lean.** `not_oneStepOptimal_third_point` states exactly what the note says: f is 1-Lipschitz,
  0 minimizes F_1, 1 is the unique minimizer of F_2 on [0,1], and there are φ, t such that for all
  ψ, s the error at 5/6 plus 1/12 is at most the error at 1. `lipschitzInterpolants ... 1` is HT's
  Φ_2. `exists_error_le_of_isMinOn` matches the displayed theorem hypothesis by hypothesis,
  including y ∈ ℝ. `incumbent f x k` = min_{j≤k} f(x_j) = min_j φ(x_j) for φ ∈ Φ. φ is continuous,
  so sup_t(... - φ t) = ... - φ*, and the error does correspond to (17); the ∀∃ comparison gives
  Δ(p) ≤ Δ(y) for (18). Allowing y ∉ [a,b] only strengthens the hypothesis side and is harmless.
  `IsPiyavskiiRun.exists_error_le` assumes ∃ i ≤ k with x i = a, and the same for b, as the note
  says. `ZeroOrder.exists_lipschitzWith_lt_output` and `_find` match the note's description. The
  commit hash, Lean v4.37.0-rc2 and Mathlib 07be4be match 2b5509f. All `\lean{}` names exist at
  2b5509f. The last build log has no warnings.
- **Bib entry.** Crossref gives the author "Sukharev, Aleksei G.", the title, the year 1992, the
  DOI, the publisher "Springer Netherlands" and the place Dordrecht. Series B, vol. 21 and
  "Originally published by Kluwer Academic Publishers in 1992" are on the front matter (pp. iii–iv
  of the copy). The entry is correct; the comment explains why Kluwer is used.

## Findings

1. **Section 5.2, Literature: "with α_{i+1} the largest evaluated point (here 5/6)".**
   Severity: error (factual, in a paraphrase).
   Sukharev (p. 170) defines α_{j+1} = x_{ij} + (ȳ_i - y_{ij})/M. Here x_{ij} are the sorted
   evaluated points and ȳ_i is the record value. So α_{i+1} is where the cone from the rightmost
   evaluated point reaches the record. It is not that point itself. The end gap is therefore
   (α_{i+1}, 1], and it can be shorter than the gap after the last evaluated point. In the example
   the two coincide (α = 1/2), because the record is attained at the rightmost point. In addition,
   "(here 5/6)" stands right after "the largest evaluated point" and reads as if that point were
   5/6.
   Fix: "... for example 1 - (1 - α_{i+1})/3 at the end 1, where α_{i+1} = x_{(i)} + (ȳ_i -
   y_{(i)})/M is the point at which the cone from the largest evaluated point x_{(i)} reaches the
   record ȳ_i (here α_{i+1} = 1/2, and the rule gives 5/6)."

2. **Section 5.2, Literature: the quotation of Sukharev p. 173, "the algorithm $x_1 = 0$, ...".**
   Severity: presentation (quotation altered).
   The book prints "x_i = 0, x_{i+1} = arg max_{x∈K} φ_{2i}(x), i ≥ 1, (4.11)". I checked this at
   300 dpi; it is evidently a misprint for x_1. The note corrects it inside the quotation marks
   without saying so.
   Fix: write "$x_{[1]} = 0$" or "$x_1 = 0$ [printed $x_i$]", or end the quotation before the
   formula and paraphrase (4.11).

3. **Section 5.2, Statement as printed: "Then $\Phi_{k-1}(f)$ denotes ... the first k-1 evaluation
   points".** Severity: unfair / presentation. This bears on the classification.
   Between the p. 614 assumption and (17) the book has (15), (16), "We show that Piyavskii's
   algorithm is one-step optimal in the sense explained below", and a new paragraph that restarts
   the setting: "Let f(x^1), f(x^2), ..., f(x^{k-1}) be the values of f ∈ Φ_L[a,b] at the first k-1
   evaluation points of a saw-tooth cover algorithm for solving problem (UL) (or problem UL_ε)."
   The note's "Then" elides this restart. The restart matters in two ways:
   (a) it shifts the index, since the p. 614 assumption is about the first k points and the
   proposition about k-1 points, so the assumption carries over only as "k-1 ≥ 3";
   (b) it restates the setting in general form without the assumption, which supports the natural
   reading more than the note admits.
   On the other side, the textual link that supports the charitable reading is in the proof, and the
   note does not quote it: "(cf. (15), (16), where a_{k-1}, b_{k-1} correspond to y^j, y^{j+1})".
   Fix: quote the restart sentence, say that the p. 614 assumption reads "k-1 ≥ 3" in the indexing
   of the proposition, and quote the "cf. (15), (16)" link as the evidence for the charitable
   reading.

4. **Abstract ("omits a standing assumption of the paragraph before it"), Introduction ("an
   assumption stated a few lines before it"), Section 5 intro ("an assumption stated in the
   paragraph before it"), Section 5.2 ("stands a few lines above the proposition"), Discussion ("the
   assumption of the paragraph before it").** Severity: inconsistency (factual about the source).
   The paragraph directly before Proposition XI.1 is the one that defines (17) and (18) (finding 3).
   The assumption opens p. 614 and the proposition opens p. 615, about a page apart with two
   displays and two paragraphs in between. The p. 614 sentence also describes the state of
   Piyavskii's algorithm for k ≥ 3 points (it follows from the "Obviously" sentence). It is not set
   up as a hypothesis of the one-step analysis.
   Fix: say everywhere "an assumption made on the preceding page (p. 614), for k ≥ 3 points, in the
   description of the algorithm", or "the setting of p. 614". Avoid "the paragraph before it" and
   "a few lines".

5. **Section 5 intro and Abstract: "The two statements of this section are false as printed" /
   "two statements that are false as printed but correct in their context: Theorem 17.3 ..., whose
   hypothesis is ambiguous".** Severity: inconsistency.
   Section 5.1 says that both readings of NW 17.3 are defensible and counts it "as an ambiguity, not
   as an error". The Introduction says it is a statement "where both readings are defensible". An
   ambiguous statement is not "false as printed"; it is false only under Reading B.
   Fix: "two statements that are true only when read with their context: Theorem 17.3 of NW, whose
   hypothesis is ambiguous (false under one reading), and Proposition XI.1 of HT, which ...".

6. **Classification of Proposition XI.1 (Section 5 intro, Calibration paragraph, title "Nine").**
   Severity: inconsistency (of the criterion), not unfair to HT.
   The Calibration paragraph counts as errors the items whose "charitable reading is true but needs
   a hypothesis that the statement does not contain and that the reader has to take from
   elsewhere". Its examples include "from the introductory sentence" (Neumaier) and "from the proof"
   (HT I.1). Proposition XI.1 fits this description too: the hypothesis comes from the previous page
   and from the proof, and the proposition fails at a step of the book's own algorithm, which is
   about the proposition's own subject. Yet it is not counted. The note is, if anything, more
   lenient to HT here than to Neumaier, so the issue is not fairness to HT but an unstated
   criterion. Either choice is defensible.
   Fix: either (a) state the criterion in the Section 5 intro, for example "here the missing
   hypothesis is stated as an assumption in the running text before the statement and is invoked by
   the proof (cf. (15), (16)); in the nine items it has to be inferred from a proof, a source, an
   implementation section or a motivating sentence", and check that Neumaier's case falls on the
   other side; or (b) count Proposition XI.1 as a tenth item. The author should decide.

7. **Appendix A, What must be trusted: "The error $\min\{m,\varphi(p)\} - \varphi(t)$, over
   $t\in[a,b]$, is $\Delta_k(\varphi)$ of (17)".** Severity: inconsistency (indices).
   The same bullet says that `sawtooth f L x k` is F_{k+1} and that `lipschitzInterpolants ... k` is
   Φ_{k+1}(f). With Lean's k, the next point p = x_{k+1} is HT's x^{k+2}, so the error is
   Δ_{k+2}(φ). Also, "over t" should be "its supremum over t".
   Fix: "the supremum over t ∈ [a,b] of min{m, φ(p)} - φ(t) is Δ_{k+2}(φ) of (17), with φ*
   unfolded (with Lean's k; HT's points x^1, ..., x^{k+1} and next point x^{k+2})". Or drop the
   index: "is Δ(φ) of (17) for the next point p".

8. **Section 5.2, Literature: "[Chapter~4, Section~4.2]{Sukharev1992}".** Severity: presentation.
   In Sukharev's book, Chapter 4, Section 2 is "Optimal nonadaptive search for a functional class
   determined by a quasi-metric" (p. 157). The material cited is Subsection 4.2 of Section 4
   ("Specific computational algorithms"), pp. 172–173. "Section 4.2" can be misread as the
   second section.
   Fix: "[Sukharev, Chapter 4, Subsection 4.2, pp. 172–173]". The same applies to the module
   docstring and the docstring of `not_oneStepOptimal_third_point`.

9. **Section 5.2, Counterexample: the run reaches x^3 only if the stopping test fails.** Severity:
   presentation.
   Algorithm XI.3 stops when f_ε - F_ε ≤ ε. After two points, f_ε - F_ε = 0 - (-1/2) = 1/2, so
   the third step is executed for ε < 1/2. Also, x^2 = 0 is one of two tied choices.
   Fix: add "(for ε < 1/2, so that the stopping test of Algorithm XI.3 fails; the choice x^2 = 1 is
   symmetric)".

10. **Section 5.2, Readings: "along Algorithm XI.3 this covers the fourth and later points".**
    Severity: presentation (minor).
    This relies on HT's p. 613 "Obviously ...", which holds only up to ties. If f(a) = f(x^1) -
    L(b-a)/2, then F_2 is minimal both at b and at the interior peak of [a, x^1]. A run that takes
    the interior peak leaves b unevaluated, and a later step can be at the unevaluated end b. The
    Lean `IsPiyavskiiRun.exists_error_le` correctly assumes "a and b evaluated" rather than
    "k ≥ 3".
    Fix: "the fourth and later points (when the third point is b, as on p. 613)".

11. **Section 5.2, Literature: what Sukharev (1985) is.** Severity: presentation (optional).
    HT's "Sukharev (1985)" is "The equality of errors in classes of passive and sequential
    algorithms", USSR Comput. Math. Math. Phys. 25 (1985) 193–195 (HT's bibliography; a local copy
    exists). It is about passive versus sequential algorithms; a text search of the local copy finds
    no "one-step". The note jumps from HT's citation to the 1992 book. A reader may think they are
    the same work.
    Fix: one clause, for example "(a paper on passive and sequential algorithms; the one-step optimal
    rule for Lipschitz functions is in his book \cite{Sukharev1992}, a translation of the Russian
    edition of 1989)". Consider also checking Hansen, Jaumard and Lu, Math. Program. 55 (1992)
    (Part I, survey and properties), which may discuss one-step optimality; HT cite it on p. 612's
    list. Shubert's variant, which starts at both endpoints, may also deserve mention if it can be
    verified.

12. **Section 6, Theorem XI.1 paragraph: "The theorem holds: on $[0,1]^n$ ...".** Severity:
    presentation (minor).
    HT state the theorem for [a,b]. The Lean result is for [0,1]^n, and the step to [a,b] is an
    affine change of variables that is not formalized (the module docstring says so; the note does
    not). For `_find`, the Lean hypothesis is that the stopping rule stops on every function.
    Fix: add "(for [a,b] by an affine change of variables, not formalized)" and "a stopping rule
    that stops on every function".

13. **Section 5.2 (optional): the proof is also incomplete under the charitable reading.**
    Severity: presentation (optional).
    In the case x^k ∈ [a_{k-1}, b_{k-1}], HT's proof only asserts that "the optimal error reduction
    is obtained by setting x^k = x^{P,k}". This is the substance of the proposition, and Lean's
    `exists_error_le_of_isMinOn` supplies it, with the adversary being the cover with one more cone
    at y. The proof also writes Φ_k(f) for Φ_{k-1}(f) in its first line, a trivial misprint. One
    sentence would show what the Lean proof adds.

14. **Discussion: "each book handles its own applications correctly", directly after the sentence
    on Proposition XI.1, "which excludes the third step of the book's own algorithm".** Severity:
    presentation (minor).
    The two sentences read as a contradiction.
    Fix: "each book's later results are unaffected" or similar.

## Library docstrings (not part of the note, noticed in passing)

15. In the module docstring of `LipschitzOptimization.lean`, the One-step optimality bullet says
    that Sukharev's rule "agrees with Piyavskii's rule only from the third step on". Sukharev says
    that the one-step optimal algorithm coincides from the third step on with the polygonal method
    started at x_1 = 0, not with Piyavskii's method started at the midpoint. In the example, the two
    rules differ at the third point. Severity: error in a docstring paraphrase. Fix: "agrees, from
    the third step on, with the polygonal method started at an end (Piyavskii's rule with x_1 = 0)".
    The note itself states this correctly.

## Old parts, in passing

16. The abstract says "Five slips in proofs". Section 6 says "slips in proofs or imprecise
    formulations", and the NW Theorem 19.1 item is an imprecise statement, not a proof slip. This
    was already so before the commit ("four slips"). Optional fix: "Five slips in proofs or
    formulations".

Counts and cross-references: "nine" items (abstract, introduction, Section 5 intro, table caption,
discussion) is consistent. "Five further items" in Section 6 equals 1 (Nesterov) + 1 (HT XI.1) + 3,
which is correct. `\ref{sec:context}`, `sec:nw173` and `sec:htxi1` resolve, and the last build log
has no undefined references. Appendix A's "On paper only" list correctly adds the exact values
1/4 and 1/6 and the remark on the second point; Lean proves only the gap ≥ 1/12.
