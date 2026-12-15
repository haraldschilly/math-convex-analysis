# Part C: Nocedal–Wright, Chapters 17–19 (items 6, 7, 12)

Book: J. Nocedal, S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006 (NW).

## Errata lists checked (all three items)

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

---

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

---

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

---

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
