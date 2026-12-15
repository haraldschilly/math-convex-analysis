# Part B: Nocedal–Wright items (3, 4, 5)

Book: J. Nocedal, S. J. Wright, *Numerical Optimization*, 2nd ed., Springer 2006 (NW). The exact wording of the
three theorems was checked against the text of the 2nd edition (Theorem 3.6 on p. 46, Theorem 6.1 on pp. 147–148,
Theorem 6.6 on p. 158 with proof to p. 160).

## Errata lists common to items 3–5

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

---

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

---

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

---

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
