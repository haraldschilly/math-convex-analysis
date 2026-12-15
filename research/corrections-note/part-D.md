# Part D: Horst–Tuy I.1, Nesterov 1.3.4, Nesterov after 2.2.2, Beck 8.31

Conventions: "verified" means that I saw the exact text, either on a public web page or PDF, or in the
book text the library uses to check citations. The book wordings quoted below (Horst–Tuy, Rockafellar,
Nesterov 2018, Beck) come from that text, extracted with pdftotext; formulas are reconstructed from the
OCR and, where marked, checked against a rendering of the page. "Inferred" marks conclusions I did not
see stated.

## Item 8: Horst–Tuy, Theorem I.1 (concave minimum at an extreme point)

### Searched
- Web: "Horst Tuy Global Optimization Theorem I.1 concave compact convex extreme point"; the exact phrase
  "global minimum of f over D is attained at an extreme point of D"; Horst–Tuy 1990 first edition and
  "Theorem 1.1"; Horst–Pardalos–Thoai "Introduction to Global Optimization" concave minimization extreme
  point; Tuy "Convex Analysis and Global Optimization" lower semicontinuous concave minimum extreme point;
  Bauer maximum principle and Aliprantis–Border Theorem 7.69; "convex function compact convex set does not
  attain its maximum"; "concave function closed disk no minimum discontinuous on boundary"; site-restricted
  searches on math.stackexchange.com and mathoverflow.net (no matching threads came back).
- Errata: I found no errata list for Horst–Tuy, and no publisher (Springer) correction notice.
- Google Books search inside the 1990 edition (id HyyaAAAAIAAJ) was blocked by a captcha, and the Google
  Books API refused with a quota error. So no earlier-edition wording could be checked.
- Read: the book text of HT 3rd ed. (Section I.2.1); Rockafellar, *Convex Analysis* (1970), Section 32
  (pages 343–346, checked against page images); Wikipedia "Bauer maximum principle"; K. C. Border,
  Caltech Ec 181 notes, Topic 19; I. Ball, arXiv:2305.04893; J. Kwon, note on convex lsc functions on compact
  domains; Bertsekas, *Convex Optimization Theory* summary; arXiv:2103.06797; arXiv:1011.4401.

### Found
- **The book (verified, HT 3rd ed. 1996, p. 11).** Problem (2) of Section I.2.1 is stated as "minimize f(x)
  s.t. x ∈ D (2) where D ⊂ ℝⁿ is nonempty, closed and convex, and where f: A → ℝ is concave on a suitable set
  A ⊂ ℝⁿ containing D." So A = D is allowed. Then: "Theorem I.1. Let f: D → ℝ be concave and let D ⊂ ℝⁿ be
  nonempty, compact and convex. Then the global minimum of f over D is attained at an extreme point of D."
  Proof: "The global minimum of f over the compact set D exists by the well-known Theorem of Weierstraß since
  a concave function defined on ℝⁿ is continuous everywhere." So the proof uses concavity on all of ℝⁿ,
  which the statement does not assume. In Chapter IV (Definition IV.11, Theorems IV.4, IV.5, IV.9) the same
  book does assume lower semicontinuity explicitly, for convex envelopes on compact convex sets.
- **Errata:** none found for HT (searched). Earlier editions (1990, 1993): wording not visible publicly
  (Google Books blocked). Not determined.
- **Rockafellar 1970 already has an explicit counterexample of this kind (verified, pp. 345–346).** After
  Corollary 32.3.2 (a convex f on a nonempty closed bounded convex C ⊂ ri(dom f) attains its supremum at an
  extreme point), Rockafellar writes: "The condition C ⊂ ri (dom f) in Corollary 32.3.2 cannot be weakened to
  C ⊂ dom f, even when f is closed, without a risk that the supremum of f relative to C might not be attained
  or might not be finite. This is illustrated by the following pair of examples." His first example is
  f(ξ₁, ξ₂) = ξ₁²/ξ₂ − ξ₂ for ξ₂ > 0, f(0, 0) = 0, +∞ otherwise (a closed proper convex function) on
  C = {(ξ₁, ξ₂) | ξ₁⁴ ≤ ξ₂ ≤ 1}: "Clearly f(ξ₁, ξ₂) < 1 throughout C. ... Thus 1 is the supremum of f relative
  to C, and this supremum is not attained." So −f restricted to C is a real-valued concave function on a
  compact convex subset of ℝ², even upper semicontinuous, with no minimum: a counterexample to HT
  Theorem I.1 as literally stated, published 26 years before the 3rd edition. It also shows that upper
  semicontinuity is not enough and that lower semicontinuity is the right hypothesis. Corollary 32.3.1 is
  stated with the attainment hypothesis: "if the supremum of f relative to C is attained at all, it is
  attained at some extreme point of C."
- **Correct standard forms (verified).**
  - Border, Ec 181 notes, Topic 19 (https://healy.econ.ohio-state.edu/kcb/Ec181/Lecture19.pdf):
    "19.1.5 Bauer Maximum Principle If C is a compact convex subset of a locally convex Hausdorff space,
    then every upper semicontinuous convex function on C has a maximizer that is an extreme point." For
    concave minimization this means lower semicontinuity.
  - Ball, "Bauer's Maximum Principle for Quasiconvex Functions", arXiv:2305.04893: "Let f:K→[−∞,∞) be upper
    semicontinuous and convex"; it cites Aliprantis–Border (2006, p. 298) for the standard proof. Secondary
    sources cite Aliprantis–Border Theorem 7.69 for usc convex functions; I did not see the book's own text.
  - Wikipedia, "Bauer maximum principle" (https://en.wikipedia.org/wiki/Bauer_maximum_principle): stated for
    "convex and continuous" functions, with the minimum principle for concave continuous functions. It makes
    no remark on semicontinuity.
  - Bertsekas, *Convex Optimization Theory* summary (http://www.athenasc.com/convexdualitycondenced.pdf),
    Proposition 2.4.1: "Let C be a closed convex subset of ℜn that has at least one extreme point. A concave
    function f : C ↦ ℜ that attains a minimum over C attains the minimum at some extreme point of C." (The
    attainment hypothesis is explicit.)
- **An explicit remark with exactly the library's construction (verified).** J. Kwon, "On the supremum of
  convex lower semicontinuous functions on compact domains", note dated July 31, 2025
  (https://joon-kwon.github.io/articles/convex-lsc-on-compact.pdf), p. 2: "dropping lower semicontinuity, a
  function with value 0 in the interior of a Euclidean ball and arbitrary finite values on the boundary is
  convex, and therefore can either be unbounded or bounded with no maximum attained on its domain." Negated,
  this is the library's disk counterexample (0 inside, −θ/2π on the boundary). Kwon's main result
  (convex lsc functions with compact domain, bounded, with no maximum) answers in the negative a question
  that Rockafellar's 1970 example already settles; Kwon cites only Gale–Klee–Rockafellar 1968, not
  Rockafellar Section 32. Neither Kwon nor Rockafellar mentions Horst–Tuy.
- **Literature repeating the unconditional statement (verified).**
  - Mori, Nitanda, Takeda, "BODAME: Bilevel Optimization for Defense Against Model Extraction",
    arXiv:2103.06797v1, appendix: "We use the following Lemma (see e.g. Theorem 1.1, (Horst and Tuy, 1996))
    ... Lemma 1 (Concave function minimization on a nonempty compact convex set). Let S ⊂ ℝᴹ be nonempty,
    compact and convex. Let L : S → ℝ be concave. Then the global minimum of L on S is attained at an extreme
    point of S." They apply it to a continuous concave quadratic, so their result is unaffected.
  - Pal, "Combinatorial Geometry of Graph Partitioning – I", arXiv:1011.4401v1: "Fact 1. For every concave
    programming problem there is an extreme point of the convex feasible set C which globally minimizes the
    optimization problem." (No compactness or semicontinuity; even looser.)
- **Original sources:** Bauer 1958 (Arch. Math. 9) is cited everywhere for the usc-convex/lsc-concave form;
  I did not see Bauer's text, so it is inferred from secondary sources that the semicontinuity hypothesis is
  in the original. HT's proof itself presupposes f concave on ℝⁿ, so the slip is in the statement of HT
  only.

### Verdict
**Known** in substance. The missing hypothesis is standard (Bauer's principle is stated with
semicontinuity). Rockafellar (1970, §32, pp. 345–346) gives an explicit closed-convex example that shows the
unconditional statement false, even for usc concave functions. Kwon (2025) states the library's
"0 inside, arbitrary on the boundary" construction. No source found that names HT Theorem I.1 as wrong, and
there is no erratum. The error is in HT's statement only (its proof assumes f concave on ℝⁿ), and at least
one later paper copies the unconditional form from HT.

### Novelty claim
**Unsafe** as a claim of a new counterexample; **careful wording needed** otherwise. Say: "As printed,
HT Theorem I.1 omits a semicontinuity hypothesis (its proof assumes f concave on ℝⁿ); the classical examples
(Rockafellar 1970, §32) show it fails, even for usc f; lower semicontinuity suffices (Bauer 1958)." Cite
Rockafellar's example, and Kwon (2025) for the disk construction. Present it as a precise statement of a known
caveat, not as a discovery.

## Item 9: Nesterov 2018, Theorem 1.3.4 (barrier function method)

### Searched
- Web: Nesterov "Lectures on Convex Optimization" 2018 errata; Nesterov 2004 "Introductory Lectures"
  errata; the exact phrase "Let the barrier F(x) be bounded below on"; "Introductory Lectures on Convex
  Optimization" 2004 Theorem 1.3.4 barrier; Nesterov barrier theorem counterexample isolated feasible point
  Slater; "barrier method fails isolated feasible point closure of the strictly feasible set"; Fiacco–McCormick
  barrier convergence "closure of R0" / "robust set" / Theorem 8; ReasBook Nesterov barrier.
- Errata: Crossref API (`filter=updates:` and `updated-by`) for the 2018 book DOI 10.1007/978-3-319-91578-4,
  its chapters _1 and _2, and the 2004 book DOI 10.1007/978-1-4419-8853-9 with chapters _1 and _2. There are
  no correction records, and the 2018 book's `has-part` lists only chapters _1 to _7, with no "Correction to"
  chapter. The Springer book pages themselves could not be fetched (login redirect, HTTP 303), so I could not
  inspect them for an erratum PDF. No author errata page was found.
- Read: Nesterov 2018 book text, Section 1.3.3; Nesterov's 1998 lecture notes "Introductory Lectures on
  Convex Programming, Volume I: Basic course" (July 2, 1998; the circulated draft of the 2004 book), via a
  public copy at https://hengshuaiyao.github.io/papers/nesterov03.pdf; Forsgren–Gill–Wright, SIAM Review 44
  (2002), author copy (the KTH URL https://people.kth.se/~andersf/doc/sirev41494.pdf now returns an HTML page;
  I read the Wayback Machine copy of that author PDF); ReasBook source at tag v4.30.0 on GitHub.
- Not accessible: Fiacco–McCormick 1968 / SIAM 1990 reprint (paywalled); Wright, Acta Numerica 1992
  (paywalled); the 2004 Kluwer/Springer book text.

### Found
- **The book (verified, Nesterov 2018, pp. 56–57).** The Slater condition: "∃x̄ ∈ ℝⁿ : fj(x̄) < 0, j = 1...m.
  (1.3.11)". "Let F0 = Q ∩ int F ... Barrier Function Method 0. Choose x0 ∈ F0 ...". "Theorem 1.3.4 Let the
  barrier F(·) be bounded below on F0. Then lim_{k→∞} Ψ*_k = f*." The proof: "For arbitrary x̄ ∈ F0 we have
  lim sup Ψ*_k ≤ lim [f0(x̄) + (1/t_k) F(x̄)] = f0(x̄). Therefore lim sup Ψ*_k ≤ f*." The second step needs
  inf_{F0} f0 ≤ f*, which the hypotheses do not give.
- **Earlier version (verified, 1998 lecture notes, pp. 48–49).** There it is "Theorem 1.3.2 Let the problem
  (1.3.4) satisfy Assumption 1.3.2. Then lim Ψ*_k = f*", where "Assumption 1.3.2 The barrier F(x) is below
  bounded: F(x) ≥ F* for all x ∈ Q", Q is the feasible set (no basic set), x0 ∈ int Q, and the proof reads
  "Let x̄ ∈ int Q. Then lim Ψ*_k ≤ lim [f0(x̄) + (1/t_k)F(x̄)] = f0(x̄). Therefore lim Ψ*_k ≤ f*." The same gap
  is present, so it predates the 2018 edition. The 2004 book's numbering and wording were not checked (no
  public copy). It is inferred that the 2004 text lies between the two.
- **Errata:** none found (Crossref has no correction records; the Springer pages could not be inspected).
- **The classical barrier literature has the missing hypothesis, with an isolated-point example (verified).**
  Forsgren, Gill, Wright, "Interior methods for nonlinear optimization", SIAM Rev. 44 (2002) 525–597,
  Section 3.3, p. 548: "A new, not so mild requirement is a prescribed relationship between N* and the
  strictly feasible region: that at least one of the points in N* must lie in the closure of strict(F) ...
  This assumption is needed because barrier methods can be viewed as finding the infimum of f subject to
  c(x) > 0, so that a sequence of barrier minimizers, each of which lies in strict(F), cannot converge to a
  feasible point in a neighborhood that contains no other feasible points. For example, consider minimizing
  f(x) = (x + 1)² subject to c1(x) = x(x − 1) ≥ 0 and c2(x) = x ≥ 0. ... the feasible region F for both
  constraints consists of the origin and points satisfying x ≥ 1. The smallest value of f in F is f* = 1,
  which occurs only at x* = 0 ... But since strict(F) is the open interval (1, ∞), the origin does not lie in
  the closure of strict(F)". Their Theorem 3.10 assumes "(b) at least one point in N* is in the closure of
  strict(F)". They write: "The proof of this theorem follows those of [33, Theorems 8 and 10] and [110,
  Theorem 7]", where [33] is Fiacco–McCormick 1968/1990 and [110] is M. H. Wright, Acta Numerica 1992. They
  also note that "the proofs in [33] are not completely correct because the logarithmic interior function can
  be negative" (a different issue). The FGW example is essentially the library's counterexample: an isolated
  feasible global minimizer outside cl(strict F). Inferred, not verified: Fiacco–McCormick's Theorems 8/10
  and Wright's Theorem 7 contain the closure condition (b). FGW say they follow these proofs and present (b)
  as part of the classical theory, but I could not read either source.
- **ReasBook (verified, optpku/ReasBook tag v4.30.0,
  `ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_10_23.lean`).**
  The docstring reads: "Theorem 1.10.23: if the barrier `F` is bounded below on `𝓕₀ = Q ∩ interior 𝓕`, then
  the global optimal values `Ψₖ*` of the auxiliary objectives `x ↦ f₀(x) + (1 / tₖ) F(x)` converge to the
  optimal value `f*` of `f₀` on `𝓕₀`." The formal statement is
  `Tendsto method.auxiliaryOptimalValue atTop (nhds (primalProblem).optimalValue)` with
  `primalProblem := SetConstrainedMinimizationProblem.unconstrained objective` and
  `objective : ↥(Q ∩ interior 𝓕) → ℝ`, i.e. the optimal value over F0. This is the corrected form, adopted
  silently: the file does not remark that it differs from the book. (The ReasBook README says the formalization
  follows the 2018 edition despite the 2004 directory name.)
- **The second slip** (Slater point x̄ ∈ ℝⁿ rather than in Q, so F0 may be empty while the method starts at
  x0 ∈ F0): no source found discussing it.

### Verdict
**Partly known.** The phenomenon and the needed hypothesis are classical. FGW 2002 state that barrier
minimizers cannot approach an isolated feasible minimizer outside cl(strict F), with an example of the same
kind, and they assume the closure condition in their convergence theorem (following Fiacco–McCormick and
Wright 1992). The hypothesis is missing in Nesterov's statement in both the 1998 notes and the 2018 book.
No erratum or source names Nesterov's theorem as false. ReasBook formalizes the corrected statement without
comment.

### Novelty claim
**Careful wording needed.** Do not claim that the counterexample idea is new: cite FGW 2002, §3.3, and its
isolated-point example, and say the closure condition goes back to the classical SUMT theory. Safe to say:
"Nesterov's Theorem 1.3.4 omits the condition that the feasible set lie in the closure of F0 (the condition is
standard in the barrier literature); with it, or with the limit replaced by inf_{F0} f0, the theorem holds."
The Slater-point remark (x̄ ∈ ℝⁿ, not in Q) seems unremarked, but it is minor.

## Item 11: Nesterov 2018, display after Theorem 2.2.2 (a gap)

### Searched
- Web: Nesterov 2018 errata; Nesterov 2004 errata; Nesterov 2004 "Theorem 2.2.2" "γ0 = L" "4/(k+2)²";
  Nesterov 2018 Lemma 2.2.4 hyperbolic bound "10μR²"; "estimating sequences" Theorem 2.2.2 "3L+μ" "23/3".
- Errata: Crossref (no correction records for the 2018 book or its Chapter 2,
  10.1007/978-3-319-91578-4_2, nor for the 2004 book's Chapter 2); the Springer pages could not be fetched.
- Read: the 2018 book text, p. 91 (checked against a page image); the 1998 lecture notes, Section 2.2.

### Found
- **The book (verified, Nesterov 2018, p. 91, in the proof of Theorem 2.2.2).** "For our scheme, we have
  f(x_k) − f* ≤^{(2.2.13)} (10μR²/3) [e^{(k+1) q_f^{1/2}} − 1]^{−1}. Therefore, we guarantee that for
  k > √Q_f ln(1 + 10μR²/(3ε)) our problem will be solved." This is followed by (2.2.17), √Q_f (ln(μR²/(2ε)) +
  ln(23/3)). Theorem 2.2.2 itself takes γ0 = 3L + μ, and (2.2.13) is the sinh⁻² bound.
- **Earlier version (verified, 1998 lecture notes, Section 2.2.1).** There Theorem 2.2.2 is different: "Let us
  take in (2.2.6) γ0 = L. Then this scheme generates a sequence {x_k} such that f(x_k) − f* ≤
  L min{(1 − √(μ/L))^k, 4/(k+2)²} ‖x0 − x*‖²", and the optimality argument uses
  "f(x_k) − f* ≤ LR²(1 − √(μ/L))^k". No hyperbolic bound, no display with e^{(k+1)√q} − 1. So the slip arrived
  with the new γ0 = 3L + μ analysis of the 2018 edition (Lemma 2.2.4 in hyperbolic form). Inferred, not
  verified: the 2004 book follows the 1998 notes here.
- **Errata / later literature:** nothing found. No lecture notes reproducing the display turned up.

### Verdict
**Not known.** No erratum, and no discussion found. The display is new in the 2018 edition (the 1998 draft
has a different Theorem 2.2.2), so the slip is in the 2018 book only.

### Novelty claim
**Safe**, as a minor slip in an intermediate display whose conclusions ((2.2.17) and the iteration
guarantee) remain true. Wording should stress that no result of the book is affected. Caveat: the 2004 text
was not seen directly.

## Item 13: Beck 2017, Theorem 8.31 at k = 0 (a gap)

### Searched
- Web: Beck "First-Order Methods in Optimization" errata; Beck homepage Tel Aviv University errata PDF;
  Beck errata "Theorem 8.31" / "Section 8.3"; Beck "Theorem 8.31" projected subgradient weights k = 0.
- Errata: Beck's homepage, i.e. the Google Sites page linked from his Tel Aviv University profile
  (https://en-exact-sciences.tau.ac.il/profile/becka → https://sites.google.com/site/amirbeck314), including
  its Books page (https://sites.google.com/site/amirbeck314/books). The Books page lists for this book only
  the SIAM book website, sample Chapters 6 and 10 and six tables of formulas, with **no errata link**, and the
  home page and navigation have no errata link either. https://www.tau.ac.il/~becka/ returns HTTP 403. The
  SIAM book page (https://epubs.siam.org/doi/book/10.1137/1.9781611974997) returns HTTP 403, so it could not
  be checked. Crossref has no correction records for the book DOI or for Chapter 8 (10.1137/1.9781611974997.ch8).
  The errata PDF mentioned in the task brief was **not found**. I cannot exclude that one exists elsewhere,
  but none is linked from the author's pages that I could read.
- Read: the book text, Section 8.2.5 (pp. 219–221) and Section 8.3.3; Lacoste-Julien, Schmidt, Bach,
  arXiv:1212.2002v2.

### Found
- **The book (verified, Beck 2017, pp. 219–221).** "Theorem 8.31 ... stepsize t_k = 2/(σ(k+1)). (a) ... Then
  for any k ≥ 0, f^k_best − f_opt ≤ 2L_f²/(σ(k+1)) (8.44) ... (b) Define the sequence of averages
  x^(k) = Σ_{n=0}^k α^k_n x^n, where α^k_n ≡ 2n/(k(k+1)). Then for all k ≥ 0, f(x^(k)) − f_opt ≤
  2L_f²/(σ(k+1)) (8.46)". The proof of (a) sums n(f(x^n) − f_opt) over n = 0..k, giving (8.49) with right side
  L_f² k/σ, and then uses "the known identity Σ_{n=0}^k n = k(k+1)/2" to divide. At k = 0 that sum is 0. The
  proof of (b) divides (8.49) by k(k+1)/2. Footnote 43: "The analysis of the stochastic and deterministic
  projected subgradient method in the strongly convex case is based on the work of Lacoste-Julien, Schmidt,
  and Bach [77]."
- **The same k = 0 issue is inherited (verified):** Remark 8.32 (the recursion x^(k+1) = k/(k+2) x^(k) +
  2/(k+2) x^{k+1}, which ignores x^(0)); Theorem 8.33 ("for any nonnegative integer k satisfying
  k ≥ 2L_f²/(σε) − 1 ... f(x^(k)) − f_opt ≤ ε", which includes k = 0 when ε ≥ 2L_f²/σ); and Theorem 8.37 (the
  stochastic version, with the same weights α^k_n = 2n/(k(k+1)) and part (a) "for any k ≥ 0").
- **The original (verified, arXiv:1212.2002v2).** Steps are indexed from t = 1: "w_t = Π_K(w_{t−1} − γ_t
  g_t)" with "γ_t = 2/(µ(t+1))", and the inequalities are multiplied by t and summed "from t = 1 to t = T". The
  average is "w̄_T = 2/((T+1)(T+2)) Σ_{t=0}^T (t+1) w_t" ("a weight of t + 1 for each iterate w_t", abstract).
  Every weight is positive and the normalisation is never 0/0. Beck's reindexing (step 2/(σ(n+1)) at x^n,
  weight n) gives x^0 the weight 0 and makes k = 0 degenerate. So the gap is in the book only.
- **Later literature:** nothing found that remarks on it.

### Verdict
**Not known.** No errata on the author's pages. The source paper (Lacoste-Julien–Schmidt–Bach) indexes
from 1 with positive weights, so there is no 0/0 there; the degenerate k = 0 case is an artefact of the book's
reindexing.

### Novelty claim
**Safe but trivial.** Present it as a boundary-case gap: (8.46) and (8.47) are undefined at k = 0, and the
proof of (8.44) divides by 0 there, although (8.44) itself holds at k = 0 by the strong subgradient
inequality. Mention that Theorems 8.33 and 8.37 and Remark 8.32 inherit it. State that it was checked against
the author's homepage only, since the SIAM page could not be read.
