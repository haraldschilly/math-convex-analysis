# Literature search, part A (items 1, 2, 10)

Conventions. "Verified" means the exact text was seen in a fetched public document, or in the book text as
checked for the library. "Inferred" marks conclusions drawn from that text. Downloads went to fresh scratch
directories; only text was extracted. Google Books (both the API and the web search inside) and the Internet Archive
"search inside" for the lending copy of BC 2011 were not reachable (quota exhausted, captcha, HTTP 403). So none of
the earlier-edition wording below comes from Google Books snippets.

---

## Item 1: Bauschke–Combettes (2nd ed. 2017), Theorem 5.33 (iii): `d_C(x_n)` of a quasi-Fejér sequence converges

The book's wording (2nd ed., checked against the book text):

> Definition 5.32. Let C be a nonempty subset of H and let (x_n) be a sequence in H. Then (x_n) is quasi-Fejér
> monotone with respect to C if (∀x ∈ C)(∃(ε_n) ∈ ℓ¹₊(N))(∀n ∈ N) ‖x_{n+1} − x‖² ≤ ‖x_n − x‖² + ε_n. (5.41)
>
> Theorem 5.33 ... Then the following hold: (i) For every x ∈ C, (‖x_n − x‖) converges. (ii) (x_n) is bounded.
> (iii) (d_C(x_n)) converges. (iv) ...
>
> Proof. ... (iii): Taking the infimum in (5.41) over x ∈ C yields (∀n ∈ N) d²_C(x_{n+1}) ≤ d²_C(x_n) + ε_n. Hence,
> the claim follows from Lemma 5.31.

### Searched
- Errata. The Springer "Correction to" chapter of the 2nd ed. (https://doi.org/10.1007/978-3-319-48311-5_31, read
  through WebFetch after the Springer cookie redirect; curl was stopped by a JavaScript challenge). Bauschke's home
  page https://cmps-people.ok.ubc.ca/bauschke/ and its research.html and links.html (people.ok.ubc.ca timed out).
  Combettes' old page https://pcombet.math.ncsu.edu/ (now only a pointer) and his new page
  https://plcombettes.github.io/ (all links listed). Searched for "Bauschke Combettes errata", "Correction to: Convex
  Analysis and Monotone Operator Theory", and an Obsidian page of Bauschke (HTTP 404).
- 1st edition (2011). The ETH table of contents PDF
  (https://toc.library.ethz.ch/objects/pdf/e01_978-1-4419-9466-0_01.pdf). The authors' own sample PDF "livre1.pdf"
  (cover, front matter, table of contents, the whole of Chapter 5, index; 200 KB). It was formerly at
  https://pcombet.math.ncsu.edu/livre1.pdf and was fetched from the Wayback copy of that author URL
  (20220307233652).
- The original source. P. L. Combettes, "Quasi-Fejérian analysis of some optimization algorithms", in *Inherently
  Parallel Algorithms in Feasibility and Optimization and their Applications*, Elsevier, 2001, from the author's page
  https://plcombettes.github.io/ipa.pdf. Also Combettes, "Fejér monotonicity in convex optimization" (Encyclopedia of
  Optimization), https://plcombettes.github.io/eoo.pdf.
- Later work by Combettes. Combettes–Vũ, "Variable metric quasi-Fejér monotonicity" (arXiv:1206.5705, Nonlinear
  Anal. 2013). Combettes–Pesquet, "Stochastic quasi-Fejér block-coordinate fixed point iterations with random
  sweeping" (arXiv:1404.7536, SIAM J. Optim. 2015).
- Later literature. Queries: "Theorem 5.33(iii)" with Bauschke Combettes quasi-Fejér; quasi-Fejér distance not
  convergent counterexample; "type III" distance; MathOverflow/MSE. Read: Behling–Bello-Cruz–Iusem–Ribeiro–Santos,
  "Fejér* monotonicity in optimization algorithms" (arXiv:2410.08331v3); Arakcheev–Bauschke, "Fejér and Fejér*
  monotonicity: new results and limiting examples" (arXiv:2512.17039v1, Dec 2025); Arakcheev–Bauschke, "On Opial's
  Lemma" (arXiv:2503.22004v2); Pischke, arXiv:2312.01852; Franci–Grammatico survey, arXiv:2111.11374.
- Ermol'ev's original papers (Kibernetika 1969; Ermol'ev–Tuniev) are not public and were not read.

### Found
- **Springer correction (2nd ed., dated 14 January 2020).** It lists corrections in "Chapters 1, 2, 3, 6–13, 17, 18,
  20, 23, 24, 26, 29, 30 and back matter" (search snippet). The full list, as rendered by WebFetch (a summary with
  short verbatim fragments, not a raw copy), has **no entry for Chapter 5**. Its only Chapter 6 entry is the line
  after Eq. (6.3) ("= " replaced by "≤"). So Definition 5.32 and Theorem 5.33 are not corrected.
- **Author pages.** Neither has an errata list. Bauschke's page only says "The second edition of the book Convex
  Analysis and Monotone Operator Theory in Hilbert Spaces, written jointly with Patrick L. Combettes, Springer, has
  appeared in 2017." Combettes' page links only to the Springer book page.
- **1st edition: the topic does not exist there (verified).** The 1st-ed. table of contents lists Chapter 5 as
  "5.1 Fejer Monotone Sequences 75; 5.2 Krasnosel'skii-Mann Iteration 78; 5.3 Iterating Compositions of Averaged
  Operators 82; Exercises 85". The authors' sample PDF contains the whole of Chapter 5 and the index. Neither has
  any quasi-Fejér notion: the index entry is "Fejér monotone, 75, 83, 86, 160, ...", with no "quasi-Fejér".
  **Definition 5.32 and Theorem 5.33 are new in the 2nd edition** (Section 5.4).
- **The original source is correct (verified, Combettes 2001, Definition 1.1).** It distinguishes three types:
  - "Quasi-Fejér of Type I if (∃(ε_n) ∈ ℓ₊ ∩ ℓ¹)(∀x ∈ S)(∀n ∈ N) ‖x_{n+1} − x‖ ≤ ‖x_n − x‖ + ε_n"
  - "Type II if (∃(ε_n) ∈ ℓ₊ ∩ ℓ¹)(∀x ∈ S)(∀n ∈ N) ‖x_{n+1} − x‖² ≤ ‖x_n − x‖² + ε_n"
  - "Type III if (∀x ∈ S)(∃(ε_n) ∈ ℓ₊ ∩ ℓ¹)(∀n ∈ N) ‖x_{n+1} − x‖² ≤ ‖x_n − x‖² + ε_n"

  BC's Definition 5.32 is exactly Type III. The convergence of the distance is claimed **only for Types I and II**:
  - Proposition 3.5 (Type I): "(i) (∀n ∈ N) d_S(x_{n+1}) ≤ d_S(x_n) + ε_n. (ii) (d_S(x_n)) converges." Its proof:
    "(i): Take the infimum over x ∈ S in (2)."
  - Proposition 3.6 (Type II): "(i) (∀n ∈ N) d_S(x_{n+1})² ≤ d_S(x_n)² + ε_n. (ii) (d_S(x_n)) converges."
  - Proposition 3.3 (Type III) lists only boundedness, Type III relative to conv S, convergence of ‖x_n − x‖ for
    x in the closed convex hull, and convergence of ⟨x_n | x − x′⟩. **No distance claim.**
  - Theorem 3.11 adds its distance criterion (iv) only "If S is closed and (x_n) is quasi-Fejér of Type I or II
    relative to S".

  So BC 5.33 (iii) carries a Type I/II result over to Type III. BC's proof is Combettes' Type I proof "take the
  infimum", which needs one ε for all x.
- **Combettes' later papers keep the distinction (verified).**
  - Combettes–Vũ, Definition 3.1, separates φ-quasi-Fejér monotonicity "(∃(η_n))(∀z ∈ C)(∃(ε_n)) ..." (3.1) from
    "stationarily φ-quasi-Fejér monotone ... (∃(ε_n))(∃(η_n))(∀z ∈ C)(∀n)" (3.2). The infimum argument for
    d_C (Proposition 3.4, proof steps (3.8)–(3.10)) assumes "(x_n) ... such that (3.2) is satisfied", i.e. the
    stationary (uniform-error) form.
  - Combettes–Pesquet, Proposition 2.3, allows errors ϑ_n(z), χ_n(z), η_n(z) that depend on z. It claims only a.s.
    boundedness, convergence of ‖x_n − z‖, and weak and strong convergence criteria. No distance claim.
- **Related later literature.**
  - Arakcheev–Bauschke, "Fejér and Fejér* monotonicity" (arXiv:2512.17039, Dec 2025; Bauschke is a BC author). Its
    Example 3.19 ("shadows and distance may fail to converge for Fejér*") works in ℓ² with x_n = e_1 + e_{n/2}
    (n even), e_0 + e_1 (n odd) and M = span(e_{n+1}) (finitely supported vectors orthogonal to e_0). It states
    "(i) ... (x_n) is Fejér* with respect to M" and "(iii) ... the scalar sequence (d_Y(x_n)) = (1, 1, 1, 1, 0, 1,
    0, ...) is not convergent", where Y = {e_0}^⊥ is the closure of M. Its Corollary 7.7 (after Behling et al.
    [arXiv:2410.08331, Theorem 4.2]) says: "Let (x_n) be a Fejér* monotone sequence with respect to a nonempty
    subset M of X. Then (x_n) is quasi-Fejér of Type III with respect to M."
    - Inferred: since d_M = d_Y, these two results together give a sequence that is quasi-Fejér in BC's sense with
      respect to a nonempty convex, **non-closed** set M, with d_M(x_n) not convergent. That is a counterexample to
      BC 5.33 (iii) for convex C.
    - The paper does not make this connection. It cites BC for Proposition 5.4(iii), (iv), 5.7, 5.9 and Theorems
      5.5, 5.11, 5.12, never Theorem 5.33. Section 7 states Combettes' three types correctly.
    - Remark 7.2 says "every property established in [Combettes 2001] for quasi-Fejér Type III sequences is also
      valid for Opial sequences". This is consistent with Combettes 2001 not claiming distance convergence for Type
      III.
  - Arakcheev–Bauschke, "On Opial's Lemma", Example 3.13. An Opial sequence with respect to the closed subspace
    Y = {e_0}^⊥ with "(d_Y(x_n)) = (1, 0, 1, 0, ...) ... not convergent". Inferred: this sequence is not Type III
    with respect to Y (the positive increments are 2y_k, not summable for every y ∈ ℓ²). So it is not itself a
    counterexample to BC 5.33 (iii).
  - No paper, thesis, MathOverflow or MSE post was found that cites "Theorem 5.33(iii)" or points out the error. No
    counterexample with a **closed** convex C (the library's x_k = (−1)^k e_k with the closed convex hull of
    {0} ∪ {e_j}) was found.

### Verdict
**Partly known.** The original source, Combettes 2001, is correct: it proves distance convergence only for uniform
(Type I/II) errors. Combettes–Vũ 2013 explicitly needs "stationary" errors for this argument. The error arises only
in the 2nd edition of BC, which defines quasi-Fejér as Type III. A counterexample for convex, non-closed C follows
implicitly from Arakcheev–Bauschke 2025, Example 3.19 with Corollary 7.7. No erratum exists, and no published text
names BC Theorem 5.33 (iii) as false.

### Novelty claim
**Careful wording needed.**
- Safe: "We found no erratum or published remark that BC Theorem 5.33 (iii) is false. The statement is new in the
  2nd edition. Combettes' original paper states the distance property only for quasi-Fejér sequences of Types I and
  II."
- Safe as far as found: the closed convex counterexample.
- Unsafe: calling the phenomenon itself new. Arakcheev–Bauschke (arXiv:2512.17039) Example 3.19 plus Corollary 7.7
  already give a Type III sequence with non-convergent distance to a convex set. The note should cite this, Combettes
  2001 (Propositions 3.3, 3.5, 3.6) and Combettes–Vũ (the "stationarily" variant).

---

## Item 2: Bauschke–Combettes (2nd ed.), Proposition 6.19 (iv): `D = L(C)` and `span D` closed imply `0 ∈ sri(D − L(C))`

The book's wording (2nd ed., checked against the book text):

> Proposition 6.19. Let C be a convex subset of H, let K be a real Hilbert space, let L ∈ B(H, K), and let D be a
> convex subset of K. Suppose that one of the following holds: ... (iv) D = L(C) and span D is closed. ... Then
> 0 ∈ sri(D − L(C)).
>
> Proof. ... (iv): Since D − L(C) = D − D = −(D − D) = −(D − L(C)), Proposition 6.4(ii) yields
> cone(D − L(C)) = cone(D − D) = span(D − D) = span D = [closure of span D] = [closure of span(D − D)] =
> [closure of span(D − L(C))].

The step `span(D − D) = span D` fails unless 0 ∈ aff D.

### Searched
- Errata: the same pages as in item 1 (Springer correction chapter, both author pages). Queries: "Bauschke Combettes
  Proposition 6.19 error OR erratum OR mistake OR typo strong relative interior", "Proposition 6.19(iv)" Bauschke
  Combettes, "D = L(C) and span D is closed", MathOverflow/MSE on BC and sri.
- 1st edition: the ETH table of contents; the authors' sample PDF (index); Becker–Combettes, "An algorithm for
  splitting parallel sums of linearly composed monotone operators" (https://plcombettes.github.io/jnca2.pdf, J.
  Nonlinear Convex Anal. 2014), which cites the 1st ed. Google Books and the archive.org search inside could not be
  used (see the top of this file).
- Sources on sri and qualification conditions: Boţ–Csetnek–Wanka (arXiv:0906.0453, 2009), "Regularity conditions via
  generalized interiority notions in convex optimization"; Long–Mordukhovich–Nam (arXiv:2307.15869, 2023),
  "Generalized relative interiors and generalized convexity in infinite dimensions"; search on Zălinescu's intrinsic
  core and closed affine hull. Zălinescu's book (2002), Simons' "From Hahn–Banach to Monotonicity", Attouch–Brezis
  (1986) and Rodrigues–Simons (1988) have no public text, so their wording was not checked directly.

### Found
- **Errata.** The Springer correction chapter has one Chapter 6 entry only: the line after Eq. (6.3) ("=" → "≤").
  There is no entry for Proposition 6.19. No author errata page exists (see item 1).
- **1st edition.** Wording **not verified**.
  - Section "6.2 Generalized Interiors" runs pp. 90–96 (ETH table of contents). The index of the authors' sample PDF
    has "strong relative interior, 90, 95, 96, 209, 210, 212, 215, 217, 234, 236, 381".
  - Becker–Combettes, citing "[2] ... Springer, New York, 2011", write "(ii)⇒(i): This follows from [2, Proposition
    6.19(i)]" for a closed-subspace condition. Inferred: the 1st ed. also has a Proposition 6.19 listing sri
    conditions, with (i) as in the 2nd ed.
  - Whether item (iv) is in the 1st ed. could not be checked.
- **The sharp condition follows from classical facts (verified quotes).**
  - Boţ–Csetnek–Wanka (2009), citing Zălinescu and others: "x ∈ sqri(U) ⇔ x ∈ icr(U) and aff(U) is a closed linear
    subspace of X." (3) Here sqri is BC's sri: cone(U − x) is a closed linear subspace.
  - Long–Mordukhovich–Nam (2023), Proposition 3.10: "Let Ω be a nonempty convex set in X. Then ... sqri(Ω) = iri(Ω)
    if aff(Ω) is closed, ∅ otherwise."
  - BC's own Example 6.10: "Let C be a nonempty convex subset of H such that C = −C. ... (ii) Suppose that span C is
    closed. Then 0 ∈ sri C."
  - Inferred: applied to U = D − D (symmetric, with 0 ∈ icr U), these give the library's sharp form: 0 ∈
    sri(D − D) iff span(D − D) is closed. So the corrected (iv) is an immediate consequence of known results.
  - Boţ–Csetnek–Wanka also list the classical condition "(RC4F) ... aff(dom f − dom g) is a closed linear subspace of
    X and 0 ∈ icr(dom f − dom g)". This is the closedness of the affine hull of the difference set, not of span D.
- **Origin of (iv).** No source states the condition "D = L(C) and span D closed" (or "dom f = dom g and span dom f
  closed"). It looks like BC's own addition to the list. Inferred, not verified.
- **Later literature.** Papers cite Proposition 6.19 (i), (vii), (viii) and (x) (e.g. arXiv:2006.06995, 2408.07235).
  No citation of (iv) was found, and no remark that it is false. The library's own check found that BC never cite
  (iv) internally.

### Verdict
**Partly known.** The correct statement (0 ∈ sri(D − D) iff the span of D − D is closed) follows directly from
classical characterizations (Zălinescu's sqri = icr when the affine hull is closed, as quoted by Boţ–Csetnek–Wanka
2009 and Long–Mordukhovich–Nam 2023) and from BC's own Example 6.10 (ii). The error in BC's item (iv) itself, which
uses span D instead of span(D − D), is in no erratum and in no publication found.

### Novelty claim
**Careful wording needed.**
- Safe: "the slip in Proposition 6.19 (iv) appears not to have been noted (no erratum, no published remark)".
- Not new: the corrected condition is a direct consequence of known results, so it should be presented as such,
  citing Zălinescu (via Boţ–Csetnek–Wanka (3)), Long–Mordukhovich–Nam Prop. 3.10 and BC Example 6.10 (ii).
- Do not claim anything about the 1st edition: its wording of (iv) could not be checked.

---

## Item 10: Neumaier, *Interval Methods for Systems of Equations* (1990), Lemma 4.5.6 (ii)

The book's wording: "4.5.6 Lemma Let A ∈ IRⁿˣⁿ (n > 1). Then (i) If 0 ∉ A₁₁ then ⟨Σ(A)⟩ ≥ Σ(⟨A⟩). (ii) If ⟨A⟩ = A̲
then ⟨Σ(A)⟩ = Σ(A̲). (iii) If A is an M-matrix then Σ(A) is an M-matrix, and Σ(A) = [Σ(A̲), Σ(Ā)]. (iv) If A is an
H-matrix then Σ(A) is an H-matrix." Proof of (ii): "If ⟨A⟩ = A̲ then the preceding argument holds with equality."
(The book scan's OCR is poor; this wording follows the library docstring, and the scan confirms the structure.) The
lemma is introduced by "We now show that every H-matrix has a triangular decomposition. We need the following
auxiliary result." The book's notes to Section 4.5 attribute Theorem 4.5.7 to Alefeld (1977b), Proposition 4.5.2 and
Theorem 4.5.15 to Neumaier (1987a), and give no source for Lemma 4.5.6.

### Searched
- Errata. Neumaier's pages https://arnold-neumaier.at/interval.html, https://arnold-neumaier.at/books.html,
  https://arnold-neumaier.at/publist.html and the home page (links). Cambridge UP book page (listing only). Queries:
  Neumaier "Interval Methods for Systems of Equations" errata OR corrections; "Lemma 4.5.6" Neumaier interval.
- Original and related sources.
  - Neumaier 1987a, "Overestimation in linear interval equations" (SIAM J. Numer. Anal. 24), author's scan
    https://arnold-neumaier.at/scan/50.pdf. Image-only; viewed at low resolution, and its first pages are about
    overestimation and preconditioning, not Schur complements. Not usable as a text source.
  - Alefeld–Mayer, "The Cholesky method for interval data" (LAA 1993), author copy
    https://na.math.kit.edu/alefeld/download/1993_The_Cholesky_method_for_interval_data.pdf.
  - Hladík, "An overview of polynomially computable characteristics of special interval matrices" (arXiv:1711.08732).
  - Rump, Acta Numerica 2010 (text checked for Schur complement or comparison-matrix lemmas).
  - Zhang–Luo–Xu–Jiang, "Schur complements of generally diagonally dominant matrices ..." (ELA 18, 2009,
    https://emis.de/ft/15533).
  - Searches on interval Gaussian algorithm, Schur complement, comparison matrix, H-matrix (Mayer, Frommer–Mayer,
    Mayer–Pieper, Alefeld 1977) and on Schur complements of H-matrices (Liu–Huang, Bru et al.).
- Not public, not read: Alefeld 1977 (Computing Suppl. 1); Mayer 1991 "Old and new aspects of the interval Gaussian
  algorithm"; Frommer–Mayer 1993; Mayer–Pieper 1993; Mayer's 2017 book; Carlson–Markham 1979; Liu–Huang 2004.

### Found
- **Errata: none.**
  - interval.html has the book entry only: "Interval Methods for Systems of Equations, Encyclopedia of Mathematics and
    its Applications 37, Cambridge Univ. Press, Cambridge 1990 (out of print)", with links to Amazon and CUP. No
    errata or corrections link anywhere on the page.
  - publist.html lists the book (entry N64, "255 pp.") with no erratum. The only "Erratum" on that list belongs to an
    unrelated paper (Reliable Computing 6 (2000), 227).
  - books.html is a link collection with no errata. No third-party errata list was found.
- **Later literature on interval elimination.**
  - Alefeld–Mayer 1993 modify "the Schur complement defined in [13, p. 155]" ([13] = Neumaier 1990) for interval
    Cholesky. They use the comparison matrix and the H-matrix property ("[A] is an H-matrix if and only if ⟨[A]⟩ is
    an M-matrix"; "the H-matrix property of [L] follows from Corollary 3.7.4 in [13]"). They do not restate Lemma
    4.5.6 (ii).
  - Hladík (arXiv:1711.08732) states only Alefeld's result: "for an H-matrix A, the interval Gaussian elimination can
    be carried out ...".
  - No paper was found that restates "⟨A⟩ = A̲ ⇒ ⟨Σ(A)⟩ = Σ(A̲)", either correctly or incorrectly.
- **Deterministic analogue.** The real-matrix literature studies whether Schur complements of H-matrices (and of
  strictly or irreducibly diagonally dominant matrices) are H-matrices. The ELA paper writes: "As is well known, the
  Schur complements of strictly or irreducibly diagonally dominant matrices are H-matrices; however, the same is not
  true of generally diagonally dominant matrices." All these results assume H-matrix or diagonal-dominance
  hypotheses.
  - Inferred: the same counterexample works for real matrices. A = (1, −1; −1, 1/2) equals its comparison matrix, but
    its Schur complement is −1/2, whose comparison matrix is 1/2. Under the H-matrix hypothesis, ⟨A⟩ = A̲ makes A̲
    an M-matrix, so Σ(A̲) is an M-matrix with positive diagonal, and equality holds. The H-matrix hypothesis is
    exactly what fixes the statement, and it is the hypothesis under which the literature (and Neumaier in (iv) and
    Theorem 4.5.7) uses such identities.
  - No public text was found that states the equality form ⟨A/α⟩ = ⟨A⟩/α with an explicit hypothesis, so this point
    is not backed by a quote.

### Verdict
**Not known.** There is no erratum (the author's pages have none), and no later text restates or corrects (ii). The
statement is true under the H-matrix hypothesis, which is the only context where Neumaier uses it. The correct
H-matrix version is implicit in standard facts (Schur complements of M-matrices are M-matrices; Lemma 4.5.6 (iii)),
but no published text states the correction.

### Novelty claim
**Safe, with modest wording.**
- Say "we found no erratum or later correction". Present it as a slip in the statement whose intended use (for
  H-matrices, in (iv) and Theorem 4.5.7) is correct, not as a new mathematical phenomenon. The fix (the diagonal of
  Σ(A̲) must be nonnegative, e.g. H-matrices) is elementary.
- Caveat: the non-public interval literature (Mayer 1991 survey, Mayer's 2017 book, Alefeld 1977) could not be
  checked, so "not noted in the literature" should be phrased as "as far as we could find".
