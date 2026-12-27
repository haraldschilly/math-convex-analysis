# Review of paper v1.7

I found no false theorem in Section 2.19. There are two factual errors to fix before release (findings 1 and 2) and one missing credit (finding 3). The rest is precision and length.

## Findings

**1. The proof of the hard thresholding theorem is described wrongly** (Section 2.19, "Two examples")

- **Text:** "The proof uses that the set of nonzero entries is finally constant, not Theorem 2.x."
- **Evidence:** The module docstring of `SparseLeastSquares.lean` ("Proof") describes something else.
  - There are finitely many index sets S. Those whose minimal value c_S exceeds the limit ℓ of the values occur only finitely often.
  - For the others, a Polyak–Łojasiewicz inequality on the coordinate subspace gives the inequality with exponent 1/2 along the sequence. `KLRates.lean` then gives the rate.
  - The support may change among sets with c_S ≤ ℓ. A constant support is Lu's argument for the penalty, as the same docstring says.
- **Replacement:** "The proof does not use Theorem~\ref{thm:semialgkl}: there are finitely many sets of nonzero entries, and on the coordinate subspace of each set that occurs infinitely often a Polyak--{\L}ojasiewicz inequality gives the exponent $1/2$ along the iterates."

**2. PaperLib has more on linear convergence than the paper says** (Chapter 4, "oka, PaperLib and TauCeti"; Section 2.19, opening and "Linear convergence without strong convexity")

- **Text:** "We did not find in it the rates for the values, linear convergence for the lasso, …"
- **Evidence:** At the cited commit a83cc06, `PaperLib/Optimization/FirstOrder/PolyhedralQuadraticPGD.lean` treats projected gradient descent for ½⟨Qx, x⟩ − ⟨r, x⟩. Here Q is self-adjoint and positive semidefinite, and the constraint set is a nonempty convex polyhedron in finite dimension.
  - `exists_polyhedralQuad_qlinear_obj` proves a linear rate for the values.
  - `exists_mem_polyhedralQuadOptSet_rlinear` proves a linear rate for the iterates.
  - The step condition is α > 0, α‖Q‖ < 2, and a minimizer is assumed. With Q = A*A this is the same setting and step range as `projectedGradient_leastSquares_exists_forall_le_pow` and `nonnegLeastSquares_exists_forall_le_pow`.
- **Consequence:** "Not found: linear convergence for the lasso" is literally true but misleading. "Not found: rates for the values" is false without "under a KL exponent". The file is not mentioned anywhere in the library, and the docstring of `PolyhedralLinearRate.lean` names only `RestartedFastGradient.lean`. That docstring should be corrected too.
- **Replacement:** "It also has linear convergence, of values and iterates, of the projected gradient method for convex quadratic functions on polyhedra, with the same range of steps as here, which covers least squares and nonnegative least squares. We did not find in it rates for the values under a KL exponent, linear convergence for the lasso or for $h(Ax) + P(x)$ in general, or the convergence of the iterates of …"
- **Also:** in Section 2.19, after the lasso sentence, add "For least squares on polyhedra PaperLib has such a theorem as well."

**3. Credit for iterative hard thresholding is incomplete** (Section 2.19, "Two examples")

- **Text:** Blumensath and Davies are cited only for the name of the method. Known results for the constraint are attributed to Beck–Eldar and Vu–Raich.
- **Evidence:** Section III.A of the cited paper (arXiv:0805.0510) says that convergence was proven in the authors' earlier paper if ‖Φ‖ < 1, for step 1. Remark 3.1 of Beck–Eldar reports this too, but adds a regularity condition on the columns. The module docstring gives the credit, and the paper drops it.
- **Second point:** "under conditions on the columns of A" does not fit Beck–Eldar's Theorem 3.1. It says that accumulation points are L-stationary and has no such condition.
- **Replacement:** "Much of this is known. For the constraint, Blumensath and Davies report a convergence proof for step $1$ and $\|A\| < 1$~\cite[Section~III.A]{BlumensathDavies2009}; Beck and Eldar~\cite{BeckEldar2013} and Vu and Raich~\cite{VuRaich2022} have convergence and a local linear rate under conditions on the columns of $A$. For the penalty, Lu~\cite{Lu2014} has the convergence to a local minimizer. \texttt{FINDINGS.md} has the details."

**4. The history of the KL theorem blurs who proved what** (after the theorem on semialgebraic functions)

- **Text:** "The result goes back to Bolte, Daniilidis and Lewis and, with Shiota, to [Corollary 16], for lower semicontinuous functions and more general classes."
- **Evidence:** The first paper treats subanalytic functions that are continuous on a closed domain, as the module docstring says. Remark 9 of the second paper (arXiv:math/0601530) says that it extends the first to the lower semicontinuous case.
- **Replacement:** "Bolte, Daniilidis and Lewis~\cite{BolteDaniilidisLewis2007} proved it for subanalytic functions that are continuous on a closed domain, and with Shiota for lower semicontinuous ones~\cite[Corollary~16]{BolteDaniilidisLewisShiota2007}, also in o-minimal structures. Lower semicontinuity is not needed here."

**5. The remark on smoothness after the polyhedral theorem contradicts the printed theorem**

- **Text:** "The first part is a special case of [Li–Pong, Corollary 5.1], but without its smoothness assumption on h." The theorem as printed assumes that h has an M-Lipschitz gradient.
- **Evidence:** `IsPolyhedralFun.hasKLExponent_comp_add` needs only `IsLocallyStrongConvexFun h`, with values in the extended reals.
- **Replacement:** "The first part needs no gradient of $h$: it is enough that $h$ is convex and strongly convex near every point of its domain. The source~\cite[Corollary~5.1~(i)]{LiPong2018} assumes $h$ twice continuously differentiable and allows a minimum of finitely many polyhedral functions $P_i$."

**6. Missing hypothesis in part (ii) of the theorem on semialgebraic problems**

- **Text:** "under the assumptions of [Theorem 3.1] on lower semicontinuity, on ∇Φ and on the steps".
- **Evidence:** `palm_exists_tendsto_of_isSemialgebraic` also assumes that f and g are proper (`hfbot`, `hgbot`, `hfdom`, `hgdom`).
- **Replacement:** "… on properness and lower semicontinuity of $f$ and $g$, on $\nabla\Phi$ and on the steps".

**7. Precision in Section 2.19**

- **First-order formulas:** "every set that is described by a first-order formula over the reals is semialgebraic" needs the language, since the conclusion excludes the exponential function. Write "by a first-order formula built from polynomial equations and inequalities".
- **Lasso:** "the only condition is γ‖A‖² < 2" should read "the only condition on the step $\gamma > 0$ is …".
- **Error bound:** Theorem 5 of Bolte et al. is about minimizers, with min f = 0. The Lean statement allows any z with a subgradient and needs no lower semicontinuity. Write "(there for a minimizer $z$ and lower semicontinuous $f$)".
- **"finally constant":** if the phrase survives anywhere, it should be "eventually constant".

**8. Descriptions of the other projects**

- **oka:** "formalizes Oka's coherence theorem" is too narrow. Its README and metadata name Serre's GAGA theorems equally. Write "formalizes Oka's coherence theorem and Serre's GAGA theorems, and proves the Tarski–Seidenberg theorem on the way".
- **TauCeti:** no commit is given, although the text says that statements were read. Add it, as for PaperLib.
- **Workflow (Section 5.2):** "Before a topic, an agent searched Mathlib, optlib and ReasBook" is no longer complete. Add "and, for the last milestone, PaperLib and TauCeti".

**9. Proposed cuts** (they offset the additions above)

- **"Weaker hypotheses" (Section 3.8):** "Added since version 1.6 are …" is change-log text in the body, and `FINDINGS.md` has the details. Replace the whole sentence by: "Newer examples are the calculus of KL exponents~\cite[Theorems~3.1 and~3.3]{LiPong2018} with lower semicontinuity alone (for minima already so in PaperLib) and the subgradients of a separable sum~\cite[Proposition~10.5]{RW} without the condition on the subderivatives at $0$."
- **PALM item (Section 3.6):** the first sentence is hard to parse. Replace the first two sentences by: "\cite[Remark~3.4~(i)]{BolteSabachTeboulle2014}, an explanatory remark without proof, says that the iterates of PALM are bounded if $f$ and $g$ have bounded level sets. But $f$ and $g$ can grow along the iterates if $\Phi$ tends to $-\infty$."
- **PALM repeated:** Section 2.19 and Section 3.8 both retell this finding. Delete "So is the remark on PALM: …" in Section 3.8, and keep only the cross-reference in Section 2.19.
- **PaperLib paragraph:** delete "among them some that are missing here," and join the list directly.
- **Section 2.19, opening:** the second sentence can go. The end of Section 2.18 already announces the purpose.

## Checked and found correct

- **Lean names:** every name in `\lean{…}` has a declaration with that last component at c4805b0. For the declarations of Section 2.19 I compared the statements with the text. Apart from findings 5 and 6, the hypotheses, step ranges and exponents agree.
- **Rates:** the translation from Frankel–Garrigos–Peypouquet, Theorem 4 (exponent 1 − θ) is right for the values and the iterates.
- **PALM counterexample:** recomputed by hand. The sum is √(1 + x²) − x + y² ≥ 0, the partial gradients are 1-Lipschitz, and the x-iterates increase without bound for every constant step in (0, 1).
- **Corollary 6 (ii) of Bolte et al.:** the public version prints "for all s ∈ (0, r₀)" without introducing r₀, and defines moderate behaviour on the whole interval. The account is fair and agrees with `FINDINGS.md`.
- **Attouch et al. 2010, Remark 5 (a):** the couplings there are nonnegative, as the paper says.
- **Li–Pong:** Definition 2.3, Theorems 3.1–3.3 and Corollary 5.1 are cited with the right numbers and content.
- **oka:** commit, license, authors, the metadata entry for Claude and the source files exist as described. The five file headers match the text, and I found no other file header in the library that names code adapted from outside Mathlib.
- **PaperLib and TauCeti:** the module docstrings confirm the other claimed contents. For PaperLib these are KL for semialgebraic, definable and analytic functions, Moreau envelopes, quadratics on polyhedra, rates for the iterates, Hoffman's bound and abstract descent. For TauCeti I confirmed by file and theorem names only.
- **Statistics:** the table sums to 236 files, 190,378 lines and 8,563 theorems, and the file and line totals match the repository. The 809 examples, 470 commits with trailers, the counts 21/5/43/50 in `FINDINGS.md`, and 117 reviews of 62 packages are consistent. `ROADMAP.md` has the same line count and seven docking runs.
- **Bibliography:** the 13 new journal and book entries agree with Crossref. Crossref lists only the first page of Hoffman's paper. No citation key or reference is undefined.
- **Wording:** `tools/text_overlap.py` with a minimum of 7 words, against nine arXiv texts including Li–Pong and Bolte–Nguyen–Peypouquet–Suter, gave one hit, the phrase "the convergence of the iterates of the p…". I noticed no close paraphrase in the passages I compared.

## Not checked

- **Bolte–Sabach–Teboulle 2014:** I could not obtain the public text. The wording of Remark 3.4 (i), the assumptions of Theorem 3.1, the steps of Section 4 and the text overlap rest on the library's docstrings and the earlier package review.
- **Blumensath–Davies 2008** and the journal versions of the papers read on arXiv, including the number "Corollary 16".
- **Unchanged sections:** I read them for consistency only, and did not compare their theorems with Lean or the sources again.
- **Claims about optlib, ReasBook and open Mathlib pull requests:** unchanged since version 1.6 and not checked again.
- **Counts I did not recompute:** the 4,084 main statements, the "about 700" used in the examples, and the split into 633 private theorems and 980 definitions.
- **Proofs and builds:** I ran no Lean process and built none of the external projects.
