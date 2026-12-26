# Review of M27-B

I found no wrong theorem, no vacuous statement and no wrong constant in a statement. The three FINDINGS entries are fair. One docstring claim is false (1), several statements about PaperLib and Li–Pong are incomplete (2, 3), and the other findings concern usability and attribution. My Lean tests ran against the compiled library.

## Findings

**1. False claim: "with a better constant".** `ConvexAnalysis/KLExponent.lean:405`, docstring of `ConvexFun.hasKLExponentAtWith_of_errorBound`.
- **Evidence:** For `φ s = c s^(1-θ)` with `θ < 1`, we have `s φ' s = (1-θ) φ s`, so the moderate constant is `1-θ`. This is also Remark 7 (b) of Bolte et al.
- Theorem 5 (ii) then gives `c (1-θ) s^(-θ) ‖u‖ ≥ 1-θ`, that is `s^θ ≤ c ‖u‖`. This is the same constant `c`, which I confirmed in Lean.
- **Proposal:** Write "with the same constant; `θ ≥ 1` is allowed as well".

**2. The PaperLib descriptions are incomplete** (checked at a83cc06).
- **Hoffman, `HoffmanBound.lean:40` and `ROADMAP.md:5210`:** The text says PaperLib has the bound "for inequalities".
  - `Optimization/Convex/PolyhedralErrorBound.lean` also has `exists_hoffman_bound_inter_affine`. It bounds the distance from `x ∈ P` to `{x ∈ P | A x = y}` by `c ‖A x - y‖`, so equations are covered for points of the polyhedron.
  - What is new here: violated inequalities and equations together, general functionals, seminormed spaces of any dimension, and one constant for all right sides of a mixed system.
- **Polyhedral functions, `KLPolyhedral.lean:70`:** `VariationalAnalysis/PolyhedralFunction.lean` is not mentioned.
  - It defines `IsPolyhedralConvexFun` (proper, polyhedral epigraph), with lower semicontinuity, indicators, linear precomposition, maxima of affine functions and a converse representation theorem.
  - A comparison belongs next to `IsPolyhedralFun`. Ours includes the constant `⊤`; theirs requires properness.
- **Growth without strong convexity:** `FirstOrder/RestartedFastGradient.lean` proves quadratic growth of least squares on compact polyhedra from Hoffman's bound, for a restarted fast gradient method. It is the closest relative of our error bound and deserves a mention.
- **Correct as written:** I found no `ℓ¹` term, general `h` or linear ISTA rate there. The remarks on minima, Moreau envelopes, the quadratic coupling and `SeparableKL.lean` are right.

**3. The "not formalized" list for Li–Pong is incomplete.** `KLCalculus.lean:56` calls Moreau envelopes, potential functions and Luo–Tseng "the remaining results of Sections 3 and 4".
- Theorem 3.5 (exponent from the Lagrangian relaxation) and Theorem 3.7 (partly smooth functions) are missing.
- **Proposal:** Add both, or drop the word "the".

**4. The linear rate is usable from data alone only for the lasso.** `IsPolyhedralFun.leastSquares_exists_forall_le_pow` (`KLPolyhedral.lean:759`) needs a minimizer `xs` with `P xs < ⊤`. The docstring and ROADMAP say this openly.
- For nonnegative least squares a minimizer always exists. I proved this in about 15 lines from the library's own `isClosed_finiteCone`, since the image of the orthant is a finitely generated cone.
- **Proposal, in order of value:**
  - a corollary for nonnegative least squares with hypotheses only on the data;
  - existence of a minimizer whenever `P` is a polyhedral indicator with nonempty domain;
  - existence for general polyhedral `P` when the objective is bounded below.

**5. No packaged rate for general `h`.** The exponent is proved for `h (A x) + P x`, but the packaged rate covers only least squares. For logistic regression with an `ℓ¹` term the user must combine `hasKLExponent_comp_add` with `forwardBackward_exists_forall_le_pow` and show that `∂F` is nonempty at every minimizer.
- **Proposal:** Add a theorem for real, differentiable `h` with a Lipschitz gradient, using `IsPolyhedralFun.nonempty_subdifferential_comp_add`.

**6. `IsPolyhedralFun` and `IsLocallyStrongConvexFun` are right, but lemmas for typical cases are missing.**

| Task | Result |
|---|---|
| Least squares + `ℓ¹` + indicator of a box | works; the box needs a `Sum.elim` encoding by hand (about 8 lines) |
| Support vector machine with intercept | works through least squares with `A (w, b) = w`; the hinge term took about 8 lines |
| Logistic loss + `ℓ¹` | works; local strong convexity took about 30 lines |
| Nonnegative least squares | works; about 10 lines to turn the constrained problem into the `EReal` form |

- **Proposed lemmas:**
  - nonnegative multiples of polyhedral functions, and composition with affine maps;
  - `c * max 0 (a x - b)`;
  - indicators of boxes, and of polyhedra with equations;
  - `IsLocallyStrongConvexFun` for separable sums `∑ i, φ i (w i)`, and from a positive lower bound of the Hessian on balls.
- The logistic example would be a good addition to `verify/NonVacuity.lean`, since Li–Pong name it as an application.
- **Domains that are not open:** `t²/2` plus the indicator of `[0, ∞)` is not `IsLocallyStrongConvexFun` (checked in Lean). This matches Li–Pong, who assume an open domain. The docstring says "In particular the domain is open"; add that polyhedral constraints belong in `P`.

**7. The corrected Corollary 6 (ii) exists only as a pointwise lemma.** FINDINGS says the corollary is correct if the condition holds on `(0, ∞)`, but the linked `HasSubgradientAt.le_mul_norm_of_infDist_le` leaves the reader to instantiate `m`, `p`, `d` and `S`.
- The global statement follows in about 8 lines (done in Lean).
- **Proposal:** Add it as a theorem, tagged "corrected form of", and link it from the entry. At present the index lists both declarations for Corollary 6 only as mentions.

**8. The FINDINGS entries on Li–Pong do not say which version was read.** The Bolte et al. entry does.
- v6 (2021) is later than the journal article (2018), and the arXiv page announces changes made after publication.
- v3, v4, v5 and v6 all contain the continuity hypotheses in Theorems 3.1 and 3.3 and Corollaries 3.1, 5.1 and 5.2, so the claims do not depend on a late edit.
- **Proposal:** Add "read in arXiv:1602.02915v6; the published version was not compared".

**9. Index of cited results.** `IsPolyhedralFun.hasKLExponent_comp_add` (`KLPolyhedral.lean:470`) says "the case of one function in [Li–Pong, Corollary 5.1 (i)]". No tag matches, so the index lists it as the full corollary.
- **Proposal:** "special case of … (one function)".

**10. Rockafellar–Wets, Proposition 10.5 has one more hypothesis.** The book assumes `df_i(x̄_i)(0) = 0` for the formulas; `mem_limitingSubdifferential_sum_piLp_iff` does not need it.
- **Proposal:** Say so in the docstring. It could also be a small "weaker hypotheses" entry in FINDINGS, after a check of the errata of the book.

## Checked and found correct

- **Corollary 6 (ii), FINDINGS entry:**
  - The corollary takes `φ ∈ K(0, +∞)`, asks for the condition on `(0, r₀)` and does not introduce `r₀`. The paper defines moderate behaviour on the whole interval of definition.
  - "A gap that depends on the reading" is therefore fair.
  - The counterexample meets every printed hypothesis for `r₀ = 1`. At `x = 9/10`, `f x = 9` and `φ'(9) · 10 ≈ 0.10 < 1/2`.
  - Theorem 5 is not affected.
- **Li–Pong, Theorems 3.1 and 3.3, Corollary 3.1:**
  - The paper assumes proper closed functions and continuity on `dom ∂f` (for sums, of every term), and exponents in `(0, 1)` for sums.
  - The Lean versions need lower semicontinuity only. The credit to PaperLib for minima is right.
- **Li–Pong, Corollary 5.1 (i):**
  - The paper assumes `C²`, an open domain, strong convexity on compact convex subsets, and continuity of `f` on `dom ∂f`.
  - The local condition in Lean follows from these. Lower semicontinuity of `h i` is a real hypothesis for minima.
- **Constants:**
  - Minima: unchanged.
  - Sums: factor `1` for `θ ≤ 1/2` and `m^(θ-1/2)` for `θ ≥ 1/2`, from `(∑ t)^(2θ) ≤ m^(2θ-1) ∑ t^(2θ)`.
  - Compositions: every constant above `c ‖R‖`.
  - Descent: `a = 1/γ - L/2`, `b = 1/γ + L`, with `a > 0` exactly for `γ L < 2`.
- **Edge cases:**
  - An empty minimum is `⊤`, so the hypothesis of a subgradient fails and the global statement holds trivially.
  - An empty sum is `0` and is handled; the version for `θ ≥ 1/2` asks for a nonempty index type.
  - `θ = 0` and `θ = 1` are allowed in the sum rules. Values `⊤` and `⊥` are excluded where needed by the subgradient hypotheses.
- **Hoffman's bound:** The quantifiers are `∃ c > 0, ∀ b d`, so the constant is uniform in the right sides. Discontinuous functionals and spaces of any dimension are covered, because only the finite-dimensional range matters.
- **ISTA:** The hypotheses are only `μ > 0`, `γ > 0`, `γ ‖A‖² < 2`. Theorem 25 has variable steps in `[λ₋, λ₊] ⊂ (0, 2/L)` and explicit constants, as the docstring says.
- **Citations:** Rockafellar 19.3.1, 19.4 and 23.10 and Rockafellar–Wets 10.7 say what is attributed to them. optlib has a sublinear rate for the lasso.
- **Mathlib:** No Hoffman bound in the pinned version, and none in the open pull requests I searched ("Hoffman", "polyhedral", "error bound"). `exists_rightInverse_of_surjective` for Hilbert spaces is not a duplicate; Mathlib's lemma needs a finite-dimensional target.
- **Axioms:** `ista_exists_forall_le_pow`, the counterexample and `hasKLExponent_iInf_comp_add` use only the three standard axioms.

## Not checked

- The published versions of both papers (no accessible copy found); Hoffman's 1952 paper.
- ReasBook's version branches. The statement that ReasBook has no calculus of exponents is unverified.
- The full build, the vacuity scan, `verify/NonVacuity.lean`, the website checks and con-leche were not rerun. I read the new witnesses but did not run them.
- PaperLib was read and searched as text, not built.
- The proofs were read for structure, not line by line. I found no long proof with an obvious shorter route.
