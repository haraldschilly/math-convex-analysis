# M27-A. KL exponents and convergence rates

Sources: Li and Pong, *Calculus of the exponent of Kurdyka–Łojasiewicz inequality* (arXiv:1602.02915), Definition 2.3, Lemma
2.1, Theorem 5.1; Frankel, Garrigos and Peypouquet (arXiv:1405.1357), Theorems 3 and 4. Attouch and Bolte (2009), Theorem 2 only if
its text is available. Rules: `research/m19/common-brief.md`, `AGENTS.md`. Background: `survey.md`, Sections 3 and 4. The notes
are the lead's sketch; verify each claim.

Existing API: `KurdykaLojasiewicz.lean` (KL property, `hasKLPropertyAt_of_rpow_le`, `..._of_growth`, abstract convergence theorem under
(H1)–(H3), proximal point method), `PALM.lean`, the linear rates under Polyak–Łojasiewicz, `LineSearchRates.lean`, the
recursion lemmas in `NonEuclideanGradient.lean` and elsewhere. Look for recursions that exist before writing new ones.

Suggested files: `KLExponent.lean`, `KLRates.lean`.

1. **Definition** `HasKLExponentAt f z θ` with the inequality only for `f z < f x` (so `0 ^ 0` never occurs). It implies the KL
   property for `θ ∈ [0, 1)`; monotone in `θ`; every `θ` at noncritical points; the existing criteria restated or derived
   (growth of order `p` of a convex function gives `1 - 1 / p`; norm and squared norm).
2. **Recursion** for `r (k + 1) ^ (2 θ) ≤ C (r k - r (k + 1))`: finite termination, linear, sublinear, each with explicit
   constants and for real sequences, independent of KL.
3. **Rates** for sequences with (H1), (H2) that converge to `z`: values and iterates (tail sums of the steps) in the three regimes.
   Say from which index the bounds hold and on what the constants depend. Watch the convention of Frankel et al. (their
   exponent is `1 - θ`) and the index shift of (H2).
4. **Corollaries** for the nonconvex proximal point method, the proximal gradient method and PALM.
5. Witnesses in `verify/NonVacuity.lean`: one function for each regime with a run (for example `|x|`, `x²`, `x⁴` or `|x| ^ p`), and if short
   an example that the sublinear order is attained.

Compare statements with `DiscreteKLRate` in PaperLib (`google-deepmind/formal-papers`) and mention it in "Other work"; adapt nothing
without attribution.
