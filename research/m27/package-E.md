# M27-E. Semialgebraic functions have the KL property

Needs packages A and D. Sources: Attouch, Bolte and Svaiter (2013), Section 2 and Examples 5.4, 5.5; Bolte, Daniilidis and Lewis (2007).
Rules as for package A. Compare with `SemialgebraicKL` in PaperLib, which has the theorem already: no claim of novelty.
Files: `SemialgebraicKL.lean`, an example in `Examples/`.

1. **Theorem**: a function `f : EuclideanSpace ℝ (Fin n) → EReal` that is nowhere `⊥` and has a semialgebraic graph has at each point with a
   limiting subgradient a KL exponent in `[0, 1)`. Proof plan in `survey.md`, Section 2: a semialgebraic curve of nearly minimal
   subgradients, growth of its coordinates, and the curve lemma, which avoids derivatives of the curve; then the limit from
   Fréchet to limiting subgradients.
2. Closure rules for semialgebraic extended-valued functions and instances: `ℓ⁰`, `ℓ¹`, bounded rank, spheres, polynomial constraints.
3. Corollaries for the proximal gradient method and PALM with the rates of package A, with hypotheses a user can check.
4. Witnesses: sparse least squares with a cardinality constraint, a matrix factorization.
