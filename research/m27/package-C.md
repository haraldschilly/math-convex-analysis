# M27-C. Semialgebraic sets

Source: the Tarski–Seidenberg theorem (Attouch, Bolte and Svaiter 2013, Theorem 2.2), by adaptation of the Lean project
`chrisflav/oka` (Hoshi, Koizumi, Merten; Apache-2.0). Rules as for package A; independent of A and B.

Files: `Semialgebraic/SignDiagram.lean`, `Basic.lean`, `Definable.lean` (a new directory; check that the build, the site and the scripts in
`verify/` handle it).

1. **First step, a decision point**: build the needed files of the project against our pinned Mathlib in a scratch directory. Report how
   many lines change, which Mathlib lemmas have replaced theirs, and what the KL theorem needs of them. If the port is not
   feasible with moderate work, stop and report.
2. Look again for open Mathlib pull requests on semialgebraic sets and quantifier elimination.
3. Adapt what is needed, with source, authors and license in every file header, in the style of this library: sets given by
   polynomial (in)equalities over a finite index type, closure under Boolean operations, products, polynomial preimages and
   **projections**; images; first-order descriptions in a form that makes membership proofs short; semialgebraic functions;
   transfer to `EuclideanSpace`.
4. Witnesses: unit ball, sparse vectors, matrices of bounded rank, epigraph of the `ℓ¹` norm.
