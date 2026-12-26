# M21-D. Dual-based proximal gradient methods

Source: [Beck, Chapter 12]: Assumption 12.1, Theorem 12.2, Lemmas 12.3, 12.5, 12.7, Theorems 12.4, 12.8-12.10, the
examples of Section 12.4, Lemma 12.15, Theorem 12.19, Example 12.22. The rules are those of
`research/m19/common-brief.md` and `AGENTS.md`. The notes are the lead's sketch; verify each claim.

Existing API: Fenchel-Rockafellar duality with a linear map, conjugates of strongly convex functions
(`UniformConvexity.lean`), Moreau's decomposition (`Prox.lean`), `ista_rate`, `fista_rate` and their versions with
backtracking, `ConjugateCalculus.lean`, `PrimalDual.lean`, projection results. Search before you write.

Suggested file: `DualProximalGradient.lean`, examples in a second file if needed.

1. **Setting**: `min f x + g (A x)` with `f` strongly convex, in Hilbert spaces. The dual objective, its smooth part
   `F y = f* (A† y)` with gradient `A (∇f* (A† y))` and constant `|A|^2 / s`; strong duality and attainment under a
   qualification condition of the library. Take a dual solution as a hypothesis of the rates (or any comparison point
   `y`, if this gives a sensible statement), so that they hold without a qualification condition.
2. **Primal form of the step** (Lemma 12.5): `y' = y - (1/L) A u + (1/L) prox_{L g} (A u - L y)` with
   `u = argmax <x, A† y> - f x`. An iff, with the maximizer as a hypothesis or through `∇f*`.
3. **Primal-dual relation** (Lemma 12.7): `|x - x*|^2 <= (2 / s) (q* - q y)`. Hence the rates of the primal sequences:
   `L |y 0 - y*|^2 / (s k)` for DPG and `4 L |y 0 - y*|^2 / (s (k + 1)^2)` for FDPG (Theorems 12.8, 12.10). The method in
   primal form as recursion, equal to ISTA or FISTA on the dual.
4. **Several terms**: `min f x + sum_i g_i x` (the product space and `A x = (x, ..., x)`, `|A|^2 = p`), with the explicit step
   (Algorithm 9); the accelerated method for two terms with `f + g_1` in the subproblem (Theorem 12.19) as a corollary.
5. **Applications**: projection onto the intersection of finitely many closed convex sets or onto a polyhedron
   (Section 12.4), and one-dimensional total variation denoising (Example 12.22) with explicit steps, one of them with a
   concrete run in `verify/NonVacuity.lean`.

Not in this package: the cyclic and the randomized dual block method (Theorems 12.17, 12.18). They rest on [Beck, Chapter
11] (block proximal gradient), which the library does not have; record this in `ROADMAP.md`.
