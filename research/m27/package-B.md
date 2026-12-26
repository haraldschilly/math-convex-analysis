# M27-B. Calculus of KL exponents, and exponent 1/2

Sources: Li and Pong (arXiv:1602.02915), Theorems 3.1, 3.2, 3.3, parts of Corollaries 5.1 and 5.2; Bolte, Nguyen, Peypouquet and Suter
(arXiv:1510.08234), Theorem 5 (ii), Corollary 6. Rules and background as for package A. Needs package A.

PaperLib (`google-deepmind/formal-papers`, Apache-2.0) has related results: compare statements with `LojasiewiczExponent.lean`,
`PointwiseMinKL.lean`, `SeparableKL.lean`, `MoreauKL.lean`, `PolyhedralQuadraticKL.lean`, `AnalyticKL.lean` and `LinearRate.lean` first.

Suggested files: `KLCalculus.lean`, `HoffmanBound.lean`, `KLPolyhedral.lean`. Commit after B1 and after B2.

**B1, calculus.**
1. An error bound with a moderate desingularizing function gives the KL property for convex functions. The survey suspects that
   Corollary 6 (ii) is false as printed (growth of `φ` near `0` only, conclusion global; candidate `f = 100 x` on `[0, 1]`,
   `φ s = 2 (1 - exp (-s))`). A hypothesis, not a fact: read the statement and the definitions it uses, then either a Lean
   counterexample with every printed hypothesis and the corrected statement, or a remark that it holds.
2. The minimum of finitely many functions, separable sums, composition with a map whose derivative is surjective. The survey
   expects lower semicontinuity to suffice where the paper asks for continuity on `dom ∂f`; confirm in Lean before writing it anywhere.
   The rules for limiting subdifferentials that are missing go to `LimitingSubdifferential.lean`.

**B2, classes with exponent 1/2.**
3. **Hoffman's error bound** for `{x | ∀ i, ⟪a i, x⟫ ≤ b i}` and for systems with equations. Search the library by content first (Farkas,
   polyhedral cones, normal cones of polyhedra, active sets).
4. Convex quadratic plus polyhedral functions, in particular least squares plus `ℓ¹` or plus the indicator of a polyhedron, have exponent
   `1/2` everywhere in the domain; finite minima of such functions.
5. **Local linear convergence of the proximal gradient method for the lasso** without strong convexity, with a witness.
