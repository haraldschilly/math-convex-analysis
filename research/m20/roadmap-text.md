# Proposed text for ROADMAP.md

To be inserted as a section after M27. The item "M20" in the plan after M17 and "Plan after M19" can then refer to it.

---

## M20. Polyhedral theory and relative interiors

The survey of 2026-12-27 (`research/m20/survey.md`) compares the library with [R, Sections 6, 9, 16, 18–20, 23, 31], [BC, Chapters 6, 15, 16] and other
Lean projects. The order follows the use in optimization: first the calculus rules with polyhedral terms, which need only Farkas' lemma and proper
separation, then Minkowski–Weyl and its consequences. TauCeti, Mei, PaperLib and ReasBook have the Minkowski–Weyl theorem, and
ReasBook also has the mixed polyhedral rules in coordinates, so the results are not new; the aim is that the library's duality and subdifferential calculus covers
problems with linear constraints without interior points. Polyhedral sets are given by finitely many continuous inequalities (`IsPolyhedralSet`), as
in `IsPolyhedralFun`. Briefs in `research/m20/`; one package after another, two reviews for each.

- [ ] A. Exact calculus with polyhedral terms: separation from a polyhedron ([R, Theorem 20.2]); Fenchel–Rockafellar duality, conjugates, sum and chain
  rules if one term is polyhedral ([BC, Fact 15.25, Theorems 15.27, 16.47]) or both are; the finite-dimensional rules with relative
  interiors without lower semicontinuity ([R, Theorems 16.3, 16.4, 23.8, 23.9, 31.1]).
- [ ] B. Polyhedral sets and Minkowski–Weyl: cones (adapted from TauCeti and Mei, Apache-2.0), sets, images under linear maps, sums, strong separation of
  disjoint polyhedra ([R, Theorems 19.1, 19.3]).
- [ ] C. Polyhedral functions: images with attainment, conjugates, subdifferentials, attained infimal convolutions ([R, Theorems 19.2, 23.10,
  Corollaries 19.3.4, 20.1.1]); the value function of a linear program; strict complementarity (Goldman–Tucker).
- [ ] D. Closedness of images, sums and infimal convolutions under recession conditions ([R, Theorems 9.1, 9.2, 20.3]) and existence of minimizers over
  closed and polyhedral sets ([R, Theorem 27.3]).
- [ ] E. Minkowski's theorem in finite dimension, closed convex sets without lines ([R, Theorem 18.5]), finitely many faces of polyhedra, remaining results
  on relative interiors.

**Left out:** `qri` beyond the present results (Borwein–Lewis), Helly's theorem, the lattice of faces and Straszewicz' theorem (open
Mathlib pull requests), rational and integer polyhedra, the nonconvex theorem of Frank and Wolfe.
