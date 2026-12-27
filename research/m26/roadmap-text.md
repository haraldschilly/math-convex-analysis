# Proposed text for ROADMAP.md

To be inserted as a section after M20. The item "M26" in the plan after M17 and "Plan after M19" can then refer to it.

---

## M26. Clarke's calculus for sets and vector maps

The survey of 2026-12-27 (`research/m26/survey.md`) compares the library with [Clarke, Chapters 2, 6, Section 7.1] and other Lean projects.
The aim is first-order theory for nonsmooth problems with equalities, inequalities and a closed set. Tangent and normal cones, generalized
Jacobians and the inverse function theorem exist in PaperLib and OptimizationDynamics (Apache-2.0); the multiplier rule with Lipschitz
equalities was not found there. Its proof here uses Ekeland's principle and a chain rule for a strictly differentiable outer function
instead of the max rule over infinite families, and works in Banach spaces. Tangent cones are defined by neighborhoods, normal cones by
polarity in the dual, Jacobians by limits of derivatives in finite dimension. Briefs in `research/m26/`; one package after another, two
reviews for each.

- [ ] A. Tangent and normal cones of sets: definition by neighborhoods, by the distance function and by sequences; convex sets; exact
  penalization ([Clarke, 2.4.2–2.4.5]).
- [ ] B. The Lagrange multiplier rule for Lipschitz data ([Clarke, Theorems 6.1.1, 6.1.3]), Fritz John conditions ([Beck, Theorem 3.77]),
  normal multipliers under Slater and Mangasarian–Fromovitz.
- [ ] C. Metric regularity of constraint systems ([Clarke, Theorem 6.6.1]), calm problems and exact penalties ([Clarke, 6.4.1–6.4.4]),
  generalized gradients of value functions ([Clarke, Theorem 6.5.2, Corollaries 1, 2]), the Robinson–Ursescu theorem ([Clarke, Theorem
  6.3.2]).
- [ ] E. Generalized Jacobians: scalarization, independence of null sets, mean value theorem, chain rule ([Clarke, 2.6.1–2.6.6]); the
  inverse and implicit function theorems for Lipschitz maps ([Clarke, Theorem 7.1.1]).
- [ ] D. Geometry of sets: sublevel sets, epigraphs, hypertangents, intersections ([Clarke, 2.4.7–2.4.9, 2.5.6–2.5.8, 2.9.8]); Clarke's
  cones from limiting normals ([RW, Theorem 6.28, Exercise 6.38]).

**Left out:** integral functionals and general maxima ([Clarke, 2.7, 2.8]), the calculus of extended-valued functions beyond sets ([Clarke,
2.9], M24), limiting normal cones and coderivatives as a theory (M24, M25), the alternate multiplier rule and the second-order bounds
([Clarke, 6.2, 6.6.2–6.6.4]), dynamic optimization ([Clarke, Chapters 3–5]). Open for the author: semismooth Newton methods as a further
package after E.
