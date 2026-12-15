# Package M18-D: bilinear terms and McCormick relaxations

Read `research/m18/common-brief.md` first; its rules apply. Sources (public versions where possible; check
bibliographic data at Crossref and add them to `docs/references.bib`): G. P. McCormick, *Computability of global
solutions to factorable nonconvex programs: Part I — Convex underestimating problems*, Math. Program. 10 (1976);
F. A. Al-Khayyal, J. E. Falk, *Jointly constrained biconvex programming*, Math. Oper. Res. 8 (1983); Horst–Tuy
(PDF in `<local copies of the reference books>/`) where it treats bilinear programs (grep "bilinear" in the text; check numbers). Use the
statements as the papers give them; if a paper is not accessible, state results from first principles and cite the
paper for the idea only, saying so.

## Existing API (reuse)
- `ConcaveMinimization.lean`: `convexMinorants`, `convexEnvelope` (with characterization), envelopes on simplices,
  Falk's theorem for separable functions on boxes; `SimplicialBranchAndBound.lean`; `BranchAndBound.lean`
  (consistency of bounds, exhaustive subdivisions, boxes and their bisection, [HT, Theorem IV.3]); `Box` API.

## Content, in priority order
1. **The McCormick envelope of `x y` on a box** `[l₁, u₁] × [l₂, u₂]`: the convex envelope of `(x, y) ↦ x y` on the
   box is `max (l₂ x + l₁ y - l₁ l₂) (u₂ x + u₁ y - u₁ u₂)` and the concave envelope the min of the other two
   (Al-Khayyal–Falk, Theorem 2 or wherever it is; check), stated with the library's `convexEnvelope`; the maximal
   gap `x y - max(...) ≤ (u₁ - l₁)(u₂ - l₂) / 4`, attained at the center.
2. **Factorable relaxation of bilinear functions** `f (x) = ∑ aᵢⱼ xᵢ xⱼ + linear` on a box: the termwise McCormick
   underestimator is convex, a minorant, and its gap is bounded by `∑ |aᵢⱼ| (uᵢ - lᵢ)(uⱼ - lⱼ) / 4`. (Say that the sum
   of envelopes is in general not the envelope of the sum.)
3. **Spatial branch and bound with McCormick bounds converges**: on a box with longest-edge bisection, the lower
   bound from the relaxation is consistent (the gap tends to `0` as the box shrinks), so the convergence theorem of
   `BranchAndBound.lean` applies to minimizing a bilinear (or more general factorable-with-bilinear-terms) function
   over a box intersected with a closed feasible set. Derive it from the existing theory; do not reprove it.
4. Optional: the bilinear program `min xᵀ A y` over a product of polytopes attains its minimum at a pair of vertices
   (Konno 1976 / HT) if short with the existing extreme-point lemmas.

## Non-vacuity
`verify/NonVacuity.lean`: the envelope on `[0,1]²` at a concrete point, the gap bound attained at `(1/2, 1/2)`, and
the branch-and-bound theorem applied to a concrete bilinear objective.

File: `McCormick.lean`. Mathlib search terms: McCormick, bilinear, convex envelope.
Finish as in the common brief; tick item M18-D in ROADMAP.
