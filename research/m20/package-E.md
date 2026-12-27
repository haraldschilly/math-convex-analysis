# M20-E. Faces, Minkowski's theorem and leftovers on relative interiors

Sources: [R, Theorems 18.3, 18.5, 19.1, Corollaries 6.5.1, 6.5.2, 18.5.1, 18.5.3, 32.3.1–32.3.4]. Rules: `research/m19/common-brief.md`,
`AGENTS.md`. Depends on B for polyhedra.

**First look at Mathlib #46264** (extreme subsets and intrinsic interiors), #45046 (faces) and #44369 (Straszewicz). What is merged is used; what is
open and needed here is stated under the same names, with a note in the docstring, as was done in `RelativeInterior.lean`.

Suggested file: `Faces.lean`. No structure for faces: use `IsExtreme`, `IsExposed` and, for cones, `PointedCone.IsFaceOf`.

1. **Minkowski's theorem**: in finite dimension a compact convex set is the convex hull of its extreme points, without closure. Induction on the
   dimension with a supporting hyperplane at a relative boundary point. PaperLib (`Analysis/Convex/Minkowski`) has it, also for a
   finite-dimensional span; compare.
2. **Minima of concave functions over compact convex sets**: `inf_K f = inf_{ext K} f` in finite dimension without semicontinuity, the case left out in
   M17-G. With item 1 it follows from the inequality for convex combinations.
3. **Closed convex sets without lines** [R, Theorem 18.5]: convex hull of the extreme points plus the recession cone, and existence of an extreme point.
   This form avoids points at infinity; say how it relates to the printed statement with extreme directions.
4. **Faces of polyhedra**: a nonempty convex extreme subset is given by turning some inequalities into equations, so it is exposed and polyhedral, and
   there are finitely many. This is [R, Theorem 19.1 (b)]; the converse, a closed convex set with finitely many faces is
   polyhedral, only if it is short. TauCeti (`Analysis/Convex/Polyhedron/Face.lean`, Apache-2.0, from Mei) has the first part in 297
   lines; its imports are larger, so adapt single proofs with attribution or write it from `PolyhedronVertices.lean`.
5. **Relative interiors**: [R, Corollaries 6.5.1, 6.5.2] and the relative interior of a polyhedron (strict in every inequality that is not an
   equation on the set), which package C's strict complementarity can use to describe the optimal face.

**Witnesses:** the closed unit disc (item 1; infinitely many extreme points); on the same disc, `0` inside and at one point `p` of the circle, `-1` on the rest
of the circle: concave and not lower semicontinuous at `p` (item 2; on a polytope a concave function is always lower semicontinuous);
`[0, ∞) × [0, 1]` (item 3), where the extreme points alone do not suffice.

**Left out:** the lattice and grading of faces, facets, [R, Theorems 18.6–18.8], [R, Theorems 6.8, 6.9], the results on `qri` of Borwein and Lewis
and [BC, Fact 6.14 (ii), (iv), Proposition 6.19 (ix)], for which the library has no use yet.
