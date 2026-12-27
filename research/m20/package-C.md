# M20-C. Polyhedral functions: duality, images, linear programs

Sources: [R, Theorems 19.2, 20.1, 23.10, Corollaries 19.2.1, 19.2.2, 19.3.1, 19.3.4, 20.1.1, 31.2.1]; for strict complementarity Goldman and
Tucker (1956) and [R, Theorem 22.7]. Rules: `research/m19/common-brief.md`, `AGENTS.md`. Depends on B; item 4 also on A.
The drafts were not compiled.

Suggested files: `PolyhedralConjugate.lean`, `StrictComplementarity.lean`.

1. **Images.** For polyhedral `P : E → EReal` and linear `A : E → F` with `F` finite-dimensional let `h y = ⨅ x with A x = y, P x`. If `h` is
   finite at one point, `h` is polyhedral and every infimum that is not `⊤` is attained. The epigraph of `h` is the image of that of
   `P`, which is closed by B. If `h` were `⊥` at one point, the epigraph would recede downwards and `h` would be `⊥` on its domain.
   Special cases: partial minimization and infimal convolution [R, Corollary 19.3.4].
2. **Conjugates**, finite dimension. The conjugate of a polyhedral function with nonempty domain is polyhedral [R, Theorem 19.2]; the support
   function of a nonempty polyhedron is polyhedral, and conversely for closed convex sets; polars of polyhedra are polyhedral.
   In infinite dimension the conjugate lives on a finite-dimensional subspace and is not polyhedral in our sense; say so.
3. **Local structure.** At a point of the domain, the directional derivative is a polyhedral function and `∂P x` a polyhedral set
   [R, Theorem 23.10]; `∂P x` as convex hull of the active `a i` plus the cone of the active `c j`. The formula should hold in any Hilbert
   space, by Farkas; the word "polyhedral" for `∂P x` needs finite dimension.
4. **Dual qualification**, finite dimension. For closed `f`, `g`, one of them polyhedral, the infimal convolution is closed and attained if the domain
   of the polyhedral conjugate meets the relative interior of the other [R, Corollary 20.1.1]; the primal attainment in
   [R, Corollary 31.2.1 (b)]. Apply A to the conjugates. Keep the closedness of the term that is not polyhedral (`survey.md`, Section 6, item 1).
   In the dual of `f + g ∘ A` the polyhedral conjugate of `g` stands in front and `f*` is composed with `A†`; A has this case under the suffix
   `_of_isPolyhedralFun_left`.
5. **Linear programs.** The optimal value as a function of the right side is polyhedral if the dual is feasible, and its subgradients are the
   dual solutions. Then one consumer in `Decomposition.lean`: a second-stage value function with finitely many cuts ([HT, Theorem VIII.4]
   only after reading it).
6. **Strict complementarity** (Goldman–Tucker): if a program in standard form and its dual are feasible, there are optimal `x`, `y` with
   `0 < x j + (c - y ᵥ* A) j` for every `j`. For each `j` Farkas gives an optimal pair that is positive in one of the two entries;
   average over `j`. The library's LP duality covers only complementary slackness. PaperLib (`LinearProgramming/StrictComplementarity`) has
   the theorem over ordered fields through skew-symmetric systems; compare, do not adapt.

**Witnesses:** `|x|` and the indicator of `[-1, 1]` as conjugates; `(x, y) ↦ y` projected to `x`, whose image is `⊥`; a small LP with a
degenerate vertex that is not strictly complementary, together with a strictly complementary solution.

**Left out:** [R, Theorems 19.6, 19.7] beyond B, bases and sensitivity ranges, algorithms for parametric LP.
