# M26-D. Geometry of sets

Sources: [Clarke, Theorems 2.4.7–2.4.9, Theorems 2.5.6, 2.5.8, Proposition 2.5.7, Theorem 2.9.8 (Corollaries 2, 3)]; [RW, Theorem 6.28,
Exercise 6.38, Theorem 6.42]. Rules: `research/m19/common-brief.md`, `AGENTS.md`. Background: `survey.md`, Sections 3 and 4. The sketches
are hand arguments; verify each step.

Existing API: package A, `LimitingSubdifferential.lean`, `ClarkeGradientLimits.lean`.

Suggested files: `ClarkeSublevelSet.lean`, `ClarkeConeGeometry.lean`.

1. **Sublevel sets** [Clarke, Theorem 2.4.7]: if `0 ∉ ∂_C f x`, then `{v | f°(x; v) ≤ 0} ⊆ T x` for `{y | f y ≤ f x}`, and the normal cone
   lies in `⋃ λ ≥ 0, λ • ∂_C f x` (closed, since `0` is not in the compact set). Equality for regular `f`. First the interior points:
   `f°(x; v) < 0` implies tangent.
   **Level sets:** for `h` strictly differentiable at `x` with surjective derivative `h'` (complete spaces), the tangent cone of
   `{y | h y = h x}` is `ker h'`, the set is regular, and the normal cone is `{η ∘ h'}`. The theorem on sublevel sets does not give this, since `0 ∈ ∂_C |h - h x| x`.
   OptimizationDynamics (commit 2cfec3a, `VI/KKT/ClarkeEqIneq.lean`) has the inclusion `ker_subset_distClarkeTangentCone_eqSet` for finitely
   many scalar equations with linearly independent derivatives, without completeness; compare. `⊆` follows from the contingent cone.
2. **Epigraphs** [Clarke, Theorem 2.4.9] for `f` Lipschitz near `x`: the tangent cone of the epigraph at `(x, f x)` is the epigraph of
   `f°(x; ·)`; hence `ξ ∈ ∂_C f x ↔ (ξ, -1)` is normal; regularity of `f` and of its epigraph agree. This is the bridge to a later
   definition for `EReal`-valued functions.
3. **Hypertangents:** `v` such that `y + t w ∈ C` for `y ∈ C` near `x`, `w` near `v`, `t > 0` small. If one exists, they form the interior
   of the tangent cone [Clarke, Theorem 2.4.8]. For convex `C` with interior they exist. In finite dimension every interior vector of the
   tangent cone of a closed set is a hypertangent [Clarke, Theorem 2.5.8, Corollary 1]; do this after item 5.
4. **Intersections** in normed spaces [Clarke, Theorem 2.9.8, Corollary 2]: if `T₁` meets the interior of `T₂` and `C₂` has a hypertangent
   at `x`, then `T₁ ∩ T₂ ⊆ T` and `N ⊆ N₁ + N₂`. A direct proof with hypertangents, without the calculus of extended-valued functions: a
   vector in `T₁` near a hypertangent of `C₂` is tangent to the intersection; then use convexity and closedness. For the normal cones
   separate, using that `T₂` has interior. Then the finite-dimensional form without the hypertangent, for closed sets.
5. **Bridge to limiting normals,** finite dimension, closed `C`. Take Fréchet normals from the library's Fréchet subdifferential of the
   indicator `convexIndicator C` and limiting normals from the limiting one; no new notion if this suffices. Show that
   `clarkeTangentCone C x` is the polar of the limiting normals and the normal cone their closed convex hull [RW, 6.28 (b), 6.38 (a)]. A
   route: `∂_C = conv ∂_L` for the Lipschitz function `infDist · C`, and nearest points give the limiting subgradients [Clarke, Theorem
   2.5.6, Proposition 2.5.7]. Agree the names with M24.

**Witnesses:** the unit sphere for level sets (tangent cone `{v | ⟪x, v⟫ = 0}`, normal cone the line through `x`; not convex, but regular); the union of the axes for item 5 (limiting normals: the union; Clarke: everything); `f = x ^ 2` on `ℝ` at `0`, where the
hypothesis of item 1 fails and both formulas are false; two tangent discs for the failure of item 4 without the qualification; the axes for
`T ≠ K` in item 3.

**Adapt or compare:** PaperLib `DirectionalLipschitz` (hypertangents, `IsClarkeHypertangentAt`) and formal-papers-2025, arXiv 2504.02986, `Optimality.lean`
(hypertangent cone and its closure, in `ℝⁿ`); PaperLib `ClarkeNormalCalculus` (items 1 and 4 in finite dimension; its condition `(-N₁) ∩ N₂ ⊆ {0}` is the dual form
of the one here), `DistanceSubdiff`, `BanachClarke` (intersection with a sublevel set).

**Left out:** the calculus of `EReal`-valued functions in [Clarke, Section 2.9]; limiting normal cones as a theory of their own, images and
preimages [RW, Theorems 6.14, 6.31, 6.43] (M24).
