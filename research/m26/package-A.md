# M26-A. Tangent and normal cones, exact penalization

Sources: [Clarke, Propositions 2.4.2–2.4.4 with corollaries, Theorem 2.4.5]; [RW, Definition 6.25, Theorem 6.26]. Rules:
`research/m19/common-brief.md`, `AGENTS.md`. Background: `survey.md`, Sections 4 and 5. The sketches are hand arguments; verify each step.
The drafts were not compiled.

Existing API: `ClarkeDeriv.lean`, `ClarkeBanach.lean`, `normalCone` (`Subgradient.lean`), Mathlib's `posTangentConeAt` and `Metric.infDist`.

Suggested files: `ClarkeTangentCone.lean`, `ClarkeNormalCone.lean`.

1. **Tangent cone.** `clarkeTangentCone C x` by neighborhoods (draft in `survey.md`, Section 4), in a real topological vector space where
   possible. Basic facts: empty iff `x ∉ closure C`, contains `0` otherwise, positively homogeneous, depends only on `C` near `x`, `univ`
   for `C ∈ 𝓝 x`, contained in `posTangentConeAt C x`.
2. **Equivalences** in normed spaces:
   - for `x ∈ closure C`: `v ∈ clarkeTangentCone C x ↔ clarkeDeriv (infDist · C) x v ≤ 0`. For `→` replace a base point `y` near `x` by a
     point of `C` within `infDist y C + t ^ 2`; the base points of `clarkeDeriv` are not in `C`, and this is the only delicate point;
   - for `x ∈ C`: the sequence form [Clarke, Theorem 2.4.5]. Then: closed, convex, unchanged by `closure C`; product sets.
3. **Normal cones.** `clarkeNormalConeDual C x` in the dual with the guard `x ∈ C`, `clarkeNormalCone C x` in Hilbert spaces through the
   Riesz map. Convex, weak-* closed. Bipolarity: `v` is tangent iff `ξ v ≤ 0` for all normal `ξ`. [Clarke, Proposition 2.4.2]: the weak-*
   closure of `⋃ λ ≥ 0, λ • ∂_C (infDist · C) x`.
4. **Convex sets** [Clarke, Proposition 2.4.4]: the tangent cone equals `posTangentConeAt C x`, the closure of the cone of `C - x`; the
   normal cone equals `normalCone C x`. `ClarkeRegularSetAt C x`: tangent cone and `posTangentConeAt` agree.
5. **Exact penalization** [Clarke, Proposition 2.4.3], in pseudometric spaces, both parts:
   ```lean
   theorem IsMinOn.add_mul_infDist {f : X → ℝ} {S C : Set X} {K : ℝ≥0} {x : X} (hf : LipschitzOnWith K f S) (hCS : C ⊆ S)
       (hx : x ∈ C) (hmin : IsMinOn f C x) {k : ℝ} (hk : K ≤ k) : IsMinOn (fun y ↦ f y + k * infDist y C) S x
   ```
   A local version: `f` Lipschitz near `x` and `IsLocalMinOn f C x` give a local minimum of `f + k * infDist · C`. Watch the localization:
   the nearest points of `C` must stay in the neighborhood.
6. **First-order conditions:** `0 ∈ ∂_C f x + N_C x` for a local minimizer over `C` [Clarke, corollary to 2.4.3]; for strictly
   differentiable `f` the form `-f' ∈ N_C x`. If `C` is convex, the known conditions follow; say which statements of the library are special
   cases and leave them.

**Witnesses:** the union of the coordinate axes in `ℝ²` at `0`: `clarkeTangentCone = {0}`, `posTangentConeAt` is the whole union, the normal
cone is everything. Library examples or `NonVacuity.lean`: the condition of item 6 for a nonconvex `C`, for instance `|x| + y` at the local
minimizer `(0, 1)` over the complement of the open unit disc.

**Adapt or compare:** PaperLib `BanachClarke` (convexity, closedness, convex sets, penalization) and `HilbertClarke` (definition by
neighborhoods); OptimizationDynamics `ClarkeGeometry` is derived from the former. Name source and authors in the file header if a proof is
taken over.

**Left out:** hypertangents, sublevel sets, epigraphs, intersections, distance functions outside `C` (package D); limiting normals (M24).
