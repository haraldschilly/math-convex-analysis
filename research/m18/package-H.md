# Package M18-H: conical and rectangular partition methods

Read `research/m18/common-brief.md` first; its rules apply. Source: [HT, Chapter VII] (PDF in
`<local copies of the reference books>/`; in Chapter VII the PDF page is the printed page + 12), with [HT, Sections IV.3.1, IV.3.2]. The
OCR text of this chapter drops most formulas: read the page images for every statement you formalize. Further
works (check data at Crossref, add to `docs/references.bib`; cite for the idea if paywalled): Falk–Soland 1969
(Management Sci. 15, separable concave programming), Thoai–Tuy 1980 (Math. Oper. Res. 5, conical bisection),
Tuy 1991 (Math. Program. 51, normal conical algorithm), Kalantari–Rosen 1987 (Math. Oper. Res. 12), Tuy–Horst
1988 (Math. Program. 41, exact simplicial algorithm). Optional, for the docstring only: Locatelli (Math. Program.
1999) and Jaumard–Meyer (JOTA 2001) studied the convergence of pure ω-subdivision, which [HT, Remark VII.2]
(p. 312) calls open; check what they prove before you mention it.

## Existing API (reuse; do not duplicate)
- `BranchAndBound.lean`: `IsSubdivision`, `IsExhaustive`, `IsLowerBound`, `IsRun`, `IsConsistentRun` (HT's
  consistency along nested selected sequences, no exhaustiveness), `IsRun.tendsto_incumbent_of_isConsistentRun`,
  `tendsto_bound_of_isConsistentRun` (monotone bounds), `exists_incumbent_sub_bound_le_of_isConsistentRun`,
  `isMinOn_of_mapClusterPt_of_isConsistentRun`, `isRun_bestFirstPruned` (its points are `pt (sel k)`),
  `IsBoxRelaxation`, `relaxationBoxBound`, `relaxationBoxBound_le_relaxationBoxBound`,
  `isLowerBound_relaxationBoxBound`/`isConsistent_relaxationBoxBound` (any tree of boxes), the bisection-tree
  theorems `exists_isMinOn_and_tendsto_relaxationBoxBound` etc., `Box.bisect`/`bisectionTree`/`bisectionSet`.
- `SimplicialBranchAndBound.lean` (namespace `Simplicial`, vertex families `V : Fin (n + 1) → E`):
  `bisect`, `bisectionTree`, `bisectionSet`, `convexHull_bisect_subset`, `convexHull_subset_iUnion_bisect`,
  `isSubdivision_bisectionSet`, `isExhaustive_bisectionSet`, `diam_bisectionSet_le`; the private Apollonius lemma
  `dist_midpoint_le` is [HT, Lemma VII.1]: make it public under a good name instead of reproving it.
- `ConcaveMinimization.lean`: `ConcaveOn.exists_mem_isMinOn_convexHull` (vertex minimum), `convexEnvelope_Icc`
  (secant), `convexEnvelope_pi_Icc_sum` (Falk: separable envelope on a box, needs `a i < b i`).
- `AlphaBB.lean`: `alphaBB`, `sub_alphaBB`, `sub_alphaBB_le`, `isMaxOn_sub_alphaBB` ([HT, Proposition VII.18] is the
  αBB separation with `α = λ / 2`, see item 2).
- Mathlib: `slope` (secants: `g r + slope g r s * (t - r)` is `g r` on degenerate intervals, so no `r < s` junk),
  `PointedCone.hull` and `ConvexCone.mem_hull_of_convex`, `convexHull_exists_dist_ge`, `convexHull_ediam`,
  `Finset.exists_max_image`, `IsCompact.exists_isMinOn`/`exists_isMaxOn`. The library's `conicalHull`
  (`GeneralizedInteriors.lean`) is `⋃ t > 0, t • D`, without the apex.

## Content, in priority order
1. **Normal subdivisions in general** (add a short section to `BranchAndBound.lean`). HT's three normality notions
   ([HT, Definition VII.1] for cones (p. 298), [HT, Definition VII.4] for simplices (p. 344), [HT, Definition VII.7]
   for rectangles (p. 367)) all say: along every infinite nested sequence, `liminf (f (ωₕ) - β(Mₕ)) = 0`, where
   `ωₕ` is the point the node evaluates (the LP solution). Note the **lim inf** (underlined `lim` on the page
   images). Run-independent form, with a node-determined evaluation point `pt`:
   `IsNormal D f S β pt : Prop := ∀ p : ℕ → List ι, (∀ n, ∃ i, p (n + 1) = i :: p n) →
     (∀ n, (S (p n) ∩ D).Nonempty) → ∀ ε > 0, ∃ᶠ n in atTop, f (pt (p n)) - β (p n) < ε`.
   Main theorem `IsRun.isConsistentRun_of_isNormal`: for a run with `f (x k) ≤ f (pt (sel k))`, lower bounds that
   do not decrease to children with a feasible point, and `IsNormal`, the run is `IsConsistentRun` (along a nested
   selected sequence the gap `incumbent - β` is antitone and nonnegative, and frequently `< ε`; you need that a
   child is selected after its parent). Then the convergence theorems of HT's form apply verbatim. Also
   `IsConsistent.isNormal` (or the `OnPaths` form) on an exhaustive subdivision: [HT, Corollaries VII.1 (1),
   VII.5 (1)]. Witness: the Lipschitz or interval bounds of the file are normal.
2. **The normal rectangular algorithm** (new file `RectangularBranchAndBound.lean`; [HT, Section VII.4]).
   Separable `F y = ∑ j, f j (y j)` with each `f j` concave and continuous on `Icc (a j) (b j)` (HT's (SCP),
   p. 366), feasible set `D` closed (HT: a polytope) in `Icc a b`.
   - `falkSolandRelax f B y = ∑ j, (f j (B.1 j) + slope (f j) (B.1 j) (B.2 j) * (y j - B.1 j))`, equal to
     `convexEnvelope (Icc B.1 B.2) F` on nondegenerate boxes (from `convexEnvelope_pi_Icc_sum`; [HT, (37)] with
     [HT, Theorem IV.8]); `falkSolandBound D f B = relaxationBoxBound D (falkSolandRelax f) B`; it increases from a
     box to a subbox (secants of a concave function on a subinterval lie above), via
     `relaxationBoxBound_le_relaxationBoxBound`; `IsBoxRelaxation` instance with a modulus of continuity, so the
     bisection variant is a one-line corollary of the existing bisection-tree theorems.
   - A general tree of boxes cut by hyperplanes `x j = w`: `Box.cut B j w c` (lower/upper part, `w` clamped into
     `[B.1 j, B.2 j]`) and `cutTree (rule : (ι → ℝ) × (ι → ℝ) → ι × ℝ) a b : List Bool → (ι → ℝ) × (ι → ℝ)`, with
     `isSubdivision_cutTree` for every rule. **ω-subdivision** (Falk–Soland): `pt B` a minimizer of
     `falkSolandRelax f B` on `Icc B.1 B.2 ∩ D` (a parameter with an `IsMinOn` hypothesis on feasible nodes), the
     cut coordinate `j` maximizing `f j (pt B j) - secant`, the cut value `pt B j`.
   - `isNormal_falkSoland`: **[HT, Proposition VII.17 (i)]** (p. 369). Proof plan, cleaner than HT's: some
     coordinate `j` is cut infinitely often; at those steps the total gap is at most `card ι` times the gap of
     coordinate `j`, and that gap tends to `0`, since the cut point becomes an endpoint of the next interval and
     the nested intervals converge (to a point, where the oscillation of `f j` vanishes, or to a nondegenerate
     interval, where the secants converge uniformly). If some node has gap `0`, normality is trivial there.
   - **[HT, Theorem VII.11]** (p. 368) and [HT, Corollary VII.9] (p. 371): `exists_isMinOn_and_tendsto_falkSoland`
     (bounds increase and incumbents decrease to `min F` on `D`), `isMinOn_of_mapClusterPt_of_le_incumbent_falkSoland`
     (cluster points of the incumbent points `xᵏ` are global minimizers; HT's statement),
     `exists_incumbent_sub_bound_le_falkSoland` (HT's "infinite only if `ε = 0`": the stopping test holds at a
     finite step), all through item 1 and `isRun_bestFirstPruned` on `cutTree`. Rule (ii) of Proposition VII.17
     (midpoint of the coordinate with the largest bound `σ` of (40)) optional; the longest-edge bisection instance
     is required (it is HT's rule (ii) with `σ = s j - r j`, say so).
   - **[HT, Proposition VII.18]** (p. 373, Kalantari–Rosen): for `f j t = q j * t - λ j / 2 * t²`, `λ ≥ 0`, the
     Falk–Soland relaxation is `alphaBB F (λ / 2) B.1 B.2`, the gap is `∑ λ j / 2 (y j - r j) (s j - y j)` and its
     maximum `∑ λ j (s j - r j)² / 8` ((45), (46)); a few lines from `sub_alphaBB`, `isMaxOn_sub_alphaBB`.
     Leave out the reduction of a concave quadratic to separable form (`C`-conjugate directions).
3. **Exhaustive simplicial subdivisions** (start of the new file `ConicalBranchAndBound.lean`, or the end of
   `SimplicialBranchAndBound.lean` if it fits better), for nested sequences `V : ℕ → Fin (n + 1) → E` with
   `V (s + 1) = update (V s) (i s) (w s)`, `w s ∈ convexHull ℝ (range (V s))`, `δ s = diam (range (V s))`:
   - **[HT, Proposition VII.4]** (p. 304) with a rate, in any real normed space: if every step satisfies HT's (4),
     `dist (w s) (V s k) ≤ ρ * δ s` for all `k`, `ρ < 1`, and between `t` and `t'` there are `n` bisection-like
     steps (`w s` on a longest edge, `i s` one of its endpoints; [HT, Remark VII.1 (i)] allows any point of the
     edge), then `δ t' ≤ ρ * δ t`; hence `δ s → 0` if such steps occur infinitely often. HT's black/white colouring
     argument (pp. 304–305), as in the library's private `diam_le_or_exists`; consider deriving
     [HT, Proposition IV.2 (i)] from it if that shortens the file (do not weaken the existing theorems).
     **[HT, Corollary VII.3]** (p. 305): in an inner product space, steps that are bisections or have eccentricity
     `≤ ρ` give the same with `max ρ (√3 / 2)`, by Lemma VII.1 (the Apollonius lemma).
   - **[HT, Proposition VII.6]** (p. 331, Utkin's class) with **[HT, Lemma VII.6]** as the rate: if `w s` is a
     convex combination with weights `λ s`, the indices with positive weight are exactly those with
     `δ(i, Z) > ρ δ(Z)` (HT's (12)), each within `ρ δ(Z)` of `w s` ((11)), and `i s` has positive weight, then
     `δ (s + p) ≤ ρ * δ s` with `p = (n + 1) n / 2` (`n + 1` vertices; HT count `n` vertices and write
     `n (n - 1) / 2`), so `δ s → 0`. Lemmas VII.3–VII.5 are the steps; normed space suffices. Witness:
     **[HT, Example VII.2]** (p. 335): the average of the vertices of `I(Z)` with `ρ = 1 - 1/(n + 1)` satisfies
     (11), (12) (see the doubt on its proof below); and a concrete segment halving sequence.
4. **Conical branch and bound** (`ConicalBranchAndBound.lean`; [HT, Sections IV.3.2, VII.1]). Apex at `0` (the
   user translates; HT translate the origin to the vertex `x⁰` of `D`), a continuous linear `ℓ : StrongDual ℝ E`
   and a section simplex `V` with `ℓ (V i) = 1`; a tree of section simplices `T : List κ → Fin (n + 1) → E`
   (bisection: `Simplicial.bisectionTree V`; write the theorems for any tree with `IsSubdivision` and
   `IsExhaustive` of its convex hulls, so that the trees of item 3 plug in).
   - `coneSet T p = ⋃ t ≥ 0, t • convexHull ℝ (range (T p))` (relate to `PointedCone.hull ℝ (range (T p))`), with
     `mem_coneSet_iff`: `x = 0 ∨ (0 < ℓ x ∧ (ℓ x)⁻¹ • x ∈ convexHull ℝ (range (T p)))`, and
     `isSubdivision_coneSet` for `D ⊆ coneSet T []`. These and the coordinates `x = ∑ tᵢ • T p i`, `ℓ x = ∑ tᵢ`,
     are what packages G (cut and split, [HT, Section V.3]) and I (conical algorithms of [HT, Sections IX.1.4,
     IX.2.3, IX.3.4]) need from H: keep them general and documented.
   - `coneHeight D ℓ T p = sSup (ℓ '' (coneSet T p ∩ D))` (HT's `μ(Q)`, the LP value) and the bound
     `conicalBound f D ℓ T p = min (f 0) (min over i of f (coneHeight … • T p i))`: for `f` concave on
     `convexHull ℝ (insert 0 (range (μ₀ • V)))`, `0 ∈ D`, `D` compact, it is a lower bound
     (`coneSet T p ∩ D ⊆ convexHull (insert 0 (range (μ • T p)))` and the vertex minimum), and it increases to
     children. This is the branch and bound variant of [HT, Section VII.1.8] (p. 319) without the `α`-extensions:
     HT scale the generators to the level set `f = α` first; the bound is then the same up to that scaling. Say so.
   - Normality: with `pt p` the better of `0` and a maximizer `w p` of `ℓ` on `coneSet T p ∩ D`, along every nested
     path with an exhaustive section the gap even tends to `0` (`T (p n) i → v*`, `coneHeight` antitone,
     `w (p n) → μ* v*`); this is [HT, Corollary VII.1 (1)] (exhaustive ⇒ normal) in our setting.
   - Convergence: `exists_isMinOn_and_tendsto_conical`, `isMinOn_of_mapClusterPt_of_le_incumbent_conical`,
     `exists_incumbent_sub_bound_le_conical` for `f` concave and continuous there: [HT, Theorem VII.3] (p. 320) in
     branch and bound form, with bisection the Thoai–Tuy algorithm ([HT, Remark VII.2]). Not literally HT's
     two-phase Algorithm VII.1 (restarts at better vertices, the (DG) subproblem); say so in the docstring.
5. **The exact simplicial algorithm's subdivision** ([HT, Section VII.3.1]; a finding, see doubts): for affine
   `g i` (HT's (27), `D = {g i ≥ 0} ∩ ℝⁿ₊`), "trivial" simplices ((28)), **[HT, Proposition VII.10]** (p. 354:
   `M ∩ D` is the hull of the vertices in `D`), the counterexample to **[HT, Proposition VII.11]** (p. 355) and the
   corrected statement (the pair (test index, number of zeros in its row) increases lexicographically), and
   **[HT, Corollaries VII.6, VII.7]** (p. 355: every sequence of `D`-bisections is finite). Put it where it fits
   (`SimplicialBranchAndBound.lean` or the conical file); the finite branch and bound (Proposition VII.12) is
   optional.
6. Optional, if 1–5 are done and short: normality of the hybrid ω-subdivision/bisection processes (**[HT,
   Proposition VII.5]** (p. 307), the Basic NCS process, and **[HT, Proposition VII.9]** (p. 349), the Basic NSS
   process, with [HT, Theorem VII.8] for the normal simplicial algorithm); the proof needs eccentricity `→ 1`
   forcing the limit point to a vertex, which uses the strict convexity of the Euclidean norm (inner product
   space); [HT, Lemma VII.2] (p. 303).

## Non-vacuity
`verify/NonVacuity.lean`: `IsNormal` for a concrete bound; the Falk–Soland run for HT's Example VII.2 of Section
VII.4.4 (p. 377: `f x = -x₀² - 4 x₁²` on the polytope `x₀ + x₁ ≤ 10`, `x₀ + 5 x₁ ≤ 22`, `-3 x₀ + 2 x₁ ≤ 2`,
`-x₀ - 4 x₁ ≤ -4`, `x₀ - 2 x₁ ≤ 4` in `[0, 8] × [0, 4]`; minimum `-85` at `(7, 3)`, first bound `-104`) or a simpler
box, in the convergence theorems; the separation `∑ λ (s - r)² / 8` attained at the center; a segment halving
sequence and Example VII.2 of Section VII.1.11 in the exhaustiveness theorems; a conical run for `f x = -‖x‖²` on
the triangle `conv {0, e₀, e₁}` with `V = ![e₀, e₁]`, `ℓ = x₀ + x₁`; the Proposition VII.11 counterexample by
`norm_num`.

## Leave out (record in ROADMAP)
The (DG) procedure and the gauge form (Propositions VII.1, VII.2, Corollaries VII.2, VII.4, Theorems VII.1, VII.2:
two-phase restarts on vertices; the content is covered by item 4); the one-phase Algorithms VII.1*, VII.2 and
Theorems VII.4–VII.6 (bounds that depend on the current incumbent level `γₖ` and outer approximation `Dₖ`; the run
model of `BranchAndBound.lean` has node-only bounds; Theorem VII.4 also rests on an unproved extension of
Proposition VII.5); unbounded domains (Section VII.1.10, Theorem VII.6; Section VII.3.4, Propositions
VII.13–VII.16); END processes (Section VII.1.12: Lemmas VII.7–VII.10, Proposition VII.7, Theorem VII.7; `C¹`
objective, strict local minima, and HT report that no simple END process is known); Algorithm VII.4 and Theorem VII.9
(convex constraints with outer approximation); the modified ES algorithm and Theorem VII.10 (restart theory, [HT,
Theorem IV.12]); Algorithm VII.7's change of variables; the rule (*) of Section VII.1.6. Nondegenerate (not
exhaustive) normality, Proposition VII.3 (2) and Proposition VII.8, only if item 6 is done.

## Check in the book (possible findings; verify on the page images, then decide)
- **Proposition VII.11 (p. 355) is false as stated.** `ρ(M) = s + #{j : g_s(uʲ) = 0}` need not increase when the
  test index increases. Counterexample (check it): in `ℝ³`, `u¹ = (2,1,1)`, `u² = (0,1,1)`, `u³ = (1,2,1)`,
  `u⁴ = (1,1,2)`, `g₁ = x₁ - 1`, `g₂ = 3/2 - x₂`, `g₃ = 10 - x₁`, `g₄ = 10 - x₃` (a polytope with `x ≥ 0`). Row 1 has
  signs `(+, -, 0, 0)`: `s = 1`, `ρ(M) = 3`; `v = (1,1,1)`; both children are nontrivial with test index `2` and no
  zero in row 2, so `ρ = 2 < 3`. The proof treats only `s_ν = s`. Corollaries VII.6, VII.7 survive with the
  lexicographic potential, e.g. `(r + 1) s + #zeros`. Search for an erratum or a correct version (Tuy–Horst 1988,
  Ban 1983) first.
- **Proposition VII.17 and Corollary VII.9 (pp. 369–371): the names are swapped.** Rule (i) cuts at `ωᵏ_j` (the
  Falk–Soland ω-subdivision) and rule (ii) at the midpoint; p. 371 calls (i) "bisection" and (ii) "ω-subdivision";
  p. 374 attributes rule (i) to Falk–Soland, correctly; p. 379 "Algorithm using ω-subdivision (Falk–Soland):
  Applying rule (ii)" then cuts at `ω¹ = (7, 3)`, which is rule (i). Also p. 374 cites "Corollary VII.8" for
  Corollary VII.9, and Algorithm VII.6 subdivides in Step 4, not "Step 5" (pp. 368, 371).
- Step 2 of Algorithms VII.1* (p. 322) and VII.2 (p. 325): `ℛₖ = {Q : β(Q) ≥ γₖ - ε}` should be `<`; the proofs use
  `γₛ - ε > β(Qₛ)`. On p. 320, "`β(Q) > α` if and only if `μ(Q) ≤ 1`" should be `≥` (by the definition, `β(Q) = α`
  when `μ(Q) ≤ 1`).
- Rule (*) of Section VII.1.6 (p. 314) says ω-subdivision when `μ(Q*) - 1 > ηₖ`, the next paragraph "ω-subdivisions
  if `μ(Q*) - 1 ≤ ηₖ`". Not formalized; compare Tuy 1991 before recording.
- Example VII.2 (p. 335): the step `‖vʲ - vⁱ‖ ≤ ρ δ(Z)` for `j ∈ I(Z)` is unjustified (two vertices of `I(Z)` may
  be a diameter apart); the claim holds because the `j = i` term vanishes: `‖w - vⁱ‖ ≤ (1 - 1/|I|) δ(Z)`. The
  number "Example VII.2" is used twice (p. 335 and p. 377).
- Remark VII.5 (p. 335): "the Young inequality" is Jung's theorem; the existence of a rule with
  `ρ = ((n-1)/(2n))^{1/2}` is not proved, and the circumcentre of `{vⁱ : i ∈ I(Z)}` need not give positive
  weights on all of `I(Z)`, which (12) requires. Do not formalize; at most a docstring remark.
- Proof of Lemma VII.4 (p. 332): "`ρ δ(i, Z_s) > δ(Z_s)`" should read `δ(i, Z_s) > ρ δ(Z_s)`. Section VII.3.1
  (p. 354): "(21) holds for all i" should be "(28)".
- Proof of Proposition VII.5 (pp. 307–308): `σ(Q)` is the eccentricity relative to `ω(Q)`, while Corollary VII.3
  needs it relative to the subdivision point; the appeal to Lemma VII.1 is garbled (bisection steps have
  eccentricity `≤ √3/2` relative to their own point). The conclusion is right; the step "`w*` must be a vertex"
  needs a strictly convex norm.
- Proof of Proposition VII.17, case `ω̄₁ ∈ (c₁, d₁)` (p. 370): Lipschitz continuity on compact subintervals of
  `(c₁, d₁)` does not cover intervals with `r₁ʰ = c₁`; the slope bound holds anyway once the limit interval is
  nondegenerate. Minor; mention only if your proof differs.
- Proposition VII.4 assumes (4) also at bisection steps, possible only for `ρ ≥ √3/2` when `n ≥ 2` (Lemma VII.1 is
  sharp for equilateral triangles); Corollary VII.3 is the usable form. Not an error.
- Weaker hypotheses to record if they hold: Propositions VII.4, VII.6 in any real normed space (HT: Euclidean
  `ℝⁿ`); Theorem VII.11 for any closed `D` (HT: a polytope) and any minimizer of the relaxation (HT: a basic
  optimal solution).

## Mathlib, optlib, ReasBook (searched 2026-12-15)
Mathlib (master `07be4be`) has `PointedCone.hull`, `PointedCone.IsSimplicial`, `ConvexCone.hull`, `slope`, the
Apollonius identity, and no subdivision, normality or branch and bound. Open PRs: nothing for conical subdivision,
simplicial subdivision, exhaustive subdivision, radial subdivision, branch and bound, concave minimization; on cones
only #46658 (tensor products of simplicial cones) and #37951 (`PointedCone.dual` rework), both unrelated. optlib and
ReasBook (default branches, code search for branch and bound, concave minimization, conical): nothing. Repeat the
searches before committing (the GitHub search API was rate-limited during this survey).

Files: `RectangularBranchAndBound.lean`, `ConicalBranchAndBound.lean` (plus the section in `BranchAndBound.lean`).
If time runs short, finish items 1–3 cleanly and record items 4–6 as left for later. Mathlib search terms: conical
subdivision, simplicial cone, exhaustive subdivision, Falk Soland, branch and bound. Finish as in the common brief;
tick item M18-H in ROADMAP.
