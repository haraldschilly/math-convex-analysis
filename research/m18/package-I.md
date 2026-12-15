# Package M18-I: decomposition and special problem classes ([HT, Chapters VIII, IX])

Read `research/m18/common-brief.md` first; its rules apply. Source: Horst–Tuy (PDF in `<local copies of the reference books>/`;
printed page = PDF page − 12 in Chapter VIII and IX; check every number on the page, the OCR text is poor in formulas:
render pages with `pdftoppm -r 100 -png` and look at them). Also cited: [R, Corollaries 32.3.1, 32.3.4] (Rockafellar,
minimum of a concave function on a line-free polyhedron). Original papers (Pardalos–Rosen 1987, Thieu, Konno 1976,
Hillestad–Jacobsen 1980, Tuy 1983) are cited only through [HT]'s numbers unless a public version is found.

Scope decision: Chapters VIII and IX are mostly algorithms (pivoting, vertex enumeration, cone splitting). Formalize
the structural theorems and the small convergence results; leave out what needs graph theory, Minkowski–Weyl or
the cone machinery of package H (list at the end). Two files:
`SpecialConcaveProblems.lean` (items 1–4, Chapter IX and the minimum principle it needs) and `Decomposition.lean`
(items 5–7, Chapter VIII). If time is short, finish file 1 first; file 2 item 7 needs a box relaxation of separable
concave functions, which package H may add (Proposition VII.18); do I after H.

## Existing API (reuse)
- `BasicFeasible.lean`: `mem_extremePoints_lp_iff` (vertices of `{x | 0 ≤ x ∧ A *ᵥ x = b}` = feasible points with
  linearly independent support columns), `finite_extremePoints_lp`, `exists_mem_extremePoints_lp`,
  `exists_mem_extremePoints_isMinOn_lp`, `isExtreme_setOf_isMinOn_lp`, `IsLPBasis`, `basicPoint`.
- `LinearProgramming.lean`: `exists_isMinOn_lp`, `lp_weak_duality`, `exists_lp_strong_duality`,
  `exists_lp_strong_duality_of_dual`, `lp_sInf_eq_sSup`, `lp_feasible_and_dual_feasible_iff`,
  `exists_nonneg_mulVec_eq_iff`, `exists_nonneg_mulVec_le_iff` (Farkas).
- `ConcaveMinimization.lean`: `ConcaveOn.isExtreme_setOf_isMinOn` (minimizers of a concave function form an extreme
  subset), `ConcaveOn.exists_mem_extremePoints_isMinOn` (compact case, Bauer), `ConcaveOn.exists_mem_isMinOn_convexHull`,
  `convexEnvelope_pi_Icc_sum` (secants on a box).
- `McCormick.lean`: `exists_isMinOn_convexHull_prod`, `exists_isMinOn_convexHull_prod_of_concaveOn`,
  `exists_mem_extremePoints_isMinOn_convexHull_prod`, `convexHull_extremePoints_convexHull` ([HT, Proposition IX.1]
  for polytopes; item D left out unbounded polyhedra — item 2 below closes that).
- `AlphaBB.lean`: `sub_alphaBB`, `sub_alphaBB_le`, `isMaxOn_sub_alphaBB` (for `f t = q t - λ t² / 2` the secant on
  `[l, u]` is the αBB underestimator with `α = λ / 2`, and `f - secant = λ/2 (t - l)(u - t) ≤ λ (u - l)² / 8`).
- `BranchAndBound.lean`: `IsRun`, `IsSubdivision`, `IsLowerBound`, `IsConsistentRun`,
  `IsRun.tendsto_incumbent_of_isConsistentRun`, `IsRun.isMinOn_of_mapClusterPt_of_isConsistentRun`,
  `IsRun.exists_incumbent_sub_bound_le_of_isConsistentRun`, `isRun_bestFirstPruned`, `Box.bisectionTree`,
  `Box.bisectionSet`, `diam_bisectionSet_le`, `IsBoxRelaxation` (and its instances in McCormick, AlphaBB, and H's).
- Mathlib: `IsExtreme.trans`, `IsExtreme.inter`, `IsExtreme.extremePoints_subset_extremePoints`,
  `IsCompact.extremePoints_nonempty`, `ConcaveOn.continuousOn_interior`, the slope lemmas in `Analysis.Convex.Slope`.

## Content, in priority order

### File `SpecialConcaveProblems.lean`
1. **Minimum principles** (needed by everything below; [R, Corollary 32.3.4], used without proof in HT's proofs of
   Theorem I.3 and Propositions IX.1, IX.6, VIII.11).
   - `ConcaveOn.exists_mem_extremePoints_isMinOn_lp`: `P = {x | 0 ≤ x ∧ A *ᵥ x = b}` nonempty, `f` concave on `P`,
     `BddBelow (f '' P)` ⟹ `∃ x ∈ P.extremePoints ℝ, IsMinOn f P x`. Proof: for every `x ∈ P` there is a vertex `v`
     with `f v ≤ f x`, by strong induction on `card (support x)`: if the support columns are dependent take `v ≠ 0`,
     `A v = 0`, `support v ⊆ support x`; along `x + t v` the feasible `t` form an interval with at least one finite
     end, where the support shrinks; if both ends are finite, concavity gives `f x ≥ min` of the end values; if one
     end is infinite, a concave function bounded below on a half-line is monotone toward it, so `f x ≥` the value at
     the finite end. Finitely many vertices (`finite_extremePoints_lp`) give the minimum. No continuity of `f`.
     Optional: the inequality form `{x | 0 ≤ x ∧ A *ᵥ x ≤ b}` (HT's form for (BLP)) by slack variables.
   - `exists_mem_extremePoints_of_isClosed`: a nonempty closed `F` in a finite-dimensional space with a continuous
     linear `ℓ` whose sublevel sets on `F` are compact has an extreme point (`ℓ` attains its minimum on `F`; the
     minimizers form a compact extreme subset; Krein–Milman lemma). Corollary: a concave `f` on a closed convex `C`
     with such an `ℓ` (e.g. `C ⊆` the orthant, `ℓ = ∑ xᵢ`) that attains its minimum, with closed minimizer set,
     attains it at an extreme point ([R, Corollary 32.3.1] in this form). This avoids Klee's theorem.
   ReasBook (branch v4.26.0, `Chap06/section32_part3.lean`) proves [R, Corollary 32.3.4] for its own polyhedral sets on
   `Fin n → ℝ` with a large infrastructure; the direct proof above is shorter. Cite it as related work.
2. **Bilinear programs** ([HT, Section IX.1.1], pp. 447–451; [HT, Theorem I.3], p. 21). `X`, `Y` in standard form,
   `F x y = p ⬝ᵥ x + y ⬝ᵥ (C *ᵥ x) + q ⬝ᵥ y`.
   - Theorem I.3 / (2)–(3): where `y ↦ F x y` is bounded below on `Y`, its minimum is attained at a vertex, so
     `f x = min_{v ∈ ext Y} F x v` (a `Finset.inf'` over the finite vertex set); the set of such `x` is convex and `f`
     is concave there (a minimum of finitely many affine functions).
   - **[HT, Proposition IX.1] for polyhedra**: `BddBelow (F '' X ×ˢ Y)` ⟹ a minimizer in `ext X × ext Y` (item 1
     applied to `f` on `X`).
   - **[HT, Proposition IX.2]** (unique best response gives a local minimizer): `Y = convexHull ℝ t`, `t` finite,
     `x̄` minimizes `F · ȳ` on `X`, `F x̄ ȳ < F x̄ y` for all `y ∈ Y \ {ȳ}` ⟹ `∀ᶠ x in 𝓝[X] x̄, ∀ y ∈ Y,
     F x̄ ȳ ≤ F x y` (i.e. `x̄` is a local minimizer of `f`). Use McCormick's bilinear shape (`B : E →L[ℝ] F →L[ℝ] ℝ`)
     so it holds in any normed spaces with `F` continuous in `x`.
   - **[HT, Proposition IX.4]**: for `f x = inf_{j ∈ J} (r j x + s j)` (any index type, `r j` linear), and `x₀` with
     the family bounded below at `x₀`: `(∃ m, ∀ θ ≥ 0, ∀ j, m ≤ r j (x₀ + θ • u) + s j) ↔ ∀ j, 0 ≤ r j u`. State it
     without `iInf` (junk values). See doubt 7.
   - Optional: termination of Konno's "mountain climbing" (p. 450): along a run with `x h ∈ ext X`, `y h ∈ ext Y`,
     `x (h+1)` minimizing `F · (y h)` and `y h` minimizing `F (x h) ·`, the values do not increase and strictly
     decrease until the stopping test holds, so it holds at some `h` (finite vertex sets).
3. **Complementarity** ([HT, Theorem I.5], pp. 24–25; [HT, Section IX.2.1], pp. 470–471; Proposition IX.8, p. 485).
   - Definitions: `IsComplementaritySolution D g h x : x ∈ D ∧ 0 ≤ g x ∧ 0 ≤ h x ∧ ∑ i, g x i * h x i = 0` and
     `complementarityGap g h x = ∑ i, min (g x i) (h x i)`, for `g h : E → ι → ℝ` (LCP: `g = id`,
     `h x = M *ᵥ x + q`).
   - **Theorem I.5 / Proposition IX.5**: `x` solves iff `x` is feasible and its gap is `0`; then it minimizes the gap
     on the feasible set; if some solution exists, every minimizer is a solution (any `D`, `g`, `h`, as HT remark).
     `concaveOn_complementarityGap` for concave `g`, `h` on convex `D`.
   - **[HT, Proposition IX.6]**: a solvable concave complementarity problem (`g = id`, `h` componentwise concave on
     `ℝⁿ`) has a solution at an extreme point of `{x | 0 ≤ x ∧ 0 ≤ h x}`; for the LCP, a vertex of
     `{x | 0 ≤ x ∧ 0 ≤ M *ᵥ x + q}`. From item 1 (second lemma; minimizers of the gap are closed since concave `h`
     on `ℝⁿ` is continuous, `ConcaveOn.continuousOn_interior`).
   - **[HT, Proposition IX.8]** (Pardalos–Rosen mixed integer form): `(∃ x, LCP x) ↔ ∃ α y z, 0 < α ∧ α ≤ 1 ∧
     (∀ i, z i = 0 ∨ z i = 1) ∧ ∀ i, 0 ≤ (M *ᵥ y) i + q i * α ∧ (M *ᵥ y) i + q i * α ≤ 1 - z i ∧ 0 ≤ y i ∧ y i ≤ z i`,
     with `x = α⁻¹ • y`. No optimality and no sign condition on `q` needed (doubt 8).
4. **Linear programs with a reverse convex constraint** (LRCP: `min c x` s.t. `x ∈ D`, `f x ≤ α`, `f` concave;
   [HT, Section IX.3.1], pp. 490–497). Define `IsRegularLRCP D f α : D ∩ {f ≤ α} ⊆ closure (D ∩ {f < α})`
   ([HT, Definition IX.1], p. 494).
   - **[HT, Theorem IX.4]** (optimality criterion, p. 495): with a point `w` as in (27) (`w ∈ D`, `f w > α`,
     `c w < c x` for `x ∈ D`, `f x < α`), `D` convex, `f` continuous on `D`: a feasible `x₀` optimal ⟹
     `{x ∈ D | c x ≤ c x₀ ∧ f x < α} = ∅`; the converse under regularity (no `w` needed there).
   - **[HT, Theorem IX.5]** (perturbation, p. 496): `ε k > 0` on `D`, `sup_D ε k → 0`, `x k` feasible for the
     perturbed problem with the criterion of Theorem IX.4 for it; every cluster point (closed `D`, `f` continuous) is
     optimal. Convexity of `ε k` (assumed by HT) is not needed (doubt 10).
   - **[HT, Proposition IX.13]** (p. 496–497): `D` convex with finitely many extreme points, `f` concave on `D`; for
     all small `ε > 0` the problem with `f x - ε (‖x‖² + 1)` is regular (inner product space). Our proof needs no
     continuity: at a vertex the perturbed value is `≠ α`, elsewhere strict concavity along an open segment.
   - Optional: Proposition IX.9 (PCP ⇔ LRCP, trivial with general sets) and **Proposition IX.11** (edge property) for
     a polytope in standard form: some optimal solution lies on a face `{y ∈ D | support y ⊆ S}` of dimension `≤ 1`,
     with `f = α` there under (c), by the support induction of item 1 with `c v = 0`. If it needs face theory, leave
     it with Proposition IX.10 for M20.

### File `Decomposition.lean`
5. **Projection** ([HT, Section VIII.1], pp. 382–384). `Ω ⊆ E × F`, `g x = inf {d y | (x, y) ∈ Ω}`.
   - **Proposition VIII.1** (convexity part): `D = Prod.fst '' Ω` convex and `g` convex on `D` for convex `Ω`, linear
     (or convex) `d`, `g` bounded below on each fibre. The polyhedral part (projection of a polyhedron is a
     polyhedron, `g` piecewise affine) needs Fourier–Motzkin or Minkowski–Weyl: M20.
   - **Proposition VIII.2** (equivalence of (P) and (H)), any sets, the inner minimum attained;
     **Proposition VIII.3** (a minorant `ψ ≤ f` on `M` gives the lower bound `inf {ψ x + d y | x ∈ M, (x, y) ∈ Ω}`).
6. **Benders cuts and the Pardalos–Rosen bound** ([HT, Sections VIII.4.2, VIII.3.2]).
   - In the library's standard form (`y ≥ 0`, `B *ᵥ y = c - A *ᵥ x`, dual `W = {w | w ᵥ* B ≤ d}` nonempty):
     **Proposition VIII.4** (`g x ≤ t` iff the primal is feasible with value `≤ t`, via `exists_lp_strong_duality`),
     **Propositions VIII.5, VIII.6** (the feasibility cut `(c - A x) ⬝ v ≤ 0` for `v ᵥ* B ≤ 0` and the optimality cut
     `(c - A x) ⬝ w ≤ t` for `w ∈ W` are valid for all of `G = {(x, t) | x ∈ D, g x ≤ t}`), and Proposition VIII.7 in
     the form "`G` is cut out by all such `v` and `w`" (the finite form over vertices and extreme directions of `W`
     needs Minkowski–Weyl: M20). Optional: **Theorem VIII.4** abstractly: cuts drawn from a finite set, each
     violated by the current point and kept afterwards, never repeat, so the method stops.
   - **Lemma VIII.1, Theorem VIII.3, Corollaries VIII.1, VIII.2** (pp. 395–398): `f x = ∑ j, (q j x j - λ j x j² / 2)`,
     `λ j > 0`, `β j > 0`, box `[0, β]`, `φ` the piecewise linear interpolant on `k j` equal cells (define
     `uniformInterp`), `(x̂, ŷ)` minimizing `φ x + d y` over `Ω ⊆ box × F`: `Ψ(x̂, ŷ) - Ψ* ≤ f x̂ - φ x̂ ≤
     ∑ λ j β j² / (8 k j²)` and the range `Δf ≥ ∑ λ j β j² (1 + η j)² / 8`, `η j = min 1 |2 x̄ j / β j - 1|`,
     `x̄ j = q j / λ j`; hence (20) without the normalization (17)–(18); Corollary VIII.1 (`k j = 1`, the bound
     `σ ∈ [1/4, 1]`, `σ = 1/4` if no `x̄ j ∈ (0, β j)`) and Corollary VIII.2 (the choice of `k j`). The cell error is
     `sub_alphaBB_le` with `α = λ/2`, or H's Proposition VII.18 if formalized.
7. **Branch and bound in the nonlinear variables** ([HT, Theorems VIII.1, VIII.2], pp. 387–389; Algorithm VIII.8 for
   concave cost flows). Generic theorem: `X = (ι → ℝ) × F`, nodes `S p = bisectionSet a b p ×ˢ univ`,
   `Ω ⊆ Icc a b ×ˢ univ`, objective `f x + g y` with `f` continuous on the box and a box relaxation `R`
   (`IsBoxRelaxation f a b R ω`, `ω → 0`), bound `β p = sInf ((fun z ↦ R (bisectionTree a b p) z.1 + g z.2) '' (S p ∩
   Ω))`, evaluated points = minimizers of the relaxed node problems. Then the run is consistent in HT's sense
   (`IsConsistentRun`: gap `≤ ω (diam)` at the evaluated point, nested boxes shrink), so the incumbent tends to
   `inf Ω`, cluster points of incumbent points are optimal for closed `Ω`, and the `ε`-test holds after finitely many
   steps (`exists_incumbent_sub_bound_le_of_isConsistentRun`). No exhaustiveness in `y` is needed. Instances: separable
   concave `f` with secants (Theorem VIII.2; take H's relaxation or `convexEnvelope_pi_Icc_sum` with the gap from
   uniform continuity), McCormick, αBB. Theorem VIII.1 (simplicial) optional via `SimplicialBranchAndBound`.

## Non-vacuity (`verify/NonVacuity.lean`)
Item 1 on an unbounded polyhedron (e.g. `f x = min (x 0) 1` on `{x ∈ ℝ²₊ | x 0 - x 1 = 0}`, minimum at the vertex
`0`); Proposition IX.1 with an unbounded `Y`; Proposition IX.2 with `F x y = -4 (x - 1/2)(y - 1/2) + x/2` on `[0, 1]²`
(`(1, 1)`: unique best response, local but not global, the global minimum `-1` is at `(0, 0)`); Proposition IX.4
with `J = ℕ`, `r j t = t / (j + 1)`, `s = 0`; the LCP `M = 1`, `q = (-1, 1)` (solution `(1, 0)`, a vertex; MIP
witness `α = 1`, `y = z = (1, 0)`); Theorem IX.4 for `D = [0, 1]`, `c x = -x`, `f x = x (2 - x)`, `α = 3/4` (optimum
`1/2`, `w = 1`); a non-regular LRCP made regular by Proposition IX.13 (`f x = min x (2 - x)` on `[0, 2]`, `α = 0`);
the Pardalos–Rosen bound for `f t = -t²/2` on `[0, 1]` (`σ = 1/4`); the branch and bound theorem on a small concrete
`Ω` with a run from `isRun_bestFirstPruned`.

## Left out (record in ROADMAP with reasons)
- Network flows (Section VIII.5: Propositions VIII.8–VIII.12, Theorem VIII.6, the SUCF decomposition): needs directed
  graphs, flows, spanning forests and total unimodularity. Mathlib has `Quiver`/`Digraph` only; open PR #43017 defines
  network flows on quivers (NNReal capacities). Revisit when it is merged.
- Polyhedrality statements (Proposition VIII.1 polyhedral part, VIII.7 finite form, Corollary VIII.3, Proposition
  IX.10, Corollary IX.3): Minkowski–Weyl and projections of polyhedra, M20.
- Algorithms with cone splitting (Algorithms IX.3, IX.6, IX.7, IX.9, IX.9*, VIII.7; Theorems IX.2, IX.3, IX.7*, IX.8,
  VIII.5, Lemmas IX.1–IX.4, Proposition IX.7, IX.15): after package H (normal conical subdivision). Polyhedral
  annexation and cutting (Algorithms IX.1, IX.2, IX.5, Theorem IX.1, Proposition IX.3, IX.14): after package G.
  Edge search (Theorems IX.6, IX.7), outer approximation for BLP (Algorithm IX.4), Rosen–Pardalos MIP algorithm,
  decomposition by outer approximation with restarts (Algorithm VIII.7), Proposition VIII.8 (integral bound).

## Check in the book (possible findings; verify on the page images before recording in FINDINGS.md)
1. p. 384: the proof of Proposition VIII.3 cites "Proposition VII.2" for VIII.2 (seen on the image).
2. pp. 396–397: Lemma VIII.1 is printed as "Lemma VII.1" (clashing with Chapter VII's Lemma VII.1), its statement is
   truncated ("If ≥ 1/8 λ₁β₁² Σ ρⱼ(1+ηⱼ)²", the `Δf` is missing), and Theorem VIII.3's proof cites "Lemma VII.1".
3. p. 431: the proof of Proposition VIII.12 cites Proposition VIII.10 for the concavity of `F₁`; VIII.11 is meant.
4. p. 430: the proof of Proposition VIII.11 takes a minimizer without showing the infimum is attained (true by
   [R, Corollary 32.3.4] since `f_a ≥ 0`).
5. pp. 408–410: (28) and the proof of Corollary VIII.3 (`x + λz ∈ G` for `(x, t) + λ(z, s)`); check the images.
6. p. 450: the proof of Proposition IX.2 replaces `min_Y` by `min_{V(Y)}` near `x̄`, valid for bounded `Y`; for
   unbounded polyhedral `Y` the statement still holds (extreme directions), but the proof does not show it.
7. p. 463: Proposition IX.4 is stated for any `x⁰ ∈ ℝⁿ`; if `f(x⁰) = -∞` it fails (`J = ℕ`, `r j = j`, `s = 0`,
   `n = 1`, `x⁰ = -1`, `u = 1`: `p(u) = 0` but `f(x⁰) = -∞`). Missing hypothesis `x⁰ ∈ dom f`. Formalize the
   counterexample.
8. p. 485: Proposition IX.8's proof takes `α = 1 / max {xᵢ, Mᵢx + qᵢ}`, which violates `α ≤ 1` when the maximum is
   `< 1` (use `min 1 (…)`); the assumption "`qᵢ < 0` for some `i`" and optimality of `(ᾱ, ȳ, z̄)` are not needed.
9. Cross-references in Section IX.3: Theorem IX.6's proof (p. 503) and p. 501 cite "Theorem IX.1" for the criterion
   of Theorem IX.4; p. 500 cites "Proposition IX.4" for the regularization of Proposition IX.13; pp. 510–511 write
   "Proposition X.15", "Algorithm X.9" for IX.15, IX.9 (check images); two theorems are numbered IX.7 and IX.7*.
10. p. 496: Theorem IX.5 assumes `εₖ` convex, the proof does not use it; "max {εₖ(x): x ∈ D}" presumes compactness.
11. p. 492: (LRCP) is `f ≤ α`, the text works with `D \ int G`, `G = {f ≥ α}`; they agree for continuous concave `f`
    when `α < sup f` (given by (27)). State with `{f ≤ α}` and say so.
12. Proposition IX.6 (p. 470) is called "immediate" but needs the minimum principle on unbounded line-free sets.

Files: `SpecialConcaveProblems.lean`, `Decomposition.lean`. Mathlib search terms (2026-12-15: no open PR on linear
complementarity, complementarity, bilinear program, parametric linear, Benders; #43017 network flows; optlib has
nothing; ReasBook default branch nothing on complementarity, other terms not searched (rate limit): re-check).
Finish as in the common brief; tick item M18-I in ROADMAP.
