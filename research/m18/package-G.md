# Package M18-G: cutting and successive approximation methods for concave minimization

Read `research/m18/common-brief.md` first; its rules apply. Source: Horst–Tuy (PDF in `<local copies of the reference books>/`;
PDF page = printed page + 13 in Chapters III–VI): Section III.3 (pp. 99–104), Chapter V (pp. 181–224), Chapter VI
(pp. 225–293). The text layer has OCR errors (formulas are often missing): read the page images for every statement
you formalize. Every number below was checked against the page. Tuy (1964), Falk–Hoffman (1976), Konno (1976),
Jacobsen (1981) are cited through [HT] only, unless you find a public version; say so in the docstrings.

## Existing API (reuse; do not reprove)
- `ConcavityCuts.lean`: `IsValidCut γ f D L` (`∀ x ∈ D, f x < γ → 0 ≤ L x`), `IsValidCut.mono`,
  `Convex.add_sum_smul_mem`, `ConcaveOn.le_apply_add_sum_smul` (`…_of_lt_one` for `θᵢ = +∞`),
  `one_lt_sum_repr_div_of_lt` (strict form), `isValidCut_concavityCut` (basis `b` of edge directions),
  `isValidCut_concavityCut_of_recession`, `isValidCut_of_le_apply` ([HT, Proposition III.1], any finite family
  `u`, functional `π`). The cone coordinates there (`b.repr (x - x₀)`) are the "standard form with respect to `x⁰`"
  of [HT, Section V.1] (`x⁰ = 0`, `D ⊆ ℝⁿ₊`); state the new results in the same coordinates.
- `ConcaveMinimization.lean`: `ConcaveOn.exists_mem_isMinOn_convexHull` (minimum at a point of a finite `s`),
  `ConcaveOn.exists_mem_extremePoints_isMinOn`, `convexEnvelope`, `isGLB_convexEnvelope_convexHull` and
  `exists_convexEnvelope_convexHull_eq_sum_mul` ([HT, Theorem IV.6], Falk–Hoffman: the envelope of a concave `f` on
  `conv (range v)` is the least `∑ wᵢ f (vᵢ)` over representations; this is [HT, Proposition VI.7]),
  `convexEnvelope_le_convexEnvelope_of_subset`, `convexEnvelope_pi_Icc_sum`, `mem_convexHull_range_iff_exists_sum_smul`.
- `OuterApproximation.lean`: `IsOuterApproxSeq` and its API (`antitone`, `subset`, `le_of_mem`, `monotone_apply`),
  `isMinOn_of_mapClusterPt_supportingHyperplane` (this is Step 2 of [HT, Algorithm VI.2] with `w = x⁰`),
  `exists_norm_le_of_hasSubgradientAt`.
- `McCormick.lean`: `convexHull_extremePoints_convexHull`, `exists_mem_extremePoints_isMinOn_convexHull_prod`;
  `BasicFeasible.lean`: `mem_extremePoints_lp_iff`, `finite_extremePoints_lp` (vertices of `{x ≥ 0, A x = b}`);
  `Recession.lean`: `recessionCone`, `ConvexFun.recessionFunction_le_coe_iff_of_le` (one route to Proposition VI.1).
- Mathlib: `extremePoints_convexHull_subset`, `ConcaveOn.convex_ge`, `ConcaveOn.continuousOn` (open sets, finite
  dimension), `QuasiconcaveOn`, `Metric.infDist`, `Set.Finite`.
Finiteness arguments: model a polytope as `convexHull ℝ s` with `s` finite (its extreme points lie in `s`), or as the
standard-form set of `BasicFeasible.lean`; do not build an H-representation theory (that is M20).

## Content, in priority order

File 1, `ConcaveCuttingMethods.lean` ([HT, Section III.3, Chapter V]):
1. **Convergence of cutting procedures** (left out of `ConcavityCuts.lean`): [HT, Lemma III.2] (bounded convergence
   principle) in a proper metric space: if `x` is bounded and `x k ∈ L h` for all `h < k` (form (18)), then
   `infDist (x k) (L k) → 0`; also the form (19) (`x k ∈ L h` for all `h > k`). [HT, Theorem III.2] and
   [HT, Corollary III.2] in a finite-dimensional real inner product space, in the positive form: for bounded `x` with
   `1 ≤ ⟪π h, x k - x h⟫` for all `h < k` (every point satisfies the earlier cuts `π h (x - x h) ≥ 1`), the cut
   normals blow up, `Tendsto (fun k ↦ ‖π k‖) atTop atTop`; hence no such sequence has a bounded subsequence of `π`.
   (HT's "the procedure is finite" is this contrapositive; state it so and say so.)
2. **Sufficient condition for global optimality** [HT, Theorem V.1]: with all `θᵢ` finite, any `π` solving (6)
   gives the strict inequality (7) `π (x - x⁰) > 1` for `x ∈ D`, `f x < γ`; if `π (x - x⁰) ≤ 1` on `D` ((8)), then
   `x⁰` minimizes `f` on `D` (`γ = f x⁰`). Derive from the library's lemmas; only the strict form for a general
   family `u` is new (`isValidCut_of_le_apply` gives `≥ 1`).
3. **Finiteness of the pure cutting algorithm** [HT, Theorem V.2], as two run statements: (a) a cycle (incumbent
   value `γ` fixed, `x k ∈ D`, `γ ≤ f (x k)`, `x k` satisfies all earlier cuts, cuts `γ`-valid) with `‖π k‖ ≤ C`
   cannot be infinite, from item 1; (b) across cycles, a point that is an extreme point of `D ∩ ⋂ cuts` and satisfies
   every cut strictly is an extreme point of `D` (new general lemma: `x ∈ extremePoints (D ∩ C)`, `x ∈ interior C`,
   or `C` a finite intersection of half-spaces strict at `x` ⇒ `x ∈ extremePoints D`; Mathlib has no such lemma),
   so the improved incumbents are distinct vertices of `D` and there are finitely many cycles when `D` has finitely
   many extreme points. Define a predicate `IsCuttingCycle f D γ π x : Prop` (structure with those fields); no
   algorithmic objects (LP pivots, "local minimizer vertex") beyond what the proof needs.
   The core of [HT, Theorem V.3] (facial cuts) follows from (a) applied to the concavity-cut steps alone: by item 1
   only finitely many steps of a cycle can have `‖π k‖ ≤ C`; state this as a remark or a one-line corollary.
4. **Deep cuts** ([HT, Section V.4.1], `F : E → E → ℝ`, `M (t) = {x ∈ D | ∑ xᵢ / tᵢ ≥ 1}`, `Δ (t)` with `≤ 1`):
   - [HT, Theorem V.4] in the infimum-free form: for every `v ∈ M (t)` let `F (·, v)` be concave, `α ≤ F (tᵢ eᵢ, v)`
     ((39)) and `α ≤ F (sᵢ eᵢ, v)` with `t ≤ s` (any `s`, not only HT's maximal `t*`); if `F (x, x) = f x` on `D`
     and `∑ xᵢ / tᵢ ≥ 1` is `α`-valid, then `∑ xᵢ / sᵢ ≥ 1` is `α`-valid. Key lemma: a point `x ≥ 0` with
     `∑ xᵢ / tᵢ ≥ 1 ≥ ∑ xᵢ / sᵢ` is a convex combination of the points `tᵢ eᵢ`, `sᵢ eᵢ` (choose `μ` with
     `(1 - μ) ∑ xᵢ/tᵢ + μ ∑ xᵢ/sᵢ = 1` and `1/rᵢ = (1 - μ)/tᵢ + μ/sᵢ`). Neither (33), nor affinity in `v`, nor
     continuity is used: record as weaker hypotheses in `FINDINGS.md`. State it in basis coordinates like
     `isValidCut_concavityCut`.
   - [HT, Proposition V.6] (`Φₜ` concave, same minimum as `f` on `M (t)`), [HT, Corollary V.1] (with `yⁱ` a minimizer
     of `F (θᵢ eᵢ, ·)` on `M (θ)` and `f (yⁱ) ≥ α`, (39) holds for `t = θ`), [HT, Proposition V.7]
     (`x ↦ F (x, x)` is `QuasiconcaveOn ℝ univ` under (33), (34)).
   - [HT, Proposition V.8]: `F (u, v) = ⟪p, u⟫ + ⟪p, v⟫ - ⟪u, C v⟫` for `f x = 2 ⟪p, x⟫ - ⟪x, C x⟫`, `C` symmetric
     positive semidefinite (continuous linear map, `IsPositive`, or a matrix: choose what `QuadraticProgramming.lean`
     uses), satisfies (32)–(34); strict (50) for positive definite `C`.
   - [HT, Proposition V.9] (`θᵢ` is the larger root of `2 pᵢ λ - cᵢᵢ λ² = α`) only under `cᵢᵢ > 0` (see doubts).
   - The bilinear programming cut ([HT, Section V.4.3], (54)–(56)): `Φ₀ x = inf_{v ∈ D} F (x, v) ≤ f x` on `D`, so a
     valid cut for `(Φ₀, D)` is valid for `(f, D)`; the general lemma is `IsValidCut.of_le` (`g ≤ f` on `D`).
5. Optional: [HT, Proposition V.4] (a facial cut excludes no vertex), from `mem_extremePoints_lp_iff`: a vertex of
   `{x ≥ 0, A x = b}`, `A : Matrix m n ℝ`, has at least `n - m` zero coordinates (support columns independent).

File 2, `ConcaveSuccessiveApproximation.lean` ([HT, Chapter VI]):
6. **Concave functions along half-lines**: [HT, Proposition VI.1] in the strong form its proof gives: `f` concave
   (and continuous, e.g. on a finite-dimensional space) bounded below on one half-line in direction `y` ⇒
   `f x ≤ f (x + λ y)` for all `x`, `λ ≥ 0` (elementary proof: `x + λy` is a convex combination of a point near `x`
   and `x⁰ + (λ/s) y`; let `s → 0`); the companion: concave on a half-line with a value below the value at its origin
   ⇒ unbounded below there. [HT, Corollary VI.1] in generator form: on `convexHull ℝ V + cone U` (`V`, `U` finite,
   `V` nonempty) a concave `f` is unbounded below along some `u ∈ U` or attains its minimum at a point of `V`
   (reuse `ConcaveOn.exists_mem_isMinOn_convexHull`). [HT, Proposition VI.2] (general closed convex `M`, Rockafellar
   Theorem 32.3) is left out.
7. **Falk–Hoffman** [HT, Theorem VI.4]: the optimality certificate (29)–(30) (if `x = ∑ λⱼ vʲ`, `λ` optimal for the
   relaxed problem of [HT, Proposition VI.7], minimizes the envelope over `D ⊆ conv (range v)`, and every `vʲ` with
   `λⱼ > 0` lies in `D`, then each of them minimizes `f` on `D`), and the termination bound: in a run where each
   step adds a constraint violated by a vertex (or iterate), the added indices are distinct, so at most `m` steps
   ([HT, Theorem VI.4]; the same counting is [HT, Theorem VI.1] for Algorithm VI.1). One small run predicate serves
   both; the unbounded-direction steps of Algorithm VI.1 via item 6.
8. **Polyhedral annexation** ([HT, Section VI.2]): the annexation step (19) `P k+1 = conv (P k ∪ {z k})` with `z k`
   the `G`-extension of `y k ∈ D \ P k` keeps `P k ⊆ G` for convex `G` with `0 ∈ P k` and puts `y k` into
   `P (k+1)`; with `y k` extreme points of `D` (finite), the procedure stops ([HT, Section VI.2.2], the finiteness
   argument before Definition VI.1), and `D ⊆ P h ⊆ G` certifies `min f ≥ α` on `D` for `G = {f ≥ α}`;
   [HT, Proposition VI.4] (a facet `v` with `max v(D) > 1` gives `y ∈ D \ P`; trivial for `P = K₀ ∩ ⋂ {v x ≤ 1}`);
   [HT, Theorem VI.3] (finitely many cycles: each restart cuts with a concavity cut and the new incumbent is a vertex
   of `D`, reuse item 3 (b)). Left out: [HT, Proposition VI.5, Corollary VI.2] (transversal facets ↔ vertices of the
   polar; needs facets of polytopes, M20) and the vertex enumeration of Section II.4.2.
9. **Concave polyhedral underestimation** ([HT, Section VI.4]): define `concaveInterpolant f v x`, for `v : ι → E`
   finite, as `sSup {∑ wᵢ f (vᵢ) | w ∈ stdSimplex, ∑ wᵢ • vᵢ = x}` (the function with hypograph the trunk
   `conv Z - Γ`; mirror `isGLB_convexEnvelope_convexHull`, which is the infimum of the same sums). Prove
   [HT, Proposition VI.10]: concave on `conv (range v)`, `≤ f` there and `= f` at the `vᵢ` for `f` concave on the hull,
   the least concave function with these values; monotone in the point set. [HT, Theorem VI.5]: in a run with
   `x k` minimizing the interpolant of `X k` over `D` and `X (k+1) = insert (x k) (X k)`, if the bound is not yet
   tight then `x k ∉ X k`, so with `x k` extreme points of `D` the run stops; [HT, Proposition VI.14] (separable
   `f = ∑ fⱼ (xⱼ)` on a box, one-dimensional grids) by the same counting.
10. Optional, in this order: [HT, Lemma VI.2] with [HT, Lemma VI.1] (boundedness of the iterates of Algorithm VI.2 for
   concave `f` with a bounded level set; with `isMinOn_of_mapClusterPt_supportingHyperplane` this gives the bounded
   part of [HT, Theorem VI.2]; mind the doubt below), [HT, Proposition VI.13] (the interpolant equals the infimum of
   the affine majorants on `X`, by LP duality, `LinearProgramming.lean`), [HT, Proposition VI.6] (accuracy of
   annexation), Rosen's bounds [HT, Lemma VI.4, Propositions VI.8, VI.9].

## Leave out (say so in ROADMAP)
- To package H ([HT, Chapter VII]): the partition of a cone with respect to a point ([HT, Section V.3.1]), the cut
  and split Algorithm V.3 and Jacobsen's [HT, Proposition V.5] (its proof uses Lemma III.2 from item 1; give it to H
  as a reuse point), the reading of annexation as cut and split ([HT, Section VI.2.5 (iii)]).
- Extreme faces and Procedure I ([HT, Section V.2.2], Propositions V.2, V.3: simplex tableaux), the `(δ, N)` device of
  Algorithm V.2, parametric LP for `qₕ` and for `tᵢ` ([HT, Proposition V.10]), Konno's method (no convergence
  theorem in [HT]), constraint dropping ([HT, Proposition VI.3]), the unbounded part of [HT, Theorem VI.2]
  (Lemma VI.3), the extensions of Section VI.2.6, Propositions VI.11, VI.12, Corollary VI.3 (facets of trunks),
  Proposition V.1 (extension of concave functions; Rockafellar 25.5).

## Check in the book (possible findings; verify on the page images, then record in `FINDINGS.md` if confirmed)
- [HT, Proposition V.9] (p. 219): "`cᵢᵢ > 0`" is claimed for a positive semidefinite `C`; it fails for `cᵢᵢ = 0`
  (then `f (λ eᵢ) = 2 pᵢ λ ≥ 0 > α` for all `λ ≥ 0`, `θᵢ = +∞`, and (52) has no positive root). True for positive
  definite `C`.
- [HT, Proposition V.5] (p. 210, Jacobsen): (a) "the distance from `0` to `Hⱼ`, `1/‖eQⱼ⁻¹‖`, is bounded below because
  `Lⱼ` contains the polytope spanned by `0`, `z⁰ⁱ`, `ω̂⁰`" does not follow when that polytope has no interior point near
  `0` in all directions (`Lⱼ ⊇ P` bounds only the positive part of the normal; e.g. generators `(1, 0.01)`,
  `(2, 0.03)` give normal `(2, -100)`); a fix is to take `x*` in the interior of `D` (possible as `int D ≠ ∅` and `f`
  is continuous); (b) "`ω̂ʲ ∈ Lᵢ` for all `i > j`" follows from the hypothesis only for `i` after the children of
  `Qⱼ`; (c) `‖x* - yʲ‖ ≤ ‖yʲ‖ δ d (x*, Lⱼ)` should read `/ δ`. For package H.
- [HT, Theorem V.3] (p. 199): the proof invokes "Theorem V.2" where Corollary III.2 (finiteness of one cycle) is
  meant. Slip only.
- [HT, Lemma VI.2] (p. 238): "since `f (x^{k_q}) < f (x⁰)`" is not justified (only `≤` holds); with `{f = α}` bounded
  for `α < f (x⁰)` the strict inequality holds for large `‖x^k‖` in dimension `≥ 2`, but in dimension `1` and for
  constant `f` (`{f = α} = ∅` is bounded) the hypothesis of Theorem VI.2 does not give bounded upper level sets.
  Decide whether the lemma needs "`{f ≥ α}` bounded"; formalize it under the hypothesis that makes the proof work and
  record the gap.
- [HT, Proposition VI.6] (p. 266): `max d(x, Pₖ) ≤ ρₖ max (μ(v) - 1)` fails when `D` lies inside `Pₖ` with all
  `μ(v) < 1` (left side `0`, right side negative); it holds in its context (`Pₖ ⊆ G ⊆ D`, Section VI.2.6 (iii), so
  `μ(v) ≥ 1`) or with `max (0, ·)`.
- [HT, Theorem V.4] (p. 213): `t*ᵢ = max {τ : Φₜ(τ eⁱ) ≥ α}` may be `+∞`; the statement works for any `s ≥ t` with
  (39) at `s` (item 4). Also check the OCR-garbled hypotheses of Proposition V.2 (p. 193) if you do item 5.
- [HT, Theorem VI.5] (p. 280): "`φₖ ≤ φₕ`, hence `Xₖ ≠ Xₕ`" proves less than needed; the argument is `xᵏ ∉ Xₖ ⊇
  {xʰ : h < k}`. Slip only.

## Non-vacuity
`verify/NonVacuity.lean`: (1) Theorem V.4 strictly deeper than the concavity cut: `f x = 2 (x₀ + x₁) - (x₀² + x₁²)`,
`F (u, v) = ∑ uᵢ + ∑ vᵢ - ⟪u, v⟫`, `D = [0, 5/2]²`, `x⁰ = 0`, `α = -3`: `θ = (3, 3)`, `M (θ)` has vertices
`(5/2, 1/2)`, `(1/2, 5/2)`, `(5/2, 5/2)`, (39) holds at `s = (4, 4)`, so `x₀/4 + x₁/4 ≥ 1` is `(-3)`-valid (check
the numbers); (2) Proposition V.8 for this `F`; (3) Falk–Hoffman on `D = [0, 1]`, `f = -x²`, simplex `[0, 1]`
(certificate at the vertex `1`); (4) the concave interpolant of `-x²` on `{0, 1/2, 1}` at `1/4` (value `-1/8`);
(5) Corollary VI.1 for `min x 1` on `[0, ∞) = conv {0} + cone {1}` (minimum at `0`); (6) a two-step annexation run
or a cutting cycle on a triangle in `ℝ²` (any small data that satisfies the run predicates).

Files: `ConcaveCuttingMethods.lean`, `ConcaveSuccessiveApproximation.lean` (names may change; if a file grows past
~1200 lines, stop after item 8 and record the rest). Mathlib search terms: concave minimization, cutting plane,
polyhedral annexation, outer approximation, polytope, facet, recession cone. Searched 2026-12-15: no Mathlib PR (open
or closed) on concave minimization, cutting planes, polyhedral annexation or outer approximation; open PRs #45046
(faces of sets) and #43262 (extreme points in convex spaces) are infrastructure only, merged #42647 defines
polytopes in convex spaces, merged #27292 the asymptotic cone (in the pin, used by `Recession.lean`). optlib (code
search "concave", "cutting plane") and ReasBook ("concave minimization", "polyhedral annexation", "outer
approximation") have nothing on the topic. Finish as in the common brief; tick item M18-G in ROADMAP.
