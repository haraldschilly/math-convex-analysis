# Survey for M26: Clarke's calculus for sets and vector maps

Survey by a Claude agent, 2026-12-27. The library was read at commit `9d0e6e8`, Mathlib at the pin `affbfc3` (2026-12-25). Statements on
other projects come from reading their sources, not from building them. No Lean was run: drafts are not type-checked, sizes are estimates,
and the proof sketches and the points in Section 7 are hand arguments to be confirmed in Lean. Nothing here is claimed as new. [Clarke] is
the 1983 edition; the 1990 reprint was not available.

**In short.** The multiplier rule [Clarke, Theorem 6.1.1] has a short route in Banach spaces from what the library already has: Ekeland's
principle, `clarkeDeriv` and its semicontinuity. The max rule over infinite families, on which the book's proof rests, is not needed. The
same argument gives metric regularity of nonsmooth constraint systems. Tangent and normal cones, generalized Jacobians and the Lipschitz
inverse function theorem exist in PaperLib and OptimizationDynamics (Apache-2.0). We did not find the multiplier rule with Lipschitz
equality constraints and a closed set in any other project.

## 1. What the library has

| Topic | Where | Generality |
|---|---|---|
| `clarkeDeriv f x v : EReal`: sublinearity, sums, chain rule with a strictly differentiable inner map, semicontinuity in `x` | `ClarkeDeriv.lean` | real normed spaces; many results for every `f` |
| Regular functions, finite maxima | `ClarkeRegular.lean` | real normed spaces |
| `clarkeSubdifferentialDual`: max formula, Fermat, sum and chain rules, Lebourg, closed graph | `ClarkeBanach.lean` | real normed spaces, dual; **max rule only `⊇`, for regular functions** |
| `clarkeSubdifferential`, the same through the Riesz map, max rule `⊆` | `Clarke.lean` | Hilbert spaces |
| `∂_C f x` as the convex hull of limits of gradients, for every null set | `ClarkeGradientLimits.lean` | finite dimension, real-valued `f` |
| Fréchet and limiting subdifferentials, `∂_C = conv ∂_L` | `LimitingSubdifferential.lean`, `LimitingCalculus.lean` | Hilbert spaces, `EReal`; equality in finite dimension, Lipschitz `f` |
| Conservative Jacobians `IsConservativeMap` | `ConservativeField.lean` | set-valued, finite dimension for the main results |
| Ekeland's principle in all usual forms | `Ekeland.lean` | complete metric spaces, `ℝ` and `EReal` |
| `normalCone C x` for convex sets, empty outside `C` | `Subgradient.lean` | Hilbert spaces |
| KKT points, LICQ, MFCQ, Abadie, `linearizedCone`; tangent cone is Mathlib's `posTangentConeAt` | `NonlinearProgramming.lean` | Hilbert spaces, differentiable data, `c i ≥ 0`, no abstract set |
| Multipliers under Slater, subgradients of the convex value function | `KKT.lean` | convex data, `g i ≤ 0`, abstract convex set |
| Exact `ℓ¹` penalties | `PenaltyMethods.lean`, `MeritFunctions.lean` | smooth data, LICQ and a KKT point |
| Multipliers as derivatives of the local value | `Sensitivity.lean` | smooth data, LICQ, strict complementarity, second order |

**Not in the library** (text search): Fritz John conditions (`ROADMAP.md` lists the convex case [Beck, Lemma 3.76, Theorem 3.77] as a gap),
semismooth functions and semismooth Newton methods, metric regularity and calmness as notions (`EquilibriumNetwork.lean` has one estimate of
this kind), tangent and normal cones of nonconvex sets, generalized Jacobians, exact penalization for nonsmooth data.

For `f` that is not locally Lipschitz, the library's `∂_C` is the polar of the raw `f°` and can be larger than Clarke's set, which is
defined by the normal cone of the epigraph. M26 must not mix the two (Section 4).

## 2. What others have

### Mathlib
- **At the pin:** `tangentConeAt`, `posTangentConeAt` with many lemmas (`Analysis/Calculus/TangentCone/*`); Lagrange multipliers for
  strictly differentiable equality constraints (`LagrangeMultipliers.lean`, whose to-do list names Karush–Kuhn–Tucker); Rademacher's theorem
  for vector-valued maps in finite dimension, with integration by parts `LipschitzWith.integral_lineDeriv_mul_eq`; inverse theorems for maps
  close to a linear one; `Metric.infDist`.
- **Not there:** Ekeland's principle, Clarke's calculus, limiting normals, metric regularity, the Lyusternik–Graves theorem.
- **Open pull requests** (searched 2026-12-27): none on Clarke, normal cones, Ekeland, metric regularity, limiting subdifferentials or a
  Lipschitz inverse theorem. Related: #47054 (Caristi), #47793 (Bartle–Graves), #47864 and #45868 (subgradients of convex functions).
  Nothing in M26 has to wait for them.

### Lean projects

| Project, commit | License | Content relevant here | Use |
|---|---|---|---|
| `google-deepmind/formal-papers` (PaperLib) a83cc06 | Apache-2.0 | `Optimization/VariationalAnalysis/`: `BanachClarke` (tangent cone by the distance function, dual normal cone, exact penalization, intersection with a sublevel set under a Slater condition), `HilbertClarke` (tangent cone by neighborhoods), `ClarkeNormalCalculus` (sublevel sets, intersections; finite dimension), `ClarkeJacobian`, `ClarkeMeanValueExt`, `ClarkeInverse`, `RobinsonUrsescu`, `MordukhovichCriterion`, `DistanceSubdiff`; `Optimization/FirstOrder/Semismooth*`; `Optimization/NonlinearProgramming/{FritzJohn,ExactPenalty,MFCQ}` (smooth) | **adapt** single proofs in A, D, E; compare statements |
| `phierhager/OptimizationDynamics` 2cfec3a | Apache-2.0 | `Foundations/Analysis/Calculus/`: `ClarkeGeometry`, `ClarkeConstraints` (both adapted from PaperLib), `ClarkeJacobian` (scalarization, semicontinuity, chain rule), `ClarkeInverse`; `VI/KKT/ClarkeEqIneq`; `Prox/{CalmnessAndErrorBounds,MetricRegularityCoderivative}`; `OptimalControl/RadonFritzJohn` | **adapt** single proofs in E; name PaperLib as well where the file does |
| `TauCetiProject/TauCeti` cfcbe3f | Apache-2.0 | `Analysis/Calculus/Clarke/*` (functions only: gradient formula, chain, max and sum rules, Lebourg), `Analysis/Calculus/LimitingNormalCone`, `Topology/MetricSpace/{Ekeland,MetricRegularity,LyusternikGraves}` | use its form of metric regularity (`infEDist`); compare |
| `TauCetiProject/TauCetiRoadmap` 6bce0bb | Apache-2.0 | plan "VariationalAnalysisAndMetricRegularity": Robinson–Ursescu open, limiting normals and coderivatives not begun according to its status file | direction only |
| `bernalde/complete-retained-library` 59c355e | Apache-2.0 | `Chapter02Clarke*`: directional derivative and applications to cutting planes | none |
| `optpku/ReasBook`, branch `book/sun-yuan-optimization-theory-methods-v4.30.0`, d40086e | Apache-2.0 | Fritz John rule (`Theorem_8_2_16`), **with `sorry`**; Clarke's gradient and Fermat's rule (`Chapter14`) | none |
| `optsuite/optlib` af1328b | Apache-2.0 | smooth KKT conditions (`Optimality/Constrained_Problem`) | none |

What the closest results assume:
- `exists_clarke_kkt_finset_of_isLocalMinOn` (OptimizationDynamics): finitely many Lipschitz inequalities and a set, in normed spaces, under
  a Slater condition; no equalities.
- `exists_clarke_eq_ineq_kkt_of_isLocalMinOn` (the same project): in addition equalities that are strictly differentiable with independent
  derivatives; no set.
- `robinsonUrsescu_metric_regularity` (PaperLib): closed convex graph, Banach spaces.
- `clarkeNormalCone_inter_subset` (PaperLib): closed sets in finite dimension, `(-N₁) ∩ N₂ ⊆ {0}`.
- `LocallyLipschitzAt.clarke_inverse_function` (PaperLib), `clarke_inverse_function` (OptimizationDynamics): [Clarke, Theorem 7.1.1].

We found no project with the independence of the generalized Jacobian from null sets.

## 3. What is missing, by use

| Priority | Results of [Clarke] | Used by |
|---|---|---|
| 1 | tangent and normal cones 2.4.1–2.4.5, exact penalization 2.4.3 with its corollary, convex sets 2.4.4 | everything below; stationarity over nonconvex sets |
| 2 | multiplier rule 6.1.1, separated form, Pareto points 6.1.3, constraint qualifications 6.3.1 | Fritz John ([Beck, Theorem 3.77] for convex data), nonsmooth and minimax problems, qualifications with equalities |
| 3 | calmness 6.4.1–6.4.4, solvability of perturbed constraints 6.6.1, Corollary 1 of 6.5.2, Robinson–Ursescu 6.3.2 | exact penalties, error bounds, sensitivity; M25 |
| 4 | generalized Jacobian 2.6.1–2.6.6, inverse and implicit functions 7.1 | equilibrium networks and backpropagation (`ROADMAP.md` names both gaps), semismooth Newton |
| 5 | sublevel sets 2.4.7, epigraphs 2.4.9, hypertangents 2.4.8, distance functions 2.5.6, 2.5.7, interior 2.5.8, intersections 2.9.8 Corollary 2 | M24; projections onto nonconvex sets |
| 6 | alternate rule 6.2, full formula 6.5.2, second-order bounds 6.6.2–6.6.4 | little in the plan |
| – | integral functionals 2.7, general maxima 2.8, extended calculus 2.9 in full, Chapters 3–5, 7.2–7.8 | dynamic optimization; not planned |

**Banach or finite dimension.** Priorities 1 to 3 need no finite dimension except for compactness of solution sets (6.5.2). Clarke assumes
it also in 6.4.4 and 6.6.1, where Section 5 avoids it. Priority 4 is finite-dimensional because of Rademacher's theorem.

**Limiting normals.** For a closed set in finite dimension, Clarke's tangent cone is the polar of the limiting normal cone [RW, Theorem 6.28
(b)], and his normal cone is its closed convex hull [RW, Exercise 6.38 (a)]. So both can coexist: Clarke's cones are convex, polar to each
other and work in Banach spaces; the limiting ones are smaller and give sharper rules in finite dimension. M26 defines Clarke's cones and
proves one bridge (package D). The limiting normal cone as a notion, its calculus [RW, Theorem 6.42] and coderivatives stay in M24 and M25.
The multiplier rule with limiting normals (for smooth data [RW, Example 10.8]) belongs there too.

## 4. Definitions

**Tangent cone.** Three candidates.
1. By the distance function, as in [Clarke, Section 2.4]: `x ∈ C` and `clarkeDeriv (infDist · C) x v ≤ 0`. Short proofs of convexity and
   closedness. It needs a norm, and `infDist _ ∅ = 0` has to be excluded.
2. By neighborhoods (the regular tangent cone of [RW, Definition 6.25]; in PaperLib with a norm):
   ```lean
   def clarkeTangentCone (C : Set E) (x : E) : Set E :=
     {v | x ∈ closure C ∧ ∀ V ∈ 𝓝 v, ∀ᶠ p : E × ℝ in 𝓝[C] x ×ˢ 𝓝[>] 0, ∃ w ∈ V, p.1 + p.2 • w ∈ C}
   ```
   It makes sense in topological vector spaces, does not depend on the norm, and resembles Mathlib's `tangentConeAt`.
3. By sequences [Clarke, Theorem 2.4.5].

*Recommendation:* definition 2, and as theorems its equivalence with 1 for `x ∈ closure C` and with 3 for `x ∈ C` in normed spaces. Without
the guard the filter is trivial for `x ∉ closure C` and the cone would be everything; with it,
`clarkeTangentCone C x ⊆ posTangentConeAt C x` holds for all `x`.

**Normal cone.** `clarkeNormalConeDual C x = {ξ : StrongDual ℝ E | x ∈ C ∧ ∀ v ∈ clarkeTangentCone C x, ξ v ≤ 0}`, and `clarkeNormalCone` in
Hilbert spaces through the Riesz map, as for `clarkeSubdifferentialDual` and `clarkeSubdifferential`. The guard `x ∈ C` matches the
library's `normalCone`. To prove: equality with `normalCone` for convex `C`; equality with the weak-* closed cone generated by
`∂_C (infDist · C) x` [Clarke, Proposition 2.4.2]. A set is regular at `x` if `clarkeTangentCone C x = posTangentConeAt C x`.

**Extended-valued functions.** No new subdifferential in M26. If M24 needs Clarke's subgradients of `EReal`-valued functions, they should be
defined there by the normal cone of the epigraph [RW, Theorem 8.49], with a theorem that for Lipschitz functions they agree with
`clarkeSubdifferentialDual`. Package D prepares this with [Clarke, Theorem 2.4.9].

**Generalized Jacobian.** In finite dimension, with a set `S` of excluded points as in `gradientLimits`:
```lean
def jacobianLimits (F : E → G) (x : E) (S : Set E) : Set (E →L[ℝ] G) :=
  {A | ∃ y : ℕ → E, (∀ k, y k ∉ S ∧ DifferentiableAt ℝ F (y k)) ∧ Tendsto y atTop (𝓝 x) ∧
    Tendsto (fun k ↦ fderiv ℝ F (y k)) atTop (𝓝 A)}
def clarkeJacobian (F : E → G) (x : E) : Set (E →L[ℝ] G) := convexHull ℝ (jacobianLimits F x ∅)
```
The alternative, all `A` with `w ∘ A ∈ ∂_C (w ∘ F) x` for every functional `w` (the "plenary" hull), exists in Banach spaces but is larger,
so the chain rule and the inverse theorem become weaker. *Recommendation:* the convex hull of limits. To prove: for real-valued `F` it is
`clarkeSubdifferentialDual`; scalarization `∂_C (w ∘ F) x = {w ∘ A | A ∈ clarkeJacobian F x}`; independence of null sets (Section 5).

**Calmness.** Clarke calls a *problem* calm at a solution (6.4.1); in [RW] and M25 calmness is a property of *set-valued maps*.
*Recommendation:* reserve the plain word for the maps and use `IsCalmProblemAt` with the definition 6.4.1. Metric regularity is stated with
`Metric.infEDist` as in TauCeti, so that an empty solution set needs no special case; M25 can then introduce the general notion without
changing our statements.

**Data of the problem.** `g i ≤ 0`, `h j = 0`, `y ∈ C`, multipliers `+ r i • g i + s j • h j`, as in [Clarke] and `KKT.lean`. The smooth
files use `c i ≥ 0`; one translation lemma suffices.

## 5. The proofs that decide the plan

**Key lemma.** Let `Φ : E → Y` be Lipschitz near `u` and `N : Y → ℝ` strictly differentiable at `Φ u` with derivative `N'`. Then
`N ∘ Φ - N' ∘ Φ` has the strict derivative `0` at `u`, because `|N a - N b - N' (a - b)| ≤ ε ‖a - b‖` for `a`, `b` near `Φ u`. By
`clarkeDeriv_add_of_hasStrictFDerivAt`, `clarkeDeriv (N ∘ Φ + ψ) u v = clarkeDeriv (N' ∘ Φ + ψ) u v` for every `ψ`. This holds in all normed
spaces, with equality and no convex hull.

**Multiplier rule** [Clarke, Theorem 6.1.1]. Let `x` be a local solution, `C` closed, `E` complete, `[f, g, h]` Lipschitz of rank `K` near
`x`, `k > K`.
1. Work on `C ∩ closedBall x ρ`, which is complete. Let `P` be the projection of `ℝ × ℝⁿ × ℝᵐ` onto `ℝ₊ × ℝ₊ⁿ × ℝᵐ` in the Euclidean norm
   and `F_ε y = ‖P (f y - f x + ε, g y, h y)‖`. Then `F_ε x = ε`, and `F_ε > 0` on the set, since a zero would be feasible with a smaller
   value.
2. Ekeland gives `u` with `‖u - x‖ ≤ √ε` minimizing `F_ε + √ε ‖· - u‖`. Exact penalization [Clarke, Proposition 2.4.3] turns this into a
   local minimum without constraint of `F_ε + √ε ‖· - u‖ + k * infDist · C`, for small `ε`.
3. `w ↦ ‖P w‖` is continuously differentiable where it is positive, with gradient the unit vector `t = P w / ‖P w‖`. By the key lemma
   `0 ≤ clarkeDeriv (L t) u v + √ε ‖v‖` for all `v`, where `L t = λ f + ∑ r i g i + ∑ s j h j + k infDist · C` and `t = (λ, r, s)`,
   `λ, r ≥ 0`, `‖t‖ = 1`.
4. Let `ε → 0`. The unit sphere of the multipliers is compact, `clarkeDeriv (L t) u v ≤ clarkeDeriv (L t') u v + K ‖t - t'‖ ‖v‖`, and
   `upperSemicontinuous_clarkeDeriv` gives `0 ≤ clarkeDeriv (L t) x v`. If `g i x < 0`, then `r i = 0` already for small `ε`.

*The hardest step.* In the book it is the subdifferential of `max_t ⟨t, ·⟩`, by the max rule 2.8.2 with probability measures and weak-*
limits. The key lemma removes it: the maximum over the sphere has one maximizer, and the norm is differentiable there. What remains is
bookkeeping: neighborhoods, constants and the gradient of `‖P ·‖`. The conclusion with the one Lagrangian `L t` is stronger than the
separated one with `N_C` [Clarke, Remark 6.1.2 (iv)]; prove it first and derive the other from the sum rule. With several objectives the
same proof gives 6.1.3.

*What the existing theorems give.* `NonlinearProgramming.lean` has the rule with `λ = 1` for differentiable data without a set: under MFCQ,
and under the weaker Abadie condition, which the new rule does not reach. `KKT.lean` has the convex case under Slater without completeness.
Neither is replaced. New are nonsmooth equalities, nonconvex `C`, and the Fritz John form without qualification.

**Metric regularity from the same argument.** Suppose that no nonzero `(r, s)`, `r ≥ 0`, `r i * g i x = 0`, satisfies
`0 ≤ clarkeDeriv (∑ r i g i + ∑ s j h j + k ‖(r, s)‖ infDist · C) x`. Then for some `m` and all `y ∈ C` near `x` and `(p, q)` near `0`
`infEDist y {z ∈ C | g z + p ≤ 0, h z + q = 0} ≤ m * ‖P' (g y + p, h y + q)‖`, `P'` being the projection onto `ℝ₊ⁿ × ℝᵐ`. Proof: minimize
the residual with Ekeland and slope `σ`. Either the point found has residual zero, and `m = 1 / σ` works, or the steps above give a unit
multiplier with an error `σ`; for `σ → 0` and points tending to `x` this contradicts the hypothesis. This is more than [Clarke, Theorem
6.6.1], which has only `y = x`, and it needs neither the value function nor finite dimension. It implies calmness for Lipschitz objectives,
hence `λ = 1`.

**Calmness gives `λ = 1`** [Clarke, Proposition 6.4.4]. If the problem is calm at `x` with constant `M`, then `(x, 0, 0)` is a local
solution of `min f y + M ‖(p, q)‖` under `g y + p ≤ 0`, `h y + q = 0`, `y ∈ C`. The multiplier rule there, tested in directions `(0, p, q)`,
gives `‖(r, s)‖ ≤ λ M`, so `λ ≠ 0`. This works in every Banach space.

**Gradient of the value function** [Clarke, Theorem 6.5.2, Corollary 1], for `V` Lipschitz near `0`. Let `V` be differentiable at `(p, q)`
with gradient `(r, s)` and let `y'` solve the perturbed problem. Since `f y ≥ V (-g y - ρ, -h y)` for `y ∈ C`, `ρ ≥ 0`, with equality at
`y'` for a suitable `ρ`, the function `f + ⟨r, g⟩ + ⟨s, h⟩ + δ ‖· - y'‖` has a local minimum over `C` at `y'` for every `δ > 0`; `r ≥ 0`
because `V` is monotone in `p`, and complementarity follows from the freedom in `ρ`. Limits of such gradients are multipliers at solutions
of the original problem, and the gradient formula for `∂_C V` gives the inclusion. No normals to epigraphs are needed.

**Null sets and the Jacobian.** [Clarke, p. 71] leaves open whether null sets can be ignored for vector-valued maps. Later papers cite Warga
(1981) for a positive answer. A proof with Mathlib's integration by parts: a linear functional of `fderiv F y` is a divergence
`∑ i, ∂_{e i} (a i ∘ F) y`. Let it be at most `c` almost everywhere near `x`, and let `F` be differentiable at `y`. Integrate against a
Lipschitz bump `φ_r` of mass one, supported in the ball of radius `r` around `y`, move the derivatives to `φ_r` and insert
`F z = F y + F' (z - y) + o(r)`. The constant part vanishes, the linear part gives the functional at `y`, the rest is `o(r) * O(1 / r)`. So
the bound holds at `y`. Separation in `E →L[ℝ] G` finishes the proof. A consequence for the library: `clarkeJacobian F x` lies in the convex
hull of `J x` for every conservative Jacobian `J` of `F`, since `J` is `{fderiv ℝ F ·}` almost everywhere and has a closed graph.

**Inverse function theorem** [Clarke, Theorem 7.1.1]. By compactness there are `δ > 0` and, for each unit vector `v`, a unit functional `w`
with `w (A v) ≥ δ` for all `A ∈ clarkeJacobian F z`, `z` near `x₀`. Lebourg's theorem for `w ∘ F` and scalarization give
`‖F y - F z‖ ≥ δ ‖y - z‖`; the book's Fubini argument is not needed. For surjectivity minimize `‖y - F ·‖` over a closed ball and use the key lemma at a
  minimizer with positive value.

## 6. Work packages

| Package | Content | Depends on | New lines (rough) |
|---|---|---|---|
| **A** | Tangent and normal cones, exact penalization | – | 700–1,000 |
| **B** | Multiplier rule, Fritz John, qualifications | A | 700–1,000 |
| **C** | Metric regularity, calmness, exact penalties, value functions | B | 800–1,200 |
| **D** | Geometry of sets: sublevel sets, epigraphs, hypertangents, intersections, bridge to limiting normals | A | 800–1,200 |
| **E** | Generalized Jacobians, chain rule, inverse and implicit functions | key lemma of B | 900–1,300 |

Order: A, B, C, E, D. E comes before D because the algorithms of the library use it, while D mainly serves M24. If time is limited, stop
after C or E. A semismooth Newton method would be a natural sixth package after E, but it is not in the scope of the item M26; PaperLib has
one. The author decides.

**Later or not at all:** [Clarke, Sections 2.7, 6.2, Chapters 3–5, 7.2–7.8], the general max rule 2.8.2, the calculus of `EReal`-valued
functions 2.9 beyond intersections of sets (M24), the full formula 6.5.2 with asymptotic gradients, 6.6.2–6.6.4, coderivatives (M25).

## 7. Printed statements to check

Hypotheses with hand arguments, not findings. The pages were compared with the scan of the 1983 edition.

1. **[Clarke, Theorem 2.8.2 (iv)′]**, remark in parentheses: a separable `T` (sequentially compact by (i)) is said to be metrizable. The
   split interval is compact, Hausdorff, first countable, hence sequentially compact, and separable, but not metrizable. The theorem itself
   is not affected, since it assumes metrizability. We do not formalize 2.8.2, so at most a remark.
2. **[Clarke, Theorem 2.6.6]**, equality if `g` is strictly differentiable "at `x`"; the proof uses `F x`, and `x` need not lie in the
   domain of `g`. A slip.
3. **[Clarke, Theorem 2.9.9]**, equality if `g` is regular "at `x`": the same slip, `F x` is meant.
4. **[Clarke, Proposition 6.4.3]**, proof: `p` and `q` are defined as `max (g i, 0)` and `|h j|`. For `g + p ≤ 0`, `h + q = 0` they must be
   `-max (g i, 0)` and `-h j`. Harmless.
5. **[Clarke, Theorem 7.1.1]**, proof: "any neighborhood" `U` with `F U ⊆ V` also has to lie in the ball where `F` is injective. Harmless.
6. **Weaker hypotheses.** Finite dimension is not needed in [Clarke, Proposition 6.4.4 and Theorem 6.6.1] (Section 5). If Lean confirms it,
   an entry for that section of `FINDINGS.md`, without a claim of novelty: metric regularity in Banach spaces under such conditions is a
   much studied subject, and its literature was not searched.

Withdrawn after a look at the pages: Proposition 2.6.2 (d) has the closed ball, and Theorem 6.3.2 requires bounded values, so both are fine.
The other statements read for this survey (2.4, 2.5.3–2.5.8, 2.6, 2.9, Chapter 6, 7.1) seemed correct.

## 8. Not checked

- No draft was compiled and no other project was built. Absence of `sorry` in PaperLib, OptimizationDynamics and TauCeti is a text search in
  the files that were opened. File lists come from names and docstrings.
- ReasBook's version branches were searched by file name; only single files of the Sun–Yuan branch were read.
- Warga, *Fat homeomorphisms and unbounded derivate containers*, J. Math. Anal. Appl. 81 (1981), 545–560, was not read. arXiv:2509.15368
  cites his Theorem 4 for the independence of null sets. A later paper of Fabian and Preiss on the same question is known to us only from
  memory. Read or drop these citations before they enter a docstring.
- [RW] was read only at the results cited here. Whether the 1990 edition of [Clarke] corrects the points of Section 7 is open.
