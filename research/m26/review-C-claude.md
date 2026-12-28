# Review of M26-C

Commit 4b67d89. I found no false theorem. The definitions agree with Clarke's, and the signs are consistent. The main findings are hypotheses that can be dropped, a stronger formula that the proof already gives, and incomplete statements about other libraries. "Checked in Lean" means that a scratch file compiled without `sorry` against the built library.

## Findings

**1. Calm problems have normal multipliers for every set `C` in a complete space; `hC` is superfluous there.**
- *Place:* `exists_mem_normalMultipliers_norm_le`, `IsCalmProblemAt.exists_isClarkeMultiplier_one`, `exists_kkt_dual`, `exists_kkt` (`CalmProblem.lean`); the FINDINGS entry "Propositions 6.4.3 and 6.4.4, …".
- *Evidence:* calmness passes from `C` to `closure C` with the same `M`, and `infDist · C` does not change. So the existing theorem for `closure C` gives the one for `C`. `exists_kkt` is stated in a Hilbert space, where `hC` can go entirely. Checked in Lean with `[CompleteSpace E]`, `k ≥ K` and `‖b‖ ≤ M`.
- This differs from the multiplier rule and metric regularity, where completeness is needed.
- *Proposal:* add this lemma and drop `hC` for complete `E`:

```lean
theorem calm_closure {M : ℝ} (hU : U ∈ 𝓝 x) (hf : ContinuousOn f U)
    (hG : ContinuousOn (constraintMap g h) U)
    (hM : ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
      p.1 ∈ perturbedFeasibleSet g h C p.2 → f x ≤ f p.1 + M * ‖p.2‖) :
    ∀ᶠ p : E × EuclideanSpace ℝ (ι ⊕ κ) in 𝓝 (x, 0),
      p.1 ∈ perturbedFeasibleSet g h (closure C) p.2 → f x ≤ f p.1 + M * ‖p.2‖
```

  - Proof of the lemma: take `y → p.1` within `C` and `d y` from `exists_norm_eq_constraintResidual (constraintMap g h y + p.2)`. Then `d y → 0`, `y` is feasible for `p.2 + d y`, and `hM.eventually_nhds` with `ge_of_tendsto` finishes.
  - Then apply the present theorem to `closure C` and rewrite the Lagrangian with `infDist_closure`.
  - In an incomplete normed space the same should follow through the completion (hand argument only).

**2. The proof for `∂_C V 0` gives an exact formula, but only the inclusion is stated.**
- *Place:* `HasCompactSolutions.clarkeSubdifferential_perturbedValue_subset`; "Not covered" in `PerturbedValue.lean`; ROADMAP "Left out".
- *Evidence:* the proof shows `gradientLimits V 0 ∅ ⊆ ⋃ x ∈ Σ, normalMultipliers … x` before taking convex hulls (`Σ` is the set of solutions in `Ω`). From this, `∂_C V 0 = convexHull ℝ ((⋃ x ∈ Σ, normalMultipliers f g h C k x) ∩ ∂_C V 0)`. I checked both in Lean by reusing the existing proof.
- This is Theorem 6.5.2 when there are no abnormal multipliers. It also gives Corollary 3 in that case: some solution has a normal multiplier in `∂_C V 0`.
- *Proposal:* state the inclusion for `gradientLimits` as its own theorem and derive the equality. Then "Not covered" is only the case with abnormal multipliers.

**3. Semicontinuity in the exact penalty is not the right hypothesis.**
- *Place:* `exists_isLocalMinOn_add_mul_constraintResidual`, its `sum` and `max` forms, `isCalmProblemAt_iff_exists_isLocalMinOn`; FINDINGS ("needs only that `f` is lower semicontinuous").
- *Evidence, checked in Lean for the residual form:*
  - If `constraintMap g h` is continuous at `x` within `C`, nothing is needed of `f`, because the residual is small near `x`. This covers all of Clarke's setting.
  - Without that continuity, a local lower bound `∀ᶠ y in 𝓝[C] x, c ≤ f y` is enough.
- *Some* condition is needed for arbitrary constraints. Take `h 0 = 0` and `h y = 1` otherwise, `f 0 = 0` and `f y = -1/|y|` otherwise. The problem is calm at `0`, but no weight is exact (hand argument).
- *Proposal:* replace the hypothesis by the local lower bound, add the version with continuous constraints, and correct the docstrings and FINDINGS.

**4. The statements about other libraries are incomplete.** I searched the text of optlib af1328b, the five ReasBook version branches (v4.26.0, v4.29.0, v4.30.0, v4.32.0, v4.32.2), its Sun–Yuan and `book/optimization-lean432` branches, PaperLib a83cc06, TauCeti 4deea3d and OptimizationDynamics 2cfec3a.

| Library | What the docstrings miss |
|---|---|
| TauCeti | `Topology/MetricSpace/MetricRegularity.lean`: metric regularity, Aubin property, linear openness and their equivalence. `Analysis/Convex/RobinsonUrsescu.lean`: the theorem for closed convex graphs. The docstring names only `LyusternikGraves.lean`; the ROADMAP leaves TauCeti out for Robinson–Ursescu. |
| PaperLib | The docstring of `ConstraintRegularity` names only `RobinsonUrsescu.lean`. Also relevant: `MetricRegularity/LinearOpenness.lean`; in `VariationalAnalysis/`: `AubinPrimalCriterion`, `MordukhovichCriterion`, `AdjointRegularity` (Lyusternik–Graves), `VariationalPrinciple` and `ConvexErrorBound` (error bounds from slopes). |
| PaperLib, value functions | `NonlinearProgramming/LagrangeNewton/KKTEnvelope.lean`: the value of a strongly convex problem as a function of the right side of `L a = B`. `ExactPenalty/Duality.lean`: exact penalty parameters. |
| ReasBook, exact penalties | Sun–Yuan, Chapter 10: Theorem 10.6.7 (LICQ and a multiplier) and Theorem 10.6.1 (second-order conditions), smooth data; more in Chapter 12. `ExactPenalization.lean` already cites Chapter 10; `CalmProblem.lean` does not. |
| ReasBook, value functions | v4.30.0, Beck Theorem 3.24: dual solutions are the negated subgradients of the convex value function at `0`. v4.26.0, Rockafellar Sections 28–31: perturbation functions of convex programs. `PerturbedValue.lean` does not mention ReasBook at all. |
| ReasBook, calmness | No match for calmness of problems or maps in the branches searched for it (v4.26.0, v4.30.0, v4.32.0, v4.32.2, `book/optimization-lean432`). |
| optlib | No match for any of the search terms. |

- What is said about OptimizationDynamics agrees with its module docstrings.
- PaperLib's `IsCalmAt` is global in the perturbation, as the docstring says.
- *Proposal:* replace "only their file names were searched" by these facts. TauCeti's three definitions are a good reference for M25.

**5. The solvability theorem has no counterexample for completeness, and a simple one covers more.**
- *Place:* `not_exists_dist_le_of_not_isComplete`; `exists_dist_le_mul_norm`; FINDINGS.
- *Evidence:* the present set refutes the estimate for all `y`, but not the case `y = x`, which is Theorem 6.6.1 itself. There `(0, -q)` solves `p.2 + q = 0` at distance `|q|`.
- For `C = ℚ ⊆ ℝ` and `h y = y` there is no abnormal multiplier for any `k`. Yet arbitrarily small (irrational) perturbations have no solution. Checked in Lean.
- *Proposal:* add it. It is shorter and refutes both statements. Keep the present set for the error bound with `w = 0`.

**6. `K ≤ k` is needed, and the library already has the example.**
- For `C = {0}` and `-|y| + y / 2 ≤ 0`, `noAbnormalMultiplierAt_neg_abs_iff` gives the qualification at `k = 1 < 3 / 2 = K`. But the system is infeasible for every `p > 0`. Checked in Lean.
- *Proposal:* one sentence in `exists_dist_le` that links to it.

**7. `isCalmProblemAt_of_le_perturbedValue` has an unfinished docstring.**
- It is only the bold phrase, without a period, an explanation or a citation. ROADMAP says that 6.4.2 is covered, but the index of cited results cannot show it.
- *Proposal:* "… , [Clarke, Proposition 6.4.2][Clarke]: if `f x - M ‖w‖ ≤ V w` for all small `w`, then the problem is calm at `x`."
- Similarly, in `isCalmProblemAt_iff_exists_isLocalMinOn` the citation is in the second sentence, so the index lists it only as a mention.

**8. Parts of Section 6.5 are left out without a record.**
- ROADMAP lists only the exact formula and 6.4.5 as omitted. These are missing too:
  - the first two inclusions of Corollary 1;
  - Corollary 3, which the brief names;
  - Corollary 4, the bounds for directional derivatives and `V'(0; u) = inf` over the solutions. It is what one wants for the example `-|w|`;
  - the corollary to 6.6.1, which needs generalized Jacobians (package E).
- *Proposal:* record them. Corollary 4 is a good small addition.

**9. FINDINGS, "Weaker hypotheses": the text omits a hypothesis.**
- For Corollaries 1 and 2 it says that any normed space is allowed if the solutions lie in a compact set. The theorems also assume that `C` is complete near the solutions. Add this.
- Change the sentences on 6.4.3 and 6.4.4 according to findings 1 and 3.

**10. Usability.** All three tasks compile, but with much set-up.
- *(i) Exact penalty, one convex Slater constraint (about 20 lines) and (ii) error bound for the disc (about 25 lines).* Both repeat the same steps: `Unit` and `Empty` families, `exists_lipschitzOnWith_constraintMap`, `K.2`, `isClosed_univ`.
  - *Missing:* versions of the error bound and of calmness that take `∀ i, ∃ K U, …` and the qualification for all `k ≥ 0`, as `exists_kkt_of_forall_nonneg` does.
  - *Missing:* a direct Slater corollary for the exact penalty.
- *(iii) `min x` subject to `-x ≤ p`, derivative `-1` (about 55 lines).* Here `V` is already known in closed form, but the theorem still needs `HasCompactSolutions`, a common constant and the multiplier set.
  - *Missing:* the multiplier set for differentiable data and `C = univ`, as an equation in the derivatives.
  - *Missing:* a lemma for perturbing one constraint along `t ↦ t • single i 1`, like `exists_hasDerivAt_nlpLocalValue_single` in `Sensitivity.lean`.

**11. Links between files are missing.**
- `ConstraintRegularity.lean` does not mention `HoffmanBound.lean`, the global bound for linear systems without a qualification.
- It does not mention `IsLocalMinOn.add_mul_of_infDist_le` in `ExactPenalization.lean` either. That theorem turns an error bound into an exact penalty and is a second route to the penalty under the qualification.
- `PenaltyMethods.lean` and `Sensitivity.lean` do not point to the new nonsmooth results.
- I saw no duplicated theorem.

**12. Small points of prose.**
- `mem_normalMultipliers_of_hasGradientAt_perturbedValue`: the docstring says "finite near `w`", but only `≠ ⊥` is assumed. Say that `⊤` is allowed and counts as `0` through `toReal`.
- `normalMultipliers`: the last sentence of the docstring is a fragment.
- `IsCalmProblemAt.isLocalMinOn`: the docstring asks for feasibility, the theorem does not.
- `verify/NonVacuity.lean`, last example: "`min y` over `[-1, 1]`" is wrong; `C` is `univ` and `[-1, 1]` is `Ω`.
- FINDINGS, sign slip: the statement is on p. 239, the faulty step on p. 240. Give both.

## Checked and found correct

- **`IsCalmProblemAt`:** same quantifiers and signs as Definition 6.4.1; a real `M` instead of a positive one is equivalent. Without constraints it is `IsLocalMinOn f C x`. At an infeasible point with a continuous constraint it holds vacuously (both in Lean). The docstring says that solving the problem is not part of the definition.
- **`perturbedValue`:** `⊤` for no feasible point and `⊥` if unbounded, as in Clarke.
- **`HasCompactSolutions`:** equivalent to Hypothesis 6.5.1 without finite dimension. One `ε` for value and radius is no restriction. It is false for `C = ∅` (in Lean). Solutions outside `Ω` are allowed, as in Clarke. The growth condition is weaker than his, since one level is enough.
- **Metric regularity:** the conclusion implies 6.6.1. `m` is uniform in `y` and `w`, and `z` is attained. The Aubin form and the `infEDist` form follow as claimed. `K` is needed for `(g, h)` only, not for `f`.
- **Completeness in Corollary 5:** the set `{0} ∪ {p | p.2 ≠ 0}` with `f = p.1` is not calm at `0`, so completeness is needed there (hand argument).
- **Bound `‖b‖ ≤ M`** and the limit `k ↓ K`: correct.
- **Value function:** the sign is right, `V = p` with multiplier `1` for `min x` subject to `-x + p ≤ 0`. On the page, the last sentence of Corollary 1 has `co` without a closure, so the inclusion is Clarke's. The closure and the asymptotic part occur only in the general inclusions, so the claim about the asymptotic part is right.
- **Sign slip in the proof of 6.4.3:** real. The problem has `g + p ≤ 0`, `h + q = 0` (p. 238), and the proof on p. 240 takes `p = max(g, 0)`, `q = |h|`. The correction and "the rest is unchanged" are right, and the entry is fair.
- **Proposition 2.2.4, converse:** correct in finite dimension. Clarke's version for Banach spaces uses a weaker, Hadamard-type strict derivative; a remark would help.
- **`isClarkeMultiplier_of_tendsto`:** now allows variable `k`, which only generalizes it.
- **Names for M25:** `IsCalmProblemAt`, `perturbedFeasibleSet` and `perturbedValue` leave "calm", "metrically regular" and "Aubin" free for set-valued maps. The theorem names describe their conclusions and can stay.

## Not checked

- The build, the axiom check, the vacuity scan and the website; I compiled only scratch files.
- Whether completeness of `C` can also be dropped in the value function theorems. A hand argument suggests that it can in Banach spaces, because compactness of `Ω` supplies the limits.
- Burke 1991 and Ioffe 2016, cited in FINDINGS, and any literature search on novelty.
- The Mathlib pull request search of 2026-12-28.
- Proofs in the other libraries; I read module docstrings and some statements. ReasBook's two Nesterov branches were not searched, only the Nesterov files in the branches above.
- A systematic comparison of the prose with Clarke's wording; I noticed no close paraphrase.
