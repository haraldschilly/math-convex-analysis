# M26-C. Metric regularity, calmness, exact penalties and value functions

Sources: [Clarke, Theorem 6.3.2, Definition 6.4.1, Propositions 6.4.2–6.4.4, Theorem 6.5.2 (Corollaries 1–3), Theorem 6.6.1]; compare [RW,
Theorem 9.43, Example 9.44]. Rules: `research/m19/common-brief.md`, `AGENTS.md`. Background: `survey.md`, Section 5. The sketches are hand
arguments; verify each step.

Existing API: packages A and B (items 1–3), `Ekeland.lean`, `ClarkeGradientLimits.lean`, `KKT.lean`, `Sensitivity.lean`,
`PenaltyMethods.lean`, `HoffmanBound.lean`.

Suggested files: `ConstraintRegularity.lean`, `CalmProblem.lean`.

1. **Metric regularity of constraint systems.** `E` complete, `C` closed near `x`, `g i`, `h j` Lipschitz near the feasible point `x`, no
   nonzero abnormal multiplier for some `k` above the Lipschitz constant. Then there is `m` such that for all `y ∈ C` near `x` and all
   `(p, q)` near `0` `infEDist y {z ∈ C | g z + p ≤ 0 ∧ h z + q = 0} ≤ ENNReal.ofReal (m * residual)`. By contradiction with item 3 of
   package B. Choose the radii so that the point from Ekeland's principle stays where the constraints are Lipschitz. The case `y = x` is
   [Clarke, Theorem 6.6.1].
2. **Calm problems.** `IsCalmProblemAt` [Clarke, Definition 6.4.1]; calm if the value function has a lower Lipschitz bound at `0` [Clarke,
   Proposition 6.4.2]; calm under item 1 if `f` is Lipschitz near `x`.
3. **Exact penalty** [Clarke, Proposition 6.4.3]: at a calm problem `x` is a local minimizer over `C` of `f + M max (g i, |h j|, 0)` for
   large `M`, and conversely. Relate it to `l1Penalty`: the norms are equivalent. Say which smooth theorem in `PenaltyMethods.lean` this
   extends (there LICQ and a KKT point, here MFCQ by package B, item 6).
4. **Normal multipliers** [Clarke, Proposition 6.4.4] in Banach spaces: calm implies `λ = 1`, by applying the multiplier rule to the problem
   in `(y, p, q)`.
5. **Value function,** finite dimension or a compact set of solutions. `V (p, q)` in `EReal`, solutions of the perturbed problems in a fixed
   compact set. Lower semicontinuity at `0`; if no solution has a nonzero abnormal multiplier, `V` is finite and Lipschitz near `0`;
   `∂_C V 0` lies in the convex hull of the normal multipliers of all solutions [Clarke, Corollary 1]; strict differentiability for a unique
   solution with a unique multiplier [Clarke, Corollary 2]. Proof through gradients of `V`, `survey.md`, Section 5. Compare with
   `Sensitivity.lean`: there second-order conditions, a local value and one solution.
6. **Robinson–Ursescu** [Clarke, Theorem 6.3.2]: for a closed convex graph between Banach spaces, with `infEDist`. Compare PaperLib
   (`robinsonUrsescu_metric_regularity`) and adapt if shorter. Drop this item if the package grows too large; M25 can take it.

**Witnesses:** `|x| - y = 0` at `0` for item 1; `min x` subject to `x ^ 2 = 0` is not calm, and no penalty weight is exact; a calm problem
with an abnormal multiplier (a linear constraint written twice), which shows that calmness is weaker than the qualification; a value
function with two solutions, `∂_C V 0` an interval.

**If confirmed,** record in `FINDINGS.md` (weaker hypotheses): items 1 and 4 without finite dimension. Search the literature first and claim
no novelty.

**Left out:** the exact formula 6.5.2 with asymptotic gradients; 6.4.5 (almost all problems are calm); second-order bounds 6.6.2–6.6.4; the
general theory of the Aubin property (M25). Use names that M25 can keep.
