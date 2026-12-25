# M19-E. Kelley's method and the level method

Source: [Nesterov, Sections 3.3.1-3.3.3] (2018 edition): Definition 3.3.1, method (3.3.2), Example 3.3.1, method
(3.3.3), Lemmas 3.3.1-3.3.3, Theorem 3.3.1. The notes below are the lead's sketch, not checked; verify each claim.

Existing API: package D (localization sets, nonsmooth lower bound), `ProjectedSubgradient.lean`,
`ConcaveCuttingPlanes.lean` and `OuterApproximation.lean` (cutting plane models; reuse or bridge, do not duplicate),
the projection theorem and firm nonexpansiveness of projections, `ConvergenceRates.lean`.

Suggested files: `CuttingPlaneModel.lean` (1, 2), `LevelMethod.lean` (4), `KelleyLowerBound.lean` (3).

1. **The model** `max_{i <= k} f (x i) + <g i, x - x i>`: below `f`, exact at the test points, increasing in `k`, convex and
   Lipschitz; its minimal value and the record value enclose `f*`, the gap decreases. Any real inner product space where
   possible; minimizers of the model exist on compact `Q`.
2. **Kelley's method**: convergence of the record values to `f*` on a compact `Q` with bounded subgradients (standard;
   the book does not prove it), without a rate. State what is needed (bounded subgradients on `Q`).
3. **The slow worst case** (Example 3.3.1): `f (y, x) = max (|y|) (|x|^2)` on the unit ball. The book counts caps of the
   sphere by their surface; a proof by volumes of balls avoids surface measure: the points of the unit ball in the cone
   of half-angle 60 degrees around a unit vector `d` lie in the ball of radius `sqrt 3 / 2` around `d / 2`, so at least
   `(2 / sqrt 3)^n` unit vectors with pairwise inner products at most `1/2` can be chosen greedily. Then the stages with
   radii `1, 1/2, 1/4, ...`. State precisely: there **is** a run of the method (the minimizers of the model are not
   unique) with the bound; the first two points and the integer parts have to be counted, so check the printed
   exponent `k / N` and record any correction. The claim is about one choice of minimizers, not about every run.
4. **The level method**: Lemmas 3.3.1-3.3.3 and **Theorem 3.3.1** (`1 / (alpha (1-alpha)^2 (2-alpha)) * M^2 D^2 / eps^2 + 1`
   iterations), the stopping criterion as a certificate, the best `alpha = 1 / (2 + sqrt 2)` and the bound
   `4 M^2 D^2 / eps^2`; comparison with the lower bound of package D. The level set is nonempty, closed and convex, so the
   projection exists in a Hilbert space if the minimal value of the model is replaced by its infimum; see whether
   compactness of `Q` is needed at all. The index shift in the proof of the theorem (which gap is compared with which)
   looks misprinted; check it.
5. Only if short: Kelley's method on polyhedral `f` and `Q` stops after finitely many steps.

Non-vacuity: a run of the level method on concrete data, with the bound applied.

Not in this package: Section 3.3.4 (constrained level method), bundle and proximal bundle methods.

Observe the Copyright section of `AGENTS.md`: describe examples and proofs in your own words.
