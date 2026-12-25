# M19-D. Nonsmooth lower bounds, cutting planes and the ellipsoid method

Source: [Nesterov, Section 3.2] (2018 edition): 3.2.1, 3.2.2, 3.2.6 (Theorem 3.2.5), 3.2.7, 3.2.8. The notes below
are the lead's sketch, not checked; verify each claim against the book.

Existing API: `ProjectedSubgradient.lean` (upper bounds, a variant of Theorem 3.2.2), `SmoothLowerBound.lean`
(`coordSubspace`, `span_le_of_forall_mem`), `StronglyConvexLowerBound.lean`, `GlobalComplexity.lean` (methods, resisting
oracles), `Subgradient.lean`, `SubgradientExistence.lean`, `ConcaveCuttingPlanes.lean` (check for overlap), the
separation theorems of Mathlib, Haar measure of images under linear maps, `Matrix.det` of rank-one updates.

Suggested files: `NonsmoothLowerBound.lean` (1), `CuttingPlaneSchemes.lean` (2, 4), `EllipsoidMethod.lean` (3).

1. **Lower bounds.** `f_k x = gamma max_{i <= k} x_i + mu/2 |x|^2`: subdifferential, minimizer, (3.2.5), Lipschitz
   constant on the ball; the resisting oracle (3.2.6); **Theorem 3.2.1** `f (x_k) - f* >= M R / (2 (2 + sqrt (k+1)))` for
   `k <= n - 1`, for every sequence with `x_k` in `x_0 +` the span of the oracle's subgradients, and **Theorem 3.2.5** for
   strongly convex functions. State them for the best value too, since all `x_i`, `i <= k`, satisfy the bound. The
   quantifiers matter: one function and one subgradient selection for all methods and all `i <= k`. Compare in the
   docstring with the upper bound of the subgradient method in the library (the ratio is a constant).
2. **Quality of approximate solutions and localization sets**: `v_f`, `omega_f`, Lemmas 3.2.1 and 3.2.2,
   Theorem 3.2.9 (volume), the general cutting plane scheme (3.2.52), Lemma 3.2.5, Corollary 3.2.4. Measures: Lebesgue
   measure on `EuclideanSpace`, or any Haar measure on a finite-dimensional space if it costs nothing.
3. **The ellipsoid method**: Lemma 3.2.7 (the half ellipsoid lies in the next ellipsoid, volume ratio) for `n >= 2`
   (the formulas divide by `n^2 - 1`), positive definiteness of all `H_k`, the method (3.2.53) as a cutting plane scheme,
   **Theorem 3.2.11** and the final estimate with `B(xbar, rho) in Q`, `i(k) > 0` for `k > 2 (n+1)^2 ln (R / rho)`.
   What happens if `g_k = 0` (then `y_k` is optimal)? The scheme divides by `<H g, g>`.
   **To check**: Corollary 3.2.4 has the factor `D = diam Q`, but Theorem 3.2.11 has `R` with `Q` in `B(y_0, R)`, so `D` may
   be `2 R`, and `|x - x*|` for `x` in `Q` as well. Decide whether the printed constant `M R` is right (for this method,
   by a better argument), or whether it fails (then a counterexample and the constant that holds). Also check the
   ball on which `f` is assumed Lipschitz, and the index shifts between `i(k)`, `S_k` and `v*_k`.
4. **Method of centers of gravity**: Theorem 3.2.10 depends on Lemma 3.2.6 (Grünbaum), which Nesterov states without
   proof; it needs Brunn–Minkowski or a direct argument by symmetrization, and Mathlib has neither (check). Prove the
   convergence theorem for any rule whose cuts keep at most the fraction `theta < 1` of the volume, and leave out
   Grünbaum's lemma unless a short proof is found. Say clearly that the constant `1 - 1/e` is then a hypothesis.
5. **Lower bound for the feasibility problem** (Theorem 3.2.7, resisting oracle with boxes, Lemma 3.2.4): the oracle
   must stay consistent with one set `S` for all queries, also for test points on a face of the final box. Theorem 3.2.8
   is stated without proof; leave it out.

Non-vacuity: a run of the ellipsoid method on concrete data (for example the unit disk and a linear or a norm
objective), a method that attains the order of the lower bound.

Priority: 1, 3 with the part of 2 it needs, the rest of 2, 5, 4. If the package gets too large, finish 1-3.

Not in this package: Sections 3.2.3-3.2.5 (subgradient methods with functional constraints), inscribed ellipsoids and
analytic centers, Kelley's and the level method (package E).
