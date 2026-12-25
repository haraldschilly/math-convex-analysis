# M19-F. Bregman distances and mirror descent

Source: [Beck, Chapter 9]: Assumptions 9.1, 9.3, Lemmas 9.4, 9.7, 9.11, Theorems 9.8, 9.12, Lemmas 9.13-9.15,
Theorems 9.16, 9.18, Examples 9.9, 9.10, 9.17, and the composite version of Section 9.3 (mirror-C). The notes below are
the lead's sketch, not checked; verify each claim. Milestone M21 continues with Legendre functions and the
non-Euclidean proximal gradient method, so the definitions made here must serve there.

Existing API: `ProjectedSubgradient.lean` (the Euclidean case: `projectedSubgradient_*`, step size rules),
`ProxActivation.lean` (entropy, softmax), `ClarkeBanach.lean` (functions on normed spaces, dual norms), package D (lower
bound). Mathlib: `Real.negMulLog`, `Real.klFun`, `StrongConvexOn`, `UniformConvexOn`, `PiLp 1`, `stdSimplex`.

Suggested files: `BregmanDistance.lean` (1), `MirrorDescent.lean` (2, 3), `EntropicMirrorDescent.lean` (4).

1. **Bregman distance** `B (x, y) = w x - w y - w'(y) (x - y)` in a real normed space `E`, gradients in the dual space:
   design decision first. A definition with an explicit derivative `w' : E -> StrongDual R E` (values matter only at `y`)
   avoids domains; record the choice in the docstring, with a bridge for inner product spaces. Lemma 9.4 (strong
   convexity with respect to the norm of `E`, only on the set `C`), the three-points identity (Lemma 9.11),
   `B = |x - y|^2 / 2` for `w = |.|^2 / 2`, Kullback-Leibler divergence for the entropy.
2. **The mirror descent step** as a minimizer over `C` of `t f'(x k) + B (., x k)`, characterized by a variational
   inequality (the non-Euclidean second prox theorem 9.12); existence and uniqueness in the settings where it is cheap
   (finite dimension, or a complete inner product space); that the step stays where `w` is differentiable.
3. **The fundamental inequality** (Lemma 9.13) and the rates: Lemma 9.14 for general steps, Theorem 9.16 (fixed horizon,
   constant steps), Theorem 9.18 (dynamic steps), for the best value and for the weighted average. Predicate for runs with
   only the variational inequality as hypothesis, so that the theorems hold in every normed space. Finite horizon: bounds
   on `|f'(x k)|` only up to the horizon, and compare with any point `u` of `C`, not only a minimizer. Derive the
   projected subgradient results from it, or show that they are the case `w = |.|^2 / 2`, if this shortens the library.
4. **The entropic setup on the simplex**: strong convexity of the negative entropy with respect to the `l1` norm with
   constant `1` (Pinsker's inequality; check Mathlib first), the multiplicative update
   `x_i exp (-t g_i) / sum`, `B (x, uniform) <= log n`, hence the rate `sqrt (2 log n / (N + 1)) max |g|_infty`.
   The start must be a positive vector, and the iterates stay positive. Comparison with the Euclidean bound (Example
   9.17). Application if short: regret of the multiplicative weights method for linear losses that vary with `k`
   (state the fundamental inequality for arbitrary dual vectors `g k`, then it is a corollary).
5. **Composite version** (Section 9.3) if it costs little: `f + g` with `g` in the subproblem.

Non-vacuity: a concrete run on the simplex in dimension 2 or 3 with the entropic step.

Not in this package: Legendre functions, the non-Euclidean proximal gradient method (M21), stochastic mirror descent.

Observe the Copyright section of `AGENTS.md`: describe examples and proofs in your own words.
