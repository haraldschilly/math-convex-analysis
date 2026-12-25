# M19-G. Derivative-free methods

Source: [NW, Chapter 9]: Lemma 9.1, the interpolation conditions of Section 9.2 (linear models), Algorithm 9.2 with
conditions (9.21), (9.22), the parallel subspace property and Algorithm 9.3 of Section 9.4, Theorem 9.2. NW prove no
convergence theorem for pattern search; look for a public source for item 2 (Kolda-Lewis-Torczon, SIAM Review 2003;
Conn-Scheinberg-Vicente) and cite results only after checking them. The notes below are the lead's sketch, not
checked; verify each claim. A first search found nothing on these topics in Mathlib or its open PRs (only a conic
Caratheodory theorem, PR 44900); repeat it.

Existing API: the descent lemma and Lipschitz-gradient files, Zoutendijk's theorem and the line search files (M16),
conjugate gradients (conjugate directions, expanding subspace minimization).
Check the library for conjugate-direction lemmas before item 4.

Suggested files: `PositiveSpanning.lean` (1), `PatternSearch.lean` (2), `SimplexGradient.lean` (3, 5),
conjugate directions (4) next to the existing CG results.

1. **Positive spanning sets.** A finite set `D` such that every vector is a nonnegative combination of elements of `D`.
   Equivalent in finite dimension: for every `v != 0` some `p` in `D` has `<v, p> > 0`. Cosine measure `kappa D` as in
   (9.21), as a predicate `CosineMeasureGe D delta` (for all `v` some nonzero `p` in `D` with
   `<v, p> >= delta |v| |p|`) or as a real number, whichever serves item 2; positive spanning iff some `delta > 0`
   works (compactness of the sphere). The coordinate set (9.23) with `delta = 1 / sqrt n`, the `n + 1` vectors (9.24)
   (positive spanning suffices), and `{e_i, -e_i}` for a single `i` fails when `n >= 2`.
2. **Pattern search.** Run predicate for Algorithm 9.2 without the stopping test, in a real inner product space:
   directions `D k` with a uniform `delta` and lengths in `[bmin, bmax]`, forcing function `rho` monotone, positive for
   `t > 0`, `rho t / t -> 0`. Results:
   - after an unsuccessful step, `|grad f (x k)| <= (rho (g k) / g k + L bmax^2 g k / 2) / (delta bmin)`
     for an `L`-Lipschitz gradient;
   - `f` bounded below gives `liminf g k = 0` and **`liminf |grad f (x k)| = 0`**.
   Check the step size rules: as printed, the expansion factors `phi k >= 1` have no upper bound and the contraction
   factors `theta k <= theta_max` no positive lower bound. The lead's sketch: one of the two bounds is enough, and with
   neither the claim fails (`f x = x^2 / 2`, `D = {1, -1}`: fail with step 1, contract to a tiny summable step, succeed,
   expand back to 1). If this is right, formalize the counterexample. NW state no theorem here, so it is a remark on
   the algorithm, not an error in a theorem; say so.
   - Corollary: coordinate search with all `2n` directions. A stationary accumulation point if the level set is compact.
     If short: `f` convex with a compact level set gives `f (x k) -> min f`.
3. **Simplex gradient.** For linearly independent `s_1, ..., s_n` the linear interpolation model at `x` exists and is
   unique, and its gradient differs from `grad f x` by at most a constant times `L Delta`, `Delta = max |s_i|`, with the
   constant given by the inverse of the scaled matrix of the `s_i`. State it with vectors or a linear equivalence
   rather than matrices if this is simpler. Forward differences are the special case `s_i = h e_i`.
4. **Conjugate directions without derivatives.** Parallel subspace property (9.26) for a symmetric operator `A`. The
   finite termination of Algorithm 9.3 only if it is cheap; check NW's iteration count and the case of a zero direction.
5. **Noise and implicit filtering.** Lemma 9.1: `f = h + phi`, `hess h` Lipschitz, central differences have error at
   most `L eps^2 + eta (x; eps) / eps` (check the norm in which NW state it). Theorem 9.2 needs only the hypotheses of
   its proof: `eps k -> 0`, noise condition, `|D_eps_k f (x k)| <= eps k` for all large `k`; the conclusion
   `grad h (x k) -> 0` is stronger than stationarity of the limit points.

Non-vacuity: a concrete pattern search run (for example dimension 1, `f x = x^2`, `rho t = t^2 / 4`) satisfying the run
predicate, and an instance of the noise condition with `phi != 0`.

Not in this package: Nelder-Mead (no convergence theorem in NW), quadratic interpolation models and derivative-free trust
region methods, Procedure 9.4.

Observe the Copyright section of `AGENTS.md`: describe examples and proofs in your own words.
