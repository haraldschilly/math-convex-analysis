# M21-C. Incremental and dual projected subgradient methods

Source: [Beck, Sections 8.4 and 8.5]: Assumption 8.38, Lemma 8.39, Theorem 8.40; Assumption 8.41, Theorem 8.42, Corollary
8.43, Lemmas 8.44, 8.45, 8.47, Theorems 8.46, 8.48, Corollary 8.49, Examples 8.50 and 8.51 (network utility), with
[Beck, Theorem 3.60, Lemma 8.27]. The rules are those of `research/m19/common-brief.md` and `AGENTS.md`. The notes below
are the lead's sketch; verify each claim.

Existing API: `ProjectedSubgradient.lean` (basic inequalities, step size rules, sums of `1 / sqrt n`), `BestValue.lean`,
`MirrorDescent.lean` (inequalities along a finite horizon, for arbitrary comparison points), Lagrangian duality and the
Slater condition (`KKT.lean` and the duality files), `StochasticGradient.lean`. Look first for a lemma like [Beck, Theorem
3.60] (bounds on value and violation from a bound on `f x - f* + rho |[g x]_+|`), which package G needs as well: put it
where both can import it, in the generality of a cone or of a norm if this is free.

Suggested files: `IncrementalSubgradient.lean`, `DualSubgradient.lean`.

1. **Incremental projected subgradient method**: cyclic subiterations over `f_1, ..., f_m`; the fundamental inequality
   against every point `u` of `C`, not only a minimizer; the printed constant is `m^2 L^2`; with different bounds `L_i` it is
   `(L_1 + ... + L_m)^2`. Which Lipschitz property is used where (the values of `f_i` between `x k` and the subiterates,
   which lie in `C`), and is it a consequence of the bounded subgradients under the hypotheses made? Bounds with constant
   steps, convergence of the best value for `sum t^2 / sum t -> 0`, the rate with `1 / sqrt (k + 1)`. The order of the
   components may change from cycle to cycle if this is free.
2. **The dual function**: `q` for `min f` s.t. `g_j <= 0`, `x in X`; bounded superlevel sets from a Slater point (Theorem 8.42,
   in the `l1` norm, which the proof gives), bounded multipliers (Corollary 8.43), `-g(x_l)` as subgradient of `-q`.
3. **Dual projected subgradient method** with the full and the partial averages: Lemma 8.45, Theorems 8.46 and 8.48.
   Hypotheses only on the run (`x k` minimizes the Lagrangian at `l k`), so that Assumption 8.41 (F) and the existence of
   primal solutions are used only where needed; compare with every feasible point if possible. Recompute all constants,
   the index ranges and the bound `M` on the multipliers; note a termination step with `g (x k) = 0`.
   Corollary 8.49 if short.
4. **Example**: the linear program over the simplex (Example 8.50) with its explicit step, a concrete run in
   `verify/NonVacuity.lean`.

Not in this package: the stochastic projected subgradient method (Section 8.3; `StochasticGradient.lean` has what
the library covers), dual proximal methods (package D).
