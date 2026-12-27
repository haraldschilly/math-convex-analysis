# M26-B. The Lagrange multiplier rule

Sources: [Clarke, Theorems 6.1.1, 6.1.3, Remark 6.1.2, Proposition 6.3.1, the paragraph on Mangasarian–Fromovitz in Section 6.3]; [Beck,
Lemma 3.76, Theorem 3.77]. Rules: `research/m19/common-brief.md`, `AGENTS.md`. Background: `survey.md`, Section 5. The sketches are hand
arguments; verify each step.

Existing API: package A, `Ekeland.lean`, `clarkeDeriv_add_of_hasStrictFDerivAt`, `upperSemicontinuous_clarkeDeriv`, `clarkeDeriv_add_le`.

Suggested files: `ClarkeOuterChain.lean` (short), `ClarkeMultiplierRule.lean`.

1. **Key lemma** (any normed spaces; also needed in C and E):
   ```lean
   theorem clarkeDeriv_comp_add_of_hasStrictFDerivAt_outer {Φ : E → Y} {N : Y → ℝ} {N' : Y →L[ℝ] ℝ} {u : E} {U : Set E} {K : ℝ≥0}
       (hU : U ∈ 𝓝 u) (hΦ : LipschitzOnWith K Φ U) (hN : HasStrictFDerivAt N N' (Φ u)) (ψ : E → ℝ) (v : E) :
       clarkeDeriv (N ∘ Φ + ψ) u v = clarkeDeriv (N' ∘ Φ + ψ) u v
   ```
   With the corollary `∂_C (N ∘ Φ) u = ∂_C (N' ∘ Φ) u`.
2. **The residual.** For `w = (a, b, c)` in `ℝ × ℝⁿ × ℝᵐ` with the Euclidean norm, `N w = ‖(a⁺, b⁺, c)‖`: Lipschitz with constant 1, and
   where positive strictly differentiable with gradient `(a⁺, b⁺, c) / N w`. Work with index types `ι`, `κ` (`Fintype`) and
   `EuclideanSpace`; state it once so that C can use it without the component `a`. The squares of `max · 0` are `C¹`.
3. **An approximate rule**, the common core of B and C: for a point `u` that minimizes `N ∘ Φ + σ ‖· - u‖` over `C` near `u` with
   `N (Φ u) > 0`, there is a unit multiplier `t` with nonnegative components at `a` and `b`, zero where `w` is not positive, such that
   `0 ≤ clarkeDeriv (t ∘ Φ + k * infDist · C) u v + σ ‖v‖` for all `v`, if `k` exceeds the Lipschitz constant plus `σ`.
4. **Multiplier rule** [Clarke, Theorem 6.1.1]. `E` complete, `C` closed, `f`, `g i`, `h j` Lipschitz near `x`, `x` a local solution. For
   every `k` above a Lipschitz constant of `[f, g, h]` near `x` there are `λ ≥ 0`, `r ≥ 0`, `s`, not all zero, with `r i * g i x = 0` and
   `0 ∈ ∂_C (λ f + ∑ r i g i + ∑ s j h j + k ‖(λ, r, s)‖ infDist · C) x`. Steps in `survey.md`, Section 5. Closedness of `C` near `x`
   suffices.
5. **Consequences:** the separated form with `∂_C f x`, `∂_C (g i) x`, `∂_C (h j) x` and `N_C x`; Hilbert version; Pareto points with
   several objectives [Clarke, Theorem 6.1.3] (prove item 4 for a family of objectives if that costs little); Fritz John for strictly
   differentiable data; Fritz John for convex functions without equalities [Beck, Theorem 3.77].
6. **`λ = 1`:** a predicate for "no nonzero abnormal multiplier" at `x`; it holds under Slater for convex `g`, `C` without equalities
   [Clarke, Proposition 6.3.1], and under MFCQ for strictly differentiable data with `C = univ`. Compare with
   `IsLocalMinOn.exists_isKKTPoint_of_mfcqAt` (sign convention `c i ≥ 0`) and give one translation lemma. Do not rewrite the smooth files.

**Witnesses:** `min x + |y|` subject to `|x| - y = 0`, a nonsmooth equality, at a point where the multipliers can be computed; `min x`
subject to `x ^ 2 = 0`, where only `λ = 0` is possible; a problem with nonconvex `C`.

**Notes.** [Beck, Theorem 3.77] has real-valued convex functions in finite dimension, which are locally Lipschitz, so it follows from item
4; in infinite dimension assume continuity at `x`. A direct proof with the max rule needs no completeness: compare and keep the more general
statement. Functions that are only differentiable, not strictly, are not covered by item 4; say so in the docstring.

**Adapt or compare:** nothing found with Lipschitz equalities. OptimizationDynamics `ClarkeConstraints` and `ClarkeEqIneq` have other
hypotheses (`survey.md`, Section 2); compare in the docstring.

**Left out:** the alternate rule 6.2; the general max rule 2.8.2; infinitely many constraints.
