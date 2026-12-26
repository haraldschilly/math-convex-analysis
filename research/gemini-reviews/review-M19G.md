### Overall verdict

**No Lean statement in commit `5bd6903` is false or vacuous.**

All five new modules ([PositiveSpanning.lean](ConvexAnalysis/PositiveSpanning.lean), [PatternSearch.lean](ConvexAnalysis/PatternSearch.lean), [SimplexGradient.lean](ConvexAnalysis/SimplexGradient.lean), [ImplicitFiltering.lean](ConvexAnalysis/ImplicitFiltering.lean), [ConjugateDirectionSearch.lean](ConvexAnalysis/ConjugateDirectionSearch.lean)) have sound, non-vacuous statements backed by concrete instantiations in [NonVacuity.lean](verify/NonVacuity.lean), with no lines exceeding 100 characters and no copyright issues (all prose and examples are written in original words).

---

### Verification summary of key mathematical items

1. **`CosineMeasureGe`** ([PositiveSpanning.lean](ConvexAnalysis/PositiveSpanning.lean#L137-L138)):
   - *Zero vectors*: explicitly excluded by `p ≠ 0`, so `0 ∈ D` cannot trivially satisfy `δ * (‖v‖ * ‖p‖) ≤ ⟪v, p⟫_ℝ`.
   - *Trivial space (`H = {0}`)*: `CosineMeasureGe D δ` holds vacuously for all `D` and `δ`, which agrees with `PointedCone.hull ℝ D = ⊤` in `{0}`; `cosineMeasureGe_coordinateDirections_iff` requires `[Nonempty ι]` and `cosineMeasureGe_pair_iff` requires `1 < Module.rank ℝ H`, avoiding degenerate cases.
   - *Negative `δ`*: for nonempty finite `D` of nonzero vectors in a nontrivial space, `CosineMeasureGe D δ ↔ δ ≤ κ(D)` (including negative `δ`); for `D = ∅` or `D = {0}` in a nontrivial space it is false for all `δ`; all pattern-search theorems require `0 < δ`.

2. **`IsPatternSearchRun` and convergence** ([PatternSearch.lean](ConvexAnalysis/PatternSearch.lean#L112-L120)):
   - Faithfully models [NW, Algorithm 9.2] without the stopping test *(exact wording of Algorithm 9.2 in the book: unverified)*: on a successful step, any `p ∈ D k` achieving strict decrease `f (x k + γ k • p) < f (x k) - ρ (γ k)` is allowed with any `γ (k + 1) ≥ γ k`; on an unsuccessful poll (`∀ p ∈ D k, f (x k) - ρ (γ k) ≤ f (x k + γ k • p)`), `x (k + 1) = x k` and `0 < γ (k + 1) ≤ θ * γ k`. Extra search directions of arbitrary length are permitted in `D k` because (9.21)–(9.22) are only required on `{p ∈ D k | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax}`.
   - *Gradient bound after an unsuccessful poll* (`IsUnsuccessfulPoll.norm_gradient_le`): for `g = f' x ≠ 0`, choosing `p ∈ D` with `βmin ≤ ‖p‖ ≤ βmax` and `δ ‖g‖ ‖p‖ ≤ -⟪g, p⟫`, the descent lemma gives `-γ ⟪g, p⟫ ≤ ρ γ + L γ² ‖p‖² / 2`; dividing by `γ ‖p‖ > 0` yields `δ ‖g‖ ≤ ρ γ / (γ ‖p‖) + L γ ‖p‖ / 2 ≤ ρ γ / (γ βmin) + L γ βmax / 2`. The constant `(ρ γ / (γ * βmin) + L * γ * βmax / 2) / δ` is exact and sharper than the `(ρ γ / γ + L βmax² γ / 2) / (δ βmin)` sketched in [package-G.md](research/m19/package-G.md).
   - *`frequently_norm_gradient_lt` and `hrule`*: both disjuncts of `hrule` (`(∃ Φ, ∀ k, γ (k + 1) ≤ Φ * γ k) ∨ ∃ η > 0, ∀ k, η * γ k ≤ γ (k + 1)`) are equivalent to uniform bounds on the expansion or contraction factors, and the proof of `frequently_isUnsuccessfulPoll_and_lt` in both branches is sound (in the `η` branch, assuming no unsuccessful poll after `m` has `γ k < ε`, `γ (k + 1) ≥ η γ k ≥ η ε` forces every subsequent poll to fail, contradicting geometric decay via `θ < 1`). In `tendsto_gradient_of_isUnsuccessfulPoll`, the filter `atTop ⊓ 𝓟 {k | IsUnsuccessfulPoll ...}` is `NeBot` by `frequently_isUnsuccessfulPoll`.

3. **Pattern search counterexample `exists_isPatternSearchRun_quarter_le_norm`** ([PatternSearch.lean](ConvexAnalysis/PatternSearch.lean#L596-L637)):
   - Verified by hand: `f y = y² / 2` (smooth, convex, `1`-Lipschitz gradient, compact level sets, bounded below), `ρ t = t² / 2` (continuous, strictly increasing and positive on `(0, ∞)`, `ρ t / t = t / 2 → 0`), `D = {1, -1}` (cosine measure `1`, unit vectors), `θ = 1 / 8 ∈ (0, 1)`.
   - Iterates `x k = 1/4 + 2^{-(k/2 + 2)} ∈ (1/4, 1/2]`, step sizes `γ (2j) = 1`, `γ (2j + 1) = 2^{-(j + 3)}`.
   - At `k = 2j`: `f (x (2j)) - ρ (1) ≤ 1/8 - 1/2 = -3/8 < 0 ≤ f (x (2j) ± 1)`, so the poll is unsuccessful, `x (2j + 1) = x (2j)`, and `0 < γ (2j + 1) = 2^{-(j+3)} ≤ 1/8 = θ * γ (2j)`.
   - At `k = 2j + 1`: let `a = 2^{-(j + 3)}`, so `x (2j + 1) = 1/4 + 2a`. Taking `p = -1` gives `x (2j + 1) - a = 1/4 + a = x (2j + 2)`, decrease `f (x) - f (x - a) - ρ (a) = a (x - a) = a (1/4 + a) > 0`, and expansion `γ (2j + 2) = 1 ≥ a = γ (2j + 1)`.
   - All iterates satisfy `f' (x k) = x k ≥ 1/4` (with `x k → 1/4`).
   - The prose in [PatternSearch.lean](ConvexAnalysis/PatternSearch.lean#L48-L55) and [ROADMAP.md](ROADMAP.md#L4660-L4663) properly presents this as a remark on the printed Algorithm 9.2 (which omits both bounds), not an error in a theorem of NW, and rightly does not put it in `FINDINGS.md`.

4. **Simplex gradient, finite differences, and implicit filtering** ([SimplexGradient.lean](ConvexAnalysis/SimplexGradient.lean), [ImplicitFiltering.lean](ConvexAnalysis/ImplicitFiltering.lean)):
   - *Simplex gradient*: with `r_i = f(x + s i) - f(x) - ⟪s i, f' x⟫`, `|r_i| ≤ (L / 2) ‖s i‖² ≤ (L / 2) Δ²`, hence `‖r‖₂ ≤ √n (L / 2) Δ²` and `‖g_S - f' x‖ ≤ ‖S⁻¹‖ ‖r‖₂ ≤ (√n / 2) (Δ ‖S⁻¹‖) (L Δ)`. Forward differences give `Δ ‖S⁻¹‖ = 1` and error `√n L |h| / 2`. Both constants are exact.
   - *Central differences (Lemma 9.1)*: subtracting the cubic Taylor bounds at `±ε e` cancels `h(x)` and `(1/2) ε² ⟪A x e, e⟫`, yielding `|(h(x + ε e) - h(x - ε e)) / (2 ε) - ⟪g x, e⟫| ≤ (2 * (L / 6) ε³) / (2 ε) = L ε² / 6` (sharp for `h(t) = L t³ / 6`), plus noise `|(φ(x + ε e) - φ(x - ε e)) / (2 ε)| ≤ 2 η / (2 ε) = η / ε`. Exact.
   - *Forward differences*: `|(h(x + ε e) - h(x)) / ε - ⟪g x, e⟫| ≤ (L / 2) ε² / ε = L ε / 2`, plus noise `|(φ(x + ε e) - φ(x)) / ε| ≤ 2 η / ε`. Exact.
   - *Implicit filtering (Theorem 9.2)*: sound; `implicitFiltering_tendsto_gradient` derives `g (x k) → 0` directly from `D_{ε k} f (x k) → 0` and the central-difference error bound.

5. **`FINDINGS.md` entry on NW Exercise 9.13** ([FINDINGS.md](FINDINGS.md#L331-L342)):
   - The counterexample (`h = 0`, `L_h = 0`, `φ(x) = -1`, `φ(z) = 1` for `z ≠ x`) is mathematically right: `|φ| ≤ 1 = η` everywhere, every forward-difference coordinate equals `(1 - (-1)) / ε = 2 / ε`, exceeding `L_h ε + η / ε = 1 / ε` by a factor of 2.
   - The entry is fair and well-scoped: it describes the issue as a wrong constant in an exercise that does not affect the main text (noting Lemma 9.1 and (8.5)).
   - **Unverified (requires the book / errata lists)**: the exact statement of [NW, Exercise 9.13] (specifically the bound `L_h ε + η / ε` and the definition of `η` as `sup |φ|` on `z ≥ x`, `‖z - x‖∞ ≤ ε`), equation (8.5), the exact constant `L` in Lemma 9.1, and the absence of entries in the May 2008 and Carreira-Perpiñán errata lists.

6. **`IsConjugateDirectionSearch` against NW Algorithm 9.3** ([ConjugateDirectionSearch.lean](ConvexAnalysis/ConjugateDirectionSearch.lean#L127-L139)):
   - Direction shift (`P (k + 1) j = P k (j + 1)` for `j + 1 < n`, `P (k + 1) (n - 1) = z k n - z k 0`), inner exact line searches along `P k 0, …, P k (n - 1)`, and final outer line search from `z k n` along `P (k + 1) (n - 1)` accurately match Powell's basic method (0-indexed: `x 0` = NW's `x_1`, minimizing along `P 0 (n - 1)`). *(Exact numbering/wording of Algorithm 9.3 and Exercise 9.5 in NW: unverified.)*
   - Iteration count `n - 1`: verified (`1` initial line search + `(n - 1)(n + 1) = n² - 1` line searches = `n²` total, yielding `n` mutually `A`-conjugate directions `P (n - 1) 0, …, P (n - 1) (n - 1)` orthogonal to `A (x (n - 1)) - b`).
   - Nonzero-direction hypothesis `hP : ∀ j < n, P (n - 1) j ≠ 0`: sufficient and non-vacuous, though see Finding 10 below.

---

### Numbered findings

1. **Redundant `[CompleteSpace H]` typeclass parameter on finite-dimensional theorems**
   - **Location**:
     - [SimplexGradient.lean](ConvexAnalysis/SimplexGradient.lean#L171): `norm_simplexGradient_sub_le`, `norm_forwardDiffGradient_sub_le`
     - [ImplicitFiltering.lean](ConvexAnalysis/ImplicitFiltering.lean#L107): `abs_inner_centralDiffGradient_sub_le`, `norm_centralDiffGradient_sub_le`, `abs_inner_forwardDiffGradient_sub_le`, `tendsto_gradient_of_tendsto_centralDiffGradient`, `implicitFiltering_tendsto_gradient`, `implicitFiltering_gradient_eq_zero`
     - [PatternSearch.lean](ConvexAnalysis/PatternSearch.lean#L552): `IsUnsuccessfulPoll.norm_gradient_le_of_coordinateDirections`, `IsPatternSearchRun.exists_mapClusterPt_of_coordinateDirections`
   - **Severity**: missing generality or API
   - **What is wrong**: Each of these ten declarations takes a finite `Basis ι ℝ H` or `OrthonormalBasis ι ℝ H` with `[Fintype ι]`, which already implies `FiniteDimensional ℝ H` (via `s.finiteDimensional_of_finite` / `b.toBasis.finiteDimensional_of_finite`) and hence `CompleteSpace H` (via `FiniteDimensional.completeSpace ℝ H`, as already done in [PositiveSpanning.lean](ConvexAnalysis/PositiveSpanning.lean#L106)). Carrying `[CompleteSpace H]` from the section `variable` forces callers on abstract inner product spaces with a finite basis to supply `CompleteSpace H` unnecessarily.
   - **Concrete fix**: Omit `[CompleteSpace H]` on these declarations (or scope `variable [CompleteSpace H]` only to `abs_sub_sub_inner_le_of_lipschitz`, `abs_centralDiff_sub_inner_le`, and the Hilbert-space sections of `PatternSearch.lean`), and derive `have := ...finiteDimensional_of_finite; have := FiniteDimensional.completeSpace ℝ H` inside the proofs.

2. **Redundant `hL0 : 0 ≤ L` and unnecessarily global smoothness hypotheses in `IsUnsuccessfulPoll.norm_gradient_le_of_coordinateDirections`**
   - **Location**: [PatternSearch.lean](ConvexAnalysis/PatternSearch.lean#L552-L569), `IsUnsuccessfulPoll.norm_gradient_le_of_coordinateDirections`
   - **Severity**: missing generality or API
   - **What is wrong**:
     1. `hL0 : 0 ≤ L` is redundant: if `ι` is empty then `‖f' x‖ = 0` and `√(Fintype.card ι) = 0`, so the inequality `0 ≤ 0` holds for every `L : ℝ`; if `ι` is nonempty (`i₀ : ι`) then `0 ≤ ‖f' (x + γ • b i₀) - f' x‖ ≤ L * γ` with `γ > 0` implies `0 ≤ L` (just as `norm_forwardDiffGradient_sub_le` in [SimplexGradient.lean](ConvexAnalysis/SimplexGradient.lean#L275-L279) already avoids `0 ≤ L`).
     2. Unlike `IsUnsuccessfulPoll.norm_gradient_le`, this corollary assumes `HasGradientAt` and `L`-Lipschitzness on all of `H`, even though it only invokes `norm_gradient_le` on `Metric.closedBall x γ`.
   - **Concrete fix**: Drop `hL0 : 0 ≤ L` (deriving `0 ≤ L` in the `Nonempty ι` branch from `hL` at `x + γ • b i₀` and `x`), and replace `hf'` / `hL` with `HasGradientWithinAt` and `L`-Lipschitzness on `Metric.closedBall x γ` (matching `norm_gradient_le`).

3. **`abs_inner_forwardDiffGradient_sub_le` requires differentiability and Lipschitzness on `closedBall x ε` instead of the segment `[x, x + ε • b i]`**
   - **Location**: [ImplicitFiltering.lean](ConvexAnalysis/ImplicitFiltering.lean#L179-L198), `abs_inner_forwardDiffGradient_sub_le`
   - **Severity**: missing generality or API
   - **What is wrong**: The proof only evaluates `abs_sub_sub_inner_le_of_lipschitz` at the endpoints `x` and `x + ε • b i`, so it only needs `hg` and `hL` on `segment ℝ x (x + ε • b i)`, not on the entire closed ball `Metric.closedBall x ε` (which also reaches points with `z < x`, outside the box `z ≥ x`, `‖z - x‖∞ ≤ ε` mentioned in `FINDINGS.md` for Exercise 9.13). Note that `abs_inner_centralDiffGradient_sub_le` in the same file already states `hL` on `segment ℝ (x - ε • b i) (x + ε • b i)`.
   - **Concrete fix**: State `hg` and `hL` on `segment ℝ x (x + ε • b i)` and pass `convex_segment x (x + ε • b i)` to `abs_sub_sub_inner_le_of_lipschitz` (or keep a `closedBall` version if a norm bound over all `i` is added alongside it).

4. **Docstring of `exists_cosineMeasureGe_of_finite` claims a property not present in its Lean conclusion**
   - **Location**: [PositiveSpanning.lean](ConvexAnalysis/PositiveSpanning.lean#L188-L200), `exists_cosineMeasureGe_of_finite`
   - **Severity**: documentation (or missing generality or API)
   - **What is wrong**: The docstring states that `{p ∈ D | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax}` contains "(all elements except `0`, if `0 ∈ D`)". The Lean statement only concludes `CosineMeasureGe {p ∈ D | βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax} δ` without asserting `∀ p ∈ D, p ≠ 0 → βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax`, even though the proof already constructs `βmin` and `βmax` with that property (`hmin` and `hM`).
   - **Concrete fix**: Add `∧ ∀ p ∈ D, p ≠ 0 → βmin ≤ ‖p‖ ∧ ‖p‖ ≤ βmax` to the conclusion of `exists_cosineMeasureGe_of_finite` (using `hmin` and `hM` already in the proof), or delete the parenthetical from the docstring.

5. **`CosineMeasureGe` docstring omits "nonempty" for finite `D`**
   - **Location**: [PositiveSpanning.lean](ConvexAnalysis/PositiveSpanning.lean#L133-L138), `CosineMeasureGe`
   - **Severity**: documentation
   - **What is wrong**: The docstring says "For a finite set `D` of nonzero vectors in a space `≠ 0` this is `δ ≤ κ(D)` with `κ(D) = min_{v ≠ 0} max_{p ∈ D} ⟪v, p⟫ / (‖v‖ ‖p‖)`." For `D = ∅` (which is a finite set of nonzero vectors), `CosineMeasureGe ∅ δ` is `False` for all `δ`, and `max_{p ∈ ∅}` is undefined.
   - **Concrete fix**: Change "a finite set `D`" to "a nonempty finite set `D`".

6. **Imprecise proof summary in `PatternSearch.lean` Implementation notes and slight naming mismatch on the counterexample**
   - **Location**: [PatternSearch.lean](ConvexAnalysis/PatternSearch.lean#L65-L67), [PatternSearch.lean](ConvexAnalysis/PatternSearch.lean#L596), `exists_isPatternSearchRun_quarter_le_norm`
   - **Severity**: documentation / missing generality or API
   - **What is wrong**:
     1. Lines 65–67 say: "The bound for step sizes with one of the two rules uses the next unsuccessful poll after a success for bounded expansion, and the last one before it for bounded contraction." In fact, `tendsto_stepSize` (bounded expansion) bounds `γ (k + 1) ≤ Ψ * γ k < ε` directly after a successful step `k` (once `γ m < ε` and all later successes have `γ k < ε / Ψ`), not via the next unsuccessful poll; and `frequently_isUnsuccessfulPoll_and_lt` (bounded contraction) uses `γ (k + 1) ≥ η * γ k ≥ η * ε` immediately after an unsuccessful poll with `γ k ≥ ε` to rule out a success at `k + 1`.
     2. The theorem `exists_isPatternSearchRun_quarter_le_norm` has conclusion `∀ k, 1 / 4 ≤ x k` (no `norm` in the type, even though `f' (x k) = x k > 0` implies `1 / 4 ≤ ‖f' (x k)‖`).
   - **Concrete fix**: Rewrite lines 65–67 to match the actual inductions in `tendsto_stepSize` and `frequently_isUnsuccessfulPoll_and_lt`. Either rename `exists_isPatternSearchRun_quarter_le_norm` to `exists_isPatternSearchRun_quarter_le` or state `1 / 4 ≤ ‖x k‖` (or `1 / 4 ≤ x k` with `‖x k‖ = x k`).

7. **Prose summaries of Theorem 9.2 omit global Lipschitz Hessian and `ε k > 0`; optlib/ReasBook search skipped**
   - **Location**: [ROADMAP.md](ROADMAP.md#L4668-L4684), [README.md](README.md#L150)
   - **Severity**: documentation
   - **What is wrong**:
     1. Per [common-brief.md](research/m19/common-brief.md), prose should state every hypothesis that matters. In [ROADMAP.md](ROADMAP.md#L4670-L4671) and [README.md](README.md#L150), the summary of Theorem 9.2 (`implicitFiltering_tendsto_gradient`) omits `ε k > 0` (eventually) and that `ROADMAP.md` only mentions twice differentiability everywhere, not that Theorem 9.2 assumes a globally `L`-Lipschitz Hessian `A` (whereas Lemma 9.1 uses `hL` only on the segments `[x - ε eᵢ, x + ε eᵢ]`).
     2. [ROADMAP.md](ROADMAP.md#L4683) notes "optlib and ReasBook were not searched for this package", whereas `AGENTS.md` asks to check optlib and ReasBook before starting a topic (as M19-A, C, D, F did).
   - **Concrete fix**: Add `ε k > 0` (eventually) and "globally `L`-Lipschitz Hessian" to the Theorem 9.2 prose in `ROADMAP.md` (and `ε k > 0` in `README.md`), and run a quick search of optlib and ReasBook for derivative-free / pattern search / simplex gradient / Powell methods and record the result.

8. **Consistency issues in `ROADMAP.md` for milestone M19 as a whole**
   - **Location**: [ROADMAP.md](ROADMAP.md#L3433), [ROADMAP.md](ROADMAP.md#L4705-L4716)
   - **Severity**: documentation
   - **What is wrong**:
     1. With M19-G ticked `[x]`, all of M19 (A–G) is complete and the gap lists in the Coverage table for Beck, NW, and Nesterov have been updated for M19, yet line 4715 still reads "The lists of gaps are updated after M18 (2026-12-25)".
     2. Under `Plan after M19`, item 4 (lines 4705–4708) lists candidate items for the next version of the collected corrections note from M18 and M19-A/B/C/D/F, without mentioning whether `[NW, Exercise 9.13]` (added to `FINDINGS.md` in M19-G) is excluded as a minor exercise slip or included.
     3. On line 3433 (the M17 "Not selected" paragraph), `mirror descent (done in M19-F)` was updated when M19-F landed, while `lower bounds for nonsmooth problems [Nesterov, Theorem 3.2.1]` in the same sentence was not marked `(done in M19-D)`.
   - **Concrete fix**: Update line 4715 to "after M19 (2026-12-26)", add `(done in M19-D)` next to `[Nesterov, Theorem 3.2.1]` on line 3433, and note the disposition of `[NW, Exercise 9.13]` in `Plan after M19`, item 4 (or omit intentionally if minor exercise typos are excluded).

9. **API duplication / docking: `abs_sub_sub_inner_le_of_lipschitz` vs `Convex.descent_lemma` and `abs_sub_sub_inner_sub_le`**
   - **Location**: [SimplexGradient.lean](ConvexAnalysis/SimplexGradient.lean#L176-L187), `abs_sub_sub_inner_le_of_lipschitz` (cf. [Algorithms.lean](ConvexAnalysis/Algorithms.lean#L168-L234) and [LineSearchRates.lean](ConvexAnalysis/LineSearchRates.lean#L754-L796))
   - **Severity**: missing generality or API
   - **What is wrong**: `ROADMAP.md` already flags moving `abs_sub_sub_inner_le_of_lipschitz` to `Algorithms.lean` during docking. Note additionally that `abs_sub_sub_inner_sub_le` in `LineSearchRates.lean` (with `A := 0`, as used in [TrustRegion.lean](ConvexAnalysis/TrustRegion.lean#L933)) already proves the same bound using only Lipschitzness *at `x`* (`∀ z ∈ C, ‖f' z - f' x‖ ≤ L * ‖z - x‖`, rather than all pairs `y, z ∈ C`), and `Convex.descent_lemma`'s own proof in `Algorithms.lean` only ever evaluates `hL` with `x` as the second argument. Also, `abs_le_of_lipschitz_gradient` in `Algorithms.lean` repeats the same `f` and `-f` application of `descent_lemma`.
   - **Concrete fix**: During the M19 docking pass, move `abs_sub_sub_inner_le_of_lipschitz` to `Algorithms.lean` (weakening `hL` in `Convex.descent_lemma` and `abs_sub_sub_inner_le_of_lipschitz` to `∀ z ∈ s, ‖f' z - f' x‖ ≤ L * ‖z - x‖` if desired) and derive `abs_le_of_lipschitz_gradient` from it. *(Note on Mathlib reuse: `interpolationEquiv` / `interpolationInverse` is not a duplicate of `Module.Basis.dualBasis`, which lands in `Module.Dual ℝ H` rather than `EuclideanSpace ℝ ι →L[ℝ] H`, and `PointedCone.hull` is already reused properly in `PositiveSpanning.lean`.)*

10. **`IsConjugateDirectionSearch.map_eq_of_forall_ne_zero` excludes runs that terminate before outer iteration `n - 1`**
    - **Location**: [ConjugateDirectionSearch.lean](ConvexAnalysis/ConjugateDirectionSearch.lean#L225-L238), `IsConjugateDirectionSearch.map_eq_of_forall_ne_zero`
    - **Severity**: missing generality or API
    - **What is wrong**: The hypothesis `hP : ∀ j < n, P (n - 1) j ≠ 0` faithfully matches NW's text ("provided no conjugate direction is zero"), and `ROADMAP.md` explicitly records leaving out the nonzero-step-length form of Exercise 9.5. However, note that if a run reaches the exact minimizer at some `x k` with `k < n - 1` (for example on a diagonal quadratic in `ℝ³` starting from `(1, 1, 0)`), then `z k n = z k 0`, so `P (k + 1) (n - 1) = 0` and `P (n - 1) (k + 1) = 0`, which violates `hP`. Thus `map_eq_of_forall_ne_zero` does not apply to early-terminating runs.
    - **Concrete fix**: Either mention this explicitly in the docstring of `map_eq_of_forall_ne_zero`, or add a companion lemma showing that if `P k 0, …, P k (n - 1)` span `H` and `P (k + 1) (n - 1) = 0` (for positive definite `A`), then `A (x k) = b` already.

11. **Minor proof simplifications**
    - **Location**:
      - [PositiveSpanning.lean](ConvexAnalysis/PositiveSpanning.lean#L253-L255), `eq_zero_of_forall_inner_eq_zero`
      - [SimplexGradient.lean](ConvexAnalysis/SimplexGradient.lean#L158-L167), `existsUnique_interpolation_iff`
    - **Severity**: proof simplification
    - **What is wrong**:
      1. `eq_zero_of_forall_inner_eq_zero` is a direct special case of Mathlib's `InnerProductSpace.ext_inner_right_basis b.toBasis` (already used in the left form in [SimplexGradient.lean](ConvexAnalysis/SimplexGradient.lean#L82)).
      2. In `existsUnique_interpolation_iff`, the `by_cases hι : Nonempty ι` split appears unnecessary because `basisOfLinearIndependentOfCardEqFinrank` and `simplexGradient` do not require `Nonempty ι`.
    - **Concrete fix**: Inline `InnerProductSpace.ext_inner_right_basis b.toBasis` (if preferred) and drop the `Nonempty ι` split in `existsUnique_interpolation_iff`.
