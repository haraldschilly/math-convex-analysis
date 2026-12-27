### Verdict

**No Lean statement in commit `e7e82772` is false or vacuous.** All theorems in [OneVariable.lean](ConvexAnalysis/Semialgebraic/OneVariable.lean) and [Choice.lean](ConvexAnalysis/Semialgebraic/Choice.lean) are mathematically sound, non-vacuous (and well witnessed in [NonVacuity.lean](verify/NonVacuity.lean#L19881-L19996)), and sufficient for package M27-E.

---

### Summary of checks on focus items 1–7

1. **Subsets of the line & filter dichotomy ([OneVariable.lean](ConvexAnalysis/Semialgebraic/OneVariable.lean#L107-L237)):**
   - `exists_finset_forall_uIcc`, `isSemialgebraic_of_ordConnected`, and `isSemialgebraic_real_iff_exists_sUnion` are sound and clean.
   - **Which filters satisfy `[TendstoIxxClass Icc l l]` and `l ≤ cofinite`:** `TendstoIxxClass Icc l l` gives a filter basis of order-connected sets (intervals), and `l ≤ cofinite` forces the intersection of those intervals to be empty. Consequently, the filters `l : Filter ℝ` satisfying both hypotheses are **precisely** `⊥`, `atTop`, `atBot`, `𝓝[>] a`, and `𝓝[<] a` (`a : ℝ`) — and no others (in particular `𝓝 a`, `pure a`, `𝓝[≠] a`, `cocompact ℝ`, and `cofinite` are all excluded).
   - **At `l = ⊥` and at infinity (`atTop`, `atBot`):** At `l = ⊥`, `eventually_or_eventually_not`, `exists_tendsto_ereal`, `exists_tendsto_or`, and `exists_tendsto_of_norm_le` are all true (`exists_tendsto_of_norm_le` explicitly handles `l = ⊥` via `l.eq_or_neBot`). At `atTop` and `atBot`, both hypotheses hold (via `Filter.atTop_le_cofinite` / `Filter.atBot_le_cofinite` and Mathlib's `TendstoIxxClass` instances) and all four statements are right.
2. **Monotonicity, limits, and bounded curves ([OneVariable.lean](ConvexAnalysis/Semialgebraic/OneVariable.lean#L242-L670)):**
   - `IsSemialgebraicFun.exists_finset_continuousAt_strictMonoOn`: handles `I = ∅` and singleton `I = {t₀}` cleanly; `t ∉ Z` gives two-sided `ContinuousAt h t`, and `strictMonoOn_of_local` / `exists_eq_of_local` apply to any `OrdConnected` set disjoint from `Z` (including closed/half-open intervals).
   - `IsSemialgebraic.exists_finset_continuousAt_strictMonoOn`: values of `h` outside `s` play no role because `s.indicator h` agrees with `h` on `s` and the finite set `s \ interior s` is added to `Z`, ensuring every `t ∈ s \ Z` lies in `interior s` (so two-sided `ContinuousAt h t` holds regardless of `h` outside `s`). Edge cases `s = ∅`, `s = {x}`, `I = ∅`, `I = {t₀}` all behave properly.
   - `isSemialgebraicFun_indicator`: `[FiniteDimensional ℝ W]` is genuinely needed because when `s = ∅`, `{p | p.1 ∈ ∅ ∧ f p.1 = p.2} = ∅` is semialgebraic for any `W`, whereas `IsSemialgebraicFun (∅.indicator f)` requires `FiniteDimensional ℝ W`.
   - `exists_tendsto_ereal`, `exists_tendsto_or`, `exists_tendsto_of_norm_le`, `exists_finset_continuousAt`: hypotheses are minimal (`hγ.finiteDimensional` removes the need for `[FiniteDimensional ℝ W]`).
3. **Growth bound & length bound `L` ([OneVariable.lean](ConvexAnalysis/Semialgebraic/OneVariable.lean#L674-L912)):**
   - Recomputed `exists_mvPolynomial_eval_eq_zero`, `abs_pow_mul_pow_le`, `exists_abs_pow_le_zero`, `exists_abs_pow_le`, `exists_norm_sub_le_sub`, and `exists_norm_sub_pow_le`: all algebra and edge cases (including `h = 0`, single-monomial `Q`, `finrank ℝ W = 0`) check out.
   - In `exists_norm_sub_le_sub`: `0 ≤ L t` on `Ioo a b` is not a separate conjunct but follows in one line from `0 ≤ ‖γ t - q‖ ≤ L t`; `MonotoneOn L (Ioo a b)` follows from `0 ≤ ‖γ t - γ s‖ ≤ L t - L s`; `Tendsto L (𝓝[>] a) (𝓝 0)` is proved inside the proof (`hL0`) and is derivable from `0 ≤ L t` and `L t ^ N ≤ t - a`, but is not exposed in the conclusion (see Finding 3).
4. **Semialgebraic choice ([Choice.lean](ConvexAnalysis/Semialgebraic/Choice.lean#L65-L220)):**
   - Unbounded, empty, and non-closed fibres are all handled correctly; the induction over coordinates (`exists_choice_pi`), the infinite-dimensional parameter reduction via `V ⧸ M`, and the fibre-only dependence `∀ v v', (∀ w, (v, w) ∈ S ↔ (v', w) ∈ S) → g v = g v'` are all sound.
   - `[FiniteDimensional ℝ W]` is strictly necessary (by `IsSemialgebraicFun.finiteDimensional`); no dimension hypothesis on `V` is needed.
   - `exists_isSemialgebraicFun_lt_sInf_add` is valid even when `f v '' C v` is not bounded below: `Real.lt_sInf_add_pos` works without `BddBelow`, because when `sInf = 0` for an unbounded-below set, `0 + ε v` is not a lower bound so there still exists `w ∈ C v` with `f v w < 0 + ε v`. The docstring accurately records the `sInf = 0` convention.
   - However, `linePick` checks `if sInf A ∈ A` before `if BddBelow A`, which contradicts its own docstring on `A = univ` and on unbounded-below sets containing `0` (see Finding 1).
5. **Curve selection ([Choice.lean](ConvexAnalysis/Semialgebraic/Choice.lean#L225-L275)):**
   - `exists_curve_of_frequently` and `exists_curve_of_mem_closure` are sound, and `exists_curve_of_mem_closure` thoughtfully uses `toEuclidean` so no `SemialgebraicNorm W` instance is required. Compared with the usual curve selection lemma, `exists_curve_of_mem_closure` omits `γ 0 = x` and `ContinuousOn γ (Ico 0 b)` (see Finding 2); omitting `C¹`/Nash regularity is intentional and documented.
6. **Readiness for package M27-E:**
   - **Yes, this is sufficient for package E.** Together with item 0 of [package-E.md](research/m27/package-E.md) (`isSemialgebraic_graph`, `isSemialgebraic_frechet`) and `hasKLExponentAtWith_iff_frechet` in [KLExponent.lean](ConvexAnalysis/KLExponent.lean#L284-L308), the full chain goes through for any finite-dimensional real inner product space `H`: dichotomy (`eventually_nhdsGT_or`) on nonemptiness of `C t`, selection of `(γ t, v t)` via `exists_isSemialgebraicFun_lt_sInf_add` with `f _ p = ‖p.2‖` (bounded below by `0`) and `ε t = t`, convergence of bounded `γ` (`exists_tendsto_of_norm_le`), length/growth bound `L` (`exists_norm_sub_le_sub`), dichotomy on `{t | t ^ (N - 1) ≤ (4 * m t) ^ N}` (polynomial powers, so `semialg` applies without `rpow`), and the curve lemma on `[t / 2, t]` (which uses `0 ≤ L (t / 2)` from `0 ≤ ‖γ (t / 2) - q‖ ≤ L (t / 2)` and `L t ^ N ≤ t`, yielding KL exponent `1 - 1 / N ∈ [0, 1)` directly, even for `N = 1`).
7. **Attribution, licence, citations, external claims, and duplication:**
   - No duplication with other files in `ConvexAnalysis/` was found. Line lengths in both new files are ≤ 100 characters. Apache-2.0 copyright/attribution headers and citation tags (`part of`, `variant of`) follow [AGENTS.md](AGENTS.md) and [DESIGN.md](DESIGN.md).
   - **Unverified (require external sources / repositories not present in this worktree):**
     - Whether Mathlib master already has `nhdsGT_le_cofinite`, `nhdsLT_le_cofinite`, or any of the local-monotonicity helpers, and the exact status/topics of Mathlib PRs 26398, 28700, 38397, 42026 cited in [OneVariable.lean](ConvexAnalysis/Semialgebraic/OneVariable.lean#L79-L83).
     - Claims about the contents, commit hash `60e2b6115f79362c3e0f96899499808f451c494d`, authors, and file paths of `chrisflav/oka`, and claims about `TauCetiProject/TauCeti` and `google-deepmind/formal-papers` (PaperLib) in [OneVariable.lean](ConvexAnalysis/Semialgebraic/OneVariable.lean#L1-L19), [Choice.lean](ConvexAnalysis/Semialgebraic/Choice.lean#L41-L47), and [ROADMAP.md](ROADMAP.md#L5249-L5267).
     - The exact numbering and content of `[Kurdyka, Lemma 2][Kurdyka1998]` and `[Kurdyka, Proposition 1][Kurdyka1998]` (including whether the proof of Proposition 1 uses that choice operator) and the bibliographic metadata of `Kurdyka1998` in [docs/references.bib](docs/references.bib#L1473-L1482).

---

### Findings

1. **Location:** [Choice.lean](ConvexAnalysis/Semialgebraic/Choice.lean#L30-L35), [Choice.lean (`linePick`, `linePick_mem`)](ConvexAnalysis/Semialgebraic/Choice.lean#L67-L115)  
   **Severity:** documentation (and dead branch in proof)  
   **What is wrong:** `linePick` tests `if sInf A ∈ A` before `if BddBelow A`. Because Mathlib defines `sInf A = 0` whenever `¬ BddBelow A`, for any unbounded-below set `A` containing `0` (such as `A = univ` or `A = Iio 5`), `sInf A = 0 ∈ A`, so `linePick A` takes the first branch and returns `0` rather than `sSup {x | Iio x ⊆ A} - 1`. In particular:
   - The docstring of `linePick` (lines 70–71) falsely states `"(the point -1 if A is the whole line, where the supremum is 0 by convention)"` — actually `linePick univ = 0`, not `-1`.
   - The module docstring (lines 30–35) and `linePick` docstring misdescribe what `linePick` chooses on unbounded-below sets containing `0` (for `Iio 5`, it picks `0` from the `sInf = 0` convention, not `5 - 1 = 4`).
   - In `linePick_mem` (lines 110–115), the `¬ BddAbove {x | Iio x ⊆ A}` branch is unreachable dead code, since `¬ BddAbove {x | Iio x ⊆ A}` implies `A = univ`, which implies `0 = sInf A ∈ A` and was already caught by `h1`.
   *(No theorem is false: `linePick_mem`, `isSemialgebraicFun_linePick`, and `exists_isSemialgebraicFun_mem` all remain valid.)*  
   **Concrete fix:** Swap the outer `if`s in `linePick` so `BddBelow A` is checked first:
   ```lean
   private noncomputable def linePick (A : Set ℝ) : ℝ :=
     if BddBelow A then
       if sInf A ∈ A then sInf A
       else sInf A + sSup {d | 0 < d ∧ d ≤ 1 ∧ Ioo (sInf A) (sInf A + d) ⊆ A} / 2
     else sSup {x | Iio x ⊆ A} - 1
   ```
   and swap the two `IsSemialgebraicFun.ite` calls in `isSemialgebraicFun_linePick` (`h4` outside, `h3` inside). Then the implementation matches both docstrings (including returning `-1` on `univ`) and makes the `¬ hb` branch of `linePick_mem` live.

2. **Location:** [Choice.lean (`IsSemialgebraic.exists_curve_of_mem_closure`)](ConvexAnalysis/Semialgebraic/Choice.lean#L245-L275)  
   **Severity:** missing generality or API  
   **What is wrong:** Compared with the standard curve selection lemma (a continuous semialgebraic curve `γ : [0, b) → W` with `γ 0 = x` and `γ t ∈ A` for `t ∈ (0, b)`), the statement does not constrain `γ 0` (in the proof, the fibre at `t = 0` is empty, so `γ 0` is an arbitrary value) and gives `ContinuousOn γ (Ioo 0 b)` plus `Tendsto γ (𝓝[>] 0) (𝓝 x)` instead of `γ 0 = x` and `ContinuousOn γ (Ico 0 b)`.  
   **Concrete fix:** Redefine the returned curve as `γ' := fun t ↦ if t = 0 then x else γ t` (semialgebraic by `IsSemialgebraicFun.ite` / `semialg`). This adds ~5 lines and lets the theorem conclude `γ 0 = x ∧ ContinuousOn γ (Ico 0 b) ∧ (∀ t ∈ Ioo 0 b, γ t ∈ A)` (which also immediately implies `Tendsto γ (𝓝[>] 0) (𝓝 x)`).

3. **Location:** [OneVariable.lean (`IsSemialgebraicFun.exists_norm_sub_le_sub`)](ConvexAnalysis/Semialgebraic/OneVariable.lean#L827-L904)  
   **Severity:** missing generality or API  
   **What is wrong:** The proof already establishes `hL0 : Tendsto L (𝓝[>] a) (𝓝 0)` (lines 857–860), and the docstring describes `L` as bounding the curve length from `q` to `γ t`, yet `Tendsto L (𝓝[>] a) (𝓝 0)` is omitted from the conclusion. While callers can recover it from `0 ≤ ‖γ t - q‖ ≤ L t` and `L t ^ N ≤ t - a` (and package E on `[t / 2, t]` only needs `0 ≤ L (t / 2)`), re-deriving `L → 0` takes several lines whenever a caller wants `L(a+) = 0` directly.  
   **Concrete fix:** Add `Tendsto L (𝓝[>] a) (𝓝 0)` to the conclusion of `exists_norm_sub_le_sub` and pass `hL0` in the `refine` on line 892.

4. **Location:** [OneVariable.lean (`nhdsGT_le_cofinite`, `nhdsLT_le_cofinite`)](ConvexAnalysis/Semialgebraic/OneVariable.lean#L198-L207)  
   **Severity:** missing generality or API  
   **What is wrong:** `nhdsGT_le_cofinite` and `nhdsLT_le_cofinite` are named in exact parallel to Mathlib's root lemma `nhdsNE_le_cofinite`, but are not marked `protected`. By [DESIGN.md Section 5](DESIGN.md#L73-L74) ("a lemma named like a Mathlib root lemma is `protected`"), adding them to Mathlib root later would cause ambiguity errors in files that `open ConvexAnalysis`.  
   **Concrete fix:** Mark both theorems `protected`, or verify whether Mathlib already provides them (**unverified**).

5. **Location:** [OneVariable.lean (`IsSemialgebraic.eventually_nhdsGT_of_frequently`)](ConvexAnalysis/Semialgebraic/OneVariable.lean#L218-L223) and [Choice.lean (`linePick_mem`)](ConvexAnalysis/Semialgebraic/Choice.lean#L106)  
   **Severity:** missing generality or API  
   **What is wrong:** `eventually_nhdsGT_of_frequently` is stated only for `𝓝[>] a`, whereas the proof works unchanged for any `l : Filter ℝ` with `[TendstoIxxClass Icc l l]` and `hl : l ≤ cofinite` (for instance, `linePick_mem` in `Choice.lean` line 106 manually repeats `(hA.eventually_or_eventually_not atBot_le_cofinite).resolve_right`).  
   **Concrete fix:** Add `IsSemialgebraic.eventually_of_frequently` for general `l` with `[TendstoIxxClass Icc l l]` and `hl : l ≤ cofinite` as `(hS.eventually_or_eventually_not hl).resolve_right h`, and derive `eventually_nhdsGT_of_frequently` (and optionally `eventually_nhdsLT_of_frequently`) from it.

6. **Location:** [DESIGN.md](DESIGN.md#L168-L169)  
   **Severity:** documentation  
   **What is wrong:** The sentence `"The ends of intervals are filters l such as 𝓝[>] a and atTop, with the hypothesis l ≤ cofinite."` omits `[TendstoIxxClass Icc l l]`. The hypothesis `l ≤ cofinite` alone is insufficient (it holds for `𝓝[≠] a` and `cofinite`, where the dichotomy and limit theorems fail).  
   **Concrete fix:** Change `"with the hypothesis l ≤ cofinite"` to `"with the hypotheses TendstoIxxClass Icc l l and l ≤ cofinite"`.

7. **Location:** [OneVariable.lean (`IsSemialgebraicFun.exists_norm_sub_le_sub`)](ConvexAnalysis/Semialgebraic/OneVariable.lean#L861-L869)  
   **Severity:** proof simplification  
   **What is wrong:** The proof obtains both `Z₀` from `hγ.exists_finset_continuousAt` and `Z i` from `(hi i).exists_finset_continuousAt_strictMonoOn`, and takes `Z₀ ∪ Finset.univ.biUnion Z`. Since `e : W ≃L[ℝ] (Fin (finrank ℝ W) → ℝ)` is a homeomorphism, continuity of every coordinate `e (γ t) i` outside `Z i` already implies continuity of `γ` outside `Finset.univ.biUnion Z` (just as `exists_finset_continuousAt` itself proves), so `Z₀` is redundant.  
   **Concrete fix:** Drop `Z₀` and deduce `hγc : ContinuousOn γ (Ioo a b)` directly from `hc : ∀ i, ContinuousOn (fun t ↦ e (γ t) i) (Ioo a b)` via `continuousOn_pi` and `e.symm.continuous`.

8. **Location:** [OneVariable.lean](ConvexAnalysis/Semialgebraic/OneVariable.lean#L78-L94), [Choice.lean](ConvexAnalysis/Semialgebraic/Choice.lean#L35-L55), [docs/references.bib](docs/references.bib#L1473-L1482)  
   **Severity:** citation *(unverified)*  
   **What is wrong:** Citation formatting and tags (`part of [Kurdyka, Lemma 2][Kurdyka1998]`, `variant of [Kurdyka, Proposition 1][Kurdyka1998]`) conform to `site/book_index.py` rules, and `BochnakCosteRoy1998` is properly cited by chapter in `## References`. However, the exact theorem numbers in Kurdyka (1998) (`Lemma 2` for monotonicity, `Proposition 1` for curve selection and its choice operator) and the bibliographic metadata for `Kurdyka1998` in `docs/references.bib` cannot be verified from the repository alone (**unverified**).  
   **Concrete fix:** If not already checked directly against the published PDF of Kurdyka (1998) and Crossref, confirm the numbering of `Lemma 2` and `Proposition 1` and the BibTeX fields before release.
