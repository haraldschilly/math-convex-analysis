### Overall verdict

**No Lean statement in commit `059ac51` is false or vacuous.** All constants in the fixed-horizon, dynamic, composite, entropic, Euclidean-comparison, and multiplicative-weights bounds check out algebraically, edge cases (`N = 0`, `L = 0`, `Θ = 0`, `n = 1`, `0 log 0`, zero components in `relativeEntropy`) are handled without leaking junk values, and the counterexample to the quoted statement of Beck's Lemma 9.7 and Theorems 9.8 and 9.12 is mathematically valid.

---

### Numbered findings

1. **Redundant positivity/nontriviality hypotheses in the constant-step average bounds**
   - **Location:** [MirrorDescent.lean](ConvexAnalysis/MirrorDescent.lean#L425-L443) (`mirrorDescent_centerMass_sub_le_of_const`); [EntropicMirrorDescent.lean](ConvexAnalysis/EntropicMirrorDescent.lean#L572-L605) (`entropicDescent_average_sub_le_of_const`)
   - **Severity:** missing generality or API
   - **What is wrong:** `mirrorDescent_centerMass_sub_le_of_const` assumes both `hL0 : 0 < L` and `hΘ0 : 0 < Θ`, unlike `mirrorDescent_bestValue_sub_le_of_const`, which needs neither. Consequently, `entropicDescent_average_sub_le_of_const` has to require `[Nontrivial ι]` (just to get `0 < Real.log (Fintype.card ι)`) and `hL0 : 0 < L`, unlike `entropicDescent_bestValue_sub_le_of_const` (which needs only `[Nonempty ι]` and no `hL0`). Both hypotheses are unnecessary:
     - When `L = 0`: `hL` forces `g k = 0` for all `k ≤ N`, so `hg` gives `f (x k) ≤ f u` for all `k ≤ N`; since `x k ∈ C` and `hf : ConvexOn ℝ C f`, Jensen's inequality gives `f ((N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x k) ≤ f u`, so LHS `≤ 0 =` RHS.
     - When `Θ = 0` (with `L > 0`): `0 ≤ B(u, x 0) ≤ 0` forces `u = x 0`, and the step size is `0`; for each `k ≤ N`, `IsMirrorStep C 0 w' 0 (g k) (x k) (x (k + 1))` at `y = x k` gives `0 ≤ (w' (x (k + 1)) - w' (x k)) (x k - x (k + 1)) = -(B(x k, x (k + 1)) + B(x (k + 1), x k))` by the three-points identity, which with `StrongConvexOn.le_bregmanDist` at `x k` and `x (k + 1)` and `σ > 0` forces `x (k + 1) = x k`; hence every `x k = x 0 = u` and LHS `= 0 =` RHS.
   - **Concrete fix:** Drop `hL0` and `hΘ0` from `mirrorDescent_centerMass_sub_le_of_const` by splitting on `L = 0` and `Θ = 0` as above, and then relax `[Nontrivial ι]` to `[Nonempty ι]` and drop `hL0` in `entropicDescent_average_sub_le_of_const`. (This also resolves the omission of `Θ > 0, L > 0` in the module docstring of [MirrorDescent.lean](ConvexAnalysis/MirrorDescent.lean#L36-L38) and `n ≥ 2, L > 0` in the module docstring of [EntropicMirrorDescent.lean](ConvexAnalysis/EntropicMirrorDescent.lean#L43-L48).)

2. **Non-vacuity witness for `nonempty_subdifferential_of_isMinOn_add_of_mem_interior` leaves `IsMinOn` as an unproved hypothesis**
   - **Location:** [verify/NonVacuity.lean](verify/NonVacuity.lean#L16346-L16368)
   - **Severity:** documentation / non-vacuity witness weakness (the underlying theorem is non-vacuous)
   - **What is wrong:** The `example` quantifies over `{z : ℝ} (hz : IsMinOn ... univ z)` instead of instantiating `z` with an actual minimizer. The kernel therefore does not verify that `hz` is satisfiable simultaneously with the other hypotheses (even though it is, at `z = Real.exp (-1)`).
   - **Concrete fix:** Replace `{z : ℝ} (hz : ...)` with `z = Real.exp (-1)` and prove `IsMinOn ... univ (Real.exp (-1))` (for instance from `InformationTheory.klFun_nonneg` applied to `y / Real.exp (-1)` or from `Real.hasDerivAt_mul_log` giving `0 ∈ ∂(x log x) (e⁻¹)`).

3. **Inconsistent naming between `mirrorDescent_centerMass_sub_le_of_const` and `entropicDescent_average_sub_le_of_const`**
   - **Location:** [MirrorDescent.lean](ConvexAnalysis/MirrorDescent.lean#L425); [EntropicMirrorDescent.lean](ConvexAnalysis/EntropicMirrorDescent.lean#L572)
   - **Severity:** missing generality or API (naming)
   - **What is wrong:** Both theorems state the bound at the unweighted arithmetic mean `(N + 1 : ℝ)⁻¹ • ∑ k ∈ range (N + 1), x k` (neither mentions `Finset.centerMass` in its conclusion), yet `MirrorDescent.lean` uses `_centerMass_` while `EntropicMirrorDescent.lean` uses `_average_`.
   - **Concrete fix:** Use one consistent suffix for the unweighted mean in both files (either `mirrorDescent_average_sub_le_of_const` and `entropicDescent_average_sub_le_of_const`, or `_centerMass_` in both).

4. **Summary of Beck Lemma 9.7's hypotheses omits `ψ` being proper, closed, convex; Theorem 9.24 status is left implicit**
   - **Location:** [FINDINGS.md](FINDINGS.md#L305-L318); [BregmanProx.lean](ConvexAnalysis/BregmanProx.lean#L60-L68), [BregmanProx.lean](ConvexAnalysis/BregmanProx.lean#L165)
   - **Severity:** documentation / citation
   - **What is wrong:**
     - Both `FINDINGS.md` and the module docstring of `BregmanProx.lean` summarize Beck Lemma 9.7's assumptions as "`ω` is proper, closed, convex and differentiable over `dom ∂ω`, that `dom ψ ⊆ dom ω`, and that `ω + δ_(dom ψ)` is strongly convex", omitting that `ψ` is also proper, closed, and convex. (`exists_isMinOn_add_subdifferential_eq_empty` *does* prove `IsProper`, `ConvexFun`, and `LowerSemicontinuous` for `ψ = convexIndicator {0}`, so the Lean counterexample is unaffected.)
     - [BregmanProx.lean](ConvexAnalysis/BregmanProx.lean#L165) cites `[Beck, Theorems 9.8 and 9.24][Beck] without the claim on dom ∂ω`, whereas `FINDINGS.md` and the module docstring do not mention whether Theorem 9.24 (mirror-C step well-definedness) suffers from the same missing assumption or avoids it (exact text of Theorem 9.24 is **unverified** without the book).
   - **Concrete fix:** Add "and `ψ` is proper, closed and convex" to the summary of Beck's hypotheses in `FINDINGS.md` and `BregmanProx.lean`, and check Theorem 9.24 against the book to either add it to `FINDINGS.md` or note why it is unaffected.

5. **Minor docstring inaccuracies**
   - **Location:**
     - [BregmanDistance.lean](ConvexAnalysis/BregmanDistance.lean#L97-L100) (`tendsto_slope_of_hasFDerivWithinAt`)
     - [MirrorDescent.lean](ConvexAnalysis/MirrorDescent.lean#L27), [L36-L45](ConvexAnalysis/MirrorDescent.lean#L36-L45), [L455-L459](ConvexAnalysis/MirrorDescent.lean#L455-L459)
     - [EntropicMirrorDescent.lean](ConvexAnalysis/EntropicMirrorDescent.lean#L43-L48)
   - **Severity:** documentation
   - **What is wrong:**
     - `tendsto_slope_of_hasFDerivWithinAt` says "at `a ∈ C`", while the variable in the signature is `y ∈ C`.
     - The `MirrorDescent.lean` module docstring line 27 states "All conditions are required only up to the horizon `N`", whereas `hw'` and (in the composite theorems) `hm` are required up to `N + 1` (line 69 explains this for `hw'`, but not for `hm`).
     - The `MirrorDescent.lean` module docstring lines 38 and 44 omit that `mirrorDescent_centerMass_sub_le_of_const` and `mirrorDescent_centerMass_sub_le_of_dynamic` require `f` convex on `C` (and currently `Θ, L > 0` for the constant-step one). Similarly, the `EntropicMirrorDescent.lean` module docstring lines 45–47 omits `L > 0` for `entropicDescent_bestValue_sub_le_of_dynamic` (and `f` convex, `n ≥ 2`, `L > 0` for `entropicDescent_average_sub_le_of_const`).
     - `dynamicStep_conditions` docstring mentions `σ ≥ 0`, which is not a Lean hypothesis (the statement holds for `σ < 0` only via `Real.sqrt (2 * σ) = 0`).
   - **Concrete fix:** Change `a ∈ C` to `y ∈ C` in `BregmanDistance.lean`; mention `f` convex / `L > 0` / `N + 1` where applicable in the module docstrings; either add `(hσ : 0 ≤ σ)` or drop `σ ≥ 0` from the docstring of `dynamicStep_conditions`.

6. **Unnecessary heavy import in `BregmanDistance.lean` and small API helpers useful for M21**
   - **Location:** [BregmanDistance.lean](ConvexAnalysis/BregmanDistance.lean#L8-L9)
   - **Severity:** missing generality or API / proof simplification
   - **What is wrong:** `BregmanDistance.lean` imports `ConvexAnalysis.UniformConvexity`, even though it uses nothing from `ConvexAnalysis`—only Mathlib's `StrongConvexOn` / `strongConvexOn_zero` and `HasFDerivWithinAt` / `innerSL`. Also, for M21 (Legendre functions and non-Euclidean proximal gradient), a few small convenience lemmas on `bregmanDist` would avoid repeated boilerplate: `HasFDerivWithinAt` of `bregmanDist w w' · y` (`w' x - w' y`), `bregmanDist w w' x y + bregmanDist w w' y x = (w' y - w' x) (y - x)`, and `ConvexOn ℝ C (fun x ↦ bregmanDist w w' x y)` for convex `w`.
   - **Concrete fix:** Replace `public import ConvexAnalysis.UniformConvexity` in `BregmanDistance.lean` with the minimal Mathlib import (`Mathlib.Analysis.Convex.Strong`), making `BregmanDistance.lean` depend only on Mathlib. Optionally add the three small `bregmanDist` lemmas now or at the start of M21.

7. **Minor cleanup in `MirrorDescent.lean`, `DESIGN.md`, and `ROADMAP.md`**
   - **Location:** [MirrorDescent.lean](ConvexAnalysis/MirrorDescent.lean#L232-L235) (`centerMass_sub_le_div`); [DESIGN.md](DESIGN.md#L17-L21); [ROADMAP.md](ROADMAP.md#L4670)
   - **Severity:** proof simplification / documentation
   - **What is wrong:**
     - Private helper `centerMass_sub_le_div` introduces `{c : ℝ} (hc : f y = c)` only to immediately `subst hc`, and both callers pass `rfl`.
     - `DESIGN.md` Section 1 ("Exceptions" to the Hilbert-space setting) lists LP and Clarke calculus, but does not yet list Bregman distances / mirror descent (which are documented in Section 5).
     - `ROADMAP.md` line 4670 removed "mirror descent (Chapter 9)" from Beck's remaining gaps while leaving the approximate percentage `about 62% (55%)` unchanged.
   - **Concrete fix:** Simplify `centerMass_sub_le_div` by removing `c` and `hc`; optionally add a one-line bullet for Bregman distances / mirror descent under Section 1's exceptions in `DESIGN.md`.

---

### Detailed checks by review topic

#### 1. Statements, constants, index shifts, hypotheses, and junk values
- **`bregmanDist` with explicit `w'`:** Good design. `bregmanDist_self` and `bregmanDist_add_bregmanDist_sub` hold for arbitrary `w, w'`. Wherever sign or strong-convexity bounds are used (`StrongConvexOn.le_bregmanDist`, `ConvexOn.bregmanDist_nonneg`, `bregmanDist_eq_zero_iff`), `HasFDerivWithinAt w (w' y) C y` is explicitly required at `y`.
- **`IsMirrorStep` and equivalence with minimization:** `isMirrorStep_iff_isMinOn` holds for convex `h, w`, `t ≥ 0`, and `x' ∈ C → HasFDerivWithinAt w (w' x') C x'`; no differentiability at `x` is needed (only `y ↦ -w' x (y - x)` enters, which is affine for any `w' x`). In `isMirrorStep_innerSL_iff`, `hne : C.Nonempty` is genuinely needed because `IsProxAt (· + convexIndicator ∅)` is vacuously true while `IsMirrorStep ∅` is false.
- **Hypotheses on `w'` in the rates:** `IsMirrorStep.mul_le` needs `hw'` only at `x` (for `B(x', x) ≥ σ/2 ‖x' - x‖²`); `mirrorDescent_sum_le` needs `hw'` for `k < N` (keeping `-B(u, x N)`); the `sum_sub_le` / `bestValue` / `centerMass` theorems need `hw'` up to `N + 1` to drop `-B(u, x (N + 1)) ≤ 0`, which is genuinely needed when `w'` is not assumed globally to be a derivative.
- **Index shifts and constants (recomputed):**
  - `N` is the last iterate index (`0 ≤ k ≤ N`, `N + 1` points `x 0, …, x N`, `N + 1` steps `k = 0, …, N`) throughout `MirrorDescent.lean` and the optimization rates of `EntropicMirrorDescent.lean`; `multiplicativeWeights_regret_le*` uses `range N` (`N` rounds) consistently. (Exact index numbering in Beck Theorems 9.16, 9.18, 9.26, 9.27 is **unverified** without the book.)
  - Constant steps `τ = √(2 Θ σ) / (L √(N + 1))`: numerator `≤ Θ + (L² / (2 σ)) (N + 1) (2 Θ σ / (L² (N + 1))) = 2 Θ`; denominator `(N + 1) τ = √(N + 1) √(2 Θ σ) / L`; ratio `= √(2 Θ) L / (√σ √(N + 1))`. Exact.
  - Dynamic steps `√(2 σ) / (L √(k + 1)) ≤ t k` and `t k ‖g k‖ ≤ √(2 σ) / √(k + 1)`: `∑_{k ≤ N} t_k² ‖g_k‖² / (2 σ) ≤ ∑_{k ≤ N} 1 / (k + 1) ≤ 1 + log (N + 1)`; `∑_{k ≤ N} t_k ≥ (√(2 σ) / L) √(N + 1)`; ratio `≤ L (B(u, x 0) + 1 + log (N + 1)) / (√(2 σ) √(N + 1))`. Exact (and holds for `N = 0`).
  - Composite dynamic steps `t k = √(2 σ) / (L √(k + 1))`: `t 0 = √(2 σ) / L`, nonincreasing, adds `(√(2 σ) / L) (h (x 0) - m)` to `D = B(u, x 0)`. Exact.
  - Euclidean comparison on the simplex: `‖u - x 0‖₂² / 2 = (∑ u_i² - 1 / n) / 2 ≤ (1 - 1 / n) / 2`, so `Θ = (1 - 1 / n) / 2`, `σ = 1`, `√(2 Θ) = √(1 - 1 / n)`. Exact.
- **Junk values:** Division by `L = 0` is handled cleanly in `mirrorDescent_bestValue_sub_le_of_const`, `entropicDescent_bestValue_sub_le_of_const`, `projectedSubgradient_simplex_bestValue_sub_le`, and `multiplicativeWeights_regret_le_sqrt`. `Real.log 0 = 0` matches `0 log 0 = 0` in `negEntropy`. Every theorem on `relativeEntropy x y` carries either `∀ i, y i = 0 → x i = 0` or `∀ i, 0 < y i` (and `relativeEntropy_uniform_le` has `u ∈ probabilitySimplex ι`, forcing `card ι ≥ 1` and `(card ι : ℝ)⁻¹ > 0`).

#### 2. Entropic mirror descent
- **Pinsker's inequality:** `three_mul_sq_le_mul_klFun` proves `3 (r - 1)² ≤ (2 r + 4) (r log r - r + 1)` on `[0, ∞)` via the derivative `4 ((r + 1) log r - 2 (r - 1))` and `Real.le_log_one_add_of_nonneg`; homogenizing and applying Cauchy–Schwarz yields `(∑ |x i - y i|)² / 2 ≤ relativeEntropy x y` with the sharp constant `1/2`. (Exact match with [Tsybakov, Lemma 2.5] is **unverified** without the book, though this is the standard proof.)
- **Strong convexity in `ℓ₁`:** `strongConvexOn_negEntropy` deduces `1`-strong convexity on the entire closed simplex (including the boundary) from `combo_negEntropy_sub` and Pinsker's inequality at the convex combination `z = b x + c y` (`z i = 0` forces `x i = y i = 0` for `b, c > 0`), yielding `(1/2)(b c² + c b²) ‖x - y‖₁² = b c (1/2) ‖x - y‖₁²`. Completely airtight.
- **Closed form and positivity:** `entropicStep_pos`, `entropicStep_mem`, `sum_mul_add_relativeEntropy_eq`, `isMinOn_iff_eq_entropicStep`, `isMirrorStep_entropicStep`, and `entropicDescent_pos` are all verified and clean.
- **Constants `log n` and multiplicative weights:** `relativeEntropy_uniform_le` gives `≤ log n`. With `η > 0`, `multiplicativeWeights_regret_le` gives `log n / η + η N L² / 2`; with `η = √(2 log n / N) / L`, `multiplicativeWeights_regret_le_sqrt` gives `L √(2 N log n)` (also covering `N = 0`, `L = 0`, and `n = 1`). Exact.

#### 3. Counterexample to Beck Lemma 9.7 and Theorems 9.8 and 9.12 (`FINDINGS.md` and `BregmanProx.lean`)
- **Hand check of the counterexample:** On `ℝ`, `ω(x) = x log x + ι_{[0, ∞)}(x)` is proper, closed, convex, has `dom ω = [0, ∞)` and `dom ∂ω = (0, ∞) = int (dom ω) ≠ ∅`, and is smooth on `dom ∂ω`; `ψ = ι_{0}` is proper, closed, convex, with `dom ψ = {0} ⊆ dom ω`, and `ω + δ_{dom ψ} = ω + ψ` is `σ`-strongly convex for every `σ > 0` (since its domain is a singleton). For every `a ∈ ℝ`, the unique minimizer of `ω(x) + (a x + ψ(x))` is `z = 0`, where `∂ω(0) = ∅`. Taking `a = 0` refutes Lemma 9.7 as quoted, arbitrary `a` refutes Theorem 9.8 as quoted, and `a = -ω'(b)` for any `b ∈ dom ∂ω` (e.g., `b = 1`) refutes Theorem 9.12 as quoted.
- **Fairness and corrected version:** The entry in [FINDINGS.md](FINDINGS.md#L305-L320) is fair: it states explicitly that existence and uniqueness still hold, that only `z ∈ dom ∂ω` fails, and that the convergence rates of mirror descent in Chapter 9 are unaffected because the algorithm starts in `C ∩ dom ∂ω`. The corrected statements (`nonempty_subdifferential_of_isMinOn_add_of_mem_interior` with `dom ψ ∩ int (dom ω) ≠ ∅` in finite dimension, and `nonempty_subdifferential_of_isMinOn_add` with continuity of `ω` at a point of `dom ψ ∩ dom ω` in Hilbert space) are right; under Beck's assumptions on `ω` (proper, convex, differentiable in the ambient space over `dom ∂ω`), `dom ∂ω = int (dom ω)` holds, so `dom ψ ∩ int (dom ω) ≠ ∅` is indeed `dom ψ ∩ dom ∂ω ≠ ∅` (and is also equivalent to `ri (dom ψ) ∩ ri (dom ω) ≠ ∅`). See Finding 4 for the minor omissions (`ψ` proper/closed/convex in prose; Theorem 9.24).
- **Unverified against the book:** Whether Beck's printed Assumption 9.1, Assumption 9.3, Lemma 9.7, Theorem 9.8, Theorem 9.12, and Theorem 9.24 actually omit `dom ψ ∩ dom ∂ω ≠ ∅` (or `C ∩ dom ∂ω ≠ ∅`), whether Beck's proof cites Theorem 3.40, and whether Beck's (9.25) defines the entropy on the open orthant are **unverified** because the book is not available here.

#### 4. API, duplication, and M21 readiness
- **Reuse and duplication:** Good reuse throughout: `strongConvexOn_half_norm_sq` was cleanly moved from `Smoothing.lean` to `UniformConvexFun.lean`; `ConvexOn.sum_mul_sub_le_of_centerMass` in `ProjectedSubgradient.lean` was generalized to vector spaces rather than duplicated; `bestValue_sub_le_div` in `BestValue.lean` is distinct from `Algorithms.le_div_of_two_mul_sum_mul_le`; `StrongConvexOn.le_bregmanDist` in normed spaces genuinely generalizes `Gradient.StrongConvexOn.add_hasGradientWithinAt_add_le` (which relies on the Hilbert-space `f - m/2 ‖·‖²` trick); `StrongConvexOn.existsUnique_isMinOn` in `UniformConvexFun.lean` works in arbitrary Banach spaces (unlike `UniformConvexity.StrongConvexFun.existsUnique_isMinOn`, which uses Hilbert-space affine minorants); `InformationTheory.klFun_nonneg` and `Real.convexOn_mul_log` / `Real.hasDerivAt_mul_log` are reused from Mathlib, and avoiding `InformationTheory.klDiv` (`ENNReal` on measures) and `Real.negMulLog` (opposite sign) is the right API call.
- **M21 readiness:** `bregmanDist w w' x y` and `IsMirrorStep C h w' t g x x'` fit M21's non-Euclidean proximal gradient method cleanly—`IsMirrorStep` already has the exact composite variational inequality needed for relative smoothness without assuming strong convexity of `w`, and `isMirrorStep_iff_isMinOn` requires only convexity of `w` and `h`. For Legendre functions (`EReal`-valued, `[R, Section 26]`), M21 will naturally supply its own interiority/existence results on `int (dom ω)` and bridge to `bregmanDist` via `(ω ·).toReal`. See Finding 6 for minor helper lemmas that would be helpful for M21.

#### 5. Documentation, citations, and copyright
- All public declarations have docstrings, line lengths in all new/modified Lean files are ≤ 100 characters, `README.md` and `ROADMAP.md` accurately reflect the package (aside from the small points in Findings 1, 4, 5, 7), and `docs/references.bib` entries (`Tsybakov2009`, `ChenTeboulle1993`) are properly formatted (bibliographic details and Beck/Tsybakov theorem numbers are **unverified** without the source texts).
- Prose, proofs, and examples are written in the library's own words with no sign of copying from Beck or Tsybakov.
