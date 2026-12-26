### Overall verdict

**No Lean statement in commit `f690b6e` is false, and no Lean statement is vacuous.**

All algebraic derivations—the KL exponent definition and its `infEDist`/derivative equivalences, monotonicity in `θ`, noncritical points, the Polyak–Łojasiewicz and convex growth constants, the four real-sequence recursions (`α = 0`, `α ≤ 1`, superlinear order `1 / α`, and sublinear `1 < α ≤ 2`), the tail-sum length bounds, the index shifts, the case where `r k = 0` from some index on, and the `(a, b)` constants for the proximal point method (`1 / (2 γ₁)`, `1 / γ₀`), proximal gradient (`(1 - γ₁ L) / (2 γ₁)`, `γ₀⁻¹ + L`), and PALM (`(1 - γ⁻¹) / (2 τ₁)`, `M + 3 / τ₀`)—were independently recomputed and check out. The statements moved from `KurdykaLojasiewicz.lean` keep their exact names and are at least as strong as before (`ConvexFun.hasKLPropertyAt_of_growth` weakened `1 ≤ p` to `0 < p`, though see Finding 1). No line in the new or modified `.lean` files exceeds 100 characters, and every public declaration has a docstring.

---

### Findings

1. **Degeneracy of the `0 < p < 1` case in convex power growth**
   - **Location:** [ConvexAnalysis/KLExponent.lean](ConvexAnalysis/KLExponent.lean#L298-L362) (`ConvexFun.hasKLExponentAtWith_of_growth`, `ConvexFun.hasKLPropertyAt_of_growth`), [ROADMAP.md](ROADMAP.md#L5146-L5148)
   - **Severity:** documentation (and minor API design note)
   - **What is wrong:** If `f` is convex, `f x₀ = r`, `c > 0`, `0 < p < 1`, and `f x ≥ r + c ‖x - x₀‖^p` near `x₀`, then `dom f = {x₀}` (i.e., `f y = ⊤` for every `y ≠ x₀`): indeed, if `y ≠ x₀` had `f y ≤ t` for some `t : ℝ`, convexity along `x_λ = x₀ + λ (y - x₀)` for small `λ ∈ (0, 1)` would give `c λ^p ‖y - x₀‖^p ≤ λ (t - r)`, so `c ‖y - x₀‖^p ≤ λ^(1 - p) (t - r) → 0` as `λ → 0⁺`, a contradiction. The theorems are **not vacuous** (they hold for `f = r + ι_{x₀}`), so relaxing `1 ≤ p` to `0 < p` is technically sound. However, for `dom f = {x₀}`, `HasKLExponentAtWith c' f x₀ θ` holds trivially for *every* `θ : ℝ` and *every* `c' > 0` (this is the isolated-point case of `hasKLPropertyAt_of_eventually_eq_top`). The docstring ("For `p < 1` this exponent is negative; then `0` is an exponent too, by `ConvexAnalysis.HasKLExponentAtWith.mono`") and `ROADMAP.md` ("now for `p > 0` instead of `p ≥ 1`") make it sound as though `0 < p < 1` covers a substantive class of convex functions.
   - **Concrete fix:** Either keep `0 < p` and state explicitly in the docstring and `ROADMAP.md` that for `0 < p < 1` convexity forces `dom f = {x₀}` (an isolated point of the domain, where every `θ` and `c` trivially work), or restrict back to `1 ≤ p`.

2. **Incorrect docstring remark on `q → 0` as `N → ∞` when `θ < 1 / 2`**
   - **Location:** [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L703-L705) (`IsDescentSeqTo.eventually_forall_le_pow`)
   - **Severity:** documentation
   - **What is wrong:** The docstring says: "for `θ < 1 / 2` it [the factor `q = (1 + a / (c b)² g ^ (2 θ - 1))⁻¹`] tends to `0` as `N → ∞`". This is false whenever `g = (f (x N)).toReal - (f z).toReal = 0` eventually—which *always* happens for `θ = 0` (included by `hθ0 : 0 ≤ θ`, via `eventually_forall_eq`) and can happen for `0 < θ < 1 / 2` if the sequence terminates finitely. For `g = 0` and `2 θ - 1 < 0`, Lean's `Real.rpow` evaluates `0 ^ (2 θ - 1) = 0`, so `q = (1 + 0)⁻¹ = 1` (not `0`), and `q` tends to `1`, not `0`. (The Lean inequality itself stays true as `0 ≤ 1^k * 0`.)
   - **Concrete fix:** Qualify the remark: "for `θ < 1 / 2`, along indices with `g > 0`, `q` tends to `0` as `N → ∞` (once `g = 0`, the sequence has already attained `f z` and the expression for `q` evaluates to `1`)."

3. **Polyak–Łojasiewicz characterization is an unconditional `↔`, stronger than stated in the docstring**
   - **Location:** [ConvexAnalysis/KLExponent.lean](ConvexAnalysis/KLExponent.lean#L283-L296) (`hasKLExponentAtWith_of_polyakLojasiewicz`)
   - **Severity:** missing generality or API / documentation
   - **What is wrong:** The docstring says: "The converse holds with `f x > f z` (`ConvexAnalysis.hasKLExponentAtWith_coe_iff`)." Because `μ > 0`, `2 * μ * (f x - f z) ≤ ‖∇ f x‖ ^ 2` holds automatically whenever `f x ≤ f z` (`2 * μ * (f x - f z) ≤ 0 ≤ ‖∇ f x‖ ^ 2`). Hence the converse holds near `z` *without* the condition `f x > f z`.
   - **Concrete fix:** Strengthen `hasKLExponentAtWith_of_polyakLojasiewicz` to an `↔` lemma (or add `hasKLExponentAtWith_half_iff_polyakLojasiewicz`), and update the docstring accordingly.

4. **Redundant hypothesis `hbot : ∀ y, ⊥ < f y` in `proximalPoint_rates_of_hasKLExponentAt` (and stronger than needed in `proximalPoint_isDescentSeqTo`)**
   - **Location:** [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L894-L929) (`proximalPoint_isDescentSeqTo`, `proximalPoint_rates_of_hasKLExponentAt`)
   - **Severity:** missing generality or API
   - **What is wrong:** `proximalPoint_tendsto_of_hasKLPropertyAt` in [ConvexAnalysis/KurdykaLojasiewicz.lean](ConvexAnalysis/KurdykaLojasiewicz.lean#L1039-L1055) already proves `∀ y, ⊥ < f y` from `⊥ < f z`, `LowerSemicontinuousAt f z`, `IsProxAt`, and a subsequence converging to `z`. In `proximalPoint_rates_of_hasKLExponentAt`, `hKL` gives `f z ∈ ℝ` (so `⊥ < f z`), making `hbot : ∀ y, ⊥ < f y` completely redundant; in `proximalPoint_isDescentSeqTo`, `⊥ < f z` alone suffices. (Similarly, `hgbot` in `proxGrad_rates_of_hasKLExponentAt`/`proxGrad_eventually_forall_le_pow` and `hfbot`/`hgbot` in `palm_rates_of_hasKLExponentAt` follow from `hKL` + `LowerSemicontinuousAt` + `IsProxAt`, though keeping them matches `PALM.lean`.)
   - **Concrete fix:** Factor the `∀ y, ⊥ < f y` deduction out of `proximalPoint_tendsto_of_hasKLPropertyAt` as a lemma in `KurdykaLojasiewicz.lean`, drop `hbot` from `proximalPoint_rates_of_hasKLExponentAt`, and weaken `hbot` to `⊥ < f z` in `proximalPoint_isDescentSeqTo`.

5. **Redundant hypothesis `hL0 : 0 ≤ L` in `proxGrad_rates_of_hasKLExponentAt` (mismatch with its docstring)**
   - **Location:** [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L974-L999) (`proxGrad_rates_of_hasKLExponentAt`)
   - **Severity:** missing generality or API / documentation
   - **What is wrong:** The docstring claims "The hypotheses on `f`, `g` and the steps are those of `ConvexAnalysis.proxGrad_tendsto_of_hasKLPropertyAt`", yet `proxGrad_rates_of_hasKLExponentAt` adds `(hL0 : 0 ≤ L)`, which `proxGrad_tendsto_of_hasKLPropertyAt` ([ConvexAnalysis/PALM.lean](ConvexAnalysis/PALM.lean#L1014-L1019)) does not assume. Because `L` does not appear in the conclusion of `proxGrad_rates_of_hasKLExponentAt`, `hL0` is redundant: passing `max L 0` to `proxGrad_isDescentSeqTo` preserves `hL` (`L ≤ max L 0`) and `hγ₁L` (`γ₁ * max L 0 = max (γ₁ * L) 0 < 1` since `γ₁ > 0`). (In `proxGrad_isDescentSeqTo` and `proxGrad_eventually_forall_le_pow`, `L` appears in `b = γ₀⁻¹ + L`, so `hL0` is genuinely needed there when `H` is a subsingleton.)
   - **Concrete fix:** Remove `hL0 : 0 ≤ L` from `proxGrad_rates_of_hasKLExponentAt` by invoking `proxGrad_isDescentSeqTo` with `L' = max L 0`.

6. **Missing finite-termination theorem in `section Sequence` (fact hidden inside `IsDescentSeqTo.eventually_forall_eq`)**
   - **Location:** [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L290-L515) (`section Sequence`) and [lines 673–692](ConvexAnalysis/KLRates.lean#L673-L692) (`IsDescentSeqTo.eventually_forall_eq`)
   - **Severity:** missing generality or API
   - **What is wrong:** The Implementation notes ([ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L67-L69)) state that when the Łojasiewicz inequality holds from a known index on, the normed-space sequence results give the rates from that index. `section Sequence` provides the linear (`le_pow_and_tsum_le_pow_of_descent`) and sublinear (`le_rpow_and_tsum_le_rpow_of_descent`) regimes from index `0`, but has no finite-termination counterpart for `θ = 0`. Instead, the proof that `r k = 0` plus sufficient decrease freezes `x` (`x (k + j) = x k = z`) is hidden inside `IsDescentSeqTo.eventually_forall_eq`.
   - **Concrete fix:** Extract a public lemma in `section Sequence` (e.g. `eq_of_descent_of_zero`) showing that under `h1` and `∀ k, 0 < r (k + 1) → 1 ≤ D * ‖x (k + 1) - x k‖`, for every `k ≥ D ^ 2 / a * r 0` and `j`, `r (k + j) = 0 ∧ x (k + j) = x k` (and `x k = z` if `x → z`), and use it in `IsDescentSeqTo.eventually_forall_eq`.

7. **Incomplete docstrings on what "for all large `N` / `k`" means**
   - **Location:** [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L568-L569) (`IsDescentSeqTo.exists_eventually_tsum_le`), [lines 650–658](ConvexAnalysis/KLRates.lean#L650-L658) (`IsDescentSeqTo.eventually_forall_eq`), [lines 724–737](ConvexAnalysis/KLRates.lean#L724-L737) (`IsDescentSeqTo.eventually_succ_le_mul_rpow`), [lines 1002–1025](ConvexAnalysis/KLRates.lean#L1002-L1025) (`proxGrad_eventually_forall_le_pow`), [ROADMAP.md](ROADMAP.md#L5153-L5154)
   - **Severity:** documentation
   - **What is wrong:**
     - `exists_eventually_tsum_le` says "The bound holds as soon as the iterates stay in the neighbourhood of `z` and the range of values of the KL inequality", omitting the requirement `k ≥ 1` (needed because `f (x 0)` may be `⊤`, in which case `(f (x 0)).toReal = 0` is a junk value and the bound can fail at `k = 0`). The same `N ≥ 1` caveat is omitted in `ROADMAP.md` line 5153.
     - Unlike `eventually_forall_le_pow` and `eventually_forall_le_rpow` (which explicitly state "`Large` means that from `N` on the inequality of `eventually_rpow_le` holds, and `N ≥ 1`"), `eventually_forall_eq`, `eventually_succ_le_mul_rpow`, and `proxGrad_eventually_forall_le_pow` do not state what "for all large `N`" / "for all large `k`" depends on.
   - **Concrete fix:** Mention `k ≥ 1` in `exists_eventually_tsum_le` (and `N ≥ 1` in `ROADMAP.md`), and add the same one-sentence explanation of "large" (referencing `eventually_rpow_le`) to `eventually_forall_eq`, `eventually_succ_le_mul_rpow`, and `proxGrad_eventually_forall_le_pow`.

8. **Overly narrow signatures on newly public helper lemmas**
   - **Location:**
     - [ConvexAnalysis/KurdykaLojasiewicz.lean](ConvexAnalysis/KurdykaLojasiewicz.lean#L291-L294) (`exists_coe_of_lt_of_lt`),
     - [ConvexAnalysis/PALM.lean](ConvexAnalysis/PALM.lean#L232-L236) (`palm_const_pos`),
     - [ConvexAnalysis/PALM.lean](ConvexAnalysis/PALM.lean#L650-L659) (`nonempty_effectiveDomain_of_add_lt_top`),
     - [ConvexAnalysis/PALM.lean](ConvexAnalysis/PALM.lean#L776-L779) (`proxGrad_const_pos`)
   - **Severity:** missing generality or API
   - **What is wrong:** Several private helpers were exported without cleaning up their public interfaces:
     - `exists_coe_of_lt_of_lt` has a generic name but hardcodes the upper bound `(r : EReal) + η` instead of an arbitrary `(s : EReal)`.
     - `nonempty_effectiveDomain_of_add_lt_top` assumes `(hfbot : ∀ x, ⊥ < f x) (hgbot : ∀ y, ⊥ < g y)` globally even though it only uses `⊥ < f x` and `⊥ < g y` at the given points `x, y`, and returns only `.Nonempty` instead of `f x < ⊤ ∧ g y < ⊤`.
     - `palm_const_pos` and `proxGrad_const_pos` take the unused step sequences `s` and `γ` (`hs : ∀ k, s k ∈ Icc τ₀ τ₁`, `hγ : ∀ k, γ k ∈ Icc γ₀ γ₁`) solely to extract `0 < τ₁` / `0 < γ₁` at `k = 0`.
   - **Concrete fix:** Generalize `exists_coe_of_lt_of_lt` to `(h1 : (r : EReal) < e) (h2 : e < (s : EReal))` (with `r + η` as an easy specialization via `EReal.coe_add`); weaken `nonempty_effectiveDomain_of_add_lt_top` to pointwise `⊥ < f x` and `⊥ < g y`; simplify `palm_const_pos` / `proxGrad_const_pos` to take `0 < τ₁` / `0 < γ₁` (or keep them private and inline the 2-line positivity proof in `KLRates.lean`).

9. **Minor proof duplication with Mathlib (`le_geom`) and `PALM.lean`**
   - **Location:**
     - [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L195-L204) (`le_inv_pow_mul_of_rpow_succ_le_mul_sub`),
     - [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L1109-L1111) (`palm_rates_of_hasKLExponentAt`),
     - [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L961-L968) vs [ConvexAnalysis/PALM.lean](ConvexAnalysis/PALM.lean#L1020-L1024)
   - **Severity:** proof simplification
   - **What is wrong:**
     - `le_inv_pow_mul_of_rpow_succ_le_mul_sub` proves by manual induction what Mathlib's `le_geom` (already used across `LineSearchRates.lean`, `ConvergenceRates.lean`, `Algorithms.lean`, etc.) gives in one line.
     - `palm_rates_of_hasKLExponentAt` duplicates the 3-line proof of `PALM.lean`'s `private theorem continuous_of_lipschitzOnWith_isBounded` ([ConvexAnalysis/PALM.lean](ConvexAnalysis/PALM.lean#L509-L513)).
     - `private theorem nonempty_effectiveDomain_of_nonempty` in `KLRates.lean` duplicates the inline proof in `proxGrad_tendsto_of_hasKLPropertyAt`.
   - **Concrete fix:** Replace the induction in `le_inv_pow_mul_of_rpow_succ_le_mul_sub` with `le_geom hq k fun j _ ↦ succ_le_inv_mul_of_rpow_succ_le_mul_sub hC hα hr h j`. Optionally share the two small helpers.

10. **Minor documentation issues in `verify/NonVacuity.lean` and `DESIGN.md`**
    - **Location:**
      - [verify/NonVacuity.lean](verify/NonVacuity.lean#L4233-L4234) (`hasKLExponentAtWith_halfSq`),
      - [verify/NonVacuity.lean](verify/NonVacuity.lean#L303-L304) (module docstring),
      - [DESIGN.md](DESIGN.md#L149-L152)
    - **Severity:** documentation
    - **What is wrong:**
      - In `hasKLExponentAtWith_halfSq`, the docstring writes `` `2 (x² / 2) = (x²)' ² ` ``, which is off by a factor of `4` (`(x²)' = 2 x`); it should be `((x² / 2)')²`.
      - The module docstring of `verify/NonVacuity.lean` still lists `isKLFunction_norm` and `isKLFunction_norm_sq` under `KurdykaLojasiewicz`, though both moved to `KLExponent`.
      - `DESIGN.md` lines 151–152 were updated to document `HasKLExponentAtWith` / `HasKLExponentAt`, but still describe descent sequences only as raw hypotheses and do not mention the new `IsDescentSeqTo` structure used in `KLRates.lean`.
    - **Concrete fix:** Fix `(x²)' ²` to `((x² / 2)')²` in `verify/NonVacuity.lean`; move `isKLFunction_norm`, `isKLFunction_norm_sq` to the `KLExponent` entry in `verify/NonVacuity.lean`; add a brief mention of `IsDescentSeqTo` in `DESIGN.md` line 152.

11. **Citations, bibliographic metadata, and copyright/overlap checks (`unverified` without the papers)**
    - **Location:** [ConvexAnalysis/KLExponent.lean](ConvexAnalysis/KLExponent.lean), [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean), [docs/references.bib](docs/references.bib#L1480-L1517)
    - **Severity:** citation
    - **What is wrong / unverified:** Citation syntax and `site/book_index.py` tag phrases conform to `AGENTS.md`, no unsupported claims of novelty appear, and the prose reads as original. However, without the paper texts or Crossref access in this review, the following are **unverified**:
      - `[Li–Pong, Definition 2.3][LiPong2018]`, `[Li–Pong, Lemma 2.1][LiPong2018]`, `[Li–Pong, Remark 5.1][LiPong2018]`, and `[Li–Pong, Theorem 5.1]` in `ROADMAP.md` (arXiv:1602.02915v6).
      - `[Frankel–Garrigos–Peypouquet, Theorem 3][FrankelGarrigosPeypouquet2015]`, `Theorem 4` (parts `(i)`–`(iii)`), and `Theorem 5` (arXiv:1405.1357).
      - `[Bento–Mordukhovich–Mota–Nesterov, Theorems 2 (i) and 3 (i)][BentoMordukhovichMotaNesterov2025]` and `Theorem 2 (ii)` (including whether Theorem 2 (ii) states superlinear convergence without an order; arXiv:2407.00812v2).
      - Bibliographic metadata in `docs/references.bib` for `LiPong2018`, `FrankelGarrigosPeypouquet2015`, and `BentoMordukhovichMotaNesterov2025` (note that `BentoMordukhovichMotaNesterov2025` omits a `pages`/article-number field).
      - `tools/text_overlap.py` check against extracted paper texts (unverified without the texts).
      - Minor consistency note: `KurdykaLojasiewicz.lean` notes in `## References` that `[BST, Remark 3.4]` uses the numbering of the authors' public version; `KLExponent.lean` and `KLRates.lean` omit that note in their `## References` (though `docs/references.bib` includes it).
    - **Concrete fix:** Verify the cited theorem/remark numbers and Crossref fields (in particular `pages`/article number for `BentoMordukhovichMotaNesterov2025`), and optionally add the "authors' public version" note on the BST reference in `KLExponent.lean` and `KLRates.lean`.

12. **Optional API bridge to `ConvergenceRates.lean`**
    - **Location:** [ConvexAnalysis/KLRates.lean](ConvexAnalysis/KLRates.lean#L812-L822) (`IsDescentSeqTo.rates`, `IsDescentSeqTo.eventually_forall_le_pow`, `IsDescentSeqTo.eventually_succ_le_mul_rpow`)
    - **Severity:** missing generality or API (low priority)
    - **What is wrong:** `KLRates.lean` does not connect to the repository's rate predicates in `ConvergenceRates.lean` (`ConvergesQLinearly` for values via `k = 1` in `eventually_forall_le_pow`, `ConvergesWithQOrder (1 / (2 * θ))` and `ConvergesQSuperlinearly` for values via `eventually_succ_le_mul_rpow` when `0 < θ < 1 / 2`, and `ConvergesRLinearly` for iterates via `rates` when `θ ≤ 1 / 2`). Using `=O[atTop]` uniformly across all regimes in `rates` is clean and consistent with keeping bridges in `ConvergenceRateBridges.lean`.
    - **Concrete fix:** Optionally add short bridge lemmas in `ConvergenceRateBridges.lean` during a later docking pass if desired.
