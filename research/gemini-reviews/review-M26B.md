### Summary and verdict

**No Lean statement in commit `b3441f9` is false or vacuous.**

Across the four new files ([ClarkeOuterChain.lean](ConvexAnalysis/ClarkeOuterChain.lean), [ConstraintResidual.lean](ConvexAnalysis/ConstraintResidual.lean), [ConvexAlternative.lean](ConvexAnalysis/ConvexAlternative.lean), [ClarkeMultiplierRule.lean](ConvexAnalysis/ClarkeMultiplierRule.lean)) and the changed files ([KKT.lean](ConvexAnalysis/KKT.lean), [ClarkeBanach.lean](ConvexAnalysis/ClarkeBanach.lean), [Clarke.lean](ConvexAnalysis/Clarke.lean)), all Lean statements are mathematically sound, all hypotheses are satisfiable, and no pre-existing theorem in `KKT.lean`, `ClarkeBanach.lean`, or `Clarke.lean` was weakened (pre-existing signatures in `KKT.lean` and `Clarke.lean` are unchanged; `ClarkeBanach.lean` strictly adds the dual max rule). The core architecture—outer linearization, the Euclidean residual, Ekeland + exact penalization on a locally complete set `C ∩ closedBall`, and the `ℓ²`-scaled penalty in `clarkeLagrangian`—is sound and well-matched to packages C and E. Note in particular that `NoAbnormalMultiplierAt g h C k x` is genuinely neither monotone nor antitone in `k` (e.g., on `ℝ` with `C = {0}`, `x = 0`, `g(y) = -|y| + y/2`, it is false for `k ∈ [0, 1/2]`, true for `k ∈ (1/2, 3/2)`, and false for `k ≥ 3/2`, and at `k = 1 < K = 3/2` no `l = 1` multiplier exists for `f(y) = y`), which confirms that coupling `k` with `K` in `exists_isClarkeMultiplier_one` and requiring `∃ᶠ k in atTop` in `exists_kkt_dual` / `exists_kkt` are mathematically necessary.

---

### Findings

1. **Claiming active-only Slater strictly weakens Clarke Proposition 6.3.1**
   - **Location:** [FINDINGS.md](FINDINGS.md#L1488-L1495), [ClarkeMultiplierRule.lean](ConvexAnalysis/ClarkeMultiplierRule.lean#L573-L588) (`noAbnormalMultiplierAt_of_slater`), [ROADMAP.md](ROADMAP.md#L5524).
   - **Severity:** documentation / citation (and optional missing generality).
   - **What is wrong:** `FINDINGS.md` and the docstring of `noAbnormalMultiplierAt_of_slater` ("more general than [Clarke, Proposition 6.3.1][Clarke] ... Clarke asks this of all constraints") present restricting Slater's condition to active constraints (`∃ z ∈ C, ∀ i, g i x = 0 → g i z < 0`) as a weakening of Proposition 6.3.1. At any feasible point `x ∈ C` (`∀ i, g i x ≤ 0`), under the theorem's hypotheses (`[Fintype ι]`, `Convex ℝ C`, `∀ i, ConvexOn ℝ univ (g i)`, `∀ i, ContinuousAt (g i) x`), strict feasibility on the active constraints is **logically equivalent** to strict feasibility on all constraints: take `z_t = (1 - t) • x + t • z ∈ C` for sufficiently small `t ∈ (0, 1]`; active constraints stay strictly negative by convexity and the finitely many inactive ones stay strictly negative by continuity at `x`. (The two differ only at infeasible points `x`, which Proposition 6.3.1 does not concern.) What *is* genuinely weaker than Clarke's standing Banach/closed-set hypotheses is dropping completeness of `E` and closedness of `C`.
   - **Concrete fix:** Either (a) genuinely weaken `noAbnormalMultiplierAt_of_slater`, `IsLocalMinOn.exists_kkt_dual_of_slater`, and `IsLocalMinOn.exists_kkt_of_slater` so that convexity is required only for active indices `g i x = 0` (with inactive `g i` only locally Lipschitz near `x`), in which case active-only Slater is strictly weaker; or (b) keep the statements and revise `FINDINGS.md`, `noAbnormalMultiplierAt_of_slater`, and `ROADMAP.md` to state that active-only Slater is an equivalent convenience form at feasible points, and that the actual weakening of Proposition 6.3.1 is dropping closedness of `C` and completeness of `E`.

2. **Strict penalty bound `K < k` can be weakened to `K ≤ k` using already-proved machinery**
   - **Location:** [ConstraintResidual.lean](ConvexAnalysis/ConstraintResidual.lean#L405-L435) (`exists_multiplier_of_tendsto`); [ClarkeMultiplierRule.lean](ConvexAnalysis/ClarkeMultiplierRule.lean#L158-L230) (`exists_multiplier_of_eventually_exists_le`), [L329-L368](ConvexAnalysis/ClarkeMultiplierRule.lean#L329-L368) (`IsLocalMinOn.exists_isClarkeMultiplier`, `IsLocalMinOn.exists_isClarkeMultiplier_one`).
   - **Severity:** missing generality or API.
   - **What is wrong:** `zero_mem_clarkeSubdifferentialDual_of_tendsto_multiplier` already handles a varying penalty sequence `k : α → ℝ` with `Tendsto k l (𝓝 k₀)`, but `exists_multiplier_of_tendsto` right below it fixes a constant `k : ℝ` (passing `tendsto_const_nhds`). As a result, `exists_multiplier_of_eventually_exists_le`, `exists_isClarkeMultiplier`, and `exists_isClarkeMultiplier_one` all require the strict inequality `hk : (K : ℝ) < k` (to ensure `K + σ ≤ k` for small `σ > 0`), excluding `k = K`.
   - **Concrete fix:** Generalize `exists_multiplier_of_tendsto` to take `{k : α → ℝ} {k₀ : ℝ} (hk : Tendsto k l (𝓝 k₀))` (passing `hk.mono_left hl'` to `zero_mem_clarkeSubdifferentialDual_of_tendsto_multiplier`). Then in `exists_multiplier_of_eventually_exists_le`, pass `k + σ` over `σ ∈ Ioo 0 1` (so `K + σ ≤ k + σ` holds whenever `(K : ℝ) ≤ k`, and `k + σ → k`), weakening `hk : (K : ℝ) < k` to `hk : (K : ℝ) ≤ k` in all three multiplier rules (and enabling `k = K` in package C's metric regularity as well).

3. **Inaccurate prose in `CONTENTS.md` ("a closed set, in normed spaces")**
   - **Location:** [CONTENTS.md](CONTENTS.md#L173).
   - **Severity:** documentation.
   - **What is wrong:** The table entry for `ClarkeMultiplierRule.lean` states "with inequalities, equalities and a closed set, in normed spaces". In a non-complete normed space, closedness of `C` does not imply `∃ V ∈ 𝓝 x, IsComplete (C ∩ V)` (for instance `C = univ` is closed, not locally complete).
   - **Concrete fix:** Change "and a closed set, in normed spaces" to "and a locally complete set (any closed set in a Banach space), in normed spaces".

4. **Unrecognized citation tag in `ClarkeBanach.lean`, missing tag on `exists_isClarkeMultiplier`, and missing link in `FINDINGS.md`**
   - **Location:** [ClarkeBanach.lean](ConvexAnalysis/ClarkeBanach.lean#L770) (`clarkeSubdifferentialDual_iSup_subset`); [ClarkeMultiplierRule.lean](ConvexAnalysis/ClarkeMultiplierRule.lean#L329-L335) (`IsLocalMinOn.exists_isClarkeMultiplier`); [FINDINGS.md](FINDINGS.md#L1493-L1495).
   - **Severity:** citation / documentation.
   - **What is wrong:**
     - `clarkeSubdifferentialDual_iSup_subset` writes `the inclusion of [Clarke, Proposition 2.3.12][Clarke]`. `"the inclusion of"` is not recognized by `TAGS` in [site/book_index.py](site/book_index.py#L129-L145), so the index gives it no `"part"` tag (unlike `Clarke.lean`'s `clarkeSubdifferential_iSup_subset`, which writes `part of [Clarke, Proposition 2.3.12][Clarke]`).
     - `IsLocalMinOn.exists_isClarkeMultiplier` cites `[Clarke, Theorem 6.1.1][Clarke]` without a tag, whereas `exists_multiplier_of_eventually_exists_le` uses `more general than [Clarke, Theorem 6.1.3][Clarke]` and `FINDINGS.md` lists Theorem 6.1.1 under "Weaker hypotheses than in the source".
     - The `FINDINGS.md` entry for `Clarke, Theorems 6.1.1 and 6.1.3, Proposition 6.3.1` links `exists_multiplier_of_eventually_exists_le`, `exists_fritzJohn_dual_of_inequalities`, and `noAbnormalMultiplierAt_of_slater`, omitting a link to `IsLocalMinOn.exists_isClarkeMultiplier` (the Theorem 6.1.1 statement).
   - **Concrete fix:**
     - Change `the inclusion of` to `part of` in `clarkeSubdifferentialDual_iSup_subset`.
     - Align the tag on `IsLocalMinOn.exists_isClarkeMultiplier` with `exists_multiplier_of_eventually_exists_le` (use `more general than`, or `variant of` if Clarke's printed penalty constant differs in ways not strictly implied by `k > K`—see Unverified items below).
     - Add [`IsLocalMinOn.exists_isClarkeMultiplier`](ConvexAnalysis/ClarkeMultiplierRule.lean#L336) to the `Lean:` list in `FINDINGS.md`.

5. **API gaps for package C and minor Dual/Hilbert and signature asymmetries**
   - **Location:** [ClarkeMultiplierRule.lean](ConvexAnalysis/ClarkeMultiplierRule.lean#L149-L156) (`isComplete_inter_closedBall`), [L560-L571](ConvexAnalysis/ClarkeMultiplierRule.lean#L560-L571) (`noAbnormalMultiplierAt_of_clarkeDeriv_neg`), [L627-L848](ConvexAnalysis/ClarkeMultiplierRule.lean#L627-L848); [ClarkeOuterChain.lean](ConvexAnalysis/ClarkeOuterChain.lean#L133-L157).
   - **Severity:** missing generality or API.
   - **What is wrong:**
     - `isComplete_inter_closedBall` is `private` in `ClarkeMultiplierRule.lean`, even though package C's metric regularity (applying `exists_residual_eq_zero_or_approx_multiplier` to balls `closedBall y ρ ⊆ V` around moving `y ∈ C`) needs the exact same lemma.
     - Package C's value-function theorem (item 5) also needs the closed-graph property of `IsClarkeMultiplier` in `(x, l, r, s)` (immediate from `zero_mem_clarkeSubdifferentialDual_of_tendsto_multiplier`); adding `isClarkeMultiplier_of_tendsto` (and `isClarkeMultiplier_zero`) would make `IsClarkeMultiplier` self-contained for C.
     - In `noAbnormalMultiplierAt_of_clarkeDeriv_neg`, `hind : ∀ s : κ → ℝ, -∑ j, s j • h' j ∈ clarkeNormalConeDual C x → s = 0` carries an unnecessary leading negation: since `s` is universally quantified over `κ → ℝ`, `∑ j, s j • h' j ∈ clarkeNormalConeDual C x → s = 0` is equivalent and cleaner for callers.
     - Dual/Hilbert asymmetries: `IsLocalMinOn.exists_weights_of_iSup`, `IsLocalMinOn.exists_kkt_dual_of_clarkeDeriv_neg`, and `noAbnormalMultiplierAt_of_forall` have no Hilbert-space counterparts; `exists_fritzJohn_dual_of_inequalities` is multi-objective only while `IsLocalMinOn.exists_fritzJohn_of_inequalities` is single-objective only; and `ClarkeOuterChain.lean` lacks `clarkeSubdifferential_comp_eq_of_hasStrictFDerivAt_outer` (Hilbert version without `+ ψ`).
   - **Concrete fix:** Move `isComplete_inter_closedBall` to a public lemma in `ConstraintResidual.lean`; drop the leading `-` in `hind` of `noAbnormalMultiplierAt_of_clarkeDeriv_neg` (applying `hind (-s)` in its proof); optionally add `isClarkeMultiplier_of_tendsto`, `clarkeSubdifferential_comp_eq_of_hasStrictFDerivAt_outer`, and the Hilbert versions of `exists_weights_of_iSup`, `exists_kkt_dual_of_clarkeDeriv_neg`, and `noAbnormalMultiplierAt_of_forall`.

6. **Minor helper duplication**
   - **Location:** [ClarkeMultiplierRule.lean](ConvexAnalysis/ClarkeMultiplierRule.lean#L137-L141) (`exists_lipschitzOnWith_of_convexOn`), [L727-L731](ConvexAnalysis/ClarkeMultiplierRule.lean#L727-L731) (`toDual_symm_mem_clarkeSubdifferential`); [ConstraintResidual.lean](ConvexAnalysis/ConstraintResidual.lean#L392-L396).
   - **Severity:** proof simplification.
   - **What is wrong:**
     - `private theorem toDual_symm_mem_clarkeSubdifferential` duplicates the public `ConvexAnalysis.toDual_symm_mem_clarkeSubdifferential_iff` already in [Clarke.lean](ConvexAnalysis/Clarke.lean#L297).
     - `private theorem exists_lipschitzOnWith_of_convexOn` repeats the exact 3-line `ConvexOn.continuousOn_tfae` derivation already inlined in [ClarkeBanach.lean](ConvexAnalysis/ClarkeBanach.lean#L933) and [Clarke.lean](ConvexAnalysis/Clarke.lean#L593).
     - In `zero_mem_clarkeSubdifferentialDual_of_tendsto_multiplier`, `hd2` proves `LipschitzOnWith ‖k a - k₀‖₊ ((k a - k₀) • (infDist · C)) univ` manually instead of `((lipschitzWith_smul (k a - k₀)).comp (lipschitz_infDist_pt C)).lipschitzOnWith`.
   - **Concrete fix:** Replace `toDual_symm_mem_clarkeSubdifferential` with `toDual_symm_mem_clarkeSubdifferential_iff.2`; optionally expose `ConvexOn.exists_lipschitzOnWith` once in `ClarkeDeriv.lean` or `ClarkeBanach.lean`; shorten `hd2` in `ConstraintResidual.lean`.

7. **Minor coverage-table staleness and direct non-vacuity witness for `ConstraintResidual`**
   - **Location:** [ROADMAP.md](ROADMAP.md#L5567); [verify/NonVacuity.lean](verify/NonVacuity.lean#L130-L140).
   - **Severity:** documentation.
   - **What is wrong:**
     - In `ROADMAP.md`'s coverage table, the Clarke 1983 row updated the Chapter 6 gaps (`6.2, 6.4–6.6`) while leaving `tangent and normal cones to sets (2.4)` unqualified (only 2.4.7–2.4.9 remain) and leaving the percentage estimate unchanged.
     - `verify/NonVacuity.lean`'s header lists `ConstraintResidual`, and its main theorems (`exists_residual_eq_zero_or_approx_multiplier`, `exists_approx_multiplier_of_isLocalMinOn`, `exists_multiplier_of_tendsto`) are indeed non-vacuously instantiated inside `exists_isClarkeMultiplier`, though no `example` invokes `exists_residual_eq_zero_or_approx_multiplier` directly.
   - **Concrete fix:** Optionally refine the Clarke 1983 row in `ROADMAP.md` (e.g., `sublevel sets, hypertangents and epigraphs (2.4.7–2.4.9)`) and add a short direct `example` for `exists_residual_eq_zero_or_approx_multiplier` in `verify/NonVacuity.lean`.

---

### Unverified against the printed books (and not run)

- **Printed reference texts (unverified):** The exact numbering, standing assumptions, and printed constants/norms of:
  - [Clarke] Theorem 2.3.9 (ii) (in particular whether (ii) is exclusively the `n = 1`, strictly differentiable outer function case, or includes other equality cases), Proposition 2.3.12, Theorem 6.1.1, Remark 6.1.2, Theorem 6.1.3, Section 6.3, and Proposition 6.3.1 (in particular whether Clarke 6.1.1/6.1.3 use a componentwise rank `K` with `ℓ¹` multiplier norm vs. the vector-map Euclidean rank `K` with `ℓ²` multiplier norm and `k > K` used here, which affects whether `more general than` vs. `variant of` is exact).
  - [Beck] Lemma 3.76 and Theorem 3.77 (the percentage updates in `ROADMAP.md`'s Beck table were checked arithmetically and match).
  - [R] Theorem 21.1.
- **External projects (unverified):** Statements attributed to Mathlib PRs, OptimizationDynamics, and PaperLib in the module docstrings and `ROADMAP.md`.
- **Lean / scripts (not run, per instructions):** Build, `verify/check_sources.sh`, `verify/Axioms.lean`, `verify/Vacuity.lean`, `verify/NonVacuity.lean`, `verify/check_site.sh`, and `docBlame` (line lengths ≤ 100 characters were checked across all new and changed `.lean` files and passed with zero violations).
