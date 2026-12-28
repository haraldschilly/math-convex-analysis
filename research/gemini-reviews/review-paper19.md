### Overall Verdict

- **Lean statements:** **No inspected Lean statement in `ConvexAnalysis/` is false or vacuous.** All declarations cited in the new Section 2.19 (all 19 new files of commit `82b4c3e`), the Lyusternik–Graves, exact $\ell_1$ penalty, and neural-network-at-kinks passages, and the shortened older passages were checked against their Lean source.
- **Internal statistics:** Consistent throughout [paper/paper.tex](paper/paper.tex) (abstract, Contributions, Table 1 column sums `271` files / `215,974` lines / `9,764` theorems, `FINDINGS.md` counts `21` / `6` / `47` / `59` across 10 books, the 20 bullets + Section 4.6 = 21 false entries, the 6 context entries, the coverage table arithmetic for Beck, Rockafellar, and Clarke, and Chapter 6 commit/review/example counts).
- **Literature fairness & copyright:** Winston–Kolter Theorem 2 (Section 4.5, lines 3079–3082) and the Clarke slips/extensions are fairly framed and appropriately hedged. No passage appears too close to a reference source.

---

### Numbered Findings

1. **Location:** [paper/paper.tex](paper/paper.tex#L1937-L1949) (Theorem `\ref{thm:perturbed}`); compare `NoAbnormalMultiplierAt.exists_dist_le` in [ConstraintRegularity.lean](ConvexAnalysis/ConstraintRegularity.lean), `HasCompactSolutions.exists_lipschitzOnWith_perturbedValue` and `HasCompactSolutions.clarkeSubdifferential_perturbedValue_subset` in [PerturbedValue.lean](ConvexAnalysis/PerturbedValue.lean), and `noAbnormalMultiplierAt_neg_abs_iff` in [ClarkeMultiplierRule.lean](ConvexAnalysis/ClarkeMultiplierRule.lean#L1390-L1439).
   - **Severity:** `wrong statement`
   - **What is wrong:** The preamble of Theorem `\ref{thm:perturbed}` binds *"Let $x \in F(0)$, let $K$ be a Lipschitz constant of $(f, g, h)$ near $x$, and $k \ge K$."* Part (iv) does not use $x$ and **re-binds** $K$ (*"Let $K$ be a Lipschitz constant of $(f, g, h)$ near every point of $\Omega$"*) without requiring $k \ge K$ for this new $K$. Moreover, neither (i) nor (iv) states that *"no abnormal multipliers"* (and in (iv), *"the multipliers $(r, s)$ as in (iii)"*) refers to this parameter $k$ in equation `\eqref{eq:clarkelagrangian}`. Because `NoAbnormalMultiplierAt g h C k x` depends on $k$ and is **not monotone** in $k$ (`noAbnormalMultiplierAt_neg_abs_iff`), and $k \ge K$ is mathematically necessary (for $C = \{0\}$ and $-|y| + y/2 \le 0$ on $\mathbb{R}$, there is no abnormal multiplier for $k = 1$, yet $K = 3/2 > k$ and $F(p) = \emptyset$ for $p > 0$), part (iv) is false as literally quantified. The Lean theorems in `PerturbedValue.lean` correctly require `hk : K ≤ k` for the uniform `K` on `Ω` and use the same `k` in both `NoAbnormalMultiplierAt` and `normalMultipliers`.
   - **Concrete fix:** Restrict the preamble to (i)–(iii) (e.g., *"In (i)–(iii), let $x \in F(0)$, let $K$ be a Lipschitz constant of $(f, g, h)$ near $x$, and $k \ge K$."*), add *"for this $k$"* after *"no abnormal multipliers"* in (i), and in (iv) add *"and $k \ge K$"* after binding $K$ on $\Omega$, specifying *"no abnormal multipliers for $k$"* and *"the multipliers $(r, s)$ for $k$ as in (iii)"*.

2. **Location:** [paper/paper.tex](paper/paper.tex#L2568-L2569) (Section `\ref{sec:interval}`); compare `BranchAndBound.exists_isMinOn_and_tendsto_inclusionCutoffList` in [IntervalGlobalOptimization.lean](ConvexAnalysis/IntervalGlobalOptimization.lean#L606-L619).
   - **Severity:** `wrong statement`
   - **What is wrong:** Shortening this sentence in v1.9 dropped *"the union of the listed"*: it now reads *"The boxes of the breadth-first method with the cut-off test~\cite{IchidaFujii1979} converge to the set of global minimizers in the Hausdorff distance."* Individual boxes shrink to diameter $0$ and cannot converge in Hausdorff distance to a non-singleton set of global minimizers; the Lean theorem proves Hausdorff convergence of the **union** `⋃ p ∈ inclusionCutoffList F D a b k, bisectionSet a b p`.
   - **Concrete fix:** Restore *"The union of the listed boxes of the breadth-first method with the cut-off test~\cite{IchidaFujii1979} converges to the set of global minimizers in the Hausdorff distance"*.

3. **Location:** [paper/paper.tex](paper/paper.tex#L3099-L3100) (Section `\ref{sec:books}`); compare [FINDINGS.md](FINDINGS.md#L364-L384) and `exists_altMin_coe_tendsto_not_isCoordMin`.
   - **Severity:** `wrong statement`
   - **What is wrong:** The shortened passage says *"The example for Theorem~14.3 also contradicts part~(c) of Theorem~4.1 of Tseng~\cite{Tseng2001}, under one of two readings of its continuity assumption (\lean{exists_altMin_coe_tendsto_not_isCoordMin})."* This is inaccurate in two ways: (a) `FINDINGS.md` distinguishes **three** readings of continuity on $X^0$ (restriction to $X^0$, continuity within $\dom f$ at points of $X^0$, and continuity on the whole space at points of $X^0$), and the convex example for Beck's Theorem 14.3 contradicts Tseng's part (c) under **two** of them, not one of two; (b) `exists_altMin_coe_tendsto_not_isCoordMin` is the real-valued modification on all of $\mathbb{R}^4$ (ruling out repairing the restriction reading by a product domain), whereas the convex example for Beck's Theorem 14.3 is `exists_altMin_tendsto_not_isCoordMin` (cited at line 3003).
   - **Concrete fix:** Replace the sentence with: *"The example for Theorem~14.3 also contradicts part~(c) of Theorem~4.1 of Tseng~\cite{Tseng2001} unless continuity on the level set $X^0$ is read as continuity on the whole space; a real-valued modification rules out repairing the restriction reading by a product domain (\lean{exists_altMin_coe_tendsto_not_isCoordMin})."*

4. **Location:** [paper/paper.tex](paper/paper.tex#L1952-L1956) (Section `\ref{sec:clarkesets}`); compare `HasCompactSolutions.clarkeSubdifferential_perturbedValue_subset`, `HasCompactSolutions.clarkeSubdifferential_perturbedValue_eq`, and `HasCompactSolutions.hasStrictFDerivAt_perturbedValue` in [PerturbedValue.lean](ConvexAnalysis/PerturbedValue.lean#L888-L961).
   - **Severity:** `citation`
   - **What is wrong:** Two imprecisions: (a) line 1953 attributes Theorem `\ref{thm:perturbed}` (iv) to *"Theorem~6.5.2 of~\cite{Clarke}"*, whereas part (iv) states the Lipschitz property and the **inclusion** $\partial_C V(0) \subseteq \operatorname{conv}\bigcup M_1^k(x)$ (`clarkeSubdifferential_perturbedValue_subset`), which is **Corollary 1 to Theorem 6.5.2** (as `PerturbedValue.lean` itself cites). Theorem 6.5.2 itself is the equality `clarkeSubdifferential_perturbedValue_eq`, which is not stated in Theorem `\ref{thm:perturbed}` (iv) or listed in its `\leanline`. (b) Line 1955 writes that if $(r, s)$ is the only such multiplier, *"it is the strict derivative of $V$ at $0$"*; strictly, $(r, s)$ is the gradient (the strict derivative is the linear functional $w \mapsto \langle (r, s), w \rangle$, `innerSL ℝ b` in Lean).
   - **Concrete fix:** Cite *"Corollary~1 to Theorem~6.5.2"* (or add `HasCompactSolutions.clarkeSubdifferential_perturbedValue_eq` if keeping Theorem 6.5.2), and write *"then $V$ is strictly differentiable at $0$ with gradient $(r, s)$"*.

5. **Location:** [paper/paper.tex](paper/paper.tex#L1895-L1896) (Section `\ref{sec:clarkesets}`); compare `clarkeNormalConeDual_sublevelSet_subset` in [ClarkeSublevelSet.lean](ConvexAnalysis/ClarkeSublevelSet.lean).
   - **Severity:** `citation`
   - **What is wrong:** Cites `\cite[Theorem~2.4.7]{Clarke}` for the normal cone inclusion of the sublevel set $\{f \le f(x)\}$. In Clarke's book (and in `ClarkeSublevelSet.lean`'s own docstring), Theorem 2.4.7 is the tangent cone result and the normal cone inclusion is **Corollary 1 to Theorem 2.4.7**.
   - **Concrete fix:** Change `\cite[Theorem~2.4.7]{Clarke}` to `\cite[Corollary~1 to Theorem~2.4.7]{Clarke}`.

6. **Location:** [paper/paper.tex](paper/paper.tex#L1919-L1921) (Section `\ref{sec:clarkesets}`); compare `IsLocalMinOn.exists_isClarkeMultiplier_one` and `IsLocalMinOn.exists_kkt` / `IsLocalMinOn.exists_kkt_dual` in [ClarkeMultiplierRule.lean](ConvexAnalysis/ClarkeMultiplierRule.lean#L755-L780).
   - **Severity:** `documentation`
   - **What is wrong:** The sentence reads: *"For every $k \ge K$, ... Those with $l = 0$ are called abnormal. If there are none, one can take $l = 1$, which gives KKT conditions (\lean{IsLocalMinOn.exists_isClarkeMultiplier_one}, \lean{IsLocalMinOn.exists_kkt})."* While `IsLocalMinOn.exists_isClarkeMultiplier_one` indeed takes `NoAbnormalMultiplierAt g h C k x` for that single $k \ge K$, `IsLocalMinOn.exists_kkt` (and `exists_kkt_dual`) does not fix $K$ or $k$ and instead assumes `∃ᶠ k in atTop, NoAbnormalMultiplierAt g h C k x` (no abnormal multipliers for arbitrarily large $k$). Because `NoAbnormalMultiplierAt` is not monotone in $k$, these hypotheses are not equivalent.
   - **Concrete fix:** Clarify in a short parenthetical clause that `IsLocalMinOn.exists_kkt` states the separated KKT form without fixing $K$ and therefore assumes no abnormal multipliers for arbitrarily large $k$.

7. **Location:** [paper/paper.tex](paper/paper.tex#L1880) (Section `\ref{sec:clarkesets}`, Theorem `\ref{thm:clarkecones}` (i)).
   - **Severity:** `documentation`
   - **What is wrong:** Uses the notation $\partial_L \iota_C(x)$ (*"the cone of limiting normals"*) in Section 2.19 before $\partial_L$ is defined in Section 2.20 (line 1987), without a forward reference.
   - **Concrete fix:** Add `~(Section~\ref{sec:nonconvex})` after *"the cone of limiting normals"*.

8. **Location:** [paper/paper.tex](paper/paper.tex#L1978-L1980) (Section `\ref{sec:clarkesets}`); compare `exists_implicitFunction_eq_of_bijective` in [LipschitzInverse.lean](ConvexAnalysis/LipschitzInverse.lean).
   - **Severity:** `documentation`
   - **What is wrong:** Says *"the equation $\Psi(x, y) = \Psi(x_0, y_0)$ has near $(x_0, y_0)$ exactly the solutions $y = \zeta(x)$ with a Lipschitz $\zeta$"*. In Lean (`exists_implicitFunction_eq_of_bijective`), $\zeta$ is Lipschitz **near $x_0$**, not globally Lipschitz on the whole domain.
   - **Concrete fix:** Change *"with a Lipschitz $\zeta$"* to *"with $\zeta$ Lipschitz near $x_0$"*.

9. **Location:** [paper/paper.tex](paper/paper.tex#L827) (Section `\ref{sec:polyhedral}`); compare `ConvexOn.exists_isMinOn_of_isPolyhedralSet` in [ExistenceMinimizers.lean](ConvexAnalysis/ExistenceMinimizers.lean#L543-L556).
   - **Severity:** `documentation`
   - **What is wrong:** After shortening, the sentence reads *"This covers $\max(-x, 0)$ on $[0, \infty)$, where (ii) does not."* Because $\max(-x, 0)$ is identically $0$ on $[0, \infty)$, dropping *"applied to this function on $\mathbb{R}$"* leaves it ambiguous how the function is extended to $\mathbb{R}$ in Theorem `\ref{thm:closed}` (ii) (the $0$ extension on $\mathbb{R}$ is covered by (ii), whereas $\max(-x, 0)$ on $\mathbb{R}$ and the $+\infty$ extension outside $[0, \infty)$ are not).
   - **Concrete fix:** Write *"This covers $\max(-x, 0)$ on $[0, \infty)$, where (ii) applied to $\max(-x, 0)$ on $\mathbb{R}$ (or to the $+\infty$ extension) does not."*

10. **Location:** [paper/paper.tex](paper/paper.tex#L1047) and [paper/paper.tex](paper/paper.tex#L1236) (Sections `\ref{sec:nlpmethods}` and `\ref{sec:monotone}`).
    - **Severity:** `documentation`
    - **What is wrong:** Two stray blank lines (introduced when shortening in v1.9) break single sentences into separate paragraphs right before parenthetical Lean names: line 1047 before `(\lean{isExactMeritFunction_l1Penalty}, \lean{isExactMeritFunction_l2Penalty});` and line 1236 before `(\lean{ConvexFun.exists_eq_add_const_of_subdifferential_subset}).`.
    - **Concrete fix:** Remove both blank lines.

11. **Location:** [paper/paper.tex](paper/paper.tex#L3156-L3157) (Section `\ref{sec:literature}`); compare line 1953 and [FINDINGS.md](FINDINGS.md#L1473-L1505).
    - **Severity:** `citation`
    - **What is wrong:** States *"Clarke assumes a Banach space and, in most of these results, a closed set $C$, for Theorems~6.5.2 and~6.6.1 also finite dimension."* This omits **Proposition 6.4.4** (which line 1953 of the paper and `FINDINGS.md` line 1473 both note assumes finite dimension in Clarke) and **Theorem 2.5.8** (`FINDINGS.md` line 1502).
    - **Concrete fix:** Change *"for Theorems~6.5.2 and~6.6.1 also finite dimension"* to *"for Proposition~6.4.4, Theorems~6.5.2 and~6.6.1, and Theorem~2.5.8 also finite dimension."*

12. **Location:** [paper/paper.tex](paper/paper.tex#L3233-L3242) (Chapter `\ref{sec:related}`, paragraphs on PaperLib and OptimizationDynamics); compare [ConstraintRegularity.lean](ConvexAnalysis/ConstraintRegularity.lean#L59-L75).
    - **Severity:** `citation`
    - **What is wrong:** Chapter 5 credits TauCeti with the Lyusternik–Graves theorem (line 3247) and OptimizationDynamics with the Robinson–Ursescu theorem (line 3241), while mentioning only *"linear openness"* for PaperLib (line 3236) and omitting Lyusternik–Graves for OptimizationDynamics. According to the library's own audit in `ConstraintRegularity.lean`, PaperLib (`commit a83cc06`) also has the Lyusternik–Graves theorem (`AdjointRegularity.lean`), Robinson–Ursescu (`RobinsonUrsescu.lean`), and coderivative/graphical-derivative metric regularity criteria, and OptimizationDynamics (`commit 2cfec3a`) also has the Lyusternik–Graves theorem and coderivative metric regularity (`MetricRegularityCoderivative.lean`).
    - **Concrete fix:** In lines 3236–3242, add *"metric regularity, Lyusternik–Graves and Robinson–Ursescu"* to PaperLib and *"and the Lyusternik–Graves theorem"* to OptimizationDynamics.

13. **Location:** [paper/paper.tex](paper/paper.tex#L3294) (Section `\ref{sec:workflow}`).
    - **Severity:** `documentation`
    - **What is wrong:** States *"Before a topic, an agent searched Mathlib, optlib, ReasBook and, for the last three milestones, PaperLib and TauCeti, and recorded the result."* This conflicts with Chapter `\ref{sec:related}` and the M26 module docstrings, which report searches of **OptimizationDynamics** and **Mei** as well.
    - **Concrete fix:** Update to *"and, for the later milestones, PaperLib, TauCeti, Mei and OptimizationDynamics"*.

14. **Location:** [paper/paper.tex](paper/paper.tex) — multiple locations (writing, repetitions, process history, and page-budget cuts; currently 61 pages).
    - **Severity:** `documentation`
    - **What is wrong:** Several passages repeat material or carry internal process/release-note history that a reader of a technical report does not need, adding ~2.5–3 pages of avoidable length:
      - *Release-note history:* `\paragraph{Changes in version 1.9.}` (lines 295–297) belongs in a changelog rather than between Contents and Introduction.
      - *Repeated "no code copied / no priority" disclaimers:* *"No code was taken / copied / adapted"* appears four times in Chapter 5 (lines 3220, 3226, 3237, 3248); *"we claim no priority / nothing is new / first time"* appears three times (lines 2974, 3159, 3349); and per-section disclaimers *"The theorems are classical, and parts of them exist in other Lean projects"* open both Section 2.19 (line 1857) and Section 2.21 (lines 2033–2034).
      - *Duplicate content across Chapter 2 and Chapter 4:* Completeness counterexamples in $c_{00}$ are recounted in Section 2.11 (lines 1185–1187) and again in Section 4.4 (lines 2959–2963); the Clarke and polyhedral weaker-hypotheses summaries in Section 4.7 (lines 3156–3166) repeat what Sections 2.3 and 2.19 already state.
      - *Process trivia in Chapters 5–6:* *"a review compared more than 80 results again and changed four marks, in both directions"* (line 3270), repeated *"137 reviews of 72 packages or parts"* (lines 3300 and 3334), exact search dates (lines 3190, 3209), and repeating the Claude model versions across title, abstract, and Section 6.1.
      - *Verbose bullet list in Section 4.5:* `\paragraph{False statements.}` (lines 2976–3066) plus the following three paragraphs run ~3.5 pages, largely duplicating `FINDINGS.md` and the companion note `\cite{SchillyClaude2026c}`.
    - **Concrete fix (proposed cuts to hold or reduce the 61-page length):**
      1. Drop `\paragraph{Changes in version 1.9.}` (lines 295–297).
      2. State once at the start of Chapter 2 that the mathematics is classical and Lean overlaps are collected in Chapter 5, and once at the start of Chapter 5 that no code was adapted outside `oka` (keeping only the note on the two PaperLib proofs); remove the 7 repeated disclaimers (~0.3 page saved).
      3. Trim lines 3156–3166 of Section 4.7 to two sentences pointing to Sections 2.3, 2.19, and `FINDINGS.md`, and remove duplicate $c_{00}$ details from Section 4.4 (~0.3 page saved).
      4. Cut internal process minutiae in Chapters 5–6 (the 4 changed Clarke marks, duplicate review-count mention, search dates) (~0.3 page saved).
      5. Replace the 17 prose bullets under `\paragraph{False statements.}` (lines 2982–3066) with a compact table (Source & Result | Cause / Counterexample | Corrected in Lean) and keep prose only for the 3–4 most notable items and Section 4.6 (~1.5–2 pages saved, improving scannability while absorbing the small expansions needed for Findings 1–3 and 12).
