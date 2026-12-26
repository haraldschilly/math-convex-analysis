### Overall Verdict

**No inspected Lean statement is false or vacuous.** Every Lean declaration in the newly added modules (M21) and in the shortened passages that was opened and compared against the prose is sound, non-vacuous, and has exact constants matching its proof.

The mathematical content of version 1.6 is strong: the new theorems on Legendre functions, non-Euclidean/Bregman/dual/block methods, the ergodic rate of ADMM, spectral functions, and the linear value rates of ISTA all match their Lean counterparts closely, and the recomputed constants and the counterexample to Beck, Theorem 14.3 (and its bearing on Yu's lecture notes and Tseng, Theorem 4.1) check out by hand and against `FINDINGS.md`. The statistics in the abstract, Table 1, text, `FINDINGS.md`, and `ROADMAP.md` (including the 274/184 Beck coverage counts and all chapter/column sums) are internally consistent.

The review below reports **13 numbered findings**: three mathematical inaccuracies in the paper's prose (two introduced by shortening passages from v1.5, and one caused by Lean's totalized `prox` convention in Theorem 2.15), several minor omitted hypotheses or undefined notations, one overstatement about open Mathlib PRs, one unused bibliography entry, and concrete writing/length cuts.

---

### Numbered Findings

#### 1. Damped Newton for logistic regression falsely attributed to Bach's self-concordance estimates
- **Location:** [paper.tex](paper/paper.tex#L1445-L1449) (Section 2.11, *Damped Newton and logistic regression*), citing `IsDampedNewtonRun.exists_quadratic_logistic_intercept` in [LogisticRegression.lean](ConvexAnalysis/LogisticRegression.lean#L1261-L1308).
- **Severity:** `wrong statement` (in prose)
- **What is wrong:** Shortening v1.5 merged two distinct results into one false claim: *"and with Bach's self-concordance estimates [Bach2010] damped Newton, with the Armijo parameters of scikit-learn [PedregosaEtAl2011], reaches the quadratically convergent phase after finitely many steps (`IsDampedNewtonRun.exists_quadratic_logistic_intercept`)."* In [LogisticRegression.lean](ConvexAnalysis/LogisticRegression.lean#L1261-L1308), `IsDampedNewtonRun.exists_quadratic_logistic_intercept` does **not** use Bach's generalized self-concordance estimates; it applies `IsDampedNewtonRun.exists_quadratic` using global Lipschitz bounds on the gradient and Hessian (`norm_logisticGradient_sub_le`, `norm_logisticHessian_sub_le`) and a lower Hessian bound on a ball containing the sublevel set. Bach's estimates are used separately in the same file ([LogisticRegression.lean](ConvexAnalysis/LogisticRegression.lean#L521-L620)) for computable a posteriori error bounds.
- **Concrete fix:** Separate the two facts again, e.g.: *"has a unique minimizer iff both classes have positive weight (`existsUnique_isMinOn_logisticObjective_intercept_iff`), computable error bounds from Bach's self-concordance estimates [Bach2010], and damped Newton with the Armijo parameters of scikit-learn [PedregosaEtAl2011] reaches the quadratically convergent phase after finitely many steps (`IsDampedNewtonRun.exists_quadratic_logistic_intercept`)."*

#### 2. Second-order correction lost essential hypotheses when shortened
- **Location:** [paper.tex](paper/paper.tex#L912-L919) (Section 2.6, *Merit functions*), citing `exists_forall_l1Penalty_add_lt` in [MeritFunctions.lean](ConvexAnalysis/MeritFunctions.lean#L1282-L1306).
- **Severity:** `wrong statement` (omitted hypotheses in prose)
- **What is wrong:** The shortened sentence states that *"near a KKT point with linearly independent constraint gradients and a Hessian of the Lagrangian positive definite on their null space the corrected step passes the test with the directional derivative, for $\eta < 1/2$, $\mu > \|\lambda^\star\|_\infty$ and the smoothness assumptions of the Lean statement."* Compared with `exists_forall_l1Penalty_add_lt`, two non-smoothness hypotheses were lost:
  1. $x \neq x^\star$ (the test in Lean is a **strict** inequality `<`, which fails at $x = x^\star$ where $p = q = 0$);
  2. $p$ solves the Newton--KKT system with a model Hessian $B$ sufficiently close to $\nabla^2_{xx} L(x^\star, \lambda^\star)$ (for arbitrary $B$ the step need not pass the test).
- **Concrete fix:** Restore the two clauses concisely: *"...that for $x \neq x^\star$ near a KKT point $x^\star$ with linearly independent constraint gradients and a Hessian of the Lagrangian positive definite on their null space, and for Newton--KKT steps $p$ with model Hessians $B$ near $\nabla^2_{xx} L(x^\star, \lambda^\star)$, the corrected step passes the strict test with the directional derivative..."*

#### 3. Theorem 2.15 (ii) (spectral functions) omits lower semicontinuity, relying silently on Lean's `prox` junk value
- **Location:** [paper.tex](paper/paper.tex#L1630-L1638) (Theorem 2.15, `\label{thm:spectral}`) and [paper.tex](paper/paper.tex#L2426-L2428) (Section 3.2); compare `IsPermSymmetric.prox_comp_eigenvalueVector` in [SpectralFunction.lean](ConvexAnalysis/SpectralFunction.lean#L649-L654) and `IsNormalDecomposition.prox_comp_apply` in [NormalDecomposition.lean](ConvexAnalysis/NormalDecomposition.lean#L456-L465).
- **Severity:** `wrong statement` (misleading mathematical statement / missing hypothesis)
- **What is wrong:** Theorem 2.15 (ii) reads: *"If $f$ is proper and convex and $X = U \operatorname{diag}(v) U^\top$ with $U$ orthogonal and the entries of $v$ in any order, then $\prox_F(X) = U \operatorname{diag}(\prox_f(v)) U^\top$."* Mathematically, if $f$ is proper and convex but **not** lower semicontinuous (e.g., $\iota_{(0,1)^n}$), neither $\prox_f(v)$ nor $\prox_F(X)$ need exist. As the docstring of `NormalDecomposition.prox_comp_apply` explicitly explains, the Lean equality holds without lower semicontinuity only because Lean defines `prox f x = x` when no proximal point exists, so both sides fall back to $X = U \operatorname{diag}(v) U^\top$. A reader encountering Theorem 2.15 in Chapter 2 (before Section 3.2 even mentions the fallback value) will read $\prox_F(X)$ and $\prox_f(v)$ as existing proximal points—and even Section 3.2 says *"its theorems assume what makes the minimizer unique"*, which does not warn of theorems relying on the junk value for non-existence.
- **Concrete fix:** Either add "and lower semicontinuous" in Theorem 2.15 (ii) (noting in the commentary that Lean's theorem omits lower semicontinuity because its `prox` falls back to the identity when no minimizer exists, and that `isProxAt_comp_eigenvalueVector_iff` characterizes proximal points directly without convexity or lower semicontinuity), or state Theorem 2.15 (ii) as *"If $f$ is proper and convex and $\prox_f(v)$ exists, then $\prox_F(X)$ exists and equals $U \operatorname{diag}(\prox_f(v)) U^\top$."* Also clarify in Section 3.2 that *"its theorems assume what makes the minimizer exist and be unique (except where the fallback value matches on both sides, as in `prox_comp_eigenvalueVector`)."*

#### 4. Missing hypotheses in short prose summaries of M21 theorems
- **Location:**
  - (a) [paper.tex](paper/paper.tex#L1242-L1244) (`greedyCoordinateDescent_sub_le` in [NonEuclideanGradient.lean](ConvexAnalysis/NonEuclideanGradient.lean#L601-L608)).
  - (b) [paper.tex](paper/paper.tex#L1283-L1289) (`IsDualSubgradientRun.sub_add_mul_infeasibility_le` in [DualSubgradient.lean](ConvexAnalysis/DualSubgradient.lean#L250-L259)).
  - (c) [paper.tex](paper/paper.tex#L1336-L1337) (`IsAltMinRun.apply_succ_le_add` in [AlternatingMinimization.lean](ConvexAnalysis/AlternatingMinimization.lean#L1227-L1237)).
  - (d) [paper.tex](paper/paper.tex#L1619-L1620) (`IsProxADMMRun.average_le_of_feasible` in [ADMMErgodic.lean](ConvexAnalysis/ADMMErgodic.lean#L510-L518)).
- **Severity:** `documentation` (minor omitted hypotheses / informalities)
- **What is wrong:**
  - (a) The sentence on greedy coordinate descent states the bound $2LR^2/(k + 4)$ without mentioning the step size $1/L$ ($L > 0$).
  - (b) The dual subgradient method is introduced as *"takes a projected step in the multiplier"* without stating that multipliers start in and are projected onto the nonnegative orthant ($\lambda_0 \ge 0$, $\lambda_{k+1} = (\lambda_k + t_k g(x_k))_+$), which is needed for the inequality $\|\lambda_a - \mu\|^2 \le \|\lambda_a\|^2 + \rho^2$ in `sub_add_mul_infeasibility_le`.
  - (c) For `IsAltMinRun.apply_succ_le_add`, the paper writes $F(x_{k+1}) - F(z) \le 2Lp(p - 1)R^2/(k + 2)$ without assuming $z \in \dom F$ (whereas Lean states the additive form $F(x_{k+1}) \le F(z) + \dots$ in `EReal`, which avoids $\infty - \infty$ when $z \notin \dom F$).
  - (d) In the ergodic ADMM paragraph, *"The upper bound on the value alone needs no multiplier (`IsProxADMMRun.average_le_of_feasible`)"* sits in the setting of Theorem 2.14, which does not assume properness of $f$ and $g$ (because the Kuhn--Tucker point implies it); once the multiplier/Kuhn--Tucker point is dropped, `average_le_of_feasible` explicitly requires $f$ and $g$ to be proper (and $(u, v)$ feasible).
- **Concrete fix:**
  - (a) Add *"with step size $1/L$ ($L > 0$)"*.
  - (b) Write *"projects $\lambda_k + t_k g(x_k)$ onto the nonnegative orthant from $\lambda_0 \ge 0$"*.
  - (c) Write $F(x_{k+1}) \le F(z) + 2Lp(p - 1)R^2/(k + 2)$ (or assume $z \in \dom F$).
  - (d) Write *"For proper $f$ and $g$, the upper bound on the value alone holds against every feasible point without a multiplier (`IsProxADMMRun.average_le_of_feasible`)"*.

#### 5. Minor imprecision in the domain space of `IsEssentiallyStrictlyConvex` and `IsLegendre`
- **Location:** [paper.tex](paper/paper.tex#L971-L976) (Section 2.8, *Legendre functions*), comparing with `IsEssentiallyStrictlyConvex` in [EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean#L756) and `IsLegendre` in [LegendreFunction.lean](ConvexAnalysis/LegendreFunction.lean#L125).
- **Severity:** `documentation`
- **What is wrong:** The opening sentence introduces $f \colon E \to \Rbar$ on a real normed space $E$ for *essentially smooth*, and the next sentence says *"It is essentially strictly convex if ..., and a Legendre function if ..."*. In Lean, `IsEssentiallySmooth` is indeed defined on any real normed space $E$, whereas `IsEssentiallyStrictlyConvex` and `IsLegendre` are defined on a real inner product space $H$ (because `subdifferential` lives in $H$).
- **Concrete fix:** Start the second sentence with *"On an inner product space, $f$ is essentially strictly convex if..."*.

#### 6. Undefined mathematical notation in new and older passages
- **Location:**
  - [paper.tex](paper/paper.tex#L1612-L1615) (Section 2.12, *Ergodic rate*): $\|x - x_k\|_P^2$, $\|z - z_k\|_Q^2$.
  - [paper.tex](paper/paper.tex#L1288) (Section 2.11, *Incremental and dual subgradient methods*): $\|g(\bar x)_+\|$ (neither $(\cdot)_+$ nor the Euclidean norm on the constraint/multiplier vector is stated).
  - [paper.tex](paper/paper.tex#L1474) (Section 2.11, *Derivative-free methods*): *"cosine measure"* is used without definition.
- **Severity:** `documentation`
- **What is wrong:** These notations/terms are not introduced anywhere in the paper (unlike $\|v\|_x = \ip{\nabla^2 f(x)v}{v}^{1/2}$ in Section 2.17 or $\|[c]^-\|_1$ in Section 2.6, which are defined on first use).
- **Concrete fix:** Add brief inline definitions: *"where $\|u\|_P^2 = \ip{Pu}{u}$"*; *"with $g(\bar x)_+ = (\max(g_i(\bar x), 0))_i$ and Euclidean norms on the constraint and multiplier vectors"*; and a parenthetical gloss for cosine measure (e.g., *$\inf_{v \ne 0} \sup_{p \in D} \ip{v}{p}/(\|v\|\|p\|)$*).

#### 7. "Open pull requests only as below" omits tracked Mathlib PRs overlapping with the new spectral-function and game-theory files
- **Location:** [paper.tex](paper/paper.tex#L2870-L2876) (Chapter 5, *Mathlib*); compare [DESIGN.md](DESIGN.md#L330-L345) and [ROADMAP.md](ROADMAP.md#L5039-L5041).
- **Severity:** `documentation` / `citation`
- **What is wrong:** The text says *"found no other main topic of the library in Mathlib when it was started, and open pull requests **only as below**"*, then lists PRs for subgradients, cocoercivity/smoothness, intrinsic interior, supporting hyperplane, Brunn--Minkowski, and Perron--Frobenius. However, `DESIGN.md` also tracks \#41477 (Hilbert--Schmidt inner product, directly overlapping with `SpectralFunction.lean` and `Broyden.lean`) and \#39393 (von Neumann's minimax theorem), and `ROADMAP.md` (M21-F) records open Mathlib PRs on singular values (\#32126), majorization (\#33406), and Schatten classes (\#44525). Saying "only as below" is therefore slightly inaccurate after M21.
- **Concrete fix:** Either add \#41477 (and mention the singular-value/majorization PRs \#32126, \#33406, \#44525) to the list, or replace *"only as below"* with *"such as those below"* and point to `DESIGN.md` for the full tracked list.

#### 8. Unused bibliography entry `Powell1973` added in commit `b1e2ad9`
- **Location:** [references.bib](paper/references.bib#L2033-L2042).
- **Severity:** `citation`
- **What is wrong:** `Powell1973` (*On Search Directions for Minimization Algorithms*, 1973) was added to `paper/references.bib` in the v1.6 draft, but is never cited in `paper/paper.tex` (all other 15 entries added in `b1e2ad9` are cited).
- **Concrete fix:** Either remove `Powell1973` from `paper/references.bib` or cite it in the alternating-minimization paragraph if Powell's 1973 three-block cycling example (`AlternatingMinimizationExamples.lean`) is mentioned.

#### 9. Minor misphrasing: "In the later chapters of [Beck]" includes Theorem 3.60 (Chapter 3)
- **Location:** [paper.tex](paper/paper.tex#L2785-L2790) (Section 4.5, *Gaps and slips*).
- **Severity:** `documentation`
- **What is wrong:** The sentence reads *"In the later chapters of [Beck], Lemma 8.27 lacks the condition $D \ge 0$ ...; the bounds of Theorems 3.60, 8.46 and 8.48 divide by zero in limiting cases; ...; and the remark before Theorem 7.14 ..."*. Theorem 3.60 is in Chapter 3, not a "later chapter" of a 15-chapter book (the phrase reflects that these items were formalized in M21 rather than where they sit in the book).
- **Concrete fix:** Replace *"In the later chapters of~\cite{Beck}"* with *"In~\cite{Beck}"* (or merge with the earlier mention of `[Beck, Example 9.17]` in the preceding sentence).

#### 10. Repeated description of verification scripts across four locations
- **Location:** [paper.tex](paper/paper.tex#L353-L361) (Availability), [paper.tex](paper/paper.tex#L2483-L2500) (Section 3.7, *Proof standards*), [paper.tex](paper/paper.tex#L2502-L2511) (Section 3.8, *Examples and the index*), and [paper.tex](paper/paper.tex#L2973-L3019) (Section 6.3, *What the machine checks*).
- **Severity:** `documentation` (repetition / length cut)
- **What is wrong:** `Axioms.lean`, `Vacuity.lean`, `NonVacuity.lean`, `con-leche`, `Tenet`, and the source-check script are all explained in Section 3.7 and then explained again in Section 6.3.
- **Concrete fix:** Keep Section 3.7 to 4–5 lines stating the rules (no `sorry`/`axiom`/`native_decide`, `--wfail`, docstrings, verified theorem numbers) and a single forward reference to Section 6.3 for the checking tools (`Axioms.lean`, `check_sources.sh`, `Vacuity.lean`, `NonVacuity.lean`, con-leche, Tenet). Saves ~12 lines.

#### 11. Internal milestone/development history that readers do not need
- **Location:**
  - [paper.tex](paper/paper.tex#L257-L263) (*Changes in version 1.6*);
  - [paper.tex](paper/paper.tex#L2855-L2861) (Section 4.8, *Docking onto Mathlib*: *"The last run tried 23 general statements with the tactic `exact?`..."*);
  - [paper.tex](paper/paper.tex#L2954-L2973) (Section 6.2, *Workflow*: *"from M0 (foundations) to M21 (...; M20 is still to come)"*, *"Up to M16..."*, *"From M17 on..."*, *"M17--M19 and M21 had 107 reviews..."*, *"The library grew from 54 files..."*);
  - [paper.tex](paper/paper.tex#L3044-L3050) (Section 6.4, *Wrong findings*: three granular M21 review anecdotes).
- **Severity:** `documentation` (writing / length cut)
- **What is wrong:** Internal labels like `M16`, `M17`, `M20 is still to come`, `M21`, the number of `exact?` queries in the sixth docking run, and a version-by-version growth recap read like a project changelog rather than a technical paper. Similarly, the "Changes in version 1.6" paragraph duplicates the Abstract, Availability, and Table of Contents.
- **Concrete fix:**
  - Compress *Docking onto Mathlib* to one short paragraph describing the procedure and cumulative outcome (dropping per-run counts like *"23 general statements"* and *"seven theorems and a private lemma"*). Saves ~10 lines.
  - Describe *Workflow* without internal milestone numbers (`M0`–`M21`, `M20 is still to come`) and drop the 4-line date-by-date file/line growth summary (which is in the git log). Saves ~12 lines.
  - Tighten *Wrong findings* to 2–3 sentences stating the lesson with one brief example (e.g., missing the regularity hypothesis in Tseng's theorem) rather than detailing all three M21 review disputes. Saves ~5 lines.
  - Keep *Changes in version 1.6* to 2–3 lines (or omit the repeated file/line counts already in the Abstract).

#### 12. Overlong abstract with a 14-line topic enumeration
- **Location:** [paper.tex](paper/paper.tex#L225-L255).
- **Severity:** `documentation` (writing / length cut)
- **What is wrong:** The abstract is ~340 words, dominated by a single 14-line sentence listing nearly every subtopic in Table 1. Every new milestone adds clauses to this sentence.
- **Concrete fix:** Replace the exhaustive list with ~6–8 area headings matching Table 1 (convex and nonsmooth analysis, monotone operators and splitting, first-order/smooth/derivative-free/stochastic methods, LP/QP and constrained nonlinear programming, fixed points and neural networks, verified interval computation, global optimization and complexity bounds), referring to Table 1 for the breakdown. Saves ~10 lines and prevents the abstract from growing further.

#### 13. Concrete structural cut to keep the paper under 58 pages: condense the 20 false-statement bullets in Section 4.5
- **Location:** [paper.tex](paper/paper.tex#L2584-L2706) (Section 4.5, *False statements*) and [paper.tex](paper/paper.tex#L2582), [paper.tex](paper/paper.tex#L2838) (duplicate "no claim of priority/novelty" disclaimer).
- **Severity:** `documentation` (length cut)
- **What is wrong:** The itemized list of false statements spans over 120 source lines (~3 pages), even though all 20 items are documented in full in `FINDINGS.md` and 11 are published in the separate note [SchillyClaude2026c]. Several bullets also repeat details already stated in Chapter 2 (e.g., Nesterov's Theorem 1.3.4 and 3.2.11, Beck's Theorem 14.3).
- **Concrete fix:** Convert the 19 items (excluding Bolte--Pauwels, which has Section 4.6) into a compact 1-page summary table (columns: *Source & result*, *Failure / missing hypothesis*, *Lean counterexample & fix*), keeping full prose paragraphs only for the 3–4 mathematically richest findings (e.g., BC 5.33(iii), Beck 9.7, Beck 14.3 / Tseng 4.1(c), Nesterov 3.2.11, Neumaier 4.5.12). Also drop the duplicated disclaimer at line 2838 (already stated at line 2582). Together with Findings 10–12, this saves roughly **2.5–3 pages**, leaving comfortable headroom for future milestones.

---

### Verification Checklist Summary

- **Mathematics & constants checked against Lean sources:**
  - Legendre functions ([EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean), [LegendreFunction.lean](ConvexAnalysis/LegendreFunction.lean), [LegendreExamples.lean](ConvexAnalysis/LegendreExamples.lean)): Theorem 2.8 (i)–(iii) and commentary match Lean (minor normed/inner-product note in Finding 5).
  - Non-Euclidean gradient, Bregman prox gradient, V-FISTA, ISTA value linear rates ([NonEuclideanGradient.lean](ConvexAnalysis/NonEuclideanGradient.lean), [BregmanProxGradient.lean](ConvexAnalysis/BregmanProxGradient.lean), [BregmanProxGradientExamples.lean](ConvexAnalysis/BregmanProxGradientExamples.lean), [StronglyConvexFista.lean](ConvexAnalysis/StronglyConvexFista.lean), [Algorithms.lean](ConvexAnalysis/Algorithms.lean), [AcceleratedVariants.lean](ConvexAnalysis/AcceleratedVariants.lean)): all constants recomputed and verified (`R^2/(M(k+4))`, `2LR^2/(k+4)`, `B_ω(u,x_0)/∑t_k`, `L(1-μ/L)^N B_ω(u,x_0)`, `L log n / N`, `(1-√(μ/L))^k(...)`, `(1-γμ)^{N+1}‖x_0-x⋆‖^2/(2γ)`).
  - Incremental & dual subgradient, dual proximal gradient ([IncrementalSubgradient.lean](ConvexAnalysis/IncrementalSubgradient.lean), [DualSubgradient.lean](ConvexAnalysis/DualSubgradient.lean), [DualProximalGradient.lean](ConvexAnalysis/DualProximalGradient.lean), [DualProximalGradientExamples.lean](ConvexAnalysis/DualProximalGradientExamples.lean)): all constants recomputed and verified (`(2+log 3)Λ√Θ/√(k+1)`, `(‖λ_a‖^2+ρ^2+∑t_n^2‖g(x_n)‖^2)/(2∑t_n)`, `L‖y_0-y⋆‖^2/(σ(k+1))`, `4L‖y_0-y⋆‖^2/(σ(k+2)^2)`).
  - Alternating minimization & ergodic ADMM ([AlternatingMinimization.lean](ConvexAnalysis/AlternatingMinimization.lean), [AlternatingMinimizationExamples.lean](ConvexAnalysis/AlternatingMinimizationExamples.lean), [ADMMErgodic.lean](ConvexAnalysis/ADMMErgodic.lean)): Theorem 2.13, `2Lp(p-1)R^2/(k+2)`, and ergodic ADMM bounds (`δ` and `2δ`) verified; minor notes in Findings 4(c), 4(d), 6.
  - Spectral functions ([NormalDecomposition.lean](ConvexAnalysis/NormalDecomposition.lean), [SpectralFunction.lean](ConvexAnalysis/SpectralFunction.lean), [SingularValueFunction.lean](ConvexAnalysis/SingularValueFunction.lean), [SingularValueFunctionExamples.lean](ConvexAnalysis/SingularValueFunctionExamples.lean)): Theorem 2.15 (i) and examples verified; Theorem 2.15 (ii) flagged in Finding 3.
  - Shortened passages: second-order correction (Finding 2), damped Newton / logistic regression (Finding 1), pattern search ([PatternSearch.lean](ConvexAnalysis/PatternSearch.lean) — all hypotheses of `frequently_norm_gradient_lt` are intact; cosine measure noted in Finding 6).
- **Literature findings:** Consistent with [FINDINGS.md](FINDINGS.md) (20 false, 5 context, 42 gaps, 46 weaker hypotheses). Beck Theorem 14.3's convex counterexample, Yu's lecture notes, the three readings of Tseng's Theorem 4.1(c), and the non-regularity at $(1, 1, 1, 1)$ (showing parts (a) and (b) are unaffected) were checked by hand and against Lean and are fair and accurately credited.
- **Other projects & novelty:** Claims about optlib, ReasBook, TorchLean, LeanCert, and non-priority are fair and appropriately hedged; only the Mathlib PR sentence needs adjustment (Finding 7).
- **Statistics:** Verified at commit `bd39a42` — 215 files, 178,521 lines, 8,065 theorems (Table 1 columns sum exactly), 440 commits (all with `Co-Authored-By`), 747 `NonVacuity.lean` examples (8 degenerate witnesses), 6 worked examples in `Examples/`, 107 reviews of 57 packages (M17–M19, M21), and Beck coverage (274 theorems: 174/48/52 → 72%, range 64–81%; 184 defs/examples: 61/43/80; all 458 items → 61%, range 51–71%) all match [ROADMAP.md](ROADMAP.md). No passages appear overly close to source textbooks.
