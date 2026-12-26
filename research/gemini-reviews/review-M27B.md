### Overall Verdict

**No Lean statement in M27-B (commits `4c08cd4` and `4d2f25c`) is false or vacuous.**

Summary of verification across the seven focus areas:

1. **Calculus rules (`LimitingCalculus.lean`, `KLCalculus.lean`, `KLExponent.lean`)**: All constants and edge cases check out.
   - *Finite minima*: constant `c` is unchanged; `hz : (limitingSubdifferential (⨅ i, F i) z).Nonempty` is genuinely needed (e.g., $f_1(x) = -\sqrt{x}$ for $x \ge 0$, $-x$ for $x \le 0$ and $f_2(x) = x$ for $x \ge 0$, $-\sqrt{-x}$ for $x \le 0$ are continuous with nonempty $\partial_L$ at $0$, yet $\min(f_1, f_2)(x) = -\sqrt{|x|}$ has $\partial_L(0) = \emptyset$). Empty `ι`, values `⊤`/`⊥`, and all `θ : ℝ` (including `0`, `1`, and negative exponents) work cleanly; `hc : 0 < c` in `HasKLExponentAtWith.iInf` is redundant (Finding 1).
   - *Separable sums*: for `0 ≤ θ ≤ 1/2`, subadditivity of $t \mapsto t^{2\theta}$ (and $|S| \ge 1$ for $\theta = 0$) gives the unchanged, sharp constant `c`; for `θ ≥ 1/2` and `[Nonempty ι]`, Hölder gives $( \sum_{i \in S} t_i )^{2\theta} \le m^{2\theta - 1} \sum_{i \in S} t_i^{2\theta}$, yielding the sharp factor $m^{\theta - 1/2}$. The window $\delta = (\min_i \eta_i)/(m + 1)$ together with `LowerSemicontinuousAt` keeps each term below $r_i + \eta_i$. Empty `ι`, `⊤`/`⊥`, `θ = 0`, and `θ = 1` are all handled properly.
   - *Compositions*: the Hilbert-space chain rule via the orthogonal right inverse and local section `ψ` holds without finite dimension or lower semicontinuity; the bound $(1 - \|R\|\|D - F'(z)\|)\|v\| \le \|R\|\|D^\dagger v\|$ yields any constant $c' > c\|R\|$ for all `θ : ℝ`.
2. **Error bound ⇒ KL and Corollary 6 (ii) counterexample**: Both `HasSubgradientAt.le_mul_norm_of_infDist_le` and `ConvexFun.hasKLPropertyAt_of_errorBound` are sound and clean. For `exists_errorBound_moderate_near_zero_and_deriv_mul_norm_lt` with $f(x) = \max(10|x|, 100|x| - 90)$ and $\varphi(s) = s/100 + 2(1 - e^{-s})$:
   - $f$ is convex, finite on $\mathbb{R}$, with $\min f = f(0) = 0$ and $\arg\min f = \{0\}$, so $\operatorname{dist}(x, \{f \le 0\}) = |x|$.
   - $\varphi(0) = 0$, $\varphi \in C^\infty$, $\varphi'(s) = 1/100 + 2e^{-s} > 0$, $\varphi''(s) = -2e^{-s} < 0$, so `IsDesingularizing η φ` holds for every $\eta$.
   - On $(0, 1)$, $e^s \le 1 + (e - 1)s \le 1 + 2s \implies 1 - e^{-s} \le 2se^{-s} \implies \frac{1}{2}\varphi(s) \le s\varphi'(s)$.
   - Globally, if $s = f(x) \le 1$ then $|x| \le s/10 \le s \le \frac{2s}{1+s} \le 2(1 - e^{-s}) \le \varphi(s)$; if $s \ge 1$ then $|x| \le s/100 + 0.9 < s/100 + 1 \le s/100 + 2(1 - e^{-1}) \le \varphi(s)$.
   - At $x = 9/10$, $f(9/10) = 9 > 0$, $u = 10 \in \partial f(9/10)$ (in fact unique), and $\varphi'(9) \cdot 10 = 1/10 + 20 e^{-9} < 1/10 + 20/50 = 1/2$ (since $e^9 > 1 + 9 + 81/2 = 50.5 > 50$).
   - The `FINDINGS.md` entry on Corollary 6 (ii) is **right and fair**: placing it under *Gaps and slips in proofs* (rather than *Statements that are false as stated*) properly reflects that $r_0$ is an unbound variable in the corollary, that reading it as $(0, \infty)$ makes the corollary true, and that a finite $r_0 > 0$ makes it false.
3. **Hoffman's bound (`HoffmanBound.lean`)**: Sound even on seminormed spaces with discontinuous linear functionals, because the range $W$ of $x \mapsto (\ell_i x)_i$ in $\mathbb{R}^\iota$ is finite-dimensional, so any linear right inverse $R : W \to E$ is automatically continuous; using `‖R'‖ + 1` keeps $c > 0$ even when $W = 0$ or the seminorm vanishes on the range of $R$. The quantifier order (`∃ c > 0, ∀ b d, ...`), empty index sets, and zero functionals all work cleanly.
4. **`IsPolyhedralFun`, `IsLocallyStrongConvexFun`, and exponent 1/2 (`KLPolyhedral.lean`)**:
   - `IsPolyhedralFun` matches Rockafellar's definition (epigraph is a finite intersection of closed half-spaces) plus $\forall x,\, \bot < P(x)$ (including $P \equiv \top$).
   - `IsLocallyStrongConvexFun` captures convex functions with open domain that are locally strongly convex real functions near each domain point (automatically excluding $\bot$); it covers quadratics, $\exp$, logistic loss, and $-\log$, while excluding $x^4$ and non-open-domain functions like $x \log x$ on $[0, \infty)$.
   - `LowerSemicontinuous (h i)` is genuinely needed in `hasKLExponent_iInf_comp_add`: $h_1(x) = x^4$ on $(0, \infty)$ and $\top$ on $(-\infty, 0]$ satisfies `IsLocallyStrongConvexFun h₁` (not lsc at $0$), and taking the minimum with $P_2(x) = x + \iota_{(-\infty, 0]}(x)$ yields $F(0) = 0$, $1 \in \partial_L F(0)$, and $F(x) = x^4$ for $x > 0$, which fails exponent $1/2$ at $0$.
5. **Linear rate for forward–backward and lasso (`KLPolyhedral.lean`, `NonVacuity.lean`)**: Step range $0 < \gamma$, $\gamma L < 2$ is justified by `proxGradStep_le_sub_norm_sq` (giving $a = \gamma^{-1} - L/2 > 0$) and `forwardBackward_exists_tendsto` (existence of the limit $w$ in finite dimension without boundedness/coercivity). The dependence of $C$ and $q$ on $x_0$ is accurately documented. The hypotheses of `ista_exists_forall_le_pow` (`hμ : 0 < μ`, `hγ : 0 < γ`, `hγA : γ * ‖A‖ ^ 2 < 2`, explicit soft-thresholding step) are directly checkable from data. The witness in `verify/NonVacuity.lean` (`lassoF`, non-injective `lassoA`, non-strongly convex segment of minimizers, $\gamma = 9/10 \in (1/2, 1)$) is concrete and exercises the regime beyond $1/\|A\|^2$.

---

### Numbered List of Findings

1. **Location**: [KLCalculus.lean](ConvexAnalysis/KLCalculus.lean#L241-L244), `HasKLExponentAtWith.iInf`
   **Severity**: missing generality or API
   **What is wrong**: The hypothesis `(hc : 0 < c)` is redundant. From `hz : (limitingSubdifferential (fun x ↦ ⨅ i, F i x) z).Nonempty`, `⨅ j, F j z < ⊤` holds (which already rules out empty `ι`), so `exists_eq_iInf_of_lt_top` yields an active index `i` with `F i z = ⨅ j, F j z`, and `(h i hi).pos` immediately gives `0 < c`. (The `cases isEmpty_or_nonempty ι` branch for empty `ι` on line 260 is correspondingly unreachable.)
   **Concrete fix**: Drop `(hc : 0 < c)` from `HasKLExponentAtWith.iInf`, derive `⟨i₀, hi₀⟩ := exists_eq_iInf_of_lt_top hz.choose_spec.1` and `hc := (h i₀ hi₀).pos`, and drop the empty-`ι` branch in the `δ` construction. (Update the call site in `HasKLExponentAt.iInf` accordingly; note `hc` *is* still needed in `HasKLExponentAtWith.sum_piLp_of_le_half` where `ι` may be empty.)

2. **Location**: [KLPolyhedral.lean](ConvexAnalysis/KLPolyhedral.lean#L609-L625), `forwardBackward_isDescentSeqTo`
   **Severity**: missing generality or API
   **What is wrong**: `forwardBackward_isDescentSeqTo` is placed inside `section ForwardBackward`, which assumes `[FiniteDimensional ℝ H]`, even though the theorem takes `hxw : Tendsto x atTop (𝓝 w)` as a hypothesis and its proof only uses `[CompleteSpace H]` (for `prox` and `proxGradStep_le_sub_norm_sq`). Thus it is unnecessarily restricted to finite-dimensional spaces.
   **Concrete fix**: Move `forwardBackward_isDescentSeqTo` (and `exists_forall_le_mul_pow_of_add`) outside the `[FiniteDimensional ℝ H]` variable scope, replacing `[FiniteDimensional ℝ H]` with `[CompleteSpace H]` on `forwardBackward_isDescentSeqTo`.

3. **Location**: [KLExponent.lean](ConvexAnalysis/KLExponent.lean#L401-L407), `ConvexFun.hasKLExponentAtWith_of_errorBound`
   **Severity**: documentation
   **What is wrong**: The docstring claims that `ConvexFun.hasKLExponentAtWith_of_errorBound` is the case $\varphi(s) = c s^{1 - \theta}$ of `[Bolte et al., Theorem 5 (ii)][BolteNguyenPeypouquetSuter2017]` *"with a better constant"*. Relative to `ConvexFun.hasKLPropertyAt_of_errorBound` (which produces $\varphi / c_{\mathrm{mod}}$), $\varphi(s) = c s^{1-\theta}$ with $\theta \in [0, 1)$ satisfies $s\varphi'(s) = (1 - \theta)\varphi(s)$, so $c_{\mathrm{mod}} = 1 - \theta$ and the resulting desingularizing function is $\frac{c}{1 - \theta} s^{1 - \theta}$ with derivative $c s^{-\theta}$, giving the *exact same* constant $c$ in `HasKLExponentAtWith c f z θ` (see `hasKLExponentAtWith_iff_deriv`). What `hasKLExponentAtWith_of_errorBound` actually gains over `hasKLPropertyAt_of_errorBound` is that it holds for every `θ : ℝ` without requiring $\theta \in [0, 1)$. (Whether the printed Theorem 5 (ii) in Bolte et al. has a worse constant than $\varphi / c_{\mathrm{mod}}$ is unverified here; note that `hasKLPropertyAt_of_errorBound` itself claims no better constant.)
   **Concrete fix**: Replace "with a better constant" with a statement of what actually holds (e.g., "giving the same desingularizing function for `θ ∈ [0, 1)`, and holding for every `θ : ℝ`"), unless a check of Bolte et al. Theorem 5 (ii) shows a concrete extra factor in the paper, in which case state that factor explicitly.

4. **Location**: [FINDINGS.md](FINDINGS.md#L1342-L1348), [KLPolyhedral.lean](ConvexAnalysis/KLPolyhedral.lean#L526-L530) (`hasKLExponent_iInf_comp_add`), and [ROADMAP.md](ROADMAP.md#L5202-L5204)
   **Severity**: documentation
   **What is wrong**: The `FINDINGS.md` entry on Li–Pong 2018, Corollary 5.1 (i) states *"Here `h` and `A` may depend on `i`, and `x` may range over a Hilbert space"* without mentioning that the target space `K` (resp. `K i`) of `A` (resp. `A i`) must still be finite-dimensional (`[FiniteDimensional ℝ K]`, `[FiniteDimensional ℝ (K i)]`). Similarly, the docstring of `hasKLExponent_iInf_comp_add` and the `ROADMAP.md` M27-B2 summary omit the finite-dimensionality of `K i` (and `ROADMAP.md` omits `LowerSemicontinuous (h i)` for minima). Conversely, `FINDINGS.md` says `h` must be lower semicontinuous and `x` in a Hilbert space, whereas for a single function (`IsPolyhedralFun.hasKLExponent_comp_add`) neither `LowerSemicontinuous h` nor `[CompleteSpace H]` is required.
   **Concrete fix**: In `FINDINGS.md`, clarify that `A` (resp. `A i`) maps into a finite-dimensional space `K` (resp. `K i`), and note that `LowerSemicontinuous h` and completeness of `H` are needed only for the minimum of several functions, not for a single `h (A x) + P x`. Mention finite-dimensional `K i` in the docstring of `hasKLExponent_iInf_comp_add` and in `ROADMAP.md` (along with `LowerSemicontinuous (h i)` for minima).

5. **Location**: [KLPolyhedral.lean](ConvexAnalysis/KLPolyhedral.lean#L698-L748) (`forwardBackward_exists_forall_le_pow`) and [KLPolyhedral.lean](ConvexAnalysis/KLPolyhedral.lean#L812-L843) (`ista_exists_forall_le_pow`)
   **Severity**: missing generality or API
   **What is wrong**: Both theorems relax the objective-value geometric factor `p` to `√p = q`, stating `‖x k - w‖ ≤ C * q ^ k` and `F (x (k + 1)) - F w ≤ C * q ^ k` with the same `q`, even though the proof already establishes the sharper `q ^ (2 * k)` (`= p ^ k`) decay for the values (matching `proxGrad_rates_of_hasKLExponentAt` in `KLRates.lean`, which states `q ^ (2 * k)` for values and `q ^ k` for iterates).
   **Concrete fix**: Consider strengthening the value bound to `C * q ^ (2 * k)` (or `C * (q ^ 2) ^ k`), which follows from the existing `hN` without weakening `p` to `√p` (changing only `pow_succ'` in the shift for `ista_exists_forall_le_pow`).

6. **Location**: [KLPolyhedral.lean](ConvexAnalysis/KLPolyhedral.lean#L429-L434) (`IsLocallyStrongConvexFun`) and [KLPolyhedral.lean](ConvexAnalysis/KLPolyhedral.lean#L476-L486) (`IsPolyhedralFun.hasKLExponent_comp_add`)
   **Severity**: missing generality or API
   **What is wrong**:
   - `IsLocallyStrongConvexFun` is declared inside `section Exponent`, so it picks up `[InnerProductSpace ℝ K]` (through `StrongConvexOn`'s `NormedSpace` requirement) even though its definition only uses `[NormedAddCommGroup K] [NormedSpace ℝ K]`. Also, two basic consequences of `IsLocallyStrongConvexFun` (`∀ w, ⊥ < h w` and `IsOpen (effectiveDomain h)`) are implicit in the definition but not exposed as lemmas.
   - `IsPolyhedralFun.hasKLExponent_comp_add` requires `[FiniteDimensional ℝ K]`, whereas `IsPolyhedralFun.hasKLExponent_leastSquares_add` only requires `[FiniteDimensional ℝ A.range]`; restricting `h` to `A.range` makes `hasKLExponent_comp_add` work under `[FiniteDimensional ℝ A.range]` as well.
   - For `IsPolyhedralFun`, the docstring states "The constant function `⊤` is included", but there is no `isPolyhedralFun_top` lemma, nor convenience constructors for positive scaling `IsPolyhedralFun.const_mul`, finite suprema (`iSup`/`Finset.sup'`, needed e.g. for $\ell_\infty$), or indicators of polyhedra with linear equations.
   **Concrete fix**: Define `IsLocallyStrongConvexFun` with `[NormedAddCommGroup K] [NormedSpace ℝ K]` and expose `bot_lt` / `isOpen_effectiveDomain`; add `isPolyhedralFun_top`, `IsPolyhedralFun.const_mul`, and a finite-sup constructor; optionally generalize `hasKLExponent_comp_add` to `[FiniteDimensional ℝ A.range]`.

7. **Location**: [KLCalculus.lean](ConvexAnalysis/KLCalculus.lean#L451-L483), `HasKLExponentAt.sum_piLp` and `HasKLExponentAtWith.comp`
   **Severity**: missing generality or API
   **What is wrong**:
   - Separable-sum KL exponent rules are stated only on `PiLp 2 E`, with no two-block `WithLp 2 (H × K)` companion (`fun p ↦ f p.1 + g p.2`), even though `LimitingSubdifferential.lean` and `PALM.lean` work on `WithLp 2 (H × K)`.
   - `HasKLExponentAtWith.comp` always requires a strict inequality `c * ‖R‖ < c'`, so even for an affine map or isometry (where `fderiv ℝ F x` is constant and `‖D - F' z‖ = 0`), it loses the exact constant `c * ‖R‖` (e.g., `c` for a translation).
   **Concrete fix**: Add two-block wrappers on `WithLp 2 (H × K)` (if needed by PALM consumers) and a corollary `HasKLExponentAtWith.comp_linearMap` (or affine map) giving the exact constant `c * ‖R‖` when `0 < ‖R‖`.

8. **Location**: [DESIGN.md](DESIGN.md#L151-L153)
   **Severity**: documentation
   **What is wrong**: `DESIGN.md` describes `IsPolyhedralFun P` as *"the epigraph is the solution set of finitely many linear inequalities, and `P` never takes the value `⊥`"*, omitting that the linear functionals in `IsPolyhedralFun` are **continuous** (`H →L[ℝ] ℝ`), so the half-spaces are closed (which is what yields `IsPolyhedralFun.lowerSemicontinuous` in infinite-dimensional spaces, in contrast to `HoffmanBound.lean` which uses `E →ₗ[ℝ] ℝ`).
   **Concrete fix**: Change "finitely many linear inequalities" to "finitely many continuous linear inequalities" (or "closed half-spaces").

9. **Location**: [KLCalculus.lean](ConvexAnalysis/KLCalculus.lean#L408-L430) (`HasKLExponentAtWith.sum_piLp_of_le_half`, `sum_piLp_of_half_le`), [FINDINGS.md](FINDINGS.md#L1331-L1341), and [KLPolyhedral.lean](ConvexAnalysis/KLPolyhedral.lean#L182) (`IsPolyhedralFun.add`)
   **Severity**: citation
   **What is wrong**:
   - In `HasKLExponentAtWith.sum_piLp_of_le_half`, `[Li–Pong, Theorem 3.3][LiPong2018]` is placed in the second sentence (so `site/book_index.py` classifies it under "mentioned by" rather than a main statement, unlike `HasKLExponentAtWith.iInf` which cites Theorem 3.1 in its first sentence), and `HasKLExponentAtWith.sum_piLp_of_half_le` does not cite Theorem 3.3. Correspondingly, the `FINDINGS.md` entry links `sum_piLp_of_le_half` but omits `sum_piLp_of_half_le` and `HasKLExponent.sum_piLp`.
   - `IsPolyhedralFun.add` cites `[R, Theorem 19.4][R]` without "part of", whereas Rockafellar Theorem 19.4 covers both sums and infimal convolutions (compare `IsPolyhedralFun.comp`, which writes "part of `[R, Corollary 19.3.1][R]`").
   **Concrete fix**: Move `[Li–Pong, Theorem 3.3][LiPong2018]` into the first sentence of `HasKLExponentAtWith.sum_piLp_of_le_half` (and optionally `sum_piLp_of_half_le`), link `sum_piLp_of_half_le` and `HasKLExponent.sum_piLp` in `FINDINGS.md`, and write "part of `[R, Theorem 19.4][R]`" in `IsPolyhedralFun.add` (after checking against Rockafellar).

10. **Location**: [KLCalculus.lean](ConvexAnalysis/KLCalculus.lean#L291-L296), `HasKLExponent.iInf` (minor observation)
    **Severity**: missing generality or API
    **What is wrong**: `HasKLExponent.iInf` requires `hdom : ∀ i, ∀ x, ⊥ < F i x → F i x < ⊤ → (limitingSubdifferential (F i) x).Nonempty` (needed in infinite-dimensional Hilbert spaces, and for `θ < 0`). In `[ProperSpace H]` (finite dimension) with `θ ≥ 0`, `hdom` is actually unnecessary: if an active `F i` has `limitingSubdifferential (F i) x = ∅`, then compactness of closed balls forces `‖u‖ → ∞` for `u ∈ ∂̂ (F i) y` as `y → x` with `F i y → F i x`, so `(F i y - F i x)^θ ≤ 1 ≤ c * ‖u‖` holds automatically near `x`.
    **Concrete fix**: Keep `HasKLExponent.iInf` as is for infinite-dimensional spaces and arbitrary `θ`; optionally add a finite-dimensional variant without `hdom` when `θ ≥ 0` if future consumers encounter functions with `dom ∂_L f ⊊ dom f`.

---

### Unverified Items (requiring papers, books, or external repositories)

- **Li & Pong (`arXiv:1602.02915v6`, Found. Comput. Math. 2018)**: exact numbering and printed hypotheses of Theorems 3.1, 3.2, 3.3, Corollary 3.1, Corollaries 5.1 (i)–(ii) and 5.2 (in particular, whether continuity on `dom ∂f` and $C^2$ of $h$ are stated exactly as reported in `KLCalculus.lean`, `KLPolyhedral.lean`, and `FINDINGS.md`), and absence of prose overlap with the paper.
- **Bolte, Nguyen, Peypouquet & Suter (`arXiv:1510.08234v3`, Math. Program. 2017)**: exact wording and numbering of Theorem 5 (ii), Corollary 6 (ii) (including the unbound $r_0$ and the definition of moderate behaviour on the whole domain of $\varphi$), Theorem 25, whether Theorem 5 (ii) prints a constant worse than $\varphi / c_{\mathrm{mod}}$, bibliographic fields in [docs/references.bib](docs/references.bib#L1493-L1504), and absence of prose overlap with the paper.
- **Rockafellar (`[R]`) and Rockafellar–Wets (`[RW]`)**: exact theorem/exercise numbers `[R, Section 19]`, `[R, Corollary 19.3.1]`, `[R, Theorem 19.4]`, `[R, Theorem 23.10]`, `[RW, Proposition 10.5]`, `[RW, Exercise 10.7]`.
- **Hoffman 1952 (`Hoffman1952`)**: bibliographic details (volume, issue, pages, DOI) in [docs/references.bib](docs/references.bib#L2694-L2703).
- **External Lean repositories and Mathlib PRs**: all claims about PaperLib (`PointwiseMinKL.lean`, `PolyhedralQuadraticKL.lean`, `MoreauKL.lean`, `SeparableKL.lean`, `LinearProgramming/HoffmanBound.lean`, `Convex/HoffmanConstant.lean`, and `hasSubdiffLojasiewiczAt_erealFinsetInf`), optlib, ReasBook (`v4.32.2`, `Papers/TR_LALM_theory`), and absence of open Mathlib PRs for Hoffman bounds or KL calculus.
