# Independent Review: M18-N (`AcceleratedCubicNewton.lean`)

**Commit reviewed:** `74d5ab8` (*M18-N: the accelerated cubic Newton method (Nesterov, Section 4.2)*)
**Overall verdict:** No major issues. All four core definitions accurately model Nesterov's accelerated cubic Newton method (including indexing and the first step), all hand-recomputed constants and the `k = 3` failure of condition (4.2.43) for `C = 6 L` check out, and the framing in `FINDINGS.md`, `README.md`, and `ROADMAP.md` is accurate and careful not to overclaim. Below are 3 minor findings and 6 nits, followed by what was verified and remaining uncertainties.

---

## Findings

### Minor

1. **Superfluous hypothesis `hz : f z ≤ f (x + h)`**
   - **Location:** [ConvexAnalysis/AcceleratedCubicNewton.lean:285-286] (`IsCubicNewtonStep.two_mul_pow_mul_sub_le`)
   - **Reason:** The theorem assumes `{z : H} (hz : f z ≤ f (x + h))` to prove `2 * σ ^ 3 * (f (x + h) - f z) ≤ (L + M) ^ 2 * (f x - f z) ^ 2`. When `f (x + h) < f z`, the left-hand side is strictly negative (since `0 < σ`) while the right-hand side is a product of squares (`≥ 0`), so the inequality holds trivially. Dropping `hz` also aligns the statement with the module docstring's remark (line 65) that results compare with every point `z`, not only a minimizer.
   - **Proposal:** Remove `(hz : f z ≤ f (x + h))`, split `rcases le_or_gt (f z) (f (x + h)) with hz | hz` at the start of the proof (closing the `gt` branch with `have : 0 ≤ (L + M) ^ 2 * (f x - f z) ^ 2 := by positivity; nlinarith [pow_pos hσ0 3]`), and drop `with f z ≤ f (x + h)` from the docstring at line 282.

2. **Rate theorems stated only in multiplied form, not divided form**
   - **Location:** [ConvexAnalysis/AcceleratedCubicNewton.lean:545-555] (`mul_sub_le`), [ConvexAnalysis/AcceleratedCubicNewton.lean:680-690] (`mul_sub_le_fourteen`)
   - **Reason:** Both theorems give the division-free form (`k * (k + 1) * (k + 2) * (f (x k) - f z) ≤ 14 * L * ‖z - x 0‖ ^ 3`), whereas the prose in the module docstring (line 37), `README.md:216`, `FINDINGS.md:284`, and sibling rate theorems across the library (`cubicNewton_rate_of_convexOn`, `ista_rate`, `fista_rate`, `IsOptimalMethodRun.sub_le_div_sq`) state `f (x k) - f z ≤ ... / ...`. Downstream callers bounding `f (x k) - f z` directly will have to repeat the division/positivity step.
   - **Proposal:** Keep `mul_sub_le` and `mul_sub_le_fourteen` as the core statements and add a 3-line corollary `IsAcceleratedCubicNewtonRun.sub_le_fourteen_div` stating `f (x k) - f z ≤ 14 * L * ‖z - x 0‖ ^ 3 / (k * (k + 1) * (k + 2))` (and optionally `sub_le_div` using `W k > 0`).

3. **Missing sequence-level quadratic convergence and `ConvergenceRates` bridges**
   - **Location:** [ConvexAnalysis/AcceleratedCubicNewton.lean:285-324], [ConvexAnalysis/AcceleratedCubicNewton.lean:718-847]
   - **Reason:** `two_mul_pow_mul_sub_le` and `sq_mul_norm_gradient_le` prove only the one-step quadratic inequalities (4.2.59) and (4.2.61), not iterated quadratic convergence of a cubic Newton sequence `x (k + 1) = x k + h k` (nor bridges to `ConvergesQQuadratically` / `ConvergesRQuadratically` in `ConvergenceRateBridges.lean`). Likewise, the restart theorems `acceleratedCubicNewton_restart`, `_restart_exp`, and `_restart_of_strongConvex` do not yet provide `ConvergesRLinearly` / `Tendsto` corollaries.
   - **Proposal:** Add sequence-level corollaries (either in `AcceleratedCubicNewton.lean` or in `ConvergenceRateBridges.lean`) for iterated quadratic convergence of strongly convex cubic Newton steps and `ConvergesRLinearly` / `Tendsto` for the restarted runs.

---

### Nits

4. **`0 < σ` can be weakened to `0 ≤ σ` in `sq_mul_norm_gradient_le`**
   - **Location:** [ConvexAnalysis/AcceleratedCubicNewton.lean:309-311]
   - **Reason:** The proof never uses strict positivity of `σ`, and at `σ = 0` the inequality `0 ≤ (L + M) / 2 * ‖g x‖ ^ 2` holds trivially. Weakening `(hσ0 : 0 < σ)` to `(hσ0 : 0 ≤ σ)` matches `IsCubicNewtonStep.mul_norm_gradient_le` directly above it (line 268).
   - **Proposal:** Change `(hσ0 : 0 < σ)` to `(hσ0 : 0 ≤ σ)` and update `σ > 0` to `σ ≥ 0` in the docstring at line 307.

5. **Redundant nested induction in `acceleratedCubicNewton_restart`**
   - **Location:** [ConvexAnalysis/AcceleratedCubicNewton.lean:728-736]
   - **Reason:** In the `succ` branch of `have hWm : 0 < W m`, `ih : 0 < W k` is already available, so clearing `ih` and running a second induction to prove `1 ≤ W k` is unnecessary (compare lines 486–488 in `mul_apply_le_cubicEstimate`).
   - **Proposal:** Replace lines 731–736 with `| succ k hk ih => exact ih.trans_le (hW k hk)`, or extract a 3-line private helper shared with `mul_apply_le_cubicEstimate`.

6. **Small missing convenience lemmas on `cubicEstimateSlope`, `cubicEstimateArgmin`, and `IsAcceleratedCubicNewtonRun`**
   - **Location:** [ConvexAnalysis/AcceleratedCubicNewton.lean:344-369], [ConvexAnalysis/AcceleratedCubicNewton.lean:440-449]
   - **Reason:** `cubicEstimate_one`, `cubicEstimate_succ`, and `cubicEstimateSlope_succ` exist, but `cubicEstimateSlope_one : cubicEstimateSlope g W x 1 = 0`, `cubicEstimateArgmin_one : cubicEstimateArgmin g C W x 1 = x 0`, and `IsAcceleratedCubicNewtonRun.v_eq` (`v k = cubicEstimateArgmin g C W x k` for `0 < C`, `1 ≤ k`) are inlined at their call sites (lines 495, 576, 586).
   - **Proposal:** Add those three one-line lemmas to complete the estimating-function API.

7. **Confusing "Nesterov 2004, Chapter 4" reference in ReasBook note**
   - **Location:** [ConvexAnalysis/AcceleratedCubicNewton.lean:78]
   - **Reason:** Nesterov's 2004 1st edition did not contain cubic regularization (its Chapter 4 was interior-point methods); cubic regularization was added as Chapter 4 in the 2018 2nd edition. ReasBook names its directory after the 2004 edition while formalizing the 2018 edition, as [ConvexAnalysis/EstimateSequences.lean:136] clarifies.
   - **Proposal:** Reword to `ReasBook (branch v4.30.0; its book directory is named after the 2004 edition, Chapter 4)`.

8. **Unaccelerated rate remark omits `M = L`**
   - **Location:** [ConvexAnalysis/AcceleratedCubicNewton.lean:67-68]
   - **Reason:** `cubicNewton_rate_of_convexOn` gives `9 (L + M) D³ / (2 (k + 5)²)` at `x (k + 1)`; it matches Theorem 4.2.2's `9 L D³ / (k + 3)² = L D³ / (1 + k/3)²` (shifted by one index) specifically for `M = L` (whereas `CubicNewton.lean:106-112` highlights `M = 2 L` for Theorem 4.1.4).
   - **Proposal:** Write `is ConvexAnalysis.cubicNewton_rate_of_convexOn (for M = L) up to a shift of the index`.

9. **Minor naming / non-vacuity coverage nits**
   - **Location:** [ConvexAnalysis/AcceleratedCubicNewton.lean:810] (`acceleratedCubicNewton_restart_of_strongConvex`), [verify/NonVacuity.lean:14717-14834]
   - **Reason:** `acceleratedCubicNewton_restart_of_strongConvex` assumes quadratic growth `σ / 2 * ‖y - xs‖ ^ 2 ≤ f y - f xs` rather than `StrongConvexOn` (a strength, well explained in the docstring, though `_of_quadraticGrowth` would be more literal). Also, while `verify/NonVacuity.lean` already gives a strong non-quadratic witness (`|x|³ / 3 + x²`) for the main accelerated and restarted theorems, it does not directly instantiate `IsCubicNewtonStep.two_mul_pow_mul_sub_le` or `sq_mul_norm_gradient_le` (listed in `## Main statements`).
   - **Proposal:** Optionally add a 3-line witness for `two_mul_pow_mul_sub_le` / `sq_mul_norm_gradient_le` on `acnF` in `verify/NonVacuity.lean`. (Keeping the name `_of_strongConvex` is fine if preferred for readability alongside Nesterov's Theorem 4.2.4.)

---

## What Was Checked and Found Correct

### 1. Definitions, indices, and first step
- **`cubicEstimate` (`line 338`):** For $k = 1$, $\mathrm{Ico}\ 1\ 1 = \emptyset$, giving $\psi_1(z) = f(x_1) + \frac{C}{6}\|z - x_0\|^3$ (no gradient term at $x_1$, matching Nesterov's initialization with $A_1 = 1$ and $x_1 = T_{M_0}(x_0)$). For $k \ge 1$, $\psi_{k+1}(z) = \psi_k(z) + (W_{k+1} - W_k)(f(x_{k+1}) + \langle g(x_{k+1}), z - x_{k+1}\rangle)$.
- **`cubicEstimateArgmin` (`line 368`):** Minimizing $\langle s, z \rangle + \frac{C}{6}\|z - x_0\|^3$ ($C > 0$) gives $s + \frac{C}{2}\|z - x_0\|(z - x_0) = 0 \implies \|z - x_0\| = \sqrt{2\|s\|/C} \implies v = x_0 - \sqrt{2/(C\|s\|)}\, s$. When $s = 0$ (in particular at $k = 1$), Lean's `2 / 0 = 0` yields $v = x_0$, matching the unique minimizer verified by `isMinOn_cubicEstimate_iff`.
- **`IsAcceleratedCubicNewtonRun` (`line 440`):** Correctly captures the first step $x_1 = T_{M_0}(x_0)$ (`step_zero`), $v_k \in \arg\min \psi_k$ (`isMinOn`), the division-free convex combination $W_{k+1} y_k = W_k x_k + (W_{k+1} - W_k) v_k$ (`y_eq`), and $x_{k+1} = T_M(y_k)$ (`step`) for all $k \ge 1$, with no circular dependency (confirmed by `exists_isAcceleratedCubicNewtonRun`).
- **`cubicWeight` (`line 599`):** $W_k = \frac{k(k+1)(k+2)}{6}$ satisfies $W_1 = 1$, $W_2 = 4$, $W_3 = 10$, $W_4 = 20$, and increments $a_k = W_{k+1} - W_k = \frac{(k+1)(k+2)}{2}$ ($a_1 = 3, a_2 = 6, a_3 = 10$).

### 2. Hand recomputation of all constants and statements
- **`norm_pow_three_add_le` (parameter `1/2`):** Verified algebraically via $2(\|y\|^3 - \|x\|^3 - 3\|x\|\langle x, y-x\rangle - \frac{1}{2}\|y-x\|^3) = (b-a)^2(2b+a) + d^2(3a-d) \ge 0$ (dividing by 3 gives Nesterov's Lemma 4.2.3 for $p = 3$ with $\sigma_3 = 2^{2-3} = 1/2$).
- **`apply_add_le_sub_inner` (constant `1/3`):** Combining $f(x+h) \le f(x) + \langle g(x), h\rangle + \frac{1}{2}\langle A(x)h, h\rangle + \frac{M}{6}\|h\|^3$ (`le_cubicModel`) with $\langle g(x), h\rangle = -\langle A(x)h, h\rangle - \frac{M}{2}\|h\|^3$ (`inner_eq`) gives $-\frac{1}{2} + \frac{1}{6} = -\frac{1}{3}$, i.e., $f(x+h) \le f(x) - \frac{1}{2}\langle A(x)h, h\rangle - \frac{M}{3}\|h\|^3$. Tight for quadratics ($L = M = 0$).
- **`two_mul_norm_gradient_pow_three_le` (Lemma 4.2.5, `M ≥ 2 L`):** From $G^2 + \frac{M^2 - L^2}{4} r^4 \le M r P$ (`sq_norm_gradient_add_le`) and $G \le \frac{L+M}{2} r^2$ (`norm_gradient_le`), the function $r \mapsto \frac{G^2}{Mr} + \frac{M^2-L^2}{4M} r^3$ is nondecreasing on $r \ge \sqrt{2G/(L+M)}$ iff $3(M^2 - L^2) \ge (L+M)^2 \iff M \ge 2L$, with boundary value $\sqrt{\frac{2}{L+M}} G^{3/2}$, i.e., $2 G^3 \le (L+M) P^2$. Tight for linear functions ($L = 0$) and at $M = 2L$.
- **`sq_mul_norm_gradient_pow_three_le` (`(M/3)²`, `((L+M)/2)³`), `mul_norm_gradient_le` (`L + M`), `two_mul_pow_mul_sub_le` (`2 σ³`, `(L+M)²`), `sq_mul_norm_gradient_le` (`(L + M) / 2`):** All algebra checked by hand. For `sq_mul_norm_gradient_le`: $-\langle g(x), h\rangle = \langle A(x)h, h\rangle + \frac{M}{2}\|h\|^3 \ge \sigma \|h\|^2 \implies \sigma \|h\| \le \|g(x)\|$; combined with $\|g(x+h)\| \le \frac{L+M}{2}\|h\|^2$ this yields $\sigma^2 \|g(x+h)\| \le \frac{L+M}{2}\|g(x)\|^2$ (for $M = L$, $L/\sigma^2$, indeed four times smaller than $4L/\sigma^2$; for $M = 0$, recovers pure Newton's $L/(2\sigma^2)$).
- **Estimating-sequence induction (`mul_mul_le_of_weight`, `mul_apply_le_cubicEstimate`, `cubicEstimate_le`, `mul_sub_le`):**
  - Growth of $\psi_k$: $\frac{C}{6}\cdot\frac{1}{2}\|z - v_k\|^3 = \frac{C}{12}\|z - v_k\|^3$.
  - Minimizing $\frac{C}{12} r^3 - a_k G r$ over $r \ge 0$ gives $-\frac{4}{3\sqrt{C}}(a_k G)^{3/2}$. Requiring $A_{k+1}\sqrt{\frac{2}{L+M}} G^{3/2} \ge \frac{4}{3\sqrt{C}}(a_k G)^{3/2}$ squares to $8(L+M)a_k^3 \le 9 C A_{k+1}^2$, matching `hweight` and the Young-inequality identity $4(X+Y)^3 - 27 X^2 Y = (X - 2Y)^2(4X + Y) \ge 0$.
  - Base case of $R_1^2$: $f(x_1) \le f(z) + \frac{L + M_0}{6}\|z - x_0\|^3$, so $\psi_1(z) \le f(z) + \frac{L + M_0 + C}{6}\|z - x_0\|^3$.
- **Constants `12 L` and `14` (`mul_sub_le_fourteen`):** With $M_0 = L$, $M = 2L$, $K = L + M = 3L$, condition (4.2.43) requires $C \ge 4K = 12L$. Taking $C = 12L$ gives $L + M_0 + C = 14L$, and dividing $\frac{14L}{6}\|z - x_0\|^3$ by $W_k = \frac{k(k+1)(k+2)}{6}$ yields $k(k+1)(k+2)(f(x_k) - f(z)) \le 14L\|z - x_0\|^3$. Strictly positive `0 < L` is genuinely needed because `hC : 0 < 12 * L`.
- **Constant `42 e` (`acceleratedCubicNewton_restart_exp`):** In `acceleratedCubicNewton_restart`, `L + M₀ + C ≤ 2 q σ W m` with $L + M_0 + C = 14L$, $q = e^{-1}$, $W_m = \frac{m(m+1)(m+2)}{6}$ becomes $14L \le \frac{\sigma m(m+1)(m+2)}{3e} \iff 42 e L \le \sigma m(m+1)(m+2)$.
- **Constant `L / 3` (`IsCubicNewtonStep.sub_le_exp`):** From `apply_add_le_add` with $M = L$, $(L + L)/6 = L/3$.
- **Constant `112` (`acceleratedCubicNewton_restart_of_strongConvex`):** Requiring $\frac{14L (R / 2^k)}{m_k(m_k+1)(m_k+2)} \le \frac{\sigma}{8}$ so that $\frac{\sigma}{2}\|u_{k+1} - x^\star\|^2 \le f(u_{k+1}) - f(x^\star) \le \frac{\sigma}{8}\|u_k - x^\star\|^2 \le \frac{1}{4}(f(u_k) - f(x^\star))$ gives $8 \times 14 \, L R = 112 L R \le 2^k \sigma m_k(m_k+1)(m_k+2)$.

### 3. Recomputation of the book's choice `C = 6 L` failing (4.2.43) at `k = 3`
- For $A_k = \frac{k(k+1)(k+2)}{6}$ and $a_k = A_{k+1} - A_k = \frac{(k+1)(k+2)}{2}$:
  $$a_k^{-3/2} A_{k+1} = \frac{(k+1)(k+2)(k+3)/6}{((k+1)(k+2)/2)^{3/2}} = \frac{\sqrt{2}\,(k+3)}{3\sqrt{(k+1)(k+2)}}.$$
- Comparing with $\frac{2}{3}$: $\frac{2(k+3)^2}{9(k+1)(k+2)} \ge \frac{4}{9} \iff (k+3)^2 \ge 2(k+1)(k+2) \iff k^2 \le 5 \iff k \le 2$.
  - $k = 1$: $4 / 3^{3/2} \approx 0.7698 \ge 2/3$.
  - $k = 2$: $10 / 6^{3/2} \approx 0.6804 \ge 2/3$.
  - $k = 3$: $20 / 10^{3/2} = \sqrt{2/5} \approx 0.6325 < 2/3$.
  - Infimum as $k \to \infty$: $\frac{\sqrt{2}}{3} \approx 0.4714$.
- Directly in the squared condition `8 * (L + M) * a_k^3 ≤ 9 * C * A_{k+1}^2` for $M = 2L$, $C = 6L$, $L > 0$:
  - At $k = 3$ ($a_3 = 10$, $A_4 = 20$): $\text{LHS} = 8 \cdot 3L \cdot 1000 = 24000L > 21600L = 9 \cdot 6L \cdot 400 = \text{RHS}$.
  - Equivalently in `cubicWeight_condition_iff`: $4K(k+1)(k+2) \le C(k+3)^2$ at $k = 3$ gives $240L \le 216L$, false.
- Necessary and sufficient condition for all $k \ge 1$ (`forall_cubicWeight_condition_iff`, with `0 ≤ K` genuinely needed because for $K < 0$ the supremum over $k \ge 1$ occurs at $k = 1$ with $\frac{3}{2} K \le C$): since $\frac{(k+1)(k+2)}{(k+3)^2} \uparrow 1$, $4K \le C$ is both necessary and sufficient. With $K = 3L$, this is $C \ge 12L$.

### 4. Documentation, citations, `verify/NonVacuity.lean`, and codebase conventions
- All public declarations and structure fields in `ConvexAnalysis/AcceleratedCubicNewton.lean` have docstrings; all lines are $\le 100$ characters; `ConvexAnalysis.lean` imports the new module in alphabetical order; `Nesterov2008` is added to `docs/references.bib` with matching bibliographic data.
- `FINDINGS.md`, `README.md`, and `ROADMAP.md` are mutually consistent, use exact Lean anchor names, place the Theorem 4.2.3 entry under *Gaps and slips in proofs*, and explicitly note that only the proof's condition (4.2.43) fails (leaving open whether the constant `8` holds by another argument).
- `verify/NonVacuity.lean` (`acnF x = |x|³ / 3 + x²`) correctly verifies differentiability, `2`-Lipschitz Hessian, convexity, cubic growth (`σ = 1`, `84 e < 252 ≤ 336 = 6 · 7 · 8`), and quadratic growth (`σ = 2`, `224 ≤ 240 = 2 · 4 · 5 · 6`).
- No duplicated declarations found against `CubicNewton.lean`, `DampedNewton.lean`, `UniformConvexity.lean`, or Mathlib.

---

## Uncertainties

- **Exact printed equation/theorem numbers in Nesterov (2018) and CORE DP 2005/68:** The PDFs of *Lectures on Convex Optimization* (2nd ed., 2018) and Nesterov (2008) / CORE Discussion Paper 2005/68 were not available in the workspace, so while every mathematical formula, derivation, and constant was verified independently, the literal equation/theorem numbers cited from those texts—specifically `(4.2.15)`, `(4.2.28)`, `(4.2.29)`, `(4.2.31)`, `(4.2.32)`, `(4.2.38)`–`(4.2.45)`, `(4.2.47)`, `(4.2.52)`, `(4.2.54)`, `(4.2.56)`, `(4.2.58)`, `(4.2.59)`, `(4.2.61)` (including the book's reported constant `4 L / σ²`), `(4.2.67)`, `Theorem 4.2.2`–`4.2.4`, `Lemma 4.2.3`/`4.2.5`/`4.2.7`, and CORE DP 2005/68 `(4.7)` / `Theorem 2` / `Lemma 8`—could not be checked against the printed pages.
- **Lean elaboration / kernel build:** Per `REVIEW_TASK.txt`, Lean was not executed; proof validity was verified by reading the code and checking the mathematics by hand.
