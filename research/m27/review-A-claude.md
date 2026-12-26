# Review of M27-A

I reviewed commit f690b6e. All theorems are correct as Lean statements. One of them (finding 1) says much less than its docstring. The "Other work" text is wrong about PaperLib (finding 2). The other findings are gaps in usability, missing results with short proofs, and prose. I did not read the Gemini review that was committed while I worked.

## Findings

### 1. `IsDescentSeqTo.exists_eventually_tsum_le` loses the link between `φ` and `f` (important)
**Place:** `KLRates.lean:570`, also cited as Frankel–Garrigos–Peypouquet, Theorem 3.

**Problem:** The conclusion is `∃ η > 0, ∃ φ, IsDesingularizing η φ ∧ ∀ᶠ k, …`. The docstring says "for a desingularizing function `φ` of `f` at `z`", but nothing in the statement relates `φ` to `f`. A user who knows `φ` cannot get the bound for that `φ`.

**Evidence:** The conclusion holds for every descent sequence of finite length whose gaps `r k` tend to 0, without the KL inequality (argued on paper, not in Lean):
- Let `T k` be the tail on the left-hand side.
- If the gaps stay positive, `ω(s) = sup {T k : r (k+1) ≤ s}` tends to 0 as `s → 0`. It has a concave majorant `ω̂` with the same limit.
- `φ(s) = 2 ∫₀¹ ω̂(ts) dt + s` is then desingularizing and bounds `T k`.
- If a gap is 0, the sequence has stopped and `T k = 0`.

**Proposal:** Take `η`, `φ`, `IsDesingularizing η φ` and the eventual KL inequality for this `φ` as hypotheses and conclude the bound. At the least, return the KL inequality for `φ` in the conclusion. The proof already has it. The sequence version `summable_and_tsum_norm_sub_le_of_kl` has an explicit `φ` and is fine.

### 2. "Other work" is wrong and incomplete about PaperLib (important)
**Place:** `KLRates.lean` (Implementation notes), `KLExponent.lean` ("Other work"), `ROADMAP.md`.

**Problem:** The text presents PaperLib as having only sequences whose subgradient at `x k` is bounded by the next step. It then contrasts this with "here the relative error is that of the proximal methods". That describes `DiscreteKLRate.lean` correctly, but another PaperLib file covers our case.

**What PaperLib has:**
- **`Optimization/Nonconvex/ProximalAlternating/LinearRate.lean`** uses our (H2), with the subgradient at the successor.
  - `convergesRLinearlyTo_of_kl_descent_succ_error`: R-linear convergence of the iterates for `θ ∈ (0, 1/2]`.
  - `exists_forall_eq_of_twoSided_kl_descent_zero_succ_error`: finite termination for `θ = 0`, under a two-sided inequality.
  - `tendsto_and_convergesRLinearlyTo_of_proximal_kl`: a global version for bounded sequences in finite dimension.
  - Its header also names the run `(k+1)^(-1/2)` for `x⁴` as a witness, the same run as ours.
- **`DiscreteKLRate.lean`** is not only about abstract sequences. It has bridges to `φ : E → EReal` with limiting subgradients.
- **`VariationalAnalysis/LojasiewiczExponent.lean`** defines the exponent (`HasSubdiffLojasiewiczAt`, `θ ∈ (0, 1)`), with monotonicity, noncritical points and the implication to KL.
- **Calculus rules that `KLExponent.lean` lists as not formalized:**
  - `PointwiseMinKL`: finite minima and the quadratic coupling (Li–Pong, Theorems 3.1 and 3.6, by its own header).
  - `MoreauKL`: Moreau envelopes.
  - `PolyhedralQuadraticKL`: exponent `1/2` for quadratics on polyhedra.
  - `AnalyticKL`: real analytic functions.

`KLExponent.lean` does not mention PaperLib at all.

**What remains ours, as far as I saw:** explicit constants, rates for the values, the sublinear regime with the successor error, the superlinear order, and `a`, `b` for the three methods.

**Proposal:** Rewrite both paragraphs and the ROADMAP item accordingly.

### 3. ReasBook: result of the missing search
I listed the file trees of all branches. I also searched the Lean text of nine of them for "Kurdyka" and "Łojasiewicz", among them v4.26.0 to v4.32.2.

- v4.30.0, v4.32.0, v4.29.0 and v4.26.0 contain nothing.
- v4.32.2 and `paper/tr-lalm-theory-v4.32.2` contain `Papers/TR_LALM_theory/Theorem_2_13/KurdykaLojasiewicz.lean`. It defines the KL property for real valued functions through `gradient`. The paper's files use it for the finite length of a linearized augmented Lagrangian method.
- `book/optimization-lean432` has two helper lemmas on the Polyak–Łojasiewicz inequality.
- I found no KL exponents and no KL rates.

**Proposal:** Record this in one sentence in both module docstrings and in the ROADMAP.

### 4. There is no rate from a known index for descent sequences
**Place:** `KLRates.lean`, "From which index the bounds hold".

**Problem:** The main theorems say `∀ᶠ N, ∀ k`, and `N` depends on the neighbourhood and on the run. This is honest and documented. In many examples, including task (a), the inequality holds globally. The docstring then refers the user to the results in normed spaces. The user has to shift indices by hand through `gap`, because the lemma that does this (`eventually_shift`) is private and only eventual.

**Proposal:** Add versions with the hypothesis "for all `k ≥ N` the inequality of `eventually_rpow_le` holds" and the conclusion "for every `k`, from `N + 1` on". The eventual theorems then follow. I proved the version for `θ = 1/2` in about 15 lines from `gap` and `le_pow_and_tsum_le_pow_of_descent`.

### 5. The superlinear rate of the iterates has a short proof, with an order
**Place:** listed as "not formalized" in `KLRates.lean` and `ROADMAP.md`.

**Result:** For `0 < θ < 1/2` there is `K` with `‖x (k+1) - z‖ ≤ K ‖x k - z‖ ^ (1/(2θ))` for all large `k`. This is Q-superlinear with the same order as the values. Bento et al., Theorem 3 (ii), state superlinear convergence without an order. Their printed argument bounds the tail by `C ψ(x_{k-1})^(1/2)`, which by itself gives only R-superlinear convergence. The statement is true.

**Proof** (checked in Lean for sequences in a normed space, about 80 lines), with `R = r (k+1)`:
1. (H1) and the tail bound give `‖x (k+1) - z‖ ≤ 2 √(R/a) + D/(a(1-θ)) R^(1-θ) ≤ K₁ √R` for `R ≤ 1`.
2. The Łojasiewicz inequality gives `√R ≤ (D ‖x (k+1) - x k‖)^(1/(2θ))`.
3. The step is at most `‖x k - z‖ + ‖x (k+1) - z‖`. The second term is absorbed because the exponent is greater than 1.

**Proposal:** Add it.

### 6. Strong convexity is missing, and the growth lemma loses a factor of 4
**Place:** `KLExponent.lean`.

**Problem:** For a nonsmooth strongly convex function the only route is `ConvexFun.hasKLExponentAtWith_of_growth` with `p = 2` and `c = μ/2`. It gives the constant `√(2/μ)`. The sharp constant is `1/√(2μ)`, half of that, so `(c b)²` in the rate is 4 times too large.

In task (a) the factor is `36/37` instead of `9/10`. The true factor for the values is `1/4`.

**Proposal:** Add the lemma that a `μ`-strongly convex `f` has the exponent `1/2` with constant `1/√(2μ)`. From the strong subgradient inequality this took me about 15 lines. It covers the most common use of the proximal gradient rate.

### 7. The clean form for `θ = 1/2` exists only for the proximal gradient method
**Place:** `proxGrad_eventually_forall_le_pow`.

**Problem:** For the proximal point method and PALM the user gets `eventually_forall_le_pow` with `g ^ (2 * (1/2) - 1)` in the factor and must simplify it. The bound on `‖x (N+k+1) - z‖` must also be assembled from the tail sum.

**Proposal:** State the `θ = 1/2` theorem for `IsDescentSeqTo`, with factor `(1 + a/(c b)²)⁻¹` and the distance bound. Derive the proximal gradient version from it, and the other two methods in one line each.

### 8. The extension from `p ≥ 1` to `p > 0` adds only a degenerate case
**Place:** `ConvexFun.hasKLExponentAtWith_of_growth`, `ConvexFun.hasKLPropertyAt_of_growth`, and the ROADMAP ("now for `p > 0` instead of `p ≥ 1`").

**Problem:** For `p < 1` the hypotheses force `f x = ⊤` for every `x ≠ x₀`. I proved this in Lean: convexity makes `f` grow at most linearly along a segment, but `t^p` is much larger than `t` near 0. The statement is true, but the text suggests a real gain.

**Proposal:** Say so in one sentence in the docstring, or return to `p ≥ 1`. Remove the emphasis in the ROADMAP.

### 9. The factor does not always tend to 0
**Place:** docstring of `eventually_forall_le_pow` ("for `θ < 1/2` it tends to `0` as `N → ∞`").

**Problem:** If the run stops after finitely many steps, then `g = 0`. In Lean `0 ^ (2θ - 1) = 0`, so `q = 1`. The theorem stays true, since both sides are 0.

**Proposal:** Add "as long as the gaps are positive".

### 10. Citations
- **`proxGrad_eventually_forall_le_pow`:** it cites Li–Pong, Remark 5.1, which applies the result to problem classes. The general statement is **Proposition 5.1**: bounded iterates, `inf f > -∞`, a KL function with exponent `1/2`. Cite that.
- **`eventually_forall_le_pow`, `eventually_forall_le_rpow`, `rates`:** they say "(for constant parameters)" after the citation. By `AGENTS.md` this should be "special case of" directly before it, or the index lists them as the full theorem. The same holds for `eventually_forall_eq`, `exists_eventually_tsum_le` and the two sequence versions of Theorem 3.
- **`eventually_forall_le_pow`:** Theorem 4 (ii) covers `θ ∈ (0, 1/2]` in our convention. Our statement also includes `θ = 0`.
- **`docs/references.bib`:** the entry of Bento et al. lacks the article number. Crossref gives 41.

### 11. Smaller points
- **Global Lipschitz constant:** `proxGrad_*` needs `∇f` to be Lipschitz on the whole space, as in the sources. Gradient descent on `(x² - 1)²` is therefore not covered directly. The splitting in task (c) avoids this. A remark in the docstring would help users.
- **Index lag:** the distance bounds start at `x (N+1)`, not at `x N`. Since `‖x (k+1) - x k‖ ≤ √(r k / a)`, replacing `√(g/a)` by `2 √(g/a)` gives a bound for `‖x (N+k) - z‖` with the same factor.
- **`verify/NonVacuity.lean`:** the docstring "The exponent `1` is excluded in the rates, but …" does not describe its example, which shows the exponents `0` and `1/2` for `|x|`.

## Usability tasks
All three compile without `sorry`, for arbitrary runs.

| Task | Result | Difficulty |
|---|---|---|
| (a) proximal gradient method, `(x-1)²/2 + \|x\|`, step `1/2`, cluster point `0` | values decrease by `36/37` per step from some `N` on | easy; weak constant (finding 6), unknown `N` although the inequality is global (finding 4) |
| (b) proximal point method, `x⁴`, step 1, any start | values `O(k^(-2))`, iterates `O(k^(-1/2))` | good; boundedness and the limit `0` come from existing theorems; some conversions with `toReal` and exponents |
| (c) double well as `(1 - 2x²) + x⁴`, step `1/8`, cluster point `1` | exponent `1/2` with constant `1/2` proved by hand; factor `18/19` | good; `hasKLExponentAtWith_coe_iff` works well; needs the splitting (finding 11) |

## Checked and found correct
- **Definition:** it agrees with Li–Pong, Definition 2.3, with the constant on the other side. Both forms (`infEDist`, derivative) are right. Dropping the bound on the values for `C¹` functions is justified by continuity. Lemma 2.1 is matched, with fewer hypotheses.
- **Recursions:** I recomputed `k ≥ C r 0`, `(1 + r 0^(α-1)/C)⁻¹`, the order `1/α` and `κ = (α-1)/(C + r 0^(α-1))`, including `r 0 = 0`. The claim `2C/(k+2)` for `α = 2`, `r 0 ≤ C` holds. As `r 0 → 0`, `κ` tends to `(α-1)/C`, the constant of the corresponding differential equation.
- **Rates:** `C = (c b)²/a`, both exponents, `K` and `√q` are right. The index shift agrees with Frankel et al., Theorems 3 and 4, whose exponent is `1 - θ`. I found no error in the parts of the sources used here.
- **Constants of the methods:**
  - Proximal point: `1/(2γ₁)` and `1/γ₀`.
  - Proximal gradient: `(1 - γ₁L)/(2γ₁)` and `1/γ₀ + L`.
  - PALM: I recomputed `(1 - 1/γ)/(2τ₁)`. `M + 3/τ₀` comes from an existing lemma.
- **Changed old files:** no statement became weaker. Four theorems moved to `KLExponent.lean`, so importing only `KurdykaLojasiewicz.lean` no longer provides them. Several private lemmas are now public under sensible names. The Lean files of the library do not contain a second version of the general recursion; `le_div_of_sq_succ_le_mul_sub` is the related case `α = 2`.
- **Examples:** the witnesses fit the regimes, and `x⁴` attains the sublinear order.
- **Runs:** `verify/check_sources.sh`, `verify/Axioms.lean` and `verify/NonVacuity.lean` (warnings as errors) pass.
- **Bibliography:** the three new entries agree with Crossref, except for the missing article number.

## Not checked
- Full build with `--wfail`, `verify/Vacuity.lean`, `verify/check_site.sh`, con-leche and the docBlame lint.
- Attouch–Bolte 2009 (not available to me either), and the wording of Remark 3.4 in Bolte–Sabach–Teboulle.
- PaperLib's proofs and axioms. I read headers and statements only.
- The Lean text of the ReasBook branches outside the nine I searched; for those I saw only file names.
- The claims about Mathlib pull requests and optlib. I did not repeat those searches.
