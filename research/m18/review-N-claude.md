# Review of M18-N

## Verdict
**Accept after minor changes.** I found no false or vacuous statement. The definitions model the method (4.2.46) correctly, and the constant `14` and the finding on (4.2.45) are right.

The main points:
- One further gap in the source that the commit does not notice (finding 1). The Lean theorem avoids it.
- A cheap missing result, (4.2.50)–(4.2.52), with a complete proof supplied.
- Three superfluous hypotheses and one that can be weakened.

Verified Lean code is in a scratch file (`R1.lean`). It compiles without errors or warnings. I printed axioms only for `cubicNewton_linear_rate`: propext, Classical.choice, Quot.sound.

## Findings

### 1. minor (but a new literature finding): the base case of Theorem 4.2.4 fails
**Where:** `AcceleratedCubicNewton.lean:786-790` (docstring of `acceleratedCubicNewton_restart_of_strongConvex`), FINDINGS.md:284.

**The gap.** The process (4.2.64) starts at `y₀ = T_L(x₀)`. The proof claims (4.2.67), `‖y₀ - x*‖ ≤ R`, "is true for k = 0" from `‖x₀ - x*‖ ≤ R`. That does not follow, because a cubic step can increase the distance to the minimizer.

**Counterexample on ℝ²** (`L = 1`, `x* = 0`, `x₀ = (12, 5)`, `R = 13`):
`f(x) = K/2 x₂² + ((3x₁ + 4x₂)/5 - 8)₊³/6 + σ/2 ‖x‖²`

| K | σ | `‖T_L(x₀)‖` |
|---|---|---|
| 100 | 0.01 | 13.1628 |
| 100 | 0.02 | 13.1280 |
| 10⁶ | 10⁻⁶ | 13.2363 |

- The numbers are 50-digit arithmetic with first-order residuals below 1e-42 (`review/ce.py`). They are not formalized.
- `f` is σ-strongly convex. Its Hessian is 1-Lipschitz, since it has a single cubic piece with a unit direction.
- The 2005 discussion paper has the same step: (6.8), (6.11), Theorem 3.
- This refutes the induction step at `k = 0`, not the bound (4.2.65) itself.

**The Lean theorem is not affected**, because it assumes `‖u 0 - x⋆‖ ≤ R` for the actual starting point.

**Proposal:**
- (a) Say in the docstring that the runs start at `x₀`, not at `T_L(x₀)`, and why.
- (b) Extend the FINDINGS entry, or add one for Theorem 4.2.4. A Lean counterexample should be feasible, but I did not try it.
- (c) Add the conclusion `f (u (k+1)) - f x⋆ ≤ σ/2 (R / 2^(k+1))²`. It does not involve `f (u 0)`, so it repairs the argument for a start at `x₀`. **Verified in Lean:** `restart_of_strongConvex_apply_le`.

### 2. minor: (4.2.50)–(4.2.52) are cheap and should be included
**Where:** `AcceleratedCubicNewton.lean:75`, ROADMAP item N ("Left out").

`sq_mul_norm_gradient_pow_three_le` (4.2.29) currently has no use in the file, and its use in the book is exactly this. About 70 lines give, **all verified in Lean**:
- `nine_mul_sq_sub_le`: `9 σ (f x - f z)² ≤ 4 ‖∇f x‖³`, which is (4.2.50) squared.
- `IsCubicNewtonStep.one_add_mul_sub_le`: `(1 + √(σ/L)/2)(f(x+h) - f z) ≤ f x - f z`, which is (4.2.51).
- `cubicNewton_linear_rate`: `(1 + √(σ/L)/2)^k (f(x(k+1)) - f x⋆) ≤ L/3 ‖x 0 - x⋆‖³`, which is (4.2.52).

The file would then contain the rate that the restarts improve on.

### 3. minor: superfluous hypothesis `hz : f z ≤ f (x + h)`
**Where:** `IsCubicNewtonStep.two_mul_pow_mul_sub_le`, `AcceleratedCubicNewton.lean:271-280`.

If `f z > f(x+h)`, the left side is `≤ 0` and the right side is a square. Drop `hz`, state the result for every `z`, and remove "with `f z ≤ f (x + h)`" from the docstring. **Verified:** `two_mul_pow_mul_sub_le'`.

### 4. minor: superfluous hypotheses on the stage lengths
- **`acceleratedCubicNewton_restart_exp`:** `hm : 1 ≤ m` follows from `hmσ`, because `m = 0` gives `42 e L ≤ 0`. **Verified** (example in `R1.lean`).
- **`acceleratedCubicNewton_restart_of_strongConvex`:** `hm : ∀ k, 1 ≤ m k` is not needed.
  - For `R > 0` it follows from `hmσ`.
  - For `R = 0` every `u k` equals `x⋆`.
  - **Verified:** `restart_of_strongConvex'`. The `R = 0` case costs about 25 lines. If that is too much, keep `hm`; it is harmless.
- `hm` in the general `acceleratedCubicNewton_restart` is needed, because `W 0` is arbitrary.

### 5. nit: `sq_mul_norm_gradient_le` needs only `0 ≤ σ`
**Where:** `AcceleratedCubicNewton.lean:301`. It currently assumes `0 < σ`. **Verified** (last example in `R1.lean`).

### 6. nit: citation (4.2.56) is not exact
**Where:** `IsCubicNewtonStep.sub_le_exp`, `AcceleratedCubicNewton.lean:766`.

(4.2.56) is the iteration count `O(γ₃^(-1/3) ln(…))`. The inequality that is proved is the unnumbered display after Lemma 4.2.7, just before (4.2.56). Write "the display before (4.2.56)".

The lemma is also only `apply_add_le_add` at `y = x⋆` multiplied by a factor. A general `q` in place of `Real.exp (-k)` would make it usable with `acceleratedCubicNewton_restart` too.

### 7. nit: "up to a shift of the index" undersells the match
**Where:** module docstring, `AcceleratedCubicNewton.lean:71`.

`cubicNewton_rate_of_convexOn` with `M = L` gives `f(x(k+1)) - f x⋆ ≤ 9 L D³/(k+5)²`. That is exactly (4.2.35), `9 L D³/(k+4)²` at `x_k`, for `k ≥ 1`. Say "is … with `M = L`, with the same constant".

### 8. nit: the ReasBook remark is incomplete
**Where:** module docstring line 80, ROADMAP item N.

- **Right:** branch v4.30.0 has Lemma 4.2.5 (no `sorry` in that file), and `Theorem_4_2_3.lean` states the constant `8` and contains a `sorry` (line 718).
- **Incomplete:** the branch also has files for Lemmas 4.2.1–4.2.4, 4.2.6 and 4.2.7 and Theorems 4.2.1 and 4.2.2. I checked that these files exist, not what they contain.

"has Lemma 4.2.5, among others of Section 4.2" would be accurate.

### 9. nit: junk values are not documented
**Where:** `IsAcceleratedCubicNewtonRun`. `y 0`, `v 0` and `W 0` are unconstrained and unused. One sentence in the docstring would help.

## Checked and found correct

**Definitions**
- `cubicEstimate` matches (4.2.38), (4.2.40) and (4.2.41): `ψ_1`, the recursion, and the increments `a_k = W(k+1) - W k`.
- `cubicEstimateArgmin` is the book's closed form `x₀ - √(2/(C‖s_k‖)) s_k`. The case `s_k = 0` gives `x₀`.
- `y_eq` is `y_k = k/(k+3) x_k + 3/(k+3) v_k` for `cubicWeight`.
- `cubicWeight` and its increments match (4.2.44).
- The steps use `M₀ = L` first and `M = 2L` afterwards, as in (4.2.46).

**Statements**
- `8(L+M)a³ ≤ 9 C W²` is (4.2.43) squared. I re-derived it from the minimization over `x`.
- `M ≥ 2L` is what the monotonicity argument behind (4.2.31) needs.
- `(L + M₀ + C)/6` gives `14 L/6`.
- The general rate, the comparison with every `z`, and existence in finite dimension are sound.
- The non-vacuity examples exercise the rate and both restart theorems on a function with a genuinely non-constant Hessian. The numerical conditions `84 e ≤ 336` and `224 ≤ 240` hold.

**The finding on Theorem 4.2.3**
- The quotient is `√2 (k+3)/(3√((k+1)(k+2)))`. It is `≥ 2/3` only for `k ≤ 2`, and its infimum is `√2/3`.
- Condition (4.2.43) with `C = 6L` fails at `k = 3`. It holds for all `k` iff `C ≥ 4(L+M)`.
- The discussion paper has the bound `√2/3`, `N = 12 L₃` in (4.7), and `14` in (4.9), Theorem 2.
- Lemma 4.2.7 (`24e`) and Theorem 4.2.4 (`64`, constant `8`) do depend on the `8`.
- The caveat that (4.2.47) itself is not refuted is correct and necessary.

**Citations**
- Every other number I compared agrees with the text: (4.2.15), (4.2.28), (4.2.29), (4.2.31), (4.2.32), (4.2.39), (4.2.42)–(4.2.45), (4.2.47), (4.2.54), (4.2.58), (4.2.59), (4.2.61), (4.2.64), (4.2.67), and Lemmas 4.2.3–4.2.5 and 4.2.7.
- `m³ ≥ 42 e L/σ` is in the proof of Lemma 8 of the paper.
- "Four times smaller" than (4.2.61) is right: `L/σ²` against `4L/σ²`.
- The constant `112` is right for `14`, as is the remark that `m(k+1) = 2^(-1/3) m(k)` does not give integers.

**Duplicates**
- A grep for `‖ ^ 3` and uniform-convexity names found nothing in the library that duplicates `norm_pow_three_add_le`. In Mathlib I only listed the files that use `UniformConvexOn` (one, `Convex/Strong.lean`).
- `gh search prs` for open Mathlib PRs on "cubic regularization" and "Newton method" returns nothing. "Uniformly convex" returns only #36559 and #28693, on uniformly convex spaces.

## Not checked
- The published Math. Program. version of the paper (only the discussion paper), and the bibliographic data at Crossref.
- Whether the bound with `8` holds for the method with `C = 6L`.
- A formal proof of the counterexample in finding 1, and whether the stage count (4.2.65) survives by another argument.
- A full build, `verify/Axioms.lean`, `Vacuity.lean`, `NonVacuity.lean`, `check_sources.sh` and the doc-gen links. I did not run any of them.
- Proof golfing beyond the items above. I read the proofs but did not try to shorten them.

I changed nothing in the repository; `git status` is clean.
