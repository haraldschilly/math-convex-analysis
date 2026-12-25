# Review of M19-E (commit 0a96c60) by an independent Claude agent

**Verdict: no Lean statement in the commit is false or vacuous.** The slow worst case is correct, and the text says everywhere that matters that it holds for one choice of minimizers. The slips listed in `FINDINGS.md` are real and correctly classed as slips, but that entry needs four wording fixes (finding 1). The other findings concern redundant hypotheses, API and wording. I changed nothing in the repository.

## Findings

**1. `FINDINGS.md`, "Gaps and slips", Nesterov Theorem 3.3.1 / Example 3.3.1 (documentation, small overclaim)**
- **Count:** the entry says "two slips" but lists three: the index `k(j) + 1`, the sum `N = Σ n(j)`, and `f (0, x) = 1/4` on the ball. Write "three slips".
- **"Without the added `1`":** this reads as an improvement of the theorem, but it is not one. The book numbers iterations from `k = 0`, so stopping at an index `k ≤ ⌊B⌋` means at most `⌊B⌋ + 1` iterations, which is exactly the printed `N`. Say that the printed count is right and only the equality `N = Σ n(j)` in the proof is off by one, harmlessly.
- **"The method stops at the third test point":** method (3.3.2) has no stopping rule. Write "reaches the minimizer with the third test point", as the docstring does.
- **"As the book says":** the book says the next point can be chosen arbitrarily, but then states the conclusion as a lower bound "for the Kelley's method" without that qualification. Suggested wording: "as the construction in the book shows; the concluding sentences do not repeat it".

**2. `LevelMethod.lean`, all bounds with `D` (unnecessary hypothesis)**
- `hQ : IsBounded Q` follows from `hD : ∀ y ∈ Q, ∀ z ∈ Q, ‖y - z‖ ≤ D`. I checked this in Lean; it is one line with `Metric.isBounded_iff`.
- It is redundant in `mul_sq_le_of_isMinOn`, `mul_sq_le_of_lt`, `add_one_mul_sq_gap_le`, `gap_le_of_lt`, `exists_gap_le`, `recordValue_sub_le_of_lt` and `gap_le_two_mul_div_sqrt`.
- Fix: drop `hQ` there and derive it inside the proofs.

**3. `LevelMethod.lean`, `IsLevelRun.mul_gap_le` (hypothesis stronger than in the source)**
- The book's Lemma 3.3.2 has no boundedness hypothesis; boundedness enters only with Lemma 3.3.3. The Lean lemma assumes `IsBounded Q`.
- `BddBelow (model f x g k '' Q)` is enough. I proved that version in Lean with the same proof.
- Fix: use this hypothesis in `mul_gap_le`, `succ_mem_levelSet` and `gap_nonneg`. Bounded `Q` then follows through `bddBelow_model_image`.

**4. `CuttingPlaneModel.lean`, `recordValue` (duplication)**
- It is the same definition as `BranchAndBound.incumbent` (`BranchAndBound.lean:409`), which already has `incumbent_le`, attainment, antitonicity and `incumbent_succ`. `ProjectedSubgradient.lean` writes the same `inf'` out by hand.
- Fix: move one definition with its lemmas to a small shared file. It should not sit in the `CuttingPlaneModel` namespace, because package F needs a best value too. At the least, record this in `ROADMAP.md` for docking; only the duplicated sequence construction is listed there now.

**5. `CuttingPlaneModel.lean`, `exists_isKelleyRun` (missing generality)**
- `exists_isMinOn_model` (bounded closed convex `Q` in a Hilbert space) is proved but never used in a proof. Runs therefore exist in Lean only for compact `Q`, although the infinite-dimensional failure is one of the main results.
- Fix: add the Hilbert space version of `exists_isKelleyRun`. The existing proof works with `exists_isMinOn_model` in place of the compact lemma; I checked it in Lean.

**6. `minValue`, `gap`, `levelSet`, `IsLevelRun` (junk values, documentation)**
- If the model is unbounded below on `Q`, `sInf` is `0`. `gap` and `level` are then meaningless, and `IsLevelRun` can still hold.
- If the level set is empty, its indicator is `⊤` everywhere, so `isProxAt` says nothing.
- No theorem is affected, since each one assumes boundedness or `BddBelow` where it matters. `IsKelleyRun` is safe because its minimizers exist.
- Fix: one sentence each in the docstrings of `minValue` and `IsLevelRun`, saying that the predicate describes the method only when the model is bounded below on `Q` and `0 < α`.

**7. `KelleyLowerBound.lean`, implementation note on surfaces and volumes (documentation)**
- The note suggests that volumes give more than the book's argument. The book's boxed estimate compares a cap with the half sphere `v(0)`, so it gives `2 (2/√3)^(n-1)` caps. That is larger than `(2/√3)^n` by the factor `√3`.
- Your result does improve the printed bound, and "implies the printed ones" is correct.
- Fix: add that the book's estimate, used in full, would give the larger number.

**8. `NonsmoothLowerBound.exists_forall_isLevelRun`, the constant 24 (documentation)**
- The statement is correct. The ratio of the two bounds is `8 + 16/√(k+1)`, so 24 is reached only at `k = 0` and the ratio tends to 8.
- Fix: mention this in the docstring, or state the sharper factor.
- The quantifiers are right: `f` and `G` are fixed before `α` and the run, and they depend on `k`, `M`, `R` and `x0`. The docstring should say that they depend on `k`.

**9. `LevelMethod.lean`, module introduction (wording)**
- "As long as the number of iterations is less than the dimension" should be "as long as the number of test points is at most the dimension". The theorem uses `k + 1` orthonormal vectors for `k + 1` test points.
- Name `NonsmoothLowerBound.exists_forall_le_sub_of_orthonormal` as the source of the claim about all span methods. This file proves it only for the level method.

**10. `FINDINGS.md`, "Weaker hypotheses", Theorem 3.3.1 (accurate, could say more)**
- The claim is true. The book assumes a Lipschitz convex `f`, a closed convex `Q` and the maximum of all subgradient norms on `Q`.
- Fix: add that subgradients of `f + ι_Q` suffice, so `f` is needed only on `Q`.

**11. `levelConstant_le` / `levelConstant_eq` (simplification)**
- The maximum `1/4` is also attained at `α = 1 + √2/2`. The module text should say "on `(0, 1)`, at `α = 1/(2 + √2)`".

**12. `linearizationCut_le_of_mem` (duplication, minor)**
- `linearizationCut_le` in `OuterApproximation.lean` is its case `Q = univ`. Derive one from the other during docking.

## Checked against the source

I read pages 226–233 as rendered images and page 225 as extracted text.

- **Definitions and index shifts:** Definition 3.3.1, methods (3.3.2) and (3.3.3), Lemmas 3.3.1–3.3.3 and Theorem 3.3.1 agree with the Lean statements. `x (k + 1)` uses the model of the first `k + 1` test points, as in the book.
- **Slips in the book:**
  - `δ_(k(j)+1)` contradicts both `p(j+1) = k(j) - 1` and the monotonicity of the gaps.
  - The group sizes add up to `N + 1`.
  - `f (0, x) = 1/4` holds only on the sphere of radius `1/2`.
- **Slow run, by hand:** the first model has the unique minimizer `(-1, 0)`. Later models have minimum `0`. The cuts hold within a stage and between stages.
- **Slow run, numerically** (`n = 1, 2, 3, 4, 6`, four stages, greedy random unit vectors):
  - The model value at the next point was 0 and no cut exceeded `f`, up to rounding.
  - The record values were `(1/4)^⌊(k-2)/N⌋`, and the final lower bound held.
- **Packing number:** the inclusion in the ball of radius `√3/2` reduces to `‖x‖² - ‖x‖/2 ≤ 1/2`, which holds for `‖x‖ ≤ 1`. The greedy sets had 2, 4, 9, 14 and 27 vectors, against the required 2, 2, 2, 2 and 3.
- **Axioms:** `exists_isKelleyRun_rpow_le` and `exists_forall_isLevelRun` use only the three standard ones.
- **Citations:**
  - Crossref confirms the Lemaréchal–Nemirovskii–Nesterov entry, including pages 111–147; the book prints 111–148.
  - Title, series, publisher and year of the Nemirovskii–Yudin entry match [a library catalogue](https://find.library.upenn.edu/catalog/992960743503681) and the book's bibliography. You could add the translator, E. R. Dawson.
  - The book's bibliographical comments attribute the example to that work, as the docstring says.
- **Copyright:** the overlap script, run against this book with a threshold of 7 words, found only a title and one common technical phrase in the new files. I noticed no close paraphrase.
- **Errata:** one web search found none for this section.

## Not checked

- The original texts of Kelley, Lemaréchal–Nemirovskii–Nesterov and Nemirovskii–Yudin.
- The Mathlib search, including open pull requests, which I did not repeat.
- The full build and the vacuity and non-vacuity runs, as instructed. I did read the new non-vacuity examples: they apply the main theorems to concrete data.
- Section 3.3.4 of the book, which is outside this package.

**API for package F:** apart from `recordValue` (finding 4), nothing here gets in the way. Bounding `‖g i‖` only up to the horizon matches what the brief for F asks for.
