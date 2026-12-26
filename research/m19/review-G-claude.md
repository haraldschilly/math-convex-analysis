# Review of 5bd6903 (M19-G: derivative-free methods) by an independent Claude agent

**Verdict: no Lean statement is false or vacuous.** Exercise 9.13 is false as printed, and its FINDINGS entry is right and fairly classified. The pattern search counterexample is correct. The one substantive issue is finding 1: the corrected forward-difference bound is proved under a hypothesis that Exercise 9.13 does not give.

I tested the fixes in findings 1, 2 and 9 in a scratch file. It compiles with no `sorry` and only the standard axioms.

## Findings

1. **`ImplicitFiltering.lean`, `abs_inner_forwardDiffGradient_sub_le`; FINDINGS.md, Exercise 9.13. Severity: missing generality / overclaim.**
   - **Problem:** The theorem assumes `g` is `L`-Lipschitz on the closed ball of radius `ε` around `x`. The exercise assumes this only near the box `{z ≥ x, ‖z - x‖∞ ≤ ε}`, which does not contain points such as `x - ε eᵢ`. So "With the factor `2` the bound holds" is not what Lean proves under the exercise's hypotheses.
   - **Fix (tested):** Replace the ball by `segment ℝ x (x + ε • b i)` in `hg` and `hL`. In the proof, use `convex_segment`, `left_mem_segment` and `right_mem_segment`; the rest is unchanged. This also matches how the central-difference theorem is stated.
   - **Optional:** Give `norm_forwardDiffGradient_sub_le` the same segment hypothesis for each `i`.

2. **`ConjugateDirectionSearch.lean`, `map_eq_of_forall_ne_zero`. Severity: missing API.**
   - **Problem:** The second half of Exercise 9.5 (nonzero step lengths) is left out, but it is short. The current hypothesis concerns computed directions, which is harder to check.
   - **Fix (tested):** If `P 0` is linearly independent and `z k 1 ≠ z k 0` for all `k < n - 1`, then every `P k` with `k ≤ n - 1` is linearly independent, so `A (x (n - 1)) = b`. Only the first step of each inner iteration has to be nonzero, and `n - 1` outer iterations suffice. This is weaker than the exercise's hypothesis and gives a better count.
   - **Follow-up:** Update the implementation notes and the "Left out" list in ROADMAP.

3. **`ConjugateDirectionSearch.lean`, implementation notes. Severity: documentation.**
   - **Problem:** "If a direction is `0`, the method can stop at a point that is not a solution" is true but has no example.
   - **Example (exact arithmetic):** Take `n = 3`, `A = [[2,1,0],[1,2,0],[0,0,1]]`, `b = 0`, coordinate directions and first minimizer `(1, -2, 0)`. The first step is `0`, the directions become dependent, and the run stays at `(1, -1/2, 0)`, where `A x = (3/2, 0, 0)`.
   - **Fix:** Mention it in the docstring or formalize it. It also shows that the hypothesis in finding 2 is needed.

4. **`ImplicitFiltering.lean`, `abs_inner_centralDiffGradient_sub_le` and the statements based on it. Severity: documentation / generality.**
   - **Problem:** The docstring says "a sharper form of Lemma 9.1". The constant is sharper, but `h` must be twice differentiable everywhere, while NW need this only near the box. The module notes and ROADMAP say so; the theorem docstring and README do not.
   - **Fix:** Add "for `h` twice differentiable everywhere" there, or prove a segment version of the Taylor bound in `CubicNewton.lean`.

5. **`PatternSearch.lean`, `IsPatternSearchRun`. Severity: citation.**
   - **Problem:** The book prints `for k = 1, 2, …` although the data are `x₀, γ₀`. The authors' errata (item 30, p. 232) correct this to `k = 0, 1, 2, …`, which is the indexing used here.
   - **Fix:** Add one sentence to the docstring.

6. **`PatternSearch.lean`, `exists_isPatternSearchRun_quarter_le_norm`; ROADMAP. Severity: documentation.**
   - **Problem:** ROADMAP says "Algorithm 9.2 as printed has neither bound, and then the conclusion fails". With a tolerance `γtol > 0`, the printed algorithm stops on this run, because the odd step sizes tend to `0`.
   - **Fix:** Write "for the infinite run, without the stopping test". You could add that a stop can then follow a failed poll with step size `1`, so a small final `γ` does not certify a small gradient.

7. **ROADMAP, M19-G. Severity: process.**
   - **Problem:** It says optlib and ReasBook were not searched, but `AGENTS.md` asks for that before starting a topic.
   - **Fix:** I searched code and file names in both for these topics and found nothing. Record that, with the caveat that GitHub code search may be incomplete.

8. **`ImplicitFiltering.lean`, `exists_noise_inner_forwardDiffGradient_eq`. Severity: API / readability.**
   - **Problem:** The statement contains `0 + φ z` and `- 0`, and the reader must supply the contradiction with the printed bound.
   - **Fix:** Add a corollary for nonempty `ι` that states the negation directly: `h = 0`, `L = 0`, `η = 1`, and the error exceeds `L ε + η / ε`.

9. **`ConjugateDirectionSearch.lean`, `inner_residual_eq_zero_of_forall_le`. Severity: simplification.**
   - **Fix (tested):** Replace the hand-made choice of `t` by Mathlib's `discrim_le_zero`, applied to `0 ≤ q (t * t) + r t + 0`. This removes about ten lines.

10. **`SimplexGradient.lean`, `abs_sub_sub_inner_le_of_lipschitz`. Severity: duplication.**
    - It belongs next to `Convex.descent_lemma`, as ROADMAP already notes. I found no other duplication in the parts of the library I searched.

## The two points you asked about most

**Exercise 9.13**
- I read the rendered page. The redefined `η` is the supremum of `|φ|` over a box that contains both `x` and every `x + ε eᵢ`.
- With `h = 0`, `L_h = 0`, `φ(x) = -1` and `φ = 1` elsewhere, the error is `2/ε` and the printed bound is `1/ε`.
- Nothing rescues the bound:
  - A small positive `L_h < 1/ε²` still fails.
  - A continuous noise with the same values at these points also fails.
  - Noise that differs at each evaluation does not help.
  - The bound would hold with extra assumptions, such as noise of one sign or `φ(x) = 0`, but the book makes none.
- I found no other use of the bound in the book. Lemma 9.1 is correct, and (8.5) has the factor `2`.
- The authors' errata (last updated May 27, 2008) and Carreira-Perpiñán's list do not mention it, as the entry says.

**Pattern search counterexample**
- It is a run of the printed algorithm without the stopping test. `ρ(t) = t²/2` is strictly increasing with `ρ(t)/t → 0`, the contraction factors are at most `1/8`, and the expansion factors are at least `1`.
- The polls at step `1` fail because `x ≤ 1`, and the short steps succeed because `x > t`.
- NW claim no theorem. On p. 231 they say only that convergence can be proved "for certain methods of this type", so ROADMAP is right to treat this as a remark.

## Checked

- **Against rendered pages:** (9.2)–(9.5), Lemma 9.1, Algorithm 9.2, (9.20)–(9.24), Algorithm 9.3, Algorithm 9.6, Theorem 9.2 and Exercise 9.13.
- **Against extracted text only:** (9.11)–(9.13), (9.25), (9.26), (8.5), Exercises 9.5 and 9.8–9.10, and the chapter notes.
- **Constants recomputed:**
  - `1/√n` for the coordinate directions
  - the gradient bound after an unsuccessful poll
  - `√n/2 · (Δ‖S⁻¹‖) · LΔ` and `√n L|h|/2`
  - `Lε²/6 + η/ε` and `Lε/2 + 2η/ε`
  - `n²` line searches
- **Run predicates:** Free choices, updates and index shifts match Algorithms 9.2 and 9.3, and NW's `x_n` is `x (n - 1)`.
- **Survey citations:** The definitions, lemmas, propositions and theorems cited from arXiv:2403.05322v2 match, and both of its step factors are constants.
- **Mathlib PRs:** I repeated the open-PR search for the main topics and found only #44900.
- **Copyright:** The overlap script, run against the NW text, showed only titles for the new Lean files. I saw no close paraphrase.

## Not checked

- Kolda–Lewis–Torczon 2003, since I had no copy I could use. If its sufficient-decrease theorem allows unbounded expansion factors, compare it with the counterexample.
- Powell 1964, and the bibliographic data at Crossref.
- The full build and the axiom, vacuity and non-vacuity checks, which I took as passing. I read the new `NonVacuity.lean` examples but did not run them.

I changed nothing in the repository. While my scratch file compiled, another project's Lean build was also running.
