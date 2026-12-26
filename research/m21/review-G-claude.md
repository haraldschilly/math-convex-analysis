# Review of M21-G

The package is correct. I found no false or vacuous statement, and Theorem 15.4 is right as printed. The findings concern a stronger bound left unstated, wrong or incomplete prose, missing small lemmas and some duplicate code.

1. **The value bound needs neither `γ` nor a multiplier, and the package does not say so.**
   - Place: `IsProxADMMRun.average_le_and_le_and_mul_norm_le`, its corollaries, and the FINDINGS entry.
   - Evidence: `average_add_mul_norm_le` with `γ = 0` gives, for every feasible `(u, v)`, `f x̄ + g z̄ ≤ f u + g v + (‖u - x 0‖²_P + ‖v - z 0‖²_C + ‖y 0‖² / ρ) / (2 (N + 1))`. I compiled this as a one-line proof. The headline theorem and (15.13) have `(γ + ‖y 0‖)²` with `γ ≥ 2 ‖ys‖` instead.
   - The residual bound is also not the best the proof gives. For every `γ ≥ 0`, `(γ - ‖ys‖) ‖A x̄ + B z̄ - c‖ ≤ δ` (also compiled). It implies `γ ‖·‖ ≤ 2 δ` for `γ ≥ 2 ‖ys‖`, and it is useful from `γ > ‖ys‖` on. Gao–Zhang quote this form after their Theorem 2.2.
   - Proposal: add both as named corollaries. In FINDINGS, say that the constant in (15.13) can be taken with `γ = 0`. Only the residual and the lower bound for the value need the multiplier.

2. **A docstring names a theorem that does not exist.**
   - Place: `ADMMErgodic.lean:604`, docstring of `exists_isProxADMMRun`.
   - Evidence: it points to `ConvexAnalysis.ConvexFun.exists_isMinOn_add_norm_sq_add_inner`. The theorem is `ConvexFun.existsUnique_isMinOn_add_norm_sq_add_inner`. `verify/check_sources.sh` does not notice.
   - Proposal: correct the name.

3. **The same docstring misstates Beck's assumption (D).**
   - Evidence: it calls the hypotheses "the assumption (D) … (after completing the square)". Beck asks for a minimizer for every linear term `⟨a, x⟩`. The Lean hypothesis only has linear terms from the ranges of `A†` and `P`, so it is weaker. For `A = 0`, `P = 0` it asks only that `f` has a minimizer, while (D) asks this of `f + ⟨a, ·⟩` for all `a`.
   - Proposal: "implied by the assumption (D) of …".

4. **The list of slips in Chapter 15 is incomplete, and one section number is wrong.**
   - Place: ROADMAP, item G.
   - Missed, p. 433 (checked on the page): the second formulation sets `h₂(z, w) = f₁(z) + f₂(w)`. It must be `f₂(z) + f₁(w)`, as in the problem above it and in Algorithm 2 below it.
   - Missed, p. 436: `y₂⁰ = 0` is said to give `wᵏ = xᵏ` for all `k`. At `k = 0` this needs `w⁰ = x⁰`, which the reduced algorithm uses in its first step.
   - "The remaining examples of Beck's Section 15.3" should be Section 15.4. Section 15.3 is the convergence analysis.
   - The three slips already listed are right. None of the five affects a theorem.

5. **The description of Gao–Zhang omits their main hypothesis.**
   - Place: "Other work" in `ADMMErgodic.lean`.
   - Evidence: in the preprint, Theorem 2.2 assumes that `h₂` is strongly convex, and that the second proximal matrix dominates `(L + L²/σ) I`. Without this, a reader takes the theorem for a plain generalization of Beck's.
   - Proposal: add "for a strongly convex second function and a sufficiently large second proximal term".

6. **The description of ReasBook omits its strong duality theorem.**
   - Evidence: its file `Theorem_15_1` on branch `v4.30.0` proves Beck's Theorem 15.3, both the equality of the values and the existence of a dual solution. The docstring and ROADMAP mention only the two rates and the recursions. The rest is accurate: upper value bound and residual bound, finite dimension, a bundled class of assumptions.
   - Proposal: add it to both places.

7. **No declaration states Theorem 15.3 itself.**
   - Evidence: `exists_kkt_of_intrinsicInterior` gives a Kuhn–Tucker point. The equality of the values and the dual solution come only by combining it with `isMaxOn_admmDual_of_kkt`. The index of cited results lists it under Theorem 15.3 without a tag, as if it were the statement.
   - Proposal: a short corollary `∃ ys, IsMaxOn (admmDual f g A B c) univ ys ∧ admmDual f g A B c ys = f xs + g zs`, which then carries the citation.

8. **Usability: all three tasks work, but each needs glue that the library should have.**
   - (a) **Lasso with plain ADMM.** With the `x`-step as the normal equation `T†(T x₊ - b) + y k + ρ (x₊ - z k) = 0`, I proved `F x̄ - F u ≤ (ρ ‖u - z 0‖² + (τ √n + ‖y 0‖)² / ρ) / (2 (N + 1))`. The Lipschitz bound for `τ ‖·‖₁` had to be proved again, because `mul_sum_abs_sub_le` is private. This is the standard form of ADMM for the lasso and would be a good third example.
   - (b) **Basis pursuit with the linearized method.** With `z = b` eliminated, I proved `|‖x̄‖₁ - ‖xs‖₁| ≤ δ` and `γ ‖T x̄ - b‖ ≤ 2 δ`, where `δ = (α ‖xs - x 0‖² - ρ ‖T (xs - x 0)‖² + (γ + ‖y 0‖)² / ρ) / (2 (N + 1))`. The multiplier comes from `exists_kkt_of_intrinsicInterior`. Missing: that every vector is a subgradient of `ι_{b}` at `b`, and a form of the rate for `min f x` subject to `A x = b` without `z`.
   - (c) **Consensus of three functions.** With `A x = (x, x, x)`, `B = -id` and `α = 3 ρ`, the operator `P` is `0`. The averaging step and the three proximal steps are then a run of plain ADMM, and the rate follows. `SeparableSum.lean` had what was needed.
   - Common gap: for `B = -id` and `Q = 0`, the `z`-step is a proximal step. Both examples of the package derive this through `linearizedProx_neg_id`, and so did I. Proposal: a public lemma `IsMinOn (g + (ρ / 2) ‖-· + w‖²) univ p ↔ IsProxAt (ρ⁻¹ g) p w`. It has a five-line proof from `isMinOn_add_linearizedProx_iff_isProxAt`.

9. **Duplicate code.**
   - The last 45 or so lines of `exists_kkt_of_zero_mem_strongRelativeInterior` split a joint subgradient inequality into one for `f` and one for `g`. The private `hasSubgradientAt_of_le_lagrangian` in `ADMMStep.lean` does the same. Proposal: move that lemma to `ADMM.lean`, make it public and use it in both places.
   - `hasSubgradientAt_and_hasSubgradientAt_of_le_admmDual` is more direct than `hasSubgradientAt_and_hasSubgradientAt_of_mem_subdifferential_admmDualTerm` in `ADMM.lean`, and has nearly the same proof. Proposal: move it there and try to derive the older one from it.

10. **The explicit method for `‖T x - b‖² / 2 + τ ‖D x‖₁` is a known one.**
    - Place: `ADMMErgodicExamples.lean`, implementation notes.
    - Evidence: for `k ≥ 1`, `y k + ρ (D x k - z k) = 2 y k - y (k - 1)`, and by Moreau's identity `y (k + 1) = prox_{ρ g*} (y k + ρ D x (k + 1))`. This is a primal–dual method of Condat–Vũ type with an extrapolated dual variable. From memory, their step condition has half of `‖T‖²` where the package needs all of it. I did not check that against the paper.
    - Proposal: name the connection. `Condat2013` and `Vu2013` are already in the bibliography.

11. **Smaller points of prose.**
    - The notes of `ADMMErgodicExamples.lean` say that Beck's Example 15.5 has "linearized forms". It has one, Algorithm 3. Beck also splits the other way round, with the `ℓ¹` norm in the first block and the quadratic in the second. "Treats `D = id`" should say so.
    - "The proof here follows [Beck], with the comparison point kept arbitrary until the end" reads as a difference. Beck keeps it arbitrary up to (15.22), and He–Yuan do so throughout.

## Checked and found correct

- **Theorem 15.4.** I recomputed (15.17)–(15.22), the maximum over the ball of radius `γ`, and both constants. The averages are over the iterates `1, …, n + 1`. Any dual solution may be used, because strong duality makes it a multiplier; the version under Beck's assumptions proves this step. Beck's `γ > 0` is needed only for the quotient in (15.14).
- **The run predicate** agrees with the printed AD-PMM, including the order of the steps and the factor `1/2` of the proximal terms. `P = Q = 0` gives ADMM, and the steps of the linearized method agree with p. 427.
- **`step_le`**: the three extra terms are the ones Beck drops. Symmetry of `P` and `Q` is enough there.
- **The recursions of Examples 15.5–15.8**, apart from the slips in finding 4.
- **The examples of the package**: the constants, the Lipschitz constants `τ √κ` and `τ √(m n)`, and the condition `α ≥ ‖T‖² + ρ ‖D‖²`.
- **He–Yuan, Theorem 4.1** (fourth version of the preprint): one proximal term, a variational inequality, an arbitrary comparison point. The FINDINGS disclaimer of novelty is fair.
- **Bibliography**: titles, volumes, issues, pages and authors of He–Yuan and Gao–Zhang, and the title, volume, issue and pages of Candès et al., agree with Crossref.
- **Existing files**: the statement of `ConvexFun.hasSubgradientAt_of_isMinOn_add_norm_sq` is unchanged and now follows from a more general lemma. `proxADMMDist_succ_add_le` does not duplicate the Lyapunov inequality of `ADMMStep.lean`, which has other terms and another index.
- **Citations**: the index script reads every citation in declaration docstrings of the two files.
- **Sources**: `verify/check_sources.sh` passes. Six main results use only the three standard axioms.
- **Overlap of the two new files with the reference texts**: only the titles of two cited papers.
- **Other libraries**: optlib's ADMM folder has no file on a rate. A search of open Mathlib pull requests for ADMM found nothing.

## Not checked

- The full build, `verify/Axioms.lean`, `verify/Vacuity.lean`, `verify/NonVacuity.lean` and the website build. I read the new examples in `NonVacuity.lean` but did not run them.
- The published versions of He–Yuan and Gao–Zhang; I read only the preprints.
- The proofs in ReasBook beyond the statements of its two theorems; I did not build it.
- Beck's Theorem A.1, on which the book's Theorem 15.3 rests. The Lean proof does not use it.
- Whether the principal component pursuit paper states the problem in the form used here.
