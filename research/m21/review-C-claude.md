# Review of M21-C

I reviewed commit e7311d5. I found no false theorem and no vacuous statement. The findings are about hypotheses that are narrower or stronger than the docstrings say, missing API, and wrong claims in the prose. "Compiled" below means that I checked the proposal in a scratch file against the built library.

## Findings

**1. Beck's Assumption 8.38 is claimed to be covered, but the lemma needs subgradients on the whole space (medium).**
- **Place:** `IncrementalSubgradient.lean`, "The two bounds", and the docstrings of `sub_le_mul_norm_sub_of_norm_le` and `exists_isIncrementalSubgradientRun`.
- **Evidence:** Beck's `f_i` are extended valued, with `C ⊆ int dom f` (Assumptions 8.7, 8.38). Here `f i : H → ℝ`, so such a function must be extended by some real values outside its domain.
  - `IsIncrementalSubgradientRun` handles this, since it uses `f i + ι_C`.
  - `sub_le_mul_norm_sub_of_norm_le` and the existence theorem ask for a subgradient of the real function on all of `H`. That can fail: `|w| - 1` on `[-2, 2]`, extended by `0`, has no global subgradient at `1.5` (compiled).
- **Proposal:** State the slope lemma for a subgradient of `f + ι_C` and `w ∈ C`. The proof is one line from `sub_le_inner_of_hasSubgradientAt_coe_add_convexIndicator` (compiled). State existence for nonempty subdifferentials of `f i + ι_C` as well, or say in both docstrings that the `f i` are real valued with subgradients on the whole space.

**2. The slope hypothesis `hf` is stronger than needed, and it is not condition (3.4) of Bertsekas (medium).**
- **Place:** section `Bounds` and the implementation notes of `IncrementalSubgradient.lean`.
- **Evidence:** `hf` quantifies over all components and all `w ∈ C`. The proof uses only `f (e k i) (x k) - f (e k i) (z k i.castSucc) ≤ L (e k i) * ‖x k - z k i.castSucc‖`. With this weaker hypothesis the whole file compiles after changing four lines. Bertsekas' (3.4) also concerns only the points visited in the cycle, so "The second condition is (3.4)" is wrong as written.
- **Proposal:** Use the weak hypothesis, which also covers bounded runs on an unbounded `C`. Keep the present form as a corollary or through `norm_le_of_lipschitzWith`. Otherwise write "a stronger form of (3.4)".

**3. The constant of Bertsekas' Proposition 3.1 is described wrongly (medium, prose).**
- **Place:** `IncrementalSubgradient.lean`, "Constants": "with a slightly larger constant".
- **Evidence:** The proposition has `α² β m² c²` with `β = 1/m + 4`, more than four times `m² c²`. In that setting `c` bounds both parts `f_i` and `h_i` of each component, so part of the factor comes from the more general problem.
- **Proposal:** "with the constant `(4 + 1/m) m² c²`, for components that are sums of two functions".

**4. The wrong paper is named as Beck's source of Lemma 8.39 (medium, prose).**
- **Place:** `IncrementalSubgradient.lean`, "Nedić and Bertsekas [NedicBertsekas2001], from whom [Beck] takes the lemma".
- **Evidence:** Beck's footnote cites his reference [89], *Convergence rate of incremental subgradient algorithms*, in *Stochastic Optimization: Algorithms and Applications*. The bib entry is a different paper by the same authors, *Incremental Subgradient Methods for Nondifferentiable Optimization* (SIAM J. Optim. 12).
- **Proposal:** Add the cited paper to `docs/references.bib` and name it as the source. Mention the SIAM paper separately, if at all.

**5. The step from the penalized bound to separate bounds is missing for general and constant steps (medium, usability).**
- **Place:** `LagrangeDual.lean`, `DualSubgradient.lean`.
- **Evidence:**
  - `sub_add_mul_infeasibility_le` and `..._of_const` stop at `f x̄ - p + ρ ‖(g x̄)₊‖ ≤ …`. A user with constant steps must redo the argument of `average_le`, including `x̄ ∈ X`. My version took about 12 lines (compiled).
  - `average_le` and `partialAverage_le_of_slater` each repeat this argument, and also the proofs of `0 ≤ L` and of positive weights. `sub_le_and_mul_infeasibility_le` is used by no other theorem of the library, only in `NonVacuity.lean`.
  - The lower bound on the value is available but not stated in the rate theorems. The same proof gives `|f x̄ - p| ≤ B`.
- **Proposal:** Add one lemma (compiled): from `0 ≤ μ i`, `‖μ‖ ≤ c`, `p ≤ f y + ∑ μ i g i y` and `f y - p + 2 c ‖(g y)₊‖ ≤ B`, conclude `|f y - p| ≤ B ∧ c ‖(g y)₊‖ ≤ B`. Use it in both rate theorems, state them two-sided, and add the Slater version for constant steps.

**6. `DESIGN.md` gives a wrong type (low).**
- **Evidence:** It says `dualFunction f g X : EuclideanSpace ℝ ι → EReal`. The definition takes `μ : ι → ℝ`, and elements of `EuclideanSpace` enter by coercion.
- **Proposal:** Write `(ι → ℝ) → EReal`, and mention that the subgradient statement is on `EuclideanSpace`.

**7. The FINDINGS entry on division by zero is right but blurs two cases (low).**
- **Evidence:** "There is then no bound on the violation: for `f = 0` every point minimizes `f`" is an argument about Theorem 3.60 with `ρ₁ = 0`. For Theorems 8.46 and 8.48 the printed bound has no meaning at `α = 0`, but the averages of the run do have a bound, as the entry itself says in its next sentence.
- **Proposal:** Separate them: "Theorem 3.60 with `ρ₁ = 0` gives no bound on the violation (example). In (8.79) and (8.87) only the formula fails; the averages still satisfy the bound with any `c > 0`."

**8. The FINDINGS entry on weaker hypotheses does not reach most results it names (low).**
- **Evidence:** The title parenthesis reads "Theorem 8.30, Lemma 8.39 to Corollary 8.49". The index parser stops at "to", so only 8.30 and 8.39 get a mark. I ran `finding_results` on the entry.
- **Proposal:** List the results: "Theorem 8.30, Lemma 8.39, Theorem 8.40, Lemma 8.45, Theorems 8.46 and 8.48, Corollary 8.49".

**9. Two claims about sources in the prose are wrong (low).**
- `ROADMAP.md` says "we found no Examples 8.50 and 8.51" in ReasBook. Beck has no Example 8.51; the network problem is the unnumbered Section 8.5.4. Write "Example 8.50 and Section 8.5.4". The brief `package-C.md` has the same slip.
- `IncrementalSubgradient.lean` says ReasBook has Lemma 8.39 and Theorem 8.40 "in Hilbert spaces". Its Lemma 8.39 is stated after `variable [FiniteDimensional ℝ E]`, so it is finite-dimensional. Theorem 8.40 has no such assumption.

**10. `IsDualSubgradientRun.isProxAt` duplicates a library result (low).**
- **Evidence:** `prox_convexIndicator_nonnegOrthant` in `Polar.lean` already gives the projection onto the orthant. With it and `Convex.isProxAt_prox_convexIndicator`, the proof is about four lines (compiled, with convexity and closedness of the orthant as hypotheses). The cost is an import of `Polar.lean`.
- **Proposal:** Use it, or note why the import is avoided.

**11. Two citations lack a relation tag (low).**
- `infeasibility_centerMass_le` cites Proposition 1 (a) without a tag, but it covers all nonnegative steps and any range of iterates. Write "more general than".
- `partialAverage_le_of_le` cites Corollary 8.49 without a tag, but needs fewer iterations. Write "sharper than".

**12. Small points (low).**
- `projectedSubgradient_bestValue_sub_le_of_bounded`: the two example steps satisfy the hypotheses only for `G > 0`, and the second only for `u n ≠ 0`. The docstring should say so.
- The full averages use `range N`, but the constant-step theorem uses `Finset.Ico 0 N`. Use `range N` in both.
- For linear programs over the simplex, users must prove convexity of `c ⬝ᵥ y` and of `(A *ᵥ y) i - b i` by hand. I needed this again in my own example. Two short lemmas next to `isDualSubgradientRun_simplexLP` would help.
- The coverage table drops Sections 8.4 and 8.5 from Beck's gaps but leaves "about 62%" unchanged. Update it or confirm it.

## Checked and found correct

- **Constants and index ranges**, recomputed against Beck:
  - Incremental and projected methods: Lemma 8.39 (`m² L²`, here `(∑ L i)²`), Theorem 8.40 (a) and (b), Theorem 8.30.
  - Dual method: Theorem 8.42, Corollary 8.43, Lemmas 8.44, 8.45 and 8.47 (the same bound `M`), Theorems 8.46 and 8.48, Corollary 8.49.
  - The claims "sharper" and "about half of the constant" hold. The iteration count is smaller than Beck's for every admissible `k`.
- **Lemma 8.27:** the printed page says "Let D ∈ ℝ", with `k ≥ 1` in (a) and `k ≥ 2` in (b). The counterexample uses exactly these formulas. The corrected (b) also held numerically for `k < 2000` and five values of `D`, including `-log 3`. All uses in the book have `D ≥ 0`, so the entry is fair.
- **Edge cases:** no constraints, no components, zero steps and `g (x k) = 0` are handled. `∃ k, 0 < t k` in `tendsto_bestValue` is necessary, since otherwise the quotient is `0 / 0 = 0`.
- **Usability (a):** for `∑ |w - a i|` over any `n > 0` points on `[-r, r]`, existence, both bounds and the rate compiled at the first attempt. No lemma was missing; `nonempty_subdifferential_of_continuous` gives the subgradients.
- **Usability (b):** a linear program with two variables and one constraint compiled with run, Slater point and partial-average bounds. Apart from finding 12, only the optimal value and the bound `L` need work.
- **`nlpDual`:** the definition and the statement of `convexFun_neg_nlpDual` are unchanged. Only the proof is new, and `nlpDual_eq_dualFunction` was added.
- **Sources:** Nedić–Ozdaglar Lemmas 1 and 3 and Proposition 1 match their citations. ReasBook (branch `v4.30.0`) assumes `D ≥ 0` in Lemma 8.27 and `α > 0` for the violation bounds, and has files for the other results listed. optlib's file list fits the description.
- **Checks run:** `verify/NonVacuity.lean` passes with warnings as errors. Five main theorems use only the standard axioms. The index tags are otherwise right, including "counterexample" for Lemma 8.27.
- **Copyright:** the overlap script (8 words or more) finds only a paper title and one technical phrase in the new Lean files. I saw no close paraphrase of Beck.

## Not checked

- The full build, the complete axiom check, the vacuity scan, con-leche and the website build.
- The printed SIAM version of Nedić–Ozdaglar (I used the 2007 report) and the text of either Nedić–Bertsekas paper.
- The proofs in ReasBook and optlib; I read statements and file names only.
- Mathlib pull requests beyond two searches ("subgradient method", "Lagrangian dual"), which found no open one.
- The Crossref data of the new bib entries.
- Later commits, including the Gemini review that was committed while I worked; I did not read it.
