# Review of M19-B (commit 8e69b99) by an independent Claude agent

**No Lean statement I read is false or vacuous.** The two main convergence theorems are faithful to the preprint and non-vacuous, and both FINDINGS counterexamples are correct. The prose needs corrections, most importantly findings 1–3.

## Findings

**1. Overclaim: MFCQ is listed as a weaker hypothesis, but it is the paper's own (H3).**
- *Where:* `FINDINGS.md`, "Weaker hypotheses", entry "Global convergence of a filter method": "MFCQ is needed only at feasible cluster points".
- *What is wrong:* (H3) on p. 3 reads "All feasible accumulation points x̄ ∈ X of (xᵏ) satisfy the Mangasarian-Fromovitz (M-F) qualification condition". The Implementation notes of `TrustRegionFilter.lean` already label it (H3) correctly.
- *Fix:* delete the clause. The other items in the entry hold: `X` not convex, general complete inner product space, `B k` not symmetric, (H6) not used in Theorem 4.3, general margin. Add `θ ≥ 0` to the margin item.

**2. Overclaim and incomplete finding: "The loop terminates nevertheless" needs `p ≠ 0`.**
- *Where:*
  - `FINDINGS.md`, entry "Algorithm 3.2"
  - the "Termination of the inner loop" note in `TrustRegionFilter.lean`
  - the ROADMAP item and the README row ("the inner loop terminates")
- *What is wrong:* `IsProjectedGradientStep.exists_forall_acceptable` assumes `p ≠ 0`. Without that, the paper's claim "This shows that the algorithm always terminates" (p. 14) is false for its strict test `ared > η pred`:
  - Take `f = y₁²/2`, constraint `y₀ = 0`, `x = (4,0)`, `z = (1,0)`, `B = 0`, `α = 1/4`.
  - `z` is acceptable and `h z = 1 < 3`, `L(z) = {y₀ = 1}`, and `d_c(z) = 0`.
  - Every step `(0,t)` has `pred = 0` and `ared = -t²/2`, so none is ever accepted.
  - The stopping test does not catch this, because p. 4 calls only feasible points stationary. If "stationary" is read as `d_c = 0`, the algorithm stops "with success" at an infeasible point.
- *Fix:*
  - State `p ≠ 0` in all four places.
  - Extend the FINDINGS entry by this second gap. The project rules require a Lean counterexample for it.
  - Say that the library's non-strict acceptance test admits `d = 0` in this case.
  - Add for fairness that Section 3 opens by assuming infinite sequences were generated, so the convergence theorems are not affected.
- *Classification:* "Gaps and slips in proofs" is right for the feasible-iterate gap. The new point makes the termination sentence itself false.

**3. Overclaim: `exists_mapClusterPt_mem` does not hold for topological spaces as stated.**
- *Where:* `FilterGlobalConvergence.lean`, Implementation notes: "for the first theorem a compact set of a topological space".
- *What is wrong:* `#check` shows `[PseudoMetricSpace P]`, inherited from the `variable` line before `exists_forall_isFIteration`.
- *Fix:* put `exists_forall_isFIteration` and `exists_mapClusterPt_mem` under `[TopologicalSpace P]`. Their proofs appear to use only neighbourhoods and ultrafilters in `P`; I did not compile this. Otherwise correct the sentence.

**4. Documentation: runs are infinite, and stopping is not mentioned.**
- *Where:* docstrings of `IsFilterRun` and `IsTrustRegionFilterRun`.
- *What is wrong:* the predicate drops GKV's "if zᵏ is stationary then stop with success". It also forces `f (x (k+1)) < f (x k)` whenever `h (x k) = 0`, which I checked in Lean. A run that reaches a feasible minimizer therefore cannot be continued and is not covered. This matches p. 5 ("we shall assume that the algorithm generates infinite sequences"), but no docstring says so.
- *Fix:* one sentence in each docstring and in the ROADMAP item.

**5. Overclaim: the corrected upper bound lacks its domain condition.**
- *Where:* `FINDINGS.md`, entry "Lemma 3.3".
- *What is wrong:* "The upper bound … holds for monotone norms" omits that `z` and `z + d` must lie in a convex set on which the constraint gradients are Lipschitz. The Lean theorem has this. The paper says "any d ∈ ℝⁿ", while (1.3) covers only points of `X`.
- *Fix:* add the condition. Also say that the claim for general monotone norms is not formalized; only `ℓ₁` is.

**6. Missing from the finding: Lemma 4.6 has the same defect.**
- *Where:* p. 19, `|h(z+d) - h(z)| = h(x) O(‖d‖) + O(‖d‖²)`.
- *What is wrong:* take `y ≥ 0` and `z = x = -ε`, `d = ε`. The left side is `ε`, the right side at most `2Kε²`.
- *Fix:* mention it in the Lemma 3.3 entry, marked as not formalized unless a Lean proof is added. Its use on p. 20 again needs only the upper bound.

**7. Fairness: the arbitrary-norm counterexample uses an infeasible problem.**
- *Where:* `not_exists_norm_violation_le_add_sq`, with the constraint `-1 ≥ 0`.
- *What is wrong:* the lemma does not assume feasibility, so the counterexample is valid, but a reader may dismiss it.
- *Fix (optional):* on `ℝ²` use `y₀ ≥ 0`, `y₁ ≥ 0`, `z = (-1,-1)`, `d = (t,0)`. The numbers are the same and the problem is feasible.

**8. Missing API: no theorem completes one iteration.**
- *Where:* `TrustRegionFilter.lean`.
- *What is wrong:* `exists_generalizedCauchyDecrease_le` and `exists_forall_acceptable` are separate. Nothing states that, from an acceptable `z k` with `p k ≠ 0`, there are `j k` and trial steps satisfying the optimality-phase fields of the run.
- *Fix:* add this one-step existence theorem. It would back the README claim directly and is most of what conditional existence of runs needs.

**9. Non-vacuity coverage is thin.**
- *Where:* `verify/NonVacuity.lean`.
- *What is wrong:* the run has one linear equality constraint. The inequality branch of `linearizedSet`, and MFCQ with an active inequality, are never exercised in a run.
- *Fix (optional):* add an inequality constraint, active at the limit, to the example.

**10. Documentation: removing dominated entries.**
- *Where:* `FilterGlobalConvergence.lean`, "Elimination of dominated pairs".
- *What is wrong:* the note covers only the forbidden region, but (H4) and (H6) also depend on `filterSlack`. The slack is unchanged too, since a dominating pair has smaller `f` and `h`.
- *Fix:* say so, or add the short lemma.

**11. Simplifications and formatting.**
- `IsTrustRegionFilterRun` inherits `optimality_le`, which follows from `accepted` and `step_decrease` when `η, ξ, β ≥ 0`. This is redundant but harmless.
- `exists_lipschitzOnWith_of_isCompact_of_hasGradientAt` is general and belongs in a more basic file.
- One line of the "Weaker hypotheses" entry in `FINDINGS.md` has about 230 characters.

## The two FINDINGS entries

- **Lemma 3.3: fair and correctly classified as false as stated.**
  - The paper defines `O(·)` for nonnegative functions (p. 4), so the absolute value is meant literally. (1.2) allows "an arbitrary norm", and I found no assumption in the text that rescues the lemma.
  - Its proof derives only the one-sided (3.9) and then writes an equality.
  - Recomputed by hand: `h` goes from `1` to `1 - t` in the first counterexample, and `N` from `1` to `1 + t` in the second.
  - (3.14) uses only the upper bound, as the entry says.
- **Termination at feasible iterates: correct.** With `h(xᵏ) = 0` the temporary entry is the pair of `zᵏ` itself, so `zᵏ ∈ F̄ₖ`. This also contradicts the input condition of Algorithm 3.2. The entry is incomplete, see finding 2.

## Definitions and hypotheses

- Filter, envelopes, shifted pairs, slack (2.1), `L(z)` (1.4), projected gradient (1.5) and decrease (3.8) match the sources, with the sign convention `c ≥ 0`.
- Using `β` for `‖Bₖ‖` and non-strict acceptance both enlarge the class of runs, as documented.
- The norm is less general: GKV allow any trust-region norm. The docstring says which norm is used.
- The success of the feasibility phase and (H5) are hypotheses, and the docstrings say so.
- I found no duplicates in the library by grep. I see nothing that M19-C needs from these files.

## What I checked

- **Read in full:** the three new Lean files and the changes to the other files, except the middle of the new `NonVacuity.lean` section.
- **GKV preprint:** pages 1–22 as rendered images. I did not read pages 23–24, the end of the appendix.
- **Nocedal–Wright:** Definition 15.2, (15.33), Algorithm 15.1 and Example 15.4 match their citations.
- **Bibliography:** title, authors, volume, issue, pages and year agree with Crossref.
- **Lean:** signatures of three main theorems, and axioms of the second main theorem and the norm counterexample (standard ones only).

## What I did not check

- **Published SIAM version:** OpenAlex lists no open copy and a web search found none, so its wording of Lemma 3.3 and of the termination argument was not compared.
- **Errata:** two brief searches found none. I did not read later papers.
- **Mathlib and optlib:** I did not repeat the searches for filter methods.
- **Builds:** I did not rerun the full build or the verification scripts.

I changed nothing in the repository.

Sources: [Optimization Online entry](https://optimization-online.org/?p=9168), [Crossref record](https://api.crossref.org/works/10.1137/S1052623401399320), [OpenAlex record](https://api.openalex.org/works/doi:10.1137/S1052623401399320)
