# Review of M21-E

**Verdict.** I could not refute the main claim: Beck's Theorem 14.3 is false as printed, and both counterexamples satisfy every printed hypothesis. The corrected theorem and both rates are right. I found no error in a Lean statement. The findings concern the literature record (1–4), one constant (5) and usability (6–7).

## Findings

**1. FINDINGS.md is too cautious about Tseng (2001): Theorem 4.1 fails as stated, and not only in part (c).**
- *Reading of "continuous on X⁰".* The entry leaves open whether this means the restriction to the level set. The public version of the paper settles it.
  - Example 6.2 (Arimoto–Blahut) calls `f` continuous on each level set and applies Theorem 4.1 (c). That `f` contains the indicators of `∑ xᵢ = 1` and `∑ᵢ yᵢⱼ = 1`, so it is not continuous as a function on the whole space.
  - Example 6.4 applies part (b) with a ball constraint, on the same reading.
- *Same gap as in Beck.* The proof obtains (7) for every displacement `d` from continuity on `X⁰`. The competitors may have value `∞` along the sequence.
- *Parts (a) and (b).* `coneAltMin` contradicts these too.
  - It is convex, hence pseudoconvex in every pair of blocks.
  - Its only coordinate-wise minimum is `0`. Block 1 gives `s = v`, block 2 gives `v = s t / (1 + t)`, so `v = 0`, and then everything vanishes.
  - For convex `F`, nonnegative directional derivatives in each block mean coordinate-wise minimality. So `F` is regular in Tseng's sense at every point of `X⁰`.
  - The limit `((0, 1), (0, 0))` is not stationary: the direction `t ↦ -1` has derivative `-1`.
  - The points after the first block update, which (b) and (c) concern, have the same limit.
- *Proposal.* State that Theorem 4.1 (a)–(c) fails under the reading the paper itself uses, and that Examples 6.2 and 6.4 are unaffected because their domains are products. Optionally add a short Lean lemma `IsCoordMin coneAltMin x ↔ x = 0`. I checked this item by hand only.

**2. FINDINGS.md misses a public source that has the corrected hypothesis.**
- Y. Yu's lecture notes (University of Waterloo, CO673/CS794, §9, version of October 2021) assume a product domain in Theorems 9.8 and 9.9 and Corollary 9.10.
- Alert 9.5 there says a product domain is "clearly necessary". Its example is `w² + z²` on `w + z = 0`. This is not a counterexample to Theorem 14.3, because every feasible point is a coordinate-wise minimum.
- The text after Corollary 9.10 also has the exemption of two consecutive blocks, for limit points taken at a fixed position in the cycle.
- So "no published counterexample" still agrees with what I found. The correction itself is known, and the entry should say so.
- *Proposal.* Cite the notes in FINDINGS.md and in the paragraph "Uniqueness" of the module docstring.

**3. FINDINGS.md and ROADMAP.md: Bertsekas' Proposition 2.7.1 can be described from a public quotation.**
- Proposition 7 of arXiv:cs/0602088 quotes it: `f` is continuously differentiable over `X`, and the block optimum is uniquely attained. In the text before it, `x ∈ X` is equivalent to `xᵢ ∈ Xᵢ` for all `i`.
- *Proposal.* Replace "we do not know whether it assumes a product" by "as quoted there, it is stated for a product set", and mark it as second-hand.

**4. The description of ReasBook's hypothesis is inaccurate** (module docstring and FINDINGS.md).
- `AlternatingMinimizationStrictCompetitorRecovery` is required at all points of the domain, not only at cluster points.
- It asks for a full neighbourhood `𝓝 xBar`, not one within the domain. This is much stronger than `HasBlockDecreaseAt`, and it fails for many constrained problems with a product domain.
- Example: `a + b` on `[0, 1]²` at `(1, 0)`. Base points `(1, -ε)` have no finite competitor in the first block.
- *Proposal.* "ReasBook assumes at every point of the domain that a strictly better value in one block can be approximated from all nearby base points, also those outside the domain. This excludes, for example, `a + b` on a box."

**5. The constant for `p` blocks can be improved at no cost** (`IsAltMinRun.apply_succ_le_add`, `apply_le_add_max`).
- The proof bounds each of the `p - 1` gradient differences by the full sum. The difference after update `i` contains only `p - i` terms.
- Cauchy–Schwarz then gives `a (k+1)² ≤ (p (p - 1) / 2) S d²`, so `γ = L p (p - 1) R²` instead of `2 L (p - 1)² R²`.
- The first step still fits, since `2 √(p - 1) ≤ p (p - 1)` for `p ≥ 2`.
- The rate becomes `2 L p (p - 1) R² / (k + 2)`. It is equal for `p = 2`, 3/4 of the present bound for `p = 3`, and tends to half of it for large `p`.
- *Proposal.* Adopt it, or note it in the docstring.

**6. Usability: constrained problems need a bridge from sets to `EReal`.**
- Tasks (a) and (b) went through, but about 20 lines only convert "minimizes over `C`" into `IsMinOn` for `f + (indicator + indicator)`. The block Lipschitz bounds in operator norm took about 20 more.
- *Proposal.* Two additions:
  - a lemma that builds `IsAltMinPairRun` for indicators from real inequalities over `C` and `D`, with its `Fin p` analogue;
  - the corollary for `½ ‖A u + B v - c‖²` over convex sets, with constants `‖A‖²` and `‖B‖²`. Least squares and alternating projections are then both special cases.

**7. Continuity and uniqueness are assumed on the whole domain.**
- `isCoordMin_of_mapClusterPt` and `…_of_eq_pi` use `HasBlockDecreaseAt`, continuity and uniqueness only at limits with `F ≤ F (x 0)`. Tseng and Yu assume continuity only on the level set of the start.
- *Proposal.* Restrict `hdec` and `huniq` to `{z | F z ≤ F (x 0)}`, or note the difference. Low priority.

**8. Small points of prose.**
- `IsCoordMin.isMinOn` cites "see [Beck, Lemma 14.7]" in its first sentence, but Lemma 14.7 states stationarity, not minimality. From the tag rules in AGENTS.md, I expect the index to list it untagged. Move the citation to a later sentence.
- The Powell paragraph could say that the example also shows why the exempt blocks must be consecutive in the order `0, …, p - 1`. At its limit points exactly the first and the last block have non-unique minimizers.

## Checked and found correct

- **Printed Theorem 14.3**, on the rendered page 407, with Definition 14.2, the assumptions at the start of the chapter, Definition 2.2 (closed) and footnote 2 of Chapter 2 (continuity over the domain, by sequences in the domain). No product or convexity assumption appears. `LowerSemicontinuous` and `ContinuousOn F (effectiveDomain F)` match these definitions.
- **Convex counterexample, by hand.**
  - The cone is closed and convex, and `F` is proper, convex, closed and continuous on it, with bounded level sets.
  - The unique block solutions are `(v, v²/u)`, or `(0, 0)` for `u = 0`, and `(s² t/(1+t)², s t/(1+t))`.
  - The iterates are as stated. The limit has value `1`, and changing the first block gives `0`.
- **Scalar counterexample, by hand.** The domain is compact, the block minimizers are unique (also for `b = 0`, where the solution is `a = -1`), the run is `(2⁻ᵏ, 2⁻ᵏ⁻¹)`, and `F (-1, 0) = -1 < 0`.
- **Beck's proof** fails at the limit in the inequality for fixed `x₁`, as FINDINGS.md says. Corollary 14.8 and Theorems 14.9, 14.11 and 14.15 are not affected.
- **Corrected theorem**, including the exemption of blocks `m` and `m + 1`.
- **Rate for `p` blocks:** `γ = 2 L (p-1)² R²`, `F (x 1) - F z ≤ γ`, bound `2γ/(k+2)`; with moving comparison points `4γ/(k+2)` and the factor `(1/2)^(k/2)`.
- **Rate for two blocks:** `θ = 1` gives `M/2`, `θ = 2/(k+4)` gives the step, bound `2M/(k+4)`. The minimality of `v 0` is needed only for the first constant. The comparisons with Beck's constants are right.
- **Lemma 11.17:** both recursions and the comparison with the printed constants.
- **Powell's example:** closed form against Beck's six printed points, both limits, and the partial derivatives `±2`. Example 14.5 is also right.
- **ReasBook, branch `v4.30.0`:** uniqueness in every block, Beck's constants in both rates, different numbering, block minimizers of Powell's function but no run.
- **Usability tasks:** all three compile: (a) constrained two-block least squares with explicit rate, (b) alternating projections with `2 R₁²/(k+4)`, (c) three scalar blocks with box constraints. Task (c) was short.
- **Axioms:** five main theorems, including both counterexamples, use only the three standard ones.

## Not checked

- I did not run the full build, the vacuity scan, `verify/NonVacuity.lean` or the site checks. I read the new examples but did not compile them separately.
- I did not generate the index of cited results; finding 8 rests on the tag rules.
- I had no access to Bertsekas' book, Grippo–Sciandrone, or the journal version of Beck (2015).
- For ReasBook I read statements and comments, not all proofs, and did not build it. I did not check the claims on optlib or on open Mathlib pull requests.
- My search for an erratum was one web query, without result.
- Of the new bibliography entries, I looked up only the DOI of Beck (2015) at Crossref.
