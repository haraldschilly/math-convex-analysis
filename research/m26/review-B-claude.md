# Review of M26-B

I reviewed commit b3441f9 against Clarke 1983, Beck 2017 and Rockafellar 1970. I did not read the other review that appeared meanwhile.

**Verdict:** I found no false or vacuous statement and no wrong constant. No theorem in `ClarkeBanach`, `Clarke` or `KKT` got weaker. The findings are missing comparisons with other libraries, API gaps that users and package C will meet, and small points of prose and tags. "Scratch" means the statement compiled in Lean against the library.

## Findings

### 1. ReasBook already has the convex results, and no docstring says so (medium)
**Place:** `KKT.lean`, `ConvexAlternative.lean`, the `ROADMAP.md` entry for B ("Other projects").

ReasBook on its version branches contains three relevant results. The files I read contain no `sorry`; I did not build them.

| Source | ReasBook | Generality |
|---|---|---|
| Beck, Lemma 3.76 | branch `v4.30.0`, Beck `Chap03/Lemma_3_5.lean`, `isMinOn_optimality_residual_univ_iff` | normed space, no set `C`, minimum attained (`IsLeast`) |
| Beck, Theorem 3.77 | same folder, `Theorem_3_36.lean`, `exists_fritz_john_multipliers_of_isMinOn`; KKT under Slater in `Theorem_3_37.lean` | finite-dimensional normed space, no set `C` |
| Rockafellar, Theorem 21.1 | branch `v4.26.0`, `Chap04/section21_part1.lean`, `theorem21_convex_inequality_alternative` | proper `EReal`-valued functions on `ℝⁿ`, with the domain condition; empty `C` allowed |

- ReasBook numbers Beck's results differently, so a search for "3.77" misses them.
- Its smooth Fritz John rule after Sun–Yuan (`Theorem_8_2_16.lean`) ends in `sorry`.
- optlib (af1328b) has Farkas' lemma and smooth KKT conditions. A text search found no Fritz John, Slater, Mangasarian–Fromovitz or Clarke result.
- Outside these two, `LMLExplore` (`Analysis/Convex/LagrangeDuality.lean`) lists Fritz John multipliers for "convex-like" data without a constraint qualification. That is close to `exists_fritzJohnMultipliers_of_le`.

**Proposal:**
- `KKT.lean`: "ReasBook (branch `v4.30.0`) proves [Beck, Lemma 3.76] in normed spaces and [Beck, Theorem 3.77] in finite-dimensional ones, without a set `C`. Here `C` is a convex set, `H` is any Hilbert space, and the infimum need not be attained in the lemma. Nothing was adapted."
- `ConvexAlternative.lean`: say that ReasBook has Rockafellar's own version, with extended-valued functions on `ℝⁿ`. Neither statement contains the other.
- `ClarkeMultiplierRule.lean`: say that no multiplier rule for Lipschitz data was found in the ReasBook files searched or in optlib. See "Not checked" for the limits.

### 2. Completeness is needed with equalities; say so and give the example (medium)
**Place:** `ClarkeMultiplierRule.lean`, "Hypotheses"; `FINDINGS.md`.

The text says only that completeness "is used for Ekeland's principle". A reader may take that as a limit of the proof. The rule is false without it, already in the plane.

- Take `C = {0} ∪ {p | p.2 ≠ 0}`, `f p = p.1`, `h p = p.2`.
- The only feasible point is `0`, and `C` is dense, so `N_C 0 = {0}`.
- The Fritz John condition then forces `l = 0` and `s = 0`.

I checked this in scratch. The proof uses `clarkeNormalConeDual_closure` and is about 20 lines.

**Proposal:** add it as a theorem next to `isClarkeMultiplier_sq_iff`. It also justifies the split between the general rule and the versions for inequalities only.

### 3. No usable qualification for equalities that are only Lipschitz (medium)
The main novelty is nonsmooth equalities. The only qualification that covers them is `noAbnormalMultiplierAt_of_forall`; the direction, Slater and MFCQ lemmas do not. The witness for `|x| - y = 0` therefore needs its own hand proof.

**Proposal:** at least the case of one equality, which I proved in scratch in about 8 lines:
```lean
(h0 : (0 : StrongDual ℝ E) ∉ clarkeSubdifferentialDual (h ()) x) :
  NoAbnormalMultiplierAt (fun _ : Empty ↦ (0 : E → ℝ)) h univ k x
```
A general form would extend `noAbnormalMultiplierAt_of_clarkeDeriv_neg`. It would ask for `ζ j v = 0` for all `ζ j ∈ ∂_C (h j) x`, and that no nontrivial `∑ s j • ζ j` is normal to `C` up to sign.

### 4. Two private lemmas should be public (medium)
- **`exists_lipschitzOnWith_of_convexOn`.** Every user with a convex objective needs it for `hf`, because Slater's theorem takes the constraints as convex but the objective as Lipschitz. In finite dimension `ConvexOn.locallyLipschitz` helps. In a Hilbert space I had to rebuild it from `ConvexOn.continuousOn_tfae`.
- **`isComplete_inter_closedBall`.** It is private and stated only for balls centred at `x`. Package C applies `exists_residual_eq_zero_or_approx_multiplier` at points `y` near `x`, so it needs completeness of `C ∩ closedBall y ρ`. I proved this for all `y ∈ ball x ρ` in 8 lines. State it for any centre with `closedBall y ρ ⊆ V`.

### 5. `∃ᶠ k in atTop, NoAbnormalMultiplierAt …` is correct but awkward (low)
- **Compared with Clarke:** Clarke's argument needs `M₀ᵏ(x) = {0}` for one `k` above the Lipschitz constant. `IsLocalMinOn.exists_isClarkeMultiplier_one` states exactly this. The KKT theorem hides the constant, so it must ask for arbitrarily large `k`. This is slightly stronger than Clarke's condition, and much weaker than "for all large `k`".
- **Dependence on `k`:** it is real. For `g y = y`, `C = {0}` on `ℝ` there is no abnormal multiplier for `k = 0`, but there is one for every `k ≥ 1` (scratch).
- **In practice:** every sufficient condition holds for all `k ≥ 0`, so each user writes the same wrapper `((eventually_ge_atTop 0).mono …).frequently`.

**Proposal:** a variant with `hcq : ∀ k, 0 ≤ k → NoAbnormalMultiplierAt g h C k x`. In the docstring of `NoAbnormalMultiplierAt`, say that small `k` make the condition too weak to be useful, and point to `exists_isClarkeMultiplier_one` for a single `k`.

### 6. Index tags (low)
I built the index from the docstrings; `site/test_book_index.py` passes. These rows could be better:
- `IsLocalMinOn.exists_isClarkeMultiplier` cites Theorem 6.1.1 without a tag, although the docstring says it is more general. The rule for several objectives has the tag. Write "more general than".
- `clarkeSubdifferentialDual_iSup_subset`: "the inclusion of [Clarke, Proposition 2.3.12]" is not a recognised phrase. Write "part of", as in the Hilbert version.
- `clarkeSubdifferential_iSup` (Hilbert) has no tag. The chain rule in Hilbert spaces is tagged "special case of"; use the same here.
- The rows for Theorem 2.3.9 drop "(ii)". So `clarkeSubdifferentialDual_comp_eq_of_hasStrictFDerivAt_outer` appears as "more general" than the whole theorem, which it is not: the outer function must be strictly differentiable. Write "variant of", with the comparison to (ii) in the next sentence, and "part of" for the real-valued rule.

### 7. FINDINGS entry: true and fair, with two omissions (low)
"The results are correct as printed" and "we do not claim that they are new" are right. Add:
- Clarke's basic hypothesis asks that all functions are Lipschitz near every point of `C`. The library needs this only near `x`.
- The example of finding 2, so that "complete near the point" is seen to be more than a convenience.

### 8. Feasibility is not part of `IsClarkeMultiplier` (low)
`IsKKTPoint` contains feasibility. `IsClarkeMultiplier` and `NoAbnormalMultiplierAt` do not, and they also make sense for `x ∉ C`. That is a good choice, and Clarke assumes feasibility beforehand. One sentence in the docstring would help, since the translation lemma has `x ∈ feasibleSet E c` as a separate conjunct.

### 9. Line break (cosmetic)
The docstring of `convexHull_subset_clarkeSubdifferentialDual_iSup` breaks after "finitely many `F i`". Reflow it.

## What packages C, E and D need
- **C, items 1 and 2:** `exists_residual_eq_zero_or_approx_multiplier`, `exists_multiplier_of_tendsto` and `noAbnormalMultiplierAt_iff_forall_unit` have the right shape, including the perturbations `p`, `q`. Missing is the completeness lemma of finding 4.
- **C, item 3:** there is no comparison of `constraintResidual` with the maximum or the sum of the violations. Both estimates are short and belong in `ConstraintResidual.lean`.
- **C, item 4:** the multiplier rule in the variables `(y, p, q)` uses the set `C ×ˢ univ`. A search found no lemma for `infDist` to such a product, which the form with one Lagrangian needs. The separated form can use `mem_clarkeNormalConeDual_prod_iff`.
- **C, item 5:** `zero_mem_clarkeSubdifferentialDual_of_tendsto_multiplier` allows a variable `k a`, which fits the factor `k ‖(1, r, s)‖`. Missing are the set of normal multipliers as an object and its boundedness when there is no abnormal multiplier.
- **E:** `ClarkeOuterChain.lean` gives what item 5 needs, and `hasStrictFDerivAt_comp_sub_comp` already has vector-valued outer maps.
- **D:** I see nothing missing from this package.

## Checked and found correct
- **Edge cases:**
  - Without constraints, `NoAbnormalMultiplierAt` holds for every `C`, `k`, `x` (scratch).
  - In dimension 0 an active inequality always has an abnormal multiplier (scratch), as it should.
  - `k = 0` and `C = {x}` behave as described in finding 5.
  - `isClarkeMultiplier_sq_iff` covers a problem with an equality only.
- **Multiplier rule:** the constant, the strict inequality `K < k`, the Euclidean norm of the combined map and the factor `k ‖(l, r, s)‖` agree with Remark 6.1.2 (i), (v) and the Lagrangian of Section 6.1. In the approximate rule `K + σ ≤ k` suffices. For several objectives, `K` belongs to the map `(F, g, h)`.
- **Local completeness** follows from Clarke's hypotheses. In the versions for inequalities only, `C` is really arbitrary, and the restriction to the separated form is stated.
- **Slater and MFCQ:** Slater's condition is more general than Proposition 6.3.1 (active constraints only, continuity at `x`). The MFCQ statement matches Clarke's paragraph, with strict in place of continuous differentiability.
- **Convex results:** Beck, Lemma 3.76 and Theorem 3.77 are implied. In the alternative after Rockafellar, Theorem 21.1, nonempty `C` is needed only because the weights have sum 1; the empty index type is handled correctly.
- **Changed files:** no theorem disappeared from `ClarkeBanach` or `KKT` except one private lemma. The diff changes no existing statement in the three files. The import of `MaxRule` moved to `ClarkeGradientLimits`, so code that imports only `Clarke` no longer gets it.
- **Usability:**
  - (i) `min |x| + y` subject to `x² - y ≤ 0`: about 15 lines with `exists_kkt_of_slater`.
  - (ii) Convex data, a Slater point and a convex `C`: about 8 lines, plus the Lipschitz lemma of finding 4. `C` need not be closed.
  - (iii) One Lipschitz equality: about 8 lines, once the lemma of finding 3 is there.
- **OptimizationDynamics:** the descriptions of `ClarkeConstraints` and `ClarkeEqIneq` match the statements at commit 2cfec3a.
- **Mathlib:** no open pull request for "Fritz John", "theorem of the alternative", "Clarke subdifferential" or "Lagrange multipliers".
- **Checks run:** `verify/check_sources.sh`; `verify/NonVacuity.lean` compiles without output; two main theorems (`IsLocalMinOn.exists_kkt`, `exists_fritzJohn_of_isMinOn_of_convex`) use only the standard axioms.

## Not checked
- The full build, the vacuity scan, the complete axiom check, con-leche and the website build. CI showed no run for this commit when I looked.
- ReasBook in full. I searched the Rockafellar branch (`v4.26.0`) and, for Beck on `v4.30.0`, Chapters 3 and 5. For Sun–Yuan I read `Theorem_8_2_16` and searched Chapter 14 for "Fritz" and for Clarke together with KKT. The text search over Nesterov, Bauschke–Combettes and the rest of Sun–Yuan timed out, and other branches were checked at most by file name.
- The PaperLib claims in the docstrings, and `LMLExplore` beyond its module docstring and a few statements.
- The books on rendered pages: I used the text extractions, in which the passages were readable.
- Whether `NoAbnormalMultiplierAt` is monotone in `k` in general; no docstring claims it.
- Close paraphrase, with the overlap script. In reading I noticed none.
