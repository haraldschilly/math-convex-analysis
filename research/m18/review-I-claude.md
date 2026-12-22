# Review of M18-I (commit 4dba9b2)

## Verdict

**No Lean statement is false, and I found none vacuous.** The definitions are faithful. The counterexample to Proposition IX.4 is correct, and so is its consequence for Algorithm IX.4; I checked both against the standing assumptions of Chapter IX and Section IX.1.5.

The findings concern documentation, claims about the book, and API. The most important are:
- a misprint in the book's (19), silently corrected in Lean (finding 1);
- a wrong description of the book's Algorithm VIII.2 (finding 2);
- an overstated "weaker hypotheses" claim for Benders decomposition (finding 3);
- an incomplete correction of the proof of Corollary VIII.3 (finding 4).

**Pages read as images (printed numbers):**
- Chapter I: 20, 21, 24, 25.
- Chapter VIII: 381–389, 393–399, 402–411.
- Chapter IX: 447–451, 462–466, 469–471, 484–486, 490–498.
- For the headings and theorem numbers of the remaining sections I used only the OCR text.

**Lean:** I ran one scratch file, which compiled. It confirms the facts used in findings 1, 6 and 9.

## Findings

**1. Equation (19) is misprinted, and the library corrects it without saying so.**
- *Location:* `Decomposition.lean`, `pardalosRosenEta` (docstring) and the module docstring ("Slips in the book"); FINDINGS.md, item on Chapters VIII and IX.
- *Severity:* citation / literature.
- *Problem:* Page 395 (checked at 300 dpi) prints `η_j = min {1, |2x̄_j/β_j| − 1}`, with the `−1` outside the bars. The library defines `min 1 |2(q/λ)/β − 1|` and attributes it to (19).
  - The library's version is the intended one. The book's "Note that 0 ≤ η_j ≤ 1", case (i) of the proof of Lemma VIII.1 (`x̄ = β(1−η)/2`) and the remark after Corollary VIII.1 all need it.
  - With the printed formula, `x̄ = 0` gives `η = −1`, so `σ` has denominator 0 for `n = 1`. `x̄ = β/4` gives `η = −1/2` and `σ = 4`, not in `[1/4, 1]`.
  - The inequality of Lemma VIII.1 survives the misprint, only weaker.
- *Fix:* Say in the docstring of `pardalosRosenEta` that (19) is printed with misplaced bars and that this is the corrected form. Add it to the slips in the module docstring and in FINDINGS.md. Do not list it as "without effect": as printed, the remark `σ ∈ [1/4, 1]` is false.

**2. Theorem VIII.2 is about the ω-subdivision, not about bisection.**
- *Location:* `Decomposition.lean`, module docstring ("HT's Theorem VIII.2 allows the ω-subdivision as well"), `isMinOn_of_mapClusterPt_falkSoland_partialBoxBound`, `exists_isRun_falkSoland_partialBoxBound`; also README, and ROADMAP ("Theorem VIII.2, bisection only").
- *Severity:* documentation / missing generality.
- *Problem:* Step 5 of Algorithm VIII.2 (p. 389) always cuts at `x_{j_k} = ω^k_{j_k}`, along the coordinate with the largest gap. No bisection occurs, and the proof uses Proposition VII.17 (i). So the library proves convergence of a variant of the algorithm, not a special case of the theorem.
- *Fix:* Write, for example: "HT's Algorithm VIII.2 uses the ω-subdivision; here the boxes are bisected, which is a different (exhaustive) rule. Theorem VIII.2 itself is not formalized."
- *Possible follow-up:* `isNormal_falkSoland` in `RectangularBranchAndBound.lean` already proves Proposition VII.17 (i). A version for the bound `R B x + g y` would give the actual Theorem VIII.2. Record this in ROADMAP as the open part.

**3. The claimed generalization of Theorem VIII.4 is largely in the book already.**
- *Location:* FINDINGS.md, item "Decomposition" ("Benders decomposition is finite without bounded projection or value function").
- *Severity:* literature claim.
- *Problem:* Section VIII.4.3 (pp. 408–411) treats exactly the case where `D` is unbounded. It assumes only `g ≥ α` and says that the modified algorithm "will terminate in finitely many steps". What the library really drops is the lower bound on `g` (equivalently `W ≠ ∅`). It also supplies a proof of what p. 411 only calls clear.
- *Related:* The same item says branch and bound works for "any closed set Ω". `isMinOn_of_mapClusterPt_partialBoxBound` also needs `g` continuous and bounded below on `Ω`, and attained minima of the node problems (`hx`).
- *Fix:* Reword both sentences accordingly.

**4. The correction to the proof of Corollary VIII.3 is incomplete.**
- *Location:* FINDINGS.md ("`A (x + λ z) v ≤ 0` should read `(A (x + λ z) − c) v ≤ 0`, likewise for `w`"); `Decomposition.lean`, module docstring.
- *Severity:* literature claim.
- *Problem:* For `w` the book prints `(A(x + λz))w ≤ s`. Inserting `c` is not enough, because the right-hand side is wrong too. It must be `(A(x + λz) − c)w ≤ t + λs`.
- *Further slips nearby, not recorded:*
  - `x + λz ∈ G` should be `(x,t) + λ(z,s) ∈ G`.
  - (28) on p. 408 prints `Ax + By ≤ 0` instead of `≤ c`.
  - (26) and (27) on p. 404, and the sets `T_{k+1}` on pp. 405–406, print `x⁰` or `x^k` where the variable `x` is meant.
- *Fix:* Correct the `w` part. Mention (28) and (26)–(27) in half a sentence.

**5. The docstring of `exists_lcp_iff_exists_mip` claims more than is proved.**
- *Location:* `SpecialConcaveProblems.lean`.
- *Severity:* documentation / API.
- *Problem:* "then `x = α⁻¹ y` is a solution" is the first half of Proposition IX.8. The Lean statement is only an equivalence of two existence statements, so the solution cannot be extracted from it.
- *Fix:* Split off the second half of the proof as its own theorem: from `0 < α`, `z i ∈ {0,1}` and the inequalities, `α⁻¹ • y` solves the LCP. Then use it in the equivalence.

**6. "Optimal" in Theorem IX.4 without feasibility.**
- *Location:* `isMinOn_reverseConvex_iff`, `isMinOn_reverseConvex_of_le_apply`, `le_apply_of_isMinOn_reverseConvex`.
- *Severity:* documentation.
- *Problem:* The book says "a feasible solution x⁰". The Lean theorems do not assume `x₀ ∈ D ∩ {f ≤ α}`, and `IsMinOn` does not include membership. The statements are true and more general, but "`x₀` is optimal if and only if …" is wrong for infeasible `x₀`. In the data of the NonVacuity example (`D = [0,1]`, `c = −x`, `f = x(2−x)`, `α = 3/4`), `x₀ = 1` satisfies `IsMinOn` but is infeasible.
- *Fix:* Write "a feasible `x₀` is optimal iff …; without feasibility the statement says that `c x₀` is a lower bound".

**7. Junk values of `partialBoxBound` are not documented.**
- *Location:* `Decomposition.lean`, `partialBoxBound`.
- *Severity:* documentation.
- *Problem:* On a box without a point of `Ω` the value is `sInf ∅ = 0`, and it is also `0` if the relaxed objective is unbounded below. The sibling `relaxationBoxBound` documents this in detail. The theorems are not affected: lower bounds concern points of `Ω` only, `hg` gives boundedness, and `isRun_bestFirstPruned` deletes empty boxes.
- *Fix:* Copy the remark from `relaxationBoxBound`. Also say that `uniformInterpolant` is meant for `t ∈ [0, β]` and `k ≠ 0`.

**8. Existence of runs only for compact `Ω`.**
- *Location:* `exists_isRun_falkSoland_partialBoxBound`.
- *Severity:* missing generality.
- *Problem:* HT assume that the projection `D` is bounded (p. 383) and that the inner minima are attained. The polyhedron `Ω` may be unbounded in `y`. The convergence theorems cover this case, but the existence theorem, cited as Algorithm VIII.2, does not.
- *Fix:* Assume instead that the relaxed problem attains its minimum on every node that meets `Ω`, and derive the compact case as a corollary. The proof already has this shape (`hex`). At the least, say in the docstring that `Ω` compact is stronger than HT's assumption.

**9. Redundant hypothesis in Corollary VIII.2.**
- *Location:* `sub_le_mul_of_isMinOn_of_le_sq`, `hk : ∀ j, k j ≠ 0`.
- *Severity:* simplification.
- *Problem:* It follows from `hkε`, `hε`, `hlam` and `hβ`, since the left-hand side of `hkε` is positive (checked in Lean).
- *Fix:* Remove it and derive it in the proof.

**10. State the reading of Proposition IX.4 that is refuted.**
- *Location:* FINDINGS.md, item on Proposition IX.4.
- *Severity:* literature claim (correct, but should be made robust).
- *Problem:* Page 463 says "Let f(x) be a concave function defined by (14)". A reader could take `f` as finite on `ℝⁿ`, and then the proposition is true. The context excludes this reading:
  - p. 449 introduces `dom f = {f > −∞}` for the same `f` and says it is all of `ℝⁿ` if `Y` is bounded;
  - p. 462 announces the method for unbounded `X`, `Y`;
  - p. 464 applies the proposition with `J = Y`.
- *Fix:* Add one sentence with these references. You can also note that the counterexample to the algorithm works for bounded `X`, for example `X = [0, 5]`, so only `Y` has to be unbounded.

**11. Stale text in `McCormick.lean` and ROADMAP.**
- *Location:* `McCormick.lean`, implementation notes (about lines 166–168): Proposition IX.1 for unbounded polyhedra "needs the representation of unbounded polyhedra and is not covered". Also the ROADMAP text of item D, which lists "unbounded polyhedra in Proposition IX.1" as left out.
- *Severity:* documentation.
- *Fix:* Point to `exists_mem_extremePoints_isMinOn_polyhedron_prod`, which needs no such representation.

**12. The list of omissions is incomplete.**
- *Location:* ROADMAP item M18-I, "Left out"; "Not formalized" in `Decomposition.lean`.
- *Severity:* documentation.
- *Problem:* Section VIII.4.5 (outer approximation combined with branch and bound, Algorithm VIII.7, Theorem VIII.5) is not mentioned. The package brief lists it.
- *Fix:* Add it.

**13. Smaller points.**
- `isMinOn_of_mapClusterPt_falkSoland_partialBoxBound`: the docstring has an empty line in the middle of a sentence ("with bisection of / the longest edge"), so it renders as two paragraphs.
- `le_add_of_isLeast_relaxed`: the hypothesis is `m ∈ lowerBounds …`, not `IsLeast`. A name such as `le_add_of_mem_lowerBounds_relaxed` fits better. The docstring should also say that `ψ` need not be linear, as it is in Proposition VIII.3.
- `exists_incumbent_sub_bound_le_partialBoxBound` cites Theorem VIII.1, which is about simplices and is not covered. Cite it only as an analogue.
- `sum_div_sum_pardalosRosenEta_mem_Icc` and `sum_div_sum_pardalosRosenEta_eq` belong to the remark after Corollary VIII.1 (p. 398), not to the corollary. That remark's strict bound (`σ < 1` unless `x̄_j = β_j/2` for all `j`) is not formalized.
- "It also shows the polyhedral part of Proposition VIII.1": this holds for the epigraph of `g`. For `D` one needs one more step (take `d = 0` and `t = 0`). Either add that remark or a short corollary.

**14. Proof simplification.**
- The computation that `x` lies in the segment from `x + t•v` to `x + s•(−v)` appears twice almost verbatim, in `ConcaveOn.exists_mem_extremePoints_le_polyhedron` and `exists_edge_apply_le`. Extract a lemma: with both exits finite there is a feasible `y` with more active constraints, `f y ≤ f x` and `y − x ∈ ℝ v`.
- `ConcaveOn.le_apply_add_smul_of_bddBelow` partly overlaps with `ConcaveOn.le_apply_add_of_forall_le` (`ConcaveSuccessiveApproximation.lean`). Neither implies the other: the old one needs `f` concave on the whole space but allows another base point. A cross-reference is enough.

**15. NonVacuity.**
- `sub_le_mul_of_isMinOn_of_le_sq` (Corollary VIII.2) has several numeric conditions and no example. By AGENTS.md it should get one.
- The recession alternative in `benders_length_le` and `forall_add_smul_mem_benders_iff` are not exercised. This is optional; their hypotheses are plainly satisfiable.

## Checked and found correct

**Proposition IX.4 and Algorithm IX.4 (pp. 462–466)**
- The proof uses `f(x⁰)` as a finite lower bound. The only assumption added on p. 464 is `X, Y ≠ ∅`.
- For `min xy − y` over `x, y ≥ 0`: `ρ(e¹) = inf_{y≥0} y = 0`, `V₁ = {0}`, `x¹ = 0`. Step 2a then stops and claims that the linear program over `Y` is solvable because `f(x¹)` is finite, but `f(0) = −∞`.
- The proposed repair is right. An infeasible vertex with value `−∞` is cut off in Step 2b, and a feasible one shows that the problem is unbounded.
- `not_bddBelow_and_forall_nonneg` states this example. Only the "if" direction fails without the hypothesis.

**Rest of Section IX.1**
- Proposition IX.1: standing form `Ax ≤ a, x ≥ 0`, finite optimal value; the Lean version is more general.
- Proposition IX.2: the gap is real. `X`, `Y` are arbitrary nonempty polyhedra here; boundedness is assumed only afterwards, for the mountain climbing. The repair through recession directions is correct.
- Konno's procedure and condition (4), pp. 449–451.

**Complementarity**
- Theorem I.5 and Propositions IX.5, IX.6 match. The book itself remarks that `D`, `g`, `h` may be arbitrary in Theorem I.5.
- Proposition IX.8: the reciprocal of the maximum can exceed 1 and then violates `α ≤ 1`. The remark is right, and the conclusion of the proposition is unaffected.

**Reverse convex constraint**
- Definition IX.1 matches its "i.e." form. Proposition IX.9 matches.
- Proposition IX.11: the hypotheses follow from (a)–(c), and "kernel of dimension at most one" is explained.
- Theorem IX.4: the Lean hypotheses on `w` are weaker than (27).
- Theorem IX.5: convexity of `ε_k` is indeed not used. Proposition IX.13 matches.
- `D \ int G = {f ≤ α}` for concave `f` with a value above `α` is correct.
- Proposition IX.10 and Corollary IX.3 are cited correctly as not formalized.

**Chapter VIII**
- Propositions VIII.1 (convexity only, as stated), VIII.2 and VIII.3. The wrong reference "Proposition VII.2" on p. 384 is confirmed.
- Propositions VIII.4–VIII.7: signs, `W`, and the vertices of `bendersBase` as normalized extreme directions. The case `W = ∅` is consistent.
- Corollary VIII.3 and Theorem VIII.4.
- Lemma VIII.1 is printed as "Lemma VII.1" with its left-hand side garbled.
- Theorem VIII.3 and Corollaries VIII.1, VIII.2: the normalization (17)–(18) cancels, and `k_j ≥ (nρ_j/α)^{1/2}` agrees with `hkε`.

**Definitions**
- `IsComplementaritySolution`, `complementarityGap`, `IsRegularLRCP`, `IsValueFunction` (no constraint outside the projection), `bendersPolyhedron`, `bendersBase`, `bendersCut`, `bendersRhs` and `uniformInterpolant` are faithful. `pardalosRosenEta` is faithful to the intended (19), see finding 1.
- The real infima in `concaveOn_sInf_image` and `convexOn_sInf_image_fiber` are guarded by boundedness hypotheses.

**NonVacuity examples**
- I read them all. They apply the theorems to genuine data, including an unbounded factor, a non-regular problem, and a case where the bound of Corollary VIII.1 is attained.
