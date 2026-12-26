# Review of commit 059ac51 (M19-F) by an independent Claude agent

**No Lean statement is false or vacuous.** The constants and index ranges in the rates match the book. The counterexample to Beck's Lemma 9.7 is correct, and nothing in the book rescues the printed statement. The FINDINGS entry is fair but incomplete: Theorem 9.24 is also false, and the corrected condition can be stated more sharply.

## The FINDINGS entry on Lemma 9.7

**Every printed hypothesis holds** for `ω = x log x` on `[0, ∞)`, `ψ = δ_{0}`:
- **`ω`:** it is proper, closed and convex. It is differentiable over `dom ∂ω = (0, ∞)` in the sense of Definition 3.28, which requires a point of `int dom`. The Lean statement encodes this as `x ∈ interior (effectiveDomain ω)`.
- **`ψ`:** `dom ψ ⊆ dom ω`, and `ω + δ_{dom ψ}` is strongly convex because its domain is one point.
- **Theorem 9.8:** Assumption 9.1 also holds, for example with `f = 0`, `C = {0}`.

**Where the proof breaks:** it applies Theorem 3.40, which needs a common point of the relative interiors. The lemma does not assume one, and I found no standing assumption that supplies it.

**The rates are unaffected.** Mirror descent, mirror-C and the method of Section 10.9 all start in `C` or `dom g` intersected with `dom ∂ω`. That is the missing condition, and it is preserved from step to step.

**The classification "false as stated" is right.**

## Findings

1. **FINDINGS.md:306; BregmanProx.lean module docstring, line 165 docstring and `exists_isMinOn_add_subdifferential_eq_empty`; ROADMAP M19-F.** *Incomplete finding.*
   - Theorem 9.24 (mirror-C is well defined) makes the same claim and fails for the same data, with `f = 0`, `g = δ_{0}`. Assumptions 9.20 and 9.21 hold.
   - The code already cites 9.24 "without the claim on `dom ∂ω`" but never says that the claim is false.
   - **Fix:** add Theorem 9.24 to the list everywhere. Mention that Section 10.9 also uses the lemma, but safely.

2. **FINDINGS.md:306.** *Citation.* The entry places everything in Section 9.2. Lemma 9.7 and Theorem 9.8 are in Section 9.1, Theorem 9.12 is in 9.2 and Theorem 9.24 is in 9.3. **Fix:** write "Sections 9.1–9.3".

3. **FINDINGS.md, "Corrected"; `nonempty_subdifferential_of_isMinOn_add_of_mem_interior`.** *Documentation / missing sharpness.*
   - Under the lemma's assumptions, `dom ψ ∩ dom ∂ω ≠ ∅` is necessary as well as sufficient, since the conclusion puts the minimizer in that set. The correction is therefore as weak as possible, and the text should say so.
   - "For finite-dimensional inner product spaces" reads like a restriction of Beck's normed setting. The claim on `dom ∂ω` does not depend on the norm in finite dimension, so any inner product will do.
   - **Fix:** add both sentences. An `iff` corollary in Lean would be short.

4. **BregmanProx.lean:165–169, `existsUnique_isMinOn_mirrorStep`; also `exists_forall_isMirrorStep`.** *Missing generality / overclaim.*
   - The docstring cites Theorem 9.24, but the theorem needs `C` closed. In 9.24 the set is `dom g`, which need not be closed, and Beck says so explicitly before (9.31). A closed `g` such as `-log` is not covered.
   - M21 needs this case, because Section 10.9 has the same assumptions.
   - **Fix:** add a version for `EReal`-valued `g` and `ω`. `UniformConvexFun.existsUnique_isMinOn_of_coe_le` should carry it, given a lower bound. Otherwise restrict the citation to closed `dom g`.

5. **BregmanProx.lean.** *Missing API for M21.*
   - Nothing links the corrected Lemma 9.7 to `IsMirrorStep`. `exists_forall_isMirrorStep` assumes a derivative at every point of `C`, which excludes the entropy. The simplex case is handled by the explicit formula.
   - Item 2 of the brief asked that the step stay where `w` is differentiable.
   - **Fix:** prove, in finite dimension, that for `ω` differentiable on `dom ∂ω` and a start in `C ∩ dom ∂ω`, the step exists, stays in that set and satisfies `IsMirrorStep`. Runs follow by induction. If this is deferred, record it under "Left out".

6. **MirrorDescent.lean:196 `mirrorDescent_sum_sub_le` and the rates for `h = 0` that use it.** *Unnecessary hypotheses.*
   - The last step `x N → x (N+1)` and the derivative at `x (N+1)` are not needed. For any `x, u ∈ C`, Lemma 9.4 (a) alone gives `t g (x - u) ≤ B(u, x) + t² ‖g‖² / (2σ)`.
   - I checked this in Lean: the sum over `k ≤ N` follows from steps for `k < N` and derivatives for `k ≤ N`.
   - The module docstring's claim that the derivative at `x (N+1)` "is needed" is therefore wrong for the plain method.
   - The same applies to the entropic rates and to the last update in the regret bounds. The composite case does use `h (x (N+1))`.
   - **Fix:** weaken the hypotheses, or correct the sentence.

7. **MirrorDescent.lean:425 `mirrorDescent_centerMass_sub_le_of_const`; EntropicMirrorDescent.lean:574 `entropicDescent_average_sub_le_of_const`.** *Unnecessary hypotheses.*
   - `0 < L`, `0 < Θ` and `Nontrivial ι` can be dropped. In the degenerate cases the steps are `0`, and a zero step returns the same point (checked in Lean). So the mean is `x 0`, and the bound follows as for the best value.
   - `L > 0` in the composite Theorem 9.26 is needed: for `L = 0` the run stays at `x 0`, although `h` may still decrease.

8. **FINDINGS.md:897, "Mirror descent".** *Overclaim / imprecise.*
   - `Θ` occurs only in Lemma 9.14 and Theorems 9.16 and 9.26. Theorems 9.18 (b) and 9.27 already use `B(x*, x⁰)`.
   - The "additional term for `h (x 0)`" is already in Beck's Lemma 9.25 and Theorem 9.27. For Theorem 9.26 the Lean version has no such term, but assumes `h (x 0) ≤ h (x k)` in place of `h ≥ 0 = h (x 0)`.
   - **Fix:** attribute each weakening to its theorem.

9. **FINDINGS.md:453; EntropicMirrorDescent.lean:81, on (9.25).** *Documentation.* "Which is not closed" refers to the domain. A closed function may have an open domain, so that is not the defect. The defect is that the resulting function is not closed (not lower semicontinuous at the boundary), and that `C ⊆ dom ω` fails. **Fix:** reword accordingly.

10. **EntropicMirrorDescent.lean:648, `projectedSubgradient_simplex_bestValue_sub_le`.** *Citation.* It cites (9.24), whose constant is `√2`, while the theorem proves `√(1 - 1/n)`. Only the module docstring explains the difference. **Fix:** add "sharper than (9.24), where `Θ = 1`".

11. **FINDINGS.md, "Literature".** *Documentation.*
    - I found no erratum either. The publisher's page, a guessed errata file name there, and the author's home page all returned 403, so they remain unchecked.
    - Two later texts put the missing condition into their setting. Vandenberghe's UCLA 236C notes use the step only if a unique minimizer in `int (dom φ)` exists. The survey "First-Order Methods for Convex Optimization" (arXiv 2101.00935) has `dom ∂h = relint(dom h) = relint(X)` where it assumes essential smoothness.
    - I found no paper that corrects Lemma 9.7 by name.
    - **Fix:** the entry could mention these two texts.

12. **ProxActivation.lean:114–119.** *Documentation.* It says softmax is not covered because the entropy conjugate and a Hoeffding-type bound are missing. `isMinOn_iff_eq_entropicStep` from the uniform vector now gives softmax as the minimizer of a linear function plus the entropy. **Fix:** add a cross-reference, and list the prox statement for the next docking pass.

## Checked without findings

- **Role of `w'`:** it is arbitrary, and a derivative within `C` is assumed only at the points used. `isMirrorStep_iff_isMinOn` needs it only at `x'`. The three-points identity needs nothing.
- **Degenerate cases:** `L = 0`, `Θ = 0`, `N = 0` and `n = 1` are handled correctly in the best-value and regret theorems.
- **Junk values:** `relativeEntropy` with `y i = 0 < x i` is excluded by hypotheses and documented.
- **M21:** `bregmanDist` and `IsMirrorStep` fit the step (10.93) with `t = 1/L`, apart from findings 4 and 5.
- **Duplication:** there is no Bregman distance or Pinsker inequality in the local Mathlib. The PR search shows #36637 closed, as stated. Not deriving `ProjectedSubgradient.lean` from mirror descent is reasonable, since that file also covers strongly convex objectives and Polyak steps.
- **Copyright:** the overlap script, run against Beck only, reports no run of 9 or more words in the new Lean files, FINDINGS.md or ROADMAP.md. I saw no close paraphrase.

## What I read and did not check

- **Read as rendered pages:** Chapter 9 from its start through Theorem 9.27, Theorem 3.40, and the book pages 327–328 of Section 10.9. Definition 3.28 and part of Example 5.27 I read only as extracted text.
- **Lean:** I ran one scratch file for findings 6 and 7. It also confirmed that the counterexample uses only the standard axioms. I did not repeat the build, vacuity or non-vacuity checks.
- **Tsybakov, Lemma 2.5:** I did not open the book. A search result confirms that this number is cited for Pinsker's inequality. That the proof matches is from memory.
- **Not checked:** Chen–Teboulle's paper and its bibliographic data, and the code searches of optlib and ReasBook.
- **Proof simplifications:** I have none to report beyond finding 6.

The repository is unchanged. I deleted the book extracts and downloads; only my Lean test file remains in scratch.

Sources: [Vandenberghe, 236C notes](http://www.seas.ucla.edu/~vandenbe/236C/lectures/bregman.pdf), [arXiv 2101.00935](https://arxiv.org/pdf/2101.00935), [arXiv 2202.07198](https://pdf.arxiv.org/pdf/2202.07198), [Pinsker's inequality, Wikipedia](https://en.wikipedia.org/wiki/Pinsker%27s_inequality)
