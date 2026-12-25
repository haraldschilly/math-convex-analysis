# Review of M18-M (Claude)

Review of e73a8e8 (M18-M). No "wrong" finding: every statement is correct, and the numbers, constants, directions and strictness match the book, apart from the scope and wording points below.

"Compiled" below means it elaborates without errors against the current build in a scratch file. You can copy the proofs from there. The repository is unchanged. "SCB" is `ConvexAnalysis/SelfConcordantBarrier.lean`.

## Misleading

**1. SCB `concaveOn_exp_neg_div`; ROADMAP M18-M: only half of Lemma 5.3.1 is proved.**
- The book's lemma also has the converse: if `exp(-F/ν)` is concave on `dom F`, then `F` is a barrier.
- ROADMAP lists "Lemma 5.3.1" as done, and neither the docstring nor the "Left out" list mentions the gap.
- Fix: add the converse. Compiled as `of_concave`: for `IsSelfConcordantOn D 1 F F' A T` and `0 < ν`, `ConcaveOn ℝ D (exp(-F/ν))` implies `IsSelfConcordantBarrier D ν …`. It goes through the tangent inequality and `of_sub_mul_log_le`. An iff version would be natural.
- My proof takes a one-sided derivative by hand. `ConvexOn.add_hasGradientWithinAt_le` or `convexOn_iff_forall_add_inner_le` should shorten it.

**2. SCB `inner_gradient_lt`, docstring: "The hypothesis `ν > 0` excludes the constant functions" is false.**
- By `zero.mono`, a constant is also a barrier with parameter 1 (compiled). What `ν > 0` excludes is the parameter 0, for which `0 < 0` fails.
- Fix: "`ν > 0` is needed: a constant function on `H` is a barrier with the parameter `0`." The module docstring already says it correctly.
- The book's (5.3.10) has no such hypothesis, so it fails literally for constant `F` and `ν = 0`. Optionally add half a sentence to FINDINGS.

**3. FINDINGS entry: the extra hypothesis for (5.3.24) is not mentioned.**
- The entry says the bounds of Theorem 5.3.10 hold "for every point of the closed domain …, so without boundedness".
- That is true as it stands for (5.3.23). `mul_sub_le_of_localNorm_le` and `complexity` replace boundedness by coercivity of the Hessian at one point. In finite dimension this follows from boundedness.
- Fix: add "(5.3.24) and Theorem 5.3.11 for a Hessian that is coercive at one point".
- For (5.3.17), the gain is small in finite dimension. The book remarks after Theorem 5.3.9 that a domain without lines that has an analytic center is bounded. So the unbounded case there only covers domains with lines. One clause saying so would be honest.

**4. SCB `isSelfConcordantBarrier_polyhedron`, `…_neg_log_sub_quadratic`, `…_neg_log_sub`: closed sets named without an interior assumption.**
- The docstrings speak of the barrier of `{⟪a i, x⟫ ≤ b i}`, of `⟪a,x⟫ + ⟪Sx,x⟫/2 ≤ b` and of `{f ≤ β}`. The definition is about `closure D`, which is that set only if a strictly feasible point exists.
- Theorem 5.3.4 assumes nonempty interior. The Lean version drops this without a remark.
- Counterexample: `x < 0 ∧ -x < 0` gives `D = ∅`, while the closed polyhedron is `{0}` (compiled).
- Fix: add "if there is a strictly feasible point" to the three docstrings, and see finding 5.

**5. SCB `IsCenteringStep` and the "Main definitions" line: a condition is missing.**
- Both say a step "leads" from a decrement `l ≤ τ` to at most `β`. The predicate does not bound `τ`, and without a bound this is false.
- Example: `IsCenteringStep 2 4 2 0` holds (compiled), but the standard step with `l = 2` need not stay in the domain. Only `centeringStep` assumes `τ ≤ 1/2`.
- Fix: write "for `τ ≤ 1/2`" in both places.

## Improvements

**6. Missing lemma: closure of the open polyhedron.**
- All gap and complexity results quantify over `y ∈ closure D`, so using them for an LP needs `closure {∀ i, ⟪a i,x⟫ < b i} = {∀ i, ⟪a i,x⟫ ≤ b i}` under strict feasibility. I found no such lemma in the library.
- Compiled as `closure_poly`, about 15 lines, for `Finite ι`.

**7. SCB `exists_isPathFollowingRun` does not cover the standard Newton step.**
- It asks `l < 1 + ρ l` for all `l ≥ 0`, which is false for `ρ = 0` (compiled). So `isCenteringStep_newton` provides parameters for a scheme whose runs are never shown to exist.
- Fix: add an existence theorem for a centered start, `‖F' x₀‖*_{x₀} ≤ β`, `β + γ ≤ 1/2`, with `IsCenteringStep (β+γ) β l (ρ l)` for `0 ≤ l ≤ β+γ`. The induction is the one in `centered`. I did not write this proof.
- Otherwise, state the restriction in the docstring.

**8. SCB `exists_pathFollowing` is weaker than it easily could be.**
- It starts only at the exact analytic center, although the scheme needs only `‖F' x₀‖*_{x₀} ≤ β`. Take `x₀ ∈ D` and `r₀` with that bound, and keep the center as a corollary.
- It gives `x N ∈ D` only for large `N`, although `centered` gives it for all `k`. Add `∀ k, x k ∈ D`. The NonVacuity example can then say `∀ N, x N ∈ Ioo 0 1`, as its docstring ("iterates in `(0, 1)`") suggests. It currently proves this only eventually.

**9. SCB `complexity`: the hypothesis `hβ0 : 0 < β` is superfluous.**
- It follows from `0 ≤ ‖r₀‖ ≤ β`, `0 < γ`, `β + γ ≤ 1/2` and `hξ 0`, because each of the three conditions bounds `β` below by a positive number. Compiled as `beta_pos`.
- In `le_t_succ` it is also superfluous. For `γ > 0` use the same argument, and for `γ = 0` the left side is 0.

**10. SCB `of_sub_mul_log_le`: hypothesis `h1`, (5.3.10), is superfluous.**
- It follows from `h2` even with `Real.log` as defined in Mathlib. If `g = ⟪F' x, y-x⟫ ≥ ν`, then `h2` along the segment gives `exp(-F/ν) → 0` at the parameter `ν/g ≤ 1`. That contradicts the continuity of `F` at this point of `D`.
- Compiled as `lt_of_h2`. Dropping `h1` gives exactly the book's item 2. The docstring's reason ("must be defined") then disappears.

**11. SCB `IsPathFollowingRun.dual_localNorm_zero_le`: wrong namespace and too special.**
- It has no run among its hypotheses, and it uses neither the barrier inequality nor `M = 1`.
- Compiled as `dual_le` for `IsSelfConcordantOn D M`, with `M ‖r‖_x ≤ β < 1/2`.
- Fix: move it to `SelfConcordantNewton.lean` as `IsSelfConcordantOn.…`.
- Theorem 5.3.11 in the book's form, with `‖c‖*_{xF}`, is nowhere stated. A short corollary of `complexity` would do it: replace `‖c‖*_{x 0}` in the logarithm by `(1-β)/(1-2β) ‖c‖*_{xF}`.

**12. SCB `localNorm_sub_center_le`: the second half of Theorem 5.3.9 is only cited in a weaker form.**
- The book has `‖x - xF‖_{xF} ≤ 1 ⇒ x ∈ Dom F`, with the closed ellipsoid and closed set. The docstring gives only the open ellipsoid.
- Fix: add `mem_closure_of_localNorm_le_one` by scaling, or say "closed" is omitted.

**13. SCB `apply_add_smul_le`, (5.3.14): it holds for `y ∈ closure D`.**
- Compiled as `apply_add_smul_le_closure`, by continuity. This is the form usually needed, with `y` a solution on the boundary.

**14. SCB module docstring, "The proof of Theorem 5.3.7".**
- "Nesterov integrates `φ' ≥ φ²/ν`" is true only of item 1, (5.3.10) and (5.3.11). For (5.3.12) the book uses the concavity of `exp(-F/ν)`, as here.
- Fix: restrict the sentence to item 1.

**15. Small points.**
- SCB "Left out: linear and quadratic functions are not barriers" should say "non-constant".
- `centered` needs `0 ≤ γ`, while the book's (5.3.26) allows `|γ|`. ROADMAP says Section 5.3.5 can reuse `centeringStep` with decreasing `t`. Generalizing to `|γ|` now would make `centered` reusable too.
- ROADMAP's coverage table still lists "self-concordance and interior-point methods in general form (Chapter 5)" as a gap for Nesterov. It is dated "after M17", but should be narrowed at the next survey.

I found no substantial proof simplification beyond findings 10 and 11.

## Checked and found correct

- **Definition and operations:** `IsSelfConcordantBarrier` against 5.3.2 and (5.3.4)–(5.3.6). The iff needs a nonempty `D`, as stated. Theorems 5.3.1–5.3.4, including `ν ≥ 1 + M²(β - f⋆)`, and Example 5.3.1 (3), (4). The polyhedron has `ν = m`.
- **Main inequalities:** (5.3.10)–(5.3.14), (5.3.16), (5.3.17) and the dual form. (5.3.11) does hold without the sign condition. The strict (5.3.10) does fail on the closure (`-log x`, `y = 0`).
- **Path-following:**
  - (5.3.22)–(5.3.29), Lemma 5.3.2 and the growth factor.
  - The three cases of `IsCenteringStep` against Theorem 5.2.2, (5.2.6)–(5.2.8).
  - `β(0.29) = 0.12624 ≤ 0.1263`, `1/0.1637 = 6.109 < 6.11`, and `1/4, 1/9, 5/36`.
  - The factor `(1-β)/(1-2β)`.
  - The constants in `complexity`, which are consistent with the book's `6.11 √ν ln(·)`. `N ≥ 1` is needed for the stopping criterion because `t 0 = 0`, and `c ≠ 0` is needed too.
- **Not vacuous:** the hypotheses are jointly satisfiable, by `exists_pathFollowing` and the NonVacuity example. `exists_pathFollowing` uses only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- **`existsUnique_isMinOn_of_isBounded`:** correct, for every `M`, and the citation of Section 5.3.4 fits.
- **`mul_logBarrier_eq`:** matches the library's `logBarrier` and its (19.44) with `μ = 1/t`. The cross-references in `BarrierMethods.lean` and `InteriorPointLP.lean` are right.
- **Mathlib:** a GitHub search on 2026-12-25 found no pull requests for "self-concordant" or "interior point method".

Not checked: the claim that ReasBook's Theorem 5.3.11 is incomplete, and the NW equation number (19.44) against the book itself.
