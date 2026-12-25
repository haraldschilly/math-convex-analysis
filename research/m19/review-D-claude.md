# Review of M19-D (commit 5fccca3) by an independent Claude agent

**Verdict: no Lean statement in the commit is false or vacuous. Theorem 3.2.11 is false as printed, and both counterexamples are correct.** The main gaps are a stronger corrected theorem that needs no Lipschitz ball (finding 1) and scope text in `FINDINGS.md` (findings 2 to 4). I changed nothing in the repository.

## Theorem 3.2.11

**Nothing in the book rescues it.** I checked these definitions on pp. 201 and 217–224:
- `i(k)` counts the feasible `y_j` with `0 ≤ j < k`.
- `S_0 = Q`, and `S_k` uses `k` cuts.
- `v*_k` and `f*_k` are minima over `0 ≤ j ≤ k`, so `f*_{i(k)}` runs over `i(k) + 1` feasible points. The index remark in the commit is right.
- The standing assumptions are: `f` convex on `ℝⁿ`; `Q` closed, bounded and convex with interior points; `diam Q = D`; and `B(y₀, R) ⊇ Q`.
- Corollary 3.2.4 has the factor `D`, and Theorem 3.2.10 uses `B(x*, D)`. Only 3.2.11 has `R`.

**Counterexample 1 is confirmed.** I ran method (3.2.53) from `y₀ = 0`, `H₀ = I` with 60 digits, using only the listed cut vectors.
- The points agree with `point` to 5·10⁻⁶⁰.
- `x* ∈ Q`, and exactly `y₂` and `y₇` are feasible.
- The smallest margins at `x*`, `y₂`, `y₇` are 0.0076, 0.040 and 0.082, against the required 0.005.
- `|c| = 0.9955 ≤ 1`, and `⟪c, y - x*⟫ - 1` is 0.1439 at `y₂` and 0.0238 at `y₇`.
- All printed hypotheses hold, and the range `3 ≤ k ≤ 7` is right for the book's index.

**Counterexample 2 is confirmed.** For `k = 1` the error is `M R`, and the bound is `M R (1 - 1/(n+1)²)^{1/2}`. The entry correctly says that this does not refute the book's index, since `y₁` has error `M R (1 - 1/(n+1))`.

**The classification "false as printed, complexity conclusion unaffected" is fair.** The corrected statement is right, but stronger than necessary in its hypotheses.

**The open case (`f` Lipschitz on `B(x*, 2R)`, next feasible point counted, constant `M R`) is only partly settled:**
- **Large `k`, on paper:** the exact volume factor `ρ_n` = `ellipsoidRatio n` is smaller than `q^{n/2}`, with `q = 1 - 1/(n+1)²`. So `M R` holds, even for the first `k` points, once `2 (ρ_n^{1/n} / q^{1/2})^k ≤ 1`. That means `k ≥ 10` for `n = 2`, 29 for `n = 3`, 63 for `n = 4`, 115 for `n = 5` and 807 for `n = 10`.
- **Plane, `k ≤ 9`, numerical only:** I optimized over cut directions, feasibility patterns, `x*` and the largest possible `Q`. The best ratio of `v*` to the bound was 0.82 at `k = 1`, falling steadily to 0.30 at `k = 9`. The runs for `k = 8, 9` had few restarts.
- So in the plane `M R` very probably holds. For `n ≥ 3` and smaller `k` it stays open.

## Findings

1. **`CuttingPlaneSchemes.lean`: `exists_sub_le_of_localizationSet_subset`, `IsCuttingPlaneRun.exists_sub_le`, and the rates in `EllipsoidMethod.lean` – missing generality (most important).**
   - No Lipschitz condition outside `Q` is needed. If `f w - f c ≤ V` on `Q`, the best point has error at most `V (vol S / vol Q)^{1/n}`.
   - Argument: a point `c + a (w - c)` of the shrunken copy of `Q` is cut off by some `i`, so `f (X i) ≤ (1 - a) f c + a f w`.
   - I proved the core in Lean outside the repository, with standard axioms only. For `0 ≤ a ≤ 1` and `μ S < a^n μ Q`, some `i ∈ J` has `f (X i) - f c ≤ a V`. The proof is about 25 lines.
   - It implies the present results with `V = M D`. It also shows that `f` being `M`-Lipschitz on `Q` alone gives `2 M R`.
   - Fix: add this theorem, derive the current ones from it, and state the correction of 3.2.11 in this form.

2. **`FINDINGS.md`, 3.2.11, part (1) – overclaim by omission.**
   - "No bound of this form holds, whatever the constant" is true as a statement for all `k`, but the failure is limited to early steps.
   - Lemma 3.2.1 needs the Lipschitz condition only on `B(x*, v*)`. Once `2 q^{k/2} (vol B / vol Q)^{1/n} ≤ 1`, the `2 M R` bound holds with the printed condition on `B(x*, R)`.
   - For the values of `k` listed above, even the printed bound holds whenever its right side is at most `M R`.
   - Fix: say this in the entry. In Lean, the hypothesis `hM` can be restricted to `closedBall c (D * ratio)`.

3. **`FINDINGS.md`, same entry – documentation.** "These need a ball around `x*` that contains `Q`" describes the book's proof, not the result (see findings 1 and 2). Add that reading `R` as `D` in both places, as in Theorem 3.2.10, repairs the theorem.

4. **`EllipsoidMethodCounterexample.lean:619`, `objective`, and `exists_forall_le` – robustness.**
   - The objective is constant on `B(x*, 1)`, so it has many minimizers on `Q`. A reader could object that another choice of `x*` ("some optimal solution") rescues the theorem.
   - Fix: use `f x = max (N (⟪c, x - x*⟫ - 1)) ‖x - x*‖`. It is 1-Lipschitz on `B(x*, 1)` and has the unique minimizer `x*`. For `N ≥ 9` it has the same subgradient `N c` at `y₂`, so the run is unchanged.
   - The theorem could then state `LipschitzOnWith 1` and uniqueness.

5. **`EllipsoidMethod.lean:56–59`, `FINDINGS.md`, `ROADMAP.md` – documentation.** Replace "not decided" and the search with `k ≤ 7` by the partial results above, marked as paper argument and numerics.

6. **`FeasibilityLowerBound.lean:17–18` and `:353` – overclaim (counting convention).**
   - The theorem says that none of the first `N` queries lies in `S`. "`N` calls are not enough to find a point" also covers a method that outputs an unqueried point after `N` answers, and that is not proved.
   - It fails at equality: for `n = 1`, `R = 2ε`, `N = 0`, the point `0` lies in every admissible ball.
   - Fix: say that a solution counts once it is queried, or that `N - 1` answers do not suffice.

7. **`NonsmoothLowerBound.lean:155` – citation.** The subdifferential formula is the unnumbered display before (3.2.4). (3.2.4) itself is the Lipschitz estimate. Cite Section 3.2.1 instead.

8. **`exists_forall_le_sub_of_orthonormal` – API for package E.**
   - The level method needs a bounded `Q`. For `Q = B(x0, R)` its iterates stay in the span, so the lower bound applies.
   - However, the theorem gives the Lipschitz constant only on `B(x*, R)`, while this `Q` only lies in `B(x*, 2R)`. There the constant is `M (3 + s) / (2 + s)`, with `s = √(k + 1)`, so at most `4/3 M`.
   - Fix: export the Lipschitz bound on `B(x*, r)` for every `r`, or add a version for `Q = B(x0, R)`.

9. **`localizationSet`, line 194 – documentation.** Definition 3.2.1 uses the cuts `0..k`, but Section 3.2.8 restarts with `S_0 = Q` and uses `k` cuts. The docstring cites only the first. Mention both.

10. **`exists_ne_zero_forall_inner_nonneg` (`EllipsoidMethod.lean:447`) – simplification.** It could follow from Mathlib's `geometric_hahn_banach_point_closed`. It is also general and belongs next to the projection results.

## Statements checked against the source, without objection
- **Theorems 3.2.1 and 3.2.5:** one function and one subgradient selection come before the quantifier over methods. The bound covers all `i ≤ k`, and the constants and the range `k ≤ n - 1` match.
- **Theorem 3.2.2:** correct for `Q = H`, with an arbitrary comparison point.
- **Lemmas 3.2.1, 3.2.2, 3.2.5 and 3.2.7, Theorem 3.2.9, Corollary 3.2.4:** correct. The Grünbaum fraction is clearly a hypothesis.
- **Run predicates:** a zero separator is excluded in `IsEllipsoidRun`. It is allowed in `IsCuttingPlaneRun`, which is harmless because nothing is then cut. A zero subgradient is handled correctly, and test points need not be feasible.
- **Theorem 3.2.7:** the oracle is one fixed function, consistent with one ball for all points outside it, including points on faces and outside the box. The remark on closed boxes and the quotation are accurate.
- **Duplication:** I found no real overlap with `ProjectedSubgradient`. Moving the operator square root removes a duplicate.
- **Copyright:** `text_overlap.py` with a minimum of 8 words found nothing against Section 3.2, and I saw no close paraphrase.

## Not checked
- I did not rerun the build or the axiom, vacuity and non-vacuity scans.
- I did not read `SmoothLowerBound`, `StronglyConvexLowerBound`, `GlobalComplexity`, `ConcaveCuttingPlanes` or `OuterApproximation` in full for duplication.
- I did not repeat the Mathlib pull request search or look at earlier editions of the book.
- One web search found no erratum. Its summary says that Rodomanov and Nesterov cite Theorem 3.2.11 with `M` as the Lipschitz constant on `Q`, which would fit finding 1. I did not open [that paper](https://arxiv.org/pdf/2106.13340), so check it before citing.
