# Review of M26-D

Reviewed: commit `16096df`: the four new files, their entries in CONTENTS, DESIGN, FINDINGS and ROADMAP, and the additions to `verify/NonVacuity.lean`.

**Verdict:** I found no false and no vacuous statement. The definitions hold up in edge cases, and the FINDINGS entry is correct and fair. The points below concern statements narrower than their source, gaps in the record, API shape and size.

"Compiled" means I proved it in a scratch file against the library, with only the standard axioms. "Not formalized" means a paper argument only.

## Findings

### Statements

**1. `clarkeNormalCone_eq_zero_iff` is narrower than Corollary 2 to Clarke 2.5.6, and the full form is three lines away.**
- *Place:* `ClarkeConeGeometry.lean:1023`.
- *Evidence:* Clarke's corollary concerns boundary points of `cl C`, for any set. The theorem assumes `C` is closed near `x` and concludes `C ∈ 𝓝 x`. The docstring says only "Variant of". Compiled for `x ∈ C`, without `hC`:
  ```lean
  clarkeNormalCone C x = {0} ↔ closure C ∈ 𝓝 x := by
    rw [← clarkeNormalCone_closure hx]
    exact clarkeNormalCone_eq_zero_iff (subset_closure hx)
      (IsClosed.exists_isComplete_inter isClosed_closure x)
  ```
- *Proposal:* Add this as the main statement and keep the present one as its corollary. The module docstring's remark that closedness cannot be dropped is true only for the `C ∈ 𝓝 x` form, so say so there.

**2. RW 8.53: ROADMAP claims "the first two formulas", but the Fréchet formula is there in one direction only.**
- *Place:* `hasFrechetSubgradientAt_infDist`, `ClarkeConeGeometry.lean:395`.
- *Evidence:* The equality holds in every inner product space, for every set and `x ∈ C`: `u` is a Fréchet subgradient of `infDist · C` at `x` if and only if `u` is a Fréchet normal and `‖u‖ ≤ 1`. Compiled. The missing direction is `mem_frechetSubdifferential_convexIndicator_of_infDist` with `p = y = x`, plus `norm_le_of_mem_clarkeSubdifferential`.
- *Proposal:* State the equivalence and keep the ROADMAP sentence, or else correct the sentence.

**3. RW 6.7 for limiting normals is listed as left out, but the library already proves it.**
- *Evidence:* The indicator of `F ⁻¹' D` is definitionally `convexIndicator D ∘ F`. So this compiled as the whole proof, for `F` that is `C¹` at `x` with surjective derivative, between Hilbert spaces:
  ```lean
  limitingSubdifferential (convexIndicator (F ⁻¹' D)) x =
      (fderiv ℝ F x).adjoint '' limitingSubdifferential (convexIndicator D) (F x) :=
    limitingSubdifferential_comp_of_surjective (g := convexIndicator D) hF hF'
  ```
  The Fréchet version should follow the same way from `frechetSubdifferential_comp_of_surjective`; I did not compile it.
- *Proposal:* Add both and remove the item from "Left out". `clarkeNormalConeDual_preimage` can then point to them instead of saying that it "corresponds to" the formula.

**4. The results after Clarke 2.9.8 are missing from "Left out".**
- *Evidence:* ROADMAP names 2.4.10, 2.4.11 and 2.9.1–2.9.8. It does not mention Corollaries 1 and 2 to 2.9.9 (preimages of a set with a hypertangent) or Theorem 2.9.10 (sets given by inequalities).
- *The tangent half is short, and compiled:*
  - If `h' v` is a hypertangent of `D` at `h x`, then `v` is a hypertangent of `h ⁻¹' D` at `x`.
  - If some `h' u` is a hypertangent of `D` at `h x`, then `h' ⁻¹' T_D(h x) ⊆ T_{h ⁻¹' D}(x)`.
  - Neither needs surjectivity or completeness.
- *Proposal:* Add these two to `ClarkeHypertangent.lean`, since they cover a case that `hreg` excludes. List the rest as left out. The normal cone inclusion should follow by separation (not formalized).

**5. `[CompleteSpace E]` in `exists_of_mem_clarkeNormalConeDual_constraintSet` looks like an artefact of the proof.**
- *Place:* `ClarkeLevelSet.lean:700`.
- *Evidence:* It serves only to make the tangent cone complete for the linearized problem. That problem has finitely many constraints, so separation in finite dimension should be enough. Not formalized:
  1. Let `T` be the tangent cone of `C` at `x`, `ξ` the given normal, and `G i` the Clarke derivatives of the `g i`. Separate `0` from the convex set `{(−ξ v + a, G v + b, h' v) | v ∈ T, a > 0, b ≥ 0}` in `ℝ × ℝ^ι × ℝ^κ`.
  2. This gives nonzero `(l, r, s)` with `l, r ≥ 0`.
  3. `IsLocalMinOn.exists_mem_clarkeSubdifferentialDual_neg_mem_clarkeNormalConeDual` and the sum rule turn it into multipliers.
  4. `l = 0` contradicts `hcq`.
- The hypothesis `hC` stays, because the nonlinear step needs it.
- *Proposal:* Try it, or say in the docstring that completeness comes from the method.

### API and usability

**6. There is no bundled theorem for smooth constraints under MFCQ.** This is the most common use of the package.
- *Evidence:* Compiled in every normed space, without completeness. The hypotheses are strict differentiability of `g i` and `h j`, linearly independent `h' j`, and a `v₀` with `h' j v₀ = 0` for all `j` and `g' i v₀ < 0` for active `i`. The set is then regular at `x`, its tangent cone is the linearized cone, and its normal cone is
  `{∑ rᵢ g'ᵢ + ∑ sⱼ h'ⱼ | r ≥ 0, rᵢ gᵢ(x) = 0}`.
- The proof is about 35 lines. It uses `{h = h x}` from `clarkeNormalConeDual_equations` as the set `C` in the inequality theorems.
- *Proposal:* Add it to `ClarkeLevelSet.lean`, next to `clarkeNormalConeDual_equations`. It also shows readers how the two halves combine.

**7. The constraint-set theorems state the qualification in two ways.**
- *Evidence:* `mem_clarkeTangentCone_constraintSet` and `clarkeTangentCone_constraintSet_eq` ask for `∀ k ≥ 0, NoAbnormalMultiplierAt …`. The normal cone theorem asks for the explicit form with `r, s, η`. A user who needs both cones must translate between them.
- *Proposal:* Add one bridging lemma, or use the explicit form throughout.

**8. One error-bound lemma would cover both tangent inclusions, and M24 needs it.**
- *Evidence:* `clarkeTangentCone_preimage` (⊇) and `mem_clarkeTangentCone_constraintSet_of_error_bound` run the same argument separately. Compiled in about 50 lines, in any normed spaces:
  - *Hypotheses:* `h` is strictly differentiable at `x`, `x ∈ C`, `h x ∈ D`, `0 ≤ m`. For `y ∈ C` near `x`, all `q ∈ D` and all `ε > 0`, some `z ∈ C ∩ h ⁻¹' D` has `‖z − y‖ ≤ m ‖h y − q‖ + ε`.
  - *Conclusion:* `T_C(x) ∩ h' ⁻¹' T_D(h x) ⊆ T_{C ∩ h ⁻¹' D}(x)`.
- *Limit:* It covers strictly differentiable `h`. The existing constraint-set lemma also allows Lipschitz data, so it does not become redundant.
- *Proposal:* Add it now or schedule it as the first item of M24, where metric subregularity supplies the hypothesis (RW 6.14, 6.31).

**9. `hreg` is the right hypothesis, but its supplier is not mentioned.**
- It has exactly the shape of `exists_eq_and_norm_sub_le_of_surjective` in `LipschitzInverse.lean`, which feeds it unchanged (compiled). The docstring of `ClarkeLevelSet.lean` does not mention that file.
- The two files have nearly identical names, `exists_eq_and_norm_sub_le_of_*`, for results under different hypotheses.
- In Banach spaces `hreg` should be equivalent to surjectivity of `h'` (not formalized), so its extra generality lies in incomplete spaces. The docstring should say so.

**10. Results of the three usability tests** (all compiled):

| Test | Result | What was awkward |
|---|---|---|
| (i) `{\|x₁\| + \|x₂\| ≤ 1}` at `(1, 0)` | `T = {v₁ + \|v₂\| ≤ 0}`, `N = {\|ξ₂\| ≤ ξ₁}` through four linear inequalities, about 45 lines | Almost all of it is arithmetic with the four signs. The library part is one call to `clarkeNormalConeDual_inequalities_of_hasStrictFDerivAt`. |
| (ii) sphere ∩ half-space, `a ∉ ℝx` | Tangent cone as an equality, normal cone as the inclusion in `{r a + s x, r ≥ 0}`, about 45 lines | `clarkeNormalCone_sphere` gives vectors, while the inequality theorem wants functionals. A dual version is missing. A single constraint must be written as a family over `Unit`. |
| (iii) KKT from `0 ∈ ∂f + N` | 6 lines; the multiplier conditions have the form of package B | Nothing is missing. It needs `[CompleteSpace E]` only because of finding 5. |

*Proposal:* Add a dual form of the sphere's normal cone, and a version of the inequality theorems for one function on a set `C`. The present one-function theorems have no `C`.

**11. Names for M24 and M25.**
- Fréchet and limiting normals have no names of their own, which leads to `mem_limitingSubdifferential_convexIndicator_iff_…`. M24 will state dozens of results about them. Introduce the abbreviations before M24 starts, because renaming later costs more.
- Also missing for M24: normals of a product set. `mem_limitingSubdifferential_prod_iff` exists for functions, but it asks for lower semicontinuity.
- M25 needs coderivatives as normals to graphs, and therefore both of the above.
- The names that exist agree with packages A and B.

### Record and documentation

**12. Three citations are indexed as if the declaration stated the result.** Confirmed by running the citation parser of `site/book_index.py`: each counts as a first-sentence citation without a tag.

| Declaration | Wording now | Suggested wording |
|---|---|---|
| `eventually_clarkeDeriv_infDist_nonpos` | "The key step for" 2.5.8 | "The key step in the proof of" |
| `posTangentConeAt_preimage` | "more general than the formula for tangent vectors in" RW 6.7 | "more general than part of", then check the tag |
| `perpendicularLimits` | "the vectors in" 2.5.6 | "in the sense of" |

**13. The description of other libraries is incomplete.**
- PaperLib also has RW 6.28 (a), in `ProximalNormalExt.lean`. Its `DistanceSubdiff.lean` has RW 8.53 off the set and the Fréchet formula on it.
- OptimizationDynamics also has KKT conditions for mixed equations and inequalities in normed spaces, in `ClarkeEqIneq.lean`.
- *Proposal:* Add one sentence for each. "Statements read, nothing adapted" is fair: the proofs I compared use different methods, and I see no attribution due beyond the citations.

**14. `perpendicularLimits` is nonempty away from the closure.**
- *Evidence:* For `C = {0}` and `x ≠ 0` it contains `‖x‖⁻¹ • x` (compiled). The library's other cones are empty there. No theorem is affected, since they all assume `x ∈ C` or `x ∈ closure C`.
- *Proposal:* One sentence in the docstring. Changing the definition is not needed.

**15. Small points.**
- Inactive `g i` need only be continuous at `x`, but `hg` asks for a Lipschitz condition for every `i` in the tangent theorems. Mention it or weaken it.
- Clarke 2.5.7 has `x ∈ cl C`; the library has `x ∈ C`, forced by its normal cone. Say so.
- Corollary 2 to 2.9.8 has two separate conditions in the book and one in the library. They are equivalent by 2.4.8, which deserves a sentence.
- The docstring of the private `exists_isClosed_inter` promises a closed set `D` agreeing with `C`. The statement says that `C ∩ W` is closed.

### Size

**16. The length is mostly justified, but some parts are repeated or misplaced.** I estimate 100–200 lines could go.
- *Repeated:* the forward halves of `clarkeTangentCone_epigraph` and `posTangentConeAt_epigraph` share about 15 lines almost verbatim. Extract the estimate "if `f(y + t w) ≤ f y + t s'` and `s' + K‖w − v‖ < c`, then the quotient at `v` is at most `c`".
- *Repeated:* the final norm estimate occurs in both proofs named in finding 8.
- *Misplaced:*
  - `tendsto_add_smul_prod` and `mem_posTangentConeAt_iff_frequently` belong in `ClarkeTangentCone.lean`.
  - `exists_add_eq_of_forall_inter_nonpos` is pure convex analysis about polars of intersections and belongs with the polar cones.
  - `surjective_pi_of_linearIndependent` is linear algebra.
  - The Lyusternik–Graves section (lines 103–210 of `ClarkeLevelSet.lean`) belongs next to `LipschitzInverse.lean`, which would also settle the naming in finding 9.
- *Proposal:* Leave the moves to the docking pass.

## Checked and found correct

- **Clarke 1983**, against the text: 2.4.7 with Corollaries 1 and 2, 2.4.8 and 2.4.9 with their corollaries, 2.5.6, 2.5.7, 2.5.8 with Corollaries 1 and 2, and Corollaries 2 and 3 to 2.9.8. Hypotheses, point of evaluation and inclusion or equality are right, apart from the findings above.
- **Rockafellar–Wets**, against the text: 6.3, the tangent formula of 6.7, 6.28, (a) ⇔ (b) of 6.29, 6.32, 6.38 (a), and 8.53 as far as stated. 6.42 is not claimed.
- **`hypertangentCone` in edge cases** (compiled): the empty set; an isolated point in a nontrivial space, where there are none; dimension 0, where the cone of `{x}` is everything and `perpendicularLimits` is empty.
- **The slip in the proof of 2.5.8 is real.** I read pp. 67–68 on the rendered pages and p. 69 in the text extraction. The bound (4) is for the fixed direction `v`, while the last integrand has the varying direction `w`. The repair in FINDINGS works, and the entry says that the theorem itself is correct.
- **Other libraries:** code searches in formal-papers for the closed convex hull formula and the epigraph statement found nothing, which agrees with the "we found no …" sentences.
- **Packages A, B and D fit together:** test (iii) needs no conversion lemma.

## Not checked

- I did not run the full build, axiom check, vacuity scan, `NonVacuity.lean`, examples, site check or con-leche.
- The claims about ReasBook and optlib, and the Mathlib search recorded in ROADMAP.
- The three other libraries beyond the files I read, at one commit each.
- The arguments marked "not formalized" in findings 4, 5 and 9.
- Equality of the normal cone in test (ii); I proved only the inclusion.
- Overlap of the new prose with the books: I did not run `tools/text_overlap.py`.
- As instructed, I did not read the other review of this package.
