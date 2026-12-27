# Review of M26-A

Commit 7df4799. I found no false or vacuous statement and no error in a proof. The findings concern the comparison with other projects (1, 2), lemmas that B needs (3), the citation index (4), and smaller gaps and wording.

## Findings

**1. The comparison with PaperLib is incomplete, and partly wrong (medium; prose).** `ClarkeTangentCone.lean` and `ClarkeNormalCone.lean`, Implementation notes; `ROADMAP.md`, item A.

The sentences "Among these statements we did not find …" cover only three files. At the same commit a83cc06 a fourth file, `ClarkeNormalCalculus.lean`, continues the neighborhood version. `research/m26/survey.md` and the brief of package D both name this file.

- **Wrong place.** The text credits `BanachClarke` and `HilbertClarke` together with convexity, closedness, the contingent inclusion and convex sets. In `HilbertClarke` the neighborhood cone has only closedness and the convex-set results. Its sums, multiples, convexity and interior points are in `ClarkeNormalCalculus`.
- **Distance function.** `clarkeGradSubdiff_infDist_subset_clarkeNormalCone` (proper inner product spaces, closed nonempty sets) proves `∂_C d x ⊆ N_C x`. Its proof contains the hard half of the equivalence of the two definitions, by the same replacement of base points.
- **Polarity.** `BanachClarke` has the bipolar theorem for closed convex cones, `mem_of_forall_mem_dualPolarCone_nonpos`. It applies it to the tangent cone inside a proof. "We did not find … the polar of the normal cone" is right for a named statement only.
- **Products.** `HilbertClarke` has the product rule for the convex normal cone (`convexNormalCone_prodLp`), not for Clarke's.
- **Sequences.** `formal-papers-2025`, arXiv 2504.02986, `Optimality.lean`, defines the cone by sequences in `ℝⁿ`. It proves the equivalence with the neighborhood form (`mem_clarkeTangentCone_iff_eventually`).

*Proposal:* name `ClarkeNormalCalculus` and the 2504.02986 file, and assign the results to the right files. Keep "not found" only for the full equivalence with the distance function in normed spaces, the weak-* closure formula, and products of Clarke's cones.

**2. `ExactPenalization.lean` does not mention an existing Lean proof of the same local result (medium; prose).**

The module docstring speaks only of Mathlib. PaperLib, `DirectionalLipschitz.lean`, has `IsLocallyLipschitzWithAt.isLocalMin_add_mul_infDist`. This is the direction "local minimizer over `C` ⇒ local minimizer of `f + k d`" of `isLocalMin_add_mul_infDist_iff`, for every `k ≥ K`, any `C`, in seminormed groups. The same argument is inlined in the stationarity theorems of `BanachClarke` and `HilbertClarke`. That file also has hypertangents (`IsClarkeHypertangentAt`), which D should compare with.

*Proposal:* add a sentence. What I did not find there: the global form on `S`, the second part of Proposition 2.4.3, pseudometric spaces, and residuals with an error bound.

**3. B needs two locality lemmas that do not exist (medium; API).**

The brief of B says that closedness of `C` near `x` suffices. Ekeland's principle is then applied to `C ∩ closedBall x r`, so the penalty contains `infDist · (C ∩ U)`, while the conclusion is stated with `infDist · C`. Missing are:

- `(infDist · (C ∩ U)) =ᶠ[𝓝 x] (infDist · C)` for `x ∈ closure C`, `U ∈ 𝓝 x`. I proved it in scratch in about 20 lines, in pseudometric spaces.
- `clarkeDeriv f x v = clarkeDeriv g x v` for `f =ᶠ[𝓝 x] g`, and the same for `clarkeSubdifferentialDual`. The library has no congruence lemma for either.

*Proposal:* add the first to `ExactPenalization.lean` and the second to `ClarkeDeriv.lean` and `ClarkeBanach.lean`, now or as item 0 of B. C needs them too.

**4. "The remark after …, an unnumbered corollary there" is not a good tag (minor to medium; index).**

I ran the index. Six declarations get "nearby remark", which the page explains as "about the text next to the result". Four of them state a corollary that Clarke proves, among them the stationarity condition, a main result of this package. The phrase also contradicts itself.

*Proposal:* a tag "corollary" for the phrase "the corollary to". It must stand in `TAGS` before "special case" and "step", because the first match wins. Add the phrase to `AGENTS.md` and a case to `site/test_book_index.py`.

Decide the numbered case at the same time. `[Clarke, Theorem 2.4.7, Corollary 1]` is parsed as two results, Theorem 2.4.7 and a separate "Corollary 1". The corollaries of 2.4.7, 2.5.8, 2.9.8 and 6.5.2, which C and D cite, would all fall into one row. "Corollary 1 to [Clarke, Theorem 2.4.7][Clarke]" with the new tag avoids this without a parser change.

**5. The corollary to Proposition 2.4.4 is missing and not listed as left out (minor).**

Clarke states: for convex `C`, `v ∈ T_C x` if and only if `d°(x; v) = d'(x; v) = 0`. The library has the part with `d°` for all sets, but not the one-sided derivative at the fixed base point. In scratch I proved, for convex `C` and `x ∈ closure C`,

`v ∈ clarkeTangentCone C x ↔ Tendsto (fun t ↦ infDist (x + t • v) C / t) (𝓝[>] 0) (𝓝 0)`

in about 20 lines. *Proposal:* add it, or list it under *Left out*. `Convex.clarkeRegularSetAt` should also cite the sentence after Definition 2.4.6, which states exactly this.

**6. The bound on the normal vector is presented as a gain, but it is automatic (minor; prose).** `ClarkeNormalCone.lean`, module docstring ("which bounds the normal vector") and `IsLocalMinOn.zero_mem_clarkeSubdifferentialDual_add_smul_infDist` ("So there is a normal functional of norm at most `K`").

In `0 = ξ + η` with `ξ ∈ ∂_C f x`, `‖η‖ = ‖ξ‖ ≤ K` already follows from `norm_le_of_mem_clarkeSubdifferentialDual`. The real content is that `-ξ` lies in `k ∂_C d x` itself, not only in the weak-* closure of the cone. *Proposal:* say that.

**7. Usability: the curved examples are long (minor).** All tasks were solved with the public API. Lengths in lines, statement included:

| Task | Lines | Remark |
|---|---|---|
| Half-space at a boundary point | about 14 | fine |
| Unit ball at a boundary point | about 39 | strict directions first, then closedness |
| Unit sphere | about 58 | `⊇` through `mem_clarkeTangentCone_iff_tendsto_infDist_div` and a retraction |
| Linear function over the sphere | about 10 | after the sphere |
| Linear function over `x₁ x₂ = 0`, at `0` | 3 to 5 | `clarkeNormalCone_axes`; no information there, as expected |
| Penalty `K max (‖y‖ - 1) 0` over the unit ball | about 16 | almost all of it is the error bound |

What would help, in this order:

- **Level sets.** `{y | h y = 0}` with `h` strictly differentiable and `h'` surjective: tangent cone `ker h'`. The sphere is the standard example of a nonconvex set, and no brief from B to E contains this. D has only sublevel sets, for which the hypothesis `0 ∉ ∂_C f x` fails for `|h|`. OptimizationDynamics has one inclusion (`ker_subset_distClarkeTangentCone_eqSet`). I suggest adding it to D, item 1.
- **Convex sets.** For `x ∈ C`, `x + v ∈ C → v ∈ clarkeTangentCone C x`. Now one writes `Convex.sub_mem_clarkeTangentCone` and rewrites `x + v - x`.
- **Whole space.** `clarkeNormalConeDual_univ` and `clarkeNormalCone_univ` as `simp` lemmas. `simp` makes no progress on the first, although `clarkeTangentCone_univ` is a `simp` lemma. B uses `C = univ` for the Mangasarian–Fromovitz condition.
- **Translations.** Only linear isomorphisms are covered.

**8. Hilbert versions that B will want (minor).**

`∂_C d x ⊆ N_C x` and its nonnegative multiples exist only in the dual. The Hilbert version is proved inline at the end of `clarkeNormalCone_eq_closure`. State it as a lemma and use it there. The Lipschitz bound for `k • infDist · C`, also inline, will be needed again in B and C.

**9. Small points.**

- `clarkeTangentCone`, docstring: "In `ℝⁿ` it is the regular tangent cone of [RW, Definition 6.25]" holds for `x ∈ C`. RW define it only there; add this.
- [RW, Theorem 6.26] also says that regular tangent vectors are derivable. This follows from `exists_seq_of_mem_clarkeTangentCone` with `y n = x`. ROADMAP lists only the lower limit as left out; mention this part as well.
- `isMinOn_add_mul_infDist_iff` assumes `IsClosed C`. Closedness relative to `S` is enough, since `mem_closure_of_isMinOn_add_mul_infDist` gives `y ∈ closure C` and `y ∈ S`. Optional.

## Answers to the specific questions

- **Attribution.** "Nothing was adapted" is fair, and no attribution in the file headers is due.
  - *Tangent cone:* PaperLib gets sums from the subadditivity of `d°`, or from norms with explicit radii. Here it is one filter argument without a norm. Closedness, convex sets and the contingent inclusion also go different ways.
  - *Penalization:* PaperLib uses an explicit `δ = min (r/3) (ε/(K+1))`; here it is a limit `e ↓ dist (y, C)`.
  - *What agrees:* the scaling step `u / ξ v` after Hahn–Banach and the one-line convexity proof. Both are standard.
  - I can compare only the texts, not confirm what was read. Findings 1 and 2 concern completeness, not origin.
- **FINDINGS entry.** Not writing one is right. Clarke says himself that he does not assume `C` closed, and his proofs in this section do not use completeness. `x ∈ closure C` instead of `x ∈ C` is a convention. The second part of Proposition 2.4.3 without a minimizer over `C` is a small gain, and the docstring records it. I found no error in the passages from 2.4.1 to 2.4.6.
- **The other packages.**
  - *B:* the core step works as planned. From a local minimizer over `C` of `F + σ ‖· - u‖`, `isLocalMin_add_mul_infDist_iff` and `clarkeDeriv_nonneg_of_isLocalMin` give `0 ≤ clarkeDeriv (F + σ ‖· - u‖ + k infDist · C) u v` in a few lines. Missing: findings 3, 7 (`univ`) and 8.
  - *C:* products with `univ` for the problem in `(y, p, q)` are covered. Missing: finding 3.
  - *D:* the dual product rule covers epigraphs in `E × ℝ`. Missing: level sets, and the comparison with PaperLib's hypertangents.
  - *E:* needs nothing from A.

## Checked and found correct

- **Definition and descriptions, in Lean:**
  - `C = ∅`: the cone is empty, although `d° = 0` there, so the guard is needed.
  - `C` the whole space, dense `C`, dimension 0, and isolated points (`{0}`).
  - `C = (0, ∞)` at `0 ∉ C`: tangent cone `[0, ∞)`, normal cone empty.
  - `C = {0} ∪ {1/n}` at `0`: tangent cone `{0}`, through the sequence form.
- **Statements against the source:** Propositions 2.4.2 to 2.4.4, Theorem 2.4.5, Definition 2.4.6, and the corollaries to 2.4.3 and 2.4.5. Constants (`k ≥ K`, `k > K`) and the direction of all inequalities are right.
- **Proposition 2.4.1** is Mathlib's `lipschitz_infDist_pt` and needs no statement here.
- **Hoffman corollary:** the constant is chosen before `b`, `d` and `f`, as the docstring says.
- **Other claims in the docstrings:** the counterexample `{0, 1} ⊆ ℝ`, the comparison with `IsLocalMinOn.isLocalMin_l1Penalty`, and the use of completeness only in the last Hilbert section.
- **Checks run:** `verify/Axioms.lean`, `verify/NonVacuity.lean` with warnings as errors, and `verify/check_sources.sh` all pass. `tools/text_overlap.py` against Clarke and RW has no hit in the three new files.
- **Mathlib:** a search of its pull requests for "Clarke", and of the open ones for "tangent cone", showed nothing relevant.

## Not checked

- `verify/Vacuity.lean`, con-leche, the website build and a full rebuild. I used the existing build.
- Formulas on rendered pages. I read the text extraction, which was legible for the results compared.
- Whether PaperLib and OptimizationDynamics compile, and their files beyond those named here.
- The proofs planned for B to E, beyond the core step of B.
