### Verdict on Soundness and Vacuity

**No Lean statement in commit `56506ae` is false or vacuous.**

All definitions (`IsEssentiallySmooth`, `IsEssentiallyStrictlyConvex`, `IsLegendre`, `IsCofinite`) accurately capture Rockafellar's Section 26 / Section 13 notions in the library's `EReal` setting, including in dimension `0`, for improper functions, and for domains with empty interior. All examples and conjugates recompute cleanly:
- **Negative entropy** `x log x` on `[0, ∞)` (domain `[0, ∞)`, interior `(0, ∞)`): conjugate `exp (u - 1)` on `ℝ`; separable sum `∑ i, x i log (x i)` on `{x | ∀ i, 0 ≤ x i}` has conjugate `∑ i, exp (u i - 1)` on `univ`.
- **Burg entropy** `-log x` on `(0, ∞)` (domain `(0, ∞)`, interior `(0, ∞)`): conjugate `-1 - log (-u)` for `u < 0` and `⊤` for `u ≥ 0` (domain `(-∞, 0)`).
- **Separable sums** `∑ i, f i (x i)` on `EuclideanSpace ℝ ι`: domain `{x | ∀ i, x i ∈ dom (f i)}`, subdifferential is the coordinatewise product, and for proper `f i` the conjugate is `∑ i, (f i)* (u i)` (also for empty `ι`).
- **Homeomorphism of Theorem 26.5** (`IsLegendre.gradientHomeomorph`): `OpenPartialHomeomorph H H` with `toFun = ∇ (fun y ↦ (f y).toReal)`, `invFun = ∇ (fun u ↦ (f* u).toReal)`, `source = interior (effectiveDomain f)`, `target = interior (effectiveDomain (fenchelConjugate f))`, and valid `@[simp]` lemmas.

---

### Findings

1. **Redundant `IsProper f` hypothesis in Theorem 26.3**
   - **Location**: [EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean#L879-L895), `ConvexFun.isEssentiallySmooth_fenchelConjugate_iff` and `ConvexFun.isEssentiallyStrictlyConvex_fenchelConjugate_iff`
   - **Severity**: missing generality or API
   - **What is wrong**: Both equivalences assume `(hp : IsProper f)`, even though both `IsEssentiallySmooth` and `IsEssentiallyStrictlyConvex` already include `IsProper` as a field and `IsProper.of_fenchelConjugate` transfers properness from `f*` to `f`. When `¬ IsProper f`, both sides of each `↔` are false, so `hp` is redundant. This is inconsistent with `ConvexFun.isLegendre_fenchelConjugate_iff` in [LegendreFunction.lean](ConvexAnalysis/LegendreFunction.lean#L241-L247), which already drops `hp` by the same observation, and with `DESIGN.md` section 5 ("Properness is not assumed where another hypothesis implies it"). (By contrast, `hp` *is* genuinely needed in `isEssentiallySmooth_iff_forall_subsingleton`, `isEssentiallyStrictlyConvex_iff_forall_subsingleton`, `forall_subsingleton_and_iff`, `isLegendre_iff_forall_subsingleton`, and `IsEssentiallySmooth.infimalConvolution`.)
   - **Concrete fix**: Drop `(hp : IsProper f)` from both theorems and handle `¬ IsProper f` via `by_cases hp : IsProper f` and `iff_of_false (fun h ↦ hp (IsProper.of_fenchelConjugate h.isProper)) (fun h ↦ hp h.isProper)`.

2. **Duplicate closed-graph lemma with redundant `IsProper f` hypothesis**
   - **Location**: [EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean#L434-L465), `hasSubgradientAt_of_tendsto`
   - **Severity**: missing generality or API / proof simplification
   - **What is wrong**: Two issues: (a) `hp : IsProper f` is redundant because `[l.NeBot]` and `h : ∀ᶠ i in l, HasSubgradientAt f (w i) (y i)` already imply `IsProper f` via `h.exists.choose_spec.isProper`; (b) the 30-line proof duplicates `hasSubgradientAt_of_tendsto_hasEpsSubgradientAt` in [DCProgramming.lean](ConvexAnalysis/DCProgramming.lean#L489-L525) (which does not take `IsProper f` and specializes to `hasSubgradientAt_of_tendsto` at `ε = 0`). `EssentiallySmooth.lean` already imports `EpsSubdifferential.lean`.
   - **Concrete fix**: Move `hasSubgradientAt_of_tendsto_hasEpsSubgradientAt` to `EpsSubdifferential.lean` (or drop `hp` in `hasSubgradientAt_of_tendsto`) and prove `hasSubgradientAt_of_tendsto` without `hp` as a one-line specialization at `ε = fun _ ↦ 0`.

3. **Other redundant `IsProper f` hypotheses in `EssentiallySmooth.lean`**
   - **Location**: [EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean#L426-L429), `ConvexFun.setOf_mem_subdifferential_eq`; [EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean#L651-L667), `ConvexFun.exists_eventually_norm_le_of_mem_interior`; [EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean#L672-L691), `ConvexFun.eventually_forall_norm_sub_lt`
   - **Severity**: missing generality or API
   - **What is wrong**:
     - In `ConvexFun.setOf_mem_subdifferential_eq`: `hp : IsProper f` is unnecessary even without `hbot : ∀ x, f x ≠ ⊥`. If `∃ z, f z = ⊥`, then `subdifferential f x = ∅` for all `x` (by `HasSubgradientAt.isProper`) and `fenchelConjugate f ≡ ⊤` (by `fenchelConjugate_eq_top_of_eq_bot`), so `subdifferential (fenchelConjugate f) u = ∅` as well.
     - In `exists_eventually_norm_le_of_mem_interior` and `eventually_forall_norm_sub_lt`: if `¬ IsProper f`, then `subdifferential f y = ∅` for every `y`, so the universally quantified conclusion over `v ∈ subdifferential f y` holds trivially (with `R = 0`).
   - **Concrete fix**: Remove `hp : IsProper f` from `setOf_mem_subdifferential_eq` (branching on `∀ x, f x ≠ ⊥`) and optionally from `exists_eventually_norm_le_of_mem_interior` and `eventually_forall_norm_sub_lt` (branching on `IsProper f`).

4. **Usability of mirror-step API for non-Euclidean proximal gradient methods with a Legendre kernel**
   - **Location**: [LegendreFunction.lean](ConvexAnalysis/LegendreFunction.lean#L414-L459), `IsEssentiallySmooth.existsUnique_isMirrorStep` and `IsEssentiallySmooth.exists_forall_isMirrorStep`
   - **Severity**: missing generality or API
   - **What is wrong**: For [Beck, Section 10.9] (where `ω` is `σ`-strongly convex on `dom g` with `σ > 0`), both theorems are directly usable: a Legendre kernel supplies `IsEssentiallySmooth` and `LowerSemicontinuous`, and `hω.differentiableAt` gives `HasFDerivAt` at every iterate. However, for **relative smoothness** (Bauschke–Bolte–Teboulle 2017, mentioned in `ROADMAP.md` M21-B), standard Legendre kernels such as the Burg entropy `-∑ log x i` on `(0, ∞)ⁿ` and the negative entropy on `[0, ∞)ⁿ` are **not** strongly convex on their domains, so `existsUnique_isMirrorStep` cannot be applied due to `hw : StrongConvexOn (effectiveDomain g) σ ...` (`σ > 0`). In addition, there is no closed-form mirror-step lemma for a Legendre kernel in the unconstrained / `g = 0` case (`x' = ∇ω* (∇ω x - t a)` whenever `∇ω x - t a ∈ int (dom ω*)`), which needs no strong convexity at all.
   - **Concrete fix**: Keep the existing Beck-style wrappers, and (either here or at the start of M21-B) add (a) a Legendre unconstrained step lemma characterizing `IsMirrorStep (effectiveDomain ω) 0 (fderiv ...) t (innerSL ℝ a) x (∇ω* (∇ω x - t • a))` when `∇ω x - t • a ∈ interior (effectiveDomain ω*)`, and (b) an existence/uniqueness lemma for `IsLegendre ω` where coercivity (e.g., `IsCofinite` / bounded sublevel sets of `ω + t (a + g)`) replaces `StrongConvexOn` and `IsEssentiallyStrictlyConvex` provides uniqueness.

5. **Redundant `hF` hypothesis in `IsEssentiallySmooth.gradient_sum_apply_euclideanSpace` and missing separable-sum closure lemmas**
   - **Location**: [LegendreExamples.lean](ConvexAnalysis/LegendreExamples.lean#L159-L186), `IsEssentiallySmooth.gradient_sum_apply_euclideanSpace`
   - **Severity**: missing generality or API
   - **What is wrong**: `IsEssentiallySmooth.gradient_sum_apply_euclideanSpace` asks the caller to supply both `(hf : ∀ i, IsEssentiallySmooth (f i))` and `(hF : IsEssentiallySmooth fun y ↦ ∑ i, f i (y i))`. In fact, a finite separable sum of essentially smooth functions on `ℝ` is always essentially smooth on `EuclideanSpace ℝ ι` (without lower semicontinuity, by the same coordinate projection argument used in `isEssentiallySmooth_orthantEntropy`), and a finite separable sum of essentially strictly convex functions is always essentially strictly convex (in four lines via `isEssentiallyStrictlyConvex_iff_forall_subsingleton` and `hasSubgradientAt_sum_apply_euclideanSpace_iff`).
   - **Concrete fix**: Add `IsEssentiallySmooth.sum_apply_euclideanSpace` and `IsEssentiallyStrictlyConvex.sum_apply_euclideanSpace` alongside `IsLegendre.sum_apply_euclideanSpace`, and remove the redundant `hF` parameter from `IsEssentiallySmooth.gradient_sum_apply_euclideanSpace`.

6. **Dead code (`have hmono`) in the proof of Lemma 26.2**
   - **Location**: [EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean#L298-L310), `ConvexFun.tendsto_norm_fderiv_atTop_iff`
   - **Severity**: proof simplification
   - **What is wrong**: The 12-line local lemma `have hmono` (monotonicity of directional slopes along the segment) is proved and never used anywhere in the rest of the proof.
   - **Concrete fix**: Delete lines 298–310.

7. **Inaccurate remark on properness and dimension `0` in Implementation notes**
   - **Location**: [EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean#L62-L64), module docstring
   - **Severity**: documentation
   - **What is wrong**: The docstring states: *"Properness matters: `(⊥ : EReal).toReal = 0`, so the constant `⊥` on a space of dimension `0` would satisfy the other conditions."* In fact, the constant `⊥` has `effectiveDomain ⊥ = univ`, `interior univ = univ` (nonempty), `frontier univ = ∅`, and `(⊥ : EReal).toReal = 0`, so it would satisfy all the other conditions of `IsEssentiallySmooth` (and of `IsEssentiallyStrictlyConvex`, since `subdifferential ⊥ x = ∅`) on **every** normed space, not only in dimension `0`.
   - **Concrete fix**: Change *"so the constant `⊥` on a space of dimension `0` would satisfy the other conditions"* to *"so the constant `⊥` would satisfy the other conditions on every space"*.

8. **Minor docstring / API mismatches in `LegendreFunction.lean` and `LegendreExamples.lean`**
   - **Location**:
     - [LegendreFunction.lean](ConvexAnalysis/LegendreFunction.lean#L358-L369), `ConvexFun.bregmanDist_eq_add_fenchelConjugate_sub`
     - [LegendreFunction.lean](ConvexAnalysis/LegendreFunction.lean#L527-L536), `exists_fenchelConjugate_eq_coe_of_isCofinite`
     - [LegendreExamples.lean](ConvexAnalysis/LegendreExamples.lean#L463-L491), Burg entropy conjugate lemmas
   - **Severity**: documentation / missing generality or API
   - **What is wrong**:
     - The docstring of `ConvexFun.bregmanDist_eq_add_fenchelConjugate_sub` states the formula *"for a proper convex `f`, `x ∈ dom f` and an interior point `y`..."*, whereas the Lean statement takes an arbitrary `x : H` (using `(f x).toReal`). The Fenchel–Young gap interpretation is what needs `x ∈ dom f`.
     - `exists_fenchelConjugate_eq_coe_of_isCofinite` states inverse gradients (`∀ x, ∇ ψ (∇ φ x) = x` and `∀ u, ∇ φ (∇ ψ u) = u`) but does not state continuity of `∇ φ` and `∇ ψ` (or bundle `∇ φ` as a `Homeomorph H H`), whereas [R, Theorem 26.6] concludes that `∇ φ` is a homeomorphism of `ℝⁿ` onto itself *(exact wording of [R, Theorem 26.6] unverified without the book)*.
     - Unlike `entropyReal` (which has `fenchelConjugate_sum_entropyReal`), `burgReal` lacks `effectiveDomain_fenchelConjugate_burgReal` (which had to be proved ad hoc in [verify/NonVacuity.lean](verify/NonVacuity.lean#L16614-L16616)) and `fenchelConjugate_sum_burgReal`.
   - **Concrete fix**: Clarify in `bregmanDist_eq_add_fenchelConjugate_sub`'s docstring that the identity holds for all `x` (with `(f x).toReal`) and equals the Fenchel–Young gap when `x ∈ dom f`; optionally add `Continuous (∇ φ) ∧ Continuous (∇ ψ)` (or a `Homeomorph H H` lemma) to Theorem 26.6, and add `effectiveDomain_fenchelConjugate_burgReal : effectiveDomain (fenchelConjugate burgReal) = Iio 0`.

9. **Unverified book-dependent items (citations, exact printed hypotheses, and copyright overlap)**
   - **Location**: Citations across [EssentiallySmooth.lean](ConvexAnalysis/EssentiallySmooth.lean), [LegendreFunction.lean](ConvexAnalysis/LegendreFunction.lean), [LegendreExamples.lean](ConvexAnalysis/LegendreExamples.lean), [FINDINGS.md](FINDINGS.md#L953-L960), [ROADMAP.md](ROADMAP.md#L4827-L4850), and [docs/references.bib](docs/references.bib#L89-L98)
   - **Severity**: citation / documentation (unverified)
   - **What is unverified**: Without the printed reference texts or network access, the following could not be checked directly against their sources:
     - Exact theorem/lemma/corollary/example numbers and printed hypotheses in [R] (Theorem 11.6, Corollary 13.3.1, Corollary 23.5.1, Theorem 24.4, Corollary 24.5.1, Theorem 24.7, Theorem 25.1, Theorem 25.5, Theorems 26.1, 26.3–26.6, Lemmas 26.2, 26.7, Corollaries 26.3.1–26.3.3, 26.4.1 — in particular whether [R, Corollary 26.3.2] is stated for `m` summands rather than two, in which case `IsEssentiallySmooth.infimalConvolution` should be tagged `special case of`, and whether the claims in `FINDINGS.md` about the printed hypotheses of Theorems 26.1 and 26.4 and Lemma 26.2 match the book verbatim);
     - Exact numbering in [BC] (Example 13.2 (iii) and (v), Proposition 13.30, Proposition 16.9, Corollary 16.30);
     - Crossref bibliographic metadata for `BauschkeBorweinCombettes2001` in `docs/references.bib`;
     - Automated text-overlap check (`tools/text_overlap.py`) against extracted reference texts (by inspection of the prose, no passage appears copied or closely paraphrased, and all proofs and docstrings read as original).
   - **Concrete fix**: Spot-check the [R] and [BC] numbers above (especially whether [R, Corollary 26.3.2] is `m`-ary) and run `tools/text_overlap.py` at the milestone check.
