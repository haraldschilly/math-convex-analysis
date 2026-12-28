**Verdict on correctness and vacuity:** **No Lean statement in commit `16096df` is false or vacuous.** The definitions (`hypertangentCone`, `perpendicularLimits`), the guard `x ∈ closure C` in `hypertangentCone`, the use of `limitingSubdifferential (convexIndicator C) x` and `frechetSubdifferential (convexIndicator C) x` for limiting and Fréchet normals, the uniform metric-regularity hypothesis `hreg` for preimages, the counterexamples, and the `verify/NonVacuity.lean` applications are all mathematically sound and well-matched to the rest of the library.

Below is a brief summary by focus area, followed by the numbered list of findings and the list of items left unverified against external books/repositories.

---

### Summary by focus area

1. **`ClarkeSublevelSet.lean`:** Complete and mathematically sharp (systems of inequalities on arbitrary `C` without completeness, one-function sublevel sets, epigraphs, regularity, both counterexamples). Minor issues: one redundant `hgx` hypothesis, missing Hilbert-space wrappers for systems/epigraphs, some generic declaration names, a citation placement/tag issue, and small proof duplications.
2. **`ClarkeLevelSet.lean`:** `hreg` is mathematically well chosen—uniform metric regularity of `h` near `(x, h x)` is genuinely what both inclusions of `clarkeTangentCone_preimage` and the `⊇` inclusion of `posTangentConeAt_preimage` need—and the Banach-space `_of_surjective` wrappers hide it cleanly. However, usability drops outside Banach spaces (no `_of_finiteDimensional` / `_of_rightInverse` preimage/level-set wrappers, no `posTangentConeAt_preimage_of_surjective`, no Hilbert-space `clarkeNormalCone` wrappers with the adjoint `h'†`, and `∃ m : ℝ` instead of `∃ m > 0` in the Lyusternik–Graves theorems). `exists_of_mem_clarkeNormalConeDual_constraintSet` also carries a redundant `hgx` hypothesis.
3. **`ClarkeHypertangent.lean`:** The guard `x ∈ closure C` in `hypertangentCone` matches `clarkeTangentCone` cleanly and prevents vacuous membership outside `closure C` while allowing `x ∈ closure C \ C` (with `zero_mem_hypertangentCone_iff` still forcing `C ∈ 𝓝 x`). Theorem 2.4.8, its corollary without norm bounds, Corollary 2 to 2.9.8, and the three sharpness counterexamples are strong and clean. Minor issues: `hx : x ∈ closure (C₁ ∩ C₂)` is actually derivable from `(clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty` in a TVS; two very generic top-level names; a few missing basic lemmas (`_of_notMem_closure`, translation, Hilbert version of `inter_interior_nonempty_iff`).
4. **`ClarkeConeGeometry.lean`:** `perpendicularLimits`, Clarke 2.5.6–2.5.8, and RW 6.28/6.38(a) are solid and clean; replacing the integral/Fubini step of 2.5.8 with `eventually_clarkeDeriv_infDist_nonpos` and Lebourg's MVT is particularly slick. The main gap is that both inclusions of the Fréchet subdifferential formula for `infDist · C` are proved, yet the equality theorem `frechetSubdifferential_infDist` is never stated even though `ROADMAP.md` claims "the first two formulas of [RW, Example 8.53]". Also minor missing Fréchet-normal helpers, one broken citation tag, and generic `*_eq_closure_convexHull` names.
5. **API & proofs:** Mostly consistent with `ClarkeTangentCone.lean`, `ClarkeNormalCone.lean`, `LimitingSubdifferential.lean`, and `ConstraintRegularity.lean`; specific naming, missing-lemma, and deduplication points are listed below.
6. **Documentation & `FINDINGS.md`:** High quality overall; a few citation-tag mismatches with `site/book_index.py`, one slight overstatement in `FINDINGS.md` (Corollary 2 to 2.4.7 on arbitrary `C`), and the `ROADMAP.md` claim about the first two formulas of RW Example 8.53.

---

### Numbered findings

1. **Missing equality theorem for Fréchet subdifferential of `infDist · C` (and overclaim in `ROADMAP.md`)**
   - **Location:** [ClarkeConeGeometry.lean](ConvexAnalysis/ClarkeConeGeometry.lean#L372-L427) (`mem_frechetSubdifferential_convexIndicator_of_infDist`, `hasFrechetSubgradientAt_infDist`), [ROADMAP.md](ROADMAP.md#L5582)
   - **Severity:** missing generality or API / documentation
   - **What is wrong:** `ROADMAP.md` states that `ClarkeConeGeometry.lean` proves "the first two formulas of [RW, Example 8.53]". The file proves `limitingSubdifferential_infDist` (`∂_L d_C(x) = ∂_L ι_C(x) ∩ closedBall 0 1`), and proves both ingredients of the Fréchet formula (`mem_frechetSubdifferential_convexIndicator_of_infDist` at `y = p = x` plus `‖u‖ ≤ 1`, and `hasFrechetSubgradientAt_infDist`), but never states the combined equality theorem `frechetSubdifferential (fun y ↦ (infDist y C : EReal)) x = frechetSubdifferential (convexIndicator C) x ∩ closedBall 0 1` (which holds in every inner product space and for every set `C`, without completeness or local closedness).
   - **Concrete fix:** Add `theorem frechetSubdifferential_infDist (hx : x ∈ C) : frechetSubdifferential (fun y ↦ (infDist y C : EReal)) x = frechetSubdifferential (convexIndicator C) x ∩ closedBall 0 1` right after `hasFrechetSubgradientAt_infDist`, citing `part of [RW, Example 8.53][RW]`, and mention it in the module docstring.

2. **Redundant `hgx` hypothesis in normal-cone multiplier theorems**
   - **Location:** [ClarkeSublevelSet.lean](ConvexAnalysis/ClarkeSublevelSet.lean#L381) (`exists_of_mem_clarkeNormalConeDual_inequalities`), [ClarkeLevelSet.lean](ConvexAnalysis/ClarkeLevelSet.lean#L700) (`exists_of_mem_clarkeNormalConeDual_constraintSet`)
   - **Severity:** missing generality or API
   - **What is wrong:** Both theorems take `(hgx : ∀ i, g i x ≤ 0)` as an explicit hypothesis even though `hξ` already implies `x ∈ {y ∈ C | ...}` and hence `∀ i, g i x ≤ 0` (`hξ.1.2` in the first theorem, `hξ.1.2.1` in the second, where line 710 literally discards it via `obtain ⟨hx, -, hhx⟩ := hξ.1`). Neither theorem takes `hx : x ∈ C` or `hhx : ∀ j, h j x = 0` for exactly this reason, so keeping `hgx` is inconsistent and extra boilerplate for callers.
   - **Concrete fix:** Drop `(hgx : ∀ i, g i x ≤ 0)` from both signatures and extract `hgx` from `hξ.1` (updating the `verify/NonVacuity.lean` call site accordingly).

3. **Missing `m > 0` in the Lyusternik–Graves theorems**
   - **Location:** [ClarkeLevelSet.lean](ConvexAnalysis/ClarkeLevelSet.lean#L110-L198) (`exists_eq_and_norm_sub_le_of_hasStrictFDerivAt`, `exists_eq_and_norm_sub_le_of_rightInverse`, `exists_eq_and_norm_sub_le_of_finiteDimensional`)
   - **Severity:** missing generality or API
   - **What is wrong:** All three theorems conclude `∃ m : ℝ, ...` without `0 < m` (or `0 ≤ m`), even though the proofs construct `m = 2 * N > 0` unconditionally (even for subsingleton `F`). Compare `ConstraintRegularity.lean`, where every metric-regularity theorem returns `∃ m > 0, ...`. Without `0 < m`, callers have to introduce `max m 1` (as `eventually_exists_mem_preimage` itself had to do on line 253).
   - **Concrete fix:** Strengthen the conclusion of all three theorems to `∃ m > 0, ∀ᶠ p : E × F in 𝓝 (x, h x), ∃ z, h z = p.2 ∧ ‖z - p.1‖ ≤ m * ‖h p.1 - p.2‖`.

4. **Usability gaps in `ClarkeLevelSet.lean`: missing finite-dimensional/right-inverse wrappers, `posTangentConeAt_preimage_of_surjective`, and Hilbert-space normal-cone versions**
   - **Location:** [ClarkeLevelSet.lean](ConvexAnalysis/ClarkeLevelSet.lean#L361-L510) (`section Preimage`, `section Surjective`, `section ConstraintSet`)
   - **Severity:** missing generality or API
   - **What is wrong:**
     - `section Surjective` provides `clarkeTangentCone_preimage_of_surjective`, `clarkeRegularSetAt_preimage_iff_of_surjective`, and `clarkeNormalConeDual_preimage_of_surjective`, but omits `posTangentConeAt_preimage_of_surjective`.
     - All six `_of_surjective` / `_levelSet` wrappers require `[CompleteSpace E] [CompleteSpace F]`. A user on an incomplete normed space `E` with `[FiniteDimensional ℝ F]` (e.g. a single scalar equation `h : E → ℝ`) cannot call `clarkeTangentCone_levelSet` or `clarkeNormalConeDual_levelSet` and must either manually unpack both `hreg` and `hc` (as `clarkeNormalConeDual_equations` does on lines 560–572) or wrap `h` into `Unit → E → ℝ` (as `clarkeNormalCone_sphere` had to do on line 865).
     - Unlike `ClarkeSublevelSet.lean` and `ClarkeHypertangent.lean`, `ClarkeLevelSet.lean` provides no Hilbert-space (`clarkeNormalCone`) versions for preimages (`h'† '' clarkeNormalCone D (h x)`), level sets (`range h'†`), equations, or constraint sets (`clarkeNormalCone_sphere` is the only `clarkeNormalCone` theorem in the file).
   - **Concrete fix:** Add `posTangentConeAt_preimage_of_surjective`; add finite-dimensional (or right-inverse) convenience wrappers for preimages and level sets (or factor `clarkeNormalConeDual_preimage_of_rightInverse`); and add Hilbert-space (`clarkeNormalCone`) versions using `h'†` for preimages, level sets, and constraint sets (also consider Hilbert-space versions of `exists_of_mem_clarkeNormalConeDual_inequalities` and `clarkeNormalConeDual_inequalities_of_hasStrictFDerivAt` in `ClarkeSublevelSet.lean`, and of `inter_interior_nonempty_iff` in `ClarkeHypertangent.lean`).

5. **Redundant `hx : x ∈ closure (C₁ ∩ C₂)` in intersection theorems**
   - **Location:** [ClarkeHypertangent.lean](ConvexAnalysis/ClarkeHypertangent.lean#L465) (`inter_clarkeTangentCone_subset`), [ClarkeHypertangent.lean](ConvexAnalysis/ClarkeHypertangent.lean#L586) (`ClarkeRegularSetAt.inter`), [ClarkeConeGeometry.lean](ConvexAnalysis/ClarkeConeGeometry.lean#L1058) (`inter_clarkeTangentCone_subset_of_isComplete`)
   - **Severity:** missing generality or API
   - **What is wrong:** In any topological vector space (`[ContinuousSMul ℝ E] [IsTopologicalAddGroup E]`, already in scope for all three theorems), `(clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty` already implies `x ∈ closure (C₁ ∩ C₂)`: pick `v ∈ T_{C₁}(x) ∩ H_{C₂}(x)`, fix a small `t > 0`, pick `y₁ ∈ C₁` and `y₂ ∈ C₂` with `y₁ - x, x - y₂ ∈ t • W`, and step from `y₁` in a direction `w₁ ∈ v + W` into `C₁`; then `y₁ + t • w₁ = y₂ + t • (w₁ + t⁻¹ • (y₁ - y₂)) ∈ C₁ ∩ C₂` lies arbitrarily close to `x`. Thus callers who only know `x ∈ closure C₁` and `x ∈ closure C₂` (or who already have `hq`) do not need to prove `x ∈ closure (C₁ ∩ C₂)` separately.
   - **Concrete fix:** Prove `theorem mem_closure_inter_of_inter_hypertangentCone_nonempty (hq : (clarkeTangentCone C₁ x ∩ hypertangentCone C₂ x).Nonempty) : x ∈ closure (C₁ ∩ C₂)` and drop the redundant `hx` hypothesis from `inter_clarkeTangentCone_subset`, `ClarkeRegularSetAt.inter`, and `inter_clarkeTangentCone_subset_of_isComplete`.

6. **Overly generic declaration names in namespace `ConvexAnalysis`**
   - **Location:**
     - [ClarkeSublevelSet.lean](ConvexAnalysis/ClarkeSublevelSet.lean#L165) (`ClarkeRegularAt.clarkeDeriv_le_zero`), [L270](ConvexAnalysis/ClarkeSublevelSet.lean#L270) (`mem_posTangentConeAt_and_clarkeDeriv_le_of_mem`), [L606](ConvexAnalysis/ClarkeSublevelSet.lean#L606) (`ClarkeRegularAt.iUnion_smul_subset_clarkeNormalConeDual`)
     - [ClarkeHypertangent.lean](ConvexAnalysis/ClarkeHypertangent.lean#L557) (`setOf_forall_inter_nonpos_eq_add`), [L609](ConvexAnalysis/ClarkeHypertangent.lean#L609) (`inter_interior_nonempty_iff`)
     - [ClarkeConeGeometry.lean](ConvexAnalysis/ClarkeConeGeometry.lean#L673) (`clarkeNormalCone_eq_closure_convexHull`), [L700](ConvexAnalysis/ClarkeConeGeometry.lean#L700) (`clarkeNormalCone_eq_convexHull`), [L817](ConvexAnalysis/ClarkeConeGeometry.lean#L817) (`clarkeSubdifferential_infDist_eq_convexHull`)
   - **Severity:** missing generality or API
   - **What is wrong:** Several public theorems in `ConvexAnalysis` omit the main object from their names, risking collisions with M24/M25 or general convex-geometry lemmas:
     - `inter_interior_nonempty_iff` and `setOf_forall_inter_nonpos_eq_add` are specifically about `clarkeTangentCone` and `clarkeNormalConeDual`, not arbitrary sets/cones.
     - `ClarkeRegularAt.clarkeDeriv_le_zero` and `ClarkeRegularAt.iUnion_smul_subset_clarkeNormalConeDual` are specifically about `{y | f y ≤ f x}` (unlike `ClarkeRegularAt.clarkeTangentCone_sublevelSet` right next to them); `mem_posTangentConeAt_and_clarkeDeriv_le_of_mem` omits `_inequalities` (compare `mem_posTangentConeAt_and_of_mem_constraintSet`).
     - `clarkeNormalCone_eq_closure_convexHull`, `clarkeNormalCone_eq_convexHull`, and `clarkeSubdifferential_infDist_eq_convexHull` do not name what the hull is taken of (`limitingSubdifferential` vs `perpendicularLimits`), unlike `clarkeNormalCone_eq_closure_convexHull_perpendicularLimits` in the same file and `clarkeSubdifferential_eq_convexHull_limitingSubdifferential` in `LimitingSubdifferential.lean`.
   - **Concrete fix:** Rename to e.g. `clarkeTangentCone_inter_interior_nonempty_iff`, `setOf_forall_inter_clarkeTangentCone_nonpos_eq_add`, `ClarkeRegularAt.clarkeDeriv_le_zero_of_mem_posTangentConeAt_sublevelSet` (or `..._sublevelSet`), `mem_posTangentConeAt_and_clarkeDeriv_le_of_mem_inequalities`, `ClarkeRegularAt.iUnion_smul_subset_clarkeNormalConeDual_sublevelSet`, `clarkeNormalCone_eq_closure_convexHull_limitingSubdifferential`, `clarkeNormalCone_eq_convexHull_limitingSubdifferential`, and `clarkeSubdifferential_infDist_eq_convexHull_perpendicularLimits`.

7. **Missing basic API lemmas for `hypertangentCone` and Fréchet/limiting normals of indicators**
   - **Location:** [ClarkeHypertangent.lean](ConvexAnalysis/ClarkeHypertangent.lean#L122-L380), [ClarkeConeGeometry.lean](ConvexAnalysis/ClarkeConeGeometry.lean#L180-L235)
   - **Severity:** missing generality or API
   - **What is wrong:**
     - Compared with `clarkeTangentCone` in `ClarkeTangentCone.lean`, `hypertangentCone` is missing `hypertangentCone_of_notMem_closure` (`x ∉ closure C → hypertangentCone C x = ∅`), `hypertangentCone_preimage_add_right`, and `hypertangentCone_vadd`.
     - In `ClarkeConeGeometry.lean`, `zero_mem_frechetSubdifferential_convexIndicator_iff` is proved inline twice (lines 209 and 1173), and `frechetSubdifferential_convexIndicator_inter_nhds` is proved inline as `key` inside `limitingSubdifferential_convexIndicator_inter_nhds` (lines 217–220), without being exposed as public lemmas; `frechetSubdifferential_convexIndicator_of_notMem` and `limitingSubdifferential_convexIndicator_of_notMem` are also absent.
   - **Concrete fix:** Expose `hypertangentCone_of_notMem_closure`, `hypertangentCone_preimage_add_right`, `zero_mem_frechetSubdifferential_convexIndicator_iff`, `frechetSubdifferential_convexIndicator_inter_nhds`, and the `*_of_notMem` lemmas, and reuse the Fréchet lemmas in `ClarkeConeGeometry.lean`.

8. **Citation tags and placement that will not be picked up by `site/book_index.py`**
   - **Location:**
     - [ClarkeSublevelSet.lean](ConvexAnalysis/ClarkeSublevelSet.lean#L280-L284) (`clarkeTangentCone_inequalities_eq`)
     - [ClarkeSublevelSet.lean](ConvexAnalysis/ClarkeSublevelSet.lean#L569-L570) (`ClarkeRegularAt.clarkeTangentCone_sublevelSet`)
     - [ClarkeLevelSet.lean](ConvexAnalysis/ClarkeLevelSet.lean#L361-L362) (`posTangentConeAt_preimage`)
     - [ClarkeConeGeometry.lean](ConvexAnalysis/ClarkeConeGeometry.lean#L869) (`eventually_clarkeDeriv_infDist_nonpos`)
   - **Severity:** citation
   - **What is wrong:** Checking against `site/book_index.py` (`TAGS`, `_OF`, and first-sentence indexing):
     - In `clarkeTangentCone_inequalities_eq`, `More general than the equality in [Clarke, Theorem 2.4.7][Clarke]` is in the **second** sentence (so it is indexed under "mentioned by" rather than as a main result), and `the equality in` is not in `_OF`, so `more general than` produces no tag.
     - In `ClarkeRegularAt.clarkeTangentCone_sublevelSet`, `the equality in [Clarke, Theorem 2.4.7][Clarke]` produces no tag (unlike `part of [Clarke, Theorem 2.4.7][Clarke]` right below it).
     - In `posTangentConeAt_preimage`, `more general than the formula for tangent vectors in [RW, Exercise 6.7][RW]` produces no tag because `the formula for tangent vectors in` separates `more general than` from the citation.
     - In `eventually_clarkeDeriv_infDist_nonpos`, `The key step for [Clarke, Theorem 2.5.8][Clarke]` produces no tag because `site/book_index.py` matches `key step of` / `key step from` (or `in the proof of`), not `key step for`, making it look like a direct formalization of Theorem 2.5.8.
   - **Concrete fix:**
     - `clarkeTangentCone_inequalities_eq`: move the citation into the first sentence as `more general than [Clarke, Theorem 2.4.7][Clarke]`.
     - `ClarkeRegularAt.clarkeTangentCone_sublevelSet`: write `part of [Clarke, Theorem 2.4.7][Clarke]` (mentioning equality earlier in the sentence).
     - `posTangentConeAt_preimage`: write `for tangent vectors, more general than [RW, Exercise 6.7][RW]` (or `part of [RW, Exercise 6.7][RW]`).
     - `eventually_clarkeDeriv_infDist_nonpos`: change `key step for` to `key step of` (or `key step in the proof of`).

9. **Slight overstatement in `FINDINGS.md` for Corollary 2 to Clarke Theorem 2.4.7**
   - **Location:** [FINDINGS.md](FINDINGS.md#L1553-L1555)
   - **Severity:** documentation
   - **What is wrong:** `FINDINGS.md` says: "*Theorem 2.4.7* and its two corollaries need no completeness, and hold for finitely many inequalities on an arbitrary set `C`, if some vector of the tangent cone of `C` is a strict descent direction of all active constraints." In `ClarkeSublevelSet.lean`, Theorem 2.4.7 and Corollary 1 indeed hold on an arbitrary set `C`, whereas Corollary 2 (`clarkeNormalConeDual_inequalities_of_hasStrictFDerivAt`, line 478) is proved only for `{y | ∀ i, g i y ≤ 0}` (`C = univ`), because its hypothesis (positive independence of `g' i`) yields a descent direction in `E`, not in `clarkeTangentCone C x`.
   - **Concrete fix:** Clarify in `FINDINGS.md` that Theorem 2.4.7 and Corollary 1 hold on an arbitrary set `C` under a tangent strict descent direction, while Corollary 2 needs no completeness and allows inactive constraints (on `E`, i.e., `C = univ`), and add a link to `clarkeNormalConeDual_inequalities_of_hasStrictFDerivAt`.

10. **Minor prose imprecisions in `ClarkeLevelSet.lean`, `CONTENTS.md`, and `DESIGN.md`**
    - **Location:** [ClarkeLevelSet.lean](ConvexAnalysis/ClarkeLevelSet.lean#L15-L45), [CONTENTS.md](CONTENTS.md#L173), [DESIGN.md](DESIGN.md#L334)
    - **Severity:** documentation
    - **What is wrong:**
      - `ClarkeLevelSet.lean` (line 15) and `CONTENTS.md` (line 173) describe the normal cone of a level set as "the range of the adjoint", whereas the file only states the dual-space version `range fun η : StrongDual ℝ F ↦ η.comp h'` (the Banach dual/transpose), not the Hilbert-space adjoint `h'†` (which `DESIGN.md` calls the adjoint).
      - `ClarkeLevelSet.lean` (line 31) says "the forms without `of_surjective` take the solvability estimate as a hypothesis", omitting that `clarkeNormalConeDual_preimage` also takes `hc : ∀ w, ∃ v, h' v = w ∧ ‖v‖ ≤ c * ‖w‖` and `clarkeRegularSetAt_preimage_iff` also takes `Function.Surjective h'`.
      - `ClarkeLevelSet.lean` (line 17) says "Sets given by a closed set, Lipschitz inequalities and equations" while the constraint-set theorems take `∃ V ∈ 𝓝 x, IsComplete (C ∩ V)` (and `exists_of_mem_clarkeNormalConeDual_constraintSet` needs `[CompleteSpace E]`, strictly differentiable `h j`, and the separated normal-cone CQ, which `CONTENTS.md` summarizes loosely as "without abnormal multipliers").
      - `DESIGN.md` (line 334) writes `"`C` is closed near `x`" is `∃ V ∈ 𝓝 x, IsComplete (C ∩ V)`` without qualifying "in finite dimension (or a complete space)", though in an incomplete normed space local completeness is strictly stronger than local closedness.
    - **Concrete fix:** Tighten these four phrases so each matches the exact hypotheses and objects of the Lean statements (or add the Hilbert-space adjoint theorems per Finding 4).

11. **Proof duplication and missed reuse of `isClosed_tangentConeAt` in `ClarkeSublevelSet.lean`**
    - **Location:** [ClarkeSublevelSet.lean](ConvexAnalysis/ClarkeSublevelSet.lean#L165-L194) (`ClarkeRegularAt.clarkeDeriv_le_zero`), [L667-L749](ConvexAnalysis/ClarkeSublevelSet.lean#L667-L749) (`clarkeTangentCone_epigraph`, `posTangentConeAt_epigraph`)
    - **Severity:** proof simplification
    - **What is wrong:**
      - `posTangentConeAt_epigraph` (lines 705–707) reproves `IsClosed (posTangentConeAt ...)` in 3 lines even though `isClosed_tangentConeAt` is already in scope via `NonlinearProgramming.lean` (imported through `ClarkeMultiplierRule.lean`).
      - `clarkeTangentCone_epigraph` (lines 671–696) and `posTangentConeAt_epigraph` (lines 710–736) duplicate the same ~25-line Lipschitz perturbation block (`hcont`, `hV`, `hPW`, `h3`–`h6`, `nlinarith`), and `ClarkeRegularAt.clarkeDeriv_le_zero` (lines 165–194) repeats the same `K * ‖w - v‖` argument yet again. (In fact, `ClarkeRegularAt.clarkeDeriv_le_zero` is a 5-line corollary of `posTangentConeAt_epigraph` via `{y | f y ≤ f x} × {f x} ⊆ epigraph f` and `clarkeRegularAt_iff_le_liminf`.)
    - **Concrete fix:** Replace `hclosed` with `isClosed_tangentConeAt`, factor the shared Lipschitz quotient bound into a small private helper, and optionally derive `ClarkeRegularAt.clarkeDeriv_le_zero` from `posTangentConeAt_epigraph`.

---

### Unverified items (require external books or external repositories)

The following could not be checked here because the reference books and external Lean repositories are not in the workspace:

- **Exact theorem/corollary/exercise numbering and printed wording in [Clarke] (1983):** Theorems 2.4.7 (with Corollaries 1 and 2), 2.4.8 (with its corollary), 2.4.9 (with its corollary and lemma in the proof), Definition 2.4.10, Proposition 2.5.4, Theorem 2.5.6 (with Corollaries 1 and 2), Proposition 2.5.7, Theorem 2.5.8 (with Corollaries 1 and 2), Theorem 2.9.1, Theorem 2.9.8 (with Corollaries 2 and 3), and whether printed inequality (4) on pp. 68–69 of [Clarke] indeed has the exact slip recorded in `FINDINGS.md` (the mathematical gap described in `FINDINGS.md` and its fix in `eventually_clarkeDeriv_infDist_nonpos` are sound).
- **Exact numbering and printed wording in [RW] (1998):** Definition 6.3, Exercise 6.7, Theorems 6.14, 6.28 (a)–(b), 6.31, 6.42, 6.43, Corollary 6.29 (parts (a)–(g)), Exercises 6.32 and 6.38 (a)–(b), and Example 8.53.
- **Claims about external Lean projects** (`PaperLib`, `OptimizationDynamics`, `TauCeti`, `formal-papers-2025`, `ReasBook`, `optlib`) and open Mathlib PR searches in the four module docstrings and `ROADMAP.md`.
